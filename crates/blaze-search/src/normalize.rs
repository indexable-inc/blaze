//! Lossless cross-script Unicode normalization, script classification, and zero-allocation
//! tokenization.
//!
//! Combines:
//! - Official UCD NFD decomposition (`blaze-unicode`) + combining-mark stripping for Latin,
//!   European, Greek, and Cyrillic diacritics (`café` <-> `cafe`, `Ångström` <-> `angstrom`).
//! - Ligature and special-letter folding (`ß` -> `ss`, `œ` -> `oe`, `æ` -> `ae`, `ø` -> `o`,
//!   `ð` -> `d`, `þ` -> `th`, `ł` -> `l`, `đ` -> `d`, `ς` -> `σ`).
//! - Japanese Katakana -> Hiragana folding (`U+30A1..=U+30F6` -> `U+3041..=U+3096`) while
//!   preserving voiced marks and long vowel marks (`インスタ` <-> `いんすた`, `ストーリー` <->
//!   `すとーりー`).
//! - Curated high-frequency Traditional -> Simplified Hanzi folding (`軟` -> `软`, `數據` ->
//!   `数据`, `網絡` -> `网络`).
//! - Identifier splitting (`CamelCase`, `HTTPServer`, `snake_case`, `kebab-case`, `path/seg`)
//!   emitting both sub-tokens and the full folded identifier token.
//! - CJK/Kana/Hangul character bigrams (and single-character tokens for 1-char runs) so
//!   no-space scripts index and match cleanly without a heavy morphological analyzer.

use core::alloc::Allocator;

use blaze_own::String;

/// Maximum UTF-8 byte length of a single stack-buffered folded token.
const MAX_TOKEN_BYTES: usize = 256;

/// Maximum characters buffered for a single CJK/Kana/Hangul run before flushing.
const MAX_CJK_RUN_CHARS: usize = 128;

/// Coarse Unicode script classification for per-document dominant script detection and facets.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ScriptKind {
    Latin,
    Han,
    Kana,
    Hangul,
    Cyrillic,
    Arabic,
    Greek,
    Devanagari,
    Other,
}

impl ScriptKind {
    /// All variants in canonical order.
    pub const ALL: [ScriptKind; 9] = [
        ScriptKind::Latin,
        ScriptKind::Han,
        ScriptKind::Kana,
        ScriptKind::Hangul,
        ScriptKind::Cyrillic,
        ScriptKind::Arabic,
        ScriptKind::Greek,
        ScriptKind::Devanagari,
        ScriptKind::Other,
    ];

    /// Dense array index in `0..9`.
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            ScriptKind::Latin => 0,
            ScriptKind::Han => 1,
            ScriptKind::Kana => 2,
            ScriptKind::Hangul => 3,
            ScriptKind::Cyrillic => 4,
            ScriptKind::Arabic => 5,
            ScriptKind::Greek => 6,
            ScriptKind::Devanagari => 7,
            ScriptKind::Other => 8,
        }
    }

    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            ScriptKind::Latin => "latin",
            ScriptKind::Han => "han",
            ScriptKind::Kana => "kana",
            ScriptKind::Hangul => "hangul",
            ScriptKind::Cyrillic => "cyrillic",
            ScriptKind::Arabic => "arabic",
            ScriptKind::Greek => "greek",
            ScriptKind::Devanagari => "devanagari",
            ScriptKind::Other => "other",
        }
    }

    /// Parses a canonical script label (case-insensitive ASCII).
    pub fn parse(s: &str) -> Option<Self> {
        if s.eq_ignore_ascii_case("latin") {
            Some(ScriptKind::Latin)
        } else if s.eq_ignore_ascii_case("han") || s.eq_ignore_ascii_case("cjk") {
            Some(ScriptKind::Han)
        } else if s.eq_ignore_ascii_case("kana") {
            Some(ScriptKind::Kana)
        } else if s.eq_ignore_ascii_case("hangul") {
            Some(ScriptKind::Hangul)
        } else if s.eq_ignore_ascii_case("cyrillic") {
            Some(ScriptKind::Cyrillic)
        } else if s.eq_ignore_ascii_case("arabic") {
            Some(ScriptKind::Arabic)
        } else if s.eq_ignore_ascii_case("greek") {
            Some(ScriptKind::Greek)
        } else if s.eq_ignore_ascii_case("devanagari") {
            Some(ScriptKind::Devanagari)
        } else if s.eq_ignore_ascii_case("other") {
            Some(ScriptKind::Other)
        } else {
            None
        }
    }

    /// Classifies a Unicode scalar value into its coarse script.
    #[inline]
    pub const fn classify_char(ch: char) -> Self {
        let cp = ch as u32;
        if cp <= 0x007F {
            if (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A) {
                return ScriptKind::Latin;
            }
            return ScriptKind::Other;
        }
        if (cp >= 0x00C0 && cp <= 0x024F && cp != 0x00D7 && cp != 0x00F7)
            || (cp >= 0x1E00 && cp <= 0x1EFF)
            || (cp >= 0xFB00 && cp <= 0xFB06)
            || (cp >= 0xFF21 && cp <= 0xFF3A)
            || (cp >= 0xFF41 && cp <= 0xFF5A)
        {
            ScriptKind::Latin
        } else if (cp >= 0x4E00 && cp <= 0x9FFF)
            || (cp >= 0x3400 && cp <= 0x4DBF)
            || (cp >= 0xF900 && cp <= 0xFAFF)
            || (cp >= 0x20000 && cp <= 0x2FA1F)
        {
            ScriptKind::Han
        } else if (cp >= 0x3040 && cp <= 0x30FF)
            || (cp >= 0x31F0 && cp <= 0x31FF)
            || (cp >= 0xFF65 && cp <= 0xFF9F)
        {
            ScriptKind::Kana
        } else if (cp >= 0xAC00 && cp <= 0xD7AF)
            || (cp >= 0x1100 && cp <= 0x11FF)
            || (cp >= 0x3130 && cp <= 0x318F)
        {
            ScriptKind::Hangul
        } else if (cp >= 0x0400 && cp <= 0x052F)
            || (cp >= 0x2DE0 && cp <= 0x2DFF)
            || (cp >= 0xA640 && cp <= 0xA69F)
        {
            ScriptKind::Cyrillic
        } else if (cp >= 0x0600 && cp <= 0x06FF)
            || (cp >= 0x0750 && cp <= 0x077F)
            || (cp >= 0x08A0 && cp <= 0x08FF)
            || (cp >= 0xFB50 && cp <= 0xFDFF)
            || (cp >= 0xFE70 && cp <= 0xFEFF)
        {
            ScriptKind::Arabic
        } else if (cp >= 0x0370 && cp <= 0x03FF) || (cp >= 0x1F00 && cp <= 0x1FFF) {
            ScriptKind::Greek
        } else if (cp >= 0x0900 && cp <= 0x097F) || (cp >= 0xA8E0 && cp <= 0xA8FF) {
            ScriptKind::Devanagari
        } else {
            ScriptKind::Other
        }
    }
}

/// Folds a Traditional Hanzi scalar into its Simplified equivalent when in the curated table.
#[inline]
pub(crate) fn fold_hanzi(ch: char) -> char {
    match ch {
        '萬' => '万',
        '與' => '与',
        '專' => '专',
        '業' => '业',
        '東' => '东',
        '個' => '个',
        '為' => '为',
        '麼' => '么',
        '書' => '书',
        '買' => '买',
        '雲' => '云',
        '億' => '亿',
        '從' => '从',
        '來' => '来',
        '們' => '们',
        '價' => '价',
        '優' => '优',
        '儲' => '储',
        '傳' => '传',
        '兒' => '儿',
        '關' => '关',
        '冊' => '册',
        '區' => '区',
        '醫' => '医',
        '協' => '协',
        '單' => '单',
        '賣' => '卖',
        '衛' => '卫',
        '廠' => '厂',
        '歷' => '历',
        '雙' => '双',
        '發' => '发',
        '變' => '变',
        '號' => '号',
        '聽' => '听',
        '員' => '员',
        '問' => '问',
        '圖' => '图',
        '團' => '团',
        '國' => '国',
        '場' => '场',
        '壞' => '坏',
        '複' => '复',
        '夢' => '梦',
        '頭' => '头',
        '學' => '学',
        '實' => '实',
        '對' => '对',
        '導' => '导',
        '尋' => '寻',
        '將' => '将',
        '層' => '层',
        '歲' => '岁',
        '幣' => '币',
        '師' => '师',
        '帳' => '帐',
        '佈' => '布',
        '廣' => '广',
        '庫' => '库',
        '應' => '应',
        '開' => '开',
        '當' => '当',
        '錄' => '录',
        '後' => '后',
        '態' => '态',
        '總' => '总',
        '愛' => '爱',
        '戲' => '戏',
        '戶' => '户',
        '護' => '护',
        '報' => '报',
        '據' => '据',
        '數' => '数',
        '時' => '时',
        '顯' => '显',
        '會' => '会',
        '術' => '术',
        '機' => '机',
        '雜' => '杂',
        '權' => '权',
        '條' => '条',
        '構' => '构',
        '標' => '标',
        '檔' => '档',
        '檢' => '检',
        '樂' => '乐',
        '氣' => '气',
        '測' => '测',
        '溫' => '温',
        '濕' => '湿',
        '無' => '无',
        '熱' => '热',
        '狀' => '状',
        '現' => '现',
        '畫' => '画',
        '稅' => '税',
        '簡' => '简',
        '簽' => '签',
        '類' => '类',
        '約' => '约',
        '級' => '级',
        '組' => '组',
        '細' => '细',
        '結' => '结',
        '給' => '给',
        '統' => '统',
        '經' => '经',
        '絡' => '络',
        '網' => '网',
        '維' => '维',
        '編' => '编',
        '線' => '线',
        '練' => '练',
        '織' => '织',
        '續' => '续',
        '紙' => '纸',
        '習' => '习',
        '聯' => '联',
        '聲' => '声',
        '聞' => '闻',
        '腦' => '脑',
        '臉' => '脸',
        '藝' => '艺',
        '節' => '节',
        '華' => '华',
        '藥' => '药',
        '處' => '处',
        '裏' | '裡' => '里',
        '補' => '补',
        '製' => '制',
        '見' => '见',
        '規' => '规',
        '視' => '视',
        '覽' => '览',
        '覺' => '觉',
        '計' => '计',
        '訊' => '讯',
        '討' => '讨',
        '記' => '记',
        '設' => '设',
        '許' => '许',
        '註' => '注',
        '評' => '评',
        '詞' => '词',
        '試' => '试',
        '話' => '话',
        '該' => '该',
        '詳' => '详',
        '語' => '语',
        '誌' => '志',
        '誤' => '误',
        '說' => '说',
        '請' => '请',
        '論' => '论',
        '調' => '调',
        '談' => '谈',
        '謀' => '谋',
        '證' => '证',
        '譯' => '译',
        '議' => '议',
        '讀' => '读',
        '讓' => '让',
        '資' => '资',
        '質' => '质',
        '貼' => '贴',
        '費' => '费',
        '貿' => '贸',
        '車' => '车',
        '軟' => '软',
        '較' => '较',
        '輸' => '输',
        '載' => '载',
        '轉' => '转',
        '這' => '这',
        '進' => '进',
        '連' => '连',
        '週' => '周',
        '過' => '过',
        '運' => '运',
        '還' => '还',
        '邊' => '边',
        '郵' => '邮',
        '釋' => '释',
        '銀' => '银',
        '錯' => '错',
        '錢' => '钱',
        '鍵' => '键',
        '鍾' | '鐘' => '钟',
        '鐵' => '铁',
        '鏈' => '链',
        '長' => '长',
        '門' => '门',
        '間' => '间',
        '隊' => '队',
        '際' => '际',
        '電' => '电',
        '頁' => '页',
        '項' => '项',
        '須' => '须',
        '預' => '预',
        '領' => '领',
        '頻' => '频',
        '題' => '题',
        '風' => '风',
        '飛' => '飞',
        '馬' => '马',
        '驗' => '验',
        '體' => '体',
        '魚' => '鱼',
        '鳥' => '鸟',
        '點' => '点',
        '龍' => '龙',
        '動' => '动',
        '務' => '务',
        '係' => '系',
        '準' => '准',
        '劇' => '剧',
        '響' => '响',
        _ => ch,
    }
}

/// Folds Japanese Katakana (`U+30A1..=U+30F6`, `ヽ`, `ヾ`) to Hiragana (`U+3041..=U+3096`, `ゝ`, `ゞ`).
#[inline]
pub(crate) fn fold_kana(ch: char) -> char {
    let cp = u32::from(ch);
    if (0x30A1..=0x30F6).contains(&cp) {
        char::from_u32(cp - 0x60).unwrap_or(ch)
    } else if cp == 0x30FD {
        '\u{309D}'
    } else if cp == 0x30FE {
        '\u{309E}'
    } else {
        ch
    }
}

/// Returns true if `ch` is a Unicode combining diacritical mark stripped during Latin/Greek/Cyrillic folding.
#[inline]
fn is_combining_mark(ch: char) -> bool {
    let cp = u32::from(ch);
    blaze_unicode::combining_class(ch) != 0
        || (0x0300..=0x036F).contains(&cp)
        || (0x1AB0..=0x1AFF).contains(&cp)
        || (0x1DC0..=0x1DFF).contains(&cp)
        || (0x20D0..=0x20FF).contains(&cp)
        || (0xFE20..=0xFE2F).contains(&cp)
}

/// Normalizes fullwidth ASCII (`U+FF01..=U+FF5E`) and compatibility spaces into ASCII.
#[inline]
fn fold_nfkc_compat(ch: char) -> char {
    let cp = u32::from(ch);
    if (0xFF01..=0xFF5E).contains(&cp) {
        char::from_u32(cp - 0xFEE0).unwrap_or(ch)
    } else if cp == 0x3000 || cp == 0x00A0 {
        ' '
    } else {
        ch
    }
}

/// Emits folded scalar(s) for a single input character into `push`.
fn fold_char_into(raw: char, mut push: impl FnMut(char)) {
    let ch = fold_nfkc_compat(raw);
    if ch.is_ascii() {
        push(ch.to_ascii_lowercase());
        return;
    }

    match ScriptKind::classify_char(ch) {
        ScriptKind::Kana => {
            push(fold_kana(ch));
            return;
        }
        ScriptKind::Han => {
            push(fold_hanzi(ch));
            return;
        }
        ScriptKind::Hangul => {
            push(ch);
            return;
        }
        ScriptKind::Latin
        | ScriptKind::Cyrillic
        | ScriptKind::Arabic
        | ScriptKind::Greek
        | ScriptKind::Devanagari
        | ScriptKind::Other => {}
    }

    // Special European ligatures and non-NFD-decomposing Latin/Greek letters.
    match ch {
        'ß' | 'ẞ' => {
            push('s');
            push('s');
            return;
        }
        'æ' | 'Æ' => {
            push('a');
            push('e');
            return;
        }
        'œ' | 'Œ' => {
            push('o');
            push('e');
            return;
        }
        'ø' | 'Ø' => {
            push('o');
            return;
        }
        'ð' | 'Ð' | 'đ' | 'Đ' => {
            push('d');
            return;
        }
        'þ' | 'Þ' => {
            push('t');
            push('h');
            return;
        }
        'ł' | 'Ł' => {
            push('l');
            return;
        }
        'ı' | 'İ' => {
            push('i');
            return;
        }
        'ĳ' | 'Ĳ' => {
            push('i');
            push('j');
            return;
        }
        'ﬀ' => {
            push('f');
            push('f');
            return;
        }
        'ﬁ' => {
            push('f');
            push('i');
            return;
        }
        'ﬂ' => {
            push('f');
            push('l');
            return;
        }
        'ﬃ' => {
            push('f');
            push('f');
            push('i');
            return;
        }
        'ﬄ' => {
            push('f');
            push('f');
            push('l');
            return;
        }
        'ς' => {
            push('σ');
            return;
        }
        _ => {}
    }

    let mut enc = [0u8; 4];
    for decomposed in blaze_unicode::nfd_chars(ch.encode_utf8(&mut enc)) {
        if is_combining_mark(decomposed) {
            continue;
        }
        for lower in decomposed.to_lowercase() {
            if lower == 'ς' {
                push('σ');
            } else {
                push(lower);
            }
        }
    }
}

/// Folds `input` into a normalized lowercase, diacritic-free, Katakana->Hiragana,
/// Traditional->Simplified Hanzi UTF-8 string in `alloc`.
pub fn fold_text_in<A: Allocator>(input: &str, alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(input.len().min(4096), alloc);
    for ch in input.chars() {
        fold_char_into(ch, |c| out.push(c));
    }
    out
}

/// Fixed-capacity stack UTF-8 buffer for zero-allocation token emission.
struct StackToken {
    buf: [u8; MAX_TOKEN_BYTES],
    len: usize,
    truncated: bool,
}

impl StackToken {
    #[inline]
    const fn new() -> Self {
        Self { buf: [0; MAX_TOKEN_BYTES], len: 0, truncated: false }
    }

    #[inline]
    fn clear(&mut self) {
        self.len = 0;
        self.truncated = false;
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn push_char(&mut self, ch: char) {
        // Once a scalar doesn't fit, a shorter tail must not fill the gap.
        if self.truncated {
            return;
        }
        let mut enc = [0u8; 4];
        let s = ch.encode_utf8(&mut enc);
        let bytes = s.as_bytes();
        if let Some(dst) = self.buf.get_mut(self.len..self.len + bytes.len()) {
            dst.copy_from_slice(bytes);
            self.len += bytes.len();
        } else {
            self.truncated = true;
        }
    }

    #[inline]
    fn as_str(&self) -> &str {
        core::str::from_utf8(self.buf.get(..self.len).unwrap_or(&[])).unwrap_or("")
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RawRunKind {
    Word,
    Han,
    Hiragana,
    Katakana,
    Hangul,
}

#[inline]
fn is_hiragana(ch: char) -> bool {
    let cp = u32::from(ch);
    (0x3040..=0x309F).contains(&cp)
}

#[inline]
fn is_katakana(ch: char) -> bool {
    let cp = u32::from(ch);
    (0x30A0..=0x30FF).contains(&cp)
        || (0x31F0..=0x31FF).contains(&cp)
        || (0xFF65..=0xFF9F).contains(&cp)
}

#[inline]
fn classify_raw_run(ch: char) -> Option<RawRunKind> {
    let norm = fold_nfkc_compat(ch);
    if norm.is_ascii_alphanumeric() {
        return Some(RawRunKind::Word);
    }
    // Script blocks also contain punctuation such as the Arabic comma.
    if !norm.is_ascii() && blaze_unicode::is_other_punctuation(norm) {
        return None;
    }
    match ScriptKind::classify_char(norm) {
        ScriptKind::Han => Some(RawRunKind::Han),
        ScriptKind::Kana => {
            if norm == '・' || norm == '゠' {
                None
            } else if is_katakana(norm) {
                Some(RawRunKind::Katakana)
            } else if is_hiragana(norm) {
                Some(RawRunKind::Hiragana)
            } else {
                None
            }
        }
        ScriptKind::Hangul => Some(RawRunKind::Hangul),
        ScriptKind::Latin
        | ScriptKind::Cyrillic
        | ScriptKind::Arabic
        | ScriptKind::Greek
        | ScriptKind::Devanagari => Some(RawRunKind::Word),
        ScriptKind::Other => {
            if norm.is_alphanumeric() || blaze_unicode::is_decimal_number(norm) {
                Some(RawRunKind::Word)
            } else {
                None
            }
        }
    }
}

#[inline]
fn is_compound_sep(ch: char) -> bool {
    matches!(fold_nfkc_compat(ch), '_' | '-' | '/')
}

/// Emits folded sub-tokens for a single alphanumeric word segment, splitting `CamelCase`
/// boundaries (`parseHTTPServer` -> `parse`, `http`, `server`, plus full `parsehttpserver`).
fn emit_word_segment<F>(
    seg: &str,
    byte_base: usize,
    emit_full_if_split: bool,
    emit: &mut F,
) -> (usize, ScriptKind)
where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    let mut script = ScriptKind::Other;
    let mut sub_count = 0usize;
    let mut tok = StackToken::new();
    let mut sub_start = byte_base;

    // Filter before peeking so acronym lookahead sees the next base letter.
    // char_indices still measures boundaries in the original UTF-8 segment.
    let mut chars_iter = seg.char_indices()
        .filter(|&(_, ch)| !is_ignored_word_mark(ch))
        .peekable();
    let mut prev_is_lower_or_digit = false;
    let mut prev_is_upper = false;

    while let Some((off, ch)) = chars_iter.next() {
        let ch_script = ScriptKind::classify_char(fold_nfkc_compat(ch));
        if script == ScriptKind::Other && ch_script != ScriptKind::Other {
            script = ch_script;
        }
        let is_upper = ch.is_uppercase();
        let is_lower = ch.is_lowercase();
        let next_is_lower = chars_iter.peek().is_some_and(|&(_, next_ch)| next_ch.is_lowercase());

        let camel_boundary = !tok.is_empty()
            && ((prev_is_lower_or_digit && is_upper)
                || (prev_is_upper && is_upper && next_is_lower));

        if camel_boundary {
            emit(tok.as_str(), sub_start, byte_base + off, script);
            sub_count += 1;
            tok.clear();
            sub_start = byte_base + off;
        }

        fold_char_into(ch, |c| tok.push_char(c));
        prev_is_lower_or_digit = is_lower || fold_nfkc_compat(ch).is_ascii_digit();
        prev_is_upper = is_upper;
    }

    if !tok.is_empty() {
        emit(tok.as_str(), sub_start, byte_base + seg.len(), script);
        sub_count += 1;
    }

    if emit_full_if_split && sub_count >= 2 {
        tok.clear();
        for ch in seg.chars() {
            fold_char_into(ch, |c| tok.push_char(c));
        }
        if !tok.is_empty() {
            emit(tok.as_str(), byte_base, byte_base + seg.len(), script);
        }
    }

    (sub_count, script)
}

/// Emits folded tokens for a contiguous compound identifier (`snake_case`, `kebab-case`,
/// `path/to/item`, `CamelCase`) as sub-tokens PLUS the full folded compound token when split.
fn emit_compound_word<F>(compound: &str, byte_base: usize, full_words: bool, emit: &mut F)
where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    let mut seg_count = 0usize;
    let mut dominant = ScriptKind::Other;
    let mut seg_start: Option<usize> = None;

    for (off, ch) in compound.char_indices() {
        if is_compound_sep(ch) {
            if let Some(start) = seg_start.take() {
                if let Some(seg) = compound.get(start..off) {
                    let (_, sc) = emit_word_segment(seg, byte_base + start, full_words, emit);
                    if dominant == ScriptKind::Other && sc != ScriptKind::Other {
                        dominant = sc;
                    }
                    seg_count += 1;
                }
            }
        } else if seg_start.is_none() {
            seg_start = Some(off);
        }
    }

    if let Some(start) = seg_start {
        if let Some(seg) = compound.get(start..) {
            let (_, sc) = emit_word_segment(seg, byte_base + start, full_words, emit);
            if dominant == ScriptKind::Other && sc != ScriptKind::Other {
                dominant = sc;
            }
            seg_count += 1;
        }
    }

    if full_words && seg_count >= 2 {
        let mut full = StackToken::new();
        for ch in compound.chars() {
            if is_compound_sep(ch) {
                full.push_char(fold_nfkc_compat(ch));
            } else {
                fold_char_into(ch, |c| full.push_char(c));
            }
        }
        if !full.is_empty() {
            emit(full.as_str(), byte_base, byte_base + compound.len(), dominant);
        }
    }
}

/// Emits folded single-char, bigram, and short-run tokens for a CJK / Kana / Hangul run.
fn emit_cjk_run<F>(
    run_kind: RawRunKind,
    run_start: usize,
    chars: &[(char, usize, usize)],
    emit: &mut F,
) where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    if chars.is_empty() {
        return;
    }
    let script = match run_kind {
        RawRunKind::Han => ScriptKind::Han,
        RawRunKind::Hiragana | RawRunKind::Katakana => ScriptKind::Kana,
        RawRunKind::Hangul => ScriptKind::Hangul,
        RawRunKind::Word => ScriptKind::Other,
    };

    let mut tok = StackToken::new();
    if chars.len() == 1 {
        if let Some(&(ch, s, e)) = chars.first() {
            tok.push_char(ch);
            emit(tok.as_str(), s, e, script);
        }
        return;
    }

    // Emit overlapping character bigrams for every adjacent pair.
    for pair in chars.windows(2) {
        if let [first, second] = pair {
            tok.clear();
            tok.push_char(first.0);
            tok.push_char(second.0);
            emit(tok.as_str(), first.1, second.2, script);
        }
    }

    // Also emit the full folded run for multi-char Kana/Hangul words (and short Han phrases <= 8)
    // when len >= 3 (for len == 2 the single bigram already equals the full run).
    let max_full = match run_kind {
        RawRunKind::Han => 8,
        RawRunKind::Hiragana | RawRunKind::Katakana | RawRunKind::Hangul => 16,
        RawRunKind::Word => 0,
    };
    if chars.len() >= 3 && chars.len() <= max_full {
        tok.clear();
        for &(ch, _, _) in chars {
            tok.push_char(ch);
        }
        if let (Some(&(_, start, _)), Some(&(_, _, end))) = (chars.first(), chars.last()) {
            if start == run_start {
                emit(tok.as_str(), start, end, script);
            }
        }
    }
}

/// Zero-allocation streaming cross-script tokenizer.
///
/// Calls `emit(folded_token, byte_start, byte_end, script)` for each normalized token in `text`.
pub fn for_each_token<F>(text: &str, emit: F)
where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    tokenize(text, true, emit);
}

/// Emit identifier parts without also counting their enclosing compound.
/// CJK runs retain the same overlapping bigrams and short phrases as search.
pub fn for_each_token_part<F>(text: &str, emit: F)
where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    tokenize(text, false, emit);
}

#[inline]
fn is_ignored_word_mark(ch: char) -> bool {
    !ch.is_ascii() && is_combining_mark(ch) && ScriptKind::classify_char(ch) == ScriptKind::Other
}

fn tokenize<F>(text: &str, full_words: bool, mut emit: F)
where
    F: FnMut(&str, usize, usize, ScriptKind),
{
    let mut cjk_buf: [(char, usize, usize); MAX_CJK_RUN_CHARS] = [('\0', 0, 0); MAX_CJK_RUN_CHARS];
    let mut cjk_len: usize = 0;
    let mut active_cjk: Option<(RawRunKind, usize)> = None;

    let mut word_start: Option<usize> = None;
    let mut word_end: usize = 0;

    let flush_word = |text: &str,
                      word_start: &mut Option<usize>,
                      word_end: usize,
                      emit: &mut F| {
        if let Some(start) = word_start.take() {
            if let Some(slice) = text.get(start..word_end) {
                emit_compound_word(slice, start, full_words, emit);
            }
        }
    };

    let flush_cjk = |active_cjk: &mut Option<(RawRunKind, usize)>,
                     cjk_buf: &[(char, usize, usize); MAX_CJK_RUN_CHARS],
                     cjk_len: &mut usize,
                     emit: &mut F| {
        if let Some((kind, start)) = active_cjk.take() {
            if let Some(slice) = cjk_buf.get(..*cjk_len) {
                emit_cjk_run(kind, start, slice, emit);
            }
            *cjk_len = 0;
        }
    };

    let mut iter = text.char_indices().peekable();
    while let Some((off, ch)) = iter.next() {
        let ch_end = off + ch.len_utf8();

        // A decomposed accent belongs to the preceding word. Splitting here
        // would make "nai\u{308}ve" index differently from "naïve".
        if word_start.is_some() && is_ignored_word_mark(ch) {
            word_end = ch_end;
            continue;
        }

        // Allow `_`, `-`, `/` inside compound word tokens when immediately followed by a Word char.
        if word_start.is_some()
            && is_compound_sep(ch)
            && iter
                .peek()
                .is_some_and(|&(_, next_ch)| classify_raw_run(next_ch) == Some(RawRunKind::Word))
        {
            word_end = ch_end;
            continue;
        }

        match classify_raw_run(ch) {
            Some(RawRunKind::Word) => {
                flush_cjk(&mut active_cjk, &cjk_buf, &mut cjk_len, &mut emit);
                if word_start.is_none() {
                    word_start = Some(off);
                }
                word_end = ch_end;
            }
            Some(kind @ (RawRunKind::Han | RawRunKind::Hiragana | RawRunKind::Katakana | RawRunKind::Hangul)) => {
                flush_word(text, &mut word_start, word_end, &mut emit);
                // Keep prolonged sound mark `ー` attached to an active Kana run.
                let folded = match kind {
                    RawRunKind::Han => fold_hanzi(ch),
                    RawRunKind::Hiragana | RawRunKind::Katakana => fold_kana(ch),
                    RawRunKind::Hangul => ch,
                    RawRunKind::Word => ch,
                };
                let active_kind = active_cjk.map(|(k, _)| k);
                let same_run = active_kind == Some(kind)
                    || (ch == 'ー'
                        && matches!(
                            active_kind,
                            Some(RawRunKind::Hiragana | RawRunKind::Katakana)
                        ));
                if !same_run {
                    flush_cjk(&mut active_cjk, &cjk_buf, &mut cjk_len, &mut emit);
                    active_cjk = Some((kind, off));
                }
                if cjk_len == MAX_CJK_RUN_CHARS {
                    // Carry one scalar across chunks so every adjacent pair appears once.
                    // Keep the original run start so the tail isn't emitted as a short word.
                    if let Some((run_kind, start)) = active_cjk {
                        emit_cjk_run(run_kind, start, &cjk_buf, &mut emit);
                    }
                    if let Some((last, prefix)) = cjk_buf.split_last_mut() {
                        if let Some(first) = prefix.first_mut() {
                            *first = *last;
                            cjk_len = 1;
                        }
                    }
                }
                if let Some(slot) = cjk_buf.get_mut(cjk_len) {
                    *slot = (folded, off, ch_end);
                    cjk_len += 1;
                }
            }
            None => {
                flush_word(text, &mut word_start, word_end, &mut emit);
                flush_cjk(&mut active_cjk, &cjk_buf, &mut cjk_len, &mut emit);
            }
        }
    }

    flush_word(text, &mut word_start, word_end, &mut emit);
    flush_cjk(&mut active_cjk, &cjk_buf, &mut cjk_len, &mut emit);
}

/// Detects the dominant script of `text` by counting classified characters (ignoring `Other`
/// unless no script characters exist).
pub fn dominant_script(text: &str) -> ScriptKind {
    let mut counts = [0u32; 9];
    for ch in text.chars() {
        let sc = ScriptKind::classify_char(ch);
        if sc != ScriptKind::Other {
            if let Some(c) = counts.get_mut(sc.index()) {
                *c = c.saturating_add(1);
            }
        }
    }
    dominant_script_from_counts(&counts)
}

/// Selects the highest-count non-`Other` script from a 9-element count array.
pub(crate) fn dominant_script_from_counts(counts: &[u32; 9]) -> ScriptKind {
    let mut best = ScriptKind::Other;
    let mut best_count = 0u32;
    for sc in ScriptKind::ALL {
        if sc == ScriptKind::Other {
            continue;
        }
        let count = counts.get(sc.index()).copied().unwrap_or(0);
        if count > best_count {
            best_count = count;
            best = sc;
        }
    }
    best
}
