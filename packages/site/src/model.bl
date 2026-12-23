//! Shaped front-page [`PageModel`] parsed zero-dependency via `blaze_json::Reader` and mounted
//! directly into a `blaze_ecs::World` (`ChildOf`, `OrderedChildren`, `DontFragment` tags).

use core::alloc::Allocator;

use blaze_ecs::{ChildOf, Entity, World};
use blaze_json::{Event, Limits, Reader, Str};
use blaze_ecs::guarded::{dismiss_in, guard_in, guard_vec_linear};
use blaze_own::cap::{BrandedVec, Vec};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, String as OwnString, replace_linear};
use blaze_ui::ChildOrder;

use crate::error::SiteError;
use crate::palette::{ImageName, RoleName};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChipKind {
    Plain,
    Cmd,
    Path,
    File,
    Badge,
}

impl ChipKind {
    fn from_str(s: &str) -> Self {
        match s {
            "cmd" => Self::Cmd,
            "path" => Self::Path,
            "file" => Self::File,
            "badge" => Self::Badge,
            _ => Self::Plain,
        }
    }
}

/// One unbreakable shaped word or inline picture in em units.
#[blaze::linear]
pub struct Word<A: Allocator + Copy> {
    pub text: OwnString<A>,
    pub role: RoleName,
    /// Per code-point glyph index in `SlugFontTable` (`-1` = draws nothing).
    pub(crate) glyphs: Vec<i32>,
    /// Per code-point x origin in em of role size (HarfBuzz-kerned).
    pub(crate) xs: Vec<f32>,
    pub adv: f32,
    pub space: f32,
    pub link: Option<u32>,
    pub chip: Option<u32>,
    pub chip_kind: Option<ChipKind>,
    pub deco: bool,
    pub image: Option<ImageName>,
    pub rise: f32,
    pub drop: f32,
    pub raise: f32,
    pub part: Option<u32>,
    pub(crate) scramble: Vec<u32>,
}

impl<A: Allocator + Copy> Word<A> {
    pub fn empty_in(role: RoleName, alloc: A) -> Self {
        Self {
            text: OwnString::new_in(alloc),
            role,
            glyphs: Vec::new(),
            xs: Vec::new(),
            adv: 0.0,
            space: 0.0,
            link: None,
            chip: None,
            chip_kind: None,
            deco: false,
            image: None,
            rise: 0.0,
            drop: 0.0,
            raise: 0.0,
            part: None,
            scramble: Vec::new(),
        }
    }
}

pub struct Link<A: Allocator + Copy> {
    pub href: OwnString<A>,
    pub tip: Option<OwnString<A>>,
    pub note: Option<OwnString<A>>,
}

#[blaze::linear]
pub struct RaceRow<A: Allocator + Copy> {
    pub(crate) who: Vec<Word<A>>,
    pub(crate) took: Vec<Word<A>>,
    pub share: f32,
    pub lead: bool,
}

#[blaze::linear]
pub struct Race<A: Allocator + Copy> {
    pub(crate) rows: Vec<RaceRow<A>>,
    pub title: OwnString<A>,
}

/// Flat arena-indexed list item (zero recursion on arbitrary nesting depth!).
#[blaze::linear]
pub struct ItemNode<A: Allocator + Copy> {
    pub(crate) words: Vec<Word<A>>,
    /// Child indices into `PageModel::items_arena`.
    pub(crate) children: Vec<usize>,
    pub race: Option<Race<A>>,
}

#[blaze::linear]
pub struct NoteEntry<A: Allocator + Copy> {
    pub id: OwnString<A>,
    pub(crate) words: Vec<Word<A>>,
}

#[blaze::linear]
pub enum Block<A: Allocator + Copy> {
    Bar {
        name: Vec<Word<A>>,
        links: Vec<Word<A>>,
        backed: Vec<Word<A>>,
    },
    Title {
        words: Vec<Word<A>>,
    },
    Label {
        words: Vec<Word<A>>,
    },
    Command {
        words: Vec<Word<A>>,
        parts: Vec<OwnString<A>>,
        copy: OwnString<A>,
        button: Vec<Word<A>>,
        copied: Vec<Word<A>>,
    },
    List {
        /// Root item indices into `PageModel::items_arena`.
        items: Vec<usize>,
    },
    Soon {
        label: Vec<Word<A>>,
        items: Vec<usize>,
    },
    Sign {
        image: ImageName,
        closing: Vec<Word<A>>,
        words: Vec<Word<A>>,
        contact: Vec<Word<A>>,
    },
    Notes {
        notes: Vec<NoteEntry<A>>,
    },
    Footer {
        links: Vec<Word<A>>,
    },
}

#[blaze::linear]
pub struct TipRow<A: Allocator + Copy> {
    pub(crate) says: Vec<Word<A>>,
    pub(crate) does: Vec<Word<A>>,
}

#[blaze::linear]
pub enum TipKind<A: Allocator + Copy> {
    Text {
        title: Option<Vec<Word<A>>>,
        body: Vec<Word<A>>,
    },
    Rows {
        rows: Vec<TipRow<A>>,
    },
}

#[blaze::linear]
pub struct TipEntry<A: Allocator + Copy> {
    pub key: OwnString<A>,
    pub kind: TipKind<A>,
}

/// Complete front-page semantic model parsed from `page.<hash>.json`.
pub struct PageModel<A: Allocator + Copy> {
    storage: A,
    pub table: OwnString<A>,
    pub(crate) blocks: Vec<Block<A>>,
    pub(crate) items_arena: Vec<ItemNode<A>>,
    pub(crate) links: Vec<Link<A>>,
    pub(crate) tips: Vec<TipEntry<A>>,
    pub(crate) scramble_note: Vec<u32>,
    pub(crate) scramble_tip: Vec<u32>,
}

// Only the model, ECS component and entity handles outlive their construction scopes.
// Each owns its storage allocator. Nested rows share that allocator throughout teardown.
impl<A: Allocator + Copy> Drop for PageModel<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(self.storage);
        let alloc = storage.handle();
        replace_linear(&mut self.blocks, Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.items_arena, Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.links, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.tips, Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.scramble_note, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.scramble_tip, Vec::new()).drop_with(alloc);
    }
}

impl<A: Allocator + Copy> Drop for SiteEcsHandles<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(self.storage);
        replace_linear(&mut self.link_entities, Vec::new()).drop_with(storage.handle());
        replace_linear(&mut self.part_entities, Vec::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator + Copy> Drop for EcsWords<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.0, Vec::new()).drop_with_alloc_elems(Erased::new(self.1).handle());
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for Word<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.glyphs.drop_with(alloc);
        self.xs.drop_with(alloc);
        self.scramble.drop_with(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for RaceRow<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.who.drop_with_alloc_elems(alloc);
        self.took.drop_with_alloc_elems(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for Race<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rows.drop_with_alloc_elems(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for ItemNode<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.words.drop_with_alloc_elems(alloc);
        self.children.drop_with(alloc);
        self.race.drop_with(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for NoteEntry<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.words.drop_with_alloc_elems(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for Block<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Bar { name, links, backed } => {
                name.drop_with_alloc_elems(alloc);
                links.drop_with_alloc_elems(alloc);
                backed.drop_with_alloc_elems(alloc);
            }
            Self::Title { words } | Self::Label { words } => words.drop_with_alloc_elems(alloc),
            Self::Command { words, parts, button, copied, .. } => {
                words.drop_with_alloc_elems(alloc);
                parts.drop_with(alloc);
                button.drop_with_alloc_elems(alloc);
                copied.drop_with_alloc_elems(alloc);
            }
            Self::List { items } => items.drop_with(alloc),
            Self::Soon { label, items } => {
                label.drop_with_alloc_elems(alloc);
                items.drop_with(alloc);
            }
            Self::Sign { closing, words, contact, .. } => {
                closing.drop_with_alloc_elems(alloc);
                words.drop_with_alloc_elems(alloc);
                contact.drop_with_alloc_elems(alloc);
            }
            Self::Notes { notes } => notes.drop_with_alloc_elems(alloc),
            Self::Footer { links } => links.drop_with_alloc_elems(alloc),
        }
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for TipRow<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.says.drop_with_alloc_elems(alloc);
        self.does.drop_with_alloc_elems(alloc);
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for TipKind<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Text { title, body } => {
                if let Some(title) = title {
                    title.drop_with_alloc_elems(alloc);
                }
                body.drop_with_alloc_elems(alloc);
            }
            Self::Rows { rows } => rows.drop_with_alloc_elems(alloc),
        }
    }
}

impl<'a, A: Allocator + Copy> DropWith<Alloc<'a>> for TipEntry<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.kind.drop_with(alloc);
    }
}

/// A refused append returns the still-owned row, including all its nested buffers.
#[blaze::consumes]
fn append_row<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] rows: &mut Vec<T>,
    #[blaze::consumes] row: T,
) -> Result<(), SiteError> using alloc: Alloc<'a> {
    if let Err(refused) = rows.try_push(row) {
        refused.value.drop_with(alloc);
        return Err(SiteError::Alloc(refused.why));
    }
    Ok(())
}

/// ECS component identifying a semantic page node mounted inside `blaze_ecs::World`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteNodeKind {
    PageRoot,
    Block(u32),
    ListItem(u32),
    Link(u32),
    CommandPart(u32),
    CopyButton,
    FindBar,
}

/// Flecs 4.2 `DontFragment` tag for hovered site entities (zero archetype table migrations!).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteHovered;

/// Flecs 4.2 `DontFragment` tag for focused site entities (zero archetype table migrations!).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteFocused;

/// Flecs 4.2 `DontFragment` tag for pressed site entities (zero archetype table migrations!).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SitePressed;

/// Owned HarfBuzz-shaped word stream stored directly as a `blaze_ecs` component so every piece of
/// text, glyph run, role, and inline icon lives inside the ECS (no external `PageModel` lookup!).
pub struct EcsWords<A: Allocator + Copy>(pub(crate) Vec<Word<A>>, A);

/// Owned clipboard payload component attached to command / copy entities in `blaze_ecs::World`.
pub struct SiteCopyText<A: Allocator + Copy>(pub OwnString<A>);

/// Flecs-style singleton metadata stored directly in `blaze_ecs::World` (`world.singleton::<SiteMeta<A>>()`).
pub struct SiteMeta<A: Allocator + Copy> {
    pub domain: OwnString<A>,
}

/// Semantic ECS marker tags identifying page roles for typed queries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteWordmark;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteBacked;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteHeroTitle;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteInstallCmd;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteCopyLabel;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteFeatureList;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SiteFeatureItem;

fn copy_words_in<A: Allocator + Copy>(
    words: &[Word<A>],
    storage: A,
) -> Result<EcsWords<A>, SiteError> {
    let erased = Erased::new(storage);
    with alloc = erased.handle() {
        let mut out = EcsWords(Vec::try_with_capacity(words.len())?, storage);
        for w in words {
            let mut copy = guard_in(Word {
                text: OwnString::try_from_str_in(w.text.as_str(), storage)?,
                role: w.role,
                glyphs: Vec::new(),
                xs: Vec::new(),
                adv: w.adv,
                space: w.space,
                link: w.link,
                chip: w.chip,
                chip_kind: w.chip_kind,
                deco: w.deco,
                image: w.image,
                rise: w.rise,
                drop: w.drop,
                raise: w.raise,
                part: w.part,
                scramble: Vec::new(),
            }, erased.handle());
            copy.0.glyphs.try_extend_from_slice(w.glyphs.as_slice())?;
            copy.0.xs.try_extend_from_slice(w.xs.as_slice())?;
            copy.0.scramble.try_extend_from_slice(w.scramble.as_slice())?;
            append_row(&mut out.0, dismiss_in(copy))?;
        }
        Ok(out)
    }
}

fn extract_domain_from_copy(copy_cmd: &str) -> &str {
    let Some(pos) = copy_cmd.find("https://") else {
        return "";
    };
    let rest = copy_cmd.get(pos + 8..).unwrap_or("");
    let end = rest.find(|c: char| c.is_ascii_whitespace() || c == '|').unwrap_or(rest.len());
    rest.get(..end).unwrap_or("")
}

/// Entities created when mounting [`PageModel`] into a `blaze_ecs::World`.
pub struct SiteEcsHandles<A: Allocator + Copy> {
    storage: A,
    pub root: Entity,
    pub copy_button: Entity,
    pub find_bar: Entity,
    pub(crate) link_entities: Vec<Entity>,
    pub(crate) part_entities: Vec<Entity>,
}

impl<A: Allocator + Copy> PageModel<A> {
    /// Parsed items always point forward. Hand-built models can use any acyclic order.
    pub(crate) fn validate_items(&self, alloc: A) -> Result<(), SiteError> {
        let arena = self.items_arena.as_slice();
        for block in self.blocks.as_slice() {
            if let Block::List { items } | Block::Soon { items, .. } = block {
                if items.as_slice().iter().any(|&i| i >= arena.len()) {
                    return Err(SiteError::InvalidModel);
                }
            }
        }
        if arena.iter().enumerate().all(|(i, node)| {
            node.children.as_slice().iter().all(|&child| i < child && child < arena.len())
        }) {
            return Ok(());
        }

        enum Visit {
            New,
            Active,
            Done,
        }
        BrandedAlloc::scope(alloc, |cx| {
            let visits = BrandedVec::try_with_capacity_in(cx, arena.len().min(crate::MAX_INITIAL_CAPACITY))?;
            let mut visits = LinearGuard::new(visits, |v| v.free(cx));
            for _ in arena {
                visits.try_push(cx, Visit::New).map_err(|r| SiteError::Alloc(r.why))?;
            }
            let mut stack = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
            for root in 0..arena.len() {
                stack.try_push(cx, (root, 0usize)).map_err(|r| SiteError::Alloc(r.why))?;
                while let Some((idx, next)) = stack.pop() {
                    let visit = visits.get_mut_at(idx).ok_or(SiteError::InvalidModel)?;
                    if next == 0 {
                        match visit {
                            Visit::New => *visit = Visit::Active,
                            Visit::Active => return Err(SiteError::InvalidModel),
                            Visit::Done => continue,
                        }
                    }
                    let node = arena.get(idx).ok_or(SiteError::InvalidModel)?;
                    if let Some(&child) = node.children.get(next) {
                        stack.try_push(cx, (idx, next + 1)).map_err(|r| SiteError::Alloc(r.why))?;
                        stack.try_push(cx, (child, 0)).map_err(|r| SiteError::Alloc(r.why))?;
                    } else {
                        *visit = Visit::Done;
                    }
                }
            }
            Ok(())
        })
    }
}

impl<A: Allocator + Copy + 'static> PageModel<A> {
    pub fn empty_in(alloc: A) -> Self {
        Self {
            storage: alloc,
            table: OwnString::new_in(alloc),
            blocks: Vec::new(),
            items_arena: Vec::new(),
            links: Vec::new(),
            tips: Vec::new(),
            scramble_note: Vec::new(),
            scramble_tip: Vec::new(),
        }
    }

    pub fn find_tip(&self, key: &str) -> Option<&TipEntry<A>> {
        for t in self.tips.as_slice() {
            if t.key.as_str() == key {
                return Some(t);
            }
        }
        None
    }

    pub fn scramble_pool(&self, role: RoleName) -> &[u32] {
        match role {
            RoleName::Note => self.scramble_note.as_slice(),
            RoleName::Tip => self.scramble_tip.as_slice(),
            RoleName::Wordmark
            | RoleName::Bar
            | RoleName::Footer
            | RoleName::Backed
            | RoleName::Title
            | RoleName::TitleMark
            | RoleName::Label
            | RoleName::Cmd
            | RoleName::CmdDim
            | RoleName::CmdFaint
            | RoleName::CmdPrompt
            | RoleName::Button
            | RoleName::Item
            | RoleName::Sub
            | RoleName::SubHead
            | RoleName::SubMark
            | RoleName::Code
            | RoleName::CodeArg
            | RoleName::CodeProg
            | RoleName::CodeMark
            | RoleName::CodePrompt
            | RoleName::Badge
            | RoleName::RsText
            | RoleName::RsKw
            | RoleName::RsFn
            | RoleName::RsTy
            | RoleName::RsParam
            | RoleName::RsMark
            | RoleName::RaceWho
            | RoleName::RaceWhoLead
            | RoleName::RaceNum
            | RoleName::RaceNumLead
            | RoleName::RaceUnit
            | RoleName::Sign
            | RoleName::TipTitle
            | RoleName::TipCode
            | RoleName::TipPrompt => &[],
        }
    }

    /// Mount this page's blocks, items, links, command parts, copy button, and find bar into a
    /// relational `blaze_ecs::World` (`ChildOf` + `OrderedChildren` + `EcsWords<A>` +
    /// Flecs 4.2 `DontFragment` interaction tags + `SiteMeta<A>` singleton).
    pub fn mount_into_ecs<'a>(&self, world: &mut World<'a>, storage: A) -> Result<SiteEcsHandles<A>, SiteError>
    using alloc: Alloc<'a> {
        self.validate_items(storage)?;
        let _ = world.register_copy::<SiteNodeKind>()?;
        let _ = world.register_copy::<ChildOrder>()?;
        world.mark_tag_dont_fragment::<SiteHovered>()?;
        world.mark_tag_dont_fragment::<SiteFocused>()?;
        world.mark_tag_dont_fragment::<SitePressed>()?;

        let root = world.spawn_named("BlazeSite::Root")?;
        world.set_copy(root, SiteNodeKind::PageRoot)?;
        let ordered_tag = world.ordered_children();
        world.add_tag(root, ordered_tag)?;

        let copy_button = world.spawn_named("BlazeSite::CopyButton")?;
        world.set_copy(copy_button, SiteNodeKind::CopyButton)?;
        world.relate::<ChildOf>(copy_button, root)?;

        let mut domain_str: Option<&str> = None;
        let mut first_list_tagged = false;
        let mut first_cmd_tagged = false;

        for (bi, block) in self.blocks.as_slice().iter().enumerate() {
            let b_ent = world.spawn()?;
            world.set_copy(b_ent, SiteNodeKind::Block(u32::try_from(bi).unwrap_or(0)))?;
            world.set_copy(b_ent, ChildOrder(u32::try_from(bi).unwrap_or(0)))?;
            world.relate::<ChildOf>(b_ent, root)?;

            match block {
                Block::Bar { name, backed, .. } => {
                    let wm = world.spawn()?;
                    world.set(wm, copy_words_in(name.as_slice(), storage)?)?;
                    world.add_tag_typed::<SiteWordmark>(wm)?;
                    world.relate::<ChildOf>(wm, b_ent)?;

                    if !backed.is_empty() {
                        let bk = world.spawn()?;
                        world.set(bk, copy_words_in(backed.as_slice(), storage)?)?;
                        world.add_tag_typed::<SiteBacked>(bk)?;
                        world.relate::<ChildOf>(bk, b_ent)?;
                    }
                }
                Block::Title { words } => {
                    world.set(b_ent, copy_words_in(words.as_slice(), storage)?)?;
                    world.add_tag_typed::<SiteHeroTitle>(b_ent)?;
                }
                Block::Label { words } => {
                    world.set(b_ent, copy_words_in(words.as_slice(), storage)?)?;
                }
                Block::Command { words, copy, button, .. } => {
                    world.set(b_ent, copy_words_in(words.as_slice(), storage)?)?;
                    world.set(b_ent, SiteCopyText(OwnString::try_from_str_in(copy.as_str(), storage)?))?;
                    if !first_cmd_tagged {
                        first_cmd_tagged = true;
                        world.add_tag_typed::<SiteInstallCmd>(b_ent)?;
                        let dom = extract_domain_from_copy(copy.as_str());
                        if !dom.is_empty() {
                            domain_str = Some(dom);
                        }
                        if !button.is_empty() {
                            world.set(copy_button, copy_words_in(button.as_slice(), storage)?)?;
                            world.add_tag_typed::<SiteCopyLabel>(copy_button)?;
                        }
                    }
                }
                Block::List { items } | Block::Soon { items, .. } => {
                    world.add_tag(b_ent, ordered_tag)?;
                    let is_primary_list = matches!(block, Block::List { .. }) && !first_list_tagged;
                    if is_primary_list {
                        first_list_tagged = true;
                        world.add_tag_typed::<SiteFeatureList>(b_ent)?;
                    }
                    // Iterative walk over nested items in exact document order (push in reverse onto LIFO stack).
                    BrandedAlloc::scope(storage, |cx| -> Result<(), SiteError> {
                        let mut stack = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
                        let mut ri = items.len();
                        while ri > 0 {
                            ri -= 1;
                            if let Some(&idx) = items.get(ri) {
                                stack
                                    .try_push(cx, (idx, b_ent, u32::try_from(ri).unwrap_or(0)))
                                    .map_err(|r| SiteError::Alloc(r.why))?;
                            }
                        }
                        while let Some((item_idx, parent_ent, sibling_ord)) = stack.pop() {
                            let it_ent = world.spawn()?;
                            world.set_copy(it_ent, SiteNodeKind::ListItem(u32::try_from(item_idx).unwrap_or(0)))?;
                            world.set_copy(it_ent, ChildOrder(sibling_ord))?;
                            world.relate::<ChildOf>(it_ent, parent_ent)?;
                            if let Some(node) = self.items_arena.get(item_idx) {
                                world.set(it_ent, copy_words_in(node.words.as_slice(), storage)?)?;
                                if is_primary_list && parent_ent == b_ent {
                                    world.add_tag_typed::<SiteFeatureItem>(it_ent)?;
                                }
                                let mut ci = node.children.len();
                                while ci > 0 {
                                    ci -= 1;
                                    if let Some(&ch) = node.children.get(ci) {
                                        stack
                                            .try_push(cx, (ch, it_ent, u32::try_from(ci).unwrap_or(0)))
                                            .map_err(|r| SiteError::Alloc(r.why))?;
                                    }
                                }
                            }
                        }
                        Ok(())
                    })?;
                }
                Block::Sign { closing, .. } => {
                    world.set(b_ent, copy_words_in(closing.as_slice(), storage)?)?;
                }
                Block::Notes { .. } | Block::Footer { .. } => {}
            }
        }

        let dom_owned = OwnString::try_from_str_in(domain_str.unwrap_or(""), storage)?;
        let _ = world.set_singleton(SiteMeta { domain: dom_owned })?;

        let erased = Erased::new(storage);
        let mut link_entities = guard_in(Vec::new(), erased.handle());
        with alloc = erased.handle() {
            link_entities.0.try_reserve(self.links.len().min(crate::MAX_INITIAL_CAPACITY))
        }?;
        for i in 0..self.links.len() {
            let e = world.spawn()?;
            world.set_copy(e, SiteNodeKind::Link(u32::try_from(i).unwrap_or(0)))?;
            world.relate::<ChildOf>(e, root)?;
            with alloc = erased.handle() { link_entities.0.try_push(e) }.map_err(|r| SiteError::Alloc(r.why))?;
        }

        let mut part_entities = guard_in(Vec::new(), erased.handle());
        for block in self.blocks.as_slice() {
            if let Block::Command { parts, .. } = block {
                for i in 0..parts.len() {
                    let e = world.spawn()?;
                    world.set_copy(e, SiteNodeKind::CommandPart(u32::try_from(i).unwrap_or(0)))?;
                    world.relate::<ChildOf>(e, root)?;
                    with alloc = erased.handle() { part_entities.0.try_push(e) }.map_err(|r| SiteError::Alloc(r.why))?;
                }
            }
        }

        let find_bar = world.spawn_named("BlazeSite::FindBar")?;
        world.set_copy(find_bar, SiteNodeKind::FindBar)?;
        world.relate::<ChildOf>(find_bar, root)?;

        Ok(SiteEcsHandles {
            storage,
            root,
            copy_button,
            find_bar,
            link_entities: dismiss_in(link_entities),
            part_entities: dismiss_in(part_entities),
        })
    }

    /// Parse `page.<hash>.json` iteratively using zero-AST `blaze_json::Reader`.
    pub fn parse_json(bytes: &[u8], storage: A) -> Result<Self, SiteError> {
        let mut r = Reader::new_in(bytes, Limits::SHIPPED, storage).map_err(SiteError::Json)?;
        let mut model = Self::empty_in(storage);
        let erased = Erased::new(storage);

        expect_event(&mut r, Event::StartMap)?;
        let mut key_buf = OwnString::new_in(storage);
        while let Some(ev) = next_ev(&mut r)? {
            match ev {
                Event::EndMap => break,
                Event::Key(k) => {
                    decode_str_into(k, &mut key_buf)?;
                    match key_buf.as_str() {
                        "version" => {
                            let v = read_u32(&mut r)?;
                            if v != 1 {
                                return Err(SiteError::InvalidModel);
                            }
                        }
                        "table" => {
                            read_string_into(&mut r, &mut model.table)?;
                        }
                        "blocks" => {
                            with alloc = erased.handle() {
                                parse_blocks(&mut r, &mut model.blocks, &mut model.items_arena, storage)
                            }?;
                        }
                        "links" => {
                            with alloc = erased.handle() { parse_links(&mut r, &mut model.links, storage) }?;
                        }
                        "tips" => {
                            with alloc = erased.handle() { parse_tips(&mut r, &mut model.tips, storage) }?;
                        }
                        "scramble" => {
                            with alloc = erased.handle() {
                                parse_scramble(&mut r, &mut model.scramble_note, &mut model.scramble_tip, storage)
                            }?;
                        }
                        _ => skip_value(&mut r)?,
                    }
                }
                Event::StartMap | Event::StartList | Event::EndList | Event::Null
                | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                    return Err(SiteError::JsonParse);
                }
            }
        }
        // Reader checks trailing input on the call after the root EndMap.
        if next_ev(&mut r)?.is_some() {
            return Err(SiteError::JsonParse);
        }
        Ok(model)
    }
}

// =============================================================================
// Iterative `blaze_json::Reader` Helpers (Zero Recursion, Zero Stops!)
// =============================================================================

fn next_ev<'t, A: Allocator>(r: &mut Reader<'t, A>) -> Result<Option<Event<'t>>, SiteError> {
    r.next().map(|opt| opt.map(|i| i.event)).map_err(SiteError::Json)
}

fn expect_event<A: Allocator>(r: &mut Reader<'_, A>, expected: Event<'_>) -> Result<(), SiteError> {
    match next_ev(r)? {
        Some(ev) if ev == expected => Ok(()),
        Some(_) | None => Err(SiteError::JsonParse),
    }
}

fn decode_str_into<A: Allocator>(s: Str<'_>, out: &mut OwnString<A>) -> Result<(), SiteError> {
    out.clear();
    if let Some(plain) = s.as_plain() {
        out.try_push_str(plain)?;
        return Ok(());
    }
    // `Str::decode_into` handles JSON escapes (surrogates, `\u`, etc.); reserve generous capacity first.
    out.try_reserve(s.raw().len())?;
    s.decode_into(out);
    Ok(())
}

fn read_string_into<A: Allocator>(r: &mut Reader<'_, A>, out: &mut OwnString<A>) -> Result<(), SiteError> {
    let Some(Event::Text(s)) = next_ev(r)? else {
        return Err(SiteError::JsonParse);
    };
    decode_str_into(s, out)
}

fn read_f32<A: Allocator>(r: &mut Reader<'_, A>) -> Result<f32, SiteError> {
    model_number(next_ev(r)?.ok_or(SiteError::JsonParse)?)
}

fn model_number(event: Event<'_>) -> Result<f32, SiteError> {
    match event {
        Event::Float(f) => {
            let value = f64_to_f32(f);
            if !value.is_finite() {
                return Err(SiteError::InvalidModel);
            }
            Ok(value)
        }
        Event::Int(n) => {
            if let Some(u) = n.as_u64() {
                Ok(u64_to_f32(u))
            } else if let Some(i) = n.as_i64() {
                let neg = i < 0;
                let mag = i.unsigned_abs();
                let v = u64_to_f32(mag);
                Ok(if neg { -v } else { v })
            } else {
                Err(SiteError::JsonParse)
            }
        }
        Event::StartMap | Event::Key(_) | Event::EndMap | Event::StartList | Event::EndList
        | Event::Null | Event::Bool(_) | Event::Text(_) => Err(SiteError::JsonParse),
    }
}

fn read_u32<A: Allocator>(r: &mut Reader<'_, A>) -> Result<u32, SiteError> {
    model_integer(next_ev(r)?.ok_or(SiteError::JsonParse)?)
}

fn model_integer<T: TryFrom<i128, Error = core::num::TryFromIntError>>(event: Event<'_>) -> Result<T, SiteError> {
    let Event::Int(n) = event else {
        return Err(SiteError::JsonParse);
    };
    T::try_from(n.as_i128()).map_err(SiteError::Integer)
}

fn read_number_list<A: Allocator, T>(
    r: &mut Reader<'_, A>,
    dst: &mut Vec<T>,
    decode: impl Fn(Event<'_>) -> Result<T, SiteError>,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartList)?;
    loop {
        let event = next_ev(r)?.ok_or(SiteError::JsonParse)?;
        if matches!(event, Event::EndList) {
            return Ok(());
        }
        dst.try_push(decode(event)?).map_err(|e| SiteError::Alloc(e.why))?;
    }
}

fn read_bool<A: Allocator>(r: &mut Reader<'_, A>) -> Result<bool, SiteError> {
    let Some(Event::Bool(b)) = next_ev(r)? else {
        return Err(SiteError::JsonParse);
    };
    Ok(b)
}

/// Iteratively skip any single JSON value (scalar, list, or map).
fn skip_value<A: Allocator>(r: &mut Reader<'_, A>) -> Result<(), SiteError> {
    let mut depth: usize = 0;
    loop {
        let Some(ev) = next_ev(r)? else {
            return Err(SiteError::JsonParse);
        };
        match ev {
            Event::StartList | Event::StartMap => depth += 1,
            Event::EndList | Event::EndMap => {
                if depth == 0 {
                    return Err(SiteError::JsonParse);
                }
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            }
            Event::Key(_) => {}
            Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                if depth == 0 {
                    return Ok(());
                }
            }
        }
    }
}

fn parse_word_list<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    out: &mut Vec<Word<A>>,
    storage: A,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartList)?;
    let mut key = OwnString::new_in(storage);
    let mut val_s = OwnString::new_in(storage);
    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndList => break,
            Event::StartMap => {
                let mut word = guard_in(Word::empty_in(RoleName::Sub, storage), alloc);
                let w = &mut word.0;
                while let Some(fev) = next_ev(r)? {
                    match fev {
                        Event::EndMap => break,
                        Event::Key(k) => {
                            decode_str_into(k, &mut key)?;
                            match key.as_str() {
                                "text" => read_string_into(r, &mut w.text)?,
                                "role" => {
                                    read_string_into(r, &mut val_s)?;
                                    w.role = RoleName::from_str(val_s.as_str()).unwrap_or(RoleName::Sub);
                                }
                                "glyphs" => read_number_list(r, &mut w.glyphs, model_integer)?,
                                "xs" => read_number_list(r, &mut w.xs, model_number)?,
                                "adv" => w.adv = read_f32(r)?,
                                "space" => w.space = read_f32(r)?,
                                "link" => w.link = Some(read_u32(r)?),
                                "chip" => w.chip = Some(read_u32(r)?),
                                "chipKind" => {
                                    read_string_into(r, &mut val_s)?;
                                    w.chip_kind = Some(ChipKind::from_str(val_s.as_str()));
                                }
                                "deco" => w.deco = read_bool(r)?,
                                "image" => {
                                    read_string_into(r, &mut val_s)?;
                                    w.image = ImageName::from_str(val_s.as_str());
                                }
                                "rise" => w.rise = read_f32(r)?,
                                "drop" => w.drop = read_f32(r)?,
                                "raise" => w.raise = read_f32(r)?,
                                "part" => w.part = Some(read_u32(r)?),
                                "scramble" => read_number_list(r, &mut w.scramble, model_integer)?,
                                _ => skip_value(r)?,
                            }
                        }
                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                            return Err(SiteError::JsonParse);
                        }
                    }
                }
                append_row(out, dismiss_in(word))?;
            }
            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

/// Parse nested `items: Item[]` iteratively (explicit parent stack, zero recursion!).
fn parse_item_tree<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    arena: &mut Vec<ItemNode<A>>,
    root_out: &mut Vec<usize>,
    cx: &BrandedAlloc<'_, A>,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    let storage = *cx.alloc();
    expect_event(r, Event::StartList)?;
    // Stack of `Option<usize>` parent indices (`None` = top-level `root_out`).
    let mut parent_stack = LinearGuard::new(BrandedVec::<Option<usize>>::new(), |v| v.free(cx));
    parent_stack.try_push(cx, None).map_err(|e| SiteError::Alloc(e.why))?;
    let mut key = OwnString::new_in(storage);

    while let Some(parent_opt) = parent_stack.last().copied() {
        let Some(ev) = next_ev(r)? else {
            return Err(SiteError::JsonParse);
        };
        match ev {
            Event::EndList => {
                let _ = parent_stack.pop();
                // If we just finished a `children: [...]` list inside an item map, resume reading
                // remaining fields of that parent item map!
                if let Some(p_idx) = parent_opt {
                    let mut in_parent = Some(p_idx);
                    while let Some(cur_idx) = in_parent {
                        match next_ev(r)?.ok_or(SiteError::JsonParse)? {
                            Event::EndMap => {
                                in_parent = None;
                            }
                            Event::Key(k) => {
                                decode_str_into(k, &mut key)?;
                                match key.as_str() {
                                    "words" => {
                                        let node = arena.get_mut_at(cur_idx).ok_or(SiteError::InvalidModel)?;
                                        parse_word_list(r, &mut node.words, storage)?;
                                    }
                                    "race" => {
                                        let node = arena.get_mut_at(cur_idx).ok_or(SiteError::InvalidModel)?;
                                        let race = parse_race(r, storage)?;
                                        replace_linear(&mut node.race, Some(race)).drop_with(alloc);
                                    }
                                    "children" => {
                                        expect_event(r, Event::StartList)?;
                                        parent_stack.try_push(cx, Some(cur_idx)).map_err(|e| SiteError::Alloc(e.why))?;
                                        in_parent = None;
                                    }
                                    _ => skip_value(r)?,
                                }
                            }
                            Event::StartMap | Event::StartList | Event::EndList | Event::Null
                            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                return Err(SiteError::JsonParse);
                            }
                        }
                    }
                }
            }
            Event::StartMap => {
                let my_idx = arena.len();
                append_row(arena, ItemNode {
                    words: Vec::new(),
                    children: Vec::new(),
                    race: None,
                })?;
                match parent_opt {
                    None => root_out.try_push(my_idx).map_err(|e| SiteError::Alloc(e.why))?,
                    Some(p_idx) => {
                        let p = arena.get_mut_at(p_idx).ok_or(SiteError::InvalidModel)?;
                        p.children.try_push(my_idx).map_err(|e| SiteError::Alloc(e.why))?;
                    }
                }
                // Read item map keys until EndMap or descending into `children`.
                loop {
                    match next_ev(r)?.ok_or(SiteError::JsonParse)? {
                        Event::EndMap => break,
                        Event::Key(k) => {
                            decode_str_into(k, &mut key)?;
                            match key.as_str() {
                                "words" => {
                                    let node = arena.get_mut_at(my_idx).ok_or(SiteError::InvalidModel)?;
                                    parse_word_list(r, &mut node.words, storage)?;
                                }
                                "race" => {
                                    let node = arena.get_mut_at(my_idx).ok_or(SiteError::InvalidModel)?;
                                    let race = parse_race(r, storage)?;
                                    replace_linear(&mut node.race, Some(race)).drop_with(alloc);
                                }
                                "children" => {
                                    expect_event(r, Event::StartList)?;
                                    parent_stack.try_push(cx, Some(my_idx)).map_err(|e| SiteError::Alloc(e.why))?;
                                    break;
                                }
                                _ => skip_value(r)?,
                            }
                        }
                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                            return Err(SiteError::JsonParse);
                        }
                    }
                }
            }
            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

fn parse_race<A: Allocator + Copy>(r: &mut Reader<'_, A>, storage: A) -> Result<Race<A>, SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartMap)?;
    let mut rows = guard_vec_linear(Vec::new(), alloc);
    let mut title = OwnString::new_in(storage);
    let mut key = OwnString::new_in(storage);
    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndMap => break,
            Event::Key(k) => {
                decode_str_into(k, &mut key)?;
                match key.as_str() {
                    "title" => read_string_into(r, &mut title)?,
                    "rows" => {
                        expect_event(r, Event::StartList)?;
                        while let Some(rev) = next_ev(r)? {
                            match rev {
                                Event::EndList => break,
                                Event::StartMap => {
                                    let mut guarded = guard_in(RaceRow {
                                        who: Vec::new(),
                                        took: Vec::new(),
                                        share: 0.0,
                                        lead: false,
                                    }, alloc);
                                    let row = &mut guarded.0;
                                    while let Some(fev) = next_ev(r)? {
                                        match fev {
                                            Event::EndMap => break,
                                            Event::Key(rk) => {
                                                decode_str_into(rk, &mut key)?;
                                                match key.as_str() {
                                                    "who" => parse_word_list(r, &mut row.who, storage)?,
                                                    "took" => parse_word_list(r, &mut row.took, storage)?,
                                                    "share" => row.share = read_f32(r)?,
                                                    "lead" => row.lead = read_bool(r)?,
                                                    _ => skip_value(r)?,
                                                }
                                            }
                                            Event::StartMap | Event::StartList | Event::EndList | Event::Null
                                            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                                return Err(SiteError::JsonParse);
                                            }
                                        }
                                    }
                                    append_row(&mut rows.0, dismiss_in(guarded))?;
                                }
                                Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
                                | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                    return Err(SiteError::JsonParse);
                                }
                            }
                        }
                    }
                    _ => skip_value(r)?,
                }
            }
            Event::StartMap | Event::StartList | Event::EndList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(Race { rows: dismiss_in(rows), title })
}

fn parse_blocks<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    blocks: &mut Vec<Block<A>>,
    arena: &mut Vec<ItemNode<A>>,
    storage: A,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartList)?;
    let mut key = OwnString::new_in(storage);
    let mut kind_s = OwnString::new_in(storage);
    let mut img_s = OwnString::new_in(storage);

    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndList => break,
            Event::StartMap => {
                kind_s.clear();
                let mut name = guard_vec_linear(Vec::new(), alloc);
                let mut links = guard_vec_linear(Vec::new(), alloc);
                let mut backed = guard_vec_linear(Vec::new(), alloc);
                let mut words = guard_vec_linear(Vec::new(), alloc);
                let mut label = guard_vec_linear(Vec::new(), alloc);
                let mut parts = guard_in(Vec::<OwnString<A>>::new(), alloc);
                let mut copy = OwnString::new_in(storage);
                let mut button = guard_vec_linear(Vec::new(), alloc);
                let mut copied = guard_vec_linear(Vec::new(), alloc);
                let mut items = guard_in(Vec::new(), alloc);
                let mut closing = guard_vec_linear(Vec::new(), alloc);
                let mut contact = guard_vec_linear(Vec::new(), alloc);
                let mut notes = guard_vec_linear(Vec::new(), alloc);
                let mut image = ImageName::Signature;

                while let Some(fev) = next_ev(r)? {
                    match fev {
                        Event::EndMap => break,
                        Event::Key(k) => {
                            decode_str_into(k, &mut key)?;
                            match key.as_str() {
                                "kind" => read_string_into(r, &mut kind_s)?,
                                "name" => parse_word_list(r, &mut name.0, storage)?,
                                "links" => parse_word_list(r, &mut links.0, storage)?,
                                "backed" => parse_word_list(r, &mut backed.0, storage)?,
                                "words" => parse_word_list(r, &mut words.0, storage)?,
                                "label" => parse_word_list(r, &mut label.0, storage)?,
                                "parts" => {
                                    expect_event(r, Event::StartList)?;
                                    while let Some(pev) = next_ev(r)? {
                                        match pev {
                                            Event::EndList => break,
                                            Event::Text(ps) => {
                                                let mut s = OwnString::new_in(storage);
                                                decode_str_into(ps, &mut s)?;
                                                parts.0.try_push(s).map_err(|e| SiteError::Alloc(e.why))?;
                                            }
                                            Event::StartMap | Event::EndMap | Event::Key(_) | Event::StartList
                                            | Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) => {
                                                return Err(SiteError::JsonParse);
                                            }
                                        }
                                    }
                                }
                                "copy" => read_string_into(r, &mut copy)?,
                                "button" => parse_word_list(r, &mut button.0, storage)?,
                                "copied" => parse_word_list(r, &mut copied.0, storage)?,
                                "items" => BrandedAlloc::scope(storage, |cx| {
                                    parse_item_tree(r, arena, &mut items.0, cx)
                                })?,
                                "image" => {
                                    read_string_into(r, &mut img_s)?;
                                    image = ImageName::from_str(img_s.as_str()).unwrap_or(ImageName::Signature);
                                }
                                "closing" => parse_word_list(r, &mut closing.0, storage)?,
                                "contact" => parse_word_list(r, &mut contact.0, storage)?,
                                "notes" => {
                                    expect_event(r, Event::StartList)?;
                                    while let Some(nev) = next_ev(r)? {
                                        match nev {
                                            Event::EndList => break,
                                            Event::StartMap => {
                                                let mut nid = OwnString::new_in(storage);
                                                let mut nwords = guard_vec_linear(Vec::new(), alloc);
                                                while let Some(nfev) = next_ev(r)? {
                                                    match nfev {
                                                        Event::EndMap => break,
                                                        Event::Key(nk) => {
                                                            decode_str_into(nk, &mut key)?;
                                                            match key.as_str() {
                                                                "id" => read_string_into(r, &mut nid)?,
                                                                "words" => parse_word_list(r, &mut nwords.0, storage)?,
                                                                _ => skip_value(r)?,
                                                            }
                                                        }
                                                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                                                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                                            return Err(SiteError::JsonParse);
                                                        }
                                                    }
                                                }
                                                append_row(&mut notes.0, NoteEntry {
                                                    id: nid,
                                                    words: dismiss_in(nwords),
                                                })?;
                                            }
                                            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
                                            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                                return Err(SiteError::JsonParse);
                                            }
                                        }
                                    }
                                }
                                _ => skip_value(r)?,
                            }
                        }
                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                            return Err(SiteError::JsonParse);
                        }
                    }
                }

                let blk = match kind_s.as_str() {
                    "bar" => Block::Bar {
                        name: dismiss_in(name),
                        links: dismiss_in(links),
                        backed: dismiss_in(backed),
                    },
                    "title" => Block::Title { words: dismiss_in(words) },
                    "label" => Block::Label { words: dismiss_in(words) },
                    "command" => Block::Command {
                        words: dismiss_in(words),
                        parts: dismiss_in(parts),
                        copy,
                        button: dismiss_in(button),
                        copied: dismiss_in(copied),
                    },
                    "list" => Block::List { items: dismiss_in(items) },
                    "soon" => Block::Soon {
                        label: dismiss_in(label),
                        items: dismiss_in(items),
                    },
                    "sign" => Block::Sign {
                        image,
                        closing: dismiss_in(closing),
                        words: dismiss_in(words),
                        contact: dismiss_in(contact),
                    },
                    "notes" => Block::Notes { notes: dismiss_in(notes) },
                    "footer" => Block::Footer { links: dismiss_in(links) },
                    _ => return Err(SiteError::InvalidModel),
                };
                append_row(blocks, blk)?;
            }
            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

fn parse_links<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    out: &mut Vec<Link<A>>,
    storage: A,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartList)?;
    let mut key = OwnString::new_in(storage);
    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndList => break,
            Event::StartMap => {
                let mut href = OwnString::new_in(storage);
                let mut tip: Option<OwnString<A>> = None;
                let mut note: Option<OwnString<A>> = None;
                while let Some(fev) = next_ev(r)? {
                    match fev {
                        Event::EndMap => break,
                        Event::Key(k) => {
                            decode_str_into(k, &mut key)?;
                            match key.as_str() {
                                "href" => read_string_into(r, &mut href)?,
                                "tip" => {
                                    let mut s = OwnString::new_in(storage);
                                    read_string_into(r, &mut s)?;
                                    tip = Some(s);
                                }
                                "note" => {
                                    let mut s = OwnString::new_in(storage);
                                    read_string_into(r, &mut s)?;
                                    note = Some(s);
                                }
                                _ => skip_value(r)?,
                            }
                        }
                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                            return Err(SiteError::JsonParse);
                        }
                    }
                }
                out.try_push(Link { href, tip, note }).map_err(|e| SiteError::Alloc(e.why))?;
            }
            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

fn parse_tips<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    out: &mut Vec<TipEntry<A>>,
    storage: A,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartMap)?;
    let mut fkey = OwnString::new_in(storage);
    let mut kind_s = OwnString::new_in(storage);
    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndMap => break,
            Event::Key(tkey) => {
                let mut entry_key = OwnString::new_in(storage);
                decode_str_into(tkey, &mut entry_key)?;
                expect_event(r, Event::StartMap)?;
                kind_s.clear();
                let mut title = None;
                let mut body = guard_vec_linear(Vec::new(), alloc);
                let mut rows = guard_vec_linear(Vec::new(), alloc);
                while let Some(fev) = next_ev(r)? {
                    match fev {
                        Event::EndMap => break,
                        Event::Key(k) => {
                            decode_str_into(k, &mut fkey)?;
                            match fkey.as_str() {
                                "kind" => read_string_into(r, &mut kind_s)?,
                                "title" => {
                                    let mut t = guard_vec_linear(Vec::new(), alloc);
                                    parse_word_list(r, &mut t.0, storage)?;
                                    title = Some(t);
                                }
                                "body" => parse_word_list(r, &mut body.0, storage)?,
                                "rows" => {
                                    expect_event(r, Event::StartList)?;
                                    while let Some(rev) = next_ev(r)? {
                                        match rev {
                                            Event::EndList => break,
                                            Event::StartMap => {
                                                let mut says = guard_vec_linear(Vec::new(), alloc);
                                                let mut does = guard_vec_linear(Vec::new(), alloc);
                                                while let Some(rfev) = next_ev(r)? {
                                                    match rfev {
                                                        Event::EndMap => break,
                                                        Event::Key(rk) => {
                                                            decode_str_into(rk, &mut fkey)?;
                                                            match fkey.as_str() {
                                                                "says" => parse_word_list(r, &mut says.0, storage)?,
                                                                "does" => parse_word_list(r, &mut does.0, storage)?,
                                                                _ => skip_value(r)?,
                                                            }
                                                        }
                                                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                                                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                                            return Err(SiteError::JsonParse);
                                                        }
                                                    }
                                                }
                                                append_row(&mut rows.0, TipRow {
                                                    says: dismiss_in(says),
                                                    does: dismiss_in(does),
                                                })?;
                                            }
                                            Event::EndMap | Event::Key(_) | Event::StartList | Event::Null
                                            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                                                return Err(SiteError::JsonParse);
                                            }
                                        }
                                    }
                                }
                                _ => skip_value(r)?,
                            }
                        }
                        Event::StartMap | Event::StartList | Event::EndList | Event::Null
                        | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                            return Err(SiteError::JsonParse);
                        }
                    }
                }
                let kind = if kind_s.as_str() == "rows" {
                    TipKind::Rows { rows: dismiss_in(rows) }
                } else {
                    let title = match title {
                        Some(words) => Some(dismiss_in(words)),
                        None => None,
                    };
                    TipKind::Text { title, body: dismiss_in(body) }
                };
                append_row(out, TipEntry { key: entry_key, kind })?;
            }
            Event::StartMap | Event::StartList | Event::EndList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

fn parse_scramble<A: Allocator + Copy>(
    r: &mut Reader<'_, A>,
    note_out: &mut Vec<u32>,
    tip_out: &mut Vec<u32>,
    storage: A,
) -> Result<(), SiteError> using alloc: Alloc<'_> {
    expect_event(r, Event::StartMap)?;
    let mut key = OwnString::new_in(storage);
    while let Some(ev) = next_ev(r)? {
        match ev {
            Event::EndMap => break,
            Event::Key(k) => {
                decode_str_into(k, &mut key)?;
                let target = match key.as_str() {
                    "note" => Some(&mut *note_out),
                    "tip" => Some(&mut *tip_out),
                    _ => None,
                };
                if let Some(dst) = target {
                    read_number_list(r, dst, model_integer)?;
                } else {
                    skip_value(r)?;
                }
            }
            Event::StartMap | Event::StartList | Event::EndList | Event::Null
            | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                return Err(SiteError::JsonParse);
            }
        }
    }
    Ok(())
}

fn u64_to_f32(u: u64) -> f32 {
    let hi = u32::try_from(u >> 32).unwrap_or(0);
    let lo = u32::try_from(u & 0xffff_ffff).unwrap_or(0);
    gpu::math::to_f32(hi) * 4_294_967_296.0 + gpu::math::to_f32(lo)
}

fn f64_to_f32(v: f64) -> f32 {
    let bits = v.to_bits();
    let sign = u32::try_from((bits >> 63) & 1).unwrap_or(0) << 31;
    let exp = u32::try_from((bits >> 52) & 0x7ff).unwrap_or(0);
    let frac = bits & 0x000f_ffff_ffff_ffff;
    if exp == 0x7ff {
        let nan_bit = if frac != 0 { 0x0040_0000 } else { 0 };
        return f32::from_bits(sign | 0x7f80_0000 | nan_bit);
    }
    if exp == 0 && frac == 0 {
        return f32::from_bits(sign);
    }
    let unbiased = i32::try_from(exp).unwrap_or(0) - 1023;
    let exp32 = unbiased + 127;
    if exp32 >= 255 {
        return f32::from_bits(sign | 0x7f80_0000);
    }
    if exp32 <= 0 {
        return f32::from_bits(sign);
    }
    let mant = u32::try_from(frac >> 29).unwrap_or(0);
    let round_bit = u32::try_from((frac >> 28) & 1).unwrap_or(0);
    let exp_bits = u32::try_from(exp32).unwrap_or(0) << 23;
    f32::from_bits(sign | (exp_bits + mant + round_bit))
}
