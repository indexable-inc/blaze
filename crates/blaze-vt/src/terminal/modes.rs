//! The modes a program sets with SM/RM and DECSET/DECRST, as ghostty's modes.zig lists them:
//! each a number, ANSI or DEC, with a default. One saved slot per mode (XTSAVE/XTRESTORE).

/// A mode ghostty knows (modes.zig:251).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// ANSI 2, KAM.
    DisableKeyboard,
    /// ANSI 4, IRM.
    Insert,
    /// ANSI 12, SRM (on).
    SendReceive,
    /// ANSI 20, LNM.
    Linefeed,
    /// ?1, DECCKM.
    CursorKeys,
    /// ?3, DECCOLM.
    Col132,
    /// ?4, DECSCLM.
    SlowScroll,
    /// ?5, DECSCNM.
    ReverseColors,
    /// ?6, DECOM.
    Origin,
    /// ?7, DECAWM (on).
    Wraparound,
    /// ?8, DECARM.
    Autorepeat,
    /// ?9, X10 mouse.
    MouseX10,
    /// ?12.
    CursorBlinking,
    /// ?25, DECTCEM (on).
    CursorVisible,
    /// ?40, allow DECCOLM.
    EnableMode3,
    /// ?45.
    ReverseWrap,
    /// ?47.
    AltScreenLegacy,
    /// ?66, DECNKM.
    KeypadKeys,
    /// ?67, DECBKM.
    BackarrowKey,
    /// ?69, DECLRMM.
    EnableLeftRightMargin,
    /// ?1000.
    MouseNormal,
    /// ?1002.
    MouseButton,
    /// ?1003.
    MouseAny,
    /// ?1004.
    FocusEvent,
    /// ?1005.
    MouseUtf8,
    /// ?1006.
    MouseSgr,
    /// ?1007 (on).
    MouseAlternateScroll,
    /// ?1015.
    MouseUrxvt,
    /// ?1016.
    MouseSgrPixels,
    /// ?1035 (on).
    IgnoreKeypadWithNumlock,
    /// ?1036 (on).
    AltEscPrefix,
    /// ?1039.
    AltSendsEscape,
    /// ?1045.
    ReverseWrapExtended,
    /// ?1047.
    AltScreen,
    /// ?1048.
    SaveCursor,
    /// ?1049.
    AltScreenSaveCursorClear,
    /// ?2004.
    BracketedPaste,
    /// ?2026.
    SynchronizedOutput,
    /// ?2027.
    GraphemeCluster,
    /// ?2031.
    ReportColorScheme,
    /// ?2048.
    InBandSizeReports,
}

/// Every mode: itself, its number, whether it is ANSI, its default.
pub const MODES: [(Mode, u16, bool, bool); 41] = [
    Mode::DisableKeyboard.entry(),
    Mode::Insert.entry(),
    Mode::SendReceive.entry(),
    Mode::Linefeed.entry(),
    Mode::CursorKeys.entry(),
    Mode::Col132.entry(),
    Mode::SlowScroll.entry(),
    Mode::ReverseColors.entry(),
    Mode::Origin.entry(),
    Mode::Wraparound.entry(),
    Mode::Autorepeat.entry(),
    Mode::MouseX10.entry(),
    Mode::CursorBlinking.entry(),
    Mode::CursorVisible.entry(),
    Mode::EnableMode3.entry(),
    Mode::ReverseWrap.entry(),
    Mode::AltScreenLegacy.entry(),
    Mode::KeypadKeys.entry(),
    Mode::BackarrowKey.entry(),
    Mode::EnableLeftRightMargin.entry(),
    Mode::MouseNormal.entry(),
    Mode::MouseButton.entry(),
    Mode::MouseAny.entry(),
    Mode::FocusEvent.entry(),
    Mode::MouseUtf8.entry(),
    Mode::MouseSgr.entry(),
    Mode::MouseAlternateScroll.entry(),
    Mode::MouseUrxvt.entry(),
    Mode::MouseSgrPixels.entry(),
    Mode::IgnoreKeypadWithNumlock.entry(),
    Mode::AltEscPrefix.entry(),
    Mode::AltSendsEscape.entry(),
    Mode::ReverseWrapExtended.entry(),
    Mode::AltScreen.entry(),
    Mode::SaveCursor.entry(),
    Mode::AltScreenSaveCursorClear.entry(),
    Mode::BracketedPaste.entry(),
    Mode::SynchronizedOutput.entry(),
    Mode::GraphemeCluster.entry(),
    Mode::ReportColorScheme.entry(),
    Mode::InBandSizeReports.entry(),
];

impl Mode {
    /// The mode numbered `value` (ANSI or DEC), if ghostty knows it (modes.zig `modeFromInt`).
    pub fn from_int(value: u16, ansi: bool) -> Option<Mode> {
        MODES.iter().find(|m| m.1 == value && m.2 == ansi).map(|m| m.0)
    }

    /// Bit position, wire number, ANSI flag and default.
    const fn properties(self) -> (u32, u16, bool, bool) {
        match self {
            Self::DisableKeyboard => (0, 2, true, false),
            Self::Insert => (1, 4, true, false),
            Self::SendReceive => (2, 12, true, true),
            Self::Linefeed => (3, 20, true, false),
            Self::CursorKeys => (4, 1, false, false),
            Self::Col132 => (5, 3, false, false),
            Self::SlowScroll => (6, 4, false, false),
            Self::ReverseColors => (7, 5, false, false),
            Self::Origin => (8, 6, false, false),
            Self::Wraparound => (9, 7, false, true),
            Self::Autorepeat => (10, 8, false, false),
            Self::MouseX10 => (11, 9, false, false),
            Self::CursorBlinking => (12, 12, false, false),
            Self::CursorVisible => (13, 25, false, true),
            Self::EnableMode3 => (14, 40, false, false),
            Self::ReverseWrap => (15, 45, false, false),
            Self::AltScreenLegacy => (16, 47, false, false),
            Self::KeypadKeys => (17, 66, false, false),
            Self::BackarrowKey => (18, 67, false, false),
            Self::EnableLeftRightMargin => (19, 69, false, false),
            Self::MouseNormal => (20, 1000, false, false),
            Self::MouseButton => (21, 1002, false, false),
            Self::MouseAny => (22, 1003, false, false),
            Self::FocusEvent => (23, 1004, false, false),
            Self::MouseUtf8 => (24, 1005, false, false),
            Self::MouseSgr => (25, 1006, false, false),
            Self::MouseAlternateScroll => (26, 1007, false, true),
            Self::MouseUrxvt => (27, 1015, false, false),
            Self::MouseSgrPixels => (28, 1016, false, false),
            Self::IgnoreKeypadWithNumlock => (29, 1035, false, true),
            Self::AltEscPrefix => (30, 1036, false, true),
            Self::AltSendsEscape => (31, 1039, false, false),
            Self::ReverseWrapExtended => (32, 1045, false, false),
            Self::AltScreen => (33, 1047, false, false),
            Self::SaveCursor => (34, 1048, false, false),
            Self::AltScreenSaveCursorClear => (35, 1049, false, false),
            Self::BracketedPaste => (36, 2004, false, false),
            Self::SynchronizedOutput => (37, 2026, false, false),
            Self::GraphemeCluster => (38, 2027, false, false),
            Self::ReportColorScheme => (39, 2031, false, false),
            Self::InBandSizeReports => (40, 2048, false, false),
        }
    }

    const fn entry(self) -> (Self, u16, bool, bool) {
        let (_, number, ansi, default) = self.properties();
        (self, number, ansi, default)
    }

    pub const fn bit(self) -> u64 {
        1 << self.properties().0
    }

    pub fn value(self) -> u16 {
        self.properties().1
    }

    pub fn is_ansi(self) -> bool {
        self.properties().2
    }
}

/// The modes' values, saved values and defaults, a bit each.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ModeState {
    values: u64,
    saved: u64,
    defaults: u64,
}

impl ModeState {
    /// Every mode at its default, with `grapheme_cluster` (2027) as the caller chose.
    pub fn new(grapheme_cluster: bool) -> ModeState {
        let mut defaults = 0;
        for (m, _, _, d) in MODES {
            if d {
                defaults |= m.bit();
            }
        }
        if grapheme_cluster {
            defaults |= Mode::GraphemeCluster.bit();
        }
        ModeState { values: defaults, saved: defaults, defaults }
    }

    pub fn get(&self, m: Mode) -> bool {
        self.values & m.bit() != 0
    }

    pub fn set(&mut self, m: Mode, on: bool) {
        if on {
            self.values |= m.bit();
        } else {
            self.values &= !m.bit();
        }
    }

    /// XTSAVE.
    pub fn save(&mut self, m: Mode) {
        self.saved = (self.saved & !m.bit()) | (self.values & m.bit());
    }

    /// XTRESTORE: the saved value, set (modes.zig `restore`).
    pub fn restore(&mut self, m: Mode) -> bool {
        let v = self.saved & m.bit() != 0;
        self.set(m, v);
        v
    }

    /// Every mode to its default, the saved values too (modes.zig `reset`).
    pub fn reset(&mut self) {
        self.values = self.defaults;
        self.saved = self.defaults;
    }
}

/// The mouse tracking mode and report format live with their encoder.
pub use crate::input::mouse::{MouseEvents, MouseFormat};
