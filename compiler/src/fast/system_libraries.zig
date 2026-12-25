//! Libraries of a Linux system that a program may load and nobody compiles along, because they talk to a service or
//! a driver of that machine. `pkg-config` answers from here, and an image names the file. Nothing here reads the
//! machine that builds. Design: `design/outside.md`, "Libraries of the system".
//!
//! A row is here only if the library has had one file name for many years. `version` is the oldest that a promised
//! system has (glibc 2.34 or newer): a script learns from it which functions it may use. It is the lowest of what
//! Ubuntu 22.04 (archive.ubuntu.com, jammy), Debian 12 (deb.debian.org, bookworm) and Enterprise Linux 9.0
//! (vault.almalinux.org/9.0, BaseOS and AppStream) had at their release.
//! `file` is the SONAME and `versions` the symbol versions of those same packages. What each project says about the
//! name is above its row. `link` and `with` are `Libs` and the public `Requires` of its `.pc` file.

const std = @import("std");
const S = []const u8;
const mem = std.mem;

pub const Library = struct {
    /// For `pkg-config`.
    name: S,
    version: S,
    /// For `#[link]`, `rustc-link-lib` and `-l`.
    link: S,
    /// For the loader.
    file: S,
    /// Other rows that `pkg-config --libs` lists too, by `link`.
    with: []const S = &.{},
    /// How the exported names start. One that ends in a small letter is a whole word: `gl` is not in `glob`.
    starts: []const S = &.{},
    /// Exported names that the start alone gives to another row, each after a space.
    names: S = "",
    /// Every name that this version exports, without the first of `starts`. Empty: nobody wrote them down.
    exports: S = "",
    /// Folders and files, as a source includes them. No system has them because a program was built.
    headers: []const S,
    /// Functions with an older version of another meaning. The loader gives a program that names no version the oldest.
    versions: []const Versioned = &.{},

    const Versioned = struct { version: S, start: S, names: S };

    /// How well the name fits this row. 0: it is not its name.
    fn fits(l: Library, symbol: S) usize {
        if (listed(l.names, symbol)) return std.math.maxInt(usize);
        var best: usize = 0;
        for (l.starts) |start| {
            const rest = mem.cutPrefix(u8, symbol, start) orelse continue;
            if (rest.len == 0 or std.ascii.isLower(start[start.len - 1]) and !std.ascii.isUpper(rest[0])) continue;
            best = @max(best, start.len);
        }
        return best;
    }

    /// Whether a program can take the name from here. Null: the row does not say.
    pub fn has(l: Library, symbol: S) ?bool {
        if (l.exports.len == 0 or l.fits(symbol) == 0) return null;
        return listed(l.exports, mem.cutPrefix(u8, symbol, l.starts[0]) orelse return null);
    }

    /// The version that a header means, if the loader would choose another.
    pub fn meant(l: Library, symbol: S) ?S {
        for (l.versions) |v| if (mem.cutPrefix(u8, symbol, v.start)) |rest| if (listed(v.names, rest)) return v.version;
        return null;
    }
};

fn listed(names: S, name: S) bool {
    var it = mem.tokenizeAny(u8, names, " \n");
    while (it.next()) |one| if (mem.eql(u8, one, name)) return true;
    return false;
}

pub const table = [_]Library{
    // alsa-lib, `src/Makefile.am`: `-version-info $(COMPATNUM)`, 2 since 0.9 of 2002. The second versions are those of
    // `pcm/pcm.c` ("for the backward compatibility") and of `src/Versions.in`: before 0.9.0rc4 these functions
    // returned the value that they now write through a pointer.
    .{
        .name = "alsa",
        .version = "1.2.6.1",
        .link = "asound",
        .file = "libasound.so.2",
        .starts = &.{ "snd_", "_snd_" },
        .headers = &.{ "alsa/", "asoundlib.h", "sys/asoundlib.h" },
        .versions = &.{
            .{
                .version = "ALSA_0.9.0rc4",
                .start = "snd_pcm_hw_params_",
                .names = "get_access get_buffer_size get_buffer_size_max get_buffer_size_min get_buffer_time get_buffer_time_max get_buffer_time_min get_channels get_channels_max get_channels_min get_format get_period_size get_period_size_max get_period_size_min get_period_time get_period_time_max get_period_time_min get_periods get_periods_max get_periods_min get_rate get_rate_max get_rate_min get_subformat get_tick_time get_tick_time_max get_tick_time_min set_access_first set_access_last set_buffer_size_first set_buffer_size_last set_buffer_size_near set_buffer_time_first set_buffer_time_last set_buffer_time_near set_channels_first set_channels_last set_channels_near set_format_first set_format_last set_period_size_first set_period_size_last set_period_size_near set_period_time_first set_period_time_last set_period_time_near set_periods_first set_periods_last set_periods_near set_rate_first set_rate_last set_rate_near set_subformat_first set_subformat_last set_tick_time_first set_tick_time_last set_tick_time_near",
            },
            .{
                .version = "ALSA_0.9.0rc4",
                .start = "snd_pcm_sw_params_",
                .names = "get_avail_min get_silence_size get_silence_threshold get_sleep_min get_start_threshold get_stop_threshold get_tstamp_mode get_xfer_align",
            },
            .{ .version = "ALSA_1.1.6", .start = "snd_", .names = "dlopen" },
        },
    },
    // systemd, `meson.build`: `libudev_version = '1.7.x'`, so 1 since 183 of 2012.
    .{
        .name = "libudev",
        .version = "249",
        .link = "udev",
        .file = "libudev.so.1",
        .starts = &.{"udev_"},
        .exports = udev,
        .headers = &.{"libudev.h"},
    },
    // libxkbcommon, `meson.build`: `version: '0.0.0'` for the library, so 0 from its start in 2012.
    .{
        .name = "xkbcommon",
        .version = "1.0.3",
        .link = "xkbcommon",
        .file = "libxkbcommon.so.0",
        .starts = &.{"xkb_"},
        .headers = &.{
            "xkbcommon/xkbcommon.h",         "xkbcommon/xkbcommon-compat.h", "xkbcommon/xkbcommon-compose.h",
            "xkbcommon/xkbcommon-keysyms.h", "xkbcommon/xkbcommon-names.h",
        },
    },
    // wayland, `src/meson.build`, `cursor/meson.build` and `egl/meson.build`. The last came from Mesa and kept its 1
    // and its version, 18.1.0.
    .{
        .name = "wayland-client",
        .version = "1.19.0",
        .link = "wayland-client",
        .file = "libwayland-client.so.0",
        .starts = &.{"wl_"},
        .headers = &.{
            "wayland-client.h", "wayland-client-core.h", "wayland-client-protocol.h",
            "wayland-util.h",   "wayland-version.h",
        },
    },
    .{
        .name = "wayland-cursor",
        .version = "1.19.0",
        .link = "wayland-cursor",
        .file = "libwayland-cursor.so.0",
        .starts = &.{"wl_cursor_"},
        .headers = &.{"wayland-cursor.h"},
    },
    .{
        .name = "wayland-egl",
        .version = "18.1.0",
        .link = "wayland-egl",
        .file = "libwayland-egl.so.1",
        .with = &.{"wayland-client"},
        .starts = &.{"wl_egl_"},
        .headers = &.{ "wayland-egl.h", "wayland-egl-core.h" },
    },
    // X.Org, `src/Makefile.am` of each: `-version-number 6:4:0` or alike. The numbers are those of X11R6.
    .{
        .name = "x11",
        .version = "1.7.0",
        .link = "X11",
        .file = "libX11.so.6",
        .starts = &.{ "X", "_X" },
        .headers = &.{
            "X11/ImUtil.h",  "X11/XKBlib.h",     "X11/Xcms.h",
            "X11/Xlib.h",    "X11/XlibConf.h",   "X11/Xlibint.h",
            "X11/Xlocale.h", "X11/Xregion.h",    "X11/Xresource.h",
            "X11/Xutil.h",   "X11/cursorfont.h", "X11/extensions/XKBgeom.h",
        },
    },
    .{
        .name = "x11-xcb",
        .version = "1.7.0",
        .link = "X11-xcb",
        .file = "libX11-xcb.so.1",
        .with = &.{ "X11", "xcb" },
        .names = "XGetXCBConnection XSetEventQueueOwner",
        .headers = &.{"X11/Xlib-xcb.h"},
    },
    .{
        .name = "xcb",
        .version = "1.13.1",
        .link = "xcb",
        .file = "libxcb.so.1",
        .starts = &.{"xcb_"},
        .headers = &.{ "xcb/bigreq.h", "xcb/xc_misc.h", "xcb/xcb.h", "xcb/xcbext.h", "xcb/xproto.h" },
    },
    .{
        .name = "xcursor",
        .version = "1.2.0",
        .link = "Xcursor",
        .file = "libXcursor.so.1",
        .starts = &.{"Xcursor"},
        .headers = &.{"X11/Xcursor/"},
    },
    // Its names look like those of libX11, which has `XInternAtom` and `XGetDefault`. These are all of 1.8 (2021), the
    // last that brought new ones.
    .{
        .name = "xi",
        .version = "1.7.10",
        .link = "Xi",
        .file = "libXi.so.6",
        .names = "XAllowDeviceEvents XChangeDeviceControl XChangeDeviceDontPropagateList XChangeDeviceKeyMapping XChangeDeviceProperty XChangeFeedbackControl XChangeKeyboardDevice XChangePointerDevice XCloseDevice XDeleteDeviceProperty XDeviceBell XFreeDeviceControl XFreeDeviceList XFreeDeviceMotionEvents XFreeDeviceState XFreeFeedbackList XGetDeviceButtonMapping XGetDeviceControl XGetDeviceDontPropagateList XGetDeviceFocus XGetDeviceKeyMapping XGetDeviceModifierMapping XGetDeviceMotionEvents XGetDeviceProperty XGetExtensionVersion XGetFeedbackControl XGetSelectedExtensionEvents XGrabDevice XGrabDeviceButton XGrabDeviceKey XIAllowEvents XIAllowTouchEvents XIBarrierReleasePointer XIBarrierReleasePointers XIChangeHierarchy XIChangeProperty XIDefineCursor XIDeleteProperty XIFreeDeviceInfo XIGetClientPointer XIGetFocus XIGetProperty XIGetSelectedEvents XIGrabButton XIGrabDevice XIGrabEnter XIGrabFocusIn XIGrabKeycode XIGrabPinchGestureBegin XIGrabSwipeGestureBegin XIGrabTouchBegin XIListProperties XIQueryDevice XIQueryPointer XIQueryVersion XISelectEvents XISetClientPointer XISetFocus XIUndefineCursor XIUngrabButton XIUngrabDevice XIUngrabEnter XIUngrabFocusIn XIUngrabKeycode XIUngrabPinchGestureBegin XIUngrabSwipeGestureBegin XIUngrabTouchBegin XIWarpPointer XListDeviceProperties XListInputDevices XOpenDevice XQueryDeviceState XSelectExtensionEvent XSendExtensionEvent XSetDeviceButtonMapping XSetDeviceFocus XSetDeviceMode XSetDeviceModifierMapping XSetDeviceValuators XUngrabDevice XUngrabDeviceButton XUngrabDeviceKey",
        .headers = &.{ "X11/extensions/XInput.h", "X11/extensions/XInput2.h" },
    },
    .{
        .name = "xrandr",
        .version = "1.5.2",
        .link = "Xrandr",
        .file = "libXrandr.so.2",
        .starts = &.{"XRR"},
        .headers = &.{"X11/extensions/Xrandr.h"},
    },
    // The Linux OpenGL ABI (registry.khronos.org/OpenGL/ABI) names libGL.so.1, and libglvnd keeps both names for
    // every driver. The versions are those of the interfaces, which their `.pc` files have too.
    .{
        .name = "egl",
        .version = "1.5",
        .link = "EGL",
        .file = "libEGL.so.1",
        .starts = &.{"egl"},
        .headers = &.{"EGL/"},
    },
    .{
        .name = "gl",
        .version = "1.2",
        .link = "GL",
        .file = "libGL.so.1",
        .starts = &.{"gl"},
        .headers = &.{ "GL/gl.h", "GL/glcorearb.h", "GL/glext.h", "GL/glx.h", "GL/glxext.h" },
    },
    // dbus, `configure.ac`: `LT_CURRENT - LT_AGE` is 3 since 1.0 of 2006.
    .{
        .name = "dbus-1",
        .version = "1.12.20",
        .link = "dbus-1",
        .file = "libdbus-1.so.3",
        .starts = &.{"dbus_"},
        .headers = &.{"dbus/"},
    },
    // Vulkan-Loader, "Architecture of the Vulkan Loader Interfaces": an application on Linux loads libvulkan.so.1.
    .{
        .name = "vulkan",
        .version = "1.3.204",
        .link = "vulkan",
        .file = "libvulkan.so.1",
        .starts = &.{"vk"},
        .headers = &.{ "vulkan/", "vk_video/" },
    },
};

/// systemd, `src/libudev/libudev.sym`: the newest version there, LIBUDEV_247, added the last one.
const udev =
    \\device_get_action device_get_current_tags_list_entry device_get_devlinks_list_entry device_get_devnode
    \\device_get_devnum device_get_devpath device_get_devtype device_get_driver device_get_is_initialized
    \\device_get_parent device_get_parent_with_subsystem_devtype device_get_properties_list_entry
    \\device_get_property_value device_get_seqnum device_get_subsystem device_get_sysattr_list_entry
    \\device_get_sysattr_value device_get_sysname device_get_sysnum device_get_syspath device_get_tags_list_entry
    \\device_get_udev device_get_usec_since_initialized device_has_current_tag device_has_tag
    \\device_new_from_device_id device_new_from_devnum device_new_from_environment device_new_from_subsystem_sysname
    \\device_new_from_syspath device_ref device_set_sysattr_value device_unref enumerate_add_match_is_initialized
    \\enumerate_add_match_parent enumerate_add_match_property enumerate_add_match_subsystem
    \\enumerate_add_match_sysattr enumerate_add_match_sysname enumerate_add_match_tag enumerate_add_nomatch_subsystem
    \\enumerate_add_nomatch_sysattr enumerate_add_syspath enumerate_get_list_entry enumerate_get_udev enumerate_new
    \\enumerate_ref enumerate_scan_devices enumerate_scan_subsystems enumerate_unref get_log_priority get_userdata
    \\hwdb_get_properties_list_entry hwdb_new hwdb_ref hwdb_unref list_entry_get_by_name list_entry_get_name
    \\list_entry_get_next list_entry_get_value monitor_enable_receiving monitor_filter_add_match_subsystem_devtype
    \\monitor_filter_add_match_tag monitor_filter_remove monitor_filter_update monitor_get_fd monitor_get_udev
    \\monitor_new_from_netlink monitor_receive_device monitor_ref monitor_set_receive_buffer_size monitor_unref new
    \\queue_flush queue_get_fd queue_get_kernel_seqnum queue_get_queue_is_empty queue_get_queued_list_entry
    \\queue_get_seqnum_is_finished queue_get_seqnum_sequence_is_finished queue_get_udev queue_get_udev_is_active
    \\queue_get_udev_seqnum queue_new queue_ref queue_unref ref set_log_fn set_log_priority set_userdata unref
    \\util_encode_string
;

/// By the name for a linker.
pub fn linked(name: S) ?*const Library {
    for (&table) |*l| if (mem.eql(u8, l.link, name)) return l;
    return null;
}

pub fn ofFile(file: S) ?*const Library {
    for (&table) |*l| if (mem.eql(u8, l.file, file)) return l;
    return null;
}

/// Whose header it is, as a source includes it.
pub fn ofHeader(path: S) ?*const Library {
    for (&table) |*l| {
        for (l.headers) |h| {
            if (if (mem.endsWith(u8, h, "/")) mem.startsWith(u8, path, h) else mem.eql(u8, path, h)) return l;
        }
    }
    return null;
}

/// Which of the libraries that a program asked for has a name that says no library. `files` are of rows here.
pub fn owner(files: []const S, symbol: S) ?*const Library {
    var best: ?*const Library = null;
    var most: usize = 0;
    for (files) |file| {
        const l = ofFile(file) orelse continue;
        const fit = l.fits(symbol);
        if (fit > most) {
            most = fit;
            best = l;
        }
    }
    return best;
}

test "fast.system libraries a name belongs to one of those that a program asked for" {
    const t = std.testing;
    var all: [table.len]S = undefined;
    for (&all, table) |*file, l| file.* = l.file;
    for ([_][2]S{
        .{ "snd_pcm_open", "alsa" },
        .{ "udev_new", "libudev" },
        .{ "wl_display_connect", "wayland-client" },
        .{ "wl_cursor_theme_load", "wayland-cursor" },
        .{ "wl_egl_window_create", "wayland-egl" },
        .{ "XInternAtom", "x11" },
        .{ "XkbSetDetectableAutoRepeat", "x11" },
        .{ "XGetXCBConnection", "x11-xcb" },
        .{ "XIQueryVersion", "xi" },
        .{ "XOpenDevice", "xi" },
        .{ "XRRGetScreenResources", "xrandr" },
        .{ "XcursorLibraryLoadCursor", "xcursor" },
        .{ "xcb_connect", "xcb" },
        .{ "glXGetProcAddress", "gl" },
        .{ "eglInitialize", "egl" },
        .{ "vkCreateInstance", "vulkan" },
    }) |case| try t.expectEqualStrings(case[1], owner(&all, case[0]).?.name);
    for ([_]S{ "glob", "globfree64", "vkprintf", "read", "snd", "snd_", "_exit" }) |name| {
        try t.expectEqual(null, owner(&all, name));
    }
    // What nobody asked for has no names.
    try t.expectEqual(null, owner(&.{"libX11.so.6"}, "snd_pcm_open"));
    try t.expectEqualStrings("x11", owner(&.{"libX11.so.6"}, "XOpenDevice").?.name);
}

test "fast.system libraries a row says what its library exports" {
    const t = std.testing;
    const l = linked("udev").?;
    try t.expectEqual(true, l.has("udev_hwdb_new"));
    try t.expectEqual(true, l.has("udev_new"));
    try t.expectEqual(false, l.has("udev_never"));
    try t.expectEqual(null, l.has("read"));
    try t.expectEqual(null, linked("asound").?.has("snd_pcm_open"));
}

test "fast.system libraries a header names its library" {
    const t = std.testing;
    try t.expectEqualStrings("alsa", ofHeader("alsa/asoundlib.h").?.name);
    try t.expectEqualStrings("xi", ofHeader("X11/extensions/XInput2.h").?.name);
    for ([_]S{ "X11/extensions/shape.h", "xkbcommon/xkbcommon-x11.h", "xcb/randr.h", "stdio.h", "alsa" }) |path| {
        try t.expectEqual(null, ofHeader(path));
    }
}

test "fast.system libraries every row is whole and has names of its own" {
    const t = std.testing;
    for (&table, 0..) |*l, i| {
        try t.expect(l.starts.len != 0 or l.names.len != 0);
        try t.expect(l.version.len != 0 and l.headers.len != 0);
        // `Import` spells them with `!` and `?`.
        try t.expect(mem.startsWith(u8, l.file, "lib") and mem.findAny(u8, l.file, "/!? ") == null);
        const after = mem.cutPrefix(u8, l.file[3..], l.link).?;
        try t.expect(mem.startsWith(u8, after, ".so."));
        _ = try std.fmt.parseInt(u8, after[4..], 10);
        for (l.with) |name| try t.expect(linked(name) != null);
        for (table[0..i]) |other| try t.expect(!mem.eql(u8, other.name, l.name) and !mem.eql(u8, other.link, l.link));
    }
    const alsa = linked("asound").?;
    try t.expectEqualStrings("ALSA_0.9.0rc4", alsa.meant("snd_pcm_hw_params_set_rate_near").?);
    for ([_]S{ "snd_pcm_hw_params_set_rate", "snd_pcm_hw_params_set_access", "snd_pcm_open" }) |name| {
        try t.expectEqual(null, alsa.meant(name));
    }
}
