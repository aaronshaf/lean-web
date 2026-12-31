//! How the release was built: which macros its compiler was given, and where its headers are. `node.gyp`, `node.gypi` and `common.gypi` say so
//! for a target; the program prints what was chosen as `process.config`.

/// A library of C that Node is built with. Its `.gyp` says which files a target compiles, and with which macros and headers.
pub struct Library {
    /// The name of its Lean, below `Node.Gen`.
    pub module: &'static str,
    pub folder: &'static str,
    /// The files, from the folder on.
    pub files: &'static [&'static str],
    pub defines: &'static [&'static str],
    pub includes: &'static [&'static str],
}

impl Library {
    /// The module of a file: `Session` for `nghttp2_session.c`, `HelperHeader` for `nghttp2_helper.h`. What is of no file is what calls through pointers.
    pub fn module_of(&self, file: &str) -> String {
        let Some((name, kind)) = file.rsplit('/').next().unwrap_or(file).rsplit_once('.') else {
            return "ByPointer".to_string();
        };
        let own = self.module.to_lowercase();
        let name = name.strip_prefix(&format!("{own}_")).unwrap_or(name);
        let name: String =
            name.split('_').filter(|w| !w.is_empty()).map(|w| w[..1].to_uppercase() + &w[1..]).collect();
        if kind == "h" { format!("{name}Header") } else { name }
    }
}

/// The other sources that are read with Node's own: what a target of `deps` compiles for Linux.
pub const SOURCES: &[&str] = &[
    "deps/uv/src/fs-poll.c",
    "deps/uv/src/idna.c",
    "deps/uv/src/inet.c",
    "deps/uv/src/random.c",
    "deps/uv/src/strscpy.c",
    "deps/uv/src/strtok.c",
    "deps/uv/src/thread-common.c",
    "deps/uv/src/threadpool.c",
    "deps/uv/src/timer.c",
    "deps/uv/src/uv-common.c",
    "deps/uv/src/uv-data-getter-setters.c",
    "deps/uv/src/version.c",
    "deps/uv/src/unix/async.c",
    "deps/uv/src/unix/core.c",
    "deps/uv/src/unix/dl.c",
    "deps/uv/src/unix/fs.c",
    "deps/uv/src/unix/getaddrinfo.c",
    "deps/uv/src/unix/getnameinfo.c",
    "deps/uv/src/unix/loop-watcher.c",
    "deps/uv/src/unix/loop.c",
    "deps/uv/src/unix/pipe.c",
    "deps/uv/src/unix/poll.c",
    "deps/uv/src/unix/process.c",
    "deps/uv/src/unix/random-devurandom.c",
    "deps/uv/src/unix/signal.c",
    "deps/uv/src/unix/stream.c",
    "deps/uv/src/unix/tcp.c",
    "deps/uv/src/unix/thread.c",
    "deps/uv/src/unix/tty.c",
    "deps/uv/src/unix/udp.c",
    "deps/uv/src/unix/linux.c",
    "deps/uv/src/unix/procfs-exepath.c",
    "deps/uv/src/unix/proctitle.c",
    "deps/uv/src/unix/random-getrandom.c",
    "deps/uv/src/unix/random-sysctl-linux.c",
    "deps/nbytes/src/nbytes.cpp",
    "deps/cares/src/lib/ares_addrinfo2hostent.c",
    "deps/cares/src/lib/ares_addrinfo_localhost.c",
    "deps/cares/src/lib/ares_android.c",
    "deps/cares/src/lib/ares_cancel.c",
    "deps/cares/src/lib/ares_close_sockets.c",
    "deps/cares/src/lib/ares_conn.c",
    "deps/cares/src/lib/ares_cookie.c",
    "deps/cares/src/lib/ares_data.c",
    "deps/cares/src/lib/ares_destroy.c",
    "deps/cares/src/lib/ares_free_hostent.c",
    "deps/cares/src/lib/ares_free_string.c",
    "deps/cares/src/lib/ares_freeaddrinfo.c",
    "deps/cares/src/lib/ares_getaddrinfo.c",
    "deps/cares/src/lib/ares_getenv.c",
    "deps/cares/src/lib/ares_gethostbyaddr.c",
    "deps/cares/src/lib/ares_gethostbyname.c",
    "deps/cares/src/lib/ares_getnameinfo.c",
    "deps/cares/src/lib/ares_hosts_file.c",
    "deps/cares/src/lib/ares_init.c",
    "deps/cares/src/lib/ares_library_init.c",
    "deps/cares/src/lib/ares_metrics.c",
    "deps/cares/src/lib/ares_options.c",
    "deps/cares/src/lib/ares_parse_into_addrinfo.c",
    "deps/cares/src/lib/ares_process.c",
    "deps/cares/src/lib/ares_qcache.c",
    "deps/cares/src/lib/ares_query.c",
    "deps/cares/src/lib/ares_search.c",
    "deps/cares/src/lib/ares_send.c",
    "deps/cares/src/lib/ares_set_socket_functions.c",
    "deps/cares/src/lib/ares_socket.c",
    "deps/cares/src/lib/ares_sortaddrinfo.c",
    "deps/cares/src/lib/ares_strerror.c",
    "deps/cares/src/lib/ares_sysconfig.c",
    "deps/cares/src/lib/ares_sysconfig_files.c",
    "deps/cares/src/lib/ares_sysconfig_mac.c",
    "deps/cares/src/lib/ares_sysconfig_win.c",
    "deps/cares/src/lib/ares_timeout.c",
    "deps/cares/src/lib/ares_update_servers.c",
    "deps/cares/src/lib/ares_version.c",
    "deps/cares/src/lib/dsa/ares_array.c",
    "deps/cares/src/lib/dsa/ares_htable.c",
    "deps/cares/src/lib/dsa/ares_htable_asvp.c",
    "deps/cares/src/lib/dsa/ares_htable_dict.c",
    "deps/cares/src/lib/dsa/ares_htable_strvp.c",
    "deps/cares/src/lib/dsa/ares_htable_szvp.c",
    "deps/cares/src/lib/dsa/ares_htable_vpstr.c",
    "deps/cares/src/lib/dsa/ares_htable_vpvp.c",
    "deps/cares/src/lib/dsa/ares_llist.c",
    "deps/cares/src/lib/dsa/ares_slist.c",
    "deps/cares/src/lib/event/ares_event_configchg.c",
    "deps/cares/src/lib/event/ares_event_epoll.c",
    "deps/cares/src/lib/event/ares_event_kqueue.c",
    "deps/cares/src/lib/event/ares_event_poll.c",
    "deps/cares/src/lib/event/ares_event_select.c",
    "deps/cares/src/lib/event/ares_event_thread.c",
    "deps/cares/src/lib/event/ares_event_wake_pipe.c",
    "deps/cares/src/lib/event/ares_event_win32.c",
    "deps/cares/src/lib/inet_net_pton.c",
    "deps/cares/src/lib/inet_ntop.c",
    "deps/cares/src/lib/legacy/ares_create_query.c",
    "deps/cares/src/lib/legacy/ares_expand_name.c",
    "deps/cares/src/lib/legacy/ares_expand_string.c",
    "deps/cares/src/lib/legacy/ares_fds.c",
    "deps/cares/src/lib/legacy/ares_getsock.c",
    "deps/cares/src/lib/legacy/ares_parse_a_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_aaaa_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_caa_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_mx_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_naptr_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_ns_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_ptr_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_soa_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_srv_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_txt_reply.c",
    "deps/cares/src/lib/legacy/ares_parse_uri_reply.c",
    "deps/cares/src/lib/record/ares_dns_mapping.c",
    "deps/cares/src/lib/record/ares_dns_multistring.c",
    "deps/cares/src/lib/record/ares_dns_name.c",
    "deps/cares/src/lib/record/ares_dns_parse.c",
    "deps/cares/src/lib/record/ares_dns_record.c",
    "deps/cares/src/lib/record/ares_dns_write.c",
    "deps/cares/src/lib/str/ares_buf.c",
    "deps/cares/src/lib/str/ares_str.c",
    "deps/cares/src/lib/str/ares_strsplit.c",
    "deps/cares/src/lib/util/ares_iface_ips.c",
    "deps/cares/src/lib/util/ares_math.c",
    "deps/cares/src/lib/util/ares_rand.c",
    "deps/cares/src/lib/util/ares_threads.c",
    "deps/cares/src/lib/util/ares_timeval.c",
    "deps/cares/src/lib/util/ares_uri.c",
    "deps/cares/src/lib/windows_port.c",
    "deps/histogram/src/hdr_histogram.c",
    "deps/uvwasi/src/clocks.c",
    "deps/uvwasi/src/fd_table.c",
    "deps/uvwasi/src/path_resolver.c",
    "deps/uvwasi/src/poll_oneoff.c",
    "deps/uvwasi/src/sync_helpers.c",
    "deps/uvwasi/src/uv_mapping.c",
    "deps/uvwasi/src/uvwasi.c",
    "deps/uvwasi/src/wasi_rights.c",
    "deps/uvwasi/src/wasi_serdes.c",
    "deps/merve/merve.cpp",
    "deps/ncrypto/ncrypto.cc",
    "deps/ncrypto/engine.cc",
];

/// Whether a file of `src/` has nothing that `node::Start` leads to in the release for Linux: what is for another system or processor, another program, or what spec 021 FR21 refuses.
pub fn is_no_program(name: &str) -> bool {
    ["src/ffi/", "src/inspector", "src/tracing/", "src/large_pages/", "src/res/"]
        .iter()
        .any(|folder| name.starts_with(folder))
        || [
            "src/json_utils.cc",
            "src/node_ffi.cc",
            "src/node_main.cc",
            "src/node_metadata.cc",
            "src/node_sea.cc",
            "src/node_sea_bin.cc",
            "src/node_snapshotable.cc",
        ]
        .contains(&name)
        || name.starts_with("src/node_report")
}

/// What Node's own C++ and the C++ beside it is compiled with: `node.gyp`, target `libnode`, and `node.gypi`.
pub const FOR_NODE: &[&str] = &[
    "NODE_ARCH=\"x64\"",
    "NODE_PLATFORM=\"linux\"",
    "NODE_WANT_INTERNALS=1",
    "NODE_ARCHITECTURE=\"x64\"",
    "__POSIX__",
    "NODE_USE_V8_PLATFORM=1",
    "NODE_HAVE_I18N_SUPPORT=1",
    "NODE_BUNDLED_ZLIB",
    "NODE_BUNDLED_ZSTD",
    "HAVE_OPENSSL=1",
    "HAVE_INSPECTOR=1",
    "HAVE_AMARO=1",
    "HAVE_SQLITE=1",
    "HAVE_FFI=1",
    "NODE_SHARED_FFI=0",
    "HAVE_LIEF=1",
    "NODE_OPENSSL_CONF_NAME=nodejs_conf",
    "NODE_RELEASE_URLBASE=\"https://nodejs.org/download/release/\"",
    "NODE_OPENSSL_SYSTEM_CERT_PATH=\"\"",
    "ICU_NO_USER_DATA_OVERRIDE",
    "V8_ENABLE_WEBASSEMBLY=1",
    "V8_INTL_SUPPORT=1",
    "OPENSSL_NO_QUIC=1",
    "OPENSSL_API_COMPAT=0x10100000L",
    "SQLITE_ENABLE_SESSION=1",
    "SQLITE_ENABLE_PREUPDATE_HOOK=1",
    "_GNU_SOURCE",
];

/// Where its headers are.
pub const HEADERS: &[&str] = &[
    "src",
    "deps/v8/include",
    "deps/uv/include",
    "deps/ncrypto",
    "deps/merve",
    "deps/nbytes/include",
    "deps/histogram/include",
    "deps/nghttp2/lib/includes",
    "deps/cares/include",
    "deps/cares/src/lib",
    "deps/cares/config/linux",
    "deps/llhttp/include",
    "deps/uvwasi/include",
    "deps/zlib",
    "deps/brotli/c/include",
    "deps/zstd/lib",
    "deps/openssl/config/archs/linux-x86_64/asm/include",
    "deps/openssl/openssl/include",
    "deps/sqlite",
    "deps/simdjson",
    "deps/v8/third_party/simdutf",
    "deps/v8/third_party/abseil-cpp",
    "deps/icu-small/source/common",
    "deps/icu-small/source/i18n",
    "deps/ada",
    "deps/googletest/include",
];

/// What the C of `deps` is compiled with, by the folder of each: the macros, and where headers are.
pub const FOR_C: &[(&str, &[&str], &[&str])] = &[
    (
        "deps/uv/",
        &["_GNU_SOURCE", "_LARGEFILE_SOURCE", "_FILE_OFFSET_BITS=64"],
        &["deps/uv/include", "deps/uv/src"],
    ),
    (
        "deps/uvwasi/",
        &["_GNU_SOURCE", "_LARGEFILE_SOURCE", "_FILE_OFFSET_BITS=64"],
        &["deps/uvwasi/include", "deps/uv/include"],
    ),
    (
        "deps/cares/",
        &["_GNU_SOURCE", "_LARGEFILE_SOURCE", "_FILE_OFFSET_BITS=64", "CARES_STATICLIB", "HAVE_CONFIG_H"],
        &[
            "deps/cares/include",
            "deps/cares/src/lib",
            "deps/cares/src/lib/include",
            "deps/cares/config/linux",
        ],
    ),
    (
        "deps/histogram/",
        &["_GNU_SOURCE", "HDR_MALLOC_INCLUDE=\"hdr_malloc.h\""],
        &["deps/histogram/include", "deps/histogram/src"],
    ),
];

/// The libraries whose functions are Lean functions, each made from its C (spec 021 FR25).
pub const LIBRARIES: &[Library] = &[
    // `deps/llhttp/llhttp.gyp`, target `llhttp`. A processor with SSE 4.2 gets a second copy of the parser from it, which reads 16 bytes at a time and gives the same: this is the one that
    // every processor has.
    Library {
        module: "Llhttp",
        folder: "deps/llhttp/src",
        files: &["llhttp.c", "api.c", "http.c"],
        defines: &["NDEBUG"],
        includes: &["deps/llhttp/include"],
    },
    // `deps/nghttp2/nghttp2.gyp`, target `nghttp2`.
    Library {
        module: "Nghttp2",
        folder: "deps/nghttp2/lib",
        files: &[
            "nghttp2_buf.c",
            "nghttp2_callbacks.c",
            "nghttp2_debug.c",
            "nghttp2_extpri.c",
            "nghttp2_frame.c",
            "nghttp2_hd.c",
            "nghttp2_hd_huffman.c",
            "nghttp2_hd_huffman_data.c",
            "nghttp2_helper.c",
            "nghttp2_http.c",
            "nghttp2_map.c",
            "nghttp2_mem.c",
            "nghttp2_alpn.c",
            "nghttp2_option.c",
            "nghttp2_outbound_item.c",
            "nghttp2_pq.c",
            "nghttp2_priority_spec.c",
            "nghttp2_queue.c",
            "nghttp2_ratelim.c",
            "nghttp2_rcbuf.c",
            "nghttp2_session.c",
            "nghttp2_stream.c",
            "nghttp2_submit.c",
            "nghttp2_time.c",
            "nghttp2_version.c",
            "sfparse.c",
        ],
        defines: &["_U_=", "BUILDING_NGHTTP2", "NGHTTP2_STATICLIB", "HAVE_CONFIG_H", "NDEBUG"],
        includes: &["deps/nghttp2/lib/includes"],
    },
];

use std::path::Path;

use crate::preprocess::{Files, Preprocessor};

/// The macros of the release for Linux on x86-64.
const DEFINES: &[&str] = &[
    // The compiler's own.
    "__cplusplus 202002L",
    "__linux__ 1",
    "__linux 1",
    "linux 1",
    "__unix__ 1",
    "__gnu_linux__ 1",
    "__x86_64__ 1",
    "__x86_64 1",
    "__LP64__ 1",
    "__clang__ 1",
    "__clang_major__ 20",
    "__GNUC__ 4",
    "__GNUC_MINOR__ 2",
    "__BYTE_ORDER__ 1234",
    "__ORDER_LITTLE_ENDIAN__ 1234",
    "__ORDER_BIG_ENDIAN__ 4321",
    "__SIZEOF_INT128__ 16",
    "__CHAR_BIT__ 8",
    "NDEBUG 1",
    // `node.gyp`, target `libnode`, and `node.gypi`.
    "NODE_ARCH \"x64\"",
    "NODE_PLATFORM \"linux\"",
    "NODE_WANT_INTERNALS 1",
    "NODE_ARCHITECTURE \"x64\"",
    "__POSIX__",
    "NODE_USE_V8_PLATFORM 1",
    "NODE_HAVE_I18N_SUPPORT 1",
    "NODE_BUNDLED_ZLIB",
    "NODE_BUNDLED_ZSTD",
    "HAVE_OPENSSL 1",
    "HAVE_INSPECTOR 1",
    "HAVE_AMARO 1",
    "HAVE_SQLITE 1",
    "HAVE_FFI 1",
    "NODE_SHARED_FFI 0",
    "HAVE_LIEF 1",
    "NODE_OPENSSL_CONF_NAME nodejs_conf",
    "NODE_RELEASE_URLBASE \"https://nodejs.org/download/release/\"",
    "NODE_OPENSSL_SYSTEM_CERT_PATH \"\"",
    "ICU_NO_USER_DATA_OVERRIDE",
    "V8_ENABLE_WEBASSEMBLY 1",
    "V8_INTL_SUPPORT 1",
    // Node's QUIC and DTLS are not built: `node_use_quic` and `node_use_dtls` of `process.config` are false.
    "OPENSSL_NO_QUIC 1",
    "OPENSSL_API_COMPAT 0x10100000L",
    // What the headers that are not here would define.
    "CHAR_MIN (-128)",
    "UINT8_MAX 255",
    "UINT16_MAX 65535",
    "UINT32_MAX 4294967295U",
    "UINT64_MAX 18446744073709551615UL",
    "INT8_MAX 127",
    "INT16_MAX 32767",
    "INT32_MAX 2147483647",
    "INT32_MIN (-2147483647 - 1)",
    "INT64_MAX 9223372036854775807L",
    "INT64_MIN (-9223372036854775807L - 1)",
    "INT_MAX 2147483647",
    "INT_MIN (-2147483647 - 1)",
    "UINT_MAX 4294967295U",
    "SIZE_MAX 18446744073709551615UL",
    "SSIZE_MAX 9223372036854775807L",
    "PRIu64 \"lu\"",
    "PRId64 \"ld\"",
    "PRIx64 \"lx\"",
    "PRIu32 \"u\"",
    "PRId32 \"d\"",
    "PRIuPTR \"lu\"",
    "PRIxPTR \"lx\"",
    "PRIx32 \"x\"",
    "PRIu8 \"u\"",
    "PRIu16 \"u\"",
    "U_ICUDATA_NAME \"icudt78l\"",
    "NULL nullptr",
    "offsetof(t, f) __builtin_offsetof(t, f)",
    "assert(x) ((void) 0)",
];

/// Where `#include` looks, in the order of the release's targets.
const INCLUDES: &[&str] = &[
    "src",
    "deps/v8/include",
    "deps/uv/include",
    "deps/ncrypto",
    "deps/nbytes/include",
    "deps/histogram/include",
    "deps/nghttp2/lib/includes",
    "deps/cares/include",
    "deps/llhttp/include",
    "deps/uvwasi/include",
    "deps/zlib",
    "deps/brotli/c/include",
    "deps/zstd/lib",
    // What OpenSSL's build makes for a machine stands in the place of what would choose it.
    "deps/openssl/config/archs/linux-x86_64/asm/include",
    "deps/openssl/openssl/include",
    "deps/sqlite",
];

/// The macros that stay as calls, since they say more than what they expand to: an assertion, a definition of a member, a trace.
pub const KEPT: &[&str] = &[
    "CHECK",
    "CHECK_EQ",
    "CHECK_NE",
    "CHECK_LT",
    "CHECK_LE",
    "CHECK_GT",
    "CHECK_GE",
    "CHECK_NULL",
    "CHECK_NOT_NULL",
    "CHECK_IMPLIES",
    "DCHECK",
    "DCHECK_EQ",
    "DCHECK_NE",
    "DCHECK_LT",
    "DCHECK_LE",
    "DCHECK_GT",
    "DCHECK_GE",
    "DCHECK_NULL",
    "DCHECK_NOT_NULL",
    "DCHECK_IMPLIES",
    "DCHECK_IS_SNAPSHOT_SLOT",
    "ABORT",
    "UNREACHABLE",
    "NODE_BINDING_CONTEXT_AWARE_INTERNAL",
    "NODE_BINDING_PER_ISOLATE_INIT",
    "NODE_BINDING_EXTERNAL_REFERENCE",
    "NODE_DEFINE_STRING_CONSTANT",
    "FIXED_ONE_BYTE_STRING",
    "TRACE_EVENT0",
    "TRACE_EVENT1",
    "TRACE_EVENT2",
    "TRACE_EVENT_BEGIN0",
    "TRACE_EVENT_BEGIN1",
    "TRACE_EVENT_END0",
    "TRACE_EVENT_END1",
    "TRACE_EVENT_INSTANT0",
    "TRACE_EVENT_INSTANT1",
    "TRACE_EVENT_INSTANT2",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN0",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN1",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN2",
    "TRACE_EVENT_NESTABLE_ASYNC_END0",
    "TRACE_EVENT_NESTABLE_ASYNC_END1",
    "TRACE_EVENT_NESTABLE_ASYNC_END2",
    "TRACE_COUNTER1",
    "TRACE_COUNTER2",
    "FS_SYNC_TRACE_BEGIN",
    "FS_SYNC_TRACE_END",
    "FS_ASYNC_TRACE_BEGIN0",
    "FS_ASYNC_TRACE_BEGIN1",
    "FS_ASYNC_TRACE_BEGIN2",
    "FS_ASYNC_TRACE_END0",
    "FS_ASYNC_TRACE_END1",
    "FS_ASYNC_TRACE_END2",
    "FS_DIR_SYNC_TRACE_BEGIN",
    "FS_DIR_SYNC_TRACE_END",
    "FS_DIR_ASYNC_TRACE_BEGIN0",
    "FS_DIR_ASYNC_TRACE_BEGIN1",
    "FS_DIR_ASYNC_TRACE_END0",
    "FS_DIR_ASYNC_TRACE_END1",
    "V8_FALLTHROUGH",
    "TRACK_V8_FAST_API_CALL",
];

/// Macros that say here what is asked of them: the constant's name and its value.
const FIXED: &[&str] = &[
    "NODE_DEFINE_CONSTANT(target, constant) NODE_DEFINE_CONSTANT_(target, #constant, constant)",
    "NODE_DEFINE_HIDDEN_CONSTANT(target, constant) NODE_DEFINE_HIDDEN_CONSTANT_(target, #constant, constant)",
];

/// A preprocessor with what every file of the release is compiled with.
pub fn preprocessor<'a>(root: &Path, files: &'a mut Files) -> Preprocessor<'a> {
    let mut p = Preprocessor::new(root, INCLUDES, KEPT, files);
    DEFINES.iter().for_each(|line| p.define(line));
    FIXED.iter().for_each(|line| p.fix(line));
    for line in include_str!("linux-x64.h").lines() {
        if let Some(line) = line.strip_prefix("#define ") {
            p.define(line);
        }
    }
    p
}

/// Whether a file is no part of the release: `v8_use_perfetto`, `node_use_quic` and `node_use_dtls` of `process.config` are false.
pub fn is_left_out(name: &str) -> bool {
    name.contains("perfetto") || name.starts_with("src/quic/") || name.starts_with("src/dtls/")
}
