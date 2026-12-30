//! How the release was built: which macros its compiler was given, and where its headers are. `node.gyp`, `node.gypi` and `common.gypi` say so
//! for a target; the program prints what was chosen as `process.config`.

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
