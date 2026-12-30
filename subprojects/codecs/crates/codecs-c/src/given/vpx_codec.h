/* RFC 6386 leaves this file out (docs/spec-issues/rfc6386-program.md). Of it the decoder needs only that these are different numbers, and
 * that 0 is the one for no error. */
#ifndef VPX_CODEC_H
#define VPX_CODEC_H
#include "vpx_integer.h"
#include "vpx_image.h"
/* A mark for compilers. */
#define DEPRECATED
typedef enum
{
    VPX_CODEC_OK,
    VPX_CODEC_ERROR,
    VPX_CODEC_MEM_ERROR,
    VPX_CODEC_ABI_MISMATCH,
    VPX_CODEC_INCAPABLE,
    VPX_CODEC_UNSUP_BITSTREAM,
    VPX_CODEC_UNSUP_FEATURE,
    VPX_CODEC_CORRUPT_FRAME,
    VPX_CODEC_INVALID_PARAM,
    VPX_CODEC_LIST_END
} vpx_codec_err_t;
/* What programs that use a decoder of any format see of it. */
typedef int vpx_codec_caps_t;
typedef int vpx_codec_flags_t;
typedef int vpx_codec_pts_t;
typedef int vpx_enc_frame_flags_t;
typedef const void *vpx_codec_iter_t;
typedef const struct vpx_codec_iface vpx_codec_iface_t;
typedef struct vpx_codec_ctx vpx_codec_ctx_t;
typedef struct vpx_codec_priv vpx_codec_priv_t;
typedef struct vpx_codec_mmap vpx_codec_mmap_t;
typedef struct vpx_codec_cx_pkt { int kind; } vpx_codec_cx_pkt_t;
typedef struct vpx_codec_enc_cfg { int g_usage; } vpx_codec_enc_cfg_t;
typedef struct vpx_fixed_buf { void *buf; } vpx_fixed_buf_t;
#endif
