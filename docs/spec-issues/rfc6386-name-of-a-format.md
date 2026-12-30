# A name without its underscore in VP8's program

**Clause**: RFC 6386, November 2011, §20.23, beside §20.22.

**What the text says.** `vpx_image.h` lists the formats of an image:

> VPX_IMG_FMT_RGB565, /**< 16 bit per pixel, 565 */ VPX_IMGFMT_RGB555, /**< 16 bit per pixel, 555 */

`vpx_image.c` asks for the second one by a name that is built like all others:

> case VPX_IMG_FMT_RGB555: case VPX_IMG_FMT_RGB555_LE:

**The problem.** Nothing defines `VPX_IMG_FMT_RGB555`, so no compiler takes the program as it is printed.

**What decoders do.** libvpx, of which the program is a part, has the name with both underscores. With that in the list, the RFC's program compiles with gcc 14. On Dec 30 2026 it gave the frames of libvpx 1.14.1 and of FFmpeg 7.1.5 for all 61 of libvpx's test vectors. A frame of VP8 never has this format, so no stream can show another reading: any name that is the same in both files would do.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` has the name of `vpx_image.c` in the list, too.

**Known elsewhere.** No erratum of the RFC Editor is about it. The other place that no compiler takes, a pointer without its star in §20.16, is erratum 3395, which is verified and so belongs to the text.
