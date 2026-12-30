/* What the C in the sections of RFC 6386 before its program speaks of and does not define. The numbers are those of its program: a vector may go a macroblock beyond the
 * edge (§20.11, `bounds`), and the contexts of a subblock's vector are counted as `submv_ref` counts them. */
typedef const signed char cint8;
typedef unsigned char vp8_prob;
#define QINDEX_RANGE 128
#define VP8_MVREFS 5
#define INTRA_FRAME 0
#define SPLITMV mv_split
#define LEFT_TOP_MARGIN (16 << 3)
#define RIGHT_BOTTOM_MARGIN (16 << 3)
enum { SUBMVREF_NORMAL, SUBMVREF_LEFT_ZED, SUBMVREF_ABOVE_ZED, SUBMVREF_LEFT_ABOVE_SAME, SUBMVREF_LEFT_ABOVE_ZED };
typedef struct { short row, col; } MV;
typedef struct
{
    struct
    {
        union { unsigned int as_int; MV as_mv; } mv;
        int ref_frame;
        int mode;
    } mbmi;
} MODE_INFO;
typedef struct
{
    int mode_info_stride;
    int mb_to_left_edge, mb_to_right_edge, mb_to_top_edge, mb_to_bottom_edge;
} MACROBLOCKD;
