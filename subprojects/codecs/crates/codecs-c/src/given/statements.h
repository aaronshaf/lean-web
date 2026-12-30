/* What the statements that RFC 6386 shows before its program speak of. `L(n)`, `F` and `delta()` are what the tables of §8 and §9.6 say of them. */
typedef struct { unsigned char *source; } PBI;
typedef struct { int Width, horiz_scale, Height, vert_scale; } PC;
int yac_qi, ydc_delta, y2dc_delta, y2ac_delta, uvdc_delta, uvac_delta;
#define L(n) read_literal(d, n)
#define F read_bool(d, 128)
#define delta() delta_of(d)
int delta_of(bool_decoder *d) { int magnitude = L(4); return F ? -magnitude : magnitude; }
