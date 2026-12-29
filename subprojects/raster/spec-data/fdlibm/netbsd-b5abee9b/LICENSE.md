# Copyright and license of what is taken from fdlibm

`Raster.Libm.acosWith` in `lean/Raster/Libm.lean` is ported from the arccosine in binary32 of Sun's fdlibm, as
[NetBSD](https://github.com/NetBSD/src) has it at `b5abee9b3caaa8861ed118253a22fa4d1f8ef171`: `lib/libm/src/e_acosf.c`. The change: it is
written in Lean.

    e_acosf.c -- float version of e_acos.c.
    Conversion to float by Ian Lance Taylor, Cygnus Support, ian@cygnus.com.

    ====================================================
    Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.

    Developed at SunPro, a Sun Microsystems, Inc. business.
    Permission to use, copy, modify, and distribute this
    software is freely granted, provided that this notice
    is preserved.
    ====================================================
