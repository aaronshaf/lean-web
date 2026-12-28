import Raster.Elementary

/-!
# Elementary functions, by hand

Values whose digits are known.
-/

namespace Raster.Elementary.Test

/-- spec 065 FR12: 50 digits of π, and numbers whose values are in every table. -/
def known_values : Bool :=
  Wide.pi * 10 ^ 50 / 2 ^ precision == 314159265358979323846264338327950288419716939937510 &&
  cos 0 == 1 && cos 1 == 0.54030230586813971740093660744297660373 && cos (-1) == cos 1 &&
  cos 3 == -0.98999249660044545727157279473126130239 && cos 1e10 == 0.87311962267685606 &&
  acos 1 == 0 && acos 0.5 == 1.0471975511965977461542144610931676281 && acos 0 == 1.5707963267948966192313216916397514421 &&
  acos (-1) == 3.1415926535897932384626433832795028842 && (acos 2).isNaN && (cos (1 / 0)).isNaN &&
  cbrt 27 == 3 && cbrt 2 == 1.2599210498948731647672106072782283506 && cbrt (-0.001) == -0.1 && cbrt 1e300 == 1e100 && cbrt 0 == 0

#guard known_values

end Raster.Elementary.Test
