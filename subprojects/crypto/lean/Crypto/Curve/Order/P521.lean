import Crypto.Curve.Order.P521Half

/-!
# The order of the base point of P-521

The kernel computes the multiple n·G by double-and-add, 64 bits in a theorem (`After`), and goes on here from the half that `Curve/Order/P521Half.lean` has.
-/

namespace Crypto.Curves

set_option maxRecDepth 100000 in
private theorem P521.after192 : After P521 192 (pointAt P521
    0x71c20cd90a044ea1b3bf409827aadd7b36fa868a72ae10a6437af4788d1e0d818bd7072783e47520127b7bca36517e6d49bd4e129a7f7dd34f9dfc662b2d04bad0
    0xc2b22cc50a82bc1f167b884a5f05addfad12f9371a5f47483954dbb2cd665ad975e0a762aa3c10904021d73593947960dd933f8dfae98983fdc49b7862391d857f) :=
  .next (count := 64) P521.after256 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after128 : After P521 128 (pointAt P521
    0x1f839e396406d17d80a4e55ffd80aa32d812918369e5aca0a98fb9179464f2479667f3295d8a4af0845351d61be606da588354365b194b06cc36e073df5a9a3e00e
    0x1ca10b52daff7fb52398341f24d84c9239b2b7844dd56bdc8ce1772a276572b29b7a3284903e201bf3c9bf6d9c749de60d63bf188d3384e6f2fda70f655d3b0c096) :=
  .next (count := 64) P521.after192 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after64 : After P521 64 (pointAt P521
    0x16d748937caddbc66c91830d1246895ee43983683d0e3f87d05730a9e64f5d6a16e25220032b4f0f9df2ac79e3ce6d9003a14ae659d1a8419a60cfd8e0052edb074
    0x1d8ebd828aaa37e9be504764648c2deb05924c04a207646bbd4838813d98a9f4c2e1d195b01c04657e5f3beef62e4c8fa05c3050895daecdd3a89ae20aa73845bde) :=
  .next (count := 64) P521.after128 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after0 : After P521 0 .infinity :=
  .next (count := 64) P521.after64 (by decide +kernel)

/-- spec 063 FR5: the base point of P-521 has the order n that the curve says (SP 800-186, 3.2.1.5). -/
theorem P521.order : (Point.base P521).mul P521.n = .infinity := P521.after0.mul

end Crypto.Curves
