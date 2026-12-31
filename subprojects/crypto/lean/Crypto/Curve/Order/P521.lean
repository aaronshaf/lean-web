import Crypto.Curve.Order.Parts

/-!
# The order of the base point of P-521

The kernel computes the multiple n·G by double-and-add, 64 bits in a theorem (`After`).
-/

namespace Crypto.Curves

set_option maxRecDepth 100000 in
private theorem P521.after512 : After P521 512 (pointAt P521
    0x15d610286b84ddaa0e0f5f3e5ac4062e77a0b538fef8f36e5ec754d083f363ec62295f0982cce1ace3af3e1cc4ab9324b20228bcec01c4c7318a4d7eb38b852ef59
    0x16729e42a852a70be20ebef2a581d022ee6587ed38a7cba474395a92612b4a664c38348b164c47ab9dc3bf918dfbb78272d39b5548d0f95d77f6bcac1401aaccc1e) :=
  .next (count := 9) (After.start P521) (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after448 : After P521 448 (pointAt P521
    0x173b5d479523607f546ffa4de4924d285717354b103cba66575e7e6bdd413cc6f342b3175744f6ab2ca6b90dfa94c8f31b5269ec577a3a7d3421fee721c3bac45de
    0x5e307fdd5112960134950e8e9b7b9b03a4b74902e63d5eab49194b4ac5996108a8c53780ac23deb5a06897866698cfc121291c5a58bde91e41af01b70e67c35931) :=
  .next (count := 64) P521.after512 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after384 : After P521 384 (pointAt P521
    0xeb7fa2c5d22735868ebe698cb0176146d2ea30305347f302db4f95d221009499479bf7ff28621806a2c651dcaf10835b607700fa7368188db4a57e0fbe7e972740
    0xb3701e223b73370a2b52d17f202f2d01177fb358b4cd500b8799f18dd1a904ead9dd415154a10f7a43a891e0534d2ddfbf10f8c07e41353e8ddcc282796aabf551) :=
  .next (count := 64) P521.after448 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after320 : After P521 320 (pointAt P521
    0x117a1149a815dea410b89604bde96ae7f8cf217543a84807eda342dba392f29ab7ccd0d21dc69cf4bfb4ddcab8b780f059b6b9248634317261572b8956d382161af
    0x1e0f1c2c3fd11a367804011d112a7d199642fdb7f8c05e9aefea3d0d3ee002a0b2b8153771e33e3f06c8ebd63c67a02a7fbb6798248859c30302f4bad4d56168fe8) :=
  .next (count := 64) P521.after384 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P521.after256 : After P521 256 (pointAt P521
    0x105569daf17f077a9dbbd294e3ad73bc4753d09a435cefb9424277db8b140b1b87b1cd21f7669cb119162d9e3af1099e7d2d7d3b8095b8381203e1ad28576620823
    0x8c82b46865f25f42188eeea3aefb1c040d8d6356b06ac2879464c8c3ac468a486cb31fa12f518fb15ffa4f4031345c2690d833a7fb7677be986f4a0c764b3fde0c) :=
  .next (count := 64) P521.after320 (by decide +kernel)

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
