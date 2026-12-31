-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.11 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.11.2.8. -/
def get_filter_type : Function where
  name := "get_filter_type"
  «section» := "7.11.2.8"
  parameters := ["plane"]
  body := [
    .assign (.name "aboveSmooth") .is (.num 0),
    .assign (.name "leftSmooth") .is (.num 0),
    .branch (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.name "AvailU") (.name "AvailUChroma"))
      (.block [
        .assign (.name "r") .is (.between .minus (.name "MiRow") (.num 1)),
        .assign (.name "c") .is (.name "MiCol"),
        .branch (.between .gt (.name "plane") (.num 0))
          (.block [
            .branch (.between .and (.name "subsampling_x") (.before .not (.paren (.between .bitAnd (.name "MiCol") (.num 1)))))
              (.step (.after (.name "c") true)) .skip,
            .branch (.between .and (.name "subsampling_y") (.paren (.between .bitAnd (.name "MiRow") (.num 1))))
              (.step (.after (.name "r") false)) .skip]) .skip,
        .assign (.name "aboveSmooth") .is (.call "is_smooth" [.name "r", .name "c", .name "plane"])]) .skip,
    .branch (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.name "AvailL") (.name "AvailLChroma"))
      (.block [
        .assign (.name "r") .is (.name "MiRow"),
        .assign (.name "c") .is (.between .minus (.name "MiCol") (.num 1)),
        .branch (.between .gt (.name "plane") (.num 0))
          (.block [
            .branch (.between .and (.name "subsampling_x") (.paren (.between .bitAnd (.name "MiCol") (.num 1))))
              (.step (.after (.name "c") false)) .skip,
            .branch (.between .and (.name "subsampling_y") (.before .not (.paren (.between .bitAnd (.name "MiRow") (.num 1)))))
              (.step (.after (.name "r") true)) .skip]) .skip,
        .assign (.name "leftSmooth") .is (.call "is_smooth" [.name "r", .name "c", .name "plane"])]) .skip,
    .give (some (.between .or (.name "aboveSmooth") (.name "leftSmooth")))]

/-- Av1 7.11.2.8. -/
def is_smooth : Function where
  name := "is_smooth"
  «section» := "7.11.2.8"
  parameters := ["row", "col", "plane"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "mode") .is (.at (.at (.name "YModes") (.name "row")) (.name "col"))])
      (.block [
        .branch (.between .gt (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.num 0)) (.name "INTRA_FRAME"))
          (.give (some (.num 0))) .skip,
        .assign (.name "mode") .is (.at (.at (.name "UVModes") (.name "row")) (.name "col"))]),
    .give (some (.paren (.between .or (.between .or (.between .eq (.name "mode") (.name "SMOOTH_PRED")) (.between .eq (.name "mode") (.name "SMOOTH_V_PRED"))) (.between .eq (.name "mode") (.name "SMOOTH_H_PRED")))))]

/-- Av1 7.11.2.12. -/
def Intra_Edge_Kernel : Table where
  name := "Intra_Edge_Kernel"
  «section» := "7.11.2.12"
  sizes := [.name "INTRA_EDGE_KERNELS", .name "INTRA_EDGE_TAPS"]
  values := .numbers [3, 5] 4 (0) [
    0x244420565004840]

/-- Av1 7.11.3.4. -/
def Subpel_Filters : Table where
  name := "Subpel_Filters"
  «section» := "7.11.3.4"
  sizes := [.num 6, .num 16, .num 8]
  values := .numbers [6, 16, 8] 8 (-24) [
    0x181a0c5a6c0a1a18181a0c5276081a18181a0c487e0a1a18181a0e3e860a1a18181a10348c0c1a181818142a920e1a181818162096121a181818181898181818,
    0x181a129620161818181a0e922a141818181a0c8c34101a18181a0a863e0e1a18181a0a7e480c1a18181a0876520c1a18181a0a6c5a0c1a18181a0a64640a1a18,
    0x181824484e281618181822465028181818182044522a181818181e42542c181818181c40562e181818181c3c5632181818181a3a56341a181818181898181818,
    0x181a34563a1a1818181832563c1c181818182e56401c181818182c54421e181818182a524420181818182850462218181816284e482418181816264c4c261618,
    0x1622025e72002214162004547c0022141620064884022214161e0a3e8c022214161e0e3290062016161c1228940c1e16181a162096121a161818181898181818,
    0x161a129620161a18161e0c9428121c1616200690320e1e161422028c3e0a1e1614220284480620161422007c54042016142200725e0222161424006868002414,
    0x18181850601818181818184868181818181818407018181818181838781818181818183080181818181818288818181818181820901818181818181898181818,
    0x18181890201818181818188828181818181818803018181818181878381818181818187040181818181818684818181818181860501818181818185858181818,
    0x18180e5a6c0c181818180e52760a181818180e487e0c18181818103e860c1818181812348c0e18181818142a9210181818181620961418181818181898181818,
    0x1818149620161818181810922a14181818180e8c3412181818180c863e10181818180c7e480e181818180a76520e181818180c6c5a0e181818180c64640c1818,
    0x181824484e261818181822465028181818182044522a181818181e42542c181818181c40562e181818181c3c5632181818181a3a563618181818181898181818,
    0x181836563a1a1818181832563c1c181818182e56401c181818182c54421e181818182a524420181818182850462218181818264e482418181818244c4c241818]

/-- Av1 7.11.3.5. -/
def Warped_Filters : Table where
  name := "Warped_Filters"
  «section» := "7.11.3.5"
  sizes := [.between .plus (.between .times (.name "WARPEDPIXEL_PREC_SHIFTS") (.num 3)) (.num 1), .num 8]
  values := .numbers [193, 8] 8 (-22) [
    0x1616171125910e181616171223920f171616171221931017161617131e941117161617141c941217161616151a95131716161616189515161616161617951616,
    0x1616180c398707191616190c368808191616180d338a09191616180e318b09191616180e2f8d0a181616180f2c8e0b18161617102a8f0c181616171028900d18,
    0x16161a074d78041a161619084a7a051a16161908487c051a16161909457e051a161619094380051a1616190a408206191616190b3e8306191616190b3b850719,
    0x16161a056166041a16161a055f68041a16161a055c6b041a16161a055a6d041a16161a06576f041a16161a065571041a16161a065274041a161619075076041a,
    0x16161a047452061a16161a047155061a16161a046f57061a16161a046d5a051a16161a046b5c051a16161a04685f051a16161a046661051a16161a046464041a,
    0x16161906833e0b191616190682400a1916161a058043091916161a057e45091916161a057c48081916161a057a4a081916161a04784d071a16161a0476500719,
    0x1616180c8f2a10171616180b8e2c0f181616180a8d2f0e18161619098b310e18161619098a330d181616190888360c191616190787390c1816161907853b0b19,
    0x161616159518161616161713951a151616161712941c141716161711941e131716161710932112171616170f922312171616180e912511171616180d90281017,
    0x15191026920c191515181123930e191515181221940f18151617131e941018161617141c951117161617141a9513171616161618951516161616161795161616,
    0x151b0a3988051c14151b0a378a051c14151a0b348c061b15151a0c318d071b15151a0d2f8e081b1415190e2d8f091a1515190f2a900a1a1515190f28910b1a15,
    0x141d044e7a011e14141d054c7c011d14141d06497e011d14141c064780021d14141c074482021d14141c074184031d14141c083f85031d14151b093c87041c14,
    0x141e016368001e14141e01606a011e14141e015e6d001e14141e025b6f001e14141e025971001e14141d035674001e14141d035476001e14141d045178001e14,
    0x141e007654031d14141e007456031d14141e007159021e14141e006f5b021e14141e006d5e011e14141e016a60011e14141e006863011e14141e016565011e14,
    0x141d03853f081c14141d038441071c14141d028244071c14141d028047061c14141d017e49061d14141d017c4c051d14141e017a4e041d14141e007851041d14,
    0x151a0a902a0f1915151a098f2d0e1915141b088e2f0d1a15151b078d310c1a15151b068c340b1a15141c058a370a1b15141c0588390a1b15141c04873c091b15,
    0x1616159518161616161713951a141716161711951c141716161810941e13171615180f942112181515190e932311181515190c9226101915151a0b91280f1915,
    0x171125910e181616171223920f171616171221931017161617131e941117161617141c941217161616151a951317161616161895151616161616169517161616,
    0x180c398707191616190c368808191616180d338a09191616180e318b09191616180e2f8d0a181616180f2c8e0b18161617102a8f0c181616171028900d181616,
    0x1a074d78041a161619084a7a051a16161908487c051a16161909457e051a161619094380051a1616190a408206191616190b3e8306191616190b3b8507191616,
    0x1a056166041a16161a055f68041a16161a055c6b041a16161a055a6d041a16161a06576f041a16161a065571041a16161a065274041a161619075076041a1616,
    0x1a047452061a16161a047155061a16161a046f57061a16161a046d5a051a16161a046b5c051a16161a04685f051a16161a046661051a16161a046464041a1616,
    0x1906833e0b191616190682400a1916161a058043091916161a057e45091916161a057c48081916161a057a4a081916161a04784d071a16161a04765007191616,
    0x180c8f2a10171616180b8e2c0f181616180a8d2f0e18161619098b310e18161619098a330d181616190888360c191616190787390c1816161907853b0b191616,
    0x16159518161616161713951a151616161712941c141716161711941e131716161710932112171616170f922312171616180e912511171616180d902810171616,
    0x1615951816161616]

/-- Av1 7.11.3.7. -/
def Div_Lut : Table where
  name := "Div_Lut"
  «section» := "7.11.3.7"
  sizes := [.name "DIV_LUT_NUM"]
  values := .numbers [257] 14 (8192) [
    0x4d713864ebd3d9500d42e516148352bd4da5419532557958b56e15e5584d64059bd69d5b316fb5ca975a5e297ba5fad81c613587f62c58e4645994965f59b16795a196939a846ae5aef6c99b5d6e51bcc7011c3c71d5cae73a1d227575d987751e107931e897b19f047d09f817f02000,
    0x2b1cae42c04b1e2cecb582dd4b932ec4bcf2fb4c0b30a4c48319cc863294cc4338cd03348cd42358cd83368cdc43794e06389ce4839a8e8c3ab8ed03bc8f153cdcf5a3df4fa13f10fe84031030415507942790c343a110e44d115946011a647351f4486d24249a92914ae52e24c29333,
    0x129c4bc13444e713f0511149c53d154856815f859416a85c0175c5ed181061a18c4648197c6761a346a41af06d31bac7021c687321d287621dec7931eb07c41f747f6203c828210485b21d088e22a08c223708f6244092a251496025e899526c49cc279ca032878a3a2958a722a38aab,
    0x4002000c0041014406101c8082024c0a302d00c503540e603dc108046412a04f014d0578170060419306941b607201da07b01fe084022208d0247096426c09f82910a8c2b60b242dc0bbc3020c543290cf034f0d8c3770e2839e0ec83c60f683ee100841710ac43f115046911f4492,
    0x0]

/-- Av1 7.11.3.8. -/
def ls_product : Function where
  name := "ls_product"
  «section» := "7.11.3.8"
  parameters := ["a", "b"]
  body := [
    .give (some (.between .plus (.paren (.between .right (.paren (.between .times (.name "a") (.name "b"))) (.num 2))) (.paren (.between .plus (.name "a") (.name "b")))))]

/-- Av1 7.11.3.8. -/
def nondiag : Function where
  name := "nondiag"
  «section» := "7.11.3.8"
  parameters := ["v"]
  body := [
    .give (some (.call "Clip3" [.between .plus (.before .minus (.name "WARPEDMODEL_NONDIAGAFFINE_CLAMP")) (.num 1), .between .minus (.name "WARPEDMODEL_NONDIAGAFFINE_CLAMP") (.num 1), .call "Round2Signed" [.between .times (.name "v") (.name "divFactor"), .name "divShift"]]))]

/-- Av1 7.11.3.8. -/
def diag : Function where
  name := "diag"
  «section» := "7.11.3.8"
  parameters := ["v"]
  body := [
    .give (some (.call "Clip3" [.between .plus (.between .minus (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))) (.name "WARPEDMODEL_NONDIAGAFFINE_CLAMP")) (.num 1), .between .minus (.between .plus (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))) (.name "WARPEDMODEL_NONDIAGAFFINE_CLAMP")) (.num 1), .call "Round2Signed" [.between .times (.name "v") (.name "divFactor"), .name "divShift"]]))]

/-- Av1 7.11.3.9. -/
def get_obmc_mask : Function where
  name := "get_obmc_mask"
  «section» := "7.11.3.9"
  parameters := ["length"]
  body := [
    .branch (.between .eq (.name "length") (.num 2))
      (.block [
        .give (some (.name "Obmc_Mask_2"))])
      (.branch (.between .eq (.name "length") (.num 4))
        (.block [
          .give (some (.name "Obmc_Mask_4"))])
        (.branch (.between .eq (.name "length") (.num 8))
          (.block [
            .give (some (.name "Obmc_Mask_8"))])
          (.branch (.between .eq (.name "length") (.num 16))
            (.block [
              .give (some (.name "Obmc_Mask_16"))])
            (.block [
              .give (some (.name "Obmc_Mask_32"))]))))]

/-- Av1 7.11.3.9. -/
def Obmc_Mask_2 : Table where
  name := "Obmc_Mask_2"
  «section» := "7.11.3.9"
  sizes := [.num 2]
  values := .numbers [2] 5 (45) [
    0x260]

/-- Av1 7.11.3.9. -/
def Obmc_Mask_4 : Table where
  name := "Obmc_Mask_4"
  «section» := "7.11.3.9"
  sizes := [.num 4]
  values := .numbers [4] 5 (39) [
    0xcd160]

/-- Av1 7.11.3.9. -/
def Obmc_Mask_8 : Table where
  name := "Obmc_Mask_8"
  «section» := "7.11.3.9"
  sizes := [.num 8]
  values := .numbers [8] 5 (36) [
    0xe73358b0c0]

/-- Av1 7.11.3.9. -/
def Obmc_Mask_16 : Table where
  name := "Obmc_Mask_16"
  «section» := "7.11.3.9"
  sizes := [.num 16]
  values := .numbers [16] 5 (34) [
    0xf7bdedeb16a49ec49860]

/-- Av1 7.11.3.9. -/
def Obmc_Mask_32 : Table where
  name := "Obmc_Mask_32"
  «section» := "7.11.3.9"
  sizes := [.num 32]
  values := .numbers [32] 5 (33) [
    0xffffffffffef37bd6717b52728bdcc5a90728c40]

/-- Av1 7.11.3.11. -/
def initialise_wedge_mask_table : Function where
  name := "initialise_wedge_mask_table"
  «section» := "7.11.3.11"
  parameters := []
  body := [
    .assign (.name "w") .is (.name "MASK_MASTER_SIZE"),
    .assign (.name "h") .is (.name "MASK_MASTER_SIZE"),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
      (.block [
        .assign (.name "shift") .is (.between .over (.name "MASK_MASTER_SIZE") (.num 4)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.assign (.name "i") .plus (.num 2))
          (.block [
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE63")) (.name "i")) (.name "j")) .is (.at (.name "Wedge_Master_Oblique_Even") (.call "Clip3" [.num 0, .between .minus (.name "MASK_MASTER_SIZE") (.num 1), .between .minus (.name "j") (.name "shift")])),
            .assign (.name "shift") .minus (.num 1),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE63")) (.between .plus (.name "i") (.num 1))) (.name "j")) .is (.at (.name "Wedge_Master_Oblique_Odd") (.call "Clip3" [.num 0, .between .minus (.name "MASK_MASTER_SIZE") (.num 1), .between .minus (.name "j") (.name "shift")])),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_VERTICAL")) (.name "i")) (.name "j")) .is (.at (.name "Wedge_Master_Vertical") (.name "j")),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_VERTICAL")) (.between .plus (.name "i") (.num 1))) (.name "j")) .is (.at (.name "Wedge_Master_Vertical") (.name "j"))])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "msk") .is (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE63")) (.name "i")) (.name "j")),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE27")) (.name "j")) (.name "i")) .is (.name "msk"),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE117")) (.name "i")) (.between .minus (.between .minus (.name "w") (.num 1)) (.name "j"))) .is (.between .minus (.num 64) (.name "msk")),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_OBLIQUE153")) (.between .minus (.between .minus (.name "w") (.num 1)) (.name "j"))) (.name "i")) .is (.between .minus (.num 64) (.name "msk")),
            .assign (.at (.at (.at (.name "MasterMask") (.name "WEDGE_HORIZONTAL")) (.name "j")) (.name "i")) .is (.at (.at (.at (.name "MasterMask") (.name "WEDGE_VERTICAL")) (.name "i")) (.name "j"))])]),
    .forLoop (.assign (.name "bsize") .is (.name "BLOCK_8X8")) (.between .lt (.name "bsize") (.name "BLOCK_SIZES")) (.step (.after (.name "bsize") true))
      (.block [
        .branch (.between .gt (.at (.name "Wedge_Bits") (.name "bsize")) (.num 0))
          (.block [
            .assign (.name "w") .is (.at (.name "Block_Width") (.name "bsize")),
            .assign (.name "h") .is (.at (.name "Block_Height") (.name "bsize")),
            .forLoop (.assign (.name "wedge") .is (.num 0)) (.between .lt (.name "wedge") (.name "WEDGE_TYPES")) (.step (.after (.name "wedge") true))
              (.block [
                .assign (.name "dir") .is (.call "get_wedge_direction" [.name "bsize", .name "wedge"]),
                .assign (.name "xoff") .is (.between .minus (.between .over (.name "MASK_MASTER_SIZE") (.num 2)) (.paren (.between .right (.paren (.between .times (.call "get_wedge_xoff" [.name "bsize", .name "wedge"]) (.name "w"))) (.num 3)))),
                .assign (.name "yoff") .is (.between .minus (.between .over (.name "MASK_MASTER_SIZE") (.num 2)) (.paren (.between .right (.paren (.between .times (.call "get_wedge_yoff" [.name "bsize", .name "wedge"]) (.name "h"))) (.num 3)))),
                .assign (.name "sum") .is (.num 0),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "w")) (.step (.after (.name "i") true))
                  (.assign (.name "sum") .plus (.at (.at (.at (.name "MasterMask") (.name "dir")) (.name "yoff")) (.between .plus (.name "xoff") (.name "i")))),
                .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
                  (.assign (.name "sum") .plus (.at (.at (.at (.name "MasterMask") (.name "dir")) (.between .plus (.name "yoff") (.name "i"))) (.name "xoff"))),
                .assign (.name "avg") .is (.between .over (.paren (.between .plus (.name "sum") (.between .over (.paren (.between .minus (.between .plus (.name "w") (.name "h")) (.num 1))) (.num 2)))) (.paren (.between .minus (.between .plus (.name "w") (.name "h")) (.num 1)))),
                .assign (.name "flipSign") .is (.paren (.between .lt (.name "avg") (.num 32))),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
                      (.block [
                        .assign (.at (.at (.at (.at (.at (.name "WedgeMasks") (.name "bsize")) (.name "flipSign")) (.name "wedge")) (.name "i")) (.name "j")) .is (.at (.at (.at (.name "MasterMask") (.name "dir")) (.between .plus (.name "yoff") (.name "i"))) (.between .plus (.name "xoff") (.name "j"))),
                        .assign (.at (.at (.at (.at (.at (.name "WedgeMasks") (.name "bsize")) (.before .not (.name "flipSign"))) (.name "wedge")) (.name "i")) (.name "j")) .is (.between .minus (.num 64) (.at (.at (.at (.name "MasterMask") (.name "dir")) (.between .plus (.name "yoff") (.name "i"))) (.between .plus (.name "xoff") (.name "j"))))])])])]) .skip])]

/-- Av1 7.11.3.11. -/
def Wedge_Master_Oblique_Odd : Table where
  name := "Wedge_Master_Oblique_Odd"
  «section» := "7.11.3.11"
  sizes := [.name "MASK_MASTER_SIZE"]
  values := .numbers [64] 7 (0) [
    0x81020408102040810204081020408102040810204081020407ef1aa524181010000000000000000000000000000000000000000000000000]

/-- Av1 7.11.3.11. -/
def Wedge_Master_Oblique_Even : Table where
  name := "Wedge_Master_Oblique_Even"
  «section» := "7.11.3.11"
  sizes := [.name "MASK_MASTER_SIZE"]
  values := .numbers [64] 7 (0) [
    0x81020408102040810204081020408102040810204081020407ef9d2e362c2010000000000000000000000000000000000000000000000000]

/-- Av1 7.11.3.11. -/
def Wedge_Master_Vertical : Table where
  name := "Wedge_Master_Vertical"
  «section» := "7.11.3.11"
  sizes := [.name "MASK_MASTER_SIZE"]
  values := .numbers [64] 7 (0) [
    0x810204081020408102040810204081020408102040810204080f9cab2a1c1000000000000000000000000000000000000000000000000000]

/-- Av1 7.11.3.11. -/
def block_shape : Function where
  name := "block_shape"
  «section» := "7.11.3.11"
  parameters := ["bsize"]
  body := [
    .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "bsize")),
    .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "bsize")),
    .branch (.between .gt (.name "h4") (.name "w4"))
      (.give (some (.num 0)))
      (.branch (.between .lt (.name "h4") (.name "w4"))
        (.give (some (.num 1)))
        (.give (some (.num 2))))]

/-- Av1 7.11.3.11. -/
def get_wedge_direction : Function where
  name := "get_wedge_direction"
  «section» := "7.11.3.11"
  parameters := ["bsize", "index"]
  body := [
    .give (some (.at (.at (.at (.name "Wedge_Codebook") (.call "block_shape" [.name "bsize"])) (.name "index")) (.num 0)))]

/-- Av1 7.11.3.11. -/
def get_wedge_xoff : Function where
  name := "get_wedge_xoff"
  «section» := "7.11.3.11"
  parameters := ["bsize", "index"]
  body := [
    .give (some (.at (.at (.at (.name "Wedge_Codebook") (.call "block_shape" [.name "bsize"])) (.name "index")) (.num 1)))]

/-- Av1 7.11.3.11. -/
def get_wedge_yoff : Function where
  name := "get_wedge_yoff"
  «section» := "7.11.3.11"
  parameters := ["bsize", "index"]
  body := [
    .give (some (.at (.at (.at (.name "Wedge_Codebook") (.call "block_shape" [.name "bsize"])) (.name "index")) (.num 2)))]

/-- Av1 7.11.3.11. -/
def Wedge_Codebook : Table where
  name := "Wedge_Codebook"
  «section» := "7.11.3.11"
  sizes := [.num 3, .num 16, .num 3]
  values := .written (.list [.list [.list [.name "WEDGE_OBLIQUE27", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 4], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 2], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 4], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 6], .list [.name "WEDGE_VERTICAL", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE63", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 6, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 6, .num 4]], .list [.list [.name "WEDGE_OBLIQUE27", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 4], .list [.name "WEDGE_VERTICAL", .num 2, .num 4], .list [.name "WEDGE_VERTICAL", .num 4, .num 4], .list [.name "WEDGE_VERTICAL", .num 6, .num 4], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE63", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 6, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 6, .num 4]], .list [.list [.name "WEDGE_OBLIQUE27", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 4, .num 4], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 4], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 2], .list [.name "WEDGE_HORIZONTAL", .num 4, .num 6], .list [.name "WEDGE_VERTICAL", .num 2, .num 4], .list [.name "WEDGE_VERTICAL", .num 6, .num 4], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE27", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 2], .list [.name "WEDGE_OBLIQUE153", .num 4, .num 6], .list [.name "WEDGE_OBLIQUE63", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE63", .num 6, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 2, .num 4], .list [.name "WEDGE_OBLIQUE117", .num 6, .num 4]]])

/-- Av1 7.11.3.13. -/
def Ii_Weights_1d : Table where
  name := "Ii_Weights_1d"
  «section» := "7.11.3.13"
  sizes := [.name "MAX_SB_SIZE"]
  values := .numbers [128] 6 (1) [
    0x1861861c71c720820924928a2cb2cc30d34e38f3d04514924d455559761969b71d79f8218a4966a29aecbafc73d77e7b,
    0x410410410410410410410420820820820820c30c30c30c3104104105145145]

/-- Av1 7.11.3.15. -/
def Quant_Dist_Weight : Table where
  name := "Quant_Dist_Weight"
  «section» := "7.11.3.15"
  sizes := [.num 4, .num 2]
  values := .written (.list [.list [.num 2, .num 3], .list [.num 2, .num 5], .list [.num 2, .num 7], .list [.num 1, .name "MAX_FRAME_DISTANCE"]])

/-- Av1 7.11.3.15. -/
def Quant_Dist_Lookup : Table where
  name := "Quant_Dist_Lookup"
  «section» := "7.11.3.15"
  sizes := [.num 4, .num 2]
  values := .numbers [4, 2] 4 (3) [
    0xa192846]

/-- Av1 7.11.3.9, from its words. -/
def predict_overlap : Function where
  name := "predict_overlap"
  «section» := "7.11.3.9"
  parameters := []
  body := [
    .assign (.name "mv") .is (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.num 0)),
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.num 0)) (.name "LAST_FRAME"))),
    .assign (.name "predX") .is (.between .right (.paren (.between .times (.name "x4") (.num 4))) (.name "subX")),
    .assign (.name "predY") .is (.between .right (.paren (.between .times (.name "y4") (.num 4))) (.name "subY")),
    .invoke "process_7_11_3_3" [.name "plane", .name "refIdx", .name "predX", .name "predY", .name "mv"] [{ name := some "startX", to := .name "startX", merged := false }, { name := some "startY", to := .name "startY", merged := false }, { name := some "stepX", to := .name "stepX", merged := false }, { name := some "stepY", to := .name "stepY", merged := false }],
    .invoke "process_7_11_3_4" [.name "plane", .name "refIdx", .name "startX", .name "startY", .name "stepX", .name "stepY", .name "predW", .name "predH", .name "candRow", .name "candCol"] [{ name := some "pred", to := .name "obmcPred", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "predH") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "predW") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "obmcPred") (.name "i")) (.name "j")) .is (.call "Clip1" [.at (.at (.name "obmcPred") (.name "i")) (.name "j")])])]),
    .invoke "process_7_11_3_10" [.name "plane", .name "predX", .name "predY", .name "predW", .name "predH", .name "pass", .name "obmcPred", .name "mask"] []]

/-- Av1 7.11.2.1, from its words. -/
def process_7_11_2_1 : Function where
  name := "process_7_11_2_1"
  «section» := "7.11.2.1"
  parameters := ["plane", "x", "y", "haveLeft", "haveAbove", "haveAboveRight", "haveBelowLeft", "mode", "log2W", "log2H"]
  body := [
    .assign (.name "w") .is (.between .left (.num 1) (.name "log2W")),
    .assign (.name "h") .is (.between .left (.num 1) (.name "log2H")),
    .assign (.name "maxX") .is (.between .minus (.paren (.between .times (.name "MiCols") (.name "MI_SIZE"))) (.num 1)),
    .assign (.name "maxY") .is (.between .minus (.paren (.between .times (.name "MiRows") (.name "MI_SIZE"))) (.num 1)),
    .branch (.between .gt (.name "plane") (.num 0))
      (.block [
        .assign (.name "maxX") .is (.between .minus (.paren (.between .right (.paren (.between .times (.name "MiCols") (.name "MI_SIZE"))) (.name "subsampling_x"))) (.num 1)),
        .assign (.name "maxY") .is (.between .minus (.paren (.between .right (.paren (.between .times (.name "MiRows") (.name "MI_SIZE"))) (.name "subsampling_y"))) (.num 1))]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.between .plus (.name "w") (.name "h")) (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .eq (.name "haveAbove") (.num 0)) (.between .eq (.name "haveLeft") (.num 1)))
          (.block [
            .assign (.at (.name "AboveRow") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.between .minus (.name "x") (.num 1)))])
          (.branch (.between .and (.between .eq (.name "haveAbove") (.num 0)) (.between .eq (.name "haveLeft") (.num 0)))
            (.block [
              .assign (.at (.name "AboveRow") (.name "i")) .is (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])
            (.block [
              .assign (.name "aboveLimit") .is (.call "Min" [.name "maxX", .between .minus (.between .plus (.name "x") (.paren (.choice (.name "haveAboveRight") (.between .times (.num 2) (.name "w")) (.name "w")))) (.num 1)]),
              .assign (.at (.name "AboveRow") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.call "Min" [.name "aboveLimit", .between .plus (.name "x") (.name "i")]))]))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.between .plus (.name "w") (.name "h")) (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .eq (.name "haveLeft") (.num 0)) (.between .eq (.name "haveAbove") (.num 1)))
          (.block [
            .assign (.at (.name "LeftCol") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.name "x"))])
          (.branch (.between .and (.between .eq (.name "haveLeft") (.num 0)) (.between .eq (.name "haveAbove") (.num 0)))
            (.block [
              .assign (.at (.name "LeftCol") (.name "i")) .is (.between .plus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])
            (.block [
              .assign (.name "leftLimit") .is (.call "Min" [.name "maxY", .between .minus (.between .plus (.name "y") (.paren (.choice (.name "haveBelowLeft") (.between .times (.num 2) (.name "h")) (.name "h")))) (.num 1)]),
              .assign (.at (.name "LeftCol") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.call "Min" [.name "leftLimit", .between .plus (.name "y") (.name "i")])) (.between .minus (.name "x") (.num 1)))]))]),
    .assign (.name "i") .is (.before .minus (.num 1)),
    .branch (.between .and (.between .eq (.name "haveAbove") (.num 1)) (.between .eq (.name "haveLeft") (.num 1)))
      (.block [
        .assign (.at (.name "AboveRow") (.before .minus (.num 1))) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.between .minus (.name "x") (.num 1)))])
      (.branch (.between .eq (.name "haveAbove") (.num 1))
        (.block [
          .assign (.at (.name "AboveRow") (.before .minus (.num 1))) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.name "x"))])
        (.branch (.between .eq (.name "haveLeft") (.num 1))
          (.block [
            .assign (.at (.name "AboveRow") (.before .minus (.num 1))) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.between .minus (.name "x") (.num 1)))])
          (.block [
            .assign (.at (.name "AboveRow") (.before .minus (.num 1))) .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))]))),
    .assign (.name "i") .is (.before .minus (.num 1)),
    .assign (.at (.name "LeftCol") (.name "i")) .is (.at (.name "AboveRow") (.before .minus (.num 1))),
    .branch (.between .and (.between .eq (.name "plane") (.num 0)) (.paren (.name "use_filter_intra")))
      (.block [
        .invoke "process_7_11_2_3" [.name "w", .name "h"] [{ name := some "pred", to := .name "pred", merged := false }]])
      (.branch (.call "is_directional_mode" [.name "mode"])
        (.block [
          .invoke "process_7_11_2_4" [.name "plane", .name "x", .name "y", .name "haveLeft", .name "haveAbove", .name "mode", .name "w", .name "h", .name "maxX", .name "maxY"] [{ name := some "pred", to := .name "pred", merged := false }]])
        (.branch (.paren (.between .or (.between .or (.between .eq (.name "mode") (.name "SMOOTH_PRED")) (.between .eq (.name "mode") (.name "SMOOTH_V_PRED"))) (.between .eq (.name "mode") (.name "SMOOTH_H_PRED"))))
          (.block [
            .invoke "process_7_11_2_6" [.name "mode", .name "log2W", .name "log2H", .name "w", .name "h"] [{ name := some "pred", to := .name "pred", merged := false }]])
          (.branch (.between .eq (.name "mode") (.name "DC_PRED"))
            (.block [
              .invoke "process_7_11_2_5" [.name "haveLeft", .name "haveAbove", .name "log2W", .name "log2H", .name "w", .name "h"] [{ name := some "pred", to := .name "pred", merged := false }]])
            (.block [
              .invoke "process_7_11_2_2" [.name "w", .name "h"] [{ name := some "pred", to := .name "pred", merged := false }]])))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.at (.at (.name "pred") (.name "i")) (.name "j"))])])]

/-- Av1 7.11.2.2, from its words. -/
def process_7_11_2_2 : Function where
  name := "process_7_11_2_2"
  «section» := "7.11.2.2"
  parameters := ["w", "h"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "base") .is (.between .minus (.between .plus (.at (.name "AboveRow") (.name "j")) (.at (.name "LeftCol") (.name "i"))) (.at (.name "AboveRow") (.before .minus (.num 1)))),
            .assign (.name "pLeft") .is (.call "Abs" [.between .minus (.name "base") (.at (.name "LeftCol") (.name "i"))]),
            .assign (.name "pTop") .is (.call "Abs" [.between .minus (.name "base") (.at (.name "AboveRow") (.name "j"))]),
            .assign (.name "pTopLeft") .is (.call "Abs" [.between .minus (.name "base") (.at (.name "AboveRow") (.before .minus (.num 1)))]),
            .branch (.between .and (.paren (.between .le (.name "pLeft") (.name "pTop"))) (.paren (.between .le (.name "pLeft") (.name "pTopLeft"))))
              (.block [
                .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "LeftCol") (.name "i"))])
              (.branch (.between .le (.name "pTop") (.name "pTopLeft"))
                (.block [
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "AboveRow") (.name "j"))])
                (.block [
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "AboveRow") (.before .minus (.num 1)))]))])])]

/-- Av1 7.11.2.3, from its words. -/
def process_7_11_2_3 : Function where
  name := "process_7_11_2_3"
  «section» := "7.11.2.3"
  parameters := ["w", "h"]
  body := [
    .assign (.name "w4") .is (.between .right (.name "w") (.num 2)),
    .assign (.name "h2") .is (.between .right (.name "h") (.num 1)),
    .forLoop (.assign (.name "i2") .is (.num 0)) (.between .le (.name "i2") (.between .minus (.name "h2") (.num 1))) (.step (.after (.name "i2") true))
      (.block [
        .forLoop (.assign (.name "j4") .is (.num 0)) (.between .le (.name "j4") (.between .minus (.name "w4") (.num 1))) (.step (.after (.name "j4") true))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 6)) (.step (.after (.name "i") true))
              (.block [
                .branch (.between .lt (.name "i") (.num 5))
                  (.block [
                    .branch (.between .eq (.name "i2") (.num 0))
                      (.block [
                        .assign (.at (.name "p") (.name "i")) .is (.at (.name "AboveRow") (.between .minus (.between .plus (.paren (.between .left (.name "j4") (.num 2))) (.name "i")) (.num 1)))])
                      (.branch (.between .and (.between .eq (.name "j4") (.num 0)) (.between .eq (.name "i") (.num 0)))
                        (.block [
                          .assign (.at (.name "p") (.name "i")) .is (.at (.name "LeftCol") (.between .minus (.paren (.between .left (.name "i2") (.num 1))) (.num 1)))])
                        (.block [
                          .assign (.at (.name "p") (.name "i")) .is (.at (.at (.name "pred") (.between .minus (.paren (.between .left (.name "i2") (.num 1))) (.num 1))) (.between .minus (.between .plus (.paren (.between .left (.name "j4") (.num 2))) (.name "i")) (.num 1)))]))])
                  (.block [
                    .branch (.between .eq (.name "j4") (.num 0))
                      (.block [
                        .assign (.at (.name "p") (.name "i")) .is (.at (.name "LeftCol") (.between .minus (.between .plus (.paren (.between .left (.name "i2") (.num 1))) (.name "i")) (.num 5)))])
                      (.block [
                        .assign (.at (.name "p") (.name "i")) .is (.at (.at (.name "pred") (.between .minus (.between .plus (.paren (.between .left (.name "i2") (.num 1))) (.name "i")) (.num 5))) (.between .minus (.paren (.between .left (.name "j4") (.num 2))) (.num 1)))])])]),
            .forLoop (.assign (.name "i1") .is (.num 0)) (.between .le (.name "i1") (.num 1)) (.step (.after (.name "i1") true))
              (.block [
                .forLoop (.assign (.name "j1") .is (.num 0)) (.between .le (.name "j1") (.num 3)) (.step (.after (.name "j1") true))
                  (.block [
                    .assign (.name "pr") .is (.num 0),
                    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 6)) (.step (.after (.name "i") true))
                      (.block [
                        .assign (.name "pr") .plus (.between .times (.at (.at (.at (.name "Intra_Filter_Taps") (.name "filter_intra_mode")) (.between .plus (.paren (.between .left (.name "i1") (.num 2))) (.name "j1"))) (.name "i")) (.at (.name "p") (.name "i")))]),
                    .assign (.at (.at (.name "pred") (.between .plus (.paren (.between .left (.name "i2") (.num 1))) (.name "i1"))) (.between .plus (.paren (.between .left (.name "j4") (.num 2))) (.name "j1"))) .is (.call "Clip1" [.call "Round2Signed" [.name "pr", .name "INTRA_FILTER_SCALE_BITS"]])])])])])]

/-- Av1 7.11.2.4, from its words. -/
def process_7_11_2_4 : Function where
  name := "process_7_11_2_4"
  «section» := "7.11.2.4"
  parameters := ["plane", "x", "y", "haveLeft", "haveAbove", "mode", "w", "h", "maxX", "maxY"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "angleDelta") .is (.name "AngleDeltaY")])
      (.block [
        .assign (.name "angleDelta") .is (.name "AngleDeltaUV")]),
    .assign (.name "pAngle") .is (.paren (.between .plus (.at (.name "Mode_To_Angle") (.name "mode")) (.between .times (.name "angleDelta") (.name "ANGLE_STEP")))),
    .assign (.name "upsampleAbove") .is (.num 0),
    .assign (.name "upsampleLeft") .is (.num 0),
    .branch (.between .eq (.name "enable_intra_edge_filter") (.num 1))
      (.block [
        .branch (.between .and (.between .ne (.name "pAngle") (.num 90)) (.between .ne (.name "pAngle") (.num 180)))
          (.block [
            .branch (.between .and (.between .and (.paren (.paren (.between .gt (.name "pAngle") (.num 90)))) (.paren (.paren (.between .lt (.name "pAngle") (.num 180))))) (.paren (.between .ge (.paren (.between .plus (.name "w") (.name "h"))) (.num 24))))
              (.block [
                .invoke "process_7_11_2_7" [] [{ name := none, to := .at (.name "LeftCol") (.before .minus (.num 1)), merged := false }, { name := none, to := .at (.name "AboveRow") (.before .minus (.num 1)), merged := false }]]) .skip,
            .invoke "process_7_11_2_8" [.name "plane"] [{ name := none, to := .name "filterType", merged := false }],
            .branch (.between .eq (.name "haveAbove") (.num 1))
              (.block [
                .invoke "process_7_11_2_9" [.name "w", .name "h", .name "filterType", .between .minus (.name "pAngle") (.num 90)] [{ name := some "strength", to := .name "strength", merged := false }],
                .assign (.name "numPx") .is (.between .plus (.between .plus (.call "Min" [.name "w", .paren (.between .plus (.between .minus (.name "maxX") (.name "x")) (.num 1))]) (.paren (.choice (.between .lt (.name "pAngle") (.num 90)) (.name "h") (.num 0)))) (.num 1)),
                .invoke "process_7_11_2_12" [.name "numPx", .name "strength", .num 0] []]) .skip,
            .branch (.between .eq (.name "haveLeft") (.num 1))
              (.block [
                .invoke "process_7_11_2_9" [.name "w", .name "h", .name "filterType", .between .minus (.name "pAngle") (.num 180)] [{ name := some "strength", to := .name "strength", merged := false }],
                .assign (.name "numPx") .is (.between .plus (.between .plus (.call "Min" [.name "h", .paren (.between .plus (.between .minus (.name "maxY") (.name "y")) (.num 1))]) (.paren (.choice (.between .gt (.name "pAngle") (.num 180)) (.name "w") (.num 0)))) (.num 1)),
                .invoke "process_7_11_2_12" [.name "numPx", .name "strength", .num 1] []]) .skip]) .skip,
        .invoke "process_7_11_2_10" [.name "w", .name "h", .name "filterType", .between .minus (.name "pAngle") (.num 90)] [{ name := some "useUpsample", to := .name "upsampleAbove", merged := false }],
        .assign (.name "numPx") .is (.paren (.between .plus (.name "w") (.paren (.choice (.between .lt (.name "pAngle") (.num 90)) (.name "h") (.num 0))))),
        .branch (.between .eq (.name "upsampleAbove") (.num 1))
          (.block [
            .invoke "process_7_11_2_11" [.name "numPx", .num 0] []]) .skip,
        .invoke "process_7_11_2_10" [.name "w", .name "h", .name "filterType", .between .minus (.name "pAngle") (.num 180)] [{ name := some "useUpsample", to := .name "upsampleLeft", merged := false }],
        .assign (.name "numPx") .is (.paren (.between .plus (.name "h") (.paren (.choice (.between .gt (.name "pAngle") (.num 180)) (.name "w") (.num 0))))),
        .branch (.between .eq (.name "upsampleLeft") (.num 1))
          (.block [
            .invoke "process_7_11_2_11" [.name "numPx", .num 1] []]) .skip]) .skip,
    .branch (.between .lt (.name "pAngle") (.num 90))
      (.block [
        .assign (.name "dx") .is (.at (.name "Dr_Intra_Derivative") (.name "pAngle"))])
      (.branch (.between .and (.between .gt (.name "pAngle") (.num 90)) (.between .lt (.name "pAngle") (.num 180)))
        (.block [
          .assign (.name "dx") .is (.at (.name "Dr_Intra_Derivative") (.between .minus (.num 180) (.name "pAngle")))])
        (.block [])),
    .branch (.between .and (.between .gt (.name "pAngle") (.num 90)) (.between .lt (.name "pAngle") (.num 180)))
      (.block [
        .assign (.name "dy") .is (.at (.name "Dr_Intra_Derivative") (.between .minus (.name "pAngle") (.num 90)))])
      (.branch (.between .gt (.name "pAngle") (.num 180))
        (.block [
          .assign (.name "dy") .is (.at (.name "Dr_Intra_Derivative") (.between .minus (.num 270) (.name "pAngle")))])
        (.block [])),
    .branch (.between .lt (.name "pAngle") (.num 90))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.name "idx") .is (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.name "dx")),
                .assign (.name "base") .is (.between .plus (.paren (.between .right (.name "idx") (.paren (.between .minus (.num 6) (.name "upsampleAbove"))))) (.paren (.between .left (.name "j") (.name "upsampleAbove")))),
                .assign (.name "shift") .is (.between .bitAnd (.paren (.between .right (.paren (.between .left (.name "idx") (.name "upsampleAbove"))) (.num 1))) (.num 31)),
                .assign (.name "maxBaseX") .is (.between .left (.paren (.between .minus (.between .plus (.name "w") (.name "h")) (.num 1))) (.name "upsampleAbove")),
                .branch (.between .lt (.name "base") (.name "maxBaseX"))
                  (.block [
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.between .plus (.between .times (.at (.name "AboveRow") (.name "base")) (.paren (.between .minus (.num 32) (.name "shift")))) (.between .times (.at (.name "AboveRow") (.between .plus (.name "base") (.num 1))) (.name "shift")), .num 5])])
                  (.block [
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "AboveRow") (.name "maxBaseX"))])])])])
      (.branch (.between .and (.between .gt (.name "pAngle") (.num 90)) (.between .lt (.name "pAngle") (.num 180)))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.name "idx") .is (.between .minus (.paren (.between .left (.name "j") (.num 6))) (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.name "dx"))),
                  .assign (.name "base") .is (.between .right (.name "idx") (.paren (.between .minus (.num 6) (.name "upsampleAbove")))),
                  .branch (.between .ge (.name "base") (.before .minus (.paren (.between .left (.num 1) (.name "upsampleAbove")))))
                    (.block [
                      .assign (.name "shift") .is (.between .bitAnd (.paren (.between .right (.paren (.between .left (.name "idx") (.name "upsampleAbove"))) (.num 1))) (.num 31)),
                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.between .plus (.between .times (.at (.name "AboveRow") (.name "base")) (.paren (.between .minus (.num 32) (.name "shift")))) (.between .times (.at (.name "AboveRow") (.between .plus (.name "base") (.num 1))) (.name "shift")), .num 5])])
                    (.block [
                      .assign (.name "idx") .is (.between .minus (.paren (.between .left (.name "i") (.num 6))) (.between .times (.paren (.between .plus (.name "j") (.num 1))) (.name "dy"))),
                      .assign (.name "base") .is (.between .right (.name "idx") (.paren (.between .minus (.num 6) (.name "upsampleLeft")))),
                      .assign (.name "shift") .is (.between .bitAnd (.paren (.between .right (.paren (.between .left (.name "idx") (.name "upsampleLeft"))) (.num 1))) (.num 31)),
                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.between .plus (.between .times (.at (.name "LeftCol") (.name "base")) (.paren (.between .minus (.num 32) (.name "shift")))) (.between .times (.at (.name "LeftCol") (.between .plus (.name "base") (.num 1))) (.name "shift")), .num 5])])])])])
        (.branch (.between .gt (.name "pAngle") (.num 180))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.name "idx") .is (.between .times (.paren (.between .plus (.name "j") (.num 1))) (.name "dy")),
                    .assign (.name "base") .is (.between .plus (.paren (.between .right (.name "idx") (.paren (.between .minus (.num 6) (.name "upsampleLeft"))))) (.paren (.between .left (.name "i") (.name "upsampleLeft")))),
                    .assign (.name "shift") .is (.between .bitAnd (.paren (.between .right (.paren (.between .left (.name "idx") (.name "upsampleLeft"))) (.num 1))) (.num 31)),
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.between .plus (.between .times (.at (.name "LeftCol") (.name "base")) (.paren (.between .minus (.num 32) (.name "shift")))) (.between .times (.at (.name "LeftCol") (.between .plus (.name "base") (.num 1))) (.name "shift")), .num 5])])])])
          (.branch (.between .eq (.name "pAngle") (.num 90))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
                    (.block [
                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "AboveRow") (.name "j"))])])])
            (.branch (.between .eq (.name "pAngle") (.num 180))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
                      (.block [
                        .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "LeftCol") (.name "i"))])])]) .skip))))]

/-- Av1 7.11.2.5, from its words. -/
def process_7_11_2_5 : Function where
  name := "process_7_11_2_5"
  «section» := "7.11.2.5"
  parameters := ["haveLeft", "haveAbove", "log2W", "log2H", "w", "h"]
  body := [
    .branch (.between .and (.between .eq (.name "haveLeft") (.num 1)) (.between .eq (.name "haveAbove") (.num 1)))
      (.block [
        .assign (.name "sum") .is (.num 0),
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "h")) (.step (.after (.name "k") true))
          (.assign (.name "sum") .plus (.at (.name "LeftCol") (.name "k"))),
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "w")) (.step (.after (.name "k") true))
          (.assign (.name "sum") .plus (.at (.name "AboveRow") (.name "k"))),
        .assign (.name "sum") .plus (.between .right (.paren (.between .plus (.name "w") (.name "h"))) (.num 1)),
        .assign (.name "avg") .is (.between .over (.name "sum") (.paren (.between .plus (.name "w") (.name "h")))),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "avg")])])])
      (.branch (.between .and (.between .eq (.name "haveLeft") (.num 1)) (.between .eq (.name "haveAbove") (.num 0)))
        (.block [
          .assign (.name "sum") .is (.num 0),
          .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "h")) (.step (.after (.name "k") true))
            (.block [
              .assign (.name "sum") .plus (.at (.name "LeftCol") (.name "k"))]),
          .assign (.name "leftAvg") .is (.call "Clip1" [.between .right (.paren (.between .plus (.name "sum") (.paren (.between .right (.name "h") (.num 1))))) (.name "log2H")]),
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "leftAvg")])])])
        (.branch (.between .and (.between .eq (.name "haveLeft") (.num 0)) (.between .eq (.name "haveAbove") (.num 1)))
          (.block [
            .assign (.name "sum") .is (.num 0),
            .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "w")) (.step (.after (.name "k") true))
              (.block [
                .assign (.name "sum") .plus (.at (.name "AboveRow") (.name "k"))]),
            .assign (.name "aboveAvg") .is (.call "Clip1" [.between .right (.paren (.between .plus (.name "sum") (.paren (.between .right (.name "w") (.num 1))))) (.name "log2W")]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "aboveAvg")])])])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))])])])))]

/-- Av1 7.11.2.6, from its words. -/
def process_7_11_2_6 : Function where
  name := "process_7_11_2_6"
  «section» := "7.11.2.6"
  parameters := ["mode", "log2W", "log2H", "w", "h"]
  body := [
    .branch (.between .eq (.name "mode") (.name "SMOOTH_PRED"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .branch (.between .eq (.name "log2W") (.num 2))
                  (.assign (.name "smWeightsX") .is (.name "Sm_Weights_Tx_4x4"))
                  (.branch (.between .eq (.name "log2W") (.num 3))
                    (.assign (.name "smWeightsX") .is (.name "Sm_Weights_Tx_8x8"))
                    (.branch (.between .eq (.name "log2W") (.num 4))
                      (.assign (.name "smWeightsX") .is (.name "Sm_Weights_Tx_16x16"))
                      (.branch (.between .eq (.name "log2W") (.num 5))
                        (.assign (.name "smWeightsX") .is (.name "Sm_Weights_Tx_32x32"))
                        (.branch (.between .eq (.name "log2W") (.num 6))
                          (.assign (.name "smWeightsX") .is (.name "Sm_Weights_Tx_64x64")) .skip)))),
                .branch (.between .eq (.name "log2H") (.num 2))
                  (.assign (.name "smWeightsY") .is (.name "Sm_Weights_Tx_4x4"))
                  (.branch (.between .eq (.name "log2H") (.num 3))
                    (.assign (.name "smWeightsY") .is (.name "Sm_Weights_Tx_8x8"))
                    (.branch (.between .eq (.name "log2H") (.num 4))
                      (.assign (.name "smWeightsY") .is (.name "Sm_Weights_Tx_16x16"))
                      (.branch (.between .eq (.name "log2H") (.num 5))
                        (.assign (.name "smWeightsY") .is (.name "Sm_Weights_Tx_32x32"))
                        (.branch (.between .eq (.name "log2H") (.num 6))
                          (.assign (.name "smWeightsY") .is (.name "Sm_Weights_Tx_64x64")) .skip)))),
                .assign (.name "smoothPred") .is (.between .plus (.between .plus (.between .plus (.between .times (.at (.name "smWeightsY") (.name "i")) (.at (.name "AboveRow") (.name "j"))) (.between .times (.paren (.between .minus (.num 256) (.at (.name "smWeightsY") (.name "i")))) (.at (.name "LeftCol") (.between .minus (.name "h") (.num 1))))) (.between .times (.at (.name "smWeightsX") (.name "j")) (.at (.name "LeftCol") (.name "i")))) (.between .times (.paren (.between .minus (.num 256) (.at (.name "smWeightsX") (.name "j")))) (.at (.name "AboveRow") (.between .minus (.name "w") (.num 1))))),
                .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.name "smoothPred", .num 9])])])])
      (.branch (.between .eq (.name "mode") (.name "SMOOTH_V_PRED"))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .branch (.between .eq (.name "log2H") (.num 2))
                    (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_4x4"))
                    (.branch (.between .eq (.name "log2H") (.num 3))
                      (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_8x8"))
                      (.branch (.between .eq (.name "log2H") (.num 4))
                        (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_16x16"))
                        (.branch (.between .eq (.name "log2H") (.num 5))
                          (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_32x32"))
                          (.branch (.between .eq (.name "log2H") (.num 6))
                            (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_64x64")) .skip)))),
                  .assign (.name "smoothPred") .is (.between .plus (.between .times (.at (.name "smWeights") (.name "i")) (.at (.name "AboveRow") (.name "j"))) (.between .times (.paren (.between .minus (.num 256) (.at (.name "smWeights") (.name "i")))) (.at (.name "LeftCol") (.between .minus (.name "h") (.num 1))))),
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.name "smoothPred", .num 8])])])])
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .branch (.between .eq (.name "log2W") (.num 2))
                    (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_4x4"))
                    (.branch (.between .eq (.name "log2W") (.num 3))
                      (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_8x8"))
                      (.branch (.between .eq (.name "log2W") (.num 4))
                        (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_16x16"))
                        (.branch (.between .eq (.name "log2W") (.num 5))
                          (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_32x32"))
                          (.branch (.between .eq (.name "log2W") (.num 6))
                            (.assign (.name "smWeights") .is (.name "Sm_Weights_Tx_64x64")) .skip)))),
                  .assign (.name "smoothPred") .is (.between .plus (.between .times (.at (.name "smWeights") (.name "j")) (.at (.name "LeftCol") (.name "i"))) (.between .times (.paren (.between .minus (.num 256) (.at (.name "smWeights") (.name "j")))) (.at (.name "AboveRow") (.between .minus (.name "w") (.num 1))))),
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Round2" [.name "smoothPred", .num 8])])])]))]

/-- Av1 7.11.2.7, from its words. -/
def process_7_11_2_7 : Function where
  name := "process_7_11_2_7"
  «section» := "7.11.2.7"
  parameters := []
  body := [
    .assign (.name "s") .is (.between .plus (.between .plus (.between .times (.at (.name "LeftCol") (.num 0)) (.num 5)) (.between .times (.at (.name "AboveRow") (.before .minus (.num 1))) (.num 6))) (.between .times (.at (.name "AboveRow") (.num 0)) (.num 5))),
    .give (some (.call "Round2" [.name "s", .num 4]))]

/-- Av1 7.11.2.8, from its words. -/
def process_7_11_2_8 : Function where
  name := "process_7_11_2_8"
  «section» := "7.11.2.8"
  parameters := ["plane"]
  body := [
    .give (some (.call "get_filter_type" [.name "plane"]))]

/-- Av1 7.11.2.9, from its words. -/
def process_7_11_2_9 : Function where
  name := "process_7_11_2_9"
  «section» := "7.11.2.9"
  parameters := ["w", "h", "filterType", "delta"]
  body := [
    .assign (.name "d") .is (.call "Abs" [.name "delta"]),
    .assign (.name "blkWh") .is (.between .plus (.name "w") (.name "h")),
    .assign (.name "strength") .is (.num 0),
    .branch (.between .eq (.name "filterType") (.num 0))
      (.block [
        .branch (.between .le (.name "blkWh") (.num 8))
          (.block [
            .branch (.between .ge (.name "d") (.num 56))
              (.assign (.name "strength") .is (.num 1)) .skip])
          (.branch (.between .le (.name "blkWh") (.num 12))
            (.block [
              .branch (.between .ge (.name "d") (.num 40))
                (.assign (.name "strength") .is (.num 1)) .skip])
            (.branch (.between .le (.name "blkWh") (.num 16))
              (.block [
                .branch (.between .ge (.name "d") (.num 40))
                  (.assign (.name "strength") .is (.num 1)) .skip])
              (.branch (.between .le (.name "blkWh") (.num 24))
                (.block [
                  .branch (.between .ge (.name "d") (.num 8))
                    (.assign (.name "strength") .is (.num 1)) .skip,
                  .branch (.between .ge (.name "d") (.num 16))
                    (.assign (.name "strength") .is (.num 2)) .skip,
                  .branch (.between .ge (.name "d") (.num 32))
                    (.assign (.name "strength") .is (.num 3)) .skip])
                (.branch (.between .le (.name "blkWh") (.num 32))
                  (.block [
                    .assign (.name "strength") .is (.num 1),
                    .branch (.between .ge (.name "d") (.num 4))
                      (.assign (.name "strength") .is (.num 2)) .skip,
                    .branch (.between .ge (.name "d") (.num 32))
                      (.assign (.name "strength") .is (.num 3)) .skip])
                  (.block [
                    .assign (.name "strength") .is (.num 3)])))))])
      (.block [
        .branch (.between .le (.name "blkWh") (.num 8))
          (.block [
            .branch (.between .ge (.name "d") (.num 40))
              (.assign (.name "strength") .is (.num 1)) .skip,
            .branch (.between .ge (.name "d") (.num 64))
              (.assign (.name "strength") .is (.num 2)) .skip])
          (.branch (.between .le (.name "blkWh") (.num 16))
            (.block [
              .branch (.between .ge (.name "d") (.num 20))
                (.assign (.name "strength") .is (.num 1)) .skip,
              .branch (.between .ge (.name "d") (.num 48))
                (.assign (.name "strength") .is (.num 2)) .skip])
            (.branch (.between .le (.name "blkWh") (.num 24))
              (.block [
                .branch (.between .ge (.name "d") (.num 4))
                  (.assign (.name "strength") .is (.num 3)) .skip])
              (.block [
                .assign (.name "strength") .is (.num 3)])))])]

/-- Av1 7.11.2.10, from its words. -/
def process_7_11_2_10 : Function where
  name := "process_7_11_2_10"
  «section» := "7.11.2.10"
  parameters := ["w", "h", "filterType", "delta"]
  body := [
    .assign (.name "d") .is (.call "Abs" [.name "delta"]),
    .assign (.name "blkWh") .is (.between .plus (.name "w") (.name "h")),
    .branch (.between .or (.between .le (.name "d") (.num 0)) (.between .ge (.name "d") (.num 40)))
      (.block [
        .assign (.name "useUpsample") .is (.num 0)])
      (.branch (.between .eq (.name "filterType") (.num 0))
        (.block [
          .assign (.name "useUpsample") .is (.paren (.between .le (.name "blkWh") (.num 16)))])
        (.block [
          .assign (.name "useUpsample") .is (.paren (.between .le (.name "blkWh") (.num 8)))]))]

/-- Av1 7.11.2.11, from its words. -/
def process_7_11_2_11 : Function where
  name := "process_7_11_2_11"
  «section» := "7.11.2.11"
  parameters := ["numPx", "dir"]
  body := [
    .branch (.between .eq (.name "dir") (.num 0))
      (.block [
        .assign (.name "buf") .is (.name "AboveRow")])
      (.block [
        .assign (.name "buf") .is (.name "LeftCol")]),
    .assign (.at (.name "dup") (.num 0)) .is (.at (.name "buf") (.before .minus (.num 1))),
    .forLoop (.assign (.name "i") .is (.before .minus (.num 1))) (.between .lt (.name "i") (.name "numPx")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "dup") (.between .plus (.name "i") (.num 2))) .is (.at (.name "buf") (.name "i"))]),
    .assign (.at (.name "dup") (.between .plus (.name "numPx") (.num 2))) .is (.at (.name "buf") (.between .minus (.name "numPx") (.num 1))),
    .assign (.at (.name "buf") (.before .minus (.num 2))) .is (.at (.name "dup") (.num 0)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numPx")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "s") .is (.between .minus (.between .plus (.between .plus (.before .minus (.at (.name "dup") (.name "i"))) (.paren (.between .times (.num 9) (.at (.name "dup") (.between .plus (.name "i") (.num 1)))))) (.paren (.between .times (.num 9) (.at (.name "dup") (.between .plus (.name "i") (.num 2)))))) (.at (.name "dup") (.between .plus (.name "i") (.num 3)))),
        .assign (.name "s") .is (.call "Clip1" [.call "Round2" [.name "s", .num 4]]),
        .assign (.at (.name "buf") (.between .minus (.between .times (.num 2) (.name "i")) (.num 1))) .is (.name "s"),
        .assign (.at (.name "buf") (.between .times (.num 2) (.name "i"))) .is (.at (.name "dup") (.between .plus (.name "i") (.num 2)))]),
    .branch (.between .eq (.name "dir") (.num 0))
      (.block [
        .assign (.name "AboveRow") .is (.name "buf")])
      (.block [
        .assign (.name "LeftCol") .is (.name "buf")])]

/-- Av1 7.11.2.12, from its words. -/
def process_7_11_2_12 : Function where
  name := "process_7_11_2_12"
  «section» := "7.11.2.12"
  parameters := ["sz", "strength", "left"]
  body := [
    .branch (.between .eq (.name "strength") (.num 0))
      (.block [
        .give none]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "sz") (.num 1))) (.step (.after (.name "i") true))
      (.assign (.at (.name "edge") (.name "i")) .is (.choice (.name "left") (.at (.name "LeftCol") (.between .minus (.name "i") (.num 1))) (.at (.name "AboveRow") (.between .minus (.name "i") (.num 1))))),
    .block [
      .forLoop (.assign (.name "i") .is (.num 1)) (.between .le (.name "i") (.between .minus (.name "sz") (.num 1))) (.step (.after (.name "i") true))
        (.block [
          .assign (.name "s") .is (.num 0),
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "INTRA_EDGE_TAPS") (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .assign (.name "k") .is (.call "Clip3" [.num 0, .between .minus (.name "sz") (.num 1), .between .plus (.between .minus (.name "i") (.num 2)) (.name "j")]),
              .assign (.name "s") .plus (.between .times (.at (.at (.name "Intra_Edge_Kernel") (.between .minus (.name "strength") (.num 1))) (.name "j")) (.at (.name "edge") (.name "k")))]),
          .branch (.between .eq (.name "left") (.num 1))
            (.block [
              .assign (.at (.name "LeftCol") (.between .minus (.name "i") (.num 1))) .is (.between .right (.paren (.between .plus (.name "s") (.num 8))) (.num 4))]) .skip,
          .branch (.between .eq (.name "left") (.num 0))
            (.block [
              .assign (.at (.name "AboveRow") (.between .minus (.name "i") (.num 1))) .is (.between .right (.paren (.between .plus (.name "s") (.num 8))) (.num 4))]) .skip])]]

/-- Av1 7.11.3.1, from its words. -/
def process_7_11_3_1 : Function where
  name := "process_7_11_3_1"
  «section» := "7.11.3.1"
  parameters := ["plane", "x", "y", "w", "h", "candRow", "candCol"]
  body := [
    .assign (.name "isCompound") .is (.between .gt (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.num 1)) (.name "INTRA_FRAME")),
    .invoke "process_7_11_3_2" [.name "isCompound"] [],
    .branch (.between .and (.between .eq (.name "plane") (.num 0)) (.between .eq (.name "motion_mode") (.name "LOCALWARP")))
      (.block [
        .invoke "process_7_11_3_8" [] []]) .skip,
    .branch (.between .and (.between .and (.between .eq (.name "plane") (.num 0)) (.between .eq (.name "motion_mode") (.name "LOCALWARP"))) (.between .eq (.name "LocalValid") (.num 1)))
      (.block [
        .invoke "process_7_11_3_6" [.name "LocalWarpParams"] [{ name := some "warpValid", to := .name "LocalValid", merged := false }]]) .skip,
    .assign (.name "refList") .is (.num 0),
    .assign (.name "refFrame") .is (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.name "refList")),
    .branch (.between .and (.paren (.paren (.between .or (.between .eq (.name "YMode") (.name "GLOBALMV")) (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV"))))) (.paren (.between .gt (.at (.name "GmType") (.name "refFrame")) (.name "TRANSLATION"))))
      (.block [
        .invoke "process_7_11_3_6" [.at (.name "gm_params") (.name "refFrame")] [{ name := some "warpValid", to := .name "globalValid", merged := false }]]) .skip,
    .branch (.between .or (.paren (.paren (.between .lt (.name "w") (.num 8)))) (.paren (.paren (.between .lt (.name "h") (.num 8)))))
      (.block [
        .assign (.name "useWarp") .is (.num 0)])
      (.branch (.between .eq (.name "force_integer_mv") (.num 1))
        (.block [
          .assign (.name "useWarp") .is (.num 0)])
        (.branch (.between .and (.between .eq (.name "motion_mode") (.name "LOCALWARP")) (.between .eq (.name "LocalValid") (.num 1)))
          (.block [
            .assign (.name "useWarp") .is (.num 1)])
          (.branch (.between .and (.between .and (.between .and (.paren (.between .or (.between .eq (.name "YMode") (.name "GLOBALMV")) (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV")))) (.between .gt (.at (.name "GmType") (.name "refFrame")) (.name "TRANSLATION"))) (.between .eq (.call "is_scaled" [.name "refFrame"]) (.num 0))) (.between .eq (.name "globalValid") (.num 1)))
            (.block [
              .assign (.name "useWarp") .is (.num 2)])
            (.block [
              .assign (.name "useWarp") .is (.num 0)])))),
    .assign (.name "mv") .is (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.name "refList")),
    .branch (.between .eq (.name "use_intrabc") (.num 0))
      (.block [
        .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME")))])
      (.block [
        .assign (.name "refIdx") .is (.before .minus (.num 1)),
        .assign (.at (.name "RefFrameWidth") (.before .minus (.num 1))) .is (.name "FrameWidth"),
        .assign (.at (.name "RefFrameHeight") (.before .minus (.num 1))) .is (.name "FrameHeight"),
        .assign (.at (.name "RefUpscaledWidth") (.before .minus (.num 1))) .is (.name "UpscaledWidth")]),
    .invoke "process_7_11_3_3" [.name "plane", .name "refIdx", .name "x", .name "y", .name "mv"] [{ name := some "startX", to := .name "startX", merged := false }, { name := some "startY", to := .name "startY", merged := false }, { name := some "stepX", to := .name "stepX", merged := false }, { name := some "stepY", to := .name "stepY", merged := false }],
    .branch (.between .eq (.name "use_intrabc") (.num 1))
      (.block [
        .assign (.at (.name "RefFrameWidth") (.before .minus (.num 1))) .is (.between .times (.name "MiCols") (.name "MI_SIZE")),
        .assign (.at (.name "RefFrameHeight") (.before .minus (.num 1))) .is (.between .times (.name "MiRows") (.name "MI_SIZE")),
        .assign (.at (.name "RefUpscaledWidth") (.before .minus (.num 1))) .is (.between .times (.name "MiCols") (.name "MI_SIZE"))]) .skip,
    .branch (.between .ne (.name "useWarp") (.num 0))
      (.block [
        .forLoop (.assign (.name "i8") .is (.num 0)) (.between .le (.name "i8") (.paren (.between .right (.paren (.between .minus (.name "h") (.num 1))) (.num 3)))) (.step (.after (.name "i8") true))
          (.block [
            .forLoop (.assign (.name "j8") .is (.num 0)) (.between .le (.name "j8") (.paren (.between .right (.paren (.between .minus (.name "w") (.num 1))) (.num 3)))) (.step (.after (.name "j8") true))
              (.block [
                .invoke "process_7_11_3_5" [.name "useWarp", .name "plane", .name "refList", .name "x", .name "y", .name "i8", .name "j8", .name "w", .name "h"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := true }]])])]) .skip,
    .branch (.between .eq (.name "useWarp") (.num 0))
      (.block [
        .invoke "process_7_11_3_4" [.name "plane", .name "refIdx", .name "startX", .name "startY", .name "stepX", .name "stepY", .name "w", .name "h", .name "candRow", .name "candCol"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := false }]]) .skip,
    .branch (.between .eq (.name "isCompound") (.num 1))
      (.block [
        .assign (.name "refList") .is (.num 1),
        .block [
          .assign (.name "refFrame") .is (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.name "refList")),
          .branch (.between .and (.paren (.paren (.between .or (.between .eq (.name "YMode") (.name "GLOBALMV")) (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV"))))) (.paren (.between .gt (.at (.name "GmType") (.name "refFrame")) (.name "TRANSLATION"))))
            (.block [
              .invoke "process_7_11_3_6" [.at (.name "gm_params") (.name "refFrame")] [{ name := some "warpValid", to := .name "globalValid", merged := false }]]) .skip,
          .branch (.between .or (.paren (.paren (.between .lt (.name "w") (.num 8)))) (.paren (.paren (.between .lt (.name "h") (.num 8)))))
            (.block [
              .assign (.name "useWarp") .is (.num 0)])
            (.branch (.between .eq (.name "force_integer_mv") (.num 1))
              (.block [
                .assign (.name "useWarp") .is (.num 0)])
              (.branch (.between .and (.between .eq (.name "motion_mode") (.name "LOCALWARP")) (.between .eq (.name "LocalValid") (.num 1)))
                (.block [
                  .assign (.name "useWarp") .is (.num 1)])
                (.branch (.between .and (.between .and (.between .and (.paren (.between .or (.between .eq (.name "YMode") (.name "GLOBALMV")) (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV")))) (.between .gt (.at (.name "GmType") (.name "refFrame")) (.name "TRANSLATION"))) (.between .eq (.call "is_scaled" [.name "refFrame"]) (.num 0))) (.between .eq (.name "globalValid") (.num 1)))
                  (.block [
                    .assign (.name "useWarp") .is (.num 2)])
                  (.block [
                    .assign (.name "useWarp") .is (.num 0)])))),
          .assign (.name "mv") .is (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.name "refList")),
          .branch (.between .eq (.name "use_intrabc") (.num 0))
            (.block [
              .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME")))])
            (.block [
              .assign (.name "refIdx") .is (.before .minus (.num 1)),
              .assign (.at (.name "RefFrameWidth") (.before .minus (.num 1))) .is (.name "FrameWidth"),
              .assign (.at (.name "RefFrameHeight") (.before .minus (.num 1))) .is (.name "FrameHeight"),
              .assign (.at (.name "RefUpscaledWidth") (.before .minus (.num 1))) .is (.name "UpscaledWidth")]),
          .invoke "process_7_11_3_3" [.name "plane", .name "refIdx", .name "x", .name "y", .name "mv"] [{ name := some "startX", to := .name "startX", merged := false }, { name := some "startY", to := .name "startY", merged := false }, { name := some "stepX", to := .name "stepX", merged := false }, { name := some "stepY", to := .name "stepY", merged := false }],
          .branch (.between .eq (.name "use_intrabc") (.num 1))
            (.block [
              .assign (.at (.name "RefFrameWidth") (.before .minus (.num 1))) .is (.between .times (.name "MiCols") (.name "MI_SIZE")),
              .assign (.at (.name "RefFrameHeight") (.before .minus (.num 1))) .is (.between .times (.name "MiRows") (.name "MI_SIZE")),
              .assign (.at (.name "RefUpscaledWidth") (.before .minus (.num 1))) .is (.between .times (.name "MiCols") (.name "MI_SIZE"))]) .skip,
          .branch (.between .ne (.name "useWarp") (.num 0))
            (.block [
              .forLoop (.assign (.name "i8") .is (.num 0)) (.between .le (.name "i8") (.paren (.between .right (.paren (.between .minus (.name "h") (.num 1))) (.num 3)))) (.step (.after (.name "i8") true))
                (.block [
                  .forLoop (.assign (.name "j8") .is (.num 0)) (.between .le (.name "j8") (.paren (.between .right (.paren (.between .minus (.name "w") (.num 1))) (.num 3)))) (.step (.after (.name "j8") true))
                    (.block [
                      .invoke "process_7_11_3_5" [.name "useWarp", .name "plane", .name "refList", .name "x", .name "y", .name "i8", .name "j8", .name "w", .name "h"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := true }]])])]) .skip,
          .branch (.between .eq (.name "useWarp") (.num 0))
            (.block [
              .invoke "process_7_11_3_4" [.name "plane", .name "refIdx", .name "startX", .name "startY", .name "stepX", .name "stepY", .name "w", .name "h", .name "candRow", .name "candCol"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := false }]]) .skip]]) .skip,
    .branch (.between .and (.between .eq (.name "compound_type") (.name "COMPOUND_WEDGE")) (.between .eq (.name "plane") (.num 0)))
      (.block [
        .invoke "process_7_11_3_11" [.name "w", .name "h"] []])
      (.branch (.between .eq (.name "compound_type") (.name "COMPOUND_INTRA"))
        (.block [
          .invoke "process_7_11_3_13" [.name "w", .name "h"] []])
        (.branch (.between .and (.between .eq (.name "compound_type") (.name "COMPOUND_DIFFWTD")) (.between .eq (.name "plane") (.num 0)))
          (.block [
            .invoke "process_7_11_3_12" [.name "preds", .name "w", .name "h"] []])
          (.block []))),
    .branch (.between .eq (.name "compound_type") (.name "COMPOUND_DISTANCE"))
      (.block [
        .invoke "process_7_11_3_15" [.name "candRow", .name "candCol"] []]) .skip,
    .branch (.between .and (.between .eq (.name "isCompound") (.num 0)) (.between .eq (.name "IsInterIntra") (.num 0)))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.call "Clip1" [.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j")])])])])
      (.branch (.between .eq (.name "compound_type") (.name "COMPOUND_AVERAGE"))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.call "Clip1" [.call "Round2" [.between .plus (.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j")) (.at (.at (.at (.name "preds") (.num 1)) (.name "i")) (.name "j")), .between .plus (.num 1) (.name "InterPostRound")]])])])])
        (.branch (.between .eq (.name "compound_type") (.name "COMPOUND_DISTANCE"))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.call "Clip1" [.call "Round2" [.between .plus (.between .times (.name "FwdWeight") (.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j"))) (.between .times (.name "BckWeight") (.at (.at (.at (.name "preds") (.num 1)) (.name "i")) (.name "j"))), .between .plus (.num 4) (.name "InterPostRound")]])])])])
          (.block [
            .invoke "process_7_11_3_14" [.name "preds", .name "plane", .name "x", .name "y", .name "w", .name "h"] []]))),
    .branch (.between .eq (.name "motion_mode") (.name "OBMC"))
      (.block [
        .invoke "process_7_11_3_9" [.name "plane", .name "w", .name "h"] []]) .skip]

/-- Av1 7.11.3.2, from its words. -/
def process_7_11_3_2 : Function where
  name := "process_7_11_3_2"
  «section» := "7.11.3.2"
  parameters := ["isCompound"]
  body := [
    .assign (.name "InterRound0") .is (.num 3),
    .assign (.name "InterRound1") .is (.paren (.choice (.name "isCompound") (.num 7) (.num 11))),
    .branch (.between .eq (.name "BitDepth") (.num 12))
      (.block [
        .assign (.name "InterRound0") .is (.between .plus (.name "InterRound0") (.num 2))]) .skip,
    .branch (.between .and (.between .eq (.name "BitDepth") (.num 12)) (.between .eq (.name "isCompound") (.num 0)))
      (.block [
        .assign (.name "InterRound1") .is (.between .minus (.name "InterRound1") (.num 2))]) .skip,
    .assign (.name "InterPostRound") .is (.between .minus (.between .times (.num 2) (.name "FILTER_BITS")) (.paren (.between .plus (.name "InterRound0") (.name "InterRound1"))))]

/-- Av1 7.11.3.3, from its words. -/
def process_7_11_3_3 : Function where
  name := "process_7_11_3_3"
  «section» := "7.11.3.3"
  parameters := ["plane", "refIdx", "x", "y", "mv"]
  body := [
    .require (.between .ge (.between .times (.num 2) (.name "FrameWidth")) (.at (.name "RefUpscaledWidth") (.name "refIdx"))),
    .require (.between .ge (.between .times (.num 2) (.name "FrameHeight")) (.at (.name "RefFrameHeight") (.name "refIdx"))),
    .require (.between .le (.name "FrameWidth") (.between .times (.num 16) (.at (.name "RefUpscaledWidth") (.name "refIdx")))),
    .require (.between .le (.name "FrameHeight") (.between .times (.num 16) (.at (.name "RefFrameHeight") (.name "refIdx")))),
    .assign (.name "xScale") .is (.between .over (.paren (.between .plus (.paren (.between .left (.at (.name "RefUpscaledWidth") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.paren (.between .over (.name "FrameWidth") (.num 2))))) (.name "FrameWidth")),
    .assign (.name "yScale") .is (.between .over (.paren (.between .plus (.paren (.between .left (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.paren (.between .over (.name "FrameHeight") (.num 2))))) (.name "FrameHeight")),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .assign (.name "halfSample") .is (.paren (.between .left (.num 1) (.paren (.between .minus (.name "SUBPEL_BITS") (.num 1))))),
    .assign (.name "origX") .is (.paren (.between .plus (.between .plus (.paren (.between .left (.name "x") (.name "SUBPEL_BITS"))) (.paren (.between .right (.paren (.between .times (.num 2) (.at (.name "mv") (.num 1)))) (.name "subX")))) (.name "halfSample"))),
    .assign (.name "origY") .is (.paren (.between .plus (.between .plus (.paren (.between .left (.name "y") (.name "SUBPEL_BITS"))) (.paren (.between .right (.paren (.between .times (.num 2) (.at (.name "mv") (.num 0)))) (.name "subY")))) (.name "halfSample"))),
    .assign (.name "baseX") .is (.paren (.between .minus (.between .times (.name "origX") (.name "xScale")) (.paren (.between .left (.name "halfSample") (.name "REF_SCALE_SHIFT"))))),
    .assign (.name "baseY") .is (.paren (.between .minus (.between .times (.name "origY") (.name "yScale")) (.paren (.between .left (.name "halfSample") (.name "REF_SCALE_SHIFT"))))),
    .assign (.name "off") .is (.paren (.between .over (.paren (.between .left (.num 1) (.paren (.between .minus (.name "SCALE_SUBPEL_BITS") (.name "SUBPEL_BITS"))))) (.num 2))),
    .assign (.name "startX") .is (.paren (.between .plus (.call "Round2Signed" [.name "baseX", .between .minus (.between .plus (.name "REF_SCALE_SHIFT") (.name "SUBPEL_BITS")) (.name "SCALE_SUBPEL_BITS")]) (.name "off"))),
    .assign (.name "startY") .is (.paren (.between .plus (.call "Round2Signed" [.name "baseY", .between .minus (.between .plus (.name "REF_SCALE_SHIFT") (.name "SUBPEL_BITS")) (.name "SCALE_SUBPEL_BITS")]) (.name "off"))),
    .assign (.name "stepX") .is (.call "Round2Signed" [.name "xScale", .between .minus (.name "REF_SCALE_SHIFT") (.name "SCALE_SUBPEL_BITS")]),
    .assign (.name "stepY") .is (.call "Round2Signed" [.name "yScale", .between .minus (.name "REF_SCALE_SHIFT") (.name "SCALE_SUBPEL_BITS")])]

/-- Av1 7.11.3.4, from its words. -/
def process_7_11_3_4 : Function where
  name := "process_7_11_3_4"
  «section» := "7.11.3.4"
  parameters := ["plane", "refIdx", "x", "y", "xStep", "yStep", "w", "h", "candRow", "candCol"]
  body := [
    .branch (.between .eq (.name "refIdx") (.before .minus (.num 1)))
      (.block [
        .assign (.name "ref") .is (.name "CurrFrame")])
      (.block [
        .assign (.name "ref") .is (.at (.name "FrameStore") (.name "refIdx"))]),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .assign (.name "lastX") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefUpscaledWidth") (.name "refIdx")) (.name "subX"))) (.name "subX"))) (.num 1)),
    .assign (.name "lastY") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "subY"))) (.name "subY"))) (.num 1)),
    .assign (.name "intermediateHeight") .is (.between .plus (.paren (.between .right (.paren (.between .minus (.between .plus (.between .times (.paren (.between .minus (.name "h") (.num 1))) (.name "yStep")) (.paren (.between .left (.num 1) (.name "SCALE_SUBPEL_BITS")))) (.num 1))) (.name "SCALE_SUBPEL_BITS"))) (.num 8)),
    .assign (.name "interpFilter") .is (.at (.at (.at (.name "InterpFilters") (.name "candRow")) (.name "candCol")) (.num 1)),
    .branch (.between .le (.name "w") (.num 4))
      (.block [
        .branch (.between .or (.between .eq (.name "interpFilter") (.name "EIGHTTAP")) (.between .eq (.name "interpFilter") (.name "EIGHTTAP_SHARP")))
          (.block [
            .assign (.name "interpFilter") .is (.num 4)])
          (.branch (.between .eq (.name "interpFilter") (.name "EIGHTTAP_SMOOTH"))
            (.block [
              .assign (.name "interpFilter") .is (.num 5)]) .skip)]) .skip,
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "intermediateHeight")) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .assign (.name "p") .is (.between .plus (.name "x") (.between .times (.name "xStep") (.name "c"))),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 8)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.at (.at (.name "Subpel_Filters") (.name "interpFilter")) (.between .bitAnd (.paren (.between .right (.name "p") (.num 6))) (.name "SUBPEL_MASK"))) (.name "t")) (.at (.at (.at (.name "ref") (.name "plane")) (.call "Clip3" [.num 0, .name "lastY", .between .minus (.between .plus (.paren (.between .right (.name "y") (.num 10))) (.name "r")) (.num 3)])) (.call "Clip3" [.num 0, .name "lastX", .between .minus (.between .plus (.paren (.between .right (.name "p") (.num 10))) (.name "t")) (.num 3)])))),
            .assign (.at (.at (.name "intermediate") (.name "r")) (.name "c")) .is (.call "Round2" [.name "s", .name "InterRound0"])])]),
    .assign (.name "interpFilter") .is (.at (.at (.at (.name "InterpFilters") (.name "candRow")) (.name "candCol")) (.num 0)),
    .branch (.between .le (.name "h") (.num 4))
      (.block [
        .branch (.between .or (.between .eq (.name "interpFilter") (.name "EIGHTTAP")) (.between .eq (.name "interpFilter") (.name "EIGHTTAP_SHARP")))
          (.block [
            .assign (.name "interpFilter") .is (.num 4)])
          (.branch (.between .eq (.name "interpFilter") (.name "EIGHTTAP_SMOOTH"))
            (.block [
              .assign (.name "interpFilter") .is (.num 5)]) .skip)]) .skip,
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "h")) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .assign (.name "p") .is (.between .plus (.paren (.between .bitAnd (.name "y") (.num 1023))) (.between .times (.name "yStep") (.name "r"))),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 8)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.at (.at (.name "Subpel_Filters") (.name "interpFilter")) (.between .bitAnd (.paren (.between .right (.name "p") (.num 6))) (.name "SUBPEL_MASK"))) (.name "t")) (.at (.at (.name "intermediate") (.between .plus (.paren (.between .right (.name "p") (.num 10))) (.name "t"))) (.name "c")))),
            .assign (.at (.at (.name "pred") (.name "r")) (.name "c")) .is (.call "Round2" [.name "s", .name "InterRound1"])])])]

/-- Av1 7.11.3.5, from its words. -/
def process_7_11_3_5 : Function where
  name := "process_7_11_3_5"
  «section» := "7.11.3.5"
  parameters := ["useWarp", "plane", "refList", "x", "y", "i8", "j8", "w", "h"]
  body := [
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.at (.name "RefFrame") (.name "refList")) (.name "LAST_FRAME"))),
    .assign (.name "ref") .is (.at (.name "FrameStore") (.name "refIdx")),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .assign (.name "lastX") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefUpscaledWidth") (.name "refIdx")) (.name "subX"))) (.name "subX"))) (.num 1)),
    .assign (.name "lastY") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "subY"))) (.name "subY"))) (.num 1)),
    .assign (.name "srcX") .is (.between .left (.paren (.between .plus (.between .plus (.name "x") (.between .times (.name "j8") (.num 8))) (.num 4))) (.name "subX")),
    .assign (.name "srcY") .is (.between .left (.paren (.between .plus (.between .plus (.name "y") (.between .times (.name "i8") (.num 8))) (.num 4))) (.name "subY")),
    .branch (.between .eq (.name "useWarp") (.num 1))
      (.block [
        .assign (.name "warpParams") .is (.name "LocalWarpParams")])
      (.block [
        .assign (.name "warpParams") .is (.at (.name "gm_params") (.at (.name "RefFrame") (.name "refList")))]),
    .assign (.name "dstX") .is (.between .plus (.between .plus (.between .times (.at (.name "warpParams") (.num 2)) (.name "srcX")) (.between .times (.at (.name "warpParams") (.num 3)) (.name "srcY"))) (.at (.name "warpParams") (.num 0))),
    .assign (.name "dstY") .is (.between .plus (.between .plus (.between .times (.at (.name "warpParams") (.num 4)) (.name "srcX")) (.between .times (.at (.name "warpParams") (.num 5)) (.name "srcY"))) (.at (.name "warpParams") (.num 1))),
    .invoke "process_7_11_3_6" [.name "warpParams"] [{ name := some "warpValid", to := .name "warpValid", merged := false }, { name := some "alpha", to := .name "alpha", merged := false }, { name := some "beta", to := .name "beta", merged := false }, { name := some "gamma", to := .name "gamma", merged := false }, { name := some "delta", to := .name "delta", merged := false }],
    .assign (.name "x4") .is (.between .right (.name "dstX") (.name "subX")),
    .assign (.name "y4") .is (.between .right (.name "dstY") (.name "subY")),
    .assign (.name "ix4") .is (.between .right (.name "x4") (.name "WARPEDMODEL_PREC_BITS")),
    .assign (.name "sx4") .is (.between .bitAnd (.name "x4") (.paren (.between .minus (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))) (.num 1)))),
    .assign (.name "iy4") .is (.between .right (.name "y4") (.name "WARPEDMODEL_PREC_BITS")),
    .assign (.name "sy4") .is (.between .bitAnd (.name "y4") (.paren (.between .minus (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))) (.num 1)))),
    .forLoop (.assign (.name "i1") .is (.before .minus (.num 7))) (.between .lt (.name "i1") (.num 8)) (.step (.after (.name "i1") true))
      (.block [
        .forLoop (.assign (.name "i2") .is (.before .minus (.num 4))) (.between .lt (.name "i2") (.num 4)) (.step (.after (.name "i2") true))
          (.block [
            .assign (.name "sx") .is (.between .plus (.between .plus (.name "sx4") (.between .times (.name "alpha") (.name "i2"))) (.between .times (.name "beta") (.name "i1"))),
            .assign (.name "offs") .is (.between .plus (.call "Round2" [.name "sx", .name "WARPEDDIFF_PREC_BITS"]) (.name "WARPEDPIXEL_PREC_SHIFTS")),
            .assign (.name "s") .is (.num 0),
            .forLoop (.assign (.name "i3") .is (.num 0)) (.between .lt (.name "i3") (.num 8)) (.step (.after (.name "i3") true))
              (.block [
                .assign (.name "s") .plus (.between .times (.at (.at (.name "Warped_Filters") (.name "offs")) (.name "i3")) (.at (.at (.at (.name "ref") (.name "plane")) (.call "Clip3" [.num 0, .name "lastY", .between .plus (.name "iy4") (.name "i1")])) (.call "Clip3" [.num 0, .name "lastX", .between .plus (.between .minus (.between .plus (.name "ix4") (.name "i2")) (.num 3)) (.name "i3")])))]),
            .assign (.at (.at (.name "intermediate") (.paren (.between .plus (.name "i1") (.num 7)))) (.paren (.between .plus (.name "i2") (.num 4)))) .is (.call "Round2" [.name "s", .name "InterRound0"])])]),
    .forLoop (.assign (.name "i1") .is (.before .minus (.num 4))) (.between .lt (.name "i1") (.call "Min" [.num 4, .between .minus (.between .minus (.name "h") (.between .times (.name "i8") (.num 8))) (.num 4)])) (.step (.after (.name "i1") true))
      (.block [
        .forLoop (.assign (.name "i2") .is (.before .minus (.num 4))) (.between .lt (.name "i2") (.call "Min" [.num 4, .between .minus (.between .minus (.name "w") (.between .times (.name "j8") (.num 8))) (.num 4)])) (.step (.after (.name "i2") true))
          (.block [
            .assign (.name "sy") .is (.between .plus (.between .plus (.name "sy4") (.between .times (.name "gamma") (.name "i2"))) (.between .times (.name "delta") (.name "i1"))),
            .assign (.name "offs") .is (.between .plus (.call "Round2" [.name "sy", .name "WARPEDDIFF_PREC_BITS"]) (.name "WARPEDPIXEL_PREC_SHIFTS")),
            .assign (.name "s") .is (.num 0),
            .forLoop (.assign (.name "i3") .is (.num 0)) (.between .lt (.name "i3") (.num 8)) (.step (.after (.name "i3") true))
              (.block [
                .assign (.name "s") .plus (.between .times (.at (.at (.name "Warped_Filters") (.name "offs")) (.name "i3")) (.at (.at (.name "intermediate") (.paren (.between .plus (.between .plus (.name "i1") (.name "i3")) (.num 4)))) (.paren (.between .plus (.name "i2") (.num 4)))))]),
            .assign (.at (.at (.name "pred") (.between .plus (.between .plus (.between .times (.name "i8") (.num 8)) (.name "i1")) (.num 4))) (.between .plus (.between .plus (.between .times (.name "j8") (.num 8)) (.name "i2")) (.num 4))) .is (.call "Round2" [.name "s", .name "InterRound1"])])])]

/-- Av1 7.11.3.6, from its words. -/
def process_7_11_3_6 : Function where
  name := "process_7_11_3_6"
  «section» := "7.11.3.6"
  parameters := ["warpParams"]
  body := [
    .assign (.name "alpha0") .is (.call "Clip3" [.before .minus (.num 32768), .num 32767, .between .minus (.at (.name "warpParams") (.num 2)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS")))]),
    .assign (.name "beta0") .is (.call "Clip3" [.before .minus (.num 32768), .num 32767, .at (.name "warpParams") (.num 3)]),
    .invoke "process_7_11_3_7" [.at (.name "warpParams") (.num 2)] [{ name := some "divShift", to := .name "divShift", merged := false }, { name := some "divFactor", to := .name "divFactor", merged := false }],
    .assign (.name "v") .is (.paren (.between .left (.at (.name "warpParams") (.num 4)) (.name "WARPEDMODEL_PREC_BITS"))),
    .assign (.name "gamma0") .is (.call "Clip3" [.before .minus (.num 32768), .num 32767, .call "Round2Signed" [.between .times (.name "v") (.name "divFactor"), .name "divShift"]]),
    .assign (.name "w") .is (.paren (.between .times (.at (.name "warpParams") (.num 3)) (.at (.name "warpParams") (.num 4)))),
    .assign (.name "delta0") .is (.call "Clip3" [.before .minus (.num 32768), .num 32767, .between .minus (.between .minus (.at (.name "warpParams") (.num 5)) (.call "Round2Signed" [.between .times (.name "w") (.name "divFactor"), .name "divShift"])) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS")))]),
    .assign (.name "alpha") .is (.between .left (.call "Round2Signed" [.name "alpha0", .name "WARP_PARAM_REDUCE_BITS"]) (.name "WARP_PARAM_REDUCE_BITS")),
    .assign (.name "beta") .is (.between .left (.call "Round2Signed" [.name "beta0", .name "WARP_PARAM_REDUCE_BITS"]) (.name "WARP_PARAM_REDUCE_BITS")),
    .assign (.name "gamma") .is (.between .left (.call "Round2Signed" [.name "gamma0", .name "WARP_PARAM_REDUCE_BITS"]) (.name "WARP_PARAM_REDUCE_BITS")),
    .assign (.name "delta") .is (.between .left (.call "Round2Signed" [.name "delta0", .name "WARP_PARAM_REDUCE_BITS"]) (.name "WARP_PARAM_REDUCE_BITS")),
    .branch (.between .ge (.between .plus (.between .times (.num 4) (.call "Abs" [.name "alpha"])) (.between .times (.num 7) (.call "Abs" [.name "beta"]))) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))))
      (.block [
        .assign (.name "warpValid") .is (.num 0)])
      (.branch (.between .ge (.between .plus (.between .times (.num 4) (.call "Abs" [.name "gamma"])) (.between .times (.num 4) (.call "Abs" [.name "delta"]))) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))))
        (.block [
          .assign (.name "warpValid") .is (.num 0)])
        (.block [
          .assign (.name "warpValid") .is (.num 1)]))]

/-- Av1 7.11.3.7, from its words. -/
def process_7_11_3_7 : Function where
  name := "process_7_11_3_7"
  «section» := "7.11.3.7"
  parameters := ["d"]
  body := [
    .assign (.name "n") .is (.call "FloorLog2" [.call "Abs" [.name "d"]]),
    .assign (.name "e") .is (.between .minus (.call "Abs" [.name "d"]) (.paren (.between .left (.num 1) (.name "n")))),
    .branch (.between .gt (.name "n") (.name "DIV_LUT_BITS"))
      (.block [
        .assign (.name "f") .is (.call "Round2" [.name "e", .between .minus (.name "n") (.name "DIV_LUT_BITS")])])
      (.block [
        .assign (.name "f") .is (.between .left (.name "e") (.paren (.between .minus (.name "DIV_LUT_BITS") (.name "n"))))]),
    .assign (.name "divShift") .is (.paren (.between .plus (.name "n") (.name "DIV_LUT_PREC_BITS"))),
    .branch (.between .lt (.name "d") (.num 0))
      (.block [
        .assign (.name "divFactor") .is (.before .minus (.at (.name "Div_Lut") (.name "f")))])
      (.block [
        .assign (.name "divFactor") .is (.at (.name "Div_Lut") (.name "f"))])]

/-- Av1 7.11.3.8, from its words. -/
def process_7_11_3_8 : Function where
  name := "process_7_11_3_8"
  «section» := "7.11.3.8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "A") (.name "i")) (.name "j")) .is (.num 0)]),
        .assign (.at (.name "Bx") (.name "i")) .is (.num 0),
        .assign (.at (.name "By") (.name "i")) .is (.num 0)]),
    .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "midY") .is (.between .minus (.between .plus (.between .times (.name "MiRow") (.num 4)) (.between .times (.name "h4") (.num 2))) (.num 1)),
    .assign (.name "midX") .is (.between .minus (.between .plus (.between .times (.name "MiCol") (.num 4)) (.between .times (.name "w4") (.num 2))) (.num 1)),
    .assign (.name "suy") .is (.between .times (.name "midY") (.num 8)),
    .assign (.name "sux") .is (.between .times (.name "midX") (.num 8)),
    .assign (.name "duy") .is (.between .plus (.name "suy") (.at (.at (.name "Mv") (.num 0)) (.num 0))),
    .assign (.name "dux") .is (.between .plus (.name "sux") (.at (.at (.name "Mv") (.num 0)) (.num 1))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumSamples")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "sy") .is (.between .minus (.at (.at (.name "CandList") (.name "i")) (.num 0)) (.name "suy")),
        .assign (.name "sx") .is (.between .minus (.at (.at (.name "CandList") (.name "i")) (.num 1)) (.name "sux")),
        .assign (.name "dy") .is (.between .minus (.at (.at (.name "CandList") (.name "i")) (.num 2)) (.name "duy")),
        .assign (.name "dx") .is (.between .minus (.at (.at (.name "CandList") (.name "i")) (.num 3)) (.name "dux")),
        .branch (.between .and (.between .lt (.call "Abs" [.between .minus (.name "sx") (.name "dx")]) (.name "LS_MV_MAX")) (.between .lt (.call "Abs" [.between .minus (.name "sy") (.name "dy")]) (.name "LS_MV_MAX")))
          (.block [
            .assign (.at (.at (.name "A") (.num 0)) (.num 0)) .plus (.between .plus (.call "ls_product" [.name "sx", .name "sx"]) (.num 8)),
            .assign (.at (.at (.name "A") (.num 0)) (.num 1)) .plus (.between .plus (.call "ls_product" [.name "sx", .name "sy"]) (.num 4)),
            .assign (.at (.at (.name "A") (.num 1)) (.num 1)) .plus (.between .plus (.call "ls_product" [.name "sy", .name "sy"]) (.num 8)),
            .assign (.at (.name "Bx") (.num 0)) .plus (.between .plus (.call "ls_product" [.name "sx", .name "dx"]) (.num 8)),
            .assign (.at (.name "Bx") (.num 1)) .plus (.between .plus (.call "ls_product" [.name "sy", .name "dx"]) (.num 4)),
            .assign (.at (.name "By") (.num 0)) .plus (.between .plus (.call "ls_product" [.name "sx", .name "dy"]) (.num 4)),
            .assign (.at (.name "By") (.num 1)) .plus (.between .plus (.call "ls_product" [.name "sy", .name "dy"]) (.num 8))]) .skip]),
    .assign (.name "det") .is (.between .minus (.between .times (.at (.at (.name "A") (.num 0)) (.num 0)) (.at (.at (.name "A") (.num 1)) (.num 1))) (.between .times (.at (.at (.name "A") (.num 0)) (.num 1)) (.at (.at (.name "A") (.num 0)) (.num 1)))),
    .branch (.between .eq (.name "det") (.num 0))
      (.block [
        .assign (.name "LocalValid") .is (.num 0)])
      (.block [
        .assign (.name "LocalValid") .is (.num 1)]),
    .branch (.between .eq (.name "det") (.num 0))
      (.block [
        .give none]) .skip,
    .invoke "process_7_11_3_7" [.name "det"] [{ name := some "divShift", to := .name "divShift", merged := false }, { name := some "divFactor", to := .name "divFactor", merged := false }],
    .assign (.name "divShift") .minus (.name "WARPEDMODEL_PREC_BITS"),
    .branch (.between .lt (.name "divShift") (.num 0))
      (.block [
        .assign (.name "divFactor") .is (.between .left (.name "divFactor") (.paren (.before .minus (.name "divShift")))),
        .assign (.name "divShift") .is (.num 0)]) .skip,
    .assign (.at (.name "LocalWarpParams") (.num 2)) .is (.call "diag" [.between .minus (.between .times (.at (.at (.name "A") (.num 1)) (.num 1)) (.at (.name "Bx") (.num 0))) (.between .times (.at (.at (.name "A") (.num 0)) (.num 1)) (.at (.name "Bx") (.num 1)))]),
    .assign (.at (.name "LocalWarpParams") (.num 3)) .is (.call "nondiag" [.between .plus (.between .times (.before .minus (.at (.at (.name "A") (.num 0)) (.num 1))) (.at (.name "Bx") (.num 0))) (.between .times (.at (.at (.name "A") (.num 0)) (.num 0)) (.at (.name "Bx") (.num 1)))]),
    .assign (.at (.name "LocalWarpParams") (.num 4)) .is (.call "nondiag" [.between .minus (.between .times (.at (.at (.name "A") (.num 1)) (.num 1)) (.at (.name "By") (.num 0))) (.between .times (.at (.at (.name "A") (.num 0)) (.num 1)) (.at (.name "By") (.num 1)))]),
    .assign (.at (.name "LocalWarpParams") (.num 5)) .is (.call "diag" [.between .plus (.between .times (.before .minus (.at (.at (.name "A") (.num 0)) (.num 1))) (.at (.name "By") (.num 0))) (.between .times (.at (.at (.name "A") (.num 0)) (.num 0)) (.at (.name "By") (.num 1)))]),
    .assign (.name "mvx") .is (.at (.at (.name "Mv") (.num 0)) (.num 1)),
    .assign (.name "mvy") .is (.at (.at (.name "Mv") (.num 0)) (.num 0)),
    .assign (.name "vx") .is (.between .minus (.between .times (.name "mvx") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3)))))) (.paren (.between .plus (.between .times (.name "midX") (.paren (.between .minus (.at (.name "LocalWarpParams") (.num 2)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS")))))) (.between .times (.name "midY") (.at (.name "LocalWarpParams") (.num 3)))))),
    .assign (.name "vy") .is (.between .minus (.between .times (.name "mvy") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3)))))) (.paren (.between .plus (.between .times (.name "midX") (.at (.name "LocalWarpParams") (.num 4))) (.between .times (.name "midY") (.paren (.between .minus (.at (.name "LocalWarpParams") (.num 5)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))))))))),
    .assign (.at (.name "LocalWarpParams") (.num 0)) .is (.call "Clip3" [.before .minus (.name "WARPEDMODEL_TRANS_CLAMP"), .between .minus (.name "WARPEDMODEL_TRANS_CLAMP") (.num 1), .name "vx"]),
    .assign (.at (.name "LocalWarpParams") (.num 1)) .is (.call "Clip3" [.before .minus (.name "WARPEDMODEL_TRANS_CLAMP"), .between .minus (.name "WARPEDMODEL_TRANS_CLAMP") (.num 1), .name "vy"])]

/-- Av1 7.11.3.9, from its words. -/
def process_7_11_3_9 : Function where
  name := "process_7_11_3_9"
  «section» := "7.11.3.9"
  parameters := ["plane", "w", "h"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .branch (.name "AvailU")
      (.block [
        .branch (.between .ge (.call "get_plane_residual_size" [.name "MiSize", .name "plane"]) (.name "BLOCK_8X8"))
          (.block [
            .assign (.name "pass") .is (.num 0),
            .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
            .assign (.name "x4") .is (.name "MiCol"),
            .assign (.name "y4") .is (.name "MiRow"),
            .assign (.name "nCount") .is (.num 0),
            .assign (.name "nLimit") .is (.call "Min" [.num 4, .at (.name "Mi_Width_Log2") (.name "MiSize")]),
            .whileLoop (.between .and (.between .lt (.name "nCount") (.name "nLimit")) (.between .lt (.name "x4") (.call "Min" [.name "MiCols", .between .plus (.name "MiCol") (.name "w4")])))
              (.block [
                .assign (.name "candRow") .is (.between .minus (.name "MiRow") (.num 1)),
                .assign (.name "candCol") .is (.between .bitOr (.name "x4") (.num 1)),
                .assign (.name "candSz") .is (.at (.at (.name "MiSizes") (.name "candRow")) (.name "candCol")),
                .assign (.name "step4") .is (.call "Clip3" [.num 2, .num 16, .at (.name "Num_4x4_Blocks_Wide") (.name "candSz")]),
                .branch (.between .gt (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.num 0)) (.name "INTRA_FRAME"))
                  (.block [
                    .assign (.name "nCount") .plus (.num 1),
                    .assign (.name "predW") .is (.call "Min" [.name "w", .between .right (.paren (.between .times (.name "step4") (.name "MI_SIZE"))) (.name "subX")]),
                    .assign (.name "predH") .is (.call "Min" [.between .right (.name "h") (.num 1), .between .right (.num 32) (.name "subY")]),
                    .assign (.name "mask") .is (.call "get_obmc_mask" [.name "predH"]),
                    .step (.call "predict_overlap" [])]) .skip,
                .assign (.name "x4") .plus (.name "step4")])]) .skip]) .skip,
    .branch (.name "AvailL")
      (.block [
        .assign (.name "pass") .is (.num 1),
        .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
        .assign (.name "x4") .is (.name "MiCol"),
        .assign (.name "y4") .is (.name "MiRow"),
        .assign (.name "nCount") .is (.num 0),
        .assign (.name "nLimit") .is (.call "Min" [.num 4, .at (.name "Mi_Height_Log2") (.name "MiSize")]),
        .whileLoop (.between .and (.between .lt (.name "nCount") (.name "nLimit")) (.between .lt (.name "y4") (.call "Min" [.name "MiRows", .between .plus (.name "MiRow") (.name "h4")])))
          (.block [
            .assign (.name "candCol") .is (.between .minus (.name "MiCol") (.num 1)),
            .assign (.name "candRow") .is (.between .bitOr (.name "y4") (.num 1)),
            .assign (.name "candSz") .is (.at (.at (.name "MiSizes") (.name "candRow")) (.name "candCol")),
            .assign (.name "step4") .is (.call "Clip3" [.num 2, .num 16, .at (.name "Num_4x4_Blocks_High") (.name "candSz")]),
            .branch (.between .gt (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.num 0)) (.name "INTRA_FRAME"))
              (.block [
                .assign (.name "nCount") .plus (.num 1),
                .assign (.name "predW") .is (.call "Min" [.between .right (.name "w") (.num 1), .between .right (.num 32) (.name "subX")]),
                .assign (.name "predH") .is (.call "Min" [.name "h", .between .right (.paren (.between .times (.name "step4") (.name "MI_SIZE"))) (.name "subY")]),
                .assign (.name "mask") .is (.call "get_obmc_mask" [.name "predW"]),
                .step (.call "predict_overlap" [])]) .skip,
            .assign (.name "y4") .plus (.name "step4")])]) .skip]

/-- Av1 7.11.3.10, from its words. -/
def process_7_11_3_10 : Function where
  name := "process_7_11_3_10"
  «section» := "7.11.3.10"
  parameters := ["plane", "predX", "predY", "predW", "predH", "pass", "obmcPred", "mask"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "predH") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "predW") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .eq (.name "pass") (.num 0))
              (.block [
                .assign (.name "m") .is (.at (.name "mask") (.name "i"))])
              (.block [
                .assign (.name "m") .is (.at (.name "mask") (.name "j"))]),
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "predY") (.name "i"))) (.between .plus (.name "predX") (.name "j"))) .is (.call "Round2" [.between .plus (.between .times (.name "m") (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "predY") (.name "i"))) (.between .plus (.name "predX") (.name "j")))) (.between .times (.paren (.between .minus (.num 64) (.name "m"))) (.at (.at (.name "obmcPred") (.name "i")) (.name "j"))), .num 6])])])]

/-- Av1 7.11.3.11, from its words. -/
def process_7_11_3_11 : Function where
  name := "process_7_11_3_11"
  «section» := "7.11.3.11"
  parameters := ["w", "h"]
  body := [
    .branch (.before .not (.there (.at (.at (.at (.at (.at (.name "WedgeMasks") (.name "MiSize")) (.num 0)) (.num 0)) (.num 0)) (.num 0))))
      (.step (.call "initialise_wedge_mask_table" [])) .skip,
    .block [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
        (.block [
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.at (.at (.at (.at (.at (.name "WedgeMasks") (.name "MiSize")) (.name "wedge_sign")) (.name "wedge_index")) (.name "i")) (.name "j"))])])]]

/-- Av1 7.11.3.12, from its words. -/
def process_7_11_3_12 : Function where
  name := "process_7_11_3_12"
  «section» := "7.11.3.12"
  parameters := ["preds", "w", "h"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "diff") .is (.call "Abs" [.between .minus (.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j")) (.at (.at (.at (.name "preds") (.num 1)) (.name "i")) (.name "j"))]),
            .assign (.name "diff") .is (.call "Round2" [.name "diff", .between .plus (.paren (.between .minus (.name "BitDepth") (.num 8))) (.name "InterPostRound")]),
            .assign (.name "m") .is (.call "Clip3" [.num 0, .num 64, .between .plus (.num 38) (.between .over (.name "diff") (.num 16))]),
            .branch (.name "mask_type")
              (.assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.between .minus (.num 64) (.name "m")))
              (.assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.name "m"))])])]

/-- Av1 7.11.3.13, from its words. -/
def process_7_11_3_13 : Function where
  name := "process_7_11_3_13"
  «section» := "7.11.3.13"
  parameters := ["w", "h"]
  body := [
    .assign (.name "sizeScale") .is (.between .over (.name "MAX_SB_SIZE") (.call "Max" [.name "h", .name "w"])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .eq (.name "interintra_mode") (.name "II_V_PRED"))
              (.block [
                .assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.at (.name "Ii_Weights_1d") (.between .times (.name "i") (.name "sizeScale")))])
              (.branch (.between .eq (.name "interintra_mode") (.name "II_H_PRED"))
                (.block [
                  .assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.at (.name "Ii_Weights_1d") (.between .times (.name "j") (.name "sizeScale")))])
                (.branch (.between .eq (.name "interintra_mode") (.name "II_SMOOTH_PRED"))
                  (.block [
                    .assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.at (.name "Ii_Weights_1d") (.between .times (.call "Min" [.name "i", .name "j"]) (.name "sizeScale")))])
                  (.block [
                    .assign (.at (.at (.name "Mask") (.name "i")) (.name "j")) .is (.num 32)])))])])]

/-- Av1 7.11.3.14, from its words. -/
def process_7_11_3_14 : Function where
  name := "process_7_11_3_14"
  «section» := "7.11.3.14"
  parameters := ["preds", "plane", "dstX", "dstY", "w", "h"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "h")) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "w")) (.step (.after (.name "x") true))
          (.block [
            .branch (.between .or (.paren (.between .and (.before .not (.name "subX")) (.before .not (.name "subY")))) (.paren (.between .and (.name "interintra") (.before .not (.name "wedge_interintra")))))
              (.block [
                .assign (.name "m") .is (.at (.at (.name "Mask") (.name "y")) (.name "x"))])
              (.branch (.between .and (.name "subX") (.before .not (.name "subY")))
                (.block [
                  .assign (.name "m") .is (.call "Round2" [.between .plus (.at (.at (.name "Mask") (.name "y")) (.between .times (.num 2) (.name "x"))) (.at (.at (.name "Mask") (.name "y")) (.between .plus (.between .times (.num 2) (.name "x")) (.num 1))), .num 1])])
                (.block [
                  .assign (.name "m") .is (.call "Round2" [.between .plus (.between .plus (.between .plus (.at (.at (.name "Mask") (.between .times (.num 2) (.name "y"))) (.between .times (.num 2) (.name "x"))) (.at (.at (.name "Mask") (.between .times (.num 2) (.name "y"))) (.between .plus (.between .times (.num 2) (.name "x")) (.num 1)))) (.at (.at (.name "Mask") (.between .plus (.between .times (.num 2) (.name "y")) (.num 1))) (.between .times (.num 2) (.name "x")))) (.at (.at (.name "Mask") (.between .plus (.between .times (.num 2) (.name "y")) (.num 1))) (.between .plus (.between .times (.num 2) (.name "x")) (.num 1))), .num 2])])),
            .branch (.name "interintra")
              (.block [
                .assign (.name "pred0") .is (.call "Clip1" [.call "Round2" [.at (.at (.at (.name "preds") (.num 0)) (.name "y")) (.name "x"), .name "InterPostRound"]]),
                .assign (.name "pred1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dstY"))) (.between .plus (.name "x") (.name "dstX"))),
                .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dstY"))) (.between .plus (.name "x") (.name "dstX"))) .is (.call "Round2" [.between .plus (.between .times (.name "m") (.name "pred1")) (.between .times (.paren (.between .minus (.num 64) (.name "m"))) (.name "pred0")), .num 6])])
              (.block [
                .assign (.name "pred0") .is (.at (.at (.at (.name "preds") (.num 0)) (.name "y")) (.name "x")),
                .assign (.name "pred1") .is (.at (.at (.at (.name "preds") (.num 1)) (.name "y")) (.name "x")),
                .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dstY"))) (.between .plus (.name "x") (.name "dstX"))) .is (.call "Clip1" [.call "Round2" [.between .plus (.between .times (.name "m") (.name "pred0")) (.between .times (.paren (.between .minus (.num 64) (.name "m"))) (.name "pred1")), .between .plus (.num 6) (.name "InterPostRound")]])])])])]

/-- Av1 7.11.3.15, from its words. -/
def process_7_11_3_15 : Function where
  name := "process_7_11_3_15"
  «section» := "7.11.3.15"
  parameters := ["candRow", "candCol"]
  body := [
    .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.num 2)) (.step (.after (.name "refList") true))
      (.block [
        .assign (.name "h") .is (.at (.name "OrderHints") (.at (.at (.at (.name "RefFrames") (.name "candRow")) (.name "candCol")) (.name "refList"))),
        .assign (.at (.name "dist") (.name "refList")) .is (.call "Clip3" [.num 0, .name "MAX_FRAME_DISTANCE", .call "Abs" [.call "get_relative_dist" [.name "h", .name "OrderHint"]]])]),
    .assign (.name "d0") .is (.at (.name "dist") (.num 1)),
    .assign (.name "d1") .is (.at (.name "dist") (.num 0)),
    .assign (.name "order") .is (.between .le (.name "d0") (.name "d1")),
    .branch (.between .or (.between .eq (.name "d0") (.num 0)) (.between .eq (.name "d1") (.num 0)))
      (.block [
        .assign (.name "FwdWeight") .is (.at (.at (.name "Quant_Dist_Lookup") (.num 3)) (.name "order")),
        .assign (.name "BckWeight") .is (.at (.at (.name "Quant_Dist_Lookup") (.num 3)) (.between .minus (.num 1) (.name "order")))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "c0") .is (.at (.at (.name "Quant_Dist_Weight") (.name "i")) (.name "order")),
            .assign (.name "c1") .is (.at (.at (.name "Quant_Dist_Weight") (.name "i")) (.between .minus (.num 1) (.name "order"))),
            .branch (.name "order")
              (.block [
                .branch (.between .gt (.between .times (.name "d0") (.name "c0")) (.between .times (.name "d1") (.name "c1")))
                  (.leave) .skip])
              (.block [
                .branch (.between .lt (.between .times (.name "d0") (.name "c0")) (.between .times (.name "d1") (.name "c1")))
                  (.leave) .skip])]),
        .assign (.name "FwdWeight") .is (.at (.at (.name "Quant_Dist_Lookup") (.name "i")) (.name "order")),
        .assign (.name "BckWeight") .is (.at (.at (.name "Quant_Dist_Lookup") (.name "i")) (.between .minus (.num 1) (.name "order")))])]

/-- Av1 7.11.4, from its words. -/
def process_7_11_4 : Function where
  name := "process_7_11_4"
  «section» := "7.11.4"
  parameters := ["plane", "startX", "startY", "x", "y", "txSz"]
  body := [
    .assign (.name "w") .is (.at (.name "Tx_Width") (.name "txSz")),
    .assign (.name "h") .is (.at (.name "Tx_Height") (.name "txSz")),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "palette") .is (.name "palette_colors_y")])
      (.branch (.between .eq (.name "plane") (.num 1))
        (.block [
          .assign (.name "palette") .is (.name "palette_colors_u")])
        (.block [
          .assign (.name "palette") .is (.name "palette_colors_v")])),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "map") .is (.name "ColorMapY")])
      (.block [
        .assign (.name "map") .is (.name "ColorMapUV")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "startY") (.name "i"))) (.between .plus (.name "startX") (.name "j"))) .is (.at (.name "palette") (.at (.at (.name "map") (.between .plus (.between .times (.name "y") (.num 4)) (.name "i"))) (.between .plus (.between .times (.name "x") (.num 4)) (.name "j"))))])])]

/-- Av1 7.11.5, from its words. -/
def process_7_11_5 : Function where
  name := "process_7_11_5"
  «section» := "7.11.5"
  parameters := ["plane", "startX", "startY", "txSz"]
  body := [
    .assign (.name "w") .is (.at (.name "Tx_Width") (.name "txSz")),
    .assign (.name "h") .is (.at (.name "Tx_Height") (.name "txSz")),
    .assign (.name "subX") .is (.name "subsampling_x"),
    .assign (.name "subY") .is (.name "subsampling_y"),
    .branch (.between .eq (.name "plane") (.num 1))
      (.block [
        .assign (.name "alpha") .is (.name "CflAlphaU")])
      (.block [
        .assign (.name "alpha") .is (.name "CflAlphaV")]),
    .assign (.name "lumaAvg") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "lumaY") .is (.between .left (.paren (.between .plus (.name "startY") (.name "i"))) (.name "subY")),
        .assign (.name "lumaY") .is (.call "Min" [.name "lumaY", .between .minus (.name "MaxLumaH") (.paren (.between .left (.num 1) (.name "subY")))]),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "lumaX") .is (.between .left (.paren (.between .plus (.name "startX") (.name "j"))) (.name "subX")),
            .assign (.name "lumaX") .is (.call "Min" [.name "lumaX", .between .minus (.name "MaxLumaW") (.paren (.between .left (.num 1) (.name "subX")))]),
            .assign (.name "t") .is (.num 0),
            .forLoop (.assign (.name "dy") .is (.num 0)) (.between .le (.name "dy") (.name "subY")) (.assign (.name "dy") .plus (.num 1))
              (.forLoop (.assign (.name "dx") .is (.num 0)) (.between .le (.name "dx") (.name "subX")) (.assign (.name "dx") .plus (.num 1))
                (.assign (.name "t") .plus (.at (.at (.at (.name "CurrFrame") (.num 0)) (.between .plus (.name "lumaY") (.name "dy"))) (.between .plus (.name "lumaX") (.name "dx"))))),
            .assign (.name "v") .is (.between .left (.name "t") (.paren (.between .minus (.between .minus (.num 3) (.name "subX")) (.name "subY")))),
            .assign (.at (.at (.name "L") (.name "i")) (.name "j")) .is (.name "v"),
            .assign (.name "lumaAvg") .plus (.name "v")])]),
    .assign (.name "lumaAvg") .is (.call "Round2" [.name "lumaAvg", .between .plus (.at (.name "Tx_Width_Log2") (.name "txSz")) (.at (.name "Tx_Height_Log2") (.name "txSz"))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "dc") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "startY") (.name "i"))) (.between .plus (.name "startX") (.name "j"))),
            .assign (.name "scaledLuma") .is (.call "Round2Signed" [.between .times (.name "alpha") (.paren (.between .minus (.at (.at (.name "L") (.name "i")) (.name "j")) (.name "lumaAvg"))), .num 6]),
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "startY") (.name "i"))) (.between .plus (.name "startX") (.name "j"))) .is (.call "Clip1" [.between .plus (.name "dc") (.name "scaledLuma")])])])]

end Codecs.Av1
