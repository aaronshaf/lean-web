-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 9.2 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 9.2. -/
def is_transpose : Function where
  name := "is_transpose"
  «section» := "9.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "pos") .is (.num 0)) (.between .lt (.name "pos") (.between .times (.name "w") (.name "h"))) (.step (.after (.name "pos") true))
      (.block [
        .assign (.name "x1") .is (.between .mod (.at (.name "T_wxh") (.name "pos")) (.name "w")),
        .assign (.name "y1") .is (.between .over (.at (.name "T_wxh") (.name "pos")) (.name "w")),
        .assign (.name "x2") .is (.between .mod (.at (.name "T_hxw") (.name "pos")) (.name "h")),
        .assign (.name "y2") .is (.between .over (.at (.name "T_hxw") (.name "pos")) (.name "h")),
        .branch (.between .or (.between .ne (.name "x1") (.name "y2")) (.between .ne (.name "y1") (.name "x2")))
          (.give (some (.num 0))) .skip]),
    .give (some (.num 1))]

/-- Av1 9.2. -/
def Default_Scan_4x4 : Table where
  name := "Default_Scan_4x4"
  «section» := "9.2"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfeb7adc963258410]

/-- Av1 9.2. -/
def Mcol_Scan_4x4 : Table where
  name := "Mcol_Scan_4x4"
  «section» := "9.2"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfb73ea62d951c840]

/-- Av1 9.2. -/
def Mrow_Scan_4x4 : Table where
  name := "Mrow_Scan_4x4"
  «section» := "9.2"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfedcba9876543210]

/-- Av1 9.2. -/
def Default_Scan_4x8 : Table where
  name := "Default_Scan_4x8"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xffb7dd5f99b4f1593e9172e0d51d8930d0511020]

/-- Av1 9.2. -/
def Mcol_Scan_4x8 : Table where
  name := "Mcol_Scan_4x8"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xfeef37ace3f6ad2728c2ee6b16a4a1e629062080]

/-- Av1 9.2. -/
def Mrow_Scan_4x8 : Table where
  name := "Mrow_Scan_4x8"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820]

/-- Av1 9.2. -/
def Default_Scan_8x4 : Table where
  name := "Default_Scan_8x4"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xfdfcfb74eeaf0cda6cac9e88b9646a8e04980500]

/-- Av1 9.2. -/
def Mcol_Scan_8x4 : Table where
  name := "Mcol_Scan_8x4"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xfdde7f59c6ed5a5e5184dcd63d4942cc521c4100]

/-- Av1 9.2. -/
def Mrow_Scan_8x4 : Table where
  name := "Mrow_Scan_8x4"
  «section» := "9.2"
  sizes := [.num 32]
  values := .numbers [32] 5 (0) [
    0xffbbcdeb38bdab49ca307b9ac5a928398a418820]

/-- Av1 9.2. -/
def Default_Scan_8x8 : Table where
  name := "Default_Scan_8x8"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffedefdbdf35ba77e6b74efacec95e5cf59d92bcb9e31aa371538718d51b8a9c2885a4cc1442d2660611283089408040]

/-- Av1 9.2. -/
def Mcol_Scan_8x8 : Table where
  name := "Mcol_Scan_8x8"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xff7be77d73c7fb6ba6796386f75b65755345f34b24714304ef3ae36d32c3eb2aa2692282e71a61651241e30a20610200]

/-- Av1 9.2. -/
def Mrow_Scan_8x8 : Table where
  name := "Mrow_Scan_8x8"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]

/-- Av1 9.2. -/
def Default_Scan_8x16 : Table where
  name := "Default_Scan_8x16"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0x78d5727a12613b68b531f9105d335894f1780e592b4874b0f70c5523385470760a511b2834328426898c0a80c921610c11140c8090420080,
    0xfffbbfdedbfe75dd9fdf4db9affae7b32deafe796bc976b4ff1c7563b956747e1a715ba93633fd186d539915f37c16694b88f5b2fb146543]

/-- Av1 9.2. -/
def Mcol_Scan_8x16 : Table where
  name := "Mcol_Scan_8x16"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0xf7cf5e3b74e5c376cd5a3364c583f5cb562b54a54274c95223448502f3c74e1b3464c172c54a13244481f1c3460b14244070c14203040400,
    0xffdf7e7bf5e7c77edd7a73e5c787fddb766bd5a7467cd97263c58706fbd76e5bb566c57ad56a53a54685f9d3664b95264478d16243850604]

/-- Av1 9.2. -/
def Mrow_Scan_8x16 : Table where
  name := "Mrow_Scan_8x16"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,
    0xfffbefcf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c0]

/-- Av1 9.2. -/
def Default_Scan_16x8 : Table where
  name := "Default_Scan_16x8"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0x8f5b2f414654378d5727312613b68b531f2105d335894f1710e592b4874b0f00c552338547005288d941a0109a2630019242c01114004800,
    0xffbff5fddf67dedbf1fcebbb3daf7d36e6bf47d73d996f5791e796bc976b4f81c7563b95674771a715ba93633f6186d539915f37516694b8]

/-- Av1 9.2. -/
def Mcol_Scan_16x8 : Table where
  name := "Mcol_Scan_16x8"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0xef9ebc76e9cb87ed9ab466c98b06eb96ac56a94a85e992a446890a04e78e9c3668c983e58a9426488902e3868c16284881e1828406080800,
    0xffbefcf7ebcf8ffdbaf4e7cb8f0efbb6ecd7ab4e8df9b2e4c78b0e0cf7aedcb76acd8bf5aad4a74a8d0af3a6cc972a4c89f1a2c4870a0c08]

/-- Av1 9.2. -/
def Mrow_Scan_16x8 : Table where
  name := "Mrow_Scan_16x8"
  «section» := "9.2"
  sizes := [.num 128]
  values := .numbers [128] 7 (0) [
    0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,
    0xfffbefcf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c0]

/-- Av1 9.2. -/
def Default_Scan_16x16 : Table where
  name := "Default_Scan_16x16"
  «section» := "9.2"
  sizes := [.num 256]
  values := .numbers [256] 8 (0) [
    0x2837465564738291a090817263544536271809081726354453627180706152433425160706152433425160504132231405041322314030211203021120100100,
    0x78695a4b3c2d1e0f0e1d2c3b4a5968778695a4b3c2d1e0d0c1b2a39485766758493a2b1c0d0c1b2a39485766758493a2b1c0b0a192837465564738291a0b0a19,
    0xe6f5f4e5d6c7b8a99a8b7c6d5e4f3f4e5d6c7b8a99a8b7c6d5e4f3f2e3d4c5b6a798897a6b5c4d3e2f1f2e3d4c5b6a798897a6b5c4d3e2f1f0e1d2c3b4a59687,
    0xfffeefdfeefdfceddecfbfceddecfbfaebdccdbeaf9faebdccdbeaf9f8e9dacbbcad9e8f7f8e9dacbbcad9e8f7f6e7d8c9baab9c8d7e6f5f6e7d8c9baab9c8d7]

/-- Av1 9.2. -/
def Mcol_Scan_16x16 : Table where
  name := "Mcol_Scan_16x16"
  «section» := "9.2"
  sizes := [.num 256]
  values := .numbers [256] 8 (0) [
    0xf3e3d3c3b3a393837363534333231303f2e2d2c2b2a292827262524232221202f1e1d1c1b1a191817161514131211101f0e0d0c0b0a090807060504030201000,
    0xf7e7d7c7b7a797877767574737271707f6e6d6c6b6a696867666564636261606f5e5d5c5b5a595857565554535251505f4e4d4c4b4a494847464544434241404,
    0xfbebdbcbbbab9b8b7b6b5b4b3b2b1b0bfaeadacabaaa9a8a7a6a5a4a3a2a1a0af9e9d9c9b9a999897969594939291909f8e8d8c8b8a898887868584838281808,
    0xffefdfcfbfaf9f8f7f6f5f4f3f2f1f0ffeeedecebeae9e8e7e6e5e4e3e2e1e0efdedddcdbdad9d8d7d6d5d4d3d2d1d0dfcecdcccbcac9c8c7c6c5c4c3c2c1c0c]

/-- Av1 9.2. -/
def Mrow_Scan_16x16 : Table where
  name := "Mrow_Scan_16x16"
  «section» := "9.2"
  sizes := [.num 256]
  values := .numbers [256] 8 (0) [
    0x3f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x7f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49484746454443424140,
    0xbfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
    0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0]

/-- Av1 9.2. -/
def Default_Scan_16x32 : Table where
  name := "Default_Scan_16x32"
  «section» := "9.2"
  sizes := [.num 512]
  values := .numbers [512] 9 (0) [
    0x411ccc855230dc5019052410272319508a3613860128038988a6441a8982e0838184a4431a0942c07301448433120540c50208c846140290062220981060210900c4011010400200,
    0x3c1a4b44b1e0b43c0f7034584b3522550c7734164943b160741cd060ac94694429d8ce58248e8561c06b0162a249a10ea662b920722a0d83160a14920ce8652b11c70290d02d4091,
    0x5c2a5348b3e1b4bc4f9044604f3723558cb754265147b361749c3f88405e4e36a3156ca74c224f46b2e1347c2f803c5c4d3622d54c97441e4d45b260f45c1f78385a4c35a2952c87,
    0x7c3a5b4cb5e2b53c8fb05468533924560cf77436594bb562751c7fa850665238a415ece76c32574ab4e234fc6fa04c64513823d5ccd7642e5549b461f4dc5f9848625037a395acc7,
    0x9c4a6350b7e3b5bccfd06470573b25568d379446614fb763759cbfc8606e563aa5166d278c425f4eb6e3357cafc05c6c553a24d64d17843e5d4db662f55c9fb8586a5439a4962d07,
    0xbc5a6b54b9e4b63d0ff074785b3d26570d77b4566953b964761cffe870765a3ca616ed67ac526752b8e435fcefe06c74593c25d6cd57a44e6551b863f5dcdfd86872583ba596ad47,
    0xb757fe9e5eb71f71a9cd62ef96daf53fe7e4eaf1b6fa8cce2af76caed3a7ff2f1f538bb6d3e63137ab5d729b3e97fc7c5d3e26d74d97c45e6d55ba64f65d1ff8787a5c3da6972d87,
    0xffffbdffdf777ff9edef73ff7eceef3b7ffaf5f739bbed7fe7d5dbe66f75d9ffc7a7b5cbde6b73d8ffbfa3b3caddeb33b8ebffdbcfd8e4eeb579cc6dfadff5f375f91b9d566f197d]

/-- Av1 9.2. -/
def Default_Scan_32x16 : Table where
  name := "Default_Scan_32x16"
  «section» := "9.2"
  sizes := [.num 512]
  values := .numbers [512] 9 (0) [
    0x2419d0ca56238e0521a002450473321548c371406400813918ca8451b09c300038988a6441a8982e00309488634128580051210cc48150010464230a000622209800421200044000,
    0x83c9a8b64c1e8b83e0070b4986b452a590e7834968963c1687800d1612cd4895431dcd059250ec581d0030564a34a214ec672c124742b0e00162a249a10ea662b920722a0d801429,
    0x85caa9368c3e9b8be4090c4a06f472b598eb854a69167c369789e3088c09e6e46ab196ea84ca28f66c2e9387e2080bc9c6d462ad94e98449e8d65c268f85e1078b89a6c45aa992e8,
    0x87cba9b6cc5eab93e80b0d4a873492c5a0ef874b6996bc56a791e70a8d0a67248ac19eee86cb2976ac4ea38fe60a0cca471482bd9ced864ae9569c469f8de5098c8a27047ab99aec,
    0x89ccaa370c7ebb9bec0d0e4b0774b2d5a8f3894c6a16fc76b799eb0c8e0ae764aad1a6f288cc29f6ec6eb397ea0c0dcac754a2cda4f1884be9d6dc66af95e90b8d8aa7449ac9a2f0,
    0x8bcdaab74c9ecba3f00f0f4b87b4d2e5b0f78b4d6a973c96c7a1ef0e8f0b67a4cae1aef68acd2a772c8ec39fee0e0ecb4794c2ddacf58a4cea571c86bf9ded0d8e8b2784bad9aaf4,
    0xeb7d53ebe6ebf2373aacde32fb6eafd0fe9e5eb71f71a9cd62ef96daf53e65f3f27578db7d4667157bb65769d3f90fcbc7d4e2edb4f98c4dead75ca6cfa5f10f8f8ba7c4dae9b2f8,
    0xfff7ffdbfef7f73fbeeeff2ff9edef73f75fbf67779dbfd4febd7dce6efb5f98fcfabb7ccdeebb3f87fc7a7b5cbde6b73d8fbb7dfd1d9e56ef599dc75fecbf6f3f6393bad5e731b7]

/-- Av1 9.2. -/
def Default_Scan_32x32 : Table where
  name := "Default_Scan_32x32"
  «section» := "9.2"
  sizes := [.num 1024]
  values := .numbers [1024] 10 (0) [
    0x12067218a5310e34092150120404e230ca42146611c280240809c461948428cc238500380c12888319045098070182511063208a1300a02046210c240140408c42184801804108803008211002000400,
    0x3a0c92a88b1b04d0b80f0382d1306b228a9320e74192551163609a1701a06056250d24414e631ca82246a12c2c0340c0ac4a1a48829cc63950448d42585805814148903390c5298871a0490a80b02829,
    0xc813048311406f238ad330eb4292952167619a5711e380a2190220805e270da46156651d28424ea32cac2346e13c30044100bc4e1b48c2acca3a50849d465958468dc278600781c1689835914549907,
    0xa0aa1b02a0a066290e24815e671da86256a52d2c434ee33cb02447214c34054140cc521c4902bcce3b50c4ad4a5a58869dc67960488e42986809824188a03791c5699875a1494a90b3b0cd2b88f1c051,
    0x2ccd23c5104bd4e5b58c6adca7a60889e4699684a8ec2b8700b82c1a8a839924589a077a1c96a98b5b14d4b90f3c0d12c8931d0550d8170583515073248b1340ef4392d5316b629a9721e781a2591263,
    0x2d8971e0590e81b0683916077258b5350f3449315416f639ad731eb82a2992267a1aa5b12e3c0b21d0320c06e2b0ea4a166691e28825ea72dac6356e53d30444f234cb42547615c38064180dc561d494,
    0x6457254d34454f635cb82647a16c3c0741c0ec5a1e4982dcd63d5144cd525c5906bdce7b60c8ae4a9a688a9ec6b9704c8f42d8780d8341c8b03b92c5a9a879a2498aa0b7b1cd6b98f5c1514c9133d0d5,
    0x7c1d16c9935d1554d9173e0d92e89b1f05d0f81f0783d1707b268b9360f74593555173649b1741ef83a2d9326ba2aa9b22e7c1b25d1363e0ba1f03a0e0762d0f24c16e6b1ea8a266a92e2c835ee73db0,
    0x93e30845f274db46557655d38464fa36cbc2747e17c3f1787d270bb368f94613755975651b3749f18422f93a6da32abb2ae9c2327d1b65e13a3f0be1f83c1e8b83d9345c9b07ba2c9aaa8b9b24d8ba0f,
    0xcab0bbb2cdaba8f9c2518ca137d1d56d9975e1594e91b3f0dd2f89f1fc9e2f4dc3ed1a4e5585dd966d5d47ce128c6509be8eab6ccbaf0aca748d9f86e97c4f8fe2f0fa4e1766d1f28c26eab2eaca366e,
    0xdaf8aea7c8f9fe6f1fa8e276ad2f2cc36eeb3eb0a467294e34855f675db86657a56d3c474fe37cbf378fd4713b56979661b7759f58523394a71a42afb3aedc332bd2b69e23a7f1be5f93c5e9b87da349,
    0x671bb769f98623795a75a52b3b4af1c432fd3b6de33abf2be9fa3c9eab8bdb34dcbb0fbc2d1aca939d2558da177e1d96e99b5f15d4f91f3fd1e4f55c5ed9a6e5d87de168d6549ce92ac6d0bbf0ecb74c,
    0xebb8fdc351ccb13bd2d5ada979e2598ea1b7f1dd6f99f5fd9e6f5dc7ee1a8e6589de96ad6d4bcf12cc750dbf8eeb7ccfafeaf2face376ed3f30c46f2b4eb4a567695e38865fa76dbc6757e57d3f5797d,
    0xbe2d9aea9b9f25d8fa1f7fe1e8f65c9ee9aae6d8bdf16cd754dcf92ec7d0fbfeef3fb0e4772d4f34c56f6b5eb8a667a96e3c875fe77dbf779fd8723b96a79a62b7b5af5c5333d4b71e43aff3bedfb3cd,
    0xf5bf5fd3d5edb97de359ceb1bbf2ddafa9f9fe9eaf6dcbef1ace758ddf96ed7d4fcff2f4fb4e5776d5f38c66fab6ebca767e97e3f97a7da72bbb6af9c6337d5b75e53b3f4bf1fc3d1ecb93dd355cdb17,
    0xffffef7fbff7bfdff3ddefb9fdff9eef7dcfeffaf6fbce777ed7f3fd7b7de73bbf6bf9fe3d9eeb9bdf35dcfb1fbff1ecf75cdef9aee7d8fdff6f5fb8e677ad6f3cc76feb7ebfb7afdc733bd6b79e63b7]

/-- Av1 9.2. -/
def Default_Scan_4x16 : Table where
  name := "Default_Scan_4x16"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffeefdeb7f39db3e35cafd31babc2daa7b299a3a2589f92179b81d69771959361548f51138b40d287309183205084040]

/-- Av1 9.2. -/
def Mcol_Scan_4x16 : Table where
  name := "Mcol_Scan_4x16"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffbdf3beb9e37db5d33cb1c3fbadb2baa9a279a59238a182f79d71b69961759551349141f38d30b28920718510308100]

/-- Av1 9.2. -/
def Mrow_Scan_4x16 : Table where
  name := "Mrow_Scan_4x16"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]

/-- Av1 9.2. -/
def Default_Scan_16x4 : Table where
  name := "Default_Scan_16x4"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xfeff9fbbd3deb7c39db3b35cafa31bab92daa78299a372589f62179b51d69741959331548f21138b10d2870091801400]

/-- Av1 9.2. -/
def Mcol_Scan_16x4 : Table where
  name := "Mcol_Scan_16x4"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xfef7cffae78ef6d74df2c70ceeb6cbeaa68ae69649e28608de75c7da6586d65545d24504ce34c3ca2482c61441c20400]

/-- Av1 9.2. -/
def Mrow_Scan_16x4 : Table where
  name := "Mrow_Scan_16x4"
  «section» := "9.2"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]

/-- Av1 9.2. -/
def Default_Scan_8x32 : Table where
  name := "Default_Scan_8x32"
  «section» := "9.2"
  sizes := [.num 256]
  values := .numbers [256] 8 (0) [
    0x3c352e275049423b342d261f48413a332c251e174039322b241d160f38312a231c150e073029221b140d0628211a130c052019120b0418110a03100902080100,
    0x7c756e679089827b746d665f88817a736c655e578079726b645d564f78716a635c554e477069625b544d463f68615a534c453e376059524b443d362f58514a43,
    0xbcb5aea7d0c9c2bbb4ada69fc8c1bab3aca59e97c0b9b2aba49d968fb8b1aaa39c958e87b0a9a29b948d867fa8a19a938c857e77a099928b847d766f98918a83,
    0xfffef7fdf6effcf5eee7fbf4ede6dffaf3ece5ded7f9f2ebe4ddd6cff8f1eae3dcd5cec7f0e9e2dbd4cdc6bfe8e1dad3ccc5beb7e0d9d2cbc4bdb6afd8d1cac3]

/-- Av1 9.2. -/
def Default_Scan_32x8 : Table where
  name := "Default_Scan_32x8"
  «section» := "9.2"
  sizes := [.num 256]
  values := .numbers [256] 8 (0) [
    0x87a6c5e40a29486786a5c4e30928476685a4c3e20827466584a3c2e10726456483a2c1e00625446382a1c00524436281a0042342618003224160022140012000,
    0x8faecdec1231506f8eadcceb11304f6e8daccbea102f4e6d8cabcae90f2e4d6c8baac9e80e2d4c6b8aa9c8e70d2c4b6a89a8c7e60c2b4a6988a7c6e50b2a4968,
    0x97b6d5f41a39587796b5d4f31938577695b4d3f21837567594b3d2f11736557493b2d1f01635547392b1d0ef1534537291b0cfee1433527190afceed13325170,
    0xffdffebfdefd9fbeddfc7f9ebddcfb5f7e9dbcdbfa3f5e7d9cbbdaf91f3e5d7c9bbad9f81e3d5c7b9ab9d8f71d3c5b7a99b8d7f61c3b5a7998b7d6f51b3a5978]

end Codecs.Av1
