import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ictz_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 7) := by compute
example : Spec.ictz_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 32) := by compute
example : Spec.ictz_ 7 (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 6) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ictz_ 7 (BitVec.ofNat 7 10) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ictz_ 7 (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ictz_ 7 (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some none := by compute
example : Spec.idiv_ 64 Sx.U (BitVec.ofNat 64 9254555310453605642) (BitVec.ofNat 64 0) = some none := by compute
example : Spec.idiv_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some none := by compute
example : Spec.idiv_ 2 Sx.U (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (some (BitVec.ofNat 2 2)) := by compute
example : Spec.idiv_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 498004883) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.idiv_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some none := by compute
example : Spec.idiv_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some none := by compute
example : Spec.idiv_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.idiv_ 32 Sx.U (BitVec.ofNat 32 893230579) (BitVec.ofNat 32 1) = some (some (BitVec.ofNat 32 893230579)) := by compute
example : Spec.idiv_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (some (BitVec.ofNat 8 1)) := by compute
example : Spec.idiv_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 4294967295) = some (some (BitVec.ofNat 32 2147483649)) := by compute
example : Spec.idiv_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.idiv_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775807) = some (some (BitVec.ofNat 64 18446744073709551615)) := by compute
example : Spec.idiv_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some none := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.idiv_ 7 Sx.S (BitVec.ofNat 7 54) (BitVec.ofNat 7 0) = some none := by compute
example : Spec.idiv_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 247) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.idiv_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (some (BitVec.ofNat 32 4294967295)) := by compute
example : Spec.idiv_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 11560081655113156923) = some (some (BitVec.ofNat 64 18446744073709551615)) := by compute
example : Spec.idiv_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 51190797143855812465665840348720151437) (BitVec.ofNat 128 1) = some (some (BitVec.ofNat 128 51190797143855812465665840348720151437)) := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.idiv_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 60189) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.idiv_ 7 Sx.S (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.idiv_ 8 Sx.S (BitVec.ofNat 8 131) (BitVec.ofNat 8 0) = some none := by compute
example : Spec.idiv_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some none := by compute
example : Spec.idiv_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = some (some (BitVec.ofNat 16 65535)) := by compute
example : Spec.idiv_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some (some (BitVec.ofNat 32 1)) := by compute
example : Spec.idiv_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.idiv_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some none := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.idiv_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (some (BitVec.ofNat 16 1)) := by compute
example : Spec.idiv_ 33 Sx.U (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (some (BitVec.ofNat 128 170141183460469231731687303715884105729)) := by compute
example : Spec.idiv_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (some (BitVec.ofNat 128 340282366920938463463374607431768211455)) := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (some (BitVec.ofNat 64 1)) := by compute
example : Spec.idiv_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.idiv_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = some (some (BitVec.ofNat 16 65535)) := by compute
example : Spec.idiv_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.idiv_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 1949471239412126354) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.idiv_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (some (BitVec.ofNat 128 1)) := by compute
example : Spec.idiv_ 16 Sx.S (BitVec.ofNat 16 50371) (BitVec.ofNat 16 0) = some none := by compute
example : Spec.idiv_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8589934591) = some (some (BitVec.ofNat 33 4294967297)) := by compute
example : Spec.idiv_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.idiv_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some none := by compute
example : Spec.idiv_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 49458028781886450180662767668977203273) = some (some (BitVec.ofNat 128 3)) := by compute
example : Spec.idiv_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1717750741) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.idiv_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.idiv_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4294967295) = some none := by compute
example : Spec.idiv_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some none := by compute
example : Spec.idiv_ 33 Sx.S (BitVec.ofNat 33 4511236309) (BitVec.ofNat 33 0) = some none := by compute
example : Spec.idiv_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = some (some (BitVec.ofNat 7 63)) := by compute
example : Spec.idiv_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 69) = some (some (BitVec.ofNat 7 1)) := by compute
example : Spec.idiv_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.idiv_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some none := by compute
example : Spec.idiv_ 33 Sx.U (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (some (BitVec.ofNat 33 1)) := by compute
example : Spec.idiv_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (some (BitVec.ofNat 7 127)) := by compute
example : Spec.ieee_ 16 ((22 : Rat) / (7 : Rat)) = none := by compute
example : Spec.ieee_ 64 ((3 : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (FNMag.SUBNORM 2 (by decide +kernel)) := by compute
example : Spec.ieee_ 32 (100 : Rat) = some (FNMag.NORM 4718592 (6 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 32 ((1 : Rat) / (1 : Rat)) = some (FNMag.NORM 0 (0 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 64 (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat) = some FNMag.INF := by compute
example : Spec.ieee_ 64 ((7 : Rat) / (2 : Rat)) = some (FNMag.NORM 3377699720527872 (1 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 16 ((7 : Rat) / (5 : Rat)) = none := by compute
example : Spec.ieee_ 16 ((1 : Rat) / (2 : Rat)) = none := by compute
example : Spec.ieee_ 32 ((778457 : Rat) / (39 : Rat)) = some (FNMag.NORM 1831135 (14 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 32 (((-1) : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.ieee_ 16 (0 : Rat) = none := by compute
example : Spec.ieee_ 64 (((-1) : Rat) / (2 : Rat)) = none := by compute
example : Spec.ieee_ 32 ((-340282356779733661637539395458142568448) : Rat) = none := by compute
example : Spec.ieee_ 64 ((1 : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = some (FNMag.SUBNORM 2251799813685248 (by decide +kernel)) := by compute
example : Spec.ieee_ 64 (((-179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216) : Rat) / (1 : Rat)) = none := by compute
example : Spec.ieee_ 64 (((-22) : Rat) / (7 : Rat)) = none := by compute
example : Spec.ieee_ 16 ((3 : Rat) / (2 : Rat)) = none := by compute
example : Spec.ieee_ 64 (((-1) : Rat) / (44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304 : Rat)) = none := by compute
example : Spec.ieee_ 16 ((-1) : Rat) = none := by compute
example : Spec.ieee_ 32 ((-340282356779733661637539395458142568447) : Rat) = none := by compute
example : Spec.ieee_ 32 (((-3) : Rat) / (2 : Rat)) = none := by compute
example : Spec.ieee_ 32 ((3 : Rat) / (340282366920938463463374607431768211456 : Rat)) = some (FNMag.SUBNORM 6291456 (by decide +kernel)) := by compute
example : Spec.ieee_ 32 ((5 : Rat) / (2 : Rat)) = some (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 32 ((340282356779733661637539395458142568447 : Rat) / (1 : Rat)) = some (FNMag.NORM 8388607 (127 : Int) (by decide +kernel)) := by compute
example : Spec.ieee_ 32 (((-1) : Rat) / (170141183460469231731687303715884105728 : Rat)) = none := by compute
example : Spec.ieee_ 64 (((-7) : Rat) / (5 : Rat)) = none := by compute
example : Spec.ieee_ 32 ((1 : Rat) / (85070591730234615865843651857942052864 : Rat)) = some (FNMag.NORM 0 (-126) (by decide +kernel)) := by compute
example : Spec.ieee_ 16 (((-5) : Rat) / (2 : Rat)) = none := by compute
example : Spec.ieee_ 32 ((1 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (FNMag.SUBNORM 0 (by decide +kernel)) := by compute
example : Spec.ieee_ 32 ((340282356779733661637539395458142568448 : Rat) / (1 : Rat)) = some FNMag.INF := by compute
example : Spec.ieee_ 64 (((-3) : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = none := by compute
example : Spec.ieee_ 64 (((-3) : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = none := by compute
example : Spec.ieq_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 123) (BitVec.ofNat 7 64) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 27) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 55537) (BitVec.ofNat 16 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 463629012) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 16955415084813429665755107460502336787) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 2660230282) (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1817375991) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 307626980104257402070037739616805143046) (BitVec.ofNat 128 340282366920938463463374607431768211455) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 7876580037749969646) (BitVec.ofNat 64 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 154951481660710856029115924043676071745) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 12045213476344510244) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 65535) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 127) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 42643) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 79) (BitVec.ofNat 8 255) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 128 (BitVec.ofNat 128 200500412798991969229553033218316068555) (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 1354) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4191921750) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 8589934591) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 2) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32767) = BitVec.ofNat 32 1 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 13) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 6201565109) = BitVec.ofNat 32 0 := by compute
example : Spec.ieq_ 33 (BitVec.ofNat 33 3138884013) (BitVec.ofNat 33 8589934591) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 1 (BitVec.ofNat 1 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 1 (BitVec.ofNat 1 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 0 (BitVec.ofNat 0 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 173) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 2 (BitVec.ofNat 2 3) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 4668132196645943208) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 4294967296) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 127) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 94381640) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 30916) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 64 (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 2 (BitVec.ofNat 2 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 127) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 8589934591) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 188208654725554495646321843670444730137) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 32 (BitVec.ofNat 32 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 32767) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 2 (BitVec.ofNat 2 2) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 65535) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 128) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 16 (BitVec.ofNat 16 32768) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 64) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 18) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 255) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 8 (BitVec.ofNat 8 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 2 (BitVec.ofNat 2 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 7 (BitVec.ofNat 7 63) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 3579116825) = BitVec.ofNat 32 0 := by compute
example : Spec.ieqz_ 33 (BitVec.ofNat 33 0) = BitVec.ofNat 32 1 := by compute
example : Spec.iextend_ 16 32 Sx.S (BitVec.ofNat 16 65535) = none := by compute
example : Spec.iextend_ 1 16 Sx.U (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iextend_ 8 8 Sx.U (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 255) := by compute
example : Spec.iextend_ 128 1 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iextend_ 64 33 Sx.U (BitVec.ofNat 64 14429076913705760762) = some (BitVec.ofNat 64 4936218618) := by compute
example : Spec.iextend_ 0 64 Sx.U (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iextend_ 8 0 Sx.S (BitVec.ofNat 8 255) = none := by compute
example : Spec.iextend_ 64 32 Sx.S (BitVec.ofNat 64 13659293154941285753) = some (BitVec.ofNat 64 523449721) := by compute
example : Spec.iextend_ 33 0 Sx.U (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iextend_ 2 128 Sx.U (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iextend_ 32 1 Sx.U (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 1) := by compute
example : Spec.iextend_ 32 7 Sx.U (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.iextend_ 33 0 Sx.U (BitVec.ofNat 33 5778690975) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iextend_ 16 2 Sx.S (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iextend_ 64 0 Sx.U (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iextend_ 1 128 Sx.U (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.iextend_ 7 0 Sx.U (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iextend_ 64 1 Sx.S (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iextend_ 64 128 Sx.U (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.iextend_ 64 64 Sx.S (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.iextend_ 0 8 Sx.S (BitVec.ofNat 0 0) = none := by compute
example : Spec.iextend_ 8 32 Sx.S (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.iextend_ 2 128 Sx.U (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iextend_ 128 16 Sx.S (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.iextend_ 16 64 Sx.U (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.iextend_ 64 33 Sx.U (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iextend_ 32 64 Sx.U (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iextend_ 8 7 Sx.S (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iextend_ 32 32 Sx.U (BitVec.ofNat 32 2885356279) = some (BitVec.ofNat 32 2885356279) := by compute
example : Spec.iextend_ 8 7 Sx.S (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 255) := by compute
example : Spec.iextend_ 128 128 Sx.U (BitVec.ofNat 128 280310266698649427392436967929607414952) = some (BitVec.ofNat 128 280310266698649427392436967929607414952) := by compute
example : Spec.iextend_ 128 8 Sx.S (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iextend_ 16 64 Sx.S (BitVec.ofNat 16 29274) = some (BitVec.ofNat 16 29274) := by compute
example : Spec.iextend_ 8 32 Sx.S (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iextend_ 32 8 Sx.S (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iextend_ 7 16 Sx.U (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 63) := by compute
example : Spec.iextend_ 16 0 Sx.U (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iextend_ 32 0 Sx.S (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.iextend_ 2 1 Sx.S (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iextend_ 7 32 Sx.S (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute

end Wasm
