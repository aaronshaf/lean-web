import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (-64) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.POS (FNMag.NORM 1829903 (2 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 869852 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 6140887 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1012160919052590 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-537) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.NEG (FNMag.NORM 2351881 (32 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-63) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (26 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 64 (fN.POS (FNMag.NORM 516036600586158 (-2) (by decide +kernel))) = some [fN.POS (FNMag.NORM 251022528570082 (-1) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3474675 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NORM 3474675 (-75) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (-512) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (511 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3474675 (11 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 64 (fN.POS FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4874946 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 6140887 (-1) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 64 (fN.NEG FNMag.INF) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1885297 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 1865452045155277 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2617216618617683 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 32 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3474675 (-1) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.NORM 3835896155175178 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_4 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3296863744183466 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_5 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_ Choices.example_1 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsqrt_float_ 32 ((7 : Rat) / (2 : Rat)) = some (fN.POS (FNMag.NORM 7305041 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 32 ((340282356779733661637539395458142568448 : Rat) / (1 : Rat)) = some (fN.POS (FNMag.NORM 0 (64 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 64 (100 : Rat) = some (fN.POS (FNMag.NORM 1125899906842624 (3 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 16 ((167011 : Rat) / (38 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 ((22 : Rat) / (7 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 ((0 : Rat) / (1 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 (((-1) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 ((1 : Rat) / (44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868531094441973356216371319075554900311523529863270738021251442209537670585615720368478277635206809290837627671146574559986811484619929076208839082406056034304 : Rat)) = some (fN.POS (FNMag.NORM 0 (-511) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 16 ((1 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 (((-1) : Rat) / (1 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 ((3 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 (((-3) : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 (((-7) : Rat) / (5 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 (((-5) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 ((-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792) : Rat) = none := by compute
example : Spec.fsqrt_float_ 16 (((-22) : Rat) / (7 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 (179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791 : Rat) = some (fN.POS (FNMag.NORM 0 (512 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 64 (((-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791) : Rat) / (1 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 ((5 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 32 ((7 : Rat) / (5 : Rat)) = some (fN.POS (FNMag.NORM 1536927 (0 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 32 (((-340282366920938463463374607431768211456) : Rat) / (1 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 ((1 : Rat) / (1 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 16 (((-3) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 32 (((-1) : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 (((-1) : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 ((3 : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = some (fN.POS (FNMag.NORM 3296863744183466 (-512) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 64 ((1 : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = some (fN.POS (FNMag.NORM 1865452045155277 (-538) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 32 (((-3) : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 32 ((3 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (fN.POS (FNMag.NORM 6140887 (-75) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 32 (((-1) : Rat) / (85070591730234615865843651857942052864 : Rat)) = none := by compute
example : Spec.fsqrt_float_ 64 ((1 : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = some (fN.POS (FNMag.NORM 1865452045155277 (-512) (by decide +kernel))) := by compute
example : Spec.fsqrt_float_ 64 (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat) = some (fN.POS (FNMag.NORM 0 (512 : Int) (by decide +kernel))) := by compute
example : Spec.fsqrt_near_ 8 (((-22) : Rat) / (7 : Rat)) (-256) 255 = some ((29584878800134287930722386669719760456510481082071164112081412714021804623003648 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 64 (((-3) : Rat) / (2 : Rat)) (1 : Int) 9223372036854775807 = some ((18446744073709551615 : Rat) / (4 : Rat)) := by compute
example : Spec.fsqrt_near_ 128 ((1 : Rat) / (2 : Rat)) (-1) 1 = some ((3 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 0 (((-129126) : Rat) / (5 : Rat)) (-2) 2 = some ((10 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 1 (((-22) : Rat) / (7 : Rat)) (2 : Int) 0 = some ((1 : Rat) / (8 : Rat)) := by compute
example : Spec.fsqrt_near_ 16 (((-5) : Rat) / (2 : Rat)) (7 : Int) 65536 = some ((131073 : Rat) / (256 : Rat)) := by compute
example : Spec.fsqrt_near_ 32 ((100 : Rat) / (1 : Rat)) (0 : Int) 2147483648 = some ((4294967297 : Rat) / (2 : Rat)) := by compute
example : Spec.fsqrt_near_ 128 (((-351719) : Rat) / (85 : Rat)) (-1022) 100 = some ((4516704001341568718169879291857424643215167159592545263994930789088033479613211698709300492725489342530642861231768758111177092941462217640132791694816787374991418322299745317567093267481308114751258709171135769942058535893854379897032066902338284333729181580950230743278674554204302872158988327781808631447552 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 2 ((7 : Rat) / (5 : Rat)) (3 : Int) 4 = some ((9 : Rat) / (16 : Rat)) := by compute
example : Spec.fsqrt_near_ 2 ((5 : Rat) / (2 : Rat)) (-1) 1 = some ((3 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 32 ((22 : Rat) / (7 : Rat)) (-1) 2147483647 = some ((4294967295 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 7 (((-7) : Rat) / (5 : Rat)) (-65) 2 = some ((92233720368547758080 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 1 ((7 : Rat) / (2 : Rat)) (-3) 2 = some ((20 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 33 ((3 : Rat) / (2 : Rat)) (0 : Int) 0 = some ((1 : Rat) / (2 : Rat)) := by compute
example : Spec.fsqrt_near_ 8 (0 : Rat) (255 : Int) 128 = some ((257 : Rat) / (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Rat)) := by compute
example : Spec.fsqrt_near_ 0 (((-1) : Rat) / (1 : Rat)) (1 : Int) 2 = some ((5 : Rat) / (4 : Rat)) := by compute
example : Spec.fsqrt_near_ 16 (((-1) : Rat) / (2 : Rat)) (1 : Int) 65536 = some ((131073 : Rat) / (4 : Rat)) := by compute
example : Spec.fsqrt_near_ 32 ((0 : Rat) / (1 : Rat)) (-1022) 0 = some ((0 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 2 (1 : Rat) (0 : Int) 3 = some ((7 : Rat) / (2 : Rat)) := by compute
example : Spec.fsqrt_near_ 8 (((-3) : Rat) / (2 : Rat)) (-128) 255 = some ((86942144748299777414892212198816778027008 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 7 (((-5) : Rat) / (2 : Rat)) (63 : Int) 3 = some ((7 : Rat) / (18446744073709551616 : Rat)) := by compute
example : Spec.fsqrt_near_ 8 ((5 : Rat) / (2 : Rat)) (128 : Int) 128 = some ((257 : Rat) / (680564733841876926926749214863536422912 : Rat)) := by compute
example : Spec.fsqrt_near_ 0 ((1 : Rat) / (2 : Rat)) (1 : Int) 2 = some ((5 : Rat) / (4 : Rat)) := by compute
example : Spec.fsqrt_near_ 0 ((1 : Rat) / (2 : Rat)) (1 : Int) 1 = some ((3 : Rat) / (4 : Rat)) := by compute
example : Spec.fsqrt_near_ 32 (1 : Rat) (-1) 1 = some ((3 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_near_ 2 ((1 : Rat) / (1 : Rat)) (1 : Int) 2 = some ((1 : Rat) / (1 : Rat)) := by compute
example : Spec.fsqrt_scale_ 32 ((1012098 : Rat) / (26 : Rat)) = some (18 : Int) := by compute
example : Spec.fsqrt_scale_ 32 ((1 : Rat) / (85070591730234615865843651857942052864 : Rat)) = some (88 : Int) := by compute
example : Spec.fsqrt_scale_ 16 (100 : Rat) = none := by compute
example : Spec.fsqrt_scale_ 64 (((-7) : Rat) / (5 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 ((7 : Rat) / (2 : Rat)) = some (54 : Int) := by compute
example : Spec.fsqrt_scale_ 32 ((-340282366920938463463374607431768211456) : Rat) = none := by compute
example : Spec.fsqrt_scale_ 64 ((22 : Rat) / (7 : Rat)) = some (54 : Int) := by compute
example : Spec.fsqrt_scale_ 64 ((-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792) : Rat) = none := by compute
example : Spec.fsqrt_scale_ 16 (((-22) : Rat) / (7 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 32 (((-3) : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 16 (((-5) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 16 (((-3) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 32 ((1 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (100 : Int) := by compute
example : Spec.fsqrt_scale_ 32 ((3 : Rat) / (1427247692705959881058285969449495136382746624 : Rat)) = some (100 : Int) := by compute
example : Spec.fsqrt_scale_ 16 (0 : Rat) = none := by compute
example : Spec.fsqrt_scale_ 64 ((7 : Rat) / (5 : Rat)) = some (54 : Int) := by compute
example : Spec.fsqrt_scale_ 16 ((5 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 (179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791 : Rat) = some (-457) := by compute
example : Spec.fsqrt_scale_ 16 (1 : Rat) = none := by compute
example : Spec.fsqrt_scale_ 16 ((1 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 16 ((3 : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 ((-1) : Rat) = none := by compute
example : Spec.fsqrt_scale_ 64 (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat) = some (-458) := by compute
example : Spec.fsqrt_scale_ 64 (((-1) : Rat) / (2 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 32 ((-340282356779733661637539395458142568447) : Rat) = none := by compute
example : Spec.fsqrt_scale_ 64 ((3 : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = some (566 : Int) := by compute
example : Spec.fsqrt_scale_ 32 (((-1) : Rat) / (85070591730234615865843651857942052864 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 (((-1) : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 (((-1) : Rat) / (404804506614621236704990693437834614099113299528284236713802716054860679135990693783920767402874248990374155728633623822779617474771586953734026799881477019843034848553132722728933815484186432682479535356945490137124014966849385397236206711298319112681620113024717539104666829230461005064372655017292012526615415482186989568 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 (((-3) : Rat) / (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 : Rat)) = none := by compute
example : Spec.fsqrt_scale_ 64 ((1 : Rat) / (89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608 : Rat)) = some (566 : Int) := by compute
example : Spec.fsqrt_scale_ 32 (340282356779733661637539395458142568448 : Rat) = some (-38) := by compute
example : Spec.fsub_ Choices.example_1 16 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_2 16 (fN.NEG FNMag.INF) (fN.NEG FNMag.INF) = none := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 32 (fN.NEG FNMag.INF) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_3 16 (fN.POS FNMag.INF) (fN.POS FNMag.INF) = none := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_5 32 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2743930147078675 (16 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2743998866555411 (16 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.POS (FNMag.NORM 2936602641130882 (2 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.NORM 5552238 (-2) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.NEG FNMag.INF) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS FNMag.INF) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_1 16 (fN.POS FNMag.INF) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.NEG (FNMag.NORM 3762572645505404 (-255) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3762572645505404 (-255) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 5242880 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 32 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 7864158 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 7864158 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 3 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2097152 (2 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 3377699720527872 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 443914437238404 (4 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4265528595004680 (3 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 32 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 6226105 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1048576 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG FNMag.INF) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 64 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS FNMag.INF) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.NORM 7078327 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 64 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_2 32 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_4 32 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_3 32 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = some [fN.POS (FNMag.NAN 4194304 (by decide +kernel)), fN.NEG (FNMag.NAN 4194304 (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_5 64 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [fN.NEG (FNMag.NORM 1 (52 : Int) (by decide +kernel))] := by compute
example : Spec.fsub_ Choices.example_1 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG FNMag.INF) = some [fN.POS FNMag.INF] := by compute

end Wasm
