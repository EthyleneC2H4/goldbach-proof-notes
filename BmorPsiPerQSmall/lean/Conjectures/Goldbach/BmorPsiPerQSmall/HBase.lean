import Conjectures.Goldbach.BmorPsiPerQSmall.HM4dStage3bBatch

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/
noncomputable section
namespace High1042Glue
open High1042Engine

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b102102 : BaseBounds 102102 23040 448782 425742 :=
  baseBounds_of_checkBaseFast [2,3,7,11,13,17] 102102 23040 448782 425742 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b106590 : BaseBounds 106590 23040 452610 429570 :=
  baseBounds_of_checkBaseFast [2,3,5,11,17,19] 106590 23040 452610 429570 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b111826 : BaseBounds 111826 42240 429044 386804 :=
  baseBounds_of_checkBaseFast [2,11,13,17,23] 111826 42240 429044 386804 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b170170 : BaseBounds 170170 46080 755880 709800 :=
  baseBounds_of_checkBaseFast [2,5,7,11,13,17] 170170 46080 755880 709800 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b174174 : BaseBounds 174174 40320 822486 782166 :=
  baseBounds_of_checkBaseFast [2,3,7,11,13,29] 174174 40320 822486 782166 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b190190 : BaseBounds 190190 51840 830070 778230 :=
  baseBounds_of_checkBaseFast [2,5,7,11,13,19] 190190 51840 830070 778230 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b192270 : BaseBounds 192270 43008 827778 784770 :=
  baseBounds_of_checkBaseFast [2,3,5,13,17,29] 192270 43008 827778 784770 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b293930 : BaseBounds 293930 82944 1430848 1347904 :=
  baseBounds_of_checkBaseFast [2,5,7,13,17,19] 293930 82944 1430848 1347904 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b312018 : BaseBounds 312018 76032 1671522 1595490 :=
  baseBounds_of_checkBaseFast [2,3,7,17,19,23] 312018 76032 1671522 1595490 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b510510 : BaseBounds 510510 92160 2776560 2684400 :=
  baseBounds_of_checkBaseFast [2,3,5,7,11,13,17] 510510 92160 2776560 2684400 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b690690 : BaseBounds 690690 126720 4089030 3962310 :=
  baseBounds_of_checkBaseFast [2,3,5,7,11,13,23] 690690 126720 4089030 3962310 (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem b782782 : BaseBounds 782782 253440 4164974 3911534 :=
  baseBounds_of_checkBaseFast [2,7,11,13,17,23] 782782 253440 4164974 3911534 (by decide +kernel)
end High1042Glue
end
