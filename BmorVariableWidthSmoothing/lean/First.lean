import Packed

namespace G018Packed
open G018AP
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verify_first : verify 14 10 3 103 = true := by decide +kernel

theorem first_sixteen_thousand :
    IsLeast {c : ℝ | APRange 16000 c} (Real.sqrt 7/2) :=
  finite_best (by decide) (by decide) (by decide) verify_first

end G018Packed
#print axioms G018Packed.verify_first
#print axioms G018Packed.first_sixteen_thousand
