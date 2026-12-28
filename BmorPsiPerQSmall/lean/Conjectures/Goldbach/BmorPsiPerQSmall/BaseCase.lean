import Conjectures.Goldbach.BmorPsiPerQSmall.Initial

/- The limit 2^17 leaves at least one consecutive representative
   of each residue class beyond the last requested input. -/
namespace G018Packed
open G018AP

set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
theorem first_limit : verify 17 11 3 103 = true := by decide +kernel

theorem small_base : APRange 105000 (Real.sqrt 7/2) :=
  (finite_best (by decide) (by decide) (by decide) first_limit).1
end G018Packed
