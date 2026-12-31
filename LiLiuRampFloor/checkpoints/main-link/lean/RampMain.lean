import RampApplied
import Main
namespace G018Ramp

theorem above {X : ℕ} (hx : 10^30 ≤ X) (he : Even X) :
    (1/3:ℝ)*X + X/3000 < total X :=
  large LFunction_ne_zero_of_half_lt_re hx he

theorem finite_iff : Frozen ↔ FiniteFloor :=
  finite_reduction LFunction_ne_zero_of_half_lt_re

end G018Ramp
#print axioms G018Ramp.above
#print axioms G018Ramp.finite_iff
