import MainTail
import MediumBasis

namespace G018Medium
open G018AP G018Tail G018Fine

-- These two numerical input families are not assumed by the proven
-- initial certificate or by the analytic high-range estimate.
theorem three_targets (smallMod : Remaining) (middle : FiniteBounds) :
    BMOR ∧ SmallQ ∧ Blanket ∧ Stronger ∧ Earlier ∧
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) := by
  obtain ⟨hopt,hbm,hst,he,hsmall,hbt⟩ := from_finite_data smallMod
  exact ⟨hbm,hsmall,hbt.mpr (medium middle),hst,he,hopt⟩

end G018Medium
#print axioms G018Medium.three_targets
