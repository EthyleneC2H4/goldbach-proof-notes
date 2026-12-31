import GmBridge
import Main

namespace G018Tail

theorem finite_suffices (hf : FiniteInput) :
    G018AP.BMOR ∧ SmallQ ∧ (Blanket ↔ RemainingMedium) :=
  two_targets gm_applied LFunction_ne_zero_of_half_lt_re hf

theorem all_large (q a : ℕ) (x : ℝ)
    (hl : 3 ≤ q) (hu : q ≤ 10^4) (ha : a.Coprime q) (hx : 10^13 ≤ x) :
    |G018AP.mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x) :=
  high_blanket (gm_applied LFunction_ne_zero_of_half_lt_re) q a x hl hu ha hx

end G018Tail

#print axioms G018Tail.finite_suffices
#print axioms G018Tail.all_large
