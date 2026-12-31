import TwoResults
import Main

namespace G018Fine
open G018AP G018Tail

theorem effective_tail : Tail := applied LFunction_ne_zero_of_half_lt_re

theorem unconditional_large
    (d a : ℕ) (x : ℝ) (hl : 3 ≤ d) (hu : d ≤ 10^4) (ha : a.Coprime d)
    (hx : 17*10^11 ≤ x) :
    |mass d a ⌊x⌋₊ - x/d.totient| < x/(840*Real.log x) :=
  blanket_tail LFunction_ne_zero_of_half_lt_re d a x hl hu ha hx

theorem from_finite_data (h : Remaining) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
    BMOR ∧ Stronger ∧ Earlier ∧ SmallQ ∧ (Blanket ↔ Medium) :=
  combine_verified LFunction_ne_zero_of_half_lt_re h

end G018Fine
#print axioms G018Fine.effective_tail
#print axioms G018Fine.unconditional_large
#print axioms G018Fine.from_finite_data
