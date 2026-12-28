import Delivery
import WeakBand

/-! Exact strength needed for the unsolved part of BKLNW Table 8.
No numerical bounds for the missing interval are declared as axioms.
OpenAI GPT-6 and Codex. -/
namespace G018Delivery
open G018Weak G018Bkl

theorem exact_remaining (hRH : RiemannHypothesis) :
    Target ↔ G018Phase.StartOnly Y :=
  narrow_iff hRH (all_signs hRH)

theorem suffices_nine (hRH : RiemannHypothesis) (h : WeakBound) : Target :=
  from_weak hRH (all_signs hRH) h

theorem given_Buthe_1_5 (hRH : RiemannHypothesis) (h : Buthe15) : Target :=
  from_published hRH (all_signs hRH) h

end G018Delivery
#print axioms G018Delivery.exact_remaining
#print axioms G018Delivery.suffices_nine
#print axioms G018Delivery.given_Buthe_1_5
