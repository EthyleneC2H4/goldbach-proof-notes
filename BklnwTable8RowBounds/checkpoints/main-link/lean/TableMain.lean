import Main
import PublishedBridge

/-!
The exact remaining interval for Table 8. The sole analytic input to the
previous construction is now applied via the desk's Main.lean.
Original assembly assisted by OpenAI GPT-6 and Codex.
-/

namespace G018TableMain
open G018Mesh G018Bkl G018Weak G018Phase

theorem signs : EndSigns := G018Delivery.all_signs riemannHypothesis

theorem later : ∀ r ∈ Rows.tail, satisfied r :=
  G018Delivery.after_first riemannHypothesis

theorem high_part :
    ∀ x : ℝ, (3156000000:ℝ)^2 ≤ x → Relative x (193378/10^13) :=
  G018Weak.top riemannHypothesis signs

theorem reduced : Target ↔ StartOnly 3156000000 :=
  G018Delivery.exact_remaining riemannHypothesis

theorem from_nine (h : WeakBound) : Target :=
  G018Delivery.suffices_nine riemannHypothesis h

theorem from_published (h : Buthe15) : Target :=
  G018Delivery.given_Buthe_1_5 riemannHypothesis h

end G018TableMain
#print axioms riemannHypothesis
#print axioms G018TableMain.signs
#print axioms G018TableMain.later
#print axioms G018TableMain.high_part
#print axioms G018TableMain.reduced
#print axioms G018TableMain.from_nine
#print axioms G018TableMain.from_published
