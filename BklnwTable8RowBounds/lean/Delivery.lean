import Outcome
import MarkedSign
import DiskChecks

/-! Linking the computed disk checks to the 640 fixed, disjoint intervals.
The result still requires RH. The Goldbach desk supplies it in Main.
OpenAI GPT-6 and Codex. -/
namespace G018Delivery
open G018Bkl G018Zero G018Mesh

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem recorded : records.map Prod.fst = ticks := by decide +kernel

set_option maxRecDepth 65536 in
theorem heights : ticks.all (fun k => decide (0 < k ∧ k+1 ≤ 1000*2^32)) = true := by
  decide +kernel

theorem all_signs (hRH : RiemannHypothesis) : EndSigns := by
  intro i
  have h := certify_list hRH checkedOps countOps recorded heights all_marks _ (ticks.get_mem i)
  change G018Phase.xi (↑(ticks.get i) / (G018Mesh.base:ℝ)) *
    G018Phase.xi (((ticks.get i:ℝ)+1) / (G018Mesh.base:ℝ)) < 0
  rw [show (G018Mesh.base:ℝ)=2^32 from r_val]
  exact h

theorem after_first (hRH : RiemannHypothesis) :
    ∀ r ∈ Rows.tail, satisfied r :=
  rows_2_to_50 hRH (all_signs hRH)

theorem only_first (hRH : RiemannHypothesis) : Target ↔ G018Phase.StartOnly 3170000000 :=
  reduction_640 hRH (all_signs hRH)

theorem wide (hRH : RiemannHypothesis) (h : G018Phase.Wide) :
    Target ↔ G018Phase.StartOnly 2622000000 :=
  reduction_65536 hRH (all_signs hRH) h

theorem all_of_buthe (hRH : RiemannHypothesis) (h : Buthe) : Target :=
  from_buthe hRH (all_signs hRH) h

end G018Delivery

#print axioms G018Delivery.all_signs
#print axioms G018Delivery.after_first
#print axioms G018Delivery.only_first
#print axioms G018Delivery.wide
#print axioms G018Delivery.all_of_buthe
