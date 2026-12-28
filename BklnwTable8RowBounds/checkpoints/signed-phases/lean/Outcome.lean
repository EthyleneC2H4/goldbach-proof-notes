import ErrorBounds
import RunForty
import RunFortyFive
import RunFifty

/-!
BKLNW Table 8, retaining a finite set of signed ordinates.
All angle sums in the first three statements use the exact lists checked
in this directory. The endpoint signs are explicit hypotheses.
OpenAI GPT-6 and Codex.
-/
namespace G018Mesh

open G018Phase G018Bkl

abbrev EndSigns : Prop := SignTest ticks

theorem data_ok : Ready ticks :=
  ⟨ticks_size,ticks_ok,ticks_mass,ticks_curve⟩

theorem phase_tests (h : EndSigns) : Box40 ∧ Box45 ∧ Box50 :=
  three ticks data_ok h verifiedForty verifiedFortyFive verifiedFifty

theorem rows_2_to_50 (hRH : RiemannHypothesis) (h : EndSigns) :
    ∀ r ∈ Rows.tail, satisfied r :=
  box49 hRH (phase_tests h).2.1 (phase_tests h).2.2

theorem reduction_640 (hRH : RiemannHypothesis) (h : EndSigns) :
    Target ↔ StartOnly 3170000000 :=
  box_reduce hRH (phase_tests h).1 (phase_tests h).2.1 (phase_tests h).2.2

theorem from_buthe (hRH : RiemannHypothesis) (h : EndSigns) (hb : Buthe) : Target := by
  rw [reduction_640 hRH h]
  intro x ha hx
  exact initial_band hb ha (hx.le.trans (by norm_num [EndPoint]))

theorem reduction_65536 (hRH : RiemannHypothesis) (h : EndSigns) (wide : Wide) :
    Target ↔ StartOnly 2622000000 :=
  wide_reduce hRH wide (phase_tests h).2.1 (phase_tests h).2.2

end G018Mesh

#print axioms G018Mesh.phase_tests
#print axioms G018Mesh.rows_2_to_50
#print axioms G018Mesh.reduction_640
#print axioms G018Mesh.reduction_65536
#print axioms G018Mesh.from_buthe
