import APReduction
import Conjectures.Goldbach.GmUnsmoothPsiAp

namespace G018Tail

theorem gm_applied : HalfPlane → Explicit := Conjectures.Goldbach.GmUnsmoothPsiAp

theorem small_Q (hg : HalfPlane) (hf : FiniteInput) : SmallQ :=
  small_complete (gm_applied hg) hf

theorem complete_forms (hg : HalfPlane)
    (hi : G018AP.ReducedCheck (10^6) (Real.sqrt 7/2))
    (hb : G018AP.Blocks (10^13) 1.745) :
    G018AP.BMOR ∧ SmallQ ∧ (Blanket ↔ RemainingMedium) :=
  both_from_blocks gm_applied hg hi hb

end G018Tail

#print axioms G018Tail.gm_applied
#print axioms G018Tail.complete_forms
