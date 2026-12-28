import RampTail
import GmBridge

namespace G018Ramp
open G018Tail Conjectures.Goldbach Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem ap_bound (hg : HalfPlane) : APInput := by
  intro d a t hd ho ha ht
  by_cases h : d=1
  · subst d
    have he : arith 1 a t = Finset.Icc 1 ⌊t⌋₊ := by
      ext i; simp [arith,Nat.ModEq,Nat.mod_one]
    have hh := RhSchoenfeldPsi (grh_implies_rh hg) t (by linarith)
    rw [pMass,he,Nat.totient_one,Nat.cast_one,div_one]
    refine hh.trans ?_
    have hp : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    unfold envelope
    rw [Nat.cast_one, Real.log_one,zero_mul,zero_div]
    rw [mul_div_assoc,add_zero,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (Real.sqrt_nonneg _)
  · have h₁ : 3 ≤ d := by obtain ⟨k,hk⟩ := ho;omega
    exact GmUnsmoothPsiAp hg t d a ht h₁ ha

theorem large (hg : HalfPlane) {X : ℕ} (hx : 10^30 ≤ X) (he : Even X) :
    (1/3:ℝ)*X + X/3000 < total X :=
  tail_from_inputs (ap_bound hg) (fun t ht => (ExplicitPsiSubTheta t ht).2) hx he

theorem finite_reduction (hg : HalfPlane) : Frozen ↔ FiniteFloor :=
  finite_equiv (ap_bound hg) fun t ht => (ExplicitPsiSubTheta t ht).2
end G018Ramp
#print axioms G018Ramp.ap_bound
#print axioms G018Ramp.large
#print axioms G018Ramp.finite_reduction
