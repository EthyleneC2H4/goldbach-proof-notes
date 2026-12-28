import Mathlib

theorem Conjectures.Goldbach.LiLiuSampleFourPhaseExtraction : (by
  classical
  exact ∀ (m : ℕ) (K : Fin m → Fin m → ℂ) (c d : Fin m → ℂ) (g : ℂ → ℝ) (t : ℝ),
    let phases : Finset ℂ := {1, -1, Complex.I, -Complex.I}
    let F := fun (x y : Fin m → ℂ) => ∑ i, ∑ j, star (x i) * y j * K i j
    let v := fun (u : ℂ) (i : Fin m) => c i + u * d i
    (∀ u ∈ phases, 0 < g u) →
    t * (∑ u ∈ phases, g u) < 4 * ‖F c d‖ →
    ∃ u ∈ phases, 0 < g u ∧ t * g u < ‖F (v u) (v u)‖) := by
  classical
  intro m K c d g t phases F v hpos hlt
  have hn : ∀ u ∈ phases, ‖u‖ = 1 := by
    intro u hu
    simp only [phases, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hphase (a b c d k : ℂ) :
      (∑ u ∈ phases, star u * (star (a + u*b) * (c + u*d) * k)) =
        4 * (star a * d * k) := by
    have h₁ : (1:ℂ) ≠ -1 := by intro e; norm_num at e
    have h₂ : (1:ℂ) ≠ Complex.I := by intro e; simpa using congrArg Complex.re e
    have h₃ : (1:ℂ) ≠ -Complex.I := by intro e; simpa using congrArg Complex.re e
    have h₄ : (-1:ℂ) ≠ Complex.I := by intro e; simpa using congrArg Complex.re e
    have h₅ : (-1:ℂ) ≠ -Complex.I := by intro e; simpa using congrArg Complex.re e
    have h₆ : Complex.I ≠ -Complex.I := by intro e; norm_num [Complex.ext_iff] at e
    simp [phases, Finset.sum_insert, h₁, h₂, h₃, h₄, h₅, h₆]
    apply Complex.ext <;> simp <;> ring
  have hpol : (∑ u ∈ phases, star u * F (v u) (v u)) = 4 * F c d := by
    simp only [F, v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hphase _ _ _ _ _
  by_contra! bad
  apply (not_le.mpr hlt)
  calc
    4 * ‖F c d‖ = ‖(4:ℂ) * F c d‖ := by simp
    _ ≤ ∑ u ∈ phases, ‖star u * F (v u) (v u)‖ := by rw [← hpol]; exact norm_sum_le _ _
    _ ≤ ∑ u ∈ phases, t * g u := by
      refine Finset.sum_le_sum fun u hu => ?_
      simpa [norm_mul, hn u hu] using bad u hu (hpos u hu)
    _ = _ := (Finset.mul_sum ..).symm
