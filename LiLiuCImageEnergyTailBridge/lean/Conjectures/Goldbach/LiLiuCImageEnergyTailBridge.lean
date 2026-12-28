import Mathlib

theorem Conjectures.Goldbach.LiLiuCImageEnergyTailBridge : (by
  classical
  exact ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (basis : HilbertBasis ℕ ℂ E) (mu : ℕ → ℝ) (v : E)
    (S U : ℝ), 0 < S → 0 < U → IsSelfAdjoint T →
    (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j) →
    ‖T v‖^2 ≤ S^2 / (4*U) →
    ∃ tail : ℝ, HasSum (fun j => max (mu j - S/(4*U)) 0 * ‖inner ℂ (basis j) v‖ ^ 2) tail ∧
      tail ≤ S / 4) := by
  classical
  intro E _ _ _ T basis mu v S U hS hU hT hmu hE
  -- Parseval for the image vector includes both signs of the spectrum.
  have hp : HasSum (fun j => ‖inner ℂ (basis j) (T v)‖ ^ 2) (‖T v‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) (basis.repr (T v))
    simpa [Real.rpow_two, HilbertBasis.repr_apply_apply] using h
  have hc (j : ℕ) :
      inner ℂ (basis j) (T v) = (mu j : ℂ) * inner ℂ (basis j) v := by
    have hs : inner ℂ (T (basis j)) v = inner ℂ (basis j) (T v) :=
      hT.isSymmetric (basis j) v
    rw [← hs, hmu, inner_smul_left, Complex.conj_ofReal]
  have hmaj (j : ℕ) :
      max (mu j - S / (4*U)) 0 * ‖inner ℂ (basis j) v‖ ^ 2 ≤
      (U / S) * ‖inner ℂ (basis j) (T v)‖ ^ 2 := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (max_le ?_ (by positivity)) (sq_nonneg _)
    field_simp
    nlinarith [sq_nonneg (2 * U * mu j - S)]
  have ht := hp.mul_left (U / S)
  have hh := Summable.of_nonneg_of_le (fun j => mul_nonneg (le_max_right _ _) (sq_nonneg _))
    hmaj ht.summable
  refine ⟨_, hh.hasSum, (hasSum_le hmaj hh.hasSum ht).trans ?_⟩
  calc
    (U / S) * ‖T v‖ ^ 2 ≤ (U / S) * (S ^ 2 / (4 * U)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = S / 4 := by field_simp
