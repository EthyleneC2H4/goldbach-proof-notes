import Mathlib

open scoped ComplexConjugate

-- Conjugating the full product keeps the character on the original side.
private lemma band_re (z : ℂ) (t τ l : ℝ) :
    (Complex.exp (((τ * l : ℝ) : ℂ) * Complex.I) *
      star (z * Complex.exp (((t * l : ℝ) : ℂ) * Complex.I))).re =
    (z * Complex.exp ((((t - τ) * l : ℝ) : ℂ) * Complex.I)).re := by
  rw [← Complex.conj_re (Complex.exp _ * star _), map_mul,
    Complex.star_def, starRingEnd_self_apply, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf


theorem Conjectures.Goldbach.GranvillePrimeBandDistance : (by
  classical
  exact ∀ (Y U : ℕ) (X Q τ B D : ℝ) (f : ℕ → ℂ),
    2 ≤ Y → Y ≤ U → (U : ℝ) ≤ X → 1 ≤ Q →
    (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) →
    let P := Nat.primesLE U \ Nat.primesLE Y
    (∀ p ∈ P, f p = Complex.exp (((τ * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) →
    |(∑ p ∈ P, 1 / (p : ℝ)) -
      (Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ)))| ≤ D →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (u : ℝ),
      |τ| - X ≤ |u| → |u| ≤ |τ| + X →
      |(∑ p ∈ P, (χ (p : ZMod q) *
        Complex.exp (((u * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ)).re| ≤ B) →
    let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
      ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
        v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
          (1 - (f p * star (χ (p : ZMod q) *
            Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
    Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ)) - D - B ≤ M) := by
  classical
  intro Y U X Q τ B D f hY hYU hUX hQ hf P hband hrec htwist M
  have hX : 0 ≤ X := le_trans (by positivity : 0 ≤ (U : ℝ)) hUX
  have hsub : P ⊆ Nat.primesLE ⌊X⌋₊ :=
    (Finset.sdiff_subset).trans (Nat.primesLE_mono (Nat.le_floor hUX))
  unfold M
  apply le_csInf
  · exact ⟨_, 1, by decide, by simpa using hQ, 1, 0, by simpa using hX, rfl⟩
  rintro w ⟨q, hq, hqQ, χ, t, ht, rfl⟩
  have hlo : |τ| - X ≤ |t - τ| := by
    have h := abs_sub_abs_le_abs_sub τ t
    rw [abs_sub_comm τ t] at h
    linarith
  have hhi : |t - τ| ≤ |τ| + X := by
    have h := abs_add_le t (-τ)
    rw [abs_neg, ← sub_eq_add_neg] at h
    linarith
  have hB := (le_abs_self _).trans (htwist q hq hqQ χ (t - τ) hlo hhi)
  rw [Complex.re_sum] at hB
  simp only [Complex.div_natCast_re] at hB
  have hD := (abs_le.mp hrec).1
  let term : ℕ → ℝ := fun p =>
    (1 - (f p * star (χ (p : ZMod q) *
      Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)
  have hp : ∀ p ∈ Nat.primesLE ⌊X⌋₊, 0 ≤ term p := by
    intro p hp
    have hn := hf p (Nat.mem_primesLE.mp hp).2
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_one₀ hn (norm_nonneg _) (χ.norm_le_one _)
  have hident : ∑ p ∈ P, term p = (∑ p ∈ P, 1 / (p : ℝ)) -
      ∑ p ∈ P, (χ (p : ZMod q) *
        Complex.exp ((((t - τ) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re / (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro p h
    dsimp only [term]
    rw [hband p h, band_re, sub_div]
  change _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, term p
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p h _ => hp p h))
  rw [hident]
  linarith only [hD, hB]
