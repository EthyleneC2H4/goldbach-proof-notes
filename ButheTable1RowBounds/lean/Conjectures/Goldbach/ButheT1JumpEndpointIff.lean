import Mathlib

open Filter Topology

-- On each plateau of ψ, the normalized difference is increasing.
private lemma jump_mono {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (h : x ≤ y) :
    (x-c) / Real.sqrt x ≤ (y-c) / Real.sqrt y := by
  have hle := Real.sqrt_le_sqrt h
  rw [sub_div, sub_div, Real.div_sqrt, Real.div_sqrt]
  exact sub_le_sub hle (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hx) hle)

private lemma jump_flat (n : ℕ) (hz : ArithmeticFunction.vonMangoldt (n+1) = 0) :
    Chebyshev.psi (↑(n+1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.floor_natCast, Finset.sum_Icc_succ_top (Nat.zero_le _), hz, add_zero]

private lemma jump_cell {n : ℕ} {t : ℝ} (ha : (n : ℝ) ≤ t) (hb : t < n + 1) :
    Chebyshev.psi t = Chebyshev.psi (n : ℝ) := by
  rw [Chebyshev.psi_eq_psi_coe_floor t,
    (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ha)).mpr ⟨ha,hb⟩]

private lemma jump_limit {n X : ℕ} {h : ℝ} (hn : X ≤ n) (hn' : n < 2*X)
    (hu : ∀ t : ℝ, (X : ℝ) ≤ t → t ≤ 2 * (X : ℝ) →
      (t - Chebyshev.psi t) / Real.sqrt t ≤ h) :
    ((n : ℝ) + 1 - Chebyshev.psi (n : ℝ)) / Real.sqrt ((n : ℝ) + 1) ≤ h := by
  let F := fun y : ℝ => (y - Chebyshev.psi (n : ℝ)) / Real.sqrt y
  have hc : ContinuousAt F ((n : ℝ) + 1) :=
    (continuousAt_id.sub continuousAt_const).div continuousAt_id.sqrt
      (by change Real.sqrt ((n:ℝ)+1) ≠ 0; positivity)
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio ((n : ℝ)+1))).tendsto
  filter_upwards [Ioo_mem_nhdsLT (show (n:ℝ) < (n:ℝ)+1 by linarith)] with t ht
  have h₁ : (X : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ)+1 ≤ 2 * (X:ℝ) := by exact_mod_cast hn'
  have h₃ := hu t (h₁.trans ht.1.le) (ht.2.le.trans h₂)
  rw [jump_cell ht.1.le ht.2] at h₃
  exact h₃

theorem Conjectures.Goldbach.ButheT1JumpEndpointIff : (∀ (X : ℕ) (l h : ℝ), 0 < X →
  ((∀ t : ℝ, (X : ℝ) ≤ t → t ≤ 2 * (X : ℝ) →
      l ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ h) ↔
   ((∀ n : ℕ, X ≤ n → n ≤ 2 * X →
       (n = X ∨ ArithmeticFunction.vonMangoldt n ≠ 0) →
       l ≤ ((n : ℝ) - Chebyshev.psi (n : ℝ)) / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, X ≤ n → n < 2 * X →
       (n + 1 = 2 * X ∨ ArithmeticFunction.vonMangoldt (n + 1) ≠ 0) →
       ((n : ℝ) + 1 - Chebyshev.psi (n : ℝ)) / Real.sqrt ((n : ℝ) + 1) ≤ h) ∧
    ((2 * (X : ℝ) - Chebyshev.psi (2 * (X : ℝ))) / Real.sqrt (2 * (X : ℝ)) ≤ h)))) := by
  intro X l h hX
  constructor
  · intro hrow
    refine ⟨fun n hn hn' _ => (hrow n (by exact_mod_cast hn) (by exact_mod_cast hn')).1,
      fun n hn hn' _ => jump_limit hn hn' (fun t ha hb => (hrow t ha hb).2),
      (hrow _ (by linarith [Nat.cast_nonneg (α := ℝ) X]) le_rfl).2⟩
  · rintro ⟨hlo,hhi,hend⟩
    have lb (n : ℕ) (hn : X ≤ n) (hn' : n ≤ 2*X) :
        l ≤ ((n:ℝ)-Chebyshev.psi (n:ℝ)) / Real.sqrt (n:ℝ) := by
      induction n,hn using Nat.le_induction with
      | base => exact hlo _ le_rfl hn' (Or.inl rfl)
      | succ n hn ih =>
        by_cases hz : ArithmeticFunction.vonMangoldt (n+1) = 0
        · rw [jump_flat n hz]
          exact (ih (by omega)).trans (jump_mono (Chebyshev.psi_nonneg _)
            (by exact_mod_cast (show 0 < n by omega)) (by push_cast; linarith))
        · exact hlo _ (by omega) hn' (Or.inr hz)
    have ub (n : ℕ) (hn : X ≤ n) (hn' : n < 2*X) :
        ((n:ℝ)+1-Chebyshev.psi (n:ℝ)) / Real.sqrt ((n:ℝ)+1) ≤ h := by
      have hb : n ≤ 2*X-1 := by omega
      clear hn'
      induction hb using Nat.decreasingInduction with
      | self => exact hhi _ hn (by omega) (Or.inl (by omega))
      | of_succ n hlt ih =>
        by_cases hz : ArithmeticFunction.vonMangoldt (n+1) = 0
        · have hnext := ih (by omega)
          rw [jump_flat n hz, Nat.cast_succ] at hnext
          exact (jump_mono (Chebyshev.psi_nonneg _) (by positivity)
            (show (n:ℝ)+1 ≤ (n:ℝ)+1+1 by linarith)).trans hnext
        · exact hhi _ hn (by omega) (Or.inr hz)
    intro t ht ht'
    have hpos : 0 < (X:ℝ) := by exact_mod_cast hX
    have hfloor := Nat.floor_le (hpos.le.trans ht)
    have hnext := Nat.lt_floor_add_one t
    have h₁ : X ≤ ⌊t⌋₊ := Nat.le_floor ht
    have h₂ : ⌊t⌋₊ ≤ 2*X := by exact_mod_cast hfloor.trans ht'
    constructor
    · rw [Chebyshev.psi_eq_psi_coe_floor t]
      exact (lb _ h₁ h₂).trans (jump_mono (Chebyshev.psi_nonneg _)
        (by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)) hfloor)
    · rcases ht'.eq_or_lt with e|h'
      · rw [e]; exact hend
      · have h₃ : ⌊t⌋₊ < 2*X := by exact_mod_cast hfloor.trans_lt h'
        rw [Chebyshev.psi_eq_psi_coe_floor t]
        exact (jump_mono (Chebyshev.psi_nonneg _) (hpos.trans_le ht) hnext.le).trans
          (ub _ h₁ h₃)
