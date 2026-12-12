import Conjectures.LonelyRunner.ShortRelationsLowerDensity

example : (by
  classical
  exact
    ∀ v : Fin 19 → ℝ, (∀ i, v i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let rank : ℕ → ℕ := fun H =>
      Module.finrank ℚ (Submodule.span ℚ
        ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) ''
          {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
    let dense : (Fin 19 → ℝ) → ℝ → Prop := fun a c =>
      ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        (c + ε) * T ≤ (MeasureTheory.volume
          {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ ρ (t * v i + a i)}).toReal
    (rank 838 ≤ 8 → ∀ a, dense a (93927 / 100000000)) ∧
      (rank 6798 ≤ 9 → dense (fun _ => 0) (33460 / 100000000))) := Conjectures.LonelyRunner.ShortRelationsLowerDensity
#print axioms Conjectures.LonelyRunner.ShortRelationsLowerDensity

theorem StrongerShortRelationsLowerDensity : (by
  classical
  exact
    ∀ v : Fin 19 → ℝ, (∀ i, v i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let rank : ℕ → ℕ := fun H =>
      Module.finrank ℚ (Submodule.span ℚ
        ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) ''
          {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
    let dense : (Fin 19 → ℝ) → ℝ → Prop := fun a c =>
      ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        (c + ε) * T ≤ (MeasureTheory.volume
          {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ ρ (t * v i + a i)}).toReal
    (rank 838 ≤ 8 → ∀ a, dense a (1 / 100)) ∧
      (rank 6798 ≤ 9 → dense (fun _ => 0) (1 / 2000))) := by
  classical
  intro v hv ρ rank dense
  constructor
  · intro h a
    exact ShortDensity.wide_density ShortDensity.sandwich hv h a _ (by norm_num)
  · intro h
    exact ShortDensity.center_density ShortDensity.sandwich hv h _ (by norm_num)

#print axioms StrongerShortRelationsLowerDensity
