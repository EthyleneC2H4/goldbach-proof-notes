import Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound

example : (by
  classical
  exact ∀ (p : ℕ) (hprime : p.Prime), 10 ^ 12 ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
          (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
          (∑ j, (h i j : ZMod p) * u j) = 0
      shortRows →
        ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
          (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
          (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p) := Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound
#print axioms Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound

theorem ShortUnit.all_primes : (by
  classical
  exact ∀ (p : ℕ) (hprime : p.Prime), 
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
          (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
          (∑ j, (h i j : ZMod p) * u j) = 0
      shortRows →
        ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
          (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
          (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p) := by
  classical
  intro p hp u hu shortRows hrows
  let : Fact p.Prime := ⟨hp⟩
  by_cases hbig : 11 ≤ p
  · by_cases h : p ≤ ShortUnit.cutoff
    · exact ShortUnit.small hbig h hu
    obtain ⟨r,hi,hr⟩ := hrows
    exact ShortUnit.large (lt_of_not_ge h) hu (r : ShortUnit.Rows) hi
      (fun i => (hr i).1) (fun i => (hr i).2.1) (funext fun i => (hr i).2.2)

  let a := fun i => (u i).valMinAbs
  have hh : ShortUnit.len a ≤ 11*(p/2) := by
    have hs := Finset.sum_le_card_nsmul Finset.univ (fun i => (a i).natAbs) (p/2)
      (fun i _ => ZMod.natAbs_valMinAbs_le (u i))
    simpa only [ShortUnit.len, ShortUnit.J, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs
  have hz : ShortUnit.len a ≤ 55 := by omega
  have hle : ShortUnit.len a ^ 2 ≤ ShortUnit.bound*p := by
    apply (Nat.pow_le_pow_left hz 2).trans
    have := hp.two_le
    unfold ShortUnit.bound
    omega
  exact ShortUnit.finish (a := a) (c := 1) one_ne_zero hu
    (fun i => by simp [a]) hle

#print axioms ShortUnit.all_primes
