import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith

namespace Conjectures.Goldbach.HeathBrownArtin

noncomputable def roughShiftedPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 X).filter fun p =>
    p.Prime ∧ Nat.mod p 240 = 53 ∧
      let m := (p - 1) / 4
      m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m = q * r ∧
        (m : ℝ) ^ α < (q : ℝ)

/-- The sifted primes, with the roughness cutoff measured at the common scale `X`. -/
noncomputable def roughSievePrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 X).filter fun p =>
    p.Prime ∧ Nat.mod p 240 = 53 ∧
      ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 4 → (X : ℝ) ^ α < (q : ℝ)

/-- The sifted primes whose shifted quotient has exactly three prime factors with multiplicity. -/
noncomputable def tripleFactorPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (roughSievePrimes α X).filter fun p => ((p - 1) / 4).primeFactorsList.length = 3

theorem progression_parameters :
    Nat.Coprime 53 240 ∧ 16 ∣ (240 : ℕ) ∧ 4 ∣ (53 - 1 : ℕ) ∧
      Nat.Coprime ((53 - 1) / 4) 240 := by decide

theorem progression_le {p : ℕ} (h : Nat.mod p 240 = 53) : 53 ≤ p :=
  h.symm.le.trans (Nat.mod_le p 240)

theorem quotient_progression {p : ℕ} (h : Nat.mod p 240 = 53) :
    p - 1 = 4 * ((p - 1) / 4) ∧ Nat.mod ((p - 1) / 4) 60 = 13 := by
  change p % 240 = 53 at h
  change p - 1 = 4 * ((p - 1) / 4) ∧ ((p - 1) / 4) % 60 = 13
  have heq := Nat.div_add_mod p 240
  rw [h] at heq
  omega

private theorem pow_length_le_prod (factors : List ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hFactors : ∀ q ∈ factors, z ≤ (q : ℝ)) : z ^ factors.length ≤ (factors.prod : ℝ) := by
  induction factors with
  | nil => simp
  | cons q factors ih =>
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (hFactors q (by simp)) (ih (fun r hr => hFactors r (by simp [hr])))
      (pow_nonneg hz _) (Nat.cast_nonneg _)

theorem rough_sieve_sdiff_triple_subset_rough_shifted {α : ℝ} (hα : (1 / 4 : ℝ) < α)
    {X : ℕ} (hX : 3 ≤ X) :
    roughSievePrimes α X \ tripleFactorPrimes α X ⊆ roughShiftedPrimes α X := by
  classical
  intro p hp
  obtain ⟨hpRough, hpNotTriple⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpInterval, hpPrime, hpProgression, hRough⟩ := Finset.mem_filter.mp hpRough
  have hp53 := progression_le hpProgression
  let m := (p - 1) / 4
  have hmOne : 1 < m := by dsimp [m]; omega
  have hmX : m ≤ X := (Nat.div_le_self _ _).trans
    ((Nat.sub_le p 1).trans (Finset.mem_Icc.mp hpInterval).2)
  have hmXReal : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
  have hNotThree : m.primeFactorsList.length ≠ 3 := fun h =>
    hpNotTriple (Finset.mem_filter.mpr ⟨hpRough, h⟩)
  have hXReal : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hαNonneg : 0 ≤ α := by linarith
  have hz : 1 ≤ (X : ℝ) ^ α := Real.one_le_rpow hXReal.le hαNonneg
  have hFourth : (X : ℝ) < ((X : ℝ) ^ α) ^ (4 : ℕ) := calc
    (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (X : ℝ) ^ (α * 4) := Real.rpow_lt_rpow_of_exponent_lt hXReal (by linarith)
    _ = ((X : ℝ) ^ α) ^ (4 : ℕ) := by
      rw [Real.rpow_mul (Nat.cast_nonneg X)]
      exact Real.rpow_natCast _ 4
  generalize hList : m.primeFactorsList = factors at hNotThree
  have hProd : factors.prod = m := hList ▸ Nat.prod_primeFactorsList (n := m) (by omega)
  have hSorted : List.Pairwise (· ≤ ·) factors := hList ▸ (Nat.primeFactorsList_sorted m).pairwise
  have hPrime (q : ℕ) (hq : q ∈ factors) : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (hList.symm ▸ hq)
  have hLarge (q : ℕ) (hq : q ∈ factors) : (X : ℝ) ^ α < (q : ℝ) :=
    hRough q (hPrime q hq) (Nat.dvd_of_mem_primeFactorsList (hList.symm ▸ hq))
  have hLength : factors.length ≤ 3 := by
    by_contra hLong
    have hFour : 4 ≤ factors.length := by omega
    have hPower := pow_length_le_prod factors (zero_le_one.trans hz) (fun q hq => (hLarge q hq).le)
    have hUpper : (factors.prod : ℝ) ≤ (X : ℝ) := by rw [hProd]; exact hmXReal
    exact (not_lt_of_ge ((pow_le_pow_right₀ hz hFour).trans (hPower.trans hUpper))) hFourth
  refine Finset.mem_filter.mpr ⟨hpInterval, hpPrime, hpProgression, ?_⟩
  change m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m = q * r ∧
    (m : ℝ) ^ α < (q : ℝ)
  cases factors with
  | nil => simp at hProd; omega
  | cons q factors =>
    have hq := hPrime q (by simp)
    cases factors with
    | nil =>
      left
      simpa [show q = m by simpa using hProd] using hq
    | cons r factors =>
      cases factors with
      | nil =>
        have hqr := (List.pairwise_cons.mp hSorted).1 r (by simp)
        have hmPower := Real.rpow_le_rpow (Nat.cast_nonneg m) hmXReal hαNonneg
        exact Or.inr ⟨q, r, hq, hPrime r (by simp), hqr, by simpa using hProd.symm,
          hmPower.trans_lt (hLarge q (by simp))⟩
      | cons s factors =>
        exfalso
        simp only [List.length_cons] at hLength hNotThree
        omega

end Conjectures.Goldbach.HeathBrownArtin
