import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.SubhalfRemainder

open Finset
open scoped BigOperators

namespace ChenComplementResearch

/-- On the divisors of a product of distinct sieve primes, the local sieve density
is the reciprocal of the Euler totient. -/
theorem squarefree_density {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) = 1 / (d.totient : ℝ) := by
  have h := Nat.totient_eq_div_primeFactors_mul d
  rw [Nat.prod_primeFactors_of_squarefree hd, Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero),
    one_mul] at h
  rw [h, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one, one_div]

/-- The low-modulus part of the signed sieve remainder for the actual shifted primes.
The finite set of sieving primes and the bounded coefficients may both depend on `N`. -/
theorem truncated_presieve_remainder (σ A : ℝ) (hσ₀ : 0 < σ) (hσ : σ < 1 / 2)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (P : Finset ℕ) (w : ℕ → ℝ), (∀ p ∈ P, p.Prime ∧ ¬ p ∣ N) →
        (∀ d ∈ (∏ p ∈ P, p).divisors, d ≤ ⌊(N : ℝ) ^ σ⌋₊ → |w d| ≤ 1) →
        |∑ d ∈ (∏ p ∈ P, p).divisors,
          (if d ≤ ⌊(N : ℝ) ^ σ⌋₊ then w d else 0) *
          (((divisorPrimes N d).card : ℝ) -
            (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) * (sourcePrimes N).card)| ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  classical
  obtain ⟨C, hC, N₀, h₀, hbound⟩ := subhalf_shifted_prime_remainder σ A hσ₀ hσ hA
  refine ⟨C, hC, N₀, h₀, ?_⟩
  intro N hN P w hP hw
  let D := (∏ p ∈ P, p).divisors
  let S := D.filter fun d => d ≤ ⌊(N : ℝ) ^ σ⌋₊
  have hsq : Squarefree (∏ p ∈ P, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
    · exact fun p hp => (hP p hp).1.squarefree
  have hcop : (∏ p ∈ P, p).Coprime N :=
    Nat.Coprime.prod_left (fun p hp => (hP p hp).1.coprime_iff_not_dvd.mpr (hP p hp).2)
  have hS : S ⊆ (Icc 1 ⌊(N : ℝ) ^ σ⌋₊).filter (fun d : ℕ => N.Coprime d) := by
    intro d hd
    obtain ⟨hdiv, hcut⟩ := mem_filter.mp hd
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne),
      hcut⟩, hcop.symm.coprime_dvd_right hdvd⟩
  have hb := hbound N hN S w hS (fun d hd => hw d (mem_filter.mp hd).1 (mem_filter.mp hd).2)
  let r := fun d : ℕ => ((divisorPrimes N d).card : ℝ) -
    (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) * (sourcePrimes N).card
  change |∑ d ∈ D, (if d ≤ ⌊(N : ℝ) ^ σ⌋₊ then w d else 0) * r d| ≤ _
  calc
    _ = |∑ d ∈ S, w d * r d| := by simp only [S, Finset.sum_filter, ite_mul, zero_mul]
    _ ≤ ∑ d ∈ S, |w d * r d| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ S, |w d| * |((divisorPrimes N d).card : ℝ) -
          (sourcePrimes N).card / (d.totient : ℝ)| := by
      apply sum_congr rfl
      intro d hd
      have hdsq := hsq.squarefree_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      dsimp only [r]
      rw [squarefree_density hdsq, abs_mul, one_div, div_eq_mul_inv,
        mul_comm ((d.totient : ℝ)⁻¹)]
    _ ≤ _ := hb

end ChenComplementResearch
