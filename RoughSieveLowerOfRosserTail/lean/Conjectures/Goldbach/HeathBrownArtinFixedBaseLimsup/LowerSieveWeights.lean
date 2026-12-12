import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.LowerSieveDistribution

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

open MathlibNt.SieveTheory.LinearSieve (lowerRosserWeight lowerRosserWeight_divisor_sum
  lowerRosserWeight_certificate abs_lowerRosserWeight_le_one)

noncomputable def hbLowerSieveLevel (X : ℕ) : ℕ := ⌊(X : ℝ) ^ hbTheta⌋₊ + 1

noncomputable def hbLowerSievePrimes (X : ℕ) : Finset ℕ :=
  (Icc 2 ⌊(X : ℝ) ^ hbAlpha⌋₊).filter (fun p => p.Prime ∧ p.Coprime 240)

noncomputable def hbLowerSieveProduct (X : ℕ) : ℕ := ∏ p ∈ hbLowerSievePrimes X, p

/-- The exact Rosser lower weight for the primes up to the strict roughness cutoff. -/
noncomputable def hbLowerRosserWeight (X d : ℕ) : ℝ :=
  lowerRosserWeight (hbLowerSieveProduct X) (hbLowerSieveLevel X) d

theorem hbLowerRosserWeight_abs_le_one (X d : ℕ) : |hbLowerRosserWeight X d| ≤ 1 :=
  abs_lowerRosserWeight_le_one _ _ _

private theorem hbLowerSieveProduct_primeFactors (X : ℕ) :
    (hbLowerSieveProduct X).primeFactors = hbLowerSievePrimes X :=
  Nat.primeFactors_prod (fun _ h => (Finset.mem_filter.mp h).2.1)

private theorem hbLowerSieveProduct_coprime (X : ℕ) : (hbLowerSieveProduct X).Coprime 240 :=
  Nat.Coprime.prod_left (fun _ h => (Finset.mem_filter.mp h).2.2)

private theorem hbLowerRosserWeight_support {X d : ℕ} (hw : hbLowerRosserWeight X d ≠ 0) :
    d ∈ (hbLowerSieveProduct X).divisors ∧ d ∈ mixedModuli ((X : ℝ) ^ hbTheta) := by
  classical
  have h : d ∈ (hbLowerSieveProduct X).divisors ∧ d < hbLowerSieveLevel X ∧
      MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible (hbLowerSieveLevel X) d := by
    by_contra hn
    exact hw (by simp only [hbLowerRosserWeight, lowerRosserWeight, ite_eq_right hn])
  obtain ⟨hd, _⟩ := Nat.mem_divisors.mp h.1
  have hdPos := Nat.pos_of_mem_divisors h.1
  have hLevel : d ≤ ⌊(X : ℝ) ^ hbTheta⌋₊ := by
    simpa only [hbLowerSieveLevel, Nat.lt_succ_iff] using h.2.1
  exact ⟨h.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨hdPos, hLevel⟩,
    (Nat.Coprime.coprime_dvd_right hd (hbLowerSieveProduct_coprime X).symm).symm⟩⟩

private theorem coprime_hbLowerSieveProduct_iff {X p : ℕ} (hp : Nat.mod p 240 = 53) :
    Nat.Coprime ((p - 1) / 4) (hbLowerSieveProduct X) ↔
      ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 4 → (X : ℝ) ^ hbAlpha < (q : ℝ) := by
  constructor
  · intro hc q hq hqm
    by_contra! hqSmall
    have hqCoprime := (Nat.Coprime.coprime_dvd_right hqm (quotient_coprime_of_progression hp).symm).symm
    have hqIn : q ∈ hbLowerSievePrimes X := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.two_le, Nat.le_floor hqSmall⟩, hq, hqCoprime⟩
    have hqDvd : q ∣ hbLowerSieveProduct X := Finset.dvd_prod_of_mem id hqIn
    exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_right hqDvd hc).symm) hqm
  · intro hLarge
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqRange, hqPrime, _⟩ := mem_filter.mp hq
    have hqSmall : (q : ℝ) ≤ (X : ℝ) ^ hbAlpha :=
      (Nat.cast_le.mpr (mem_Icc.mp hqRange).2).trans (Nat.floor_le (by positivity))
    exact ((hqPrime.coprime_iff_not_dvd).mpr fun h => (not_lt_of_ge hqSmall) (hLarge q hqPrime h)).symm

private theorem roughSievePrimes_eq_coprime (X : ℕ) :
    roughSievePrimes hbAlpha X =
      (shiftedDivisorPrimes X 1).filter (fun p => Nat.Coprime ((p - 1) / 4) (hbLowerSieveProduct X)) := by
  classical
  ext p
  simp only [roughSievePrimes, shiftedDivisorPrimes, mem_filter, one_dvd, and_true]
  constructor
  · rintro ⟨hp, hPrime, hMod, hRough⟩
    exact ⟨⟨hp, hPrime, hMod⟩, (coprime_hbLowerSieveProduct_iff hMod).mpr hRough⟩
  · rintro ⟨⟨hp, hPrime, hMod⟩, hCoprime⟩
    exact ⟨hp, hPrime, hMod, (coprime_hbLowerSieveProduct_iff hMod).mp hCoprime⟩

theorem hbLowerRosserWeight_sifted_inequality {X : ℕ} (hX : 3 ≤ X) :
    (∑ d ∈ mixedModuli ((X : ℝ) ^ hbTheta),
      hbLowerRosserWeight X d * ((shiftedDivisorPrimes X d).card : ℝ)) ≤
        ((roughSievePrimes hbAlpha X).card : ℝ) := by
  classical
  let P := hbLowerSieveProduct X
  let Q := mixedModuli ((X : ℝ) ^ hbTheta)
  let A := shiftedDivisorPrimes X 1
  let w := hbLowerRosserWeight X
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hP : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [show P.primeFactors = hbLowerSievePrimes X from hbLowerSieveProduct_primeFactors X] at h
    exact h
  have hLevel : ∀ p ∈ P.primeFactors, p < hbLowerSieveLevel X := by
    rw [show P.primeFactors = hbLowerSievePrimes X from hbLowerSieveProduct_primeFactors X]
    intro p hp
    have hpα := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hAlphaTheta : hbAlpha ≤ hbTheta := by norm_num [hbAlpha, hbTheta]
    exact (hpα.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX₁ hAlphaTheta))).trans_lt
      (Nat.lt_succ_self _)
  have hCert := lowerRosserWeight_certificate hP hP.ne_zero hLevel
  have hCount (d : ℕ) : shiftedDivisorPrimes X d = A.filter (fun p => d ∣ (p - 1) / 4) := by
    ext p
    simp only [A, shiftedDivisorPrimes, mem_filter, one_dvd, and_true]
    tauto
  have hSums : (∑ d ∈ Q, w d * ((shiftedDivisorPrimes X d).card : ℝ)) =
      ∑ d ∈ P.divisors, w d * ((shiftedDivisorPrimes X d).card : ℝ) := by
    calc
      _ = ∑ d ∈ Q ∩ P.divisors, w d * ((shiftedDivisorPrimes X d).card : ℝ) := by
        symm
        apply sum_subset inter_subset_left
        intro d hd hm
        have hz : w d = 0 := by
          by_contra hn
          exact hm (mem_inter.mpr ⟨hd, (hbLowerRosserWeight_support hn).1⟩)
        simp [hz]
      _ = _ := by
        apply sum_subset inter_subset_right
        intro d hd hm
        have hz : w d = 0 := by
          by_contra hn
          exact hm (mem_inter.mpr ⟨(hbLowerRosserWeight_support hn).2, hd⟩)
        simp [hz]
  change (∑ d ∈ Q, w d * ((shiftedDivisorPrimes X d).card : ℝ)) ≤ _
  rw [hSums]
  calc
    _ = ∑ d ∈ P.divisors, ∑ p ∈ A, if d ∣ (p - 1) / 4 then w d else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [hCount d, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ p ∈ A, ∑ d ∈ P.divisors.filter (fun d => d ∣ (p - 1) / 4), w d := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ A, if Nat.Coprime ((p - 1) / 4) P then (1 : ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      have hg₀ : Nat.gcd P ((p - 1) / 4) ≠ 0 := by
        intro hg
        exact hP.ne_zero (Nat.gcd_eq_zero_iff.mp hg).1
      have hFilter : (P.divisors.filter (fun d => d ∣ (p - 1) / 4)) =
          (Nat.gcd P ((p - 1) / 4)).divisors := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hd, _⟩, hdm⟩
          exact ⟨⟨hd, hdm⟩, hg₀⟩
        · rintro ⟨⟨hd, hdm⟩, _⟩
          exact ⟨⟨hd, hP.ne_zero⟩, hdm⟩
      rw [hFilter]
      have hComm : Nat.Coprime ((p - 1) / 4) P ↔ P.gcd ((p - 1) / 4) = 1 := Nat.coprime_comm
      calc
        _ ≤ if P.gcd ((p - 1) / 4) = 1 then (1 : ℝ) else 0 :=
          lowerRosserWeight_divisor_sum hCert (Nat.gcd_dvd_left P ((p - 1) / 4))
        _ = _ := by
          by_cases hC : Nat.Coprime ((p - 1) / 4) P
          · simp only [ite_eq_left (hComm.mp hC), ite_eq_left hC]
          · simp only [ite_eq_right (mt hComm.mpr hC), ite_eq_right hC]
    _ = _ := by rw [roughSievePrimes_eq_coprime, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- The signed tail for the single concrete Rosser weight that is subtracted from the main term. -/
def HbLowerRosserTailEstimate (lowCutoff : ℕ → ℕ) : Prop :=
  MixedLowerSieveTailEstimate (J := 1) lowCutoff (fun _ X d => - hbLowerRosserWeight X d)

noncomputable def hbLowerRosserMain (X : ℕ) : ℝ :=
  ∑ d ∈ mixedModuli ((X : ℝ) ^ hbTheta), hbLowerRosserWeight X d *
    (logarithmicIntegralFromTwo X / ((240 * d).totient : ℝ))

theorem rough_sieve_lower_of_rosser_tail {lowCutoff : ℕ → ℕ} {c L C : ℝ} {N : ℕ}
    (hGap : L < c)
    (hMain : ∀ X : ℕ, N ≤ X → c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ hbLowerRosserMain X)
    (hLow : ∀ X : ℕ, N ≤ X →
      (∑ d ∈ (mixedModuli ((X : ℝ) ^ hbTheta)).filter (fun d => 240 * d ≤ lowCutoff X),
        |mixedPrimeRemainder X d|) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
    (hTail : HbLowerRosserTailEstimate lowCutoff) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      L * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((roughSievePrimes hbAlpha X).card : ℝ) := by
  classical
  refine rough_sieve_lower_of_actual_tail (J := 1) (N := max 3 N) (C₀ := 0) (C₁ := C)
    (M := hbLowerRosserMain) (R₀ := fun _ => 0)
    (w := fun _ X d => - hbLowerRosserWeight X d) hGap ?_ ?_ ?_ ?_ ?_ hTail
  · exact fun X hX => hMain X ((le_max_right 3 N).trans hX)
  · intro X hX
    simp only [zero_add, Fin.sum_univ_one, neg_mul, sum_neg_distrib, sub_neg_eq_add,
      hbLowerRosserMain, ← sum_add_distrib]
    refine (le_of_eq (sum_congr rfl fun d hd => ?_)).trans
      (hbLowerRosserWeight_sifted_inequality ((le_max_left 3 N).trans hX))
    rw [mixedPrimeRemainder, mixedProgressionPrimeCount_eq_card (mem_filter.mp hd).2]
    ring
  · simp
  · exact fun X hX => hLow X ((le_max_right 3 N).trans hX)
  · intro X _ _ d
    simpa only [abs_neg] using hbLowerRosserWeight_abs_le_one X d

end Conjectures.Goldbach.HeathBrownArtin
