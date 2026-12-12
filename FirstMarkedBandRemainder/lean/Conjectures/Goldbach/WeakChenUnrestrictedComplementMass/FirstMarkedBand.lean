import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.SubhalfRemainder

open Finset Filter
open scoped BigOperators Topology

namespace ChenComplementResearch

/-- Prime marks in the first half-open band, written using exact integer powers. -/
def firstMarks (N q : ℕ) : Finset ℕ :=
  q.primeFactors.filter fun r => N ^ 90 ≤ r ^ 1000 ∧ r ^ 1000 < N ^ 152

theorem mem_firstMarks_iff {N q r : ℕ} (hN : 1 < N) : r ∈ firstMarks N q ↔
    r ∈ q.primeFactors ∧ (90 / 1000 : ℝ) ≤ Real.log r / Real.log N ∧
      Real.log r / Real.log N < (152 / 1000 : ℝ) := by
  rw [firstMarks, mem_filter]
  apply and_congr_right
  intro hr
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hNR
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
  have hlog := Real.log_pos hNR
  apply and_congr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_pow,
      ← Real.log_le_log_iff (pow_pos hN0 _) (pow_pos hr0 _), Real.log_pow, Real.log_pow,
      le_div_iff₀ hlog]
    norm_num only [Nat.cast_ofNat]; constructor <;> intro h <;> linarith
  · rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_pow,
      ← Real.log_lt_log_iff (pow_pos hr0 _) (pow_pos hN0 _), Real.log_pow, Real.log_pow,
      div_lt_iff₀ hlog]
    norm_num only [Nat.cast_ofNat]; constructor <;> intro h <;> linarith

/-- Group the marked coefficients of the total modulus `q = r * d`. -/
noncomputable def firstMarkedCoefficient (N q : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ firstMarks N q, w r (q / r)

theorem firstMarks_budget {N q k : ℕ} (hN : 1 < N) (hq : q ^ 1000 ≤ N ^ k) :
    90 * (firstMarks N q).card ≤ k := by
  by_cases hz : q = 0
  · simp [hz, firstMarks]
  let S := firstMarks N q
  have hS : S ⊆ q.primeFactors := filter_subset _ _
  have hdiv := (prod_dvd_prod_of_subset S q.primeFactors id hS).trans q.prod_primeFactors_dvd
  have hprod : (∏ r ∈ S, r) ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv
  have hbound : N ^ (90 * S.card) ≤ N ^ k := calc
    _ = ∏ _r ∈ S, N ^ 90 := by rw [pow_mul]; simp
    _ ≤ ∏ r ∈ S, r ^ 1000 := Finset.prod_le_prod (fun r hr => (mem_filter.mp hr).2.1)
    _ = (∏ r ∈ S, r) ^ 1000 := Finset.prod_pow _ _ _
    _ ≤ q ^ 1000 := Nat.pow_le_pow_left hprod _
    _ ≤ _ := hq
  by_contra! h
  exact (not_lt_of_ge hbound) (Nat.pow_lt_pow_right hN h)

private theorem coefficient_le_card (N q : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ r d, |w r d| ≤ 1) :
    |firstMarkedCoefficient N q w| ≤ (firstMarks N q).card := by
  calc
    _ ≤ ∑ r ∈ firstMarks N q, |w r (q / r)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ firstMarks N q, (1 : ℝ) := sum_le_sum fun r _ => hw r (q / r)
    _ = _ := by simp

/-- The common prime pool with the further coprimality condition of the physical marked mean. -/
def coprimeSource (N q : ℕ) : Finset ℕ := (sourcePrimes N).filter fun p => p.Coprime q

/-- Removing primes dividing the modulus changes its normalized mean by at most one,
even above the square-root level. Every removed prime satisfies `p - 1 ∣ φ(q)`. -/
theorem coprime_center_cost (N q : ℕ) (hq : 0 < q) :
    |((sourcePrimes N).card : ℝ) / q.totient - (coprimeSource N q).card / (q.totient : ℝ)| ≤ 1 := by
  classical
  let E := (sourcePrimes N).filter fun p => ¬ p.Coprime q
  have hsub : E ⊆ Icc 2 (q.totient + 1) := by
    intro p hp
    obtain ⟨hsource, hnot⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hsource).2.1
    have hdiv := Nat.totient_dvd_of_dvd (show p ∣ q by simpa [hpr.coprime_iff_not_dvd] using hnot)
    rw [Nat.totient_prime hpr] at hdiv
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hq) hdiv
    exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
  have hcard : E.card ≤ q.totient := by simpa [Nat.card_Icc] using card_le_card hsub
  have hsum : ((coprimeSource N q).card : ℝ) + (E.card : ℝ) = (sourcePrimes N).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := sourcePrimes N) (fun p => p.Coprime q)
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [← sub_div, show ((sourcePrimes N).card : ℝ) - (coprimeSource N q).card = E.card by linarith,
    abs_of_nonneg (div_nonneg (by positivity) hphi.le), div_le_one hphi]
  exact_mod_cast hcard

/-- Cost of replacing the unmarked center by the exact marked mean over the full first
band level, where the total modulus can reach the exponent `0.576`. -/
theorem first_marked_full_center_cost {N : ℕ} (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 0 < q ∧ q ^ 1000 ≤ N ^ 576) (w : ℕ → ℕ → ℝ) (hw : ∀ r d, |w r d| ≤ 1) :
    (∑ q ∈ S, |firstMarkedCoefficient N q w| * |((sourcePrimes N).card : ℝ) / q.totient -
      (coprimeSource N q).card / (q.totient : ℝ)|) ≤ 6 * S.card := by
  calc
    _ ≤ ∑ _q ∈ S, (6 : ℝ) := by
      apply sum_le_sum
      intro q hq
      have hm := firstMarks_budget hN (hS q hq).2
      have hc : (firstMarks N q).card ≤ 6 := by omega
      have hw6 := (coefficient_le_card N q w hw).trans (show ((firstMarks N q).card : ℝ) ≤ 6 by exact_mod_cast hc)
      simpa only [mul_one] using mul_le_mul hw6 (coprime_center_cost N q (hS q hq).1)
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp [mul_comm]

/-- Ordinary prime distribution in the first marked band, with the physical coprime mean.
The estimate is uniform over the residual coefficients and the selection of low total moduli. -/
theorem first_marked_subhalf (σ A : ℝ) (hσ₀ : 0 < σ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (S : Finset ℕ) (w : ℕ → ℕ → ℝ),
        S ⊆ (Icc 1 ⌊(N : ℝ) ^ σ⌋₊).filter (fun q : ℕ => N.Coprime q) →
        (∀ r d, |w r d| ≤ 1) →
        (∑ q ∈ S, |firstMarkedCoefficient N q w| * |((divisorPrimes N q).card : ℝ) -
          (coprimeSource N q).card / (q.totient : ℝ)|) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  obtain ⟨C, hC, T, hT, hbound⟩ := subhalf_shifted_prime_remainder σ A hσ₀ hσ hA
  have hlogpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨U, hU⟩ := eventually_atTop.mp hlogpow
  refine ⟨11 * (C + 1), by positivity, max T U, hT.trans (le_max_left _ _), ?_⟩
  intro N hN S w hS hw
  have hNT := (le_max_left T U).trans hN
  have hN3 := hT.trans hNT
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL := Real.log_pos hNR
  let D := ⌊(N : ℝ) ^ σ⌋₊
  have hD : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (by positivity) σ)).trans
      (Real.rpow_le_rpow_of_exponent_le hNR.le hσ.le)
  have hhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hNR.le (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hDN : D ≤ N := Nat.cast_le.mp (hD.trans hhalf)
  have hsmall : S ⊆ Icc 1 D := fun _ h => (mem_filter.mp (hS h)).1
  have hCard : (S.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    (show (S.card : ℝ) ≤ D by exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card hsmall : S.card ≤ D)).trans hD
  have hAbsorb : (S.card : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL A)]
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hCard (hU N ((le_max_right T U).trans hN)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  let R := fun q : ℕ => |((divisorPrimes N q).card : ℝ) - (sourcePrimes N).card / (q.totient : ℝ)|
  have hb : (∑ q ∈ S, R q) ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    simpa [R] using hbound N hNT S (fun _ => 1) hS (by simp)
  calc
    _ ≤ ∑ q ∈ S, 11 * (R q + 1) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq1, hqD⟩ := mem_Icc.mp (hsmall hq)
      have he := (abs_sub_le ((divisorPrimes N q).card : ℝ) ((sourcePrimes N).card / (q.totient : ℝ))
        ((coprimeSource N q).card / (q.totient : ℝ))).trans
        (add_le_add (le_refl _) (coprime_center_cost N q hq1))
      have hm := firstMarks_budget (by omega : 1 < N) (Nat.pow_le_pow_left (hqD.trans hDN) 1000)
      have hc : (firstMarks N q).card ≤ 11 := by omega
      have hw11 := (coefficient_le_card N q w hw).trans (show ((firstMarks N q).card : ℝ) ≤ 11 by exact_mod_cast hc)
      exact mul_le_mul hw11 he (abs_nonneg _) (by norm_num)
    _ = 11 * ((∑ q ∈ S, R q) + S.card) := by
      simp [mul_sum, sum_add_distrib, mul_add]
      exact mul_comm _ _
    _ ≤ _ := by linarith only [hb, hAbsorb]

end ChenComplementResearch
