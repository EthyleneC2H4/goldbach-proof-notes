import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TriplePanEstimate

open Finset Filter
open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

/-- On a sieve modulus supported below the roughness cutoff, all triples remain in the mass. -/
theorem switchedCoprimeTriples_eq_pool_of_sieve_divisor {α : ℝ} {X z d : ℕ}
    (h60 : (60 : ℝ) ≤ (X : ℝ) ^ α) (hz : (z : ℝ) ≤ (X : ℝ) ^ α)
    (hd : d ∣ pan_oddProd 240 z) :
    switchedCoprimeTriples α X d = orderedFactorTriples α X := by
  classical
  unfold switchedCoprimeTriples
  apply filter_eq_self.mpr
  intro t ht
  have allFactors := (mem_filter.mp ht).1
  obtain ⟨ha, hbc⟩ := mem_product.mp allFactors
  obtain ⟨hb, hc⟩ := mem_product.mp hbc
  have unit (p : ℕ) (hp : p.Prime) (htp : (X : ℝ) ^ α < (p : ℝ)) :
      p.Coprime (60 * d) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with h60p | hdp
    · have hp60 : p ≤ 60 := Nat.le_of_dvd (by decide) h60p
      exact (not_lt_of_ge ((show (p : ℝ) ≤ 60 by exact_mod_cast hp60).trans h60)) htp
    · have hm : p ∈ (pan_oddProd 240 z).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdp hd, (pan_oddProd_squarefree _ _).ne_zero⟩
      rw [pan_oddProd_factors] at hm
      have hpz := (pan_mem_oddPrimes hm).2.2.1
      exact (not_lt_of_ge ((show (p : ℝ) ≤ z by exact_mod_cast hpz.le).trans hz)) htp
  have hu (p : ℕ) (h : p ∈ (Icc 2 X).filter
      (fun a : ℕ => a.Prime ∧ (X : ℝ) ^ α < (a : ℝ))) : p.Coprime (60*d) :=
    unit p (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  exact Nat.coprime_mul_iff_left.mpr ⟨hu _ ha, Nat.coprime_mul_iff_left.mpr ⟨hu _ hb, hu _ hc⟩⟩

/-- The switched Pan remainder in the common-mass form, uniformly for bounded signed weights. -/
theorem weightedAbsPan_commonPool :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ z : ℕ, (z : ℝ) ≤ (X : ℝ) ^ hbAlpha →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        S ⊆ (Icc 1 ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ b⌋₊).filter
          (fun d : ℕ => d.Coprime 240) →
        (∀ d ∈ S, d ∣ pan_oddProd 240 z) → (∀ d ∈ S, |w d| ≤ 1) →
        (∑ d ∈ S, |w d| * |((switchedDivisibleTriples hbAlpha X d).card : ℝ) -
          ((orderedFactorTriples hbAlpha X).card : ℝ) / 16 / (d.totient : ℝ)|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
  classical
  obtain ⟨b,C,hb,hC,N,hN,hPan⟩ := switchedTriplePanEstimate_hbAlpha
  have hα : 0 < hbAlpha := by norm_num [hbAlpha]
  have hlarge : ∀ᶠ X : ℕ in atTop, (60 : ℝ) ≤ (X : ℝ) ^ hbAlpha :=
    ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 60
  obtain ⟨M,hM⟩ := eventually_atTop.mp hlarge
  refine ⟨b,C,hb,hC,max N M,hN.trans (le_max_left _ _),?_⟩
  intro X hX z hz S w hS hdiv hw
  let E (d : ℕ) : ℝ := ((switchedDivisibleTriples hbAlpha X d).card : ℝ) -
    ((switchedCoprimeTriples hbAlpha X d).card : ℝ) / ((60*d).totient : ℝ)
  have he (d : ℕ) (hd : d ∈ S) : E d = ((switchedDivisibleTriples hbAlpha X d).card : ℝ) -
      ((orderedFactorTriples hbAlpha X).card : ℝ) / 16 / (d.totient : ℝ) := by
    have h240 := (mem_filter.mp (hS hd)).2
    have hc : Nat.Coprime 60 d :=
      (Nat.Coprime.coprime_dvd_right (show 60 ∣ 240 by decide) h240).symm
    dsimp only [E]
    rw [switchedCoprimeTriples_eq_pool_of_sieve_divisor
      (hM X ((le_max_right _ _).trans hX)) hz (hdiv d hd), Nat.totient_mul hc,
      show (60 : ℕ).totient = 16 by decide, Nat.cast_mul, Nat.cast_ofNat, div_div]
  calc
    _ = ∑ d ∈ S, |w d| * |E d| := by
      apply sum_congr rfl
      intro d hd
      rw [he d hd]
    _ ≤ ∑ d ∈ S, |E d| := sum_le_sum fun d hd =>
      mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hS (fun d _ _ => abs_nonneg (E d))).trans
      (hPan X ((le_max_left _ _).trans hX))

end Conjectures.Goldbach.HeathBrownArtin
