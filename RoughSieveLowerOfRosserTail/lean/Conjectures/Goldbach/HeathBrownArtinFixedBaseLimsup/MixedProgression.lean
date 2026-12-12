import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.RoughSieve
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

/-- The least residue for the mixed progression when `d` is coprime to 240. -/
def mixedPrimeResidue (d : ℕ) : ℕ :=
  if hd : Nat.Coprime d 240 then (Nat.chineseRemainder hd.symm 53 1).val else 1

theorem mixedPrimeResidue_spec {d : ℕ} (hd : Nat.Coprime d 240) :
    Nat.ModEq 240 (mixedPrimeResidue d) 53 ∧ Nat.ModEq d (mixedPrimeResidue d) 1 := by
  simpa only [mixedPrimeResidue, dite_eq_left hd] using (Nat.chineseRemainder hd.symm 53 1).property

theorem mixedPrimeResidue_lt {d : ℕ} (hd : Nat.Coprime d 240) :
    mixedPrimeResidue d < 240 * d := by
  have hd₀ : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  simpa only [mixedPrimeResidue, dite_eq_left hd] using
    Nat.chineseRemainder_lt_mul hd.symm 53 1 (by decide) hd₀

theorem mixedPrimeResidue_coprime {d : ℕ} (hd : Nat.Coprime d 240) :
    Nat.Coprime (mixedPrimeResidue d) (240 * d) := by
  obtain ⟨h240, hOne⟩ := mixedPrimeResidue_spec hd
  have hc240 := Nat.coprime_of_mul_modEq_one 77 ((h240.mul_right 77).trans (by decide))
  have hcd := Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using hOne)
  exact hc240.mul_right hcd

theorem quotient_coprime_of_progression {p : ℕ} (hp : Nat.mod p 240 = 53) :
    Nat.Coprime ((p - 1) / 4) 240 := by
  have h60 : Nat.ModEq 60 ((p - 1) / 4) 13 := (quotient_progression hp).2
  have hc60 := Nat.coprime_of_mul_modEq_one 37 ((h60.mul_right 37).trans (by decide))
  exact (Nat.Coprime.coprime_dvd_right (show (4 : ℕ) ∣ 60 by decide) hc60).mul_right hc60

theorem mixedPrimeResidue_iff {d p : ℕ} (hd : Nat.Coprime d 240) :
    Nat.ModEq (240 * d) p (mixedPrimeResidue d) ↔
      Nat.mod p 240 = 53 ∧ d ∣ (p - 1) / 4 := by
  obtain ⟨h240, hOne⟩ := mixedPrimeResidue_spec hd
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hd.symm]
  constructor
  · rintro ⟨hp240, hpOne⟩
    have hp : Nat.mod p 240 = 53 := hp240.trans h240
    have hp₁ : 1 ≤ p := (by decide : 1 ≤ 53).trans (progression_le hp)
    have hDiv := (Nat.modEq_iff_dvd' hp₁).mp (hpOne.trans hOne).symm
    rw [(quotient_progression hp).1] at hDiv
    have hCoprimeFour := Nat.Coprime.coprime_dvd_right (show (4 : ℕ) ∣ 240 by decide) hd
    exact ⟨hp, hCoprimeFour.dvd_of_dvd_mul_left hDiv⟩
  · rintro ⟨hp, hDiv⟩
    have hp240 : Nat.ModEq 240 p 53 := hp
    have hp₁ : 1 ≤ p := (by decide : 1 ≤ 53).trans (progression_le hp)
    have h4 : d ∣ p - 1 := (quotient_progression hp).1.symm ▸ dvd_mul_of_dvd_right hDiv 4
    exact ⟨hp240.trans h240.symm, ((Nat.modEq_iff_dvd' hp₁).mpr h4).symm.trans hOne.symm⟩

noncomputable def shiftedDivisorPrimes (X d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 X).filter fun p => p.Prime ∧ Nat.mod p 240 = 53 ∧ d ∣ (p - 1) / 4

theorem shiftedDivisorPrimes_eq_empty {d : ℕ} (hd : ¬ Nat.Coprime d 240) (X : ℕ) :
    shiftedDivisorPrimes X d = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨_, _, hpMod, hDiv⟩ := Finset.mem_filter.mp hp
  exact hd (Nat.Coprime.coprime_dvd_right hDiv (quotient_coprime_of_progression hpMod).symm).symm

noncomputable def mixedProgressionPrimeCount (X d : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 X).filter fun p =>
    p.Prime ∧ Nat.ModEq (240 * d) p (mixedPrimeResidue d)).card

theorem mixedProgressionPrimeCount_eq_card {d : ℕ} (hd : Nat.Coprime d 240) (X : ℕ) :
    mixedProgressionPrimeCount X d = (shiftedDivisorPrimes X d).card := by
  classical
  unfold mixedProgressionPrimeCount shiftedDivisorPrimes
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [mixedPrimeResidue_iff hd]

theorem mixed_modulus_totient {d : ℕ} (hd : Nat.Coprime d 240) :
    (240 * d).totient = 64 * d.totient := by
  rw [Nat.totient_mul hd.symm, show (240 : ℕ).totient = 64 by decide]

noncomputable def logarithmicIntegralFromTwo (X : ℕ) : ℝ :=
  ∫ t in (2 : ℝ)..(X : ℝ), (Real.log t)⁻¹

/-- Well-factorable weights of order one, using the real level splits of the BFI transfer. -/
def WellFactorableWeight (Q : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ)) → w d = 0) ∧
  ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
    ∃ w₁ w₂ : ℕ → ℝ,
      (∀ d : ℕ, |w₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → w₁ d = 0)) ∧
      (∀ d : ℕ, |w₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → w₂ d = 0)) ∧
      (∀ d : ℕ, 1 ≤ d → w d = ∑ e ∈ d.divisors, w₁ e * w₂ (d / e))

noncomputable def mixedModuli (Q : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor Q)).filter (fun d => Nat.Coprime d 240)

/-- Harper's mixed progression estimate at a fixed level exponent below `4 / 7`. -/
def MixedProgressionDistribution (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (X : ℕ) (w : ℕ → ℝ), X₀ ≤ X → WellFactorableWeight ((X : ℝ) ^ θ) w →
        |∑ d ∈ mixedModuli ((X : ℝ) ^ θ), w d *
          ((mixedProgressionPrimeCount X d : ℝ) -
            logarithmicIntegralFromTwo X / ((240 * d).totient : ℝ))| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

theorem mixed_distribution_for_shifted_counts {θ A : ℝ}
    (hDistribution : MixedProgressionDistribution θ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (X : ℕ) (w : ℕ → ℝ), X₀ ≤ X → WellFactorableWeight ((X : ℝ) ^ θ) w →
        |∑ d ∈ mixedModuli ((X : ℝ) ^ θ), w d *
          (((shiftedDivisorPrimes X d).card : ℝ) -
            (logarithmicIntegralFromTwo X / 64) / (d.totient : ℝ))| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, X₀, hX₀, hEstimate⟩ := hDistribution A hA
  refine ⟨C, hC, X₀, hX₀, fun X w hX hw => ?_⟩
  have hSum : (∑ d ∈ mixedModuli ((X : ℝ) ^ θ), w d *
      ((mixedProgressionPrimeCount X d : ℝ) -
        logarithmicIntegralFromTwo X / ((240 * d).totient : ℝ))) =
      ∑ d ∈ mixedModuli ((X : ℝ) ^ θ), w d *
        (((shiftedDivisorPrimes X d).card : ℝ) -
          (logarithmicIntegralFromTwo X / 64) / (d.totient : ℝ)) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hCop : Nat.Coprime d 240 := (Finset.mem_filter.mp hd).2
    rw [mixedProgressionPrimeCount_eq_card hCop, mixed_modulus_totient hCop,
      Nat.cast_mul, Nat.cast_ofNat, div_div]
  rw [← hSum]
  exact hEstimate X w hX hw

/-- An eventual lower bound keeps any coefficient strictly below the sieve main coefficient. -/
theorem rough_sieve_lower_of_main_and_error {α c L C : ℝ} {M E : ℕ → ℝ} {N : ℕ}
    (hGap : L < c)
    (hSieve : ∀ X : ℕ, N ≤ X → M X - E X ≤ ((roughSievePrimes α X).card : ℝ))
    (hMain : ∀ X : ℕ, N ≤ X → c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ M X)
    (hError : ∀ X : ℕ, N ≤ X → E X ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      L * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((roughSievePrimes α X).card : ℝ) := by
  have hTendsto := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Nlog, hNlog⟩ := Filter.eventually_atTop.mp (hTendsto.eventually_ge_atTop (C / (c - L)))
  refine ⟨max 3 (max N Nlog), fun X hX => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left _ _).trans hX
  have hBoth : max N Nlog ≤ X := (le_max_right 3 _).trans hX
  have hN : N ≤ X := (le_max_left _ _).trans hBoth
  have hLogPos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLog : C / (c - L) ≤ Real.log (X : ℝ) := hNlog X ((le_max_right _ _).trans hBoth)
  have hCoeff : C ≤ (c - L) * Real.log (X : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hGap)).mp hLog
  have hErrorScaled : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤
      (c - L) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hLogPos 3)).mpr
    have hCancel : (c - L) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 *
        (Real.log (X : ℝ)) ^ 3 = (c - L) * Real.log (X : ℝ) * (X : ℝ) := by
      field_simp [hLogPos.ne']
    rw [hCancel]
    exact mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg X)
  calc
    L * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 -
          (c - L) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    _ ≤ M X - E X := sub_le_sub (hMain X hN) ((hError X hN).trans hErrorScaled)
    _ ≤ _ := hSieve X hN

end Conjectures.Goldbach.HeathBrownArtin
