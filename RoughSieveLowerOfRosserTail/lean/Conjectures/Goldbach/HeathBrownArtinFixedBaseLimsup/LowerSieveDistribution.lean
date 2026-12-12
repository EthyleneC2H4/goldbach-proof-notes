import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.MixedProgression
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorConstants
import Conjectures.Goldbach.RoughFifthMass

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

noncomputable def mixedMangoldtRemainder (X d : ℕ) : ℝ :=
  OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt X (240 * d) (mixedPrimeResidue d) -
    (X : ℝ) / ((240 * d).totient : ℝ)

/-- Apply the all-classes half-level estimate along the moduli `240 * d`. -/
theorem mixed_absolute_mangoldt_at_bv_level (A : ℝ) (hA : 0 < A) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (X : ℕ) (D : Finset ℕ), X₀ ≤ X →
        (∀ d ∈ D, 1 ≤ d ∧ Nat.Coprime d 240 ∧
          240 * d ≤ ⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊) →
        (∑ d ∈ D, |mixedMangoldtRemainder X d|) ≤
          C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
  classical
  obtain ⟨b, hb, C, hC, x₀, _, hBV⟩ := OAI.LargePrimeGaps.roughFifthBV A hA
  refine ⟨b, C, hb, hC, max 3 ⌈x₀⌉₊, le_max_left _ _, ?_⟩
  intro X D hX hD
  have hx₀ : x₀ ≤ (X : ℝ) := (Nat.le_ceil x₀).trans
    (Nat.cast_le.mpr ((le_max_right 3 ⌈x₀⌉₊).trans hX))
  let Q := ⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊
  let moduli := D.image (fun d : ℕ => 240 * d)
  have hSub : moduli ⊆ Finset.Icc 1 Q := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨by have := (hD d hd).1; omega, (hD d hd).2.2⟩
  have hInj : (D : Set ℕ).InjOn (fun d : ℕ => 240 * d) := by
    intro d _ e _ h
    change 240 * d = 240 * e at h
    exact Nat.mul_left_cancel (by decide) h
  calc
    (∑ d ∈ D, |mixedMangoldtRemainder X d|) ≤
        ∑ d ∈ D, (OAI.LargePrimeGaps.endpointError X (240 * d) : ℝ) := by
      exact Finset.sum_le_sum fun d hd => OAI.LargePrimeGaps.endpointClassError_le X
        (mixedPrimeResidue_lt (hD d hd).2.1) (mixedPrimeResidue_coprime (hD d hd).2.1)
    _ = ∑ q ∈ moduli, (OAI.LargePrimeGaps.endpointError X q : ℝ) := by
      dsimp only [moduli]
      rw [Finset.sum_image hInj]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (OAI.LargePrimeGaps.endpointError X q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => (OAI.LargePrimeGaps.endpointError X q).coe_nonneg)
    _ ≤ _ := hBV (X : ℝ) hx₀

/-- Bounded signed weights preserve the mixed half-level bound for Mangoldt counts. -/
theorem mixed_weighted_mangoldt_at_bv_level (A : ℝ) (hA : 0 < A) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (X : ℕ) (D : Finset ℕ) (w : ℕ → ℝ), X₀ ≤ X →
        (∀ d ∈ D, 1 ≤ d ∧ Nat.Coprime d 240 ∧
          240 * d ≤ ⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊) →
        (∀ d ∈ D, |w d| ≤ 1) →
        |∑ d ∈ D, w d * mixedMangoldtRemainder X d| ≤
          C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨b, C, hb, hC, X₀, hX₀, hBV⟩ := mixed_absolute_mangoldt_at_bv_level A hA
  refine ⟨b, C, hb, hC, X₀, hX₀, fun X D w hX hD hw => ?_⟩
  calc
    |∑ d ∈ D, w d * mixedMangoldtRemainder X d| ≤
        ∑ d ∈ D, |w d * mixedMangoldtRemainder X d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, |mixedMangoldtRemainder X d| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
    _ ≤ _ := hBV X D hX hD

noncomputable def mixedPrimeRemainder (X d : ℕ) : ℝ :=
  (mixedProgressionPrimeCount X d : ℝ) - logarithmicIntegralFromTwo X / ((240 * d).totient : ℝ)

/-- A fixed integer cannot realize the mixed residue over the growing coprime modulus range. -/
theorem no_common_mixed_residue :
    ¬ ∃ a : ℕ, Nat.mod a 240 = 53 ∧
      ∀ d : ℕ, Nat.Coprime d 240 → Nat.ModEq d a 1 := by
  rintro ⟨a, h240, hAll⟩
  have ha := progression_le h240
  let d := 240 * (a - 1) + 1
  have hdMod : Nat.ModEq 240 d 1 := by simp [d, Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  have hd : Nat.Coprime d 240 :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using hdMod)
  have hDiv := (Nat.modEq_iff_dvd' (show 1 ≤ a by omega)).mp (hAll d hd).symm
  have hLe := Nat.le_of_dvd (show 0 < a - 1 by omega) hDiv
  dsimp [d] at hLe
  omega

/-- The one-sided error needed above the cutoff for the fixed family of actual lower-sieve weights. -/
def MixedLowerSieveTailEstimate {J : ℕ} (lowCutoff : ℕ → ℕ) (w : Fin J → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (∑ j : Fin J, ∑ d ∈ (mixedModuli ((X : ℝ) ^ hbTheta)).filter (fun d => lowCutoff X < 240 * d),
      w j X d * mixedPrimeRemainder X d) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3

theorem WellFactorableWeight.abs_value_le_one {Q : ℝ} {w : ℕ → ℝ} (hQ : 1 ≤ Q)
    (hw : WellFactorableWeight Q w) (d : ℕ) : |w d| ≤ 1 := by
  classical
  by_cases hd : d = 0
  · rw [hw.1 d (Or.inl hd), abs_zero]
    exact zero_le_one
  obtain ⟨w₁, w₂, h₁, h₂, hConv⟩ := hw.2 1 Q le_rfl hQ (one_mul Q)
  rw [hConv d (Nat.pos_of_ne_zero hd), Finset.sum_eq_single 1]
  · rw [Nat.div_one, abs_mul]
    calc
      |w₁ 1| * |w₂ d| ≤ 1 * 1 := mul_le_mul (h₁ 1).1 (h₂ d).1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro e he hne
    have he₁ := Nat.pos_of_mem_divisors he
    have he' : (1 : ℝ) < e := by exact_mod_cast (by omega : 1 < e)
    rw [(h₁ e).2 (Or.inr he'), zero_mul]
  · intro hOne
    exact (hOne (Nat.mem_divisors.mpr ⟨one_dvd d, hd⟩)).elim

/-- For the chosen sieve parameters the leading coefficient exceeds the working lower budget. -/
theorem hb_rough_main_coefficient_gt :
    (13 / 8 : ℝ) < (4 / hbTheta) * Real.log (hbTheta / hbAlpha - 1) := by
  have lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      1 - a / b ≤ Real.log b - Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    linarith
  have h₁ := lower 251 268 (by norm_num) (by norm_num)
  have h₂ := lower 268 285 (by norm_num) (by norm_num)
  have h₃ := lower 285 302 (by norm_num) (by norm_num)
  have h₄ := lower 302 319 (by norm_num) (by norm_num)
  have hLog : (741 / 3200 : ℝ) < Real.log (319 / 251) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁, h₂, h₃, h₄]
  rw [show hbTheta / hbAlpha - 1 = (319 / 251 : ℝ) by norm_num [hbTheta, hbAlpha]]
  norm_num [hbTheta]
  linarith only [hLog]

/-- The finite family's one-sided tail estimate preserves every strict lower coefficient. -/
theorem rough_sieve_lower_of_actual_tail {J N : ℕ} {lowCutoff : ℕ → ℕ}
    {w : Fin J → ℕ → ℕ → ℝ} {M R₀ : ℕ → ℝ} {c L C₀ C₁ : ℝ}
    (hGap : L < c)
    (hMain : ∀ X : ℕ, N ≤ X → c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ M X)
    (hSieve : ∀ X : ℕ, N ≤ X →
      M X - (R₀ X + ∑ j : Fin J, ∑ d ∈ mixedModuli ((X : ℝ) ^ hbTheta),
        w j X d * mixedPrimeRemainder X d) ≤ ((roughSievePrimes hbAlpha X).card : ℝ))
    (hR₀ : ∀ X : ℕ, N ≤ X → R₀ X ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
    (hLow : ∀ X : ℕ, N ≤ X →
      (∑ d ∈ (mixedModuli ((X : ℝ) ^ hbTheta)).filter (fun d => 240 * d ≤ lowCutoff X),
        |mixedPrimeRemainder X d|) ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
    (hWeight : ∀ X : ℕ, N ≤ X → ∀ (j : Fin J) (d : ℕ), |w j X d| ≤ 1)
    (hTail : MixedLowerSieveTailEstimate lowCutoff w) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      L * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((roughSievePrimes hbAlpha X).card : ℝ) := by
  classical
  obtain ⟨C₂, _, N₂, hTail⟩ := hTail
  refine rough_sieve_lower_of_main_and_error (N := max N N₂) (C := C₀ + (J : ℝ) * C₁ + C₂)
    hGap (fun X hX => hSieve X ((le_max_left N N₂).trans hX))
    (fun X hX => hMain X ((le_max_left N N₂).trans hX)) ?_
  intro X hX
  have hN : N ≤ X := (le_max_left N N₂).trans hX
  have hN₂ : N₂ ≤ X := (le_max_right N N₂).trans hX
  let D := mixedModuli ((X : ℝ) ^ hbTheta)
  let small := D.filter (fun d => 240 * d ≤ lowCutoff X)
  let large := D.filter (fun d => lowCutoff X < 240 * d)
  let F := fun (j : Fin J) d => w j X d * mixedPrimeRemainder X d
  have hSplit : (∑ j, ∑ d ∈ D, F j d) =
      (∑ j, ∑ d ∈ small, F j d) + ∑ j, ∑ d ∈ large, F j d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [small, large, not_le] using
      (Finset.sum_filter_add_sum_filter_not D (fun d => 240 * d ≤ lowCutoff X) (F j)).symm
  have hSmall : (∑ j, ∑ d ∈ small, F j d) ≤
      (J : ℝ) * (C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) := calc
    _ ≤ ∑ _j : Fin J, C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.sum_le_sum fun d _ => ?_).trans (hLow X hN)
      exact (le_abs_self _).trans (by
        change |w j X d * mixedPrimeRemainder X d| ≤ |mixedPrimeRemainder X d|
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hWeight X hN j d))
    _ = _ := by simp [nsmul_eq_mul]
  change R₀ X + (∑ j, ∑ d ∈ D, F j d) ≤
    (C₀ + (J : ℝ) * C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3
  rw [hSplit]
  calc
    _ ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
          ((J : ℝ) * (C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) +
            C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) := by
      exact add_le_add (hR₀ X hN) (add_le_add hSmall (hTail X hN₂))
    _ = _ := by ring

end Conjectures.Goldbach.HeathBrownArtin
