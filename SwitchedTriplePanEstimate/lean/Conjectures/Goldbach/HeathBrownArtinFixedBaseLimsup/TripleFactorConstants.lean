import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownArtin

noncomputable def tripleSwitchIntegral (α : ℝ) : ℝ :=
  ∫ t in α..(1 - 2 * α), Real.log ((1 - α - t) / α) / (t * (1 - t))

noncomputable def orderedTripleSwitchIntegral (α : ℝ) : ℝ :=
  ∫ t in α..(1 - 2 * α), (∫ s in α..(1 - t - α), 1 / (s * (1 - t - s))) / t

set_option maxHeartbeats 800000 in
theorem switch_inner_integral {α B : ℝ} (hα : 0 < α) (hB : 2 * α ≤ B) :
    (∫ s in α..(B - α), 1 / (s * (B - s))) =
      2 / B * Real.log ((B - α) / α) := by
  have hle : α ≤ B - α := by linarith
  have hB0 : 0 < B := by linarith
  have hcont : Continuous (fun s : ℝ => s * (B - s)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (s * (B - s))) volume α (B - α) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    apply continuousOn_const.div hcont.continuousOn
    intro s hs
    exact mul_ne_zero (ne_of_gt (hα.trans_le hs.1)) (by linarith [hs.2])
  have hderiv (s : ℝ) (hs : s ∈ Set.uIcc α (B - α)) :
      HasDerivAt (fun x : ℝ => (Real.log x - Real.log (B - x)) / B)
        (1 / (s * (B - s))) s := by
    rw [Set.uIcc_of_le hle] at hs
    have hs0 : 0 < s := hα.trans_le hs.1
    have hBs : 0 < B - s := by linarith [hs.2]
    have h : HasDerivAt (fun x : ℝ => B - x) (-1) s := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const s B).sub (hasDerivAt_id s)
    convert ((Real.hasDerivAt_log hs0.ne').sub (h.log hBs.ne')).div_const B using 1
    field_simp [hs0.ne', hBs.ne', hB0.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [show B - (B - α) = α by ring, Real.log_div (by linarith : B - α ≠ 0) hα.ne']
  ring

theorem orderedTripleSwitchIntegral_eq_twice {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 3) :
    orderedTripleSwitchIntegral α = 2 * tripleSwitchIntegral α := by
  unfold orderedTripleSwitchIntegral tripleSwitchIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith : α ≤ 1 - 2 * α)] at ht
  have e := switch_inner_integral hα (by linarith [ht.2] : 2 * α ≤ 1 - t)
  dsimp only
  rw [e, show 1 - t - α = 1 - α - t by ring]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
  field_simp [ht0, ht1]

private noncomputable def comparisonKernel (t : ℝ) : ℝ := (2 - 4 * t) / (t * (1 - t))

private theorem comparison_continuous :
    ContinuousOn comparisonKernel (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
  have hnum : Continuous (fun s : ℝ => 2 - 4 * s) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hden : Continuous (fun s : ℝ => s * (1 - s)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  apply hnum.continuousOn.div hden.continuousOn
  intro t ht
  exact mul_ne_zero (by linarith [ht.1]) (by linarith [ht.2])

private theorem comparison_nonneg {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 ≤ comparisonKernel t := by
  unfold comparisonKernel
  exact div_nonneg (by linarith [ht.2]) (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))

private theorem comparison_integral :
    (∫ t in (1 / 4 : ℝ)..(1 / 2), comparisonKernel t) = Real.log (16 / 9) := by
  have hab : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hint : IntervalIntegrable comparisonKernel volume (1 / 4 : ℝ) (1 / 2) :=
    (Set.uIcc_of_le hab ▸ comparison_continuous).intervalIntegrable
  have hder (t : ℝ) (ht : t ∈ Set.uIcc (1 / 4 : ℝ) (1 / 2)) :
      HasDerivAt (fun s : ℝ => 2 * Real.log (s * (1 - s))) (comparisonKernel t) t := by
    rw [Set.uIcc_of_le hab] at ht
    have htt : t * (1 - t) ≠ 0 := mul_ne_zero (by linarith [ht.1]) (by linarith [ht.2])
    have h₁ : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h₂ : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
      convert (hasDerivAt_id t).mul h₁ using 1 <;> first | rfl | (simp only [id_eq]; ring)
    convert (h₂.log htt).const_mul (2 : ℝ) using 1
    unfold comparisonKernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 by norm_num]
  calc
    2 * Real.log (1 / 4) - 2 * Real.log (3 / 16)
        = 2 * (Real.log (1 / 4) - Real.log (3 / 16)) := by ring
    _ = 2 * Real.log (4 / 3) := by
      rw [← Real.log_div (by norm_num : (1 / 4 : ℝ) ≠ 0) (by norm_num : (3 / 16 : ℝ) ≠ 0)]
      norm_num
    _ = Real.log (16 / 9) := by
      have h := (Real.log_pow (4 / 3 : ℝ) 2).symm
      norm_num at h
      exact h

set_option maxHeartbeats 800000 in
theorem tripleSwitchIntegral_le_log {α : ℝ} (hα : (1 / 4 : ℝ) ≤ α) (hα' : α ≤ 1 / 3) :
    tripleSwitchIntegral α ≤ Real.log (16 / 9) := by
  have hα0 : 0 < α := by linarith
  have hab : α ≤ 1 - 2 * α := by linarith
  have hb : 1 - 2 * α ≤ 1 / 2 := by linarith
  have hsub : Set.Icc α (1 - 2 * α) ⊆ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    Set.Icc_subset_Icc hα hb
  let f := fun t : ℝ => Real.log ((1 - α - t) / α) / (t * (1 - t))
  have hden : Continuous (fun s : ℝ => s * (1 - s)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have haff : Continuous (fun s : ℝ => (1 - α - s) / α) :=
    (continuous_const.sub continuous_id).div_const α
  have hnum : ContinuousOn (fun t : ℝ => Real.log ((1 - α - t) / α)) (Set.Icc α (1 - 2 * α)) := by
    apply Real.continuousOn_log.comp haff.continuousOn
    intro t ht
    exact ne_of_gt (div_pos (by linarith [ht.2]) hα0)
  have fcont : ContinuousOn f (Set.Icc α (1 - 2 * α)) := by
    apply hnum.div hden.continuousOn
    intro t ht
    have ht' := hsub ht
    exact mul_ne_zero (show t ≠ 0 by linarith [ht'.1]) (show 1 - t ≠ 0 by linarith [ht'.2])
  have hfi : IntervalIntegrable f volume α (1 - 2 * α) :=
    (Set.uIcc_of_le hab ▸ fcont).intervalIntegrable
  have hgi : IntervalIntegrable comparisonKernel volume α (1 - 2 * α) :=
    (Set.uIcc_of_le hab ▸ comparison_continuous.mono hsub).intervalIntegrable
  have hgi' : IntervalIntegrable comparisonKernel volume (1 / 4 : ℝ) (1 / 2) :=
    (Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) ▸ comparison_continuous).intervalIntegrable
  calc
    tripleSwitchIntegral α = ∫ t in α..(1 - 2 * α), f t := rfl
    _ ≤ ∫ t in α..(1 - 2 * α), comparisonKernel t := by
      apply intervalIntegral.integral_mono_on hab hfi hgi
      intro t ht
      have ht' := hsub ht
      have ht0 : 0 < t := by linarith [ht'.1]
      have ht1 : 0 < 1 - t := by linarith [ht'.2]
      have hu : 0 < (1 - α - t) / α := div_pos (by linarith [ht.2]) hα0
      apply div_le_div_of_nonneg_right _ (mul_nonneg ht0.le ht1.le)
      have hlinear : (1 - α - t) / α ≤ 3 - 4 * t := by
        rw [div_le_iff₀ hα0]
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 4 * α) ht1.le]
      exact (Real.log_le_sub_one_of_pos hu).trans (by linarith)
    _ ≤ ∫ t in (1 / 4 : ℝ)..(1 / 2), comparisonKernel t := by
      apply intervalIntegral.integral_mono_interval hα hab hb _ hgi'
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)))] with t ht
      exact comparison_nonneg (Set.Ioc_subset_Icc_self ht)
    _ = Real.log (16 / 9) := comparison_integral

noncomputable def hbAlpha : ℝ := 251 / 1000

noncomputable def hbTheta : ℝ := 57 / 100

theorem hb_parameters :
    (1 / 4 : ℝ) < hbAlpha ∧ 2 * hbAlpha < hbTheta ∧ hbTheta < 4 / 7 := by
  norm_num [hbAlpha, hbTheta]

theorem hb_log_margin :
    (8 / 3 : ℝ) * Real.log (16 / 9) < (4 / hbTheta) * Real.log (hbTheta / hbAlpha - 1) := by
  have hp : (16 / 9 : ℝ) ^ (19 : ℕ) < (319 / 251 : ℝ) ^ (50 : ℕ) := by norm_num
  have hl := Real.log_lt_log (by positivity : 0 < (16 / 9 : ℝ) ^ (19 : ℕ)) hp
  rw [Real.log_pow, Real.log_pow] at hl
  rw [show hbTheta / hbAlpha - 1 = (319 / 251 : ℝ) by norm_num [hbTheta, hbAlpha]]
  norm_num [hbTheta] at hl ⊢
  linarith only [hl]

theorem hb_sieve_margin :
    (8 / 3 : ℝ) * tripleSwitchIntegral hbAlpha <
      (4 / hbTheta) * Real.log (hbTheta / hbAlpha - 1) :=
  (mul_le_mul_of_nonneg_left
    (tripleSwitchIntegral_le_log (by norm_num [hbAlpha]) (by norm_num [hbAlpha])) (by norm_num)).trans_lt
      hb_log_margin

theorem hb_local_density_arithmetic :
    Nat.totient 240 = 4 * Nat.totient 60 ∧ Nat.totient 240 = 64 ∧
      ((3 - 1 : ℚ) / (3 - 2)) * ((5 - 1 : ℚ) / (5 - 2)) / (Nat.totient 240 : ℚ) = 1 / 24 := by
  have h240 : Nat.totient 240 = 64 := by decide
  have h60 : Nat.totient 60 = 16 := by decide
  norm_num [h240, h60]

end Conjectures.Goldbach.HeathBrownArtin
