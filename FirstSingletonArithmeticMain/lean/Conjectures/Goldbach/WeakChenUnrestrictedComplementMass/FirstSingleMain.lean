import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

open Finset Filter MeasureTheory BuchstabSwitching
open scoped BigOperators Topology

namespace ChenComplementResearch.FirstSingle

noncomputable def leftEdge : ℝ := 90 / 1000
noncomputable def rightEdge : ℝ := 152 / 1000
noncomputable def totalLevel : ℝ := 499 / 1000

noncomputable def upperFactor (t : ℝ) : ℝ :=
  buchstabF cBuchstab ((totalLevel - t) / leftEdge)

/-- Prime-mark average in the first marked row, excluding primes dividing the even target. -/
noncomputable def primeAverage (N : ℕ) : ℝ :=
  ∑ r ∈ ChenMertens.primeBinCoprime N 1 leftEdge rightEdge,
    (1 / ((r : ℝ) - 1)) * upperFactor (Real.log (r : ℝ) / Real.log (N : ℝ))

private theorem upperFactor_continuous : ContinuousOn upperFactor (Set.Icc leftEdge rightEdge) := by
  unfold upperFactor
  apply (buchstabF_continuousOn cBuchstab).comp
    ((continuous_const.sub continuous_id).div_const leftEdge).continuousOn
  intro t ht
  change 0 < (totalLevel - t) / leftEdge
  exact div_pos (sub_pos.mpr (ht.2.trans_lt (by norm_num [rightEdge, totalLevel]))) (by norm_num [leftEdge])

private theorem primeAverage_limit : Tendsto primeAverage atTop
    (𝓝 (∫ t in leftEdge..rightEdge, (1 / t) * upperFactor t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : ContinuousOn (fun p : ℝ × ℝ => upperFactor p.2)
      (({0} : Set ℝ) ×ˢ Set.Icc leftEdge rightEdge) :=
    upperFactor_continuous.comp continuous_snd.continuousOn (fun _ h => h.2)
  obtain ⟨T, h⟩ := ChenMertens.primeBin_weighted_sum_uniform
    (by norm_num [leftEdge] : 0 < leftEdge) (by norm_num [leftEdge, rightEdge] : leftEdge < rightEdge)
    (K := {0}) (G := fun _ t => upperFactor t) isCompact_singleton hcont 0 (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hb := (h N 1 ∅ 0 (by simp) hN (by decide) (by simpa using hN1) (by simp)).2
  rw [Real.dist_eq]
  exact (by simpa [primeAverage] using hb : |primeAverage N - _| ≤ ε/2).trans_lt (half_lt_self hε)

private noncomputable def baseProduct (N : ℕ) : ℝ :=
  eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 ((N : ℝ) ^ leftEdge))

/-- Arithmetic main term before replacing the finite Euler product and first mark by limits.
The singleton debit in the eight-band weight has coefficient `5/10`. -/
noncomputable def arithmeticMain (N : ℕ) : ℝ :=
  (1 / 2) * ChenCore.li2 (N : ℝ) * baseProduct N * primeAverage N

/-- The integral used to price this singleton on the classical total modulus range. -/
noncomputable def integralPrice : ℝ := ∫ t in leftEdge..rightEdge,
  2 * BjsBridge.u_F ((totalLevel - t) / leftEdge) / (t * (totalLevel - t))

private noncomputable def modelProduct (N : ℕ) : ℝ :=
  2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
    Real.log ((N : ℝ) ^ leftEdge)

private theorem productRatio_limit : Tendsto (fun N => baseProduct N / modelProduct N)
    (atTop ⊓ Filter.principal {N : ℕ | Even N}) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, h⟩ := ChenMertens.chen_eulerProd_asymp_mul (ε / 2) (half_pos hε)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4 : ℕ)] with N hNT hN hEven
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hz := Real.one_lt_rpow hNR (by norm_num [leftEdge] : 0 < leftEdge)
  have hsmall := Real.rpow_le_rpow_of_exponent_le hNR.le
    (by norm_num [ChenCore.t0, leftEdge] : ChenCore.t0 / 2 ≤ leftEdge)
  have hlarge : (N : ℝ) ^ leftEdge ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNR.le
      (by norm_num [leftEdge] : leftEdge ≤ 1)
  have hb : |baseProduct N - modelProduct N| ≤ (ε/2) * modelProduct N :=
    h N 1 _ hNT hEven (by decide) (by simpa using (show 1 ≤ N by omega)) hsmall hlarge
  have hm : 0 < modelProduct N :=
    div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N 1)) (Real.exp_pos _)) (Real.log_pos hz)
  rw [Real.dist_eq, div_sub_one hm.ne', abs_div, abs_of_pos hm]
  exact ((div_le_iff₀ hm).mpr hb).trans_lt (half_lt_self hε)

private theorem liRatio_limit : Tendsto (fun N : ℕ => ChenCore.li2 (N : ℝ) / (N / Real.log (N : ℝ)))
    atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, _, h⟩ := SieveDirect.li2_ratio_asymp (half_pos hε)
  filter_upwards [eventually_ge_atTop T] with N hN
  exact (by simpa [Real.dist_eq] using h N hN : _ ≤ ε/2).trans_lt (half_lt_self hε)

private theorem integral_normalization :
    (Real.exp (-Real.eulerMascheroniConstant) / leftEdge) *
      (∫ t in leftEdge..rightEdge, (1 / t) * upperFactor t) = integralPrice := by
  rw [← intervalIntegral.integral_const_mul]
  unfold integralPrice
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num [leftEdge, rightEdge] : leftEdge ≤ rightEdge)] at ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (by norm_num [leftEdge] : 0 < leftEdge) ht.1).ne'
  have hd : 0 < totalLevel - t := sub_pos.mpr (ht.2.trans_lt (by norm_num [totalLevel, rightEdge]))
  have ha : 0 < leftEdge := by norm_num [leftEdge]
  have hs := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (div_pos hd ha).ne'
  unfold upperFactor
  calc
    _ = (buchstabF cBuchstab ((totalLevel - t) / leftEdge) * Real.exp (-Real.eulerMascheroniConstant)) /
        (t * leftEdge) := by ring
    _ = _ := by rw [hs]; field_simp [ht0, hd.ne', ha.ne']

/-- The actual prime sum and the finite Euler product in the first singleton's main term
have the published integral normalization for all sufficiently large even targets. -/
theorem arithmeticMain_limit : Tendsto (fun N : ℕ => arithmeticMain N / ChenCore.mainScale N 1)
    (atTop ⊓ Filter.principal {N : ℕ | Even N}) (𝓝 integralPrice) := by
  let L := atTop ⊓ Filter.principal {N : ℕ | Even N}
  have hli := liRatio_limit.mono_left (show L ≤ atTop from inf_le_left)
  have hp := primeAverage_limit.mono_left (show L ≤ atTop from inf_le_left)
  have hprod := ((hli.mul productRatio_limit).mul
    (tendsto_const_nhds.mul hp : Tendsto (fun N : ℕ => Real.exp (-Real.eulerMascheroniConstant) / leftEdge * primeAverage N) L _))
  simp only [one_mul, integral_normalization] at hprod
  apply hprod.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN _
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpos := zero_lt_one.trans hNR
  have hlog := Real.log_pos hNR
  unfold arithmeticMain ChenCore.mainScale modelProduct
  rw [Real.log_rpow hpos]
  simp only [Nat.totient_one, Nat.cast_one, one_mul]
  field_simp [hpos.ne', hlog.ne', (ChenCore.singularFactor_pos N 1).ne', Real.exp_ne_zero,
    show leftEdge ≠ 0 by norm_num [leftEdge]]

/-- With level `0.499` for the first singleton, one feedback round for the other marked
entries clears the frozen coefficient. The zero-round ledger gives a smaller value. -/
theorem first_single_budget_comparison :
    let debit : ℚ := 66304801923332903 / 20000000000000000
    let rest₀ : ℚ := 1617905096833337741314361107062461 / 194531249999999650000000000000000
    let rest₁ : ℚ := 809790012396141370876980552311629 / 97265624999999825000000000000000
    rest₀ - debit - 3.03380067 - 0.0001 < 1233 / 625 ∧
    0.00361116 < rest₁ - debit - 3.03380067 - 0.0001 - 1233 / 625 := by norm_num

end ChenComplementResearch.FirstSingle
