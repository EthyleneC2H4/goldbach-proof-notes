import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.SecondSingleMain
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseAnalyticAux

open Finset MeasureTheory BuchstabSwitching
open scoped BigOperators Topology

namespace ChenComplementResearch.SecondSingle

private def edge (j : ℕ) : ℚ := (152 + 2 * (j : ℚ)) / 1000
private def node (j : ℕ) : ℕ := 189 * (559 - (152 + 2 * (j + 1))) / 90
private def height (j : ℕ) : ℚ :=
  ((12 / 5) * ((ChenCoarse.raw (node j)).Fu / (ChenCoarse.precision : ℚ)) / (node j / (189 : ℚ))) /
    (90 / 1000)
private def area (j : ℕ) : ℚ :=
  height j * (edge (j + 1) - edge j) * (1 / edge j + 1 / edge (j + 1)) / 2

/-- The mesh node is the rounded-down residual ratio at the right edge of each cell. -/
private theorem grid_valid : ∀ j : Fin 12,
    1 ≤ node j ∧ node j ≤ 1512 ∧ 0 ≤ height j ∧
    152 / 1000 ≤ edge j ∧ edge j ≤ edge (j + 1) ∧ edge (j + 1) ≤ 176 / 1000 ∧
    node j / (189 : ℚ) ≤ (559 / 1000 - edge (j + 1)) / (90 / 1000) ∧
    (559 / 1000 - edge (j + 1)) / (90 / 1000) < ((node j : ℚ) + 1) / 189 := by decide +kernel

private theorem grid_total : (∑ j ∈ range 12, area j) =
    (520100131937771315801464078725150364427 / 469684395713735079938532633876000000000 : ℚ) := by
  decide +kernel

private noncomputable def kernel (t : ℝ) : ℝ :=
  ((6 / 5) * buchstabF 2 ((totalLevel - t) / sieveCutoff) / sieveCutoff) / t

private theorem ker_continuous : ContinuousOn kernel (Set.Icc leftEdge rightEdge) := by
  have harg : ContinuousOn (fun t : ℝ => buchstabF 2 ((totalLevel - t) / sieveCutoff))
      (Set.Icc leftEdge rightEdge) := by
    apply (buchstabF_continuousOn 2).comp
      ((continuous_const.sub continuous_id).div_const sieveCutoff).continuousOn
    intro t ht
    change 0 < (totalLevel - t) / sieveCutoff
    exact div_pos (sub_pos.mpr (ht.2.trans_lt (by norm_num [rightEdge, totalLevel])))
      (by norm_num [sieveCutoff])
  exact ((harg.const_mul (6 / 5)).div_const _).div continuousOn_id (fun t ht =>
    (lt_of_lt_of_le (by norm_num [leftEdge] : 0 < leftEdge) ht.1).ne')

private theorem ker_integrable {l u : ℝ} (hl : leftEdge ≤ l) (hlu : l ≤ u) (hu : u ≤ rightEdge) :
    IntervalIntegrable kernel volume l u :=
  (ker_continuous.mono (Set.Icc_subset_Icc hl hu)).intervalIntegrable_of_Icc hlu

private theorem integral_eq_kernel : integralPrice = ∫ t in leftEdge..rightEdge, kernel t := by
  unfold integralPrice
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num [leftEdge, rightEdge] : leftEdge ≤ rightEdge)] at ht
  have ha : 0 < sieveCutoff := by norm_num [sieveCutoff]
  have hpos := (by norm_num [leftEdge] : 0 < leftEdge).trans_le ht.1
  have hres : 0 < totalLevel - t := sub_pos.mpr (ht.2.trans_lt (by norm_num [rightEdge, totalLevel]))
  unfold kernel
  rw [BjsBridge.buchstabF_two_eq (div_pos hres ha).ne']
  field_simp [hpos.ne', ha.ne', hres.ne'] <;> ring

private theorem reciprocal_chord_integral {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    (∫ t in l..u, (l + u - t) / (l * u)) = (u - l) * (1 / l + 1 / u) / 2 := by
  have hsub : (∫ t in l..u, l + u - t) = (∫ _t in l..u, l + u) - ∫ t in l..u, t :=
    intervalIntegral.integral_sub (f := fun _ : ℝ => l + u) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable l u)
  rw [intervalIntegral.integral_div, hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
  field_simp [hl.ne', hu.ne']
  ring

private theorem grid_cell {j : ℕ} (hj : j < 12) :
    (∫ t in (edge j : ℝ)..(edge (j + 1) : ℝ), kernel t) ≤ (area j : ℝ) := by
  obtain ⟨hi₁, hi₂, hH, hL, hlr, hR, hnode, _⟩ := grid_valid ⟨j, hj⟩
  let l : ℝ := edge j
  let u : ℝ := edge (j + 1)
  let x : ℝ := (node j : ℝ) / 189
  have hl : leftEdge ≤ l := by
    simpa only [l, leftEdge, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hL
  have hu : u ≤ rightEdge := by
    simpa only [u, rightEdge, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hR
  have hlu : l ≤ u := (Rat.cast_le (K := ℝ)).2 hlr
  have ha : 0 < sieveCutoff := by norm_num [sieveCutoff]
  have hl0 := (by norm_num [leftEdge] : 0 < leftEdge).trans_le hl
  have hu0 := hl0.trans_le hlu
  have hx : 0 < x := by dsimp [x]; exact div_pos (by exact_mod_cast hi₁ : (0 : ℝ) < node j) (by norm_num)
  have hxlow : x ≤ (totalLevel - u) / sieveCutoff := by
    change (node j : ℝ) / 189 ≤ (559 / 1000 - (edge (j + 1) : ℝ)) / (90 / 1000)
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_sub] using
      (Rat.cast_le (K := ℝ)).2 hnode
  have hcap : (0 : ℝ) ≤ (height j : ℝ) := by exact_mod_cast hH
  have hdde := (CoarseAnalyticAux.mesh_enclosure (node j) hi₁ hi₂).2.2.2
  have hh : (12 / 5 : ℝ) * BjsBridge.u_F x / x / sieveCutoff ≤ (height j : ℝ) := by
    unfold height
    push_cast
    change (12 / 5 : ℝ) * BjsBridge.u_F x / x / sieveCutoff ≤
      (12 / 5 : ℝ) * (((ChenCoarse.raw (node j)).Fu : ℝ) / ChenCoarse.precision) / x / sieveCutoff
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hdde]) hx.le) ha.le
  change (∫ t in l..u, kernel t) ≤ _
  calc
    _ ≤ ∫ t in l..u, (height j : ℝ) * ((l + u - t) / (l * u)) := by
      refine intervalIntegral.integral_mono_on hlu (ker_integrable hl hlu hu)
        ((((continuous_const.sub continuous_id).div_const (l * u)).const_mul _).intervalIntegrable l u) ?_
      intro t ht
      have ht0 := hl0.trans_le ht.1
      have hxt : x ≤ (totalLevel - t) / sieveCutoff :=
        hxlow.trans (div_le_div_of_nonneg_right (sub_le_sub_left ht.2 _) ha.le)
      have hF := (buchstabF_antitoneOn (by norm_num : (0 : ℝ) < 2)) hx (hx.trans_le hxt) hxt
      have hnum : (6 / 5 : ℝ) * buchstabF 2 ((totalLevel - t) / sieveCutoff) / sieveCutoff ≤
          (height j : ℝ) := by
        calc
          _ ≤ (6 / 5 : ℝ) * buchstabF 2 x / sieveCutoff :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num)) ha.le
          _ = (12 / 5 : ℝ) * BjsBridge.u_F x / x / sieveCutoff := by
            rw [BjsBridge.buchstabF_two_eq hx.ne']
            ring
          _ ≤ _ := hh
      have hrec : 1 / t ≤ (l + u - t) / (l * u) := by
        apply (div_le_div_iff₀ ht0 (mul_pos hl0 hu0)).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
      exact (div_le_div_of_nonneg_right hnum ht0.le).trans (by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hrec hcap)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, reciprocal_chord_integral hl0 hu0]
      unfold area
      push_cast
      dsimp only [l, u]
      ring

/-- Strict upper enclosure from twelve reciprocal chords and the certified upper-sieve mesh. -/
theorem integralPrice_lt : integralPrice < (1.1074 : ℝ) := by
  have hstart : (edge 0 : ℝ) = leftEdge := by norm_num [edge, leftEdge]
  have hend : (edge 12 : ℝ) = rightEdge := by norm_num [edge, rightEdge]
  have bound : ∀ k : ℕ, k ≤ 12 →
      (∫ t in leftEdge..(edge k : ℝ), kernel t) ≤ ∑ j ∈ range k, (area j : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp [hstart]
    | succ j ih =>
      intro hj
      have hj' : j < 12 := by omega
      obtain ⟨_, _, _, hL, hlr, hR, _, _⟩ := grid_valid ⟨j, hj'⟩
      have h1 : leftEdge ≤ (edge j : ℝ) := by
        simpa only [leftEdge, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hL
      have h2 : (edge j : ℝ) ≤ (edge (j + 1) : ℝ) := (Rat.cast_le (K := ℝ)).2 hlr
      have h3 : (edge (j + 1) : ℝ) ≤ rightEdge := by
        simpa only [rightEdge, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hR
      rw [← intervalIntegral.integral_add_adjacent_intervals (ker_integrable le_rfl h1 (h2.trans h3))
        (ker_integrable h1 h2 h3), sum_range_succ]
      exact add_le_add (ih hj'.le) (grid_cell hj')
  rw [integral_eq_kernel, ← hend]
  have hgrid := (Rat.cast_lt (K := ℝ)).2 (show (∑ j ∈ range 12, area j) < (1.1074 : ℚ) by
    rw [grid_total]
    norm_num)
  push_cast at hgrid
  exact (bound 12 le_rfl).trans_lt (by norm_num at hgrid ⊢; exact hgrid)

/-- The second-band main term with its finite Euler product and actual prime sum
is below the stated price for every sufficiently large even target. -/
theorem arithmeticMain_eventually_lt : ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
    arithmeticMain N < (1.1075 : ℝ) * ChenCore.mainScale N 1 := by
  have hprice := integralPrice_lt.trans (by norm_num : (1.1074 : ℝ) < 1.1075)
  have h := arithmeticMain_limit.eventually (gt_mem_nhds hprice)
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at h
  obtain ⟨T, h⟩ := h
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN hEven
  have hn := (le_max_left 4 T).trans hN
  exact (div_lt_iff₀ (SieveDirect.mainScale_pos (by omega) (by decide : 1 ≤ 1))).mp
    (h N ((le_max_right 4 T).trans hN) hEven)

end ChenComplementResearch.SecondSingle
