import Conjectures.Goldbach.BmorPsiPerQSmall.Poisson

/-! Stieltjes estimates adapted from lokinko (Apache 2.0), GmUnsmoothPsiAp,
    official commit 07e1e44ac74545290b22d0ef62b9a08c252b2620.
    Change the lower cutoff from 2 to 16 and pay for small ordinates
    by a Poisson sum, using the functional equation at -1 and 2. -/
noncomputable section
namespace Conjectures.Goldbach.GmUnsmoothPsiApAux
open Real Complex MeasureTheory Set Filter Finset ArithmeticFunction G018Tail65
open scoped Topology
set_option maxHeartbeats 6500000 in
lemma integral_nUpper_sixteen (d : ℕ) (hd : 1 ≤ d) {U : ℝ} (hU : 16 ≤ U) :
    ∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2 ≤
      (1 / Real.pi) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 16) +
        (Real.log U ^ 2 - Real.log 16 ^ 2) / 2) +
      (0.35 * Real.log (d : ℝ) + 6.5) / 16 + 0.35 * (1 + Real.log 16) / 16 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let c0 := Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1))
  let c1 := 0.35 * Real.log (d : ℝ) + 6.5
  have hsplit : ∀ v ∈ Set.Icc (16 : ℝ) U, nUpper d v / v ^ 2 =
      (c0 / Real.pi) * (1 / v) + (1 / Real.pi) * (Real.log v / v) +
        c1 * (1 / v ^ 2) + 0.35 * (Real.log v / v ^ 2) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hlog1 : Real.log ((d : ℝ) * v / (2 * Real.pi * Real.exp 1)) = c0 + Real.log v := by
      rw [show (d : ℝ) * v / (2 * Real.pi * Real.exp 1) =
          ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * v by ring,
        Real.log_mul (by positivity) hv0.ne']
    have hlog2 : Real.log ((d : ℝ) * v) = Real.log (d : ℝ) + Real.log v :=
      Real.log_mul hd0.ne' hv0.ne'
    unfold nUpper
    rw [hlog1, hlog2]
    dsimp [c0, c1]; field_simp [hv0.ne']; ring
  have i1 : IntervalIntegrable (fun v => (c0 / Real.pi) * (1 / v)) volume 16 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun v hv => ne_of_gt (by linarith [hv.1]))))
  have i2 : IntervalIntegrable (fun v => (1 / Real.pi) * (Real.log v / v)) volume 16 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv => ne_of_gt (by linarith [hv.1]))).div
        continuousOn_id (fun v hv => ne_of_gt (by linarith [hv.1]))))
  have i3 : IntervalIntegrable (fun v => c1 * (1 / v ^ 2)) volume 16 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))))
  have i4 : IntervalIntegrable (fun v => 0.35 * (Real.log v / v ^ 2)) volume 16 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv => ne_of_gt (by linarith [hv.1]))).div
        (continuousOn_id.pow 2) (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))))
  have heq_int : ∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2 =
      ∫ v in (16 : ℝ)..U, (c0 / Real.pi) * (1 / v) + (1 / Real.pi) * (Real.log v / v) +
        c1 * (1 / v ^ 2) + 0.35 * (Real.log v / v ^ 2) :=
    intervalIntegral.integral_congr (fun v hv => by rw [Set.uIcc_of_le hU] at hv; exact hsplit v hv)
  rw [heq_int, intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div 16 U (by norm_num) hU, integral_log_div 16 U (by norm_num) hU,
    ← inv_sub_inv_eq_integral (by norm_num) hU, integral_log_div_sq 16 U (by norm_num) hU]
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]
    linarith [Real.log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))]
  have hUpos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ 1 + Real.log U := by linarith [Real.log_nonneg (by linarith : 1 ≤ U)]
  have ht1 : 0 ≤ c1 / U := div_nonneg hc1_nn hUpos.le
  have ht2 : 0 ≤ 0.35 * ((1 + Real.log U) / U) := mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
  have halg : (c0 / Real.pi) * (Real.log U - Real.log 16) +
        (1 / Real.pi) * ((Real.log U ^ 2 - Real.log 16 ^ 2) / 2) +
        c1 * (1 / 16 - 1 / U) + 0.35 * ((1 + Real.log 16) / 16 - (1 + Real.log U) / U) +
      c1 / U + 0.35 * ((1 + Real.log U) / U) =
      (1 / Real.pi) * (c0 * (Real.log U - Real.log 16) + (Real.log U ^ 2 - Real.log 16 ^ 2) / 2) +
        c1 / 16 + 0.35 * (1 + Real.log 16) / 16 := by ring
  dsimp [c0, c1] at halg ht1 ht2 ⊢
  linarith

def price12 (d : ℕ) (U : ℝ) : ℝ :=
  2.91 * tariff d +
    (1 / Real.pi) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 16) +
      (Real.log U ^ 2 - Real.log 16 ^ 2) / 2) +
    (0.35 * Real.log (d : ℝ) + 6.5) / 16 + 0.35 * (1 + Real.log 16) / 16

set_option maxHeartbeats 6500000 in
lemma zero_sum_from_poisson (hG : GRHHyp) {q d : ℕ} (hd : 3 ≤ d) (hdiv : q ∣ d) [NeZero q] (hq : 2 ≤ q) (hqd : q ≤ d)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T Cm Ct : ℝ} (hU : 16 ≤ U) (hUT : U ≤ T) (hCm : 0 ≤ Cm) (hCmCt : Cm ≤ Ct)
    (Z : Finset ℂ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0)
    (w : ℂ → ℝ)
    (hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 16 → w ρ ≤ Cm * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖))
    (hw2 : ∀ ρ ∈ Z, 16 < |ρ.im| → |ρ.im| ≤ U →
      w ρ ≤ Cm * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im|))
    (hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w ρ ≤ Ct * (U ^ 2 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im| ^ 3)) :
    (∑ ρ ∈ Z, w ρ) ≤
      Cm * price12 d U + Ct * (zeroSumPart3 d U + U ^ 2 * nUpper d T / T ^ 3) := by
  have hU2 : 16 ≤ U := by linarith
  have hd1 : 1 ≤ d := by omega
  have hqdR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
  have hnUpper_mono : ∀ {v : ℝ}, 2 ≤ v → nUpper q v ≤ nUpper d v := by
    intro v hv
    unfold nUpper
    have hv0 : 0 < v := by linarith
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 : Real.log ((q : ℝ) * v / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((d : ℝ) * v / (2 * Real.pi * Real.exp 1)) := by
      refine Real.log_le_log (by positivity) ?_; gcongr
    have h2 : Real.log ((q : ℝ) * v) ≤ Real.log ((d : ℝ) * v) :=
      Real.log_le_log (by positivity) (by gcongr)
    nlinarith [div_nonneg hv0.le Real.pi_pos.le]
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
  let Nle : ℝ → ℝ := fun v => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ v), m ρ
  have hm_nn : ∀ ρ, 0 ≤ m ρ := fun _ => Nat.cast_nonneg _
  have hNle_ub : ∀ {v : ℝ}, 16 ≤ v → v ≤ T → Nle v ≤ nUpper d v := fun {v} hv2 hvT =>
    (zeroCount_le_nUpper χ hχ Z hZ (by linarith : 2 ≤ v) hvT).trans (hnUpper_mono (by linarith))
  let Z1 := Z.filter (fun ρ => |ρ.im| ≤ 16)
  let Z2 := Z.filter (fun ρ => 16 < |ρ.im| ∧ |ρ.im| ≤ U)
  let Z3 := Z.filter (fun ρ => U < |ρ.im| ∧ |ρ.im| ≤ T)
  have hpart : Z = Z1 ∪ Z2 ∪ Z3 := by
    ext ρ
    simp only [Z1, Z2, Z3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      have him := ((hZ ρ).mp hρ).2.2.1
      rcases le_or_gt |ρ.im| 16 with h2 | h2
      · exact Or.inl (Or.inl ⟨hρ, h2⟩)
      · rcases le_or_gt |ρ.im| U with hU' | hU'
        · exact Or.inl (Or.inr ⟨hρ, h2, hU'⟩)
        · exact Or.inr ⟨hρ, hU', him⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro ρ h1 h2; simp only [Z1, Z2, Finset.mem_filter] at h1 h2; linarith
  have hd123 : Disjoint (Z1 ∪ Z2) Z3 := by
    rw [Finset.disjoint_left]; intro ρ h12 h3
    simp only [Z1, Z2, Z3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> linarith
  have hsum_split : ∑ ρ ∈ Z, w ρ = (∑ ρ ∈ Z1, w ρ) + (∑ ρ ∈ Z2, w ρ) + (∑ ρ ∈ Z3, w ρ) := by
    rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]

  have hZ1 : ∑ ρ ∈ Z1, w ρ ≤ Cm * (Nle 16 / 16 + 2.91 * tariff d) := by
    have hc := critical_low hG hχ hq hd hdiv Z1 (by
      intro ρ hρ
      obtain ⟨ha,hb,_,hz⟩ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      exact ⟨ha,hb,hz⟩)
    calc ∑ ρ ∈ Z1, w ρ ≤ ∑ ρ ∈ Z1, Cm * (m ρ / ‖ρ‖) := Finset.sum_le_sum fun ρ hρ =>
          hw1 ρ (Finset.mem_filter.mp hρ).1 (Finset.mem_filter.mp hρ).2
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hc hCm
  have hZ2_sum : ∑ ρ ∈ Z2, m ρ = Nle U - Nle 16 := by
    have hu : Z.filter (fun ρ => |ρ.im| ≤ U) = Z1 ∪ Z2 := by
      ext ρ; simp only [Z1, Z2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hρ, hU'⟩
        rcases le_or_gt |ρ.im| 16 with h2 | h2
        · exact Or.inl ⟨hρ, h2⟩
        · exact Or.inr ⟨hρ, h2, hU'⟩
      · rintro (⟨hρ, h2⟩ | ⟨hρ, _, hU'⟩)
        · exact ⟨hρ, h2.trans hU2⟩
        · exact ⟨hρ, hU'⟩
    have hnu : Nle U = Nle 16 + ∑ ρ ∈ Z2, m ρ := by
      change ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ U), m ρ = _
      rw [hu, Finset.sum_union hd12]
    linarith
  have hZ2 : ∑ ρ ∈ Z2, w ρ ≤
      Cm * ((Nle U - Nle 16) / U + ∫ v in (16 : ℝ)..U, (nUpper d v - Nle 16) * (1 / v ^ 2)) := by
    have hstep1 : ∑ ρ ∈ Z2, w ρ ≤ Cm * ∑ ρ ∈ Z2, m ρ * (1 / |ρ.im|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hρZ, h2, hU'⟩ := Finset.mem_filter.mp hρ
      exact (hw2 ρ hρZ h2 hU').trans_eq (by ring)
    have hg_cont2 : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.Icc 16 U) := fun v hv => by
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt
    have hst : ∑ ρ ∈ Z2, m ρ * (1 / |ρ.im|) ≤
        (∑ ρ ∈ Z2, m ρ) * (1 / U) + ∫ v in (16 : ℝ)..U, (nUpper d v - Nle 16) * (1 / v ^ 2) := by
      refine stieltjes_sum_le Z2 m (fun ρ _ => hm_nn ρ) 16 U hU2
        (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
        (fun v => 1 / v) (fun v => 1 / v ^ 2) hg_cont2
        (fun v _ => by positivity)
        (fun ρ hρ => by
          obtain ⟨_, h2, hU'⟩ := Finset.mem_filter.mp hρ
          exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq => by linarith)
        (fun v => nUpper d v - Nle 16)
        ((nUpper_continuousOn d hd1 (by norm_num)).sub continuousOn_const)
        (fun v hv => by
          have hsub : Z1 ∪ Z2.filter (fun ρ => |ρ.im| < v) ⊆ Z.filter (fun ρ => |ρ.im| ≤ v) := by
            intro ρ hρ
            simp only [Finset.mem_union, Finset.mem_filter, Z1, Z2] at hρ ⊢
            rcases hρ with ⟨hρZ, h2⟩ | ⟨⟨hρZ, _, _⟩, hlt⟩
            · exact ⟨hρZ, h2.trans hv.1⟩
            · exact ⟨hρZ, hlt.le⟩
          have hd_sub : Disjoint Z1 (Z2.filter (fun ρ => |ρ.im| < v)) :=
            Disjoint.mono_right (Finset.filter_subset _ _) hd12
          have hsum_le : Nle 16 + ∑ ρ ∈ Z2.filter (fun ρ => |ρ.im| < v), m ρ ≤ Nle v := by
            calc Nle 16 + ∑ ρ ∈ Z2.filter (fun ρ => |ρ.im| < v), m ρ
                = ∑ ρ ∈ Z1 ∪ Z2.filter (fun ρ => |ρ.im| < v), m ρ := (Finset.sum_union hd_sub).symm
              _ ≤ Nle v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm_nn _)
          linarith [hNle_ub hv.1 (hv.2.trans hUT)])
    rw [hZ2_sum, mul_one_div] at hst
    exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
  have hZ3_sum : ∑ ρ ∈ Z3, m ρ = Nle T - Nle U := by
    have hu : Z.filter (fun ρ => |ρ.im| ≤ T) = Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3 := by
      ext ρ; simp only [Z3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hρ, hT'⟩
        rcases le_or_gt |ρ.im| U with hU' | hU'
        · exact Or.inl ⟨hρ, hU'⟩
        · exact Or.inr ⟨hρ, hU', hT'⟩
      · rintro (⟨hρ, hU'⟩ | ⟨hρ, _, hT'⟩)
        · exact ⟨hρ, hU'.trans hUT⟩
        · exact ⟨hρ, hT'⟩
    have hd_UT : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ U)) Z3 := by
      rw [Finset.disjoint_left]; intro ρ h1 h3; simp only [Z3, Finset.mem_filter] at h1 h3; linarith
    have hnt : Nle T = Nle U + ∑ ρ ∈ Z3, m ρ := by
      change ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ T), m ρ = _
      rw [hu, Finset.sum_union hd_UT]
    linarith
  have hCt : 0 ≤ Ct := hCm.trans hCmCt
  have hZ3 : ∑ ρ ∈ Z3, w ρ ≤
      Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
        ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4))) := by
    have hstep1 : ∑ ρ ∈ Z3, w ρ ≤ Ct * (U ^ 2 * ∑ ρ ∈ Z3, m ρ * (1 / |ρ.im| ^ 3)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hρZ, hU', hT'⟩ := Finset.mem_filter.mp hρ
      exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
    have hg_cont4 : ContinuousOn (fun v : ℝ => 3 / v ^ 4) (Set.Icc U T) := fun v hv => by
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt
    have hst : ∑ ρ ∈ Z3, m ρ * (1 / |ρ.im| ^ 3) ≤
        (∑ ρ ∈ Z3, m ρ) * (1 / T ^ 3) + ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4) := by
      refine stieltjes_sum_le Z3 m (fun ρ _ => hm_nn ρ) U T hUT
        (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
        (fun v => 1 / v ^ 3) (fun v => 3 / v ^ 4) hg_cont4
        (fun v _ => by positivity)
        (fun ρ hρ => by
          obtain ⟨_, hU', hT'⟩ := Finset.mem_filter.mp hρ
          exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq => by linarith)
        (fun v => nUpper d v - Nle U)
        ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
        (fun v hv => by
          have hsub : Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3.filter (fun ρ => |ρ.im| < v) ⊆
              Z.filter (fun ρ => |ρ.im| ≤ v) := by
            intro ρ hρ
            simp only [Finset.mem_union, Finset.mem_filter, Z3] at hρ ⊢
            rcases hρ with ⟨hρZ, hU'⟩ | ⟨⟨hρZ, _, _⟩, hlt⟩
            · exact ⟨hρZ, hU'.trans hv.1⟩
            · exact ⟨hρZ, hlt.le⟩
          have hd_sub : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ U)) (Z3.filter (fun ρ => |ρ.im| < v)) := by
            rw [Finset.disjoint_left]; intro ρ h1 h3; simp only [Finset.mem_filter, Z3] at h1 h3; linarith
          have hsum_le : Nle U + ∑ ρ ∈ Z3.filter (fun ρ => |ρ.im| < v), m ρ ≤ Nle v := by
            calc Nle U + ∑ ρ ∈ Z3.filter (fun ρ => |ρ.im| < v), m ρ
                = ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3.filter (fun ρ => |ρ.im| < v), m ρ :=
                  (Finset.sum_union hd_sub).symm
              _ ≤ Nle v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm_nn _)
          linarith [hNle_ub (hU2.trans hv.1) hv.2])
    rw [hZ3_sum, mul_one_div] at hst
    exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
  have hI2_int : ∫ v in (16 : ℝ)..U, (nUpper d v - Nle 16) * (1 / v ^ 2) =
      (∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2) - Nle 16 * (1 / 16 - 1 / U) := by
    have hcont2 : ContinuousOn (fun v : ℝ => nUpper d v / v ^ 2) (Set.Icc 16 U) :=
      (nUpper_continuousOn d hd1 (by norm_num)).div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))
    have hc_cont2 : ContinuousOn (fun v : ℝ => Nle 16 / v ^ 2) (Set.Icc 16 U) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))
    have hfun : ∀ v, (nUpper d v - Nle 16) * (1 / v ^ 2) = nUpper d v / v ^ 2 - Nle 16 / v ^ 2 := fun v => by ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc hU2) (hc_cont2.intervalIntegrable_of_Icc hU2)]
    have hconst : ∫ v in (16 : ℝ)..U, Nle 16 / v ^ 2 = Nle 16 * (1 / 16 - 1 / U) := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul, ← one_div]
      rw [← inv_sub_inv_eq_integral (by norm_num) hU2]; ring
    rw [hconst]
  have hI3_int : ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4) =
      3 * (∫ v in U..T, nUpper d v / v ^ 4) - Nle U * (1 / U ^ 3 - 1 / T ^ 3) := by
    have hcont4 : ContinuousOn (fun v : ℝ => nUpper d v / v ^ 4) (Set.Icc U T) :=
      (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 4)
        (fun v hv => ne_of_gt (pow_pos (by linarith [hv.1]) 4))
    have hc_cont4 : ContinuousOn (fun v : ℝ => Nle U * (3 / v ^ 4)) (Set.Icc U T) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4)
        (fun v hv => ne_of_gt (pow_pos (by linarith [hv.1]) 4)))
    have hfun : ∀ v, (nUpper d v - Nle U) * (3 / v ^ 4) = 3 * (nUpper d v / v ^ 4) - Nle U * (3 / v ^ 4) :=
      fun v => by ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub ((hcont4.intervalIntegrable_of_Icc hUT).const_mul 3)
        (hc_cont4.intervalIntegrable_of_Icc hUT),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← inv_cube_sub_inv_cube_eq_integral (by linarith) hUT]
  have hn_sq := integral_nUpper_sixteen d hd1 hU2
  have hn_quart := integral_nUpper_div_quart d (hq.trans hqd) (by linarith : 6 ≤ U) hUT
  have hT2 : 16 ≤ T := hU2.trans hUT
  have hNU : 0 ≤ Nle U := Finset.sum_nonneg fun _ _ => hm_nn _
  have hNT : Nle T ≤ nUpper d T := hNle_ub hT2 le_rfl
  have hU0 : U ≠ 0 := by linarith
  have hT0 : T ≠ 0 := by linarith
  have hcomb : ∑ ρ ∈ Z, w ρ ≤
      Cm * (2.91 * tariff d + ∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2) +
      Ct * (3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3) := by
    have hsplit_bnd : ∑ ρ ∈ Z, w ρ ≤
        Cm * (Nle 16 / 16 + 2.91 * tariff d) +
        Cm * ((Nle U - Nle 16) / U + ∫ v in (16 : ℝ)..U, (nUpper d v - Nle 16) * (1 / v ^ 2)) +
        Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
          ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4))) := by
      rw [hsum_split]
      exact add_le_add (add_le_add hZ1 hZ2) hZ3
    have hNu_drop : Cm * (Nle U / U) - Ct * (Nle U / U) ≤ 0 := by
      have : 0 ≤ Nle U / U := div_nonneg hNU (by linarith)
      nlinarith only [this, hCmCt]
    have hId : Cm * (Nle 16 / 16 + 2.91 * tariff d) +
          Cm * ((Nle U - Nle 16) / U + ((∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2) - Nle 16 * (1 / 16 - 1 / U))) +
          Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
            (3 * (∫ v in U..T, nUpper d v / v ^ 4) - Nle U * (1 / U ^ 3 - 1 / T ^ 3)))) =
        Cm * (2.91 * tariff d + ∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2) +
          Ct * (3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3) +
          (Cm * (Nle U / U) - Ct * (Nle U / U)) := by
      field_simp [hU0, hT0]; ring
    rw [hI2_int, hI3_int] at hsplit_bnd
    linarith only [hsplit_bnd, hNu_drop, hId]
  have hNT_div : U ^ 2 * Nle T / T ^ 3 ≤ U ^ 2 * nUpper d T / T ^ 3 := by gcongr
  have hp12 : 2.91 * tariff d + ∫ v in (16 : ℝ)..U, nUpper d v / v ^ 2 ≤ price12 d U := by
    dsimp [price12]; linarith only [hn_sq]
  have hp3 : 3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3 ≤
      zeroSumPart3 d U + U ^ 2 * nUpper d T / T ^ 3 := by
    dsimp [zeroSumPart3]; linarith only [hn_quart, hNT_div]
  exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hp12 hCm)
    (mul_le_mul_of_nonneg_left hp3 hCt))

set_option maxHeartbeats 6500000 in
lemma price_zero_tail {d : ℕ} (hd1 : 1 ≤ d) (hqm_le_d : d ≤ d)
    {x δ : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) (hδ0 : 0 < δ) (hδ_lo : 2 / Real.sqrt x ≤ δ) :
    (2 / δ) ^ 2 * nUpper (d) (x ^ 2) / (x ^ 2) ^ 3 ≤ 0.002 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
  have hU_le_sx : 2 / δ ≤ Real.sqrt x := by
    rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hU2_le : (2 / δ) ^ 2 ≤ x := by
    calc (2 / δ) ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (by positivity) hU_le_sx 2
      _ = x := Real.sq_sqrt hx0.le
  have hqm_le_x : (d : ℝ) ≤ x := by
    have h1 : (d : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqm_le_d
    linarith only [h1, hd_lt, hsx_le_x]
  have hn_le : nUpper (d) (x ^ 2) ≤ 3 * x ^ 2 * Real.sqrt x := by
    unfold nUpper
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      nlinarith only [Real.pi_gt_three, h1]
    have hlog_qt : Real.log ((d : ℝ) * x ^ 2) ≤ 6 * Real.sqrt x := by
      have h1 : (d : ℝ) * x ^ 2 ≤ x ^ 3 := by nlinarith only [hqm_le_x, hx]
      have h2 : Real.log ((d : ℝ) * x ^ 2) ≤ 3 * Real.log x := by
        calc Real.log ((d : ℝ) * x ^ 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
      linarith only [h2, log_le_two_mul_sqrt hx0.le]
    have hlog1 : Real.log ((d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤ 6 * Real.sqrt x :=
      (Real.log_le_log (by positivity) (div_le_self (by positivity) h2pie)).trans hlog_qt
    have hdiv3 : (x ^ 2 / Real.pi) * Real.log ((d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤
        2 * x ^ 2 * Real.sqrt x := by
      have h3 : x ^ 2 / Real.pi ≤ x ^ 2 / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 3) hpi3.le
      calc (x ^ 2 / Real.pi) * Real.log ((d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1))
          ≤ (x ^ 2 / Real.pi) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ ≤ (x ^ 2 / 3) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * x ^ 2 * Real.sqrt x := by ring
    have hx2 : (10 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    have hrem : 0.35 * Real.log ((d : ℝ) * x ^ 2) + 6.5 ≤ x ^ 2 * Real.sqrt x := by
      have h0 : 0.35 * (6 * Real.sqrt x) + 6.5 ≤ x ^ 2 * Real.sqrt x := by nlinarith only [hx2, hsx_ge]
      linarith only [h0, hlog_qt]
    linarith only [hdiv3, hrem]
  have hn_nn : 0 ≤ nUpper (d) (x ^ 2) := by
    unfold nUpper
    have hq1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hx2_ge20 : (20 : ℝ) ≤ (d : ℝ) * x ^ 2 := by nlinarith only [hq1, hx]
    have h2pie : 2 * Real.pi * Real.exp 1 ≤ 20 := by
      have hpe : Real.pi * Real.exp 1 ≤ 3.1416 * 2.7183 :=
        mul_le_mul Real.pi_lt_d4.le (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by positivity)
      linarith only [hpe]
    have hl1 : 0 ≤ Real.log ((d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      linarith only [hx2_ge20, h2pie]
    have hl2 : 0 ≤ Real.log ((d : ℝ) * x ^ 2) := Real.log_nonneg (by linarith only [hx2_ge20])
    have ht1 : 0 ≤ x ^ 2 / Real.pi * Real.log ((d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by positivity
    linarith only [ht1, hl2]
  calc (2 / δ) ^ 2 * nUpper (d) (x ^ 2) / (x ^ 2) ^ 3
      ≤ x * (3 * x ^ 2 * Real.sqrt x) / (x ^ 2) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul hU2_le hn_le hn_nn hx0.le) (by positivity)
    _ = 3 * Real.sqrt x / x ^ 3 := by field_simp [hx0.ne']
    _ ≤ 3 * x / x ^ 3 := div_le_div_of_nonneg_right (by linarith only [hsx_le_x]) (by positivity)
    _ = 3 / x ^ 2 := by field_simp [hx0.ne']
    _ ≤ 3 / (340000 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hx])
    _ ≤ 0.002 := by norm_num

def priceTotal (d : ℕ) (U : ℝ) := max 0 (price12 d U + zeroSumPart3 d U + 0.002)

set_option maxHeartbeats 6500000 in
lemma g018_price_primitiveCharacter_smooth_bound (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hd : 3 ≤ d) (hdq : q ∣ d)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ_hi : δ ≤ 1 / 18)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (priceTotal d (2 / δ)) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ18 : δ ≤ 1 / 18 := hδ_hi
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hsx_ge, hδ18]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖

  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 16 →
      w0 ρ ≤ (1 + δ ^ 2 / 8)*((analyticOrderNatAt χq.LFunction ρ : ℝ) / ‖ρ‖) := by
    intro ρ hρ _
    have hm := (mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).1
    have hmk : ‖mellinKernel δ ρ‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm,sq_nonneg δ]
    dsimp [w0]
    rw [← mul_div_assoc, mul_comm _ (analyticOrderNatAt χq.LFunction ρ : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmk (Nat.cast_nonneg _)) (norm_nonneg _)
  have hw2 : ∀ ρ ∈ Z, 16 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm0 := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hm : ‖mellinKernel δ ρ‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm0,sq_nonneg δ]
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 8) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 8) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring

  have hzsum := zero_sum_from_poisson hGRH hd hdq hq2 (hqm.trans hqm_le_d)
    χq hχq (U:=U) (T:=T) (Cm:=1+δ^2/8) (Ct:=1+δ^2/8) (by linarith only [hU36])
    hUT (by positivity) le_rfl Z hZ_mem w0 hw1 hw2 hw3
  have hztail := price_zero_tail (by omega : 1 ≤ d) le_rfl hx hd_lt hδ0 hδ_lo
  have hzs_ub : ∑ ρ ∈ Z, w0 ρ ≤ (1 + δ ^ 2 / 8)*priceTotal d U := by
    apply hzsum.trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_max_right _ _)
    rw [← add_assoc]
    exact add_le_add le_rfl hztail
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (priceTotal d (2 / δ)) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ

      _ ≤ Real.sqrt y * ((1+δ^2/8)*priceTotal d U) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc]
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            (priceTotal d (2 / δ)) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

set_option maxHeartbeats 6500000 in
lemma g018_price_nonprincipal_smooth_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ_hi : δ ≤ 1 / 18)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (priceTotal d (2 / δ)) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ18 : δ ≤ 1 / 18 := hδ_hi
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := g018_price_primitiveCharacter_smooth_bound hGRH hq2 hd (DirichletCharacter.conductor_dvd_level χ) hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ_hi hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri, h1, hprim]

set_option maxHeartbeats 6500000 in
lemma g018_price_part2_orth_sum_bound (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    {width : ℝ} (hw : 2 ≤ width) (hw' : width / Real.sqrt x ≤ 1 / 18) {y : ℝ}
    (_hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp ((width / Real.sqrt x) / 2))
    (hyl : x * Real.exp (-(width / Real.sqrt x)) ≤ y)
    (hyh : y ≤ x * Real.exp (width / Real.sqrt x)) :
    let c : ℝ := width
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := priceTotal d (2 / δ)
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
    let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
    |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
  have : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ S_ap S_princ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hc2 : 2 ≤ c := hw
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 1 / 18 := hw'
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  rw [hdiff_eq]
  calc |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re|
      ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1))
          (fun χ => χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
        rw [norm_mul]
        have h1 : ‖χ (a : ZMod d)⁻¹‖ *
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
        exact h1.trans (g018_price_nonprincipal_smooth_bound hGRH hd χ hχ1 hx hd_lt hδ_lo hδ_hi hyl hyh)
    _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcards]

set_option maxHeartbeats 6500000 in
lemma g018_price_part2_norm_error_lo (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    {width : ℝ} (hw : 2 ≤ width) (hw' : width / Real.sqrt x ≤ 1 / 18) :
    let c : ℝ := width
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := priceTotal d (2 / δ)
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a := by
  have : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ err_lo
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hc2 : 2 ≤ c := hw
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 1 / 18 := hw'
  have hδ18 : δ ≤ 1 / 18 := hδ_hi
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  have hx_ge100 : (300000 : ℝ) ≤ x * Real.exp (-2 * δ) := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    nlinarith only [h1, hδ0, hδ18, hx]
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]; exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq, mul_div_cancel_left₀ _ hsx_pos.ne']
    exact Real.exp_le_exp.mpr (by linarith only [hδ0])
  have ho_raw := g018_price_part2_orth_sum_bound hGRH hd ha hx hd_lt hw hw' hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).1
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    linarith only [this, hx_ge100]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega)) (Real.log_nonneg (by linarith only [hx]))
  have hp123_pos : 0 ≤ (1 + δ ^ 2 / 8) * p123 := by

    have hp_nn : 0 ≤ p123 := le_max_left _ _
    exact mul_nonneg (by positivity) hp_nn
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hp123_pos
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hcombine : x - φ * psiAP x d a ≤ Real.sqrt x * (φ * err_lo) := by
    have hsw' : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) ≤ psiAP x d a := by
      simpa only [← hy_def] using hsw_lo
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
    have h1 : φ * psiAP x d a ≥ x - Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (Real.log (d : ℝ) / Real.log 2) * Real.log x - Real.sqrt x * c -
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      by linarith only [hmul_phi, ho, hprinc, hmain_lo, hx_sub_y, hcard_le, hnonp_mul]
    have halg : Real.sqrt x * (φ * err_lo) =
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        (Real.log (d : ℝ) / Real.log 2) * Real.log x + Real.sqrt x * c := by
      dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
    linarith only [h1, halg]
  rw [sub_le_iff_le_add]
  have hdiv : x / φ ≤ psiAP x d a + Real.sqrt x * err_lo := by
    refine (div_le_iff₀ hφpos).mpr ?_
    calc x = (x - φ * psiAP x d a) + φ * psiAP x d a := by ring
      _ ≤ Real.sqrt x * (φ * err_lo) + φ * psiAP x d a := add_le_add hcombine le_rfl
      _ = (psiAP x d a + Real.sqrt x * err_lo) * φ := by ring
  linarith only [hdiv]

set_option maxHeartbeats 6500000 in
lemma g018_price_part2_norm_error_hi (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    {width : ℝ} (hw : 2 ≤ width) (hw' : width / Real.sqrt x ≤ 1 / 18) :
    let c : ℝ := width
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := priceTotal d (2 / δ)
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  have : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ err_hi
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hc2 : 2 ≤ c := hw
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 1 / 18 := hw'
  have hδ18 : δ ≤ 1 / 18 := hδ_hi
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq]; field_simp [hsx_pos.ne']; exact le_rfl
  have ho_raw := g018_price_part2_orth_sum_bound hGRH hd ha hx hd_lt hw hw' hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ) := by
    simpa only [← hy_def] using hsw_hi
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 =
        Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 := by rw [hsy_sq]
    rw [hmul_sy] at ho
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hprinc, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

set_option maxHeartbeats 6500000 in
lemma g018_price_part2_norm_error_bound (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    {width : ℝ} (hw : 2 ≤ width) (hw' : width / Real.sqrt x ≤ 1 / 18) :
    let c : ℝ := width
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := priceTotal d (2 / δ)
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a ∧ psiAP x d a ≤ x / φ + Real.sqrt x * err_hi :=
  ⟨g018_price_part2_norm_error_lo hGRH hd ha hx hd_lt hw hw', g018_price_part2_norm_error_hi hGRH hd ha hx hd_lt hw hw'⟩

end Conjectures.Goldbach.GmUnsmoothPsiApAux
end
