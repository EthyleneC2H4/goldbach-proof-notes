import DensityTransfer
import PanEndpoint

/-!
Mean square for an elementary Goldbach main term with the Euler product at n.
Analytic input from GrhGoldbachExceptionDensity by the Goldbach desk contributors.
Based on its circle method estimate, Apache-2.0, at
CGandGameEngineLearner/goldbach-proofs, c894b6d00cc7340f8403eb184fb236e62ccf7934.
Developed by OpenAI GPT-6 and Codex.
-/
namespace G018Mean
open Finset Filter GoldbachDensity AddCircle GoldbachDensityCircle GoldbachDensityTransfer
open Goldbach.SingleN MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P Q n X : ℕ} {ε : ℝ}
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def finiteS (n P : ℕ) := ∏ p ∈ primesThrough P, (1+localTerm n p)

/-- Extending the set of primes in a denominator truncation does not
change it, since any prime in a retained denominator is at most Q. -/
lemma extend_truncation (n : ℕ) (hle : Q ≤ P) :
    truncatedSingular n Q = ∑ s ∈ (primesThrough P).powerset,
      if modulusOf s ≤ Q then localProduct n s else 0 := by
  unfold truncatedSingular
  apply sum_subset
  · intro s hs
    refine mem_powerset.mpr (Subset.trans (mem_powerset.mp hs) ?_)
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le (by omega)),hp'⟩
  · intro s hs hs'
    refine ite_eq_right ?_
    intro hl
    have H := mem_powerset.mp hs
    have hpos : 0 < modulusOf s :=
      Finset.prod_pos (fun p hp => (mem_filter.mp (H hp)).2.pos)
    apply hs'
    refine mem_powerset.mpr ?_
    intro p hp
    have hd : p ∣ modulusOf s := dvd_prod_of_mem (fun x => x) hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hd).trans hl)),
      (mem_filter.mp (H hp)).2⟩

/-- The truncation height is independent of the Euler product endpoint.
Adapted from GoldbachDensity.truncated_singular_error. -/
theorem finite_bound (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q P : ℕ), 0 < n → 0 < Q → Q ≤ P →
      |finiteS n P - truncatedSingular n Q| ≤ C*(n:ℝ)^ε/Real.sqrt Q := by
  obtain ⟨C,hC,hbound⟩ := weighted_euler_bound he
  refine ⟨C,hC,?_⟩
  intro n Q P hn hq hle
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  rw [finiteS, Finset.prod_one_add, extend_truncation n hle, ← Finset.sum_sub_distrib]
  apply (le_div_iff₀' hs).2
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hs.le)
  rw [Finset.mul_sum]
  apply le_trans _ ((weighted_singular_sum n P).le.trans (hbound n P hn))
  apply Finset.sum_le_sum
  intro s _
  change Real.sqrt Q * |localProduct n s - (if modulusOf s ≤ Q then localProduct n s else 0)| ≤ _
  split_ifs with h
  · simp only [sub_self,abs_zero,mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp h).le))
      (abs_nonneg _)

/-- At all positive n the limit exists. No absolute convergence assumption
is needed in this argument. -/
def singular (n : ℕ) := limUnder atTop (finiteS n)

theorem euler_limit (hn : 0 < n) : Tendsto (finiteS n) atTop (𝓝 (singular n)) := by
  obtain ⟨C,hC,h⟩ := finite_bound (by norm_num : (0:ℝ)<1)
  have hp : Tendsto (fun q : ℕ => C*(n:ℝ)^(1:ℝ)/Real.sqrt q) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  have hs : CauchySeq (finiteS n) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨q,hq,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (hp.eventually (gt_mem_nhds (show 0 < η/2 by positivity)))).exists
    refine ⟨q,?_⟩
    intro a ha b hb
    have hu : C*(n:ℝ)^(1:ℝ)/Real.sqrt q < η/2 := hsmall
    refine lt_of_le_of_lt (dist_triangle_right (finiteS n a) (finiteS n b)
      (truncatedSingular n q)) ?_
    rw [Real.dist_eq,Real.dist_eq]
    linarith only [h n q a hn hq ha,h n q b hn hq hb,hu]
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hs
  rw [singular,hl.limUnder_eq]
  exact hl

theorem singular_bound (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q : ℕ), 0 < n → 0 < Q →
      |singular n - truncatedSingular n Q| ≤ C*(n:ℝ)^ε/Real.sqrt Q := by
  obtain ⟨C,hC,h⟩ := finite_bound he
  refine ⟨C,hC,?_⟩
  intro n Q hn hQ
  apply le_of_tendsto ((euler_limit hn).sub_const (truncatedSingular n Q)).abs
  filter_upwards [eventually_ge_atTop Q] with P hP using h n Q P hn hQ hP

lemma singular_ge_one (hn : 0 < n) (he : Even n) : 1 ≤ singular n := by
  apply ge_of_tendsto (euler_limit hn)
  filter_upwards [eventually_ge_atTop 2] with P hP
  apply le_trans _ (singular_product_lower he P hP)
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  apply (le_div_iff₀ (by linarith : 0 < (P:ℝ) - 1)).mpr
  linarith

/-- The major denominators can reach a fixed multiple of the square root.
This improves the pointwise error replacing their coefficient by the full
Euler product. Compare GoldbachDensity.exists_arc_cutoffs. -/
theorem cutoffs {x : ℝ} (hx : 256 ≤ x) :
    ∃ M Q : ℕ, 0 < Q ∧ Q ≤ M ∧ (M:ℝ) ≤ Real.sqrt x ∧
      2*(Q:ℝ)*Q < x ∧ 1/((M:ℝ)+1) ≤ 2/Real.sqrt x ∧ (Q:ℝ)/x ≤ 2/Real.sqrt x ∧
      Real.sqrt x ≤ 4*Q ∧ x/(Q:ℝ) ≤ x^(3/4:ℝ) := by
  have hx' : 0<x := by linarith
  let s := Real.sqrt x
  let M := ⌊s⌋₊
  let Q := ⌊s/2⌋₊
  have hs : s^2=x := Real.sq_sqrt hx'.le
  have hs₀ : 0<s := Real.sqrt_pos.mpr hx'
  have hs₁ : 16 ≤ s := by nlinarith only [hs,hx,hs₀]
  have hu : (Q:ℝ) ≤ s/2 := Nat.floor_le (by positivity)
  have hl : s/2 < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have hQ : s ≤ 4*(Q:ℝ) := by linarith
  have hp : 0 < Q := Nat.cast_pos.mp (show 0 < (Q:ℝ) by linarith)
  have hm : Q ≤ M := Nat.le_floor (hu.trans (by linarith))
  have hb : (Q:ℝ)^2 ≤ (s/2)^2 := pow_le_pow_left₀ (by positivity) hu 2
  have hc : Real.sqrt s ≤ (Q:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have hq2 := pow_le_pow_left₀ (by positivity : 0 ≤ s/4) (by linarith : s/4 ≤ (Q:ℝ)) 2
    exact ⟨by positivity,by nlinarith [sq_nonneg (s-8)]⟩
  have ha : Real.sqrt s = x^(1/4:ℝ) := by
    dsimp [s]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx'.le];norm_num
  have htPow : x/Real.sqrt s = x^(3/4:ℝ) := by
    rw [ha,show (3/4:ℝ) = 1-1/4 by norm_num,Real.rpow_sub hx',Real.rpow_one]
  refine ⟨M,Q,hp,hm,Nat.floor_le hs₀.le,?_,?_,?_,hQ,?_⟩
  · nlinarith only [hb,hs,hx']
  · have hl' : s < (M:ℝ)+1 := Nat.lt_floor_add_one _
    exact (div_le_div_iff₀ (by positivity) hs₀).mpr (by linarith only [hl',hs₀])
  · apply (div_le_div_iff₀ hx' hs₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hu hs₀.le,hs,hx']
  · rw [← htPow];exact div_le_div_of_nonneg_left hx'.le (Real.sqrt_pos.mpr hs₀) hc

/-- Mean square of the Fourier model with denominators comparable to √X.
The analytic inequalities come from GoldbachDensity.count_from_arc_estimates,
with the denominator choice and conclusion changed here. -/
theorem circle_model (hgrh : G018Pan.Line) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ,
      0 < Q ∧ Real.sqrt X ≤ 4*Q ∧
      ∑ n ∈ range (X+1),
        ‖((Real.exp (-(n:ℝ)/X)*rN n:ℝ):ℂ) - majorArcCoefficient X Q n‖^2
        ≤ A*(X:ℝ)^(5/2+ε) := by
  classical
  have hη : 0 < ε/3 := by positivity
  have hloc := rational_arc_error hgrh hη
  have henergy := combined_arc_energy hη
  obtain ⟨L,hL,Hloc⟩ := hloc
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := henergy
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D

  refine ⟨A,by unfold A;positivity,?_⟩
  filter_upwards [eventually_ge_atTop 256] with X hX
  have h256 : (256:ℝ)≤X := by exact_mod_cast hX
  have h1 : (1:ℝ)≤X := by linarith
  have hp : 0<(X:ℝ) := by linarith
  obtain ⟨M,Q,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ := cutoffs h256
  have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  refine ⟨Q,hQ,hpow,?_⟩
  have hm (n : ℕ) : majorArcCoefficient X Q n = m X Q n :=
    (arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)).symm
  simp only [hm,G018Density.match_sum]
  let S := (X:ℝ)^(3/4+ε/3)
  have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
    hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
    (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
    (A:=L*S)
    (fun i hi b hb => by
      obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
      exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
      exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
  have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
    (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
  have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
    (Filter.Eventually.of_forall hsup)
  have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
      ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
  simp only [hco] at hcoeff
  apply hcoeff.trans
  calc
    _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
      (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
    _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
    _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring

lemma root_cutoff {X Q : ℕ} (hx : 0 < (X:ℝ)) (hq : 0 < Q)
    (hQ : Real.sqrt X ≤ 4*Q) (ε : ℝ) :
    (X:ℝ)*(X:ℝ)^ε/Real.sqrt Q ≤ 2*(X:ℝ)^(3/4+ε) := by
  have hu := Real.sqrt_le_sqrt hQ
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at hu
  have hi : (X:ℝ)^(1/4:ℝ) ≤ 2*Real.sqrt Q := by
    rwa [Real.sqrt_eq_rpow (X:ℝ),Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,
      show (1/2:ℝ)*(1/2)=1/4 by norm_num] at hu
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt Q)).mpr
  have hh := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ (X:ℝ)^(3/4+ε))
  rw [← Real.rpow_add hx, show (3/4+ε)+(1/4:ℝ)=1+ε by ring,
    Real.rpow_add hx,Real.rpow_one] at hh
  linarith

def wt (X n : ℕ) := Real.exp (-(n:ℝ)/X)

lemma wt_bounds (hnx : n ≤ X) (hx : 0 < X) :
    Real.exp (-1) ≤ wt X n ∧ wt X n ≤ 1 := by
  refine ⟨Real.exp_le_exp.mpr ?_,Real.exp_le_one_iff.mpr ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < (X:ℝ))).mpr
    linarith only [(Nat.cast_le.mpr hnx : (n:ℝ) ≤ X)]
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

def mainTerm (n : ℕ) := singular n * (n:ℝ)

theorem model_approx (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (X Q n : ℕ), 0 < n → n ≤ X → 0 < Q →
      Real.sqrt X ≤ 4*Q →
      ‖majorArcCoefficient X Q n - ((wt X n * mainTerm n:ℝ):ℂ)‖ ≤ B*(X:ℝ)^(3/4+ε) := by
  obtain ⟨A,hA,h⟩ := majorArcCoefficient_error he
  obtain ⟨C,hC,hs⟩ := singular_bound he
  refine ⟨(2*A+C)*2,by positivity,?_⟩
  intro X Q n hn hnx hq hQ
  have hnx' : (n:ℝ) ≤ X := Nat.cast_le.mpr hnx
  have hx : 0 < (X:ℝ) := lt_of_lt_of_le (by positivity) hnx'
  have hu : (n:ℝ)^ε ≤ (X:ℝ)^ε := Real.rpow_le_rpow (by positivity) hnx' he.le
  let W := wt X n
  let T := ((truncatedSingular n Q * (n * W) : ℝ):ℂ)
  have hw : 0 ≤ W := (Real.exp_pos _).le
  have hw' : W ≤ 1 := (wt_bounds hnx (by omega)).2
  have hd : ‖T - ((W * mainTerm n:ℝ):ℂ)‖ ≤ (C*(X:ℝ)^ε/Real.sqrt Q)*X := by
    dsimp only [T,mainTerm]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      show truncatedSingular n Q * (n * W) - W * (singular n*n) =
        (truncatedSingular n Q - singular n) * (n*W) by ring,
      abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hw), abs_sub_comm]
    exact mul_le_mul ((hs n Q hn hq).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hC.le) (Real.sqrt_nonneg _)))
      ((mul_le_of_le_one_right (by positivity) hw').trans hnx') (by positivity) (by positivity)
  have ha : ‖majorArcCoefficient X Q n - T‖ ≤ 2*X/Real.sqrt Q * (A*(X:ℝ)^ε) :=
    (h hx hq hn).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu hA.le) (by positivity))
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub (majorArcCoefficient X Q n) T
    ((W*mainTerm n:ℝ):ℂ)) ?_
  refine (add_le_add ha hd).trans ?_
  have hr := mul_le_mul_of_nonneg_left (root_cutoff hx hq hQ ε)
    (by positivity : 0 ≤ 2*A+C)
  convert hr using 1 <;> ring

def err (n : ℕ) := rN n - mainTerm n

lemma transfer_one (h : n ≤ X) (hx : 0 < X) (z : ℂ) {t : ℝ}
    (he : ‖z - ((wt X n * mainTerm n:ℝ):ℂ)‖ ≤ t) :
    (Real.exp (-1))^2 * (err n)^2 ≤
    2*‖((wt X n*rN n:ℝ):ℂ) - z‖^2 + 2*t^2 := by
  let a := ((wt X n*rN n:ℝ):ℂ)
  let b := ((wt X n*mainTerm n:ℝ):ℂ)
  have hu : ‖a-b‖ = wt X n * |err n| := by
    dsimp only [a,b,err]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,
      abs_of_pos (show 0 < wt X n from Real.exp_pos _)]
  have hv := (norm_sub_le_norm_sub_add_norm_sub a z b).trans (add_le_add le_rfl he)
  rw [hu] at hv
  have hh := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right (wt_bounds h hx).1 (abs_nonneg _)).trans hv) 2
  rw [mul_pow,sq_abs] at hh
  exact hh.trans (by dsimp only [a];nlinarith only [sq_nonneg (‖a-z‖-t)])

theorem main_mean_eventually (hgrh : G018Pan.Line) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Icc 1 X, err n ^ 2) ≤ C*(X:ℝ)^(5/2+ε) := by
  obtain ⟨A,hA,hmean⟩ := circle_model hgrh he
  obtain ⟨B,hB,hm⟩ := model_approx (show 0 < ε/2 by positivity)
  refine ⟨(2*A+2*B^2)/(Real.exp (-1))^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hmean] with X hx hX
  obtain ⟨Q,hQ,hq,h⟩ := hX
  have hxp : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  let t := B*(X:ℝ)^(3/4+ε/2)
  let d (n : ℕ) := ‖((wt X n*rN n:ℝ):ℂ) - majorArcCoefficient X Q n‖^2
  have hd : ∑ n ∈ Icc 1 X, d n ≤ A*(X:ℝ)^(5/2+ε) := by
    refine le_trans ?_ h
    change ∑ n ∈ Icc 1 X, d n ≤ ∑ n ∈ range (X+1), d n
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    · intro n _ _;exact sq_nonneg _
  have ht : X*t^2 = B^2*(X:ℝ)^(5/2+ε) := by
    dsimp [t]
    rw [mul_pow,← Real.rpow_mul_natCast hxp.le]
    rw [mul_left_comm,mul_comm (X:ℝ),← Real.rpow_add_one hxp.ne']
    push_cast
    ring_nf
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < (Real.exp (-1))^2),mul_sum]
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (2 * d n+2*t^2) := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
      exact transfer_one h₂ hx _ (hm X Q n h₁ h₂ hQ hq)
    _ = 2*(∑ n ∈ Icc 1 X, d n) + 2*(X*t^2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel];ring
    _ ≤ _ := by rw [ht];linarith

theorem mean_bound (hgrh : G018Pan.Line) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Icc 1 X, err n ^ 2) ≤ C*(X:ℝ)^(5/2+ε) := by
  obtain ⟨A,hA,hmean⟩ := main_mean_eventually hgrh he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmean
  let C := ∑ n ∈ Icc 1 N, err n ^ 2
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨A+C,by positivity,?_⟩
  intro X hx
  rcases le_total N X with h|h
  · exact (hN X h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc)
      (by positivity))
  · have ht : (∑ n ∈ Icc 1 X, err n ^ 2) ≤ C := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc (le_refl _) h
      · intro _ _ _;exact sq_nonneg _
    exact (ht.trans (le_add_of_nonneg_left hA.le)).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow (by exact_mod_cast hx) (by positivity)))


def primeSum (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), G018Sharp.wt p * G018Sharp.wt (n-p)

lemma prime_eq (n : ℕ) : primeSum n = rN n - G018Sharp.loss n := by
  rw [G018Density.match_sum]
  unfold G018Sharp.loss mangoldtConvolution primeSum
  ring

lemma loss_estimate (hn : n ≤ X) : G018Sharp.loss n ≤ 12*(X:ℝ)^(3/4:ℝ) := by
  have nr := Nat.cast_nonneg (α:=ℝ) n
  have hlo := Real.log_le_rpow_div nr (by norm_num : (0:ℝ)<1/4)
  have hi := Real.rpow_le_rpow nr (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 3/4)
  apply (G018Sharp.one_log n).2.trans
  rw [Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left hlo (by positivity)).trans ?_
  have h : (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/4:ℝ) = (n:ℝ)^(3/4:ℝ) := by
    rw [← Real.rpow_add_of_nonneg nr (by norm_num) (by norm_num)]
    norm_num
  linarith only [h,hi,Real.rpow_nonneg nr (3/4:ℝ)]

theorem prime_mean (hgrh : G018Pan.Line) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Icc 1 X, (primeSum n - mainTerm n)^2) ≤ C*(X:ℝ)^(5/2+ε) := by
  obtain ⟨A,hA,hmean⟩ := mean_bound hgrh he
  refine ⟨2*A+288,by positivity,?_⟩
  intro X hx
  have hxp : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  let t := 12*(X:ℝ)^(3/4:ℝ)
  have ht : X*t^2 ≤ 144*(X:ℝ)^(5/2+ε) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hx) (show (5/2:ℝ) ≤ 5/2+ε by linarith)) (by norm_num))
    dsimp [t]
    rw [mul_pow,← Real.rpow_mul_natCast hxp.le, mul_left_comm,mul_comm (X:ℝ),
      ← Real.rpow_add_one hxp.ne']
    push_cast
    apply le_of_eq
    ring_nf
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (2*err n^2+2*t^2) := by
      apply sum_le_sum
      intro n hn
      have ha : (G018Sharp.loss n)^2 ≤ t^2 := pow_le_pow_left₀
        (G018Sharp.one_log n).1 (loss_estimate (mem_Icc.mp hn).2) _
      rw [prime_eq]
      unfold err
      nlinarith only [ha,sq_nonneg (rN n - mainTerm n + G018Sharp.loss n)]
    _ = 2*(∑ n ∈ Icc 1 X, err n^2)+2*(X*t^2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];ring
    _ ≤ _ := by linarith only [ht,hmean X hx]

end
end G018Mean
#print axioms G018Mean.extend_truncation
#print axioms G018Mean.finite_bound
#print axioms G018Mean.euler_limit
#print axioms G018Mean.singular_bound
#print axioms G018Mean.singular_ge_one
#print axioms G018Mean.cutoffs
#print axioms G018Mean.circle_model
#print axioms G018Mean.model_approx
#print axioms G018Mean.mean_bound
#print axioms G018Mean.prime_eq
#print axioms G018Mean.prime_mean
