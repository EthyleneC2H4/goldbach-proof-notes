import BklnwTableReduction

/-!
# Retaining the phases of a finite set of Riemann zeros

Based on the explicit formulas and weighted zero estimates in the accepted
RhSchoenfeldPsi, adapted from Andrew V. Sutherland. We retain the signs of a
finite set of zeros and use the triangle inequality only for the remainder.
We use one copy per zero, with no completeness or simplicity hypothesis.
OpenAI GPT-6 and Codex.
-/
namespace G018Phase
noncomputable section
open SchoenfeldRH Complex ArithmeticFunction Finset
open SchoenfeldRH.Explicit

abbrev Z := {z : ℂ // riemannXi z = 0}
def cost (l g : ℝ) : ℝ := 1/|g| - 1/g^2 - 2/(l-1)
def harmonic (t g : ℝ) : ℝ := Real.sin (t*g)/g

def Gain (l t D : ℝ) : Prop :=
  ∃ s : Finset Z, (∀ z ∈ s, (z:ℂ).im ≠ 0) ∧
    D ≤ (∑ z ∈ s, cost l (z:ℂ).im) - |∑ z ∈ s, harmonic t (z:ℂ).im|

theorem mult_pos (z : Z) : 1 ≤ (analyticOrderNatAt riemannXi z : ℝ) := by
  have ha : AnalyticOnNhd ℂ riemannXi Set.univ :=
    fun x _ => differentiable_riemannXi.analyticAt x
  have hb : analyticOrderAt riemannXi z ≠ ⊤ := by
    intro e
    have he : riemannXi = (fun _ => 0) :=
      ha.eq_of_eventuallyEq analyticOnNhd_const (analyticOrderAt_eq_top.mp e)
    have h := congrFun he 0
    rw [riemannXi_zero] at h
    norm_num at h
  exact_mod_cast ENat.toNat_pos ((ha z (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr z.2) hb

lemma orient (s : ℝ) (hs : |s| ≤ 1) (z : ℂ) : s*z.re ≤ ‖z‖ := by
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
      (by rw [one_mul]; exact abs_re_le_norm _))

def rate (B : ℝ) (z : Z) := ‖(z:ℂ)‖ * ‖((B:ℂ)+1/2)-(z:ℂ)‖

theorem signed_series (hRH : RiemannHypothesis) {B : ℝ} (hB : 0 < B)
    (C l t D y s : ℝ) (hy : 0 ≤ y) (hs : |s| ≤ 1)
    (gain : Gain l t D) (f : Z → ℂ)
    (hf : ∀ z : Z, ‖f z‖ ≤ C / rate B z)
    (hsgn : ∀ z : Z, (z:ℂ).im ≠ 0 →
       y*(cost l (z:ℂ).im - s*harmonic t (z:ℂ).im) ≤ C/rate B z - s*(f z).re) :
    s * (∑' z : Z, (analyticOrderNatAt riemannXi z : ℂ) * f z).re ≤
      C * zeroSumW B - y*D := by
  let m (z : Z) := analyticOrderNatAt riemannXi z
  let r (z : Z) := C * ((m z:ℝ) / rate B z)
  let F (z : Z) := (m z : ℂ) * f z
  have hr : Summable r := (summable_zeroSumW hRH B hB).mul_left C
  have h0 (z : Z) : 0 ≤ C/rate B z - s*(f z).re :=
    sub_nonneg.mpr ((orient s hs _).trans (hf z))
  have hF (z : Z) : ‖F z‖ ≤ r z := by
    rw [show F z = (m z : ℂ) * f z from rfl,norm_mul,norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hf z) (by positivity : (0:ℝ) ≤ m z)).trans_eq
      (by unfold r;ring)
  have hsum : Summable F := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hr)
  have hsre : Summable fun z => (F z).re := by
    simpa only [reCLM_apply] using (Complex.reCLM.hasSum hsum.hasSum).summable
  have hge (z : Z) : C/rate B z - s*(f z).re ≤ r z - s*(F z).re := by
    have hmul := le_mul_of_one_le_left (h0 z) (mult_pos z)
    exact hmul.trans_eq (by
      unfold r F
      rw [mul_re,natCast_re,natCast_im]
      unfold m
      ring)
  obtain ⟨T,hT,hD⟩ := gain
  have hD' : D ≤ ∑ z ∈ T, (cost l (z:ℂ).im - s*harmonic t (z:ℂ).im) := by
    rw [sum_sub_distrib,← mul_sum]
    refine hD.trans (sub_le_sub_left ((le_abs_self _).trans ?_) _)
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs
      (abs_nonneg (∑ z ∈ T, harmonic t (z:ℂ).im))
  have htot := (hr.sub (hsre.mul_left s)).sum_le_tsum T
    (fun z _ => (h0 z).trans (hge z))
  have htr : ∑' z, r z = C * zeroSumW B := by unfold r; rw [tsum_mul_left];rfl
  rw [hr.tsum_sub (hsre.mul_left s),htr,tsum_mul_left,← Complex.re_tsum hsum] at htot
  change s*(∑' z,F z).re ≤ _
  suffices y*D ≤ C*zeroSumW B - s*(∑' z,F z).re by linarith only [this]
  apply le_trans (mul_le_mul_of_nonneg_left hD' hy)
  rw [mul_sum]
  exact (sum_le_sum (fun z hz => (hsgn z (hT z hz)).trans (hge z))).trans htot

def wave (x : ℝ) (z : ℂ) := (x:ℂ)^z
def ideal (x : ℝ) (z : ℂ) := wave x z / ((z.im:ℂ)*I)
def leading (x l : ℝ) (z w : ℂ) := (l:ℂ) * wave x z / (z*w)
def loss (l g : ℝ) := 1/(l-1) + (1/2)/g^2

lemma wave_norm {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 1/2) :
    ‖wave x z‖ = Real.sqrt x := by
  rw [wave, norm_cpow_eq_rpow_re_of_pos hx, hz, Real.sqrt_eq_rpow]

lemma ideal_re {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 1/2) :
    (ideal x z).re = Real.sqrt x * harmonic (Real.log x) z.im := by
  have hw : (wave x z).im = Real.sqrt x * Real.sin (Real.log x * z.im) := by
    rw [wave,cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),← ofReal_log hx.le,
      exp_im,re_ofReal_mul,im_ofReal_mul,hz,Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hx]
  rw [ideal, mul_comm (z.im:ℂ), ← div_div, div_I, div_ofReal_re, neg_re, mul_I_re,
    neg_neg,hw,harmonic,mul_div_assoc]

lemma ideal_norm {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 1/2) :
    ‖ideal x z‖ = Real.sqrt x / |z.im| := by
  rw [ideal,norm_div,wave_norm hx hz,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]

lemma leading_norm {x l : ℝ} (hx : 0 < x) (hl : 2 < l)
    {z w : ℂ} (hz : z.re = 1/2) :
    ‖leading x l z w‖ = l*Real.sqrt x/(‖z‖*‖w‖) := by
  rw [leading,norm_div,norm_mul,wave_norm hx hz,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith : 0 < l)]

lemma leading_close {x l : ℝ} (hx : 0 < x) (hl : 2 < l)
    {z w : ℂ} (hz : z.re = 1/2) (hg : z.im ≠ 0)
    (hw : l - 1 ≤ ‖w‖) (he : ‖(l:ℂ)-w‖ = ‖z‖) :
    ‖leading x l z w - ideal x z‖ ≤ Real.sqrt x * loss l z.im := by
  have hp := abs_pos.mpr hg
  have hm := Complex.abs_im_le_norm z
  have hz0 := hp.trans_le hm
  have h1 : 0 < l - 1 := by linarith
  have hw0 := h1.trans_le hw
  have zne := norm_pos_iff.mp hz0
  have wne := norm_pos_iff.mp hw0
  have gne : (z.im:ℂ) ≠ 0 := by exact_mod_cast hg
  have h₁ : ‖leading x l z w - wave x z / z‖ ≤ Real.sqrt x / (l-1) := by
    have eq : leading x l z w - wave x z / z = ((l:ℂ)-w)*wave x z/(z*w) := by
      unfold leading
      field_simp
    rw [eq,norm_div,norm_mul,wave_norm hx hz,norm_mul,he,mul_div_mul_left _ _ hz0.ne']
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) h1 hw
  have h₂ : ‖wave x z / z - ideal x z‖ ≤ Real.sqrt x * ((1/2)/z.im^2) := by
    have e : (z.im:ℂ)*I-z = -(z.re:ℂ) := by
      linear_combination Complex.re_add_im z
    have eq : wave x z/z - ideal x z =
        wave x z * ((z.im:ℂ)*I-z) / (z*((z.im:ℂ)*I)) := by
      unfold ideal
      field_simp
    rw [eq,norm_div,norm_mul,wave_norm hx hz,e,norm_neg,norm_real,Real.norm_eq_abs,hz,
        abs_of_pos (by norm_num : (0:ℝ)<1/2),norm_mul,norm_mul,norm_real,Real.norm_eq_abs,
        norm_I,mul_one,← mul_div_assoc (Real.sqrt x) (1/2) (z.im^2)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right hm hp.le
  have htri := dist_triangle (leading x l z w) (wave x z/z) (ideal x z)
  simp only [dist_eq_norm] at htri
  apply htri.trans
  rw [loss,mul_add,mul_one_div]
  exact add_le_add h₁ h₂

theorem gain_term {x l s : ℝ} (hx : 0 < x) (hl : 2 < l) (hs : |s| ≤ 1)
    {z w : ℂ} (hz : z.re = 1/2) (hg : z.im ≠ 0)
    (hw : l - 1 ≤ ‖w‖) (he : ‖(l:ℂ)-w‖ = ‖z‖) :
    Real.sqrt x*(cost l z.im - s*harmonic (Real.log x) z.im) ≤
      l*Real.sqrt x/(‖z‖*‖w‖) - s*(leading x l z w).re := by
  have h := leading_close hx hl hz hg hw he
  have a := (orient s hs (leading x l z w - ideal x z)).trans h
  rw [sub_re,ideal_re hx hz] at a
  have b := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)).1
  rw [leading_norm hx hl hz,ideal_norm hx hz] at b
  unfold cost
  unfold loss at a b
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

lemma denom_minus {l : ℝ} {z : ℂ} (hz : z.re = 1/2) :
    l-1 ≤ ‖(l:ℂ)-z‖ ∧ ‖(l:ℂ)-((l:ℂ)-z)‖ = ‖z‖ := by
  have a := re_le_norm ((l:ℂ)-z)
  rw [sub_re, ofReal_re,hz] at a
  exact ⟨by linarith,by rw [sub_sub_cancel]⟩

lemma denom_plus {l : ℝ} {z : ℂ} (hz : z.re = 1/2) :
    l-1 ≤ ‖z+(l:ℂ)‖ ∧ ‖(l:ℂ)-(z+(l:ℂ))‖ = ‖z‖ := by
  have a := re_le_norm (z+(l:ℂ))
  rw [add_re,ofReal_re,hz] at a
  exact ⟨by linarith,by rw [show (l:ℂ)-(z+(l:ℂ)) = -z by ring,norm_neg]⟩

lemma rate_minus {l : ℝ} (z : Z) : rate (l-1/2) z = ‖(z:ℂ)‖*‖(l:ℂ)-(z:ℂ)‖ := by
  rw [rate,show ((l-1/2:ℝ):ℂ)+1/2 = (l:ℂ) by push_cast; ring]

lemma rate_plus {l : ℝ} (z : Z) (hz : (z:ℂ).re = 1/2) :
    rate (l+1/2) z = ‖(z:ℂ)‖*‖(z:ℂ)+(l:ℂ)‖ := by
  rw [rate]
  congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp [hz]
  ring

theorem low_side (hRH : RiemannHypothesis) {x l D : ℝ}
    (hx : 1 ≤ x) (hl : 2 < l) (hD : Gain l (Real.log x) D) :
    (∑' z : Z, (analyticOrderNatAt riemannXi z : ℂ) * pairE x l z).re ≤
    l*(Real.sqrt x+1)*zeroSumW (l+1/2) - Real.sqrt x*D := by
  have hp : 0 < x := by linarith
  let err (z : Z) := (l:ℂ) * (x:ℂ)^(-(l:ℂ)) / ((z:ℂ)*((z:ℂ)+l))
  have he (z : Z) : pairE x l z = leading x l z ((z:ℂ)+l) - err z := by
    unfold err
    rw [pairE,leading,wave,mul_sub,sub_div]
  have he' (z : Z) : ‖err z‖ ≤ l / rate (l+1/2) z := by
    have hz := riemannXi_zero_re_of_RH hRH z.2
    unfold err
    rw [norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < l),
      norm_cpow_eq_rpow_re_of_pos hp,neg_re,ofReal_re,norm_mul,rate_plus _ hz]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  rw [← one_mul (∑' z : Z, (analyticOrderNatAt riemannXi z : ℂ) * pairE x l z).re]
  refine signed_series hRH (by linarith : 0 < l+1/2) _ _ _ _ _ _
    (Real.sqrt_nonneg _) (by norm_num) hD (fun z => pairE x l z) ?_ ?_
  · intro z
    have hz := riemannXi_zero_re_of_RH hRH z.2
    rw [he]
    apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add le_rfl (he' z))
    rw [leading_norm hp hl hz,rate_plus z hz]
    exact le_of_eq (by ring)
  · intro z hg
    have hz := riemannXi_zero_re_of_RH hRH z.2
    obtain ⟨a,b⟩ := denom_plus (l:=l) hz
    have ht := gain_term hp hl (by norm_num : |(1:ℝ)| ≤ 1) hz hg a b
    have hr := (abs_le.mp ((abs_re_le_norm (err z)).trans (he' z))).1
    rw [rate_plus z hz] at hr
    rw [he,sub_re,rate_plus z hz,mul_add l (Real.sqrt x),mul_one,add_div]
    linarith only [ht,hr]

theorem high_side (hRH : RiemannHypothesis) {x l D : ℝ}
    (hx : 1 ≤ x) (hl : 2 < l) (hD : Gain l (Real.log x) D) :
    -(∑' z : Z, (analyticOrderNatAt riemannXi z : ℂ) *
     leading x l z ((l:ℂ)-(z:ℂ))).re ≤
    l*Real.sqrt x*zeroSumW (l-1/2) - Real.sqrt x*D := by
  have hp : 0 < x := by linarith
  rw [← neg_one_mul]
  refine signed_series hRH (by linarith : 0 < l-1/2) _ _ _ _ _ _
    (Real.sqrt_nonneg _) (by norm_num) hD (fun z => leading x l z ((l:ℂ)-(z:ℂ))) ?_ ?_
  · intro z
    rw [rate_minus,leading_norm hp hl (riemannXi_zero_re_of_RH hRH z.2)]
  · intro z hg
    have hz := riemannXi_zero_re_of_RH hRH z.2
    obtain ⟨a,b⟩ := denom_minus (l:=l) hz
    rw [rate_minus]
    exact gain_term hp hl (by norm_num) hz hg a b

/- The next two proofs adapt sub_psi_le_of_RH and psi_sub_le_of_RH from
Conjectures.Goldbach.RhSchoenfeldPsi (Sutherland, file 75, as distributed
by the Goldbach project at 9222c56ac1e8, Apache-2.0). In place of the full
triangle inequality we apply low_side and high_side. -/
theorem below (hRH : RiemannHypothesis) (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hlam : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2 * k) (D : ℝ) (hD : Gain lam (Real.log x) D) :
    x - Chebyshev.psi x ≤ x / (lam + 1) + (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2)) + 3 - Real.sqrt x * D := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have hne' : ∀ k : ℕ, trivZero k + (lam : ℂ) ≠ 0 := by
    intro k h
    apply hne (k + 1)
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    push_cast
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu x (by omega) lam (Or.inl (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam) with hS
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ
    with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x lam (trivZero k) with hTdef

  have h1 : pairE x lam 1 = ((lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam) : ℝ) : ℂ) := by
    have := pairE_ofReal hX0 lam 1
    rw [ofReal_one] at this
    rw [this, Real.rpow_one, one_mul]
  have hre : S = lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      - Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) - Z.re - T.re := by
    rw [h1, ← ofReal_mul, ← ofReal_sub] at hE
    have := congrArg re hE
    simpa only [sub_re, ofReal_re] using this

  have hT : T.re ≤ 0 := by
    rw [hTdef, Complex.re_tsum hTs]
    refine tsum_nonpos fun k => ?_
    rw [trivZero_eq_ofReal, pairE_ofReal hX0, ofReal_re]
    set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
    have hr : r < 0 := by rw [hr_def]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hrl : r + lam ≠ 0 := by
      intro h
      apply hne (k + 1)
      push_cast
      rw [hr_def] at h
      linarith
    have hq : 0 ≤ ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam) := by
      rcases lt_or_gt_of_ne hrl with h | h
      · exact div_nonneg_of_nonpos
          (sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
      · exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
    have e : lam * ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r * (r + lam))
        = (lam / r) * (((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam)) := by
      field_simp
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hl0 hr.le) hq

  have hZre : Z.re ≤ lam*(Real.sqrt x+1)*zeroSumW (lam+1/2) - Real.sqrt x*D :=
    low_side hRH hX hlam hD

  have hψ : S ≤ Chebyshev.psi x := by
    rw [hS, sum_Ioo_eq_sum_Ioc x (by omega), Chebyshev.psi, Nat.floor_natCast]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : 0 ≤ ((n : ℝ) / x) ^ lam := by positivity
    have h2 : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    nlinarith
  have hxl0 : 0 ≤ (x : ℝ) ^ (-lam) := by positivity
  have hxl1 : (x : ℝ) ^ (-lam) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hlog0 := log_two_pi_nonneg
  have hlog2 := log_two_pi_le_two
  have e1 : (x : ℝ) - lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      = x / (lam + 1) + lam / (1 + lam) * (x : ℝ) ^ (-lam) := by
    field_simp
    ring
  have e2 : lam / (1 + lam) * (x : ℝ) ^ (-lam) ≤ 1 := by
    have : lam / (1 + lam) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ lam / (1 + lam) := by positivity
    nlinarith
  have e3 : Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) ≤ 2 := by nlinarith
  have e4 : (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2))
      = lam * (Real.sqrt x + 1) * zeroSumW (lam + 1 / 2) := by ring
  linarith

theorem above (hRH : RiemannHypothesis) (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hlam : 2 < lam)
    (D : ℝ) (hD : Gain lam (Real.log x) D) :
    Chebyshev.psi x - x ≤ x / (lam - 1) + Real.sqrt x * (lam * zeroSumW (lam - 1 / 2)) + 3 - Real.sqrt x * D := by
  have hX2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hX : (1 : ℝ) ≤ x := by linarith
  have hX0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have hne' : ∀ k : ℕ, trivZero k + ((-lam : ℝ) : ℂ) ≠ 0 := by
    intro k h
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu x (by omega) (-lam) (Or.inr (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ (-lam)) with hS

  have hs : 1 < ((lam : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hξ : riemannXi (lam : ℂ) ≠ 0 := fun h => by linarith [(riemannXi_zero_re_mem h).2]
  have hPZ := (hasSum_hadamard_riemannXi hξ).summable.hasSum
  have hPT := (hasSum_trivZero (s := (lam : ℂ)) (by rw [ofReal_re]; linarith)).summable.hasSum
  have hL := neg_logDeriv_zeta_eq hs
  set a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) with ha
  have hLS : LSeries a lam = -(deriv riemannZeta lam / riemannZeta lam) := by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    change LSeries a lam = _ at h1
    rw [h1, neg_div]
  set XL : ℂ := (((x : ℝ) ^ lam : ℝ) : ℂ) with hXL
  set Q : ℂ → ℂ := fun w => lam * ((x : ℝ) : ℂ) ^ w / (w * (lam - w)) with hQdef
  have hQ : ∀ w : ℂ, w ≠ 0 → (lam : ℂ) - w ≠ 0 →
      pairE x (-lam) w + XL * (1 / (lam - w) + 1 / w) = Q w := by
    intro w hw0 hwl
    have e : ((x : ℝ) : ℂ) ^ (-(((-lam : ℝ)) : ℂ)) = XL := by
      rw [hXL, ofReal_cpow hX0.le, ofReal_neg, neg_neg]
    have hwl' : w + -(lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    have hwl'' : w - (lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    unfold pairE
    rw [e]
    simp only [hQdef, ofReal_neg]
    field_simp
    ring
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
    (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x (-lam) (trivZero k) with hTdef
  have hρre : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0}, (lam : ℂ) - (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re] at this
    linarith [(riemannXi_zero_re_mem ρ.2).2]
  have hkre : ∀ k : ℕ, (lam : ℂ) - trivZero k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, trivZero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hZQ : HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
      (Z + XL * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) := by
    have := hZs.hasSum.add (hPZ.mul_left XL)
    have key : (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        = fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ
          + XL * ((analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) :=
      funext fun ρ => by rw [← hQ ρ (riemannXi_zero_ne_zero ρ.2) (hρre ρ)]; ring
    rw [key]
    exact this
  have hTQ : HasSum (fun k : ℕ => Q (trivZero k))
      (T + XL * ∑' k : ℕ, (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k)) := by
    have := hTs.hasSum.add (hPT.mul_left XL)
    have key : (fun k : ℕ => Q (trivZero k))
        = fun k => pairE x (-lam) (trivZero k)
          + XL * (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k) :=
      funext fun k => (hQ _ (trivZero_ne_zero k) (hkre k)).symm
    rw [key]
    exact this
  have h1l : (lam : ℂ) - 1 ≠ 0 := fun h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, one_re] at this
    linarith
  have hmain : (S : ℂ) + XL * LSeries a lam
      = Q 1 - (Real.log (2 * Real.pi) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        - ∑' k : ℕ, Q (trivZero k) := by
    have e1 : ((1 - (x : ℝ) ^ (-(-lam)) : ℝ) : ℂ) = 1 - XL := by
      rw [hXL, neg_neg]; push_cast; ring
    rw [hZQ.tsum_eq, hTQ.tsum_eq, ← hQ 1 one_ne_zero h1l, hE, e1, hLS, hL]
    ring

  set ZQ : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ with hZQdef
  set TQ : ℂ := ∑' k : ℕ, Q (trivZero k) with hTQdef
  set Lre : ℝ := (LSeries a lam).re with hLre
  have hQ1 : Q 1 = ((lam * x / (lam - 1) : ℝ) : ℂ) := by
    simp only [hQdef, cpow_one]
    push_cast
    ring
  have hre : S + (x : ℝ) ^ lam * Lre
      = lam * x / (lam - 1) - Real.log (2 * Real.pi) - ZQ.re - TQ.re := by
    have hXLre : (XL * LSeries a lam).re = (x : ℝ) ^ lam * Lre := by rw [hXL, re_ofReal_mul]
    have := congrArg re hmain
    rw [hQ1, ← ofReal_sub] at this
    simp only [add_re, sub_re, ofReal_re, hXLre] at this
    exact this

  have hterm : ∀ n : ℕ, (LSeries.term a lam n).re
      = if n = 0 then 0 else (Λ n : ℝ) / (n : ℝ) ^ lam := by
    intro n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp
    · have : (n : ℂ) ^ (lam : ℂ) = (((n : ℝ) ^ lam : ℝ) : ℂ) := by
        rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
      rw [this, ← ofReal_div, ofReal_re]
  have hsumL : HasSum (fun n : ℕ => (LSeries.term a lam n).re) Lre := by
    have hsm : Summable (LSeries.term a lam) := LSeriesSummable_vonMangoldt hs
    have := Complex.reCLM.hasSum hsm.hasSum
    simp only [Complex.reCLM_apply] at this
    exact this
  have hterm0 : ∀ n : ℕ, 0 ≤ (LSeries.term a lam n).re := by
    intro n
    rw [hterm]
    split_ifs
    · exact le_rfl
    · exact div_nonneg vonMangoldt_nonneg (by positivity)
  have hpart : ∑ n ∈ Finset.Ioc 0 x, (LSeries.term a lam n).re ≤ Lre :=
    sum_le_hasSum _ (fun n _ => hterm0 n) hsumL
  have hxl : (0 : ℝ) < (x : ℝ) ^ lam := by positivity
  have hψ : Chebyshev.psi x ≤ S + (x : ℝ) ^ lam * Lre := by
    have e : Chebyshev.psi x = S + (x : ℝ) ^ lam * ∑ n ∈ Finset.Ioc 0 x, (LSeries.term a lam n).re := by
      rw [hS, sum_Ioo_eq_sum_Ioc x (by omega), Chebyshev.psi, Nat.floor_natCast, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hnl : (0 : ℝ) < (n : ℝ) ^ lam := by positivity
      rw [hterm]
      simp only [hn0, ↓reduceIte]
      rw [Real.rpow_neg (by positivity), Real.div_rpow hnpos.le hX0.le]
      field_simp
      ring
    rw [e]
    gcongr

  have hZre : -ZQ.re ≤ lam*Real.sqrt x*zeroSumW (lam-1/2) - Real.sqrt x*D :=
    high_side hRH hX hlam hD

  have hT : -(1 / 3 : ℝ) ≤ TQ.re := by
    have hg : HasSum (fun k : ℕ => -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) (-(1 / 4 : ℝ) * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hq : HasSum (fun k : ℕ => (Q (trivZero k)).re) TQ.re := by
      have := Complex.reCLM.hasSum hTQ.summable.hasSum
      simpa only [Complex.reCLM_apply] using this
    have hQreal : ∀ r : ℝ, Q (r : ℂ) = ((lam * (x : ℝ) ^ r / (r * (lam - r)) : ℝ) : ℂ) := by
      intro r
      simp only [hQdef]
      rw [← ofReal_cpow hX0.le]
      push_cast
      ring
    have hle : ∀ k : ℕ, -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ (Q (trivZero k)).re := by
      intro k
      rw [trivZero_eq_ofReal, hQreal, ofReal_re]
      set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hr : r ≤ -2 := by rw [hr_def]; linarith
      have h2r : (2 : ℝ) ^ r = 1 / 4 * (1 / 4 : ℝ) ^ k := by
        have e : r = -(((2 * (k + 1) : ℕ)) : ℝ) := by rw [hr_def]; push_cast; ring
        rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← pow_succ' (1 / 4 : ℝ) k,
          ← inv_pow]
        norm_num
      have hxr : (x : ℝ) ^ r ≤ 1 / 4 * (1 / 4 : ℝ) ^ k := by
        rw [← h2r]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hX2 (by linarith)
      have hxr0 : 0 ≤ (x : ℝ) ^ r := by positivity
      have e : lam * (x : ℝ) ^ r / (r * (lam - r))
          = -((lam / (lam - r)) * (1 / (-r)) * (x : ℝ) ^ r) := by
        have h1 : r ≠ 0 := by linarith
        have h2 : lam - r ≠ 0 := by linarith
        field_simp
      rw [e, neg_mul, neg_le_neg_iff]
      have hA : lam / (lam - r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hA0 : 0 ≤ lam / (lam - r) := div_nonneg hl0 (by linarith)
      have hB : 1 / (-r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hB0 : 0 ≤ 1 / (-r) := div_nonneg zero_le_one (by linarith)
      calc lam / (lam - r) * (1 / (-r)) * (x : ℝ) ^ r ≤ 1 * 1 * (1 / 4 * (1 / 4 : ℝ) ^ k) := by
            gcongr
        _ = _ := by ring
    have := hasSum_le hle hg hq
    norm_num at this
    linarith

  have hlog0 := log_two_pi_nonneg
  have e1 : lam * (x : ℝ) / (lam - 1) - x = x / (lam - 1) := by
    have : lam - 1 ≠ 0 := by linarith
    field_simp
    ring
  have e4 : Real.sqrt x * (lam * zeroSumW (lam - 1 / 2))
      = lam * Real.sqrt x * zeroSumW (lam - 1 / 2) := by ring
  linarith

open G018Bkl

lemma integer_bound (hRH : RiemannHypothesis) (n : Nat) (hn : 2 ≤ n)
    (m L C : ℝ) (hm : 51 ≤ m) (hne : ∀ j : Nat, m ≠ 2*j)
    (hL : Real.log ((m+1/2)/Real.pi) ≤ L)
    (hC : m * (L^2/(2*3.1415)+9/20) ≤ (m-1/2)*C)
    (h0 : 0 ≤ C) (D : ℝ) (gain : Gain m (Real.log n) D) :
    |Chebyshev.psi n - (n:ℝ)| ≤ (n:ℝ)/(m-1)+Real.sqrt n*(C-D)+C+3 := by
  have hi := above hRH n hn m (by linarith) D gain
  have lo := below hRH n hn m (by linarith) hne D gain
  have h₁ := zone_price hRH hm (B:=m-1/2) le_rfl (by linarith) hL hC
  have h₂ := zone_price hRH hm (B:=m+1/2) (by linarith) le_rfl hL hC
  have inv : (n:ℝ)/(m+1) ≤ (n:ℝ)/(m-1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · linarith only [lo,inv,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Real.sqrt n + 1)]
  · linarith only [hi,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (n:ℝ)),h0]

lemma real_bound (hRH : RiemannHypothesis) (m L C Y ε : ℝ) (hm : 51 ≤ m)
    (hne : ∀ j : Nat, m ≠ 2*j) (hY : 2 ≤ Y) (h0 : 0 ≤ C)
    (hL : Real.log ((m+1/2)/Real.pi) ≤ L)
    (hC : m * (L^2/(2*3.1415)+9/20) ≤ (m-1/2)*C)
    (D a b X : ℝ) (hD : D ≤ C) (ha : Real.exp a + 1 ≤ Y^2) (hu : X ≤ Real.exp b)
    (gain : ∀ t : ℝ, a ≤ t → t ≤ b → Gain m t D)
    (he : 1/(m-1) + (C-D)/Y + (C+4)/Y^2 < ε) :
    ∀ x : ℝ, Y^2 ≤ x → x ≤ X → Relative x ε := by
  intro x hx hxU
  have h₂ : 2 ≤ x := by nlinarith
  have hx' : 0 < x := by linarith
  have hf := Nat.floor_le hx'.le
  have hyp : Real.exp a < (⌊x⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one x,hx,ha]
  have hg : Gain m (Real.log ⌊x⌋₊) D :=
    gain _ (by simpa using Real.log_le_log (Real.exp_pos _) hyp.le)
      (by simpa using Real.log_le_log ((Real.exp_pos _).trans hyp) (hf.trans (hxU.trans hu)))
  have hb := integer_bound hRH ⌊x⌋₊ (Nat.le_floor (by norm_num;linarith)) m L C hm hne hL hC h0 D hg
  have hp : 0 < Y := by linarith
  have h₁ : Real.sqrt x ≤ x/Y := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hx)
      (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx'.le)
  have h₃ : 1 ≤ x/Y^2 := (one_le_div (by positivity)).mpr hx
  have hm' : (⌊x⌋₊:ℝ)/(m-1) ≤ x/(m-1) := div_le_div_of_nonneg_right hf (by linarith)
  have hi := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hf).trans h₁) (sub_nonneg.mpr hD)
  have hj := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ C+4)
  have ht : (x/(m-1) + (C-D)*(x/Y) + x/Y^2*(C+4)) < ε*x := by
    calc
      _ = (1/(m-1)+(C-D)/Y+(C+4)/Y^2)*x := by ring
      _ < _ := mul_lt_mul_of_pos_right he hx'
  rw [Relative,Chebyshev.psi_eq_psi_coe_floor,abs_lt]
  constructor <;> linarith only [ht,hf,Nat.lt_floor_add_one x,(abs_le.mp hb).1,
    (abs_le.mp hb).2,hm',hi,hj]

lemma exp_lower {x t : ℝ} {n : ℕ} (h : 0 ≤ 1+t)
    (hx : x ≤ ((2718281828:ℝ)/10^9)^n * (1+t)) :
    x ≤ Real.exp (n+t) := by
  rw [Real.exp_add,show (n:ℝ) = (n:ℝ)*1 by ring,Real.exp_nat_mul]
  refine hx.trans (mul_le_mul ?_ (by linarith [Real.add_one_le_exp t]) h (by positivity))
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

lemma exp_upper {x t : ℝ} {n k : ℕ} (ht : 0 ≤ t)
    (hx : ((2718281829:ℝ)/10^9)^n ≤ x*(1+t)^k) :
    Real.exp ((n:ℝ)-k*t) ≤ x := by
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
  have hp : 0 < x := pos_of_mul_pos_left ((by positivity : 0 < ((2718281829:ℝ)/10^9)^n).trans_le hx)
    (by positivity)
  rw [show (n:ℝ) = (n:ℝ)*1 by ring,Real.exp_nat_mul,Real.exp_nat_mul]
  have h1 : Real.exp 1 ≤ 2718281829/10^9 := by linarith only [Real.exp_one_lt_d9]
  exact (pow_le_pow_left₀ (by positivity) h1 n).trans (hx.trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) _) hp.le))

def Pilot : Prop := ∀ t : ℝ, 43.6 ≤ t → t ≤ 43.9 → Gain 628299999 t 6
def Phase45 : Prop := ∀ t : ℝ, 44.999 ≤ t → t ≤ 45.2 → Gain 942449999 t 6
def Phase50 : Prop := ∀ t : ℝ, 49.999 ≤ t → t ≤ 50.2 → Gain 9424499999 t 6

lemma top40 : mark40 ≤ Real.exp 43.9 := by
  convert exp_lower (n:=44) (t:=-0.1) (x:=mark40) (by norm_num) (by norm_num [mark40]) using 2
  norm_num

theorem pilot40 (hRH : RiemannHypothesis) (h : Pilot) :
    ∀ x : ℝ, 3000000000^2 ≤ x → Relative x (193378/10^13) := by
  intro x hx
  rcases le_total mark40 x with h'|h'
  · exact cut40 hRH x h'
  refine real_bound hRH 628299999 19.114 58.60 3000000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_2e8 (by norm_num) 6 43.6 43.9 mark40
    (by norm_num) ?_ top40 h (by norm_num) x hx h'
  · exact_mod_cast odd_param 628299999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=44) (k:=2) (t:=0.2) (x:=3000000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num

theorem whole45 (hRH : RiemannHypothesis) (h : Phase45) :
    ∀ x : ℝ, Real.exp 45 ≤ x → Relative x (109073/10^13) := by
  intro x hx
  rcases le_total mark45 x with h'|h'
  · exact cut45 hRH x h'
  have he : (5909000000:ℝ)^2 ≤ Real.exp 45 := by
    simpa using exp_lower (n:=45) (t:=0) (x:=5909000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 942449999 19.5193 61.091 5909000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e8 (by norm_num) 6 44.999 45.2 mark45
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 942449999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=45) (k:=1) (t:=0.001) (x:=5909000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=45) (t:=0.2) (x:=mark45) (by norm_num) (by norm_num [mark45]) using 2
    norm_num

theorem whole50 (hRH : RiemannHypothesis) (h : Phase50) :
    ∀ x : ℝ, Real.exp 50 ≤ x → Relative x (111990/10^14) := by
  intro x hx
  rcases le_total mark50 x with h'|h'
  · exact cut50 hRH x h'
  have he : (72000000000:ℝ)^2 ≤ Real.exp 50 := by
    simpa using exp_lower (n:=50) (t:=0) (x:=72000000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 9424499999 21.822 76.242 72000000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e9 (by norm_num) 6 49.999 50.2 mark50
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 9424499999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=50) (k:=1) (t:=0.001) (x:=72000000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=50) (t:=0.2) (x:=mark50) (by norm_num) (by norm_num [mark50]) using 2
    norm_num

/-- Forty-nine full rows on assuming just the corresponding two
finite sine-sum tests and RH. Their intervals are in log coordinates. -/
theorem last49 (hRH : RiemannHypothesis) (h45 : Phase45) (h50 : Phase50) :
    ∀ r ∈ Rows.tail, satisfied r := by
  intro r hr
  change r ∈ (45,50,109073,13)::(50,100,111990,14)::remainingRows at hr
  rw [List.mem_cons,List.mem_cons] at hr
  rcases hr with rfl|rfl|hr
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => whole45 hRH h45 x hl
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => whole50 hRH h50 x hl
  exact all_past100 hRH r hr

def StartOnly (Y : ℝ) : Prop :=
  ∀ x : ℝ, Real.exp 40 ≤ x → x < Y^2 → Relative x (193378/10^13)

lemma reduce_to_first (hRH : RiemannHypothesis) (h45 : Phase45) (h50 : Phase50)
    {Y : ℝ} (hY : Y^2 ≤ mark40)
    (h40 : ∀ x : ℝ, Y^2 ≤ x → Relative x (193378/10^13)) :
    Target ↔ StartOnly Y := by
  rw [reduction hRH]
  refine ⟨fun h x hx hy => h.1 x hx (hy.trans_le hY),fun h => ?_⟩
  refine ⟨?_,fun x hx _ => whole45 hRH h45 x hx,fun x hx _ => whole50 hRH h50 x hx⟩
  intro x hx _
  exact (lt_or_ge x (Y^2)).elim (h x hx) (h40 x)

theorem pilot_iff (hRH : RiemannHypothesis) (h40 : Pilot) (h45 : Phase45) (h50 : Phase50) :
    Target ↔ StartOnly 3000000000 :=
  reduce_to_first hRH h45 h50 (by norm_num [mark40]) (pilot40 hRH h40)

theorem of_buthe (hRH : RiemannHypothesis) (h40 : Pilot) (h45 : Phase45)
    (h50 : Phase50) (h : Buthe) : Target := by
  rw [pilot_iff hRH h40 h45 h50]
  intro x ha hb
  exact initial_band h ha (hb.le.trans (by norm_num [EndPoint]))

/-- One real function, with no division by gamma factors at the endpoints. -/
def line (t : ℝ) : ℂ := 1/2 + t*I
def xi (t : ℝ) : ℝ := (riemannXi (line t)).re

lemma line_re (t : ℝ) : (line t).re = 1/2 := by simp [line]
lemma line_im (t : ℝ) : (line t).im = t := by simp [line]

lemma xi_real (t : ℝ) : (riemannXi (line t)).im = 0 := by
  have h₀ : line t ≠ 0 := by
    intro h
    have e := line_re t
    rw [h] at e
    norm_num at e
  have h₁ : line t ≠ 1 := by
    intro h
    have e := line_re t
    rw [h] at e
    norm_num at e
  rw [riemannXi_eq_mul_completedRiemannZeta h₀ h₁]
  have hi : (completedRiemannZeta (line t)).im = 0 :=
    completedRiemannZeta_half_add_mul_I_im t
  simp [hi,line_re,mul_im]
  left
  ring

lemma xi_flip (t : ℝ) : riemannXi (line (-t)) = riemannXi (line t) := by
  rw [show line (-t) = 1-line t by unfold line; push_cast; ring,riemannXi_one_sub]

theorem bracket {a b : ℝ} (hab : a ≤ b) (h : xi a * xi b < 0) :
    ∃ t ∈ Set.Icc a b, riemannXi (line t) = 0 := by
  have hc : ContinuousOn xi (Set.Icc a b) :=
    (continuous_re.comp (differentiable_riemannXi.continuous.comp
      (show Continuous line by unfold line; fun_prop))).continuousOn
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Set.Icc a b, xi t = 0 := by
    rcases (mul_neg_iff.mp h) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab (continuousOn_neg.comp hc
        (Set.mapsTo_univ _ _)) (show (0:ℝ) ∈ Set.Icc (-xi a) (-xi b) by constructor <;> linarith)
      exact ⟨t,ht,neg_eq_zero.mp he⟩
    · exact intermediate_value_Icc hab hc (show (0:ℝ) ∈ Set.Icc (xi a) (xi b) from ⟨h₁.le,h₂.le⟩)
  exact ⟨t,ht,Complex.ext he (xi_real t)⟩

structure Boxes {ι : Type} (L U : ι → ℝ) : Prop where
  pos : ∀ i, 0 < L i
  ordered : ∀ i, L i ≤ U i
  separate : ∀ i j, i ≠ j → U i < L j ∨ U j < L i
  signs : ∀ i, xi (L i)*xi (U i) < 0

variable {ι : Type} {L U : ι → ℝ}

lemma Boxes.choose (b : Boxes L U) :
    ∃ g : ι → ℝ, Function.Injective g ∧ (∀ i, 0 < g i) ∧
      (∀ i, g i ∈ Set.Icc (L i) (U i)) ∧ (∀ i, riemannXi (line (g i)) = 0) := by
  choose g h h' using fun i => bracket (b.ordered i) (b.signs i)
  refine ⟨g,?_,fun i => (b.pos i).trans_le (h i).1,h,h'⟩
  intro i j he
  by_contra ne
  have hi := h i
  have hj := h j
  rcases b.separate i j ne with lt|lt <;> linarith [hi.1,hi.2,hj.1,hj.2]

def polarity (g : ι → ℝ) (k : ι × Bool) : ℝ := if k.2 then g k.1 else -g k.1

theorem paired {g : ι → ℝ} (hi : Function.Injective g) (hp : ∀ i, 0 < g i) :
    Function.Injective (polarity g) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  cases b <;> cases c <;> simp [polarity] at eq ⊢
  · exact hi eq
  · linarith [hp i,hp j]
  · linarith [hp i,hp j]
  · exact hi eq

variable [Fintype ι]

def Checks (L U : ι → ℝ) (l a b D : ℝ) : Prop :=
  ∀ g : ι → ℝ, (∀ i, g i ∈ Set.Icc (L i) (U i)) →
    ∀ t : ℝ, a ≤ t → t ≤ b →
      D ≤ (∑ i, 2 * cost l (g i)) - |∑ i, 2 * harmonic t (g i)|

theorem use_boxes (h : Boxes L U) {l a b D : ℝ} (hc : Checks L U l a b D) :
    ∀ t : ℝ, a ≤ t → t ≤ b → Gain l t D := by
  classical
  obtain ⟨g,hi,hp,hb,hz⟩ := h.choose
  let root (k : ι × Bool) : Z := ⟨line (polarity g k),by
    unfold polarity
    split
    · exact hz _
    · rw [xi_flip,hz]⟩
  have he (k : ι × Bool) : (root k : ℂ).im = polarity g k := line_im _
  have hinj : Function.Injective root := by
    intro i j eq
    apply paired hi hp
    rw [← he,← he,eq]
  intro t ha ht
  refine ⟨univ.image root,?_,?_⟩
  · intro z hm
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    rw [he,polarity]
    split <;> simp [(hp k.1).ne']
  rw [sum_image hinj.injOn,sum_image hinj.injOn,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [he,Fintype.sum_bool,polarity,↓reduceIte,Bool.false_eq_true]
  have h₁ (a : ℝ) : cost l (-a) = cost l a := by simp [cost]
  have h₂ (a : ℝ) : harmonic t (-a) = harmonic t a := by simp [harmonic]
  simp only [h₁,h₂,← two_mul]
  exact hc g hb t ha ht

/-- A bound on both signs of the curvature. -/
def bent (g s t : ℝ) := s*(2 * harmonic t g) + g*t^2

lemma convex_bent {g s : ℝ} (hg : 0 < g) (hs : |s| ≤ 1) :
    ConvexOn ℝ Set.univ (bent g s) := by
  have d1 (t : ℝ) : HasDerivAt (bent g s) (s*(2*Real.cos (t*g))+g*(2*t)) t := by
    have h := ((((((hasDerivAt_id' t).mul_const g).sin).div_const g).const_mul 2).const_mul s).add
      (((hasDerivAt_id' t).pow 2).const_mul g)
    convert h using 1
    · rfl
    · simp [hg.ne']
  have hd : deriv (bent g s) = fun t => s*(2*Real.cos (t*g))+g*(2*t) :=
    funext fun t => (d1 t).deriv
  have d2 (t : ℝ) : HasDerivAt (deriv (bent g s)) (2*g*(1-s*Real.sin (t*g))) t := by
    rw [hd]
    have h := (((((hasDerivAt_id' t).mul_const g).cos).const_mul 2).const_mul s).add
      (((hasDerivAt_id' t).const_mul 2).const_mul g)
    convert h using 1
    ring
  refine convexOn_of_deriv2_nonneg' convex_univ (fun t _ => (d1 t).differentiableAt.differentiableWithinAt)
    (fun t _ => (d2 t).differentiableAt.differentiableWithinAt) ?_
  intro t _
  change 0 ≤ deriv (deriv _) t
  rw [(d2 t).deriv]
  apply mul_nonneg (by positivity)
  rw [sub_nonneg]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  simpa using mul_le_mul hs (Real.abs_sin_le_one (t*g)) (abs_nonneg _) zero_le_one

def signal (g : ι → ℝ) (t : ℝ) := ∑ i, 2 * harmonic t (g i)

lemma convex_signal {g : ι → ℝ} {s : ℝ} (hg : ∀ i, 0 < g i) (hs : |s| ≤ 1) :
    ConvexOn ℝ Set.univ (fun t => s*signal g t + (∑ i,g i)*t^2) := by
  constructor
  · exact convex_univ
  intro a _ b _ u v hu hv huv
  have h (i : ι) := (convex_bent (hg i) hs).2 (Set.mem_univ a) (Set.mem_univ b) hu hv huv
  have hz := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [bent,signal,smul_eq_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum] using hz

lemma between_points {g : ι → ℝ} {a b t M : ℝ} (hg : ∀ i, 0 < g i)
    (hab : a < b) (ha : a ≤ t) (hb : t ≤ b)
    (hl : |signal g a| ≤ M) (hr : |signal g b| ≤ M) :
    |signal g t| ≤ M + (∑ i,g i)*(b-a)^2/4 := by
  let u := (b-t)/(b-a)
  let v := (t-a)/(b-a)
  have h : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hb) h.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) h.le
  have he : u+v=1 := by unfold u v; field_simp;ring
  have ht : u*a+v*b=t := by unfold u v; field_simp;ring
  have hg0 : 0 ≤ ∑ i,g i := sum_nonneg fun i _ => (hg i).le
  have hquad : u*a^2+v*b^2 - t^2 ≤ (b-a)^2/4 := by
    rw [show u*a^2+v*b^2 - t^2 = (t-a)*(b-t) by unfold u v;field_simp;ring]
    nlinarith [sq_nonneg (2*t-a-b)]
  have aux (s : ℝ) (hs : |s| ≤ 1) : s*signal g t ≤ M + (∑ i,g i)*(b-a)^2/4 := by
    have hc := (convex_signal hg hs).2 (Set.mem_univ a) (Set.mem_univ b) hu hv he
    simp only [smul_eq_mul,ht] at hc
    have haux (x : ℝ) (hx : |signal g x| ≤ M) : s*signal g x ≤ M := by
      refine (le_abs_self _).trans (le_trans ?_ hx)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
    linarith only [hc,mul_le_mul_of_nonneg_left hquad hg0,
      mul_le_mul_of_nonneg_left (haux a hl) hu,mul_le_mul_of_nonneg_left (haux b hr) hv,
      congrArg (fun z => z*M) he]
  exact abs_le.mpr ⟨by linarith only [aux (-1) (by norm_num)],
    by simpa using aux 1 (by norm_num)⟩

theorem mesh {g : ι → ℝ} {a h M : ℝ} (hg : ∀ i, 0 < g i) (hh : 0 < h)
    (m : ℕ) (hm : ∀ j : ℕ, j ≤ m → |signal g (a+j*h)| ≤ M) :
    ∀ t : ℝ, a ≤ t → t ≤ a+m*h → |signal g t| ≤ M+(∑ i,g i)*h^2/4 := by
  induction m with
  | zero =>
    intro t ha hb
    have he : t = a := by norm_num at hb;linarith
    subst t
    have h0 : |signal g a| ≤ M := by simpa using hm 0 le_rfl
    have hp : 0 ≤ ∑ i,g i := sum_nonneg fun i _ => (hg i).le
    exact h0.trans (le_add_of_nonneg_right (by positivity))
  | succ m ih =>
    intro t ha hb
    rcases le_total t (a+m*h) with h1|h1
    · exact ih (fun j hj => hm j (Nat.le_succ_of_le hj)) t ha h1
    have h2 : a+(m:ℝ)*h < a+((m+1:ℕ):ℝ)*h := by push_cast;linarith
    have hb' := between_points hg h2 h1 hb (hm m (Nat.le_succ m)) (hm (m+1) le_rfl)
    rwa [show a+((m+1:ℕ):ℝ)*h-(a+m*h)=h by push_cast;ring] at hb'

/-- Only a finite table test is needed once the zero intervals are known. -/
theorem grid_reduction (boxes : Boxes L U) {a b l D C M h : ℝ} (m : ℕ)
    (hh : 0 < h) (hspan : b ≤ a+(m:ℝ)*h)
    (total : ∀ g : ι → ℝ, (∀ i, g i ∈ Set.Icc (L i) (U i)) →
      C ≤ ∑ i, 2*cost l (g i))
    (values : ∀ g : ι → ℝ, (∀ i, g i ∈ Set.Icc (L i) (U i)) →
      ∀ j : ℕ, j ≤ m → |signal g (a+j*h)| ≤ M)
    (margin : D ≤ C - (M+(∑ i, U i)*h^2/4)) :
    ∀ t : ℝ, a ≤ t → t ≤ b → Gain l t D := by
  apply use_boxes boxes
  intro g hg t ha hb
  have gp := fun i => (boxes.pos i).trans_le (hg i).1
  have hg' : (∑ i,g i) ≤ ∑ i,U i := sum_le_sum (fun i _ => (hg i).2)
  apply margin.trans
  apply sub_le_sub (total g hg)
  exact (mesh gp hh m (values g hg) t ha (hb.trans hspan)).trans (by gcongr)

/-- The imaginary part of the exact ordinate vector is the signal term. -/
def point (g t : ℝ) := 2*Complex.exp (((g*t:ℝ):ℂ)*I) / (g:ℂ)
def rotate (g h : ℝ) := Complex.exp (((g*h:ℝ):ℂ)*I)

lemma point_im (g t : ℝ) : (point g t).im = 2*harmonic t g := by
  rw [point,div_ofReal_im,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    im_ofReal_mul,exp_im,mul_I_re,mul_I_im,ofReal_im,neg_zero,Real.exp_zero,one_mul,
    ofReal_re,mul_div_assoc,harmonic,mul_comm g t]

lemma point_succ (g a h : ℝ) (k : ℕ) :
    point g (a+((k+1:ℕ):ℝ)*h) = point g (a+k*h)*rotate g h := by
  rw [point,point,rotate,show g*(a+((k+1:ℕ):ℝ)*h)=g*(a+k*h)+g*h by push_cast;ring,
    ofReal_add,add_mul,Complex.exp_add]
  ring

lemma rotate_unit (g h : ℝ) : ‖rotate g h‖ = 1 := by
  simp [rotate, Complex.norm_exp]

theorem iterate_error {a g h A B : ℝ} {n : ℕ} {z : ℕ → ℂ} {r : ℂ}
    (initial : ‖z 0 - point g a‖ ≤ A)
    (rotation : ‖r-rotate g h‖ ≤ B) (δ : ℝ)
    (small : ∀ j < n, ‖z j‖ ≤ 1)
    (step : ∀ j < n, ‖z (j+1)-z j*r‖ ≤ δ) :
    ‖z n - point g (a+n*h)‖ ≤ A+n*(B+δ) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    specialize ih (fun j hj => small j (Nat.lt_succ_of_lt hj)) (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have he : z (n+1) - point g (a+((n+1:ℕ):ℝ)*h) =
        (z (n+1)-z n*r)+z n*(r-rotate g h)+(z n-point g (a+n*h))*rotate g h := by
      rw [point_succ]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul,norm_mul,rotate_unit,mul_one]
    have hm := mul_le_mul (small n (Nat.lt_succ_self _)) rotation (norm_nonneg _) zero_le_one
    push_cast
    linarith only [hm,step n (Nat.lt_succ_self _),ih]

theorem combine_points {g : ι → ℝ} {A B : ι → ℝ} {z : ι → ℕ → ℂ} {r : ι → ℂ}
    {a h M δ : ℝ} {m : ℕ}
    (initial : ∀ i, ‖z i 0 - point (g i) a‖ ≤ A i)
    (rotation : ∀ i, ‖r i-rotate (g i) h‖ ≤ B i)
    (small : ∀ i j, j < m → ‖z i j‖ ≤ 1)
    (step : ∀ i j, j < m → ‖z i (j+1) - z i j*r i‖ ≤ δ)
    (table : ∀ j : ℕ, j ≤ m → |∑ i,(z i j).im| + (∑ i,A i) + j*(∑ i,(B i+δ)) ≤ M) :
    ∀ j : ℕ, j ≤ m → |signal g (a+j*h)| ≤ M := by
  intro j hj
  have hap (i : ι) : |(z i j).im - 2*harmonic (a+j*h) (g i)| ≤ A i+j*(B i+δ) := by
    rw [← point_im (g i), ← sub_im]
    exact (abs_im_le_norm _).trans (iterate_error (initial i) (rotation i) δ
      (fun k hk => small i k (hk.trans_le hj)) (fun k hk => step i k (hk.trans_le hj)))
  have hd := (abs_sum_le_sum_abs _ (univ : Finset ι)).trans (Finset.sum_le_sum (fun i _ => hap i))
  rw [sum_sub_distrib,sum_add_distrib] at hd
  conv_rhs at hd => rhs;rw [← mul_sum]
  unfold signal
  apply le_trans _ (table j hj)
  have hh := abs_sub_le (∑ i,2*harmonic (a+j*h) (g i)) (∑ i,(z i j).im) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hh
  linarith only [hd,hh]

/-- A smaller certificate with just enough gain for the three short gaps. -/
def Brief40 := ∀ t : ℝ, 43.6 ≤ t → t ≤ 43.9 → Gain 628299999 t 3.5
def Brief45 := ∀ t : ℝ, 44.999 ≤ t → t ≤ 45.2 → Gain 942449999 t 3.5
def Brief50 := ∀ t : ℝ, 49.999 ≤ t → t ≤ 50.2 → Gain 9424499999 t 3.5

theorem brief40 (hRH : RiemannHypothesis) (h : Brief40) :
    ∀ x : ℝ, 3110000000^2 ≤ x → Relative x (193378/10^13) := by
  intro x hx
  rcases le_total mark40 x with h'|h'
  · exact cut40 hRH x h'
  refine real_bound hRH 628299999 19.114 58.60 3110000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_2e8 (by norm_num) 3.5 43.6 43.9 mark40
    (by norm_num) ?_ top40 h (by norm_num) x hx h'
  · exact_mod_cast odd_param 628299999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=44) (k:=2) (t:=0.2) (x:=3110000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num

theorem brief45 (hRH : RiemannHypothesis) (h : Brief45) :
    ∀ x : ℝ, Real.exp 45 ≤ x → Relative x (109073/10^13) := by
  intro x hx
  rcases le_total mark45 x with h'|h'
  · exact cut45 hRH x h'
  have he : (5909000000:ℝ)^2 ≤ Real.exp 45 := by
    simpa using exp_lower (n:=45) (t:=0) (x:=5909000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 942449999 19.5193 61.091 5909000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e8 (by norm_num) 3.5 44.999 45.2 mark45
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 942449999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=45) (k:=1) (t:=0.001) (x:=5909000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=45) (t:=0.2) (x:=mark45) (by norm_num) (by norm_num [mark45]) using 2
    norm_num

theorem brief50 (hRH : RiemannHypothesis) (h : Brief50) :
    ∀ x : ℝ, Real.exp 50 ≤ x → Relative x (111990/10^14) := by
  intro x hx
  rcases le_total mark50 x with h'|h'
  · exact cut50 hRH x h'
  have he : (72000000000:ℝ)^2 ≤ Real.exp 50 := by
    simpa using exp_lower (n:=50) (t:=0) (x:=72000000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 9424499999 21.822 76.242 72000000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e9 (by norm_num) 3.5 49.999 50.2 mark50
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 9424499999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=50) (k:=1) (t:=0.001) (x:=72000000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=50) (t:=0.2) (x:=mark50) (by norm_num) (by norm_num [mark50]) using 2
    norm_num

/-- Forty-nine full rows on assuming just the corresponding two
finite sine-sum tests and RH. Their intervals are in log coordinates. -/
theorem short49 (hRH : RiemannHypothesis) (h45 : Brief45) (h50 : Brief50) :
    ∀ r ∈ Rows.tail, satisfied r := by
  intro r hr
  change r ∈ (45,50,109073,13)::(50,100,111990,14)::remainingRows at hr
  rw [List.mem_cons,List.mem_cons] at hr
  rcases hr with rfl|rfl|hr
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => brief45 hRH h45 x hl
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => brief50 hRH h50 x hl
  exact all_past100 hRH r hr

theorem short_reduce (hRH : RiemannHypothesis) (h40 : Brief40) (h45 : Brief45) (h50 : Brief50) :
    Target ↔ StartOnly 3110000000 := by
  rw [reduction hRH]
  refine ⟨fun h x hx hy => h.1 x hx (hy.trans_le (by norm_num [mark40])),fun h => ?_⟩
  refine ⟨?_,fun x hx _ => brief45 hRH h45 x hx,fun x hx _ => brief50 hRH h50 x hx⟩
  intro x hx _
  exact (lt_or_ge x (3110000000^2)).elim (h x hx) (brief40 hRH h40 x)

/-- A smaller certificate with just enough gain for the three short gaps. -/
def Box40 := ∀ t : ℝ, 43.6 ≤ t → t ≤ 43.9 → Gain 628299999 t 2.5
def Box45 := ∀ t : ℝ, 44.999 ≤ t → t ≤ 45.125 → Gain 942449999 t 3.0
def Box50 := ∀ t : ℝ, 49.999 ≤ t → t ≤ 50.10 → Gain 9424499999 t 3.3

theorem box40 (hRH : RiemannHypothesis) (h : Box40) :
    ∀ x : ℝ, 3170000000^2 ≤ x → Relative x (193378/10^13) := by
  intro x hx
  rcases le_total mark40 x with h'|h'
  · exact cut40 hRH x h'
  refine real_bound hRH 628299999 19.114 58.60 3170000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_2e8 (by norm_num) 2.5 43.6 43.9 mark40
    (by norm_num) ?_ top40 h (by norm_num) x hx h'
  · exact_mod_cast odd_param 628299999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=44) (k:=2) (t:=0.2) (x:=3170000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num

theorem box45 (hRH : RiemannHypothesis) (h : Box45) :
    ∀ x : ℝ, Real.exp 45 ≤ x → Relative x (109073/10^13) := by
  intro x hx
  rcases le_total mark45 x with h'|h'
  · exact cut45 hRH x h'
  have he : (5909000000:ℝ)^2 ≤ Real.exp 45 := by
    simpa using exp_lower (n:=45) (t:=0) (x:=5909000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 942449999 19.5193 61.091 5909000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e8 (by norm_num) 3.0 44.999 45.125 mark45
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 942449999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=45) (k:=1) (t:=0.001) (x:=5909000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=45) (t:=0.125) (x:=mark45) (by norm_num) (by norm_num [mark45]) using 2
    norm_num

theorem box50 (hRH : RiemannHypothesis) (h : Box50) :
    ∀ x : ℝ, Real.exp 50 ≤ x → Relative x (111990/10^14) := by
  intro x hx
  rcases le_total mark50 x with h'|h'
  · exact cut50 hRH x h'
  have he : (72000000000:ℝ)^2 ≤ Real.exp 50 := by
    simpa using exp_lower (n:=50) (t:=0) (x:=72000000000^2) (by norm_num) (by norm_num)
  refine real_bound hRH 9424499999 21.822 76.242 72000000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e9 (by norm_num) 3.3 49.999 50.10 mark50
    (by norm_num) ?_ ?_ h (by norm_num) x (he.trans hx) h'
  · exact_mod_cast odd_param 9424499999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=50) (k:=1) (t:=0.001) (x:=72000000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num
  · convert exp_lower (n:=50) (t:=0.10) (x:=mark50) (by norm_num) (by norm_num [mark50]) using 2
    norm_num

/-- Forty-nine full rows on assuming just the corresponding two
finite sine-sum tests and RH. Their intervals are in log coordinates. -/
theorem box49 (hRH : RiemannHypothesis) (h45 : Box45) (h50 : Box50) :
    ∀ r ∈ Rows.tail, satisfied r := by
  intro r hr
  change r ∈ (45,50,109073,13)::(50,100,111990,14)::remainingRows at hr
  rw [List.mem_cons,List.mem_cons] at hr
  rcases hr with rfl|rfl|hr
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => box45 hRH h45 x hl
  · simp only [satisfied,Nat.cast_ofNat]
    exact fun x hl _ => box50 hRH h50 x hl
  exact all_past100 hRH r hr

theorem box_reduce (hRH : RiemannHypothesis) (h40 : Box40) (h45 : Box45) (h50 : Box50) :
    Target ↔ StartOnly 3170000000 := by
  rw [reduction hRH]
  refine ⟨fun h x hx hy => h.1 x hx (hy.trans_le (by norm_num [mark40])),fun h => ?_⟩
  refine ⟨?_,fun x hx _ => box45 hRH h45 x hx,fun x hx _ => box50 hRH h50 x hx⟩
  intro x hx _
  exact (lt_or_ge x (3170000000^2)).elim (h x hx) (box40 hRH h40 x)

def Wide := ∀ t : ℝ, 43.3 ≤ t → t ≤ 43.9 → Gain 628299999 t 12.07

theorem wide40 (hRH : RiemannHypothesis) (h : Wide) :
    ∀ x : ℝ, 2622000000^2 ≤ x → Relative x (193378/10^13) := by
  intro x hx
  rcases le_total mark40 x with h'|h'
  · exact cut40 hRH x h'
  refine real_bound hRH 628299999 19.114 58.60 2622000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_2e8 (by norm_num) 12.07 43.3 43.9 mark40
    (by norm_num) ?_ top40 h (by norm_num) x hx h'
  · exact_mod_cast odd_param 628299999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=44) (k:=4) (t:=0.175) (x:=2622000000^2-1)
      (by norm_num) (by norm_num) using 2
    norm_num

theorem wide_reduce (hRH : RiemannHypothesis) (h40 : Wide) (h45 : Box45) (h50 : Box50) :
    Target ↔ StartOnly 2622000000 := by
  rw [reduction hRH]
  refine ⟨fun h x hx hy => h.1 x hx (hy.trans_le (by norm_num [mark40])),fun h => ?_⟩
  refine ⟨?_,fun x hx _ => box45 hRH h45 x hx,fun x hx _ => box50 hRH h50 x hx⟩
  intro x hx _
  exact (lt_or_ge x (2622000000^2)).elim (h x hx) (wide40 hRH h40 x)

end
end G018Phase
#print axioms G018Phase.low_side
#print axioms G018Phase.high_side
#print axioms G018Phase.last49
#print axioms G018Phase.of_buthe
#print axioms G018Phase.box49
#print axioms G018Phase.box_reduce
#print axioms G018Phase.wide_reduce
#print axioms G018Phase.grid_reduction
#print axioms G018Phase.combine_points
