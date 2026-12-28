import Conjectures.Goldbach.BmorPsiPerQSmall.LowZeros

/-! Quantification of the smoothing bound for x at least 10^12.
The value of the smoothing width is four times the totient.
All rounding and grid comparisons are natural number reductions.
OpenAI GPT-6 and Codex. -/
namespace G018Tail65
noncomputable section
open Conjectures.Goldbach.GmUnsmoothPsiApAux

def major (t u r : ℝ) := 0.1592*t^2 + (0.3185*u-0.425)*t + 1.073*u + 0.97 - 2.91*r

set_option maxHeartbeats 4500000 in
theorem major_bound {z A K t u : ℝ} (hz : 0.3183 ≤ z) (hz' : z ≤ 0.3184)
    (ha : 2.7725 ≤ A) (ha' : A ≤ 2.7726)
    (hk : 2.8377 ≤ K) (hk' : K ≤ 2.8380)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (r : ℝ) :
    (2.91*(u/2+0.10-r) + z*((u-K)*(t-A) + (t^2-A^2)/2) +
      (0.35*u+6.5)/16+0.35*(1+A)/16) + ((1.5*z)*(u-K+t+1/2)+0.01) +
        0.002 ≤ major t u r := by
  have hzp : 0 ≤ z := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hz' (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_right (by linarith : z ≤ 0.3185) (mul_nonneg hu ht)
  have h₃ : z*(1.5-K) ≤ -0.425 := by
    nlinarith only [hz,mul_nonneg hzp (sub_nonneg.mpr hk)]
  have h₄ : z*(1.5-A)+1.455+0.35/16 ≤ 1.073 := by
    nlinarith only [hz,mul_nonneg hzp (sub_nonneg.mpr ha)]
  have h₅ : K*A-A^2/2-1.5*K+0.75 ≤ 0.53 := by
    have h₀ := mul_le_mul hk' ha' (by linarith : 0 ≤ A) (by norm_num)
    nlinarith only [h₀, hk, ha]
  have h₆ := mul_le_mul h₅ hz' hzp (by norm_num : (0:ℝ) ≤ 0.53)
  unfold major
  linarith only [h₁,h₂, mul_le_mul_of_nonneg_right h₃ ht,
    mul_le_mul_of_nonneg_right h₄ hu,h₆,ha']

lemma log_div_error {u U : ℝ} (hu : u ≤ 5) (hU : 4096 ≤ U) :
    (0.35*u + 6.5+0.35*(Real.log U+1/3))/U ≤ 0.01 := by
  have hp : 0 < U := by linarith
  have he := Real.sq_sqrt hp.le
  have hs : 64 ≤ Real.sqrt U := Real.le_sqrt_of_sq_le (by linarith)
  have hi : Real.log U ≤ Real.sqrt U := by
    have hh : Real.log (Real.sqrt U) ≤ Real.sqrt U/2 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt U / 2)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      linarith [Real.log_two_lt_d9]
    rw [Real.log_sqrt hp.le] at hh
    linarith
  rw [div_le_iff₀ hp]
  nlinarith only [he,hu,hi,hs,sq_nonneg (Real.sqrt U - 64)]

set_option maxHeartbeats 4500000 in
theorem price_bound0 {d : Nat} (hd : 3 ≤ d) (hu : d ≤ 105) {U : ℝ} (hU : 4096 ≤ U) :
    price12 d U + zeroSumPart3 d U + 0.002 ≤
      major (Real.log U) (Real.log d) (rebate d) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hu' : Real.log (d:ℝ) ≤ 5 := by
    have ht := Real.log_le_log hd0 (by exact_mod_cast (show d ≤ 128 by omega) : (d:ℝ) ≤ 128)
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_lt_d9]
  have ha : 2.7725 ≤ Real.log 16 ∧ Real.log 16 ≤ 2.7726 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow];norm_num
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have hz : 0.3183 ≤ 1/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d4])
  have hz' : 1/Real.pi ≤ 0.3184 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  have he := major_bound (u:=Real.log d) hz hz' ha.1 ha.2 log_two_pi_e_bounds.1 log_two_pi_e_bounds.2
    (Real.log_nonneg (by linarith : 1 ≤ U))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))) (rebate d)
  unfold price12 zeroSumPart3 tariff
  rw [Real.log_div hd0.ne' (by positivity), show 3/(2*Real.pi) = 1.5*(1/Real.pi) by ring]
  exact le_trans (add_le_add (add_le_add le_rfl
    (add_le_add le_rfl (log_div_error hu' hU))) le_rfl) he

open G018Packed

def cutR (d : ℕ) := (if 2 ∣ d then 21 else 0) +
  (if 3 ∣ d then 13 else 0) + (if 5 ∣ d then 6 else 0)
def upperU (d : ℕ) := logK d + 52
def upperT (d : ℕ) := 13815000-logK (2*countAt d d)

def testSlope (d : ℕ) : Bool :=
  let T := upperT d
  let U := upperU d
  let M := 1000000
  decide (logK (2*countAt d d) ≤ 13815000 ∧
    3184*T+3185*U ≤ 48250*M ∧
    1592*T*T+3185*U*T+10730*M*U+9700*M*M ≤
      305000*M*M+4250*T*M+291*cutR d*M*M)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma slopes : ∀ d < 106, 3 ≤ d → testSlope d = true := by decide +kernel

lemma cut_eq (d : ℕ) : rebate d = (cutR d:ℝ)/100 := by
  unfold rebate cutR
  split_ifs <;> norm_num

set_option maxHeartbeats 4500000 in
lemma slope_data {d : ℕ} (hd : 3 ≤ d) (hu : d ≤ 105) :
    0.3184*((upperT d:ℝ)/1000000)+0.3185*((upperU d:ℝ)/1000000) ≤ 4.825 ∧
    major ((upperT d:ℝ)/1000000) ((upperU d:ℝ)/1000000) (rebate d) ≤ 30.5 := by
  have h := slopes d (by omega) hd
  simp only [testSlope,decide_eq_true_eq] at h
  have h₁ : (3184:ℝ)*upperT d + 3185*upperU d ≤ 48250*1000000 := by exact_mod_cast h.2.1
  have h₂ : (1592:ℝ)*upperT d*upperT d+3185*upperU d*upperT d+10730*1000000*upperU d+
      9700*1000000*1000000 ≤ 305000*1000000*1000000+4250*upperT d*1000000+291*cutR d*1000000*1000000 :=
      by exact_mod_cast h.2.2
  rw [major,cut_eq]
  constructor <;> linarith only [h₁,h₂]

lemma major_shift {t u v w r L : ℝ} (ht : 4 ≤ t) (hu : 0 ≤ u)
    (hv : t ≤ v+(L-27.63)/2) (hw : u ≤ w) (hL : 27.63 ≤ L)
    (h1 : 0.3184*v+0.3185*w ≤ 4.825)
    (h2 : major v w r ≤ 30.5) :
    major t u r ≤ 0.04*L^2 := by
  let s := (L-27.63)/2
  have hs : 0 ≤ s := by unfold s;linarith only [hL]
  have ht' : t ≤ v+s := hv
  have h₁ : major t u r ≤ major t w r := by
    unfold major
    nlinarith only [hw,mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ t by linarith only [ht])]
  have h₂ : major t w r ≤ major (v+s) w r := by
    have h3 : 0 ≤ 0.1592*(t+(v+s))+0.3185*w-0.425 := by linarith only [ht,ht',hu,hw]
    unfold major
    linarith only [mul_nonneg (sub_nonneg.mpr ht') h3]
  have h₃ : major (v+s) w r ≤ major v w r+4.4*s+0.1592*s^2 := by
    unfold major
    linarith only [mul_le_mul_of_nonneg_right h1 hs]
  refine h₁.trans (h₂.trans (h₃.trans ?_))
  have hL' : 0.04*L^2 = 0.04*(27.63+2*s)^2 := by unfold s;ring
  rw [hL']
  nlinarith only [h2,hs,sq_nonneg s]

set_option maxHeartbeats 4500000 in
lemma large_price {d : ℕ} (hd : 3 ≤ d) (hu : d ≤ 105) {U L : ℝ}
    (hL : 27.63 ≤ L) (hU : 4096 ≤ U)
    (ht : Real.log U = L/2-Real.log (2*(d.totient:ℝ))) :
    priceTotal d U ≤ 0.04*L^2 := by
  have hphi := Nat.totient_pos.mpr (show 0 < d by omega)
  have hphi' := Nat.totient_le d
  have hlog : 4 ≤ Real.log U := by
    have h1 := Real.log_le_log (by norm_num : (0:ℝ)<4096) hU
    rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_gt_d9]
  have hw : Real.log d ≤ (upperU d:ℝ)/1000000 := by
    have hi := logK_approx (p:=d) (by omega) (by norm_num;omega)
    rw [upperU,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hi.2]
  have hv : Real.log U ≤ (upperT d:ℝ)/1000000 + (L-27.63)/2 := by
    have hh := (logK_approx (p:=2*d.totient) (by omega) (by norm_num;omega)).1
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    have hc := slopes d (by omega) hd
    simp only [testSlope,decide_eq_true_eq] at hc
    rw [upperT,Nat.cast_sub hc.1,count_correct,Nat.cast_ofNat]
    linarith only [hh,ht]
  have hh := slope_data hd hu
  rw [priceTotal]
  apply max_le (by positivity)
  exact (price_bound0 hd hu hU).trans (major_shift hlog
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))) hv hw hL hh.1 hh.2)
theorem exp_u {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 0.008) :
    Real.exp t ≤ 1+1.01*t := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h
  have H := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
  rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at H
  apply le_of_mul_le_mul_right _ (show 0 < -t+1 by linarith)
  refine H.trans ?_
  nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu),hl]

lemma mix {α β M m : ℝ} (hm : 1 ≤ m) (ha : α ≤ M) (hb : β ≤ M) :
    ((m-1)/m)*α+(1/m)*β ≤ M := by
  have h₀ : 0 < m := by linarith
  have h1 : 0 ≤ (m-1)/m := div_nonneg (by linarith) h₀.le
  have h2 : 0 ≤ 1/m := by positivity
  have he : ((m-1)/m)*M+(1/m)*M = M := by field_simp;ring
  exact (add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left hb h2)).trans he.le

def extra (u v L δ : ℝ) := (3/2:ℝ)*(2.62*u + 11.78) + 0.012 +
  5*(L+2*δ) + (v/Real.log 2)*(L+2*δ)

set_option maxHeartbeats 4500000 in
lemma bounds {P L δ u v m Y : ℝ} (hP : P ≤ 0.04*L^2)
    (hL : 27.63 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ 0.00042)
    (hu : u ≤ 5) (hv : v ≤ 5) (hm : 1 ≤ m) (hY : 1000000 ≤ Y) :
    ((m-1)/m)*((1+δ^2/8)*P + extra u v L δ/Y) + (1/m)*L^2/(8*Real.pi) +
      (1/m)*(v/Real.log 2)*L/Y + (4*m)/m ≤ 0.0401*L^2+4.01 ∧
    ((m-1)/m)*(Real.exp (δ/2)*(1+δ^2/8)*P + extra u v L δ/Y) +
      (1/m)*Real.exp δ*(L+2*δ)^2/(8*Real.pi) + ((4*m)/m)*(1+1.2*δ) ≤
       0.0401*L^2+4.01 := by
  have hp : 0 < L := by linarith
  have hy : 0 < Y := by linarith
  have hm' : 0 < m := by linarith
  have hd : Real.exp δ ≤ 1.0005 := (exp_u hδ (by linarith)).trans (by linarith)
  have he : Real.exp (δ/2) ≤ 1.0005 :=
    (Real.exp_le_exp.mpr (show δ/2 ≤ δ by linarith)).trans hd
  have hf : 1+δ^2/8 ≤ 1.00001 := by nlinarith
  have hg : Real.exp (δ/2)*(1+δ^2/8) ≤ 1.001 :=
    (mul_le_mul he hf (by positivity) (by norm_num)).trans (by norm_num)
  have hlo : (1+δ^2/8)*P ≤ 1.001*(0.04*L^2) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hhi : Real.exp (δ/2)*(1+δ^2/8)*P ≤ 1.001*(0.04*L^2) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have hv' : v/Real.log 2 ≤ 8 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith [Real.log_two_gt_d9])
  have small : 15*L/Y ≤ 0.00001*L^2 := by
    rw [div_le_iff₀ hy]
    have h1 := mul_le_mul_of_nonneg_left hY (sq_nonneg L)
    nlinarith only [hL,h1]
  have h₃ : extra u v L δ/Y ≤ 0.00001*L^2 := by
    have h := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ L+2*δ)
    apply le_trans _ small
    apply div_le_div_of_nonneg_right _ hy.le
    unfold extra;linarith
  have h₄ : (1/m)*(v/Real.log 2)*L/Y ≤ 0.00001*L^2 := by
    have ht := (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 1/m)).trans
      (show 1/m*8 ≤ 8 by rw [div_mul_eq_mul_div,div_le_iff₀ hm'];linarith)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 1/m*(v/Real.log 2) ≤ 15)
        hp.le) hy.le).trans small
  have h₅ : L^2 / (8*Real.pi) ≤ 0.04005*L^2 := by
    rw [div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg L),sq_nonneg L]
  have h₆ : Real.exp δ*(L+2*δ)^2/(8*Real.pi) ≤ 0.04005*L^2 := by
    have h := mul_le_mul hd (pow_le_pow_left₀ (by positivity)
      (by linarith : L+2*δ ≤ 1.001*L) 2) (sq_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg L),h,sq_nonneg L]
  rw [show 4*m/m = 4 by field_simp]
  constructor
  · have h := mix hm (show (1+δ^2/8)*P + extra u v L δ/Y ≤ 0.04005*L^2 by
      linarith only [hlo,h₃]) h₅
    rw [← mul_div_assoc (1/m) (L^2)] at h
    linarith only [h,h₄,sq_nonneg L]
  · have h := mix hm (show Real.exp (δ/2)*(1+δ^2/8)*P + extra u v L δ/Y ≤ 0.04005*L^2 by
      linarith only [hhi,h₃]) h₆
    rw [← mul_div_assoc (1/m) (Real.exp δ * _),← mul_assoc (1/m)] at h
    linarith only [h,hδ',sq_nonneg L]
lemma ap_eq (x : ℝ) (q a : ℕ) :
    G018AP.mass q a ⌊x⌋₊ =
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a),
      ArithmeticFunction.vonMangoldt n := by
  classical
  rw [G018AP.mass, Finset.sum_filter]
  let F := fun n : ℕ => if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  change (∑ n ∈ Finset.range (⌊x⌋₊+1), F n) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n
  symm
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
  · intro n hn hn'
    have hn₁ := Finset.mem_range.mp hn
    have h0 : n = 0 := by
      rw [Finset.mem_Icc] at hn'
      omega
    simp [F,h0,ArithmeticFunction.map_zero]

lemma logX0 :
    27.63 ≤ Real.log 1000000000000 ∧ Real.log 1000000000000 ≤ 27.632 := by
  rw [show (1000000000000:ℝ) = 10^12 by norm_num, Real.log_pow,Real.log_ten_eq]
  norm_num
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_five_gt_d9,Real.log_two_lt_d9,Real.log_five_lt_d9]

lemma log_high {x : ℝ} (hx : 1000000000000 ≤ x) : 27.63 ≤ Real.log x :=
  logX0.1.trans (Real.log_le_log (by norm_num) hx)

set_option maxHeartbeats 4500000 in
lemma margin {x : ℝ} (hx : 1000000000000 ≤ x) :
    Real.sqrt x * (0.0401*(Real.log x)^2+4.01) < 9600/10^7*x/Real.log x := by
  let t := Real.log x - Real.log 1000000000000
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log (by norm_num) hx)
  have hL : 0 < Real.log x := by linarith [log_high hx]
  have ht' : Real.log x ≤ 27.632+t := by unfold t; linarith only [logX0.2]
  have hx' : 0 < x := by linarith
  have hY : 0 < Real.sqrt x := by positivity
  have hE : Real.sqrt x = 1000000 * Real.exp (t/2) := by
    have hA : t/2 = Real.log (Real.sqrt x) - Real.log 1000000 := by
      have hh : Real.log 1000000000000 = 2*Real.log 1000000 := by
        rw [show (1000000000000:ℝ) = 1000000^2 by norm_num,Real.log_pow];norm_num
      unfold t
      rw [hh,Real.log_sqrt hx'.le];ring
    rw [hA,Real.exp_sub,Real.exp_log hY,Real.exp_log (by norm_num)]
    ring
  have hE' : (1+t/6)^3 ≤ Real.exp (t/2) := by
    rw [show t/2 = ↑(3:ℕ)*(t/6) by push_cast;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t/6)]) 3
  have hB : (0.0401*Real.log x^2+4.01)*Real.log x < 9600/10^7*Real.sqrt x := by
    calc
      _ ≤ (0.0401*(27.632+t)^2+4.01)*(27.632+t) := by gcongr
      _ < 960*(1+t/6)^3 := by linarith only [ht,sq_nonneg t,pow_nonneg ht 3]
      _ ≤ _ := by rw [hE];linarith only [hE']
  rw [lt_div_iff₀ hL]
  have hm := mul_lt_mul_of_pos_left hB hY
  rw [mul_left_comm (Real.sqrt x) (9600/10^7),Real.mul_self_sqrt hx'.le,←mul_assoc] at hm
  exact hm

set_option maxHeartbeats 4500000 in
theorem from_trillion (h : Nonvanishing)
    (d a : ℕ) (x : ℝ) (hd : 3 ≤ d) (hu : d ≤ 105) (ha : a.Coprime d)
    (hx : 1000000000000 ≤ x) :
    |G018AP.mass d a ⌊x⌋₊ - x/d.totient| < 9600/10^7*x/Real.log x := by
  let Y := Real.sqrt x
  let m : ℝ := d.totient
  let δ := 4*m/Y
  have hy : 1000000 ≤ Y := Real.le_sqrt_of_sq_le (by linarith)
  have hy' : 0 < Y := by linarith
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (by omega))
  have hm' : m ≤ 105 := by unfold m; exact_mod_cast (Nat.totient_le d).trans hu
  have hmp : 0 < m := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 0.00042 := (div_le_iff₀ hy').mpr (by linarith)
  have hw : 2 ≤ 4*m := by linarith
  have hY : (d:ℝ)<Real.sqrt x :=
    lt_of_le_of_lt (show (d:ℝ) ≤ 105 by exact_mod_cast hu) (by linarith)
  have hU : 4096 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have he : Real.log (2/δ) = Real.log x/2-Real.log (2*(d.totient:ℝ)) := by
    change Real.log (2/(4*m/Real.sqrt x)) = Real.log x/2-Real.log (2*m)
    have hsy : 0 < Real.sqrt x := hy'
    rw [show 2/(4*m/Real.sqrt x) = Real.sqrt x/(2*m) by field_simp;ring,
        Real.log_div hsy.ne' (by positivity),Real.log_sqrt (by linarith)]
  have hp := large_price hd hu (log_high hx) hU he
  have hv : Real.log d ≤ 5 := by
    have h₁ := Real.log_le_log (show (0:ℝ) < d from by exact_mod_cast (show 0 < d by omega))
      (show (d:ℝ) ≤ 128 from by exact_mod_cast (show d ≤ 128 by omega))
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow] at h₁
    norm_num at h₁
    linarith [Real.log_two_lt_d9]
  have hu' : Real.log (qmaxNat d:ℝ) ≤ 5 :=
    (Real.log_le_log (by unfold qmaxNat;split <;> norm_cast <;> omega)
      (show (qmaxNat d:ℝ) ≤ d by unfold qmaxNat; split <;> norm_cast <;> omega)).trans hv
  have hb := bounds hp (log_high hx) hδ.le hδ' hu' hv hm hy
  have he' := g018_price_part2_norm_error_bound h hd ha (by linarith) hY hw
    (hδ'.trans (by norm_num))
  refine lt_of_le_of_lt ?_ (margin hx)
  rw [ap_eq]
  change |psiAP x d a - x/m| ≤ _
  rw [abs_le]
  have h₁ := mul_le_mul_of_nonneg_left hb.1 hy'.le
  have h₂ := mul_le_mul_of_nonneg_left hb.2 hy'.le
  dsimp only [extra,δ,Y,m] at h₁ h₂ ⊢
  dsimp only at he'
  constructor <;> linarith only [h₁,h₂,he'.1,he'.2]

end
end G018Tail65
