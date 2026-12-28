import SignedZeros
import Arithmetic
import Verdict
import Zeta.EulerMaclaurin.ErrorBound
import Instructions

/- Euler–Maclaurin remainder and approximant from Salvatore Mercuri, smmercuri/zeta
   4704234df2d97563936adcaf0b89e2f8955389f9 (Apache-2.0).
   The directed fixed-point algorithm, two-point disk test and signs below
   were developed with OpenAI GPT-6 and Codex. -/

/-!
# Directed integer approximations for two zeta samples per disk

All routines are defined in Arithmetic. This part supplies error bounds
for the elementary functions, the finite sum, and the correction terms.
OpenAI GPT-6 and Codex.
-/
namespace G018Zero
noncomputable section
open Complex Finset

def Q : ℝ := S
def P : ℝ := T

lemma q_val : Q = 2^192 := by norm_num [Q,S]
lemma p_val : P = 10^24 := by norm_num [P,T]
theorem q_pos : 0 < Q := by rw [q_val];norm_num
theorem p_pos : 0 < P := by rw [p_val];norm_num

def value (z : Pt) : ℂ := ⟨(z.1:ℝ)/Q,(z.2:ℝ)/Q⟩
@[simp] lemma value_zero : value zero = 0 := by apply Complex.ext <;> simp [value,zero]
theorem value_plus (z w : Pt) : value (plus z w) = value z + value w := by
  apply Complex.ext <;> simp [value,plus,add_div]

lemma rounding (a d : ℤ) (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) / Q - (a:ℝ) / d / Q| ≤ 1/Q := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : ((a/d:ℤ):ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have h2 : (a:ℝ) < (((a/d:ℤ):ℝ)+1) * d := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  rw [← sub_div,abs_div,abs_of_pos q_pos]
  apply div_le_div_of_nonneg_right _ q_pos.le
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hp).mpr h1,(div_lt_iff₀ hp).mpr h2]

theorem times_error (z w : Pt) : ‖value (times z w) - value z * value w‖ ≤ 2/Q := by
  have hs : (0:ℤ) < S := by norm_num [S]
  have h₁ := rounding (z.1*w.1-z.2*w.2) S hs
  have h₂ := rounding (z.1*w.2+z.2*w.1) S hs
  push_cast at h₁ h₂
  change |_- ((z.1:ℝ)*w.1-z.2*w.2)/Q/Q| ≤ 1/Q at h₁
  change |_- ((z.1:ℝ)*w.2+z.2*w.1)/Q/Q| ≤ 1/Q at h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,mul_re,mul_im]
  simp only [value,times]
  rw [show (z.1:ℝ)/Q*(w.1/Q) - z.2/Q*(w.2/Q) = (z.1*w.1-z.2*w.2:ℝ)/Q/Q by ring,
    show (z.1:ℝ)/Q*(w.2/Q) + z.2/Q*(w.1/Q) = (z.1*w.2+z.2*w.1:ℝ)/Q/Q by ring]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma rat_error (z : Pt) (a d : ℤ) (hd : 0 < d) :
    ‖value (rat z a d) - value z * (((a:ℝ)/d:ℝ):ℂ)‖ ≤ 2/Q := by
  have h₁ := rounding (z.1*a) d hd
  have h₂ := rounding (z.2*a) d hd
  push_cast at h₁ h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
  simp only [value,rat,mul_zero,sub_zero,zero_add]
  rw [show (z.1:ℝ)/Q*(a/d) = (z.1*a:ℝ)/d/Q by ring,
    show (z.2:ℝ)/Q*(a/d) = (z.2*a:ℝ)/d/Q by ring]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

@[simp] lemma strict_id {α : Type} (z : ℤ) (f : ℤ → α) : strictI z f = f z := by
  cases z <;> rfl
@[simp] lemma strict_pt {α : Type} (z : Pt) (f : Pt → α) : strictP z f = f z := by
  simp [strictP]

def pol (x : ℝ) : ℂ :=
  ⟨1-x^2/2+x^4/24-x^6/720, x-x^3/6+x^5/120⟩

lemma pol_eval (x : ℝ) :
    pol x = ∑ i ∈ range 7, ((x:ℂ)*I)^i / (i.factorial:ℂ) := by
  rw [show pol x = ((1-x^2/2+x^4/24-x^6/720:ℝ):ℂ)+((x-x^3/6+x^5/120:ℝ):ℂ)*I from
    (Complex.re_add_im (pol x)).symm]
  simp only [sum_range_succ,Finset.sum_range_zero,mul_pow]
  norm_num [Nat.factorial,show I^3 = -I by rw [pow_succ,I_sq];ring,
    show I^4=1 by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num,
    show I^5=I by rw [show 5=4+1 by rfl,pow_succ,show 4=2*2 by rfl,pow_mul,I_sq];ring,
    show I^6=-1 by rw [show 6=2*3 by rfl,pow_mul,I_sq];norm_num]
  ring

lemma pol_error {x : ℝ} (hx : |x| ≤ 11/10^8) :
    ‖pol x - Complex.exp ((x:ℂ)*I)‖ ≤ 1/10^46 := by
  rw [pol_eval,norm_sub_rev]
  apply (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  have he : Real.exp |x| ≤ 3 := (Real.exp_le_exp.mpr (hx.trans (by norm_num : (11:ℝ)/10^8≤1))).trans
    (by linarith [Real.exp_one_lt_d9])
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 7) he (by positivity) (by positivity)).trans
    (by norm_num)

lemma seed_error (x y : ℤ) (hy : 0 < y) :
    ‖value (seed x y) - pol (x/y)‖ ≤ 2/Q := by
  have h₁ := rounding (S*(720*y^6-360*x^2*y^4+30*x^4*y^2-x^6))
    (720*y^6) (by positivity)
  have h₂ := rounding (S*(120*x*y^4-20*x^3*y^2+x^5)) (120*y^5) (by positivity)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq : (0:ℝ) < S := q_pos
  have e₁ : ((S*(720*y^6-360*x^2*y^4+30*x^4*y^2-x^6):ℤ):ℝ)/((720*y^6:ℤ):ℝ)/Q =
      (pol (x/y)).re := by
    unfold pol Q
    push_cast
    field_simp
    ring
  have e₂ : ((S*(120*x*y^4-20*x^3*y^2+x^5):ℤ):ℝ)/((120*y^5:ℤ):ℝ)/Q =
      (pol (x/y)).im := by
    unfold pol Q
    push_cast
    field_simp
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def allowance (n : ℕ) : ℝ := 2/10^46 * (201/100)^n

lemma allowance_le {j : ℕ} (hj : j ≤ 36) : allowance j ≤ 1/10^34 := by
  unfold allowance
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 201/100) hj) (by norm_num)).trans (by norm_num)

lemma allowance_succ (j : ℕ) : allowance (j+1) = 201/100 * allowance j := by
  unfold allowance
  rw [pow_succ]
  ring

lemma unit_square (z : Pt) (q : ℂ) (hq : ‖q‖ = 1) {j : ℕ}
    (hj : j ≤ 36) (h : ‖value z - q‖ + 2/Q ≤ allowance j) :
    ‖value (times z z) - q*q‖ + 2/Q ≤ allowance (j+1) := by
  have hs : 0 < 2/Q := div_pos (by norm_num) q_pos
  have hw : ‖value z+q‖ ≤ 201/100 := by
    have h₀ := (le_abs_self _).trans (abs_norm_sub_norm_le (value z) q)
    linarith only [h₀,hq,h,hs,allowance_le hj,norm_add_le (value z) q]
  have h₁ := times_error z z
  have h₂ : ‖value z * value z - q*q‖ ≤ ‖value z - q‖ * (201/100) := by
    rw [show value z * value z - q*q = (value z-q)*(value z+q) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have h₃ := dist_triangle (value (times z z)) (value z * value z) (q*q)
  simp only [dist_eq_norm] at h₃
  rw [allowance_succ]
  linarith only [h,h₁,h₂,h₃,hs]

lemma double_tower {z : Pt} {t : ℝ}
    (h : ‖value z - Complex.exp (t*I)‖ + 2/Q ≤ allowance 0) (j : ℕ) (hj : j ≤ 36) :
    ‖value (ts z j) - Complex.exp (((2^j*t:ℝ):ℂ)*I)‖ + 2/Q ≤ allowance j := by
  induction j with
  | zero => simpa [ts] using h
  | succ j ih =>
    have hh := unit_square (ts z j) _ (Complex.norm_exp_ofReal_mul_I (2^j*t))
      (Nat.le_of_succ_le hj) (ih (Nat.le_of_succ_le hj))
    rw [← Complex.exp_add,← add_mul,← ofReal_add,
      show 2^j*t+2^j*t = 2^(j+1)*t by ring] at hh
    rw [show ts z (j+1) = times (ts z j) (ts z j) by
      change strictP (ts z j) (fun w => times w w) = _
      rw [strict_pt]]
    exact hh


lemma rot_error (u v : Int) (hv : 0 < v) (ht : |(u:ℝ)/v| ≤ 7000) :
    ‖value (rot u v) - Complex.exp ((((u:ℝ)/v:ℝ):ℂ)*I)‖ ≤ 1/10^34 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have ha : |(u:ℝ)/v/2^36| ≤ 11/10^8 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^36)]
    exact (div_le_div_of_nonneg_right ht (by positivity)).trans (by norm_num)
  have h₁ := seed_error u (v*2^36) (by positivity)
  rw [show (u:ℝ)/((v*2^36:ℤ):ℝ) = u/v/2^36 by push_cast;field_simp;norm_num] at h₁
  have h₂ := pol_error ha
  have h₃ := dist_triangle (value (seed u (v*2^36))) (pol (u/v/2^36))
    (Complex.exp ((((u:ℝ)/v/2^36:ℝ):ℂ)*I))
  simp only [dist_eq_norm] at h₃
  have hi : ‖value (seed u (v*2^36)) - Complex.exp ((((u:ℝ)/v/2^36:ℝ):ℂ)*I)‖+2/Q ≤ allowance 0 := by
    have hq : 2/Q+1/10^46+2/Q ≤ allowance 0 := by norm_num [allowance,q_val]
    linarith only [h₁,h₂,h₃,hq]
  have h := double_tower hi 36 le_rfl
  rw [show 2^36*((u:ℝ)/v/2^36) = u/v by ring] at h
  exact (le_add_of_nonneg_right (div_nonneg (by norm_num) q_pos.le)).trans
    (h.trans (allowance_le le_rfl))

def atanhSum (x : ℝ) (n : ℕ) :=
  2 * ∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma term_error (a b : ℤ) (hb : 0 < b) (i : ℕ) :
    |(seriesTerm a b i : ℝ)/Q - 2*((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)| ≤ 1/Q := by
  have hh := rounding (2*S*a^(2*i+1)) ((2*(i:ℤ)+1)*b^(2*i+1)) (by positivity)
  unfold seriesTerm
  have hq : (0:ℝ) < S := q_pos
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  convert hh using 3
  unfold Q
  push_cast
  rw [div_pow]
  field_simp

lemma poly_error (a b : ℤ) (hb : 0 < b) (n : ℕ) :
    |(polynomial a b n : ℝ)/Q - atanhSum ((a:ℝ)/b) n| ≤ (n:ℝ)/Q := by
  induction n with
  | zero => simp [polynomial,atanhSum]
  | succ i ih =>
    have he := abs_le.mp (term_error a b hb i)
    simp only [mul_div_assoc (2:ℝ)] at he
    unfold atanhSum at *
    rw [polynomial,Int.cast_add,Finset.sum_range_succ,Nat.cast_succ,add_div,add_div,abs_le]
    constructor <;> linarith only [he.1,he.2,(abs_le.mp ih).1,(abs_le.mp ih).2]

lemma poly_log (a b : ℤ) (hb : 0 < b) (ha : 0 ≤ a) (hu : 3*a ≤ b) :
    |(polynomial a b 42:ℝ)/Q - Real.log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b))| ≤ 1/10^39 := by
  let x := (a:ℝ)/b
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hu' : 3*(a:ℝ) ≤ b := by exact_mod_cast hu
  have h0 : 0 ≤ x := div_nonneg ha' hb'.le
  have h1 : x ≤ 1/3 := (div_le_div_iff₀ hb' (by norm_num)).mpr (by linarith)
  have ht : x < 1 := by linarith
  have low := Real.sum_range_le_log_div h0 ht 42
  have high := Real.log_div_le_sum_range_add h0 ht 42
  have herr : x^85 / (1-x^2) ≤ (1/3:ℝ)^85 / (1-(1/3:ℝ)^2) := by gcongr
  have helper : (42:ℝ)/Q + 2*((1/3:ℝ)^85 / (1-(1/3:ℝ)^2)) ≤ 1/10^39 := by
    norm_num [q_val]
  have hp := poly_error a b hb 42
  change |(polynomial a b 42:ℝ)/Q - atanhSum x 42| ≤ _ at hp
  unfold atanhSum at hp
  change |(polynomial a b 42:ℝ)/Q - Real.log ((1+x)/(1-x))| ≤ _
  rw [abs_le]
  push_cast at hp
  change _ ≤ _ + x^85/(1-x^2) at high
  constructor <;> linarith only [low,high,herr,helper,(abs_le.mp hp).1,(abs_le.mp hp).2]

lemma log_error {n : ℕ} (h : 1 ≤ n) (hn : n ≤ 512) :
    |(rawLog n:ℝ)/Q - Real.log n| ≤ 1/10^37 := by
  let b : ℤ := 2^n.log2
  have hb0 : (0:ℤ) < b := by unfold b; positivity
  have hb : (0:ℝ) < b := by exact_mod_cast hb0
  have hnl : b ≤ n := by
    unfold b
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hnu : (n:ℤ) < b*2 := by
    unfold b
    rw [← pow_succ]
    exact_mod_cast (Nat.lt_log2_self (n:=n))
  have hp := poly_log (n-b) (n+b) (by omega) (by omega) (by omega)
  have he : (1+ ((n-b:ℤ):ℝ)/((n+b:ℤ):ℝ)) / (1- ((n-b:ℤ):ℝ)/((n+b:ℤ):ℝ)) =
      (n:ℝ)/b := by
    push_cast
    have ht : (0:ℝ) < n+b := by positivity
    have hden : 0 < 1 - ((n:ℝ)-b)/(n+b) := sub_pos.mpr
      ((div_lt_one ht).mpr (by linarith))
    rw [div_eq_div_iff hden.ne' hb.ne']
    field_simp
    ring
  have hv : (0:ℝ) < n := by exact_mod_cast h
  rw [he,Real.log_div hv.ne' hb.ne',show Real.log b = n.log2 * Real.log 2 by
    unfold b;push_cast;rw [Real.log_pow]] at hp
  have ht := poly_log 1 3 (by norm_num) (by norm_num) (by norm_num)
  rw [show (1+ ((1:ℤ):ℝ)/((3:ℤ):ℝ))/(1- ((1:ℤ):ℝ)/((3:ℤ):ℝ))=2 by norm_num] at ht
  have hx : (n.log2:ℝ) ≤ 10 := by
    have h9 : n.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
    exact_mod_cast h9.le
  have hmul := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n.log2)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n.log2),← abs_mul] at hmul
  simp only [Nat.abs_cast] at hmul
  change |(((n.log2:ℤ)*polynomial 1 3 42 + polynomial (n-b) (n+b) 42 : ℤ):ℝ)/Q - Real.log n| ≤ _
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc,abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hmul).1,
    (abs_le.mp hmul).2,hx]

lemma inverse_sqrt {n : ℕ} (hn : 1 ≤ n) {B : ℤ} (hb : 0 < B)
    (hl : (n:ℤ)*B^2 ≤ S^2) (hu : S^2 < n*(B+1)^2) :
    0 ≤ (B:ℝ)/Q ∧ B/Q ≤ 1 ∧ |(B:ℝ)/Q - 1/Real.sqrt n| ≤ 1/Q := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) < B := by exact_mod_cast hb
  have h3 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h1
  have hs := q_pos
  have hn' : 0 < Real.sqrt n := by linarith
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have h₁ : (B:ℝ)*Real.sqrt n ≤ Q := by
    rw [← sq_le_sq₀ (by positivity) hs.le,mul_pow,hsq,mul_comm]
    unfold Q;exact_mod_cast hl
  have h₂ : Q ≤ ((B:ℝ)+1)*Real.sqrt n := by
    rw [← sq_le_sq₀ hs.le (by positivity),mul_pow,hsq,mul_comm]
    unfold Q;exact_mod_cast hu.le
  have hlo : (B:ℝ)/Q ≤ 1/Real.sqrt n :=
    (div_le_div_iff₀ hs hn').mpr (by simpa)
  have hhi : 1/Real.sqrt n ≤ ((B:ℝ)+1)/Q :=
    (div_le_div_iff₀ hn' hs).mpr (by simpa)
  rw [add_div] at hhi
  refine ⟨by positivity,hlo.trans ((div_le_one hn').mpr h3),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

def ord (u : ℤ) : ℝ := u/P
def critical (u : ℤ) := G018Phase.line (ord u)

def safe (u : ℤ) := 0 < ord u ∧ ord u ≤ 1000

def term (u : ℤ) (n : ℕ) := (n:ℂ)^(-critical u)

theorem term_eq {n : ℕ} (hn : 1 ≤ n) (u : ℤ) :
    term u n =
      Complex.exp (((-(ord u*Real.log n):ℝ):ℂ)*I) * ((1/Real.sqrt n:ℝ):ℂ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [term,cpow_def_of_ne_zero hh,← ofReal_natCast,← ofReal_log hp.le,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,one_div,← Real.exp_neg,ofReal_exp,
    ← Complex.exp_add,critical,G018Phase.line]
  push_cast
  congr 1
  ring

lemma term_norm {n : ℕ} (hn : 1 ≤ n) (u : ℤ) : ‖term u n‖ ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h
  rw [term_eq hn,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_of_nonneg
    (by positivity : (0:ℝ) ≤ 1/Real.sqrt n)]
  exact (div_le_one (by linarith)).mpr hp

lemma exp_diff {a b : ℝ} (h : |a-b| ≤ 1/10^34) :
    ‖Complex.exp (a*I) - Complex.exp (b*I)‖ ≤ 2/10^34 := by
  let t := ((a-b:ℝ):ℂ)*I
  have hv : ‖t‖ ≤ 1/10^34 := by
    simpa only [t,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one] using h
  have he : Complex.exp (a*I) - Complex.exp (b*I) =
      Complex.exp (b*I) * (Complex.exp t-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,
      show (b:ℂ)*I+t=(a:ℂ)*I by unfold t;push_cast;ring]
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hm := Complex.norm_exp_sub_one_le (hv.trans (by norm_num))
  linarith

lemma angle {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 512)
    {u : ℤ} (hu : safe u) {L : ℤ} (hL : 0 ≤ L) (he : L = rawLog n) :
    ‖value (rot (-(u*L)) (T*S)) - Complex.exp (((-(ord u*Real.log n):ℝ):ℂ)*I)‖ ≤ 3/10^34 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hf : Real.log n ≤ 6.3 := by
    have ht : (n:ℝ) ≤ 2^9 := by exact_mod_cast hn'
    apply (Real.log_le_log hn0 ht).trans
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hv : |(L:ℝ)/Q-Real.log n| ≤ 1/10^37 := he ▸ log_error hn hn'
  have heq : (((-(u*L):ℤ):ℝ)/((T*S:ℤ):ℝ)) = -(ord u*((L:ℝ)/Q)) := by
    unfold ord P Q
    push_cast
    ring
  have hp : 0 ≤ (L:ℝ)/Q := div_nonneg (by exact_mod_cast hL) q_pos.le
  have hb : |-(ord u*((L:ℝ)/Q))| ≤ 7000 := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg hu.1.le hp)]
    exact (mul_le_mul hu.2 (by linarith [(abs_le.mp hv).2] : (L:ℝ)/Q ≤ 7) hp
      (by norm_num)).trans (by norm_num)
  have ht := rot_error (-(u*L)) (T*S) (by norm_num [T,S]) (heq.symm ▸ hb)
  rw [heq] at ht
  have hi : |-(ord u*(L/Q)) - -(ord u*Real.log n)| ≤ 1/10^34 := by
    rw [show -(ord u*((L:ℝ)/Q)) - -(ord u*Real.log n) =
      -(ord u*((L:ℝ)/Q-Real.log n)) by ring,abs_neg,abs_mul,abs_of_pos hu.1]
    exact (mul_le_mul hu.2 hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hz := exp_diff hi
  have hd := dist_triangle (value (rot (-(u*L)) (T*S)))
    (Complex.exp (((-(ord u*((L:ℝ)/Q)):ℝ):ℂ)*I)) (Complex.exp (((-(ord u*Real.log n):ℝ):ℂ)*I))
  simp only [dist_eq_norm] at hd
  linarith only [hd,hz,ht]

lemma bridge {x y z : ℂ} {a b : ℝ} (h₁ : ‖x-y‖ ≤ a)
    (h₂ : ‖y-z‖ ≤ b) : ‖x-z‖ ≤ a+b := by
  simpa only [dist_eq_norm] using (dist_triangle x y z).trans
    (show dist x y + dist y z ≤ a+b by rw [dist_eq_norm,dist_eq_norm];exact add_le_add h₁ h₂)

lemma atom_error {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 512)
    {u : ℤ} (hu : safe u) {L B : ℤ} (hL : 0 ≤ L) (he : L = rawLog n)
    (hb : 0 < B) (hl : (n:ℤ)*B^2 ≤ S^2) (hh : S^2 < n*(B+1)^2) :
    ‖value (atom u L B)-term u n‖ ≤ 1/10^30 := by
  let w := Complex.exp (((-(ord u*Real.log n):ℝ):ℂ)*I)
  let z := rot (-(u*L)) (T*S)
  let a := ((B:ℝ)/Q:ℝ)
  have ha : ‖value (atom u L B) - value z * (a:ℂ)‖ ≤ 2/Q :=
    rat_error _ _ _ (by norm_num [S])
  obtain ⟨h₁,h₂,h₃⟩ := inverse_sqrt hn hb hl hh
  have hz : ‖value z * (a:ℂ) - w * (a:ℂ)‖ ≤ 3/10^34 := by
    rw [← sub_mul,norm_mul,Complex.norm_of_nonneg h₁]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans (angle hn hn' hu hL he)
  have hw : ‖w * (a:ℂ) - term u n‖ ≤ 1/Q := by
    rw [term_eq hn]
    change ‖w*(a:ℂ)-w*((1/Real.sqrt n:ℝ):ℂ)‖ ≤ _
    rw [← mul_sub,← ofReal_sub,norm_mul,show ‖w‖ = 1 from norm_exp_ofReal_mul_I _,
      one_mul,norm_real,Real.norm_eq_abs]
    exact h₃
  exact (bridge (bridge ha hz) hw).trans (by norm_num [q_val])

lemma times_prec {z w : Pt} {x y : ℂ} {a b : ℝ} (ha : ‖value z-x‖ ≤ a)
    (hb : ‖value w-y‖ ≤ b) :
    ‖value (times z w)-x*y‖ ≤ 2/Q + (a*‖value w‖ + ‖x‖*b) := by
  apply (bridge (times_error z w) ?_)
  rw [show value z * value w-x*y = (value z-x)*value w+x*(value w-y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

lemma term_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℤ) :
    term u (m*n) = term u m * term u n := by
  have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [term, term,term,cpow_def_of_ne_zero (by exact_mod_cast (Nat.mul_pos hm hn).ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hm.ne'),cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.exp_add,← ofReal_natCast,← ofReal_log (by positivity),Nat.cast_mul,
    Real.log_mul h₀ h₁, ofReal_add, ofReal_log (by positivity),ofReal_log (by positivity),
    ofReal_natCast,ofReal_natCast,add_mul]

def budget (n : ℕ) : ℝ := (n:ℝ)^2/10^30

lemma combine_term {u : ℤ} {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hij : i*j ≤ 512) {z w : Pt}
    (ha : ‖value z-term u i‖ ≤ budget i) (hb : ‖value w-term u j‖ ≤ budget j) :
    ‖value (times z w)-term u (i*j)‖ ≤ budget (i*j) := by
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  have h₁ : 2*(i:ℝ) ≤ i*j := by exact_mod_cast (show 2*i ≤ i*j by
    rw [mul_comm 2];exact Nat.mul_le_mul_left _ hj)
  have h₂ : 2*(j:ℝ) ≤ i*j := by exact_mod_cast Nat.mul_le_mul_right j hi
  have h₃ : (i:ℝ)*j ≤ 512 := by exact_mod_cast hij
  have h₄ : (4:ℝ) ≤ i*j := by exact_mod_cast Nat.mul_le_mul hi hj
  have hcap : budget j ≤ 1 := by
    unfold budget
    have hm : (j:ℝ) ≤ 512 := by linarith
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (by positivity)).trans (by norm_num)
  have hw : ‖value w‖ ≤ 2 := by
    linarith only [(le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans hb),term_norm hj' u,hcap]
  rw [term_mul hi' hj']
  apply (times_prec ha hb).trans
  have h₅ := mul_le_mul_of_nonneg_left hw (show 0 ≤ budget i by unfold budget;positivity)
  have h₆ := mul_le_mul_of_nonneg_right (term_norm hi' u) (show 0 ≤ budget j by unfold budget;positivity)
  unfold budget at *
  rw [q_val,Nat.cast_mul]
  linarith only [h₅,h₆,pow_le_pow_left₀ (by positivity) h₁ 2,
    pow_le_pow_left₀ (by positivity) h₂ 2,pow_le_pow_left₀ (by norm_num) h₄ 2]

def validCache (u : ℤ) (v : List Pt) (n : ℕ) :=
  ∀ j, j < n → ‖value (v.getD j zero) - term u (n-j)‖ ≤ budget (n-j)

lemma step_term {u : ℤ} (hu : safe u) {v : List Pt} {n : ℕ} (hn : n+1 ≤ 512)
    (h : validCache u v n) {s : Step} (hs : instruction (n+1) s = true) :
    ‖value (read u v s) - term u (n+1)‖ ≤ budget (n+1) := by
  cases s with
  | unit =>
    have h0 : n = 0 := by simpa [instruction] using hs
    subst n
    rw [read,term,show value (S,0)=1 by
      apply Complex.ext
      · exact div_self q_pos.ne'
      · simp [value]]
    simp [budget]
  | atom L B =>
    simp only [instruction,decide_eq_true_eq] at hs
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hs
    refine (atom_error h1 h2 hu h3 h4 h5 h6 h7).trans ?_
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast h1 : (1:ℝ)≤↑(n+1:ℕ))) (by positivity)
  | mul i j =>
    simp only [instruction,decide_eq_true_eq,Nat.add_sub_cancel] at hs
    obtain ⟨hi,hj,h1,h2,h3⟩ := hs
    have hh := combine_term h1 h2 (h3.le.trans hn) (h i (by omega)) (h j (by omega))
    rwa [h3] at hh

lemma cache {u : ℤ} (hu : safe u) {xs : List Step} (hn : xs.length ≤ 512)
    (h : validate xs = true) : validCache u (series u xs).1 xs.length := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons s xs ih =>
    rw [validate, Bool.and_eq_true] at h
    rw [List.length_cons] at hn
    specialize ih (by omega) h.2
    simp only [series,strict_pt,List.length_cons]
    intro j hj
    cases j with
    | zero => simpa only [List.getD_cons_zero,Nat.sub_zero] using step_term hu hn ih h.1
    | succ j =>
      rw [List.getD_cons_succ,Nat.add_sub_add_right]
      exact ih j (by omega)

def mainSum (u : ℤ) (n : ℕ) := ∑ i ∈ Icc 1 n, term u i

lemma mainSum_error {u : ℤ} (hu : safe u) {xs : List Step} (hn : xs.length ≤ 512)
    (h : validate xs = true) :
    ‖value (series u xs).2 - mainSum u xs.length‖ ≤ xs.length * budget 512 := by
  induction xs with
  | nil => simp [series,mainSum]
  | cons s xs ih =>
    rw [validate,Bool.and_eq_true] at h
    rw [List.length_cons] at hn
    have hc := cache hu (by omega : xs.length ≤ 512) h.2
    have hp := step_term hu hn hc h.1
    specialize ih (by omega) h.2
    have ht : budget (xs.length+1) ≤ budget 512 := by unfold budget;gcongr
    have he : mainSum u (xs.length+1) = term u (xs.length+1)+mainSum u xs.length := by
      rw [mainSum,sum_Icc_succ_top (by omega),add_comm,mainSum]
    simp only [series,strict_pt,value_plus,List.length_cons,he]
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add (hp.trans ht) ih).trans_eq (by ring)

lemma endpoint_error {u : ℤ} (hu : safe u) {xs : List Step} (hn : xs.length = 512)
    (h : validate xs = true) :
    ‖value ((series u xs).1.headD zero) - term u 512‖ ≤ budget 512 := by
  have hh := cache hu hn.le h 0 (by omega)
  rw [hn,Nat.sub_zero] at hh
  cases e : (series u xs).1 <;> rw [e] at hh <;> exact hh

def fac (u : ℤ) (j : ℕ) := (critical u+j)/512
def normalized (u : ℤ) (j : ℕ) := (ascPochhammer ℂ j).eval (critical u)/(512:ℂ)^j

lemma norm_crit {u : ℤ} (hu : safe u) {j : ℕ} (hj : j ≤ 41) :
    ‖critical u+j‖ ≤ 1050 := by
  have hj' : (j:ℝ) ≤ 41 := by exact_mod_cast hj
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [critical,add_re,add_im,G018Phase.line_re,G018Phase.line_im,natCast_re,natCast_im,
    add_zero,abs_of_pos hu.1,abs_of_pos (by positivity : (0:ℝ)<1/2+j)]
  linarith [hu.2]

lemma fac_bound {u : ℤ} (hu : safe u) {j : ℕ} (hj : j ≤ 41) :
    ‖fac u j‖ ≤ 1050/512 := by
  have h : ‖(512:ℂ)‖ = 512 := by norm_num
  rw [fac,norm_div,h]
  exact div_le_div_of_nonneg_right (norm_crit hu hj) (by norm_num)

lemma factor_step (u : ℤ) (j : ℕ) :
    normalized u (j+1) = normalized u j * fac u j := by
  rw [normalized,normalized,fac,ascPochhammer_succ_eval,pow_succ,mul_div_mul_comm]

lemma rising_bound {u : ℤ} (hu : safe u) {j : ℕ} (hj : j ≤ 41) :
    ‖normalized u j‖ ≤ (1050/512)^j := by
  induction j with
  | zero => simp [normalized]
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    rw [factor_step,norm_mul,pow_succ]
    exact mul_le_mul (ih h) (fac_bound hu h) (norm_nonneg _) (by positivity)

lemma ratio_error (u : ℤ) (j : ℕ) :
    ‖value (ratio u j)-fac u j‖ ≤ 2/Q := by
  have h₁ := rounding (S*(1+2*(j:ℤ))) (2*512) (by norm_num)
  have h₂ := rounding (S*u) (T*512) (by norm_num [T])
  have hq : (0:ℝ) < S := q_pos
  have hp : (0:ℝ) < T := p_pos
  have re : (fac u j).re = ((S*(1+2*(j:ℤ)) : ℤ):ℝ)/((2*512:ℤ):ℝ)/Q := by
    rw [fac,critical,show (512:ℂ)=((512:ℝ):ℂ) by norm_num,div_ofReal_re,
      add_re,G018Phase.line_re,natCast_re]
    unfold Q
    push_cast
    field_simp
    ring
  have im : (fac u j).im = ((S*u:ℤ):ℝ)/((T*512:ℤ):ℝ)/Q := by
    rw [fac,critical,show (512:ℂ)=((512:ℝ):ℂ) by norm_num,div_ofReal_im,
      add_im,G018Phase.line_im,natCast_im,add_zero]
    unfold ord Q P
    push_cast
    field_simp
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,re,im]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem rising_error {u : ℤ} (hu : safe u) {j : ℕ} (hj : j ≤ 41) :
    ‖value (rising u j) - normalized u j‖ ≤ 4*5^j/Q := by
  have hq := q_pos
  induction j with
  | zero =>
    have hs : value (S,0) = 1 := Complex.ext (div_self q_pos.ne') (by simp [value])
    simp only [rising,hs,normalized,ascPochhammer_zero,Polynomial.eval_one,pow_zero,div_one,sub_self,norm_zero]
    positivity
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    have hp : ‖value (ratio u j)‖ ≤ 3 := by
      have ht := (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (ratio_error u j))
      rw [q_val] at ht
      linarith only [fac_bound hu h,ht]
    rw [rising,strict_pt,factor_step]
    apply (times_prec (ih h) (ratio_error u j)).trans
    have hh : ‖normalized u j‖ ≤ 5^j := (rising_bound hu h).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    apply le_trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_right hh (by positivity))))
    rw [pow_succ]
    field_simp
    linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤5) (n:=j)]

def beta (j : ℕ) : ℚ := bernoulli (2*j) / (2*j).factorial

def sufficient (p : ℤ × ℤ) (q : ℚ) : Prop :=
  0 < p.2 ∧ (p.1:ℚ)/p.2 = q ∧ |q| ≤ 1

def GoodPairs : List (ℤ × ℤ) → Prop
  | [] => True
  | q::qs => sufficient q (beta (qs.length+1)) ∧ GoodPairs qs

def exactSeries (u : ℤ) (m : ℕ) :=
  ∑ k ∈ Icc 1 m, (beta k : ℂ) * normalized u (2*k-1)

theorem coeff_error {u : ℤ} (hu : safe u) {j : ℕ} (hj : j < 20)
    {r : ℤ × ℤ} (hr : sufficient r (beta (j+1))) :
    ‖value (coeff u j r) - (beta (j+1) : ℂ)*normalized u (2*j+1)‖ ≤ 1/10^26 := by
  have hc : ((beta (j+1):ℝ):ℂ) = (beta (j+1):ℂ) := by norm_cast
  have hq : (r.1:ℝ)/r.2 = (beta (j+1):ℝ) := by exact_mod_cast hr.2.1
  have hq' : |(beta (j+1):ℝ)| ≤ 1 := by exact_mod_cast hr.2.2
  have h₁ := rat_error (rising u (2*j+1)) r.1 r.2 hr.1
  rw [hq,hc] at h₁
  have h₂ : ‖(beta (j+1):ℂ)‖ ≤ 1 := by rw [← hc,norm_real,Real.norm_eq_abs];exact hq'
  have he : 2*j+1 ≤ 41 := by omega
  have h₃ := rising_error hu he
  have h₄ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg (beta (j+1):ℂ))
  have h₅ : ‖value (rising u (2*j+1))*(beta (j+1):ℂ) -
      (beta (j+1):ℂ)*normalized u (2*j+1)‖ ≤ 4*5^41/Q := by
    rw [mul_comm (beta (j+1):ℂ),← sub_mul,norm_mul]
    exact (h₄.trans (mul_le_of_le_one_right (by rw [q_val];positivity) h₂)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) he) (by norm_num)) q_pos.le)
  exact (bridge h₁ h₅).trans (by norm_num [q_val])

lemma adjust_error {u : ℤ} (hu : safe u) {b : List (ℤ × ℤ)} (hb : GoodPairs b)
    (hm : b.length ≤ 20) :
    ‖value (adjust u b) - exactSeries u b.length‖ ≤ b.length*(1/10^26) := by
  induction b with
  | nil => simp [adjust,exactSeries]
  | cons q b ih =>
    rw [GoodPairs] at hb
    rw [List.length_cons] at hm
    have hc := coeff_error hu (by omega : b.length < 20) hb.1
    specialize ih hb.2 (by omega)
    rw [List.length_cons,adjust,value_plus,exactSeries,sum_Icc_succ_top (by omega),
      show 2*(b.length+1)-1=2*b.length+1 by omega,add_sub_add_comm]
    apply (norm_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add ih hc).trans_eq (by ring)

def principal (u : ℤ) := (512:ℂ)/(critical u-1)

lemma principal_eq (u : ℤ) :
    principal u = ⟨(-1024*P^2)/(P^2+4*(u:ℝ)^2),(-2048*P*u)/(P^2+4*(u:ℝ)^2)⟩ := by
  have hp := p_pos
  have hd : 0 < P^2+4*(u:ℝ)^2 := by positivity
  have ne : critical u - 1 ≠ 0 := by
    intro e
    have he := congrArg Complex.re e
    rw [sub_re,critical,G018Phase.line_re,one_re,zero_re] at he
    norm_num at he
  rw [principal,div_eq_iff ne]
  apply Complex.ext <;>
    simp [mul_re,mul_im,sub_re,sub_im,critical,G018Phase.line_re,G018Phase.line_im,ord] <;>
    field_simp <;> ring

lemma pole_error (u : ℤ) : ‖value (pole u)-principal u‖ ≤ 2/Q := by
  have hp : (0:ℤ) < T := by norm_num [T]
  have hs : (0:ℝ) < S := q_pos
  have hp' : (0:ℝ) < T := p_pos
  have hd : 0 < T^2+4*u^2 := by positivity
  have ha := rounding (S*(-1024*T^2)) _ hd
  have hb := rounding (S*(-2048*T*u)) _ hd
  have he₁ : ((S*(-1024*T^2):ℤ):ℝ)/((T^2+4*u^2:ℤ):ℝ)/Q =
      (-1024*P^2)/(P^2+4*(u:ℝ)^2) := by
    unfold P Q
    push_cast
    field_simp
  have he₂ : ((S*(-2048*T*u):ℤ):ℝ)/((T^2+4*u^2:ℤ):ℝ)/Q =
      (-2048*P*u)/(P^2+4*(u:ℝ)^2) := by
    unfold P Q
    push_cast
    field_simp
  rw [he₁] at ha
  rw [he₂] at hb
  rw [principal_eq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im]
  exact (add_le_add ha hb).trans_eq (by ring)

def fullCorrection (u : ℤ) := principal u - 1/2 + exactSeries u 20

lemma adjustment_error {u : ℤ} (hu : safe u) {b : List (ℤ × ℤ)} (hb : GoodPairs b)
    (hm : b.length = 20) :
    ‖value (centerAdjustment u b)-fullCorrection u‖ ≤ 1/10^24 := by
  have h := adjust_error hu hb hm.le
  rw [hm] at h
  have he : value (-(S/2),0) = -(1/2:ℂ) := by
    apply Complex.ext
    · change ((-(S/2):ℤ):ℝ)/Q = _
      norm_num [Q,S]
    · simp [value]
  rw [centerAdjustment,value_plus,value_plus,fullCorrection,he,
      add_sub_add_comm,show value (pole u) + -(1/2:ℂ) - (principal u - 1/2) =
          value (pole u) - principal u by ring]
  exact ((norm_add_le _ _).trans (add_le_add (pole_error u) h)).trans
    (by norm_num [q_val])

def approximation (u : ℤ) := mainSum u 512 + term u 512 * fullCorrection u

lemma size_norm (z : Pt) : ‖value z‖ ≤ (size z:ℝ)/Q ∧
    (size z:ℝ)/Q ≤ 2*‖value z‖ := by
  have he : |(value z).re|+|(value z).im| = (size z:ℝ)/Q := by
    simp only [size,value,abs_div,abs_of_pos q_pos,Nat.cast_add,add_div]
    have ha (a : ℤ) : ((a.natAbs:ℕ):ℝ) = |(a:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [ha,ha]
  rw [← he]
  exact ⟨Complex.norm_le_abs_re_add_abs_im _,by
    linarith only [abs_re_le_norm (value z),abs_im_le_norm (value z)]⟩

theorem tested_error {u : ℤ} (hu : safe u) {v : List Step} (hv : validate v = true)
    (hlen : v.length = 512) {b : List (ℤ × ℤ)} (hb : GoodPairs b) (hn : b.length = 20)
    (ha : (size (centerAdjustment u b):ℤ) ≤ 100*S) :
    ‖value (approx v b u) - approximation u‖ ≤ 1/10^20 := by
  have ht := mainSum_error hu hlen.le hv
  rw [hlen] at ht
  have hp := times_prec (endpoint_error hu hlen hv) (adjustment_error hu hb hn)
  have h₁ : ‖value (centerAdjustment u b)‖ ≤ 100 :=
    (size_norm _).1.trans ((div_le_iff₀ q_pos).mpr (by unfold Q; exact_mod_cast ha))
  have h₂ : 0 ≤ budget 512 := by unfold budget; positivity
  rw [approx,value_plus,approximation,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add ht hp).trans
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h₁ h₂)
    (mul_le_mul_of_nonneg_right (term_norm (n:=512) (by decide) u) (by positivity))))).trans ?_
  norm_num [budget,q_val]

theorem near_far {u : ℤ} (hu : safe u) (hu' : safe (u+10^10))
    {v : List Step} (hv : validate v = true) (hlen : v.length = 512)
    {b : List (ℤ × ℤ)} (hb : GoodPairs b) (hn : b.length = 20)
    (hc : test v b u = true) :
    ‖approximation u‖ ≤ 2/10^17 ∧ 9/10^16 ≤ ‖approximation (u+10^10)‖ := by
  rw [test,decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have a := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (tested_error hu hv hlen hb hn h₀))
  have a' := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (tested_error hu' hv hlen hb hn h₁))
  have q := q_pos
  have h4 : (size (approx v b u):ℝ)/Q ≤ 1/10^17 := by
    rw [div_le_div_iff₀ q (by norm_num),one_mul]
    unfold Q
    exact_mod_cast h₂
  have h5 : 2/10^15 ≤ (size (approx v b (u+10^10)):ℝ)/Q := by
    rw [div_le_div_iff₀ (by norm_num) q]
    unfold Q
    exact_mod_cast h₃
  constructor
  · linarith only [a.1,(size_norm _).1.trans h4]
  · linarith only [a'.2,h5.trans (size_norm _).2]

-- Candidate rational values are checked against the defining convolution.
def tab : List ℚ := [(1/1), (-1/2), (1/6), (0/1), (-1/30), (0/1), (1/42), (0/1), (-1/30), (0/1), (5/66), (0/1), (-691/2730), (0/1), (7/6), (0/1), (-3617/510), (0/1), (43867/798), (0/1), (-174611/330), (0/1), (854513/138), (0/1), (-236364091/2730), (0/1), (8553103/6), (0/1), (-23749461029/870), (0/1), (8615841276005/14322), (0/1), (-7709321041217/510), (0/1), (2577687858367/6), (0/1), (-26315271553053477373/1919190), (0/1), (2929993913841559/6), (0/1), (-261082718496449122051/13530), (0/1), (1520097643918070802691/1806)]
def num (j : ℕ) := tab.getD j 0

def lhs (v : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range (n+1), ((i + (n-i)).choose (n-i):ℚ) / (((n-i:ℕ):ℚ)+1) * v i

lemma lhs_real (n : ℕ) : lhs bernoulli n = if n = 0 then 1 else 0 := by
  have h := bernoulli_spec' n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

def fastLhs (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | j+1 => fastLhs n j + ((n.factorial/((n-j).factorial * j.factorial):ℕ):ℚ) /
            (((n-j:ℕ):ℚ)+1) * num j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem audit_tab : ∀ n : Fin 43, fastLhs n (n.val+1) = if n.val = 0 then 1 else 0 := by
  decide +kernel


lemma lhs_table (n : ℕ) (hn : n < 43) :
    lhs num n = if n = 0 then 1 else 0 := by
  have h : ∀ k : ℕ, k ≤ n+1 → fastLhs n k =
      ∑ i ∈ range k, ((i + (n-i)).choose (n-i):ℚ) / (((n-i:ℕ):ℚ)+1) * num i := by
    intro k hk
    induction k with
    | zero => simp [fastLhs]
    | succ j ih =>
      have h' : j ≤ n := by omega
      rw [fastLhs,ih (by omega),sum_range_succ,Nat.add_sub_of_le h',
        Nat.choose_eq_factorial_div_factorial (Nat.sub_le n j),Nat.sub_sub_self h']
  rw [lhs,← h (n+1) le_rfl]
  exact audit_tab ⟨n,hn⟩

theorem verified_bernoulli (n : ℕ) (hn : n < 43) : bernoulli n = num n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e := (lhs_real n).trans (lhs_table n hn).symm
    rw [lhs,lhs,sum_range_succ,sum_range_succ] at e
    have he : (∑ i ∈ range n, ((i + (n-i)).choose (n-i):ℚ) / (((n-i:ℕ):ℚ)+1) * bernoulli i) =
        ∑ i ∈ range n, ((i + (n-i)).choose (n-i):ℚ) / (((n-i:ℕ):ℚ)+1) * num i := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hn)]
    rw [he] at e
    simpa using add_left_cancel e

def checkCoeff : List (ℤ × ℤ) → Bool
  | [] => true
  | q::qs =>
    let j := 2*(qs.length+1)
    let v := num j / (j.factorial:ℚ)
    decide (j ≤ 42 ∧ 0 < q.2 ∧ (q.1:ℚ)/q.2 = v ∧ |v| ≤ 1) && checkCoeff qs

lemma check_to_good {b : List (ℤ × ℤ)} (h : checkCoeff b = true) : GoodPairs b := by
  induction b with
  | nil => trivial
  | cons q b ih =>
    simp only [checkCoeff,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [GoodPairs]
    refine ⟨?_,ih h.2⟩
    rw [beta,verified_bernoulli _ (Nat.lt_succ_of_le h.1.1)]
    exact h.1.2

set_option maxRecDepth 16384 in
theorem actual_coeffs : GoodPairs bern := check_to_good (by decide +kernel)

theorem number_coeffs : bern.length = 20 := by decide +kernel

theorem beta21 : beta 21 =
    (1520097643918070802691:ℚ) / 1806 / ((42:ℕ).factorial:ℚ) := by
  rw [beta,verified_bernoulli _ (by decide)]
  decide +kernel

#print axioms actual_coeffs
#print axioms beta21

lemma critical_ne (u : ℤ) : critical u ≠ 1 := by
  intro h
  have he := congrArg Complex.re h
  rw [critical,G018Phase.line_re,one_re] at he
  norm_num at he

lemma beta_cast (j : ℕ) : (beta j : ℂ) =
    ((bernoulli (2*j):ℝ):ℂ) / (((2*j).factorial:ℝ):ℂ) := by
  rw [beta]
  push_cast
  rfl

lemma zeta_pochhammer (u : ℤ) (k : ℕ) :
    term u 512*((beta k:ℂ)*normalized u (2*k-1)) =
      ((bernoulli (2*k):ℝ) / ((2*k).factorial:ℝ) : ℂ) *
        (ascPochhammer ℂ (2*k-1)).eval (critical u) *
        ((512:ℕ):ℂ)^(-critical u - ((2*k-1:ℕ):ℂ)) := by
  rw [term,beta_cast,normalized,Complex.cpow_sub _ _ (by norm_num : ((512:ℕ):ℂ)≠0),
    Complex.cpow_natCast]
  norm_num only [Nat.cast_ofNat]
  ring

lemma front (u : ℤ) :
    mainSum u 512 = (∑ n ∈ Ico 1 (512:ℕ), (n:ℂ)^(-critical u)) + term u 512 := by
  have eq : Icc 1 512 = insert (512:ℕ) (Ico 1 512) := by
    ext k
    rw [mem_Icc,mem_insert,mem_Ico]
    omega
  rw [mainSum,eq,sum_insert (by simp),add_comm]
  rfl

theorem full_EM (u : ℤ) :
    approximation u = zetaApproximant (critical u) 20 512 := by
  have hp : ((512:ℕ):ℂ)^(1-critical u) = (512:ℂ) * term u 512 := by
    rw [term,sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num : ((512:ℕ):ℂ)≠0),Complex.cpow_one]
    norm_num
  rw [approximation,front,fullCorrection,mul_add (term u 512),exactSeries,Finset.mul_sum,
    zetaApproximant,hp,principal]
  simp only [zeta_pochhammer]
  change _ = _ + _ + term u 512 / 2 + _
  ring

theorem normalized_tail (u : ℤ) :
    ((bernoulli (2*20+2) : ℝ) / ((2*20+2).factorial : ℝ) : ℂ) *
      (ascPochhammer ℂ (2*20+1)).eval (critical u) *
        ((512:ℕ):ℂ)^(-critical u - ((2*20+1:ℕ):ℂ)) =
      term u 512 * ((beta 21:ℂ)*normalized u 41) := by
  exact (zeta_pochhammer u 21).symm

lemma coeff42_bound : ‖(beta 21:ℂ)‖ ≤ (1:ℝ)/10^33 := by
  rw [beta21]
  norm_num [Nat.factorial,norm_div]

lemma bound_tail {u : ℤ} (hu : safe u) :
    zetaRemainderBound (critical u) 20 512 ≤ 1/10^18 := by
  unfold zetaRemainderBound
  rw [normalized_tail,critical,G018Phase.line_re]
  change ‖critical u+((41:ℕ):ℂ)‖ / (1/2 + ((41:ℕ):ℝ)) *
    ‖term u 512*((beta 21:ℂ)*normalized u 41)‖ ≤ _
  have h₁ := norm_crit hu (j:=41) (by decide)
  have h₂ := rising_bound hu (j:=41) (by decide)
  have hp : ‖critical u+((41:ℕ):ℂ)‖ / (1/2 + ((41:ℕ):ℝ)) ≤ 26 := by
    rw [div_le_iff₀ (by positivity)]
    exact h₁.trans (by norm_num)
  rw [norm_mul,norm_mul]
  exact (mul_le_mul hp (mul_le_mul (term_norm (n:=512) (by decide) u)
    (mul_le_mul coeff42_bound h₂ (norm_nonneg _) (by norm_num)) (by positivity) zero_le_one)
    (by positivity) (by norm_num)).trans (by norm_num)

lemma zeta_error {u : ℤ} (hu : safe u) :
    ‖riemannZeta (critical u) - approximation u‖ ≤ 1/10^18 := by
  have hc : -(2*(20:ℕ)+1:ℝ)<(critical u).re := by rw [critical,G018Phase.line_re];norm_num
  rw [riemannZeta_eq_approximant_add_remainder _ 20 512 (by decide) hc (critical_ne u),
    full_EM,add_sub_cancel_left]
  exact (norm_zetaRemainder_le _ _ _ (by decide) hc).trans (bound_tail hu)

theorem two_points {u : ℤ} (hu : safe u) (hv : safe (u+10^10))
    (hh : validate ops = true) (hl : ops.length = 512)
    (h : test ops bern u = true) :
    ‖riemannZeta (critical u)‖ ≤ 1/10^16 ∧
    5/10^16 ≤ ‖riemannZeta (critical (u+10^10))‖ := by
  obtain ⟨ha,hb⟩ := near_far hu hv hh hl actual_coeffs number_coeffs h
  have hc := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (zeta_error hu))
  have hd := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (zeta_error hv))
  constructor <;> linarith only [ha,hb,hc.2,hd.1]

end
end G018Zero
#print axioms G018Zero.two_points

/-!
# A local zero test using a center and one comparison point

Two applications of the Schwarz lemma control the variation of the
divided difference without the use of a table of derivatives. The last
step is the maximum modulus principle for the reciprocal.
OpenAI GPT-6 with Codex.
-/
namespace G018Disk
noncomputable section
open Complex G018Phase Metric Set

theorem first_bound {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c (1/4)))
    (b : ∀ z ∈ ball c (1/4), ‖f z‖ ≤ M) :
    ∀ z ∈ ball c (1/4), ‖dslope f c z‖ ≤ 8*M := by
  have hv : MapsTo f (ball c (1/4)) (closedBall (f c) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [b z hz,b c (mem_ball_self (by norm_num))])
  intro z hz
  exact (Complex.norm_dslope_le_div_of_mapsTo_ball hf hv hz).trans_eq (by ring)

def rho : ℝ := 1/10^14
lemma rho_pos : 0 < rho := by norm_num [rho]
lemma rho_lt : rho < 1/4 := by norm_num [rho]

lemma scale_dslope (f : ℂ → ℂ) (c z : ℂ) :
    ‖f z - f c‖ = dist z c * ‖dslope f c z‖ := by
  rw [← sub_smul_dslope f c z,norm_smul,dist_eq_norm]

theorem centered {f : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableOn ℂ f (ball c (1/4)))
    (b : ∀ z ∈ ball c (1/4), ‖f z‖ ≤ 5000) {z : ℂ} (hz : dist z c = rho) :
    |‖f z - f c‖ - rho*‖dslope f c c‖| ≤ 1/10^20 := by
  have hdf := (Complex.differentiableOn_dslope (f:=f)
    (ball_mem_nhds c (by norm_num : (0:ℝ)<1/4))).mpr hf
  have hh := first_bound hdf (first_bound hf b) z
    (show z ∈ ball c (1/4) from hz.trans_lt rho_lt)
  have h₀ := abs_norm_sub_norm_le (dslope f c z) (dslope f c c)
  rw [scale_dslope (dslope f c),hz] at h₀
  rw [scale_dslope,hz,← mul_sub,abs_mul,abs_of_pos rho_pos]
  exact (mul_le_mul_of_nonneg_left (h₀.trans
    (mul_le_mul_of_nonneg_left hh rho_pos.le)) rho_pos.le).trans (by norm_num [rho])

theorem disk_test {f : ℂ → ℂ} {c y : ℂ}
    (hf : DifferentiableOn ℂ f (ball c (1/4)))
    (b : ∀ z ∈ ball c (1/4), ‖f z‖ ≤ 5000)
    (hc : ‖f c‖ ≤ 1/10^16) (hy : dist y c = rho) (hv : 5/10^16 ≤ ‖f y‖) :
    ∃ w ∈ closedBall c rho, f w = 0 := by
  have hc' := mem_closedBall_self (x:=c) rho_pos.le
  have border : ∀ z ∈ frontier (ball c rho), 2/10^16 ≤ ‖f z‖ := by
    intro z hz
    rw [frontier_ball c rho_pos.ne',mem_sphere] at hz
    have hh₀ := abs_le.mp (centered hf b hz)
    have hh₁ := abs_le.mp (centered hf b hy)
    have ht := (le_abs_self _).trans (abs_norm_sub_norm_le (f y) (f c))
    linarith only [hc,hv,hh₀.1,hh₁.2,ht,norm_sub_le (f z) (f c)]
  by_contra! bad
  have hh : DifferentiableOn ℂ (fun z => (f z)⁻¹) (closedBall c rho) :=
    (hf.mono (closedBall_subset_ball rho_lt)).inv bad
  have hd : DiffContOnCl ℂ (fun z => (f z)⁻¹) (ball c rho) :=
    DifferentiableOn.diffContOnCl (by rw [closure_ball c rho_pos.ne']; exact hh)
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f:=fun z => (f z)⁻¹) (C:=(2/10^16)⁻¹) isBounded_ball hd
    (fun z hz => by rw [norm_inv]; exact (inv_le_inv₀ (by linarith [border z hz] : 0 < ‖f z‖) (by norm_num : (0:ℝ)<2/10^16)).mpr (border z hz)
      ) (subset_closure (mem_ball_self rho_pos))
  rw [norm_inv] at hm
  have h := (inv_le_inv₀ (norm_pos_iff.mpr (bad c hc')) (by norm_num : (0:ℝ)<2/10^16)).mp hm
  linarith

lemma on_domain {x : ℝ} {z : ℂ} (hz : z ∈ ball (line x) (1/4)) :
    1/4 < z.re ∧ z.re < 3/4 := by
  rw [mem_ball,dist_eq_norm] at hz
  have h := abs_lt.mp ((abs_re_le_norm (z-line x)).trans_lt hz)
  rw [sub_re,line_re] at h
  constructor <;> linarith

lemma avoid_one {x : ℝ} {z : ℂ} (hz : z ∈ ball (line x) (1/4)) : z ≠ 1 := by
  intro h
  have hm := (on_domain hz).2
  rw [h,one_re] at hm
  norm_num at hm

lemma zeta_shape (x : ℝ) :
    DifferentiableOn ℂ riemannZeta (ball (line x) (1/4)) :=
  fun _ hz => (differentiableAt_riemannZeta (avoid_one hz)).differentiableWithinAt

lemma zeta_bound {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1000) :
    ∀ z ∈ ball (line x) (1/4), ‖riemannZeta z‖ ≤ 5000 := by
  intro z hz
  obtain ⟨ha,hb⟩ := on_domain hz
  have hx : ‖line x‖ ≤ 1001 :=
    (norm_le_abs_re_add_abs_im _).trans (by rw [line_re,line_im,abs_of_pos h0];norm_num;linarith)
  have hs : ‖z‖ ≤ 1002 := by
    have ht := (le_abs_self _).trans ((abs_norm_sub_norm_le z (line x)).trans
      (le_of_lt (show ‖z-line x‖ < 1/4 by rwa [← dist_eq_norm])))
    linarith
  have hp : 1/4 ≤ ‖z-1‖ := by
    have ht := (abs_le.mp (abs_re_le_norm (z-1))).1
    rw [sub_re,one_re] at ht
    linarith
  have hq : ‖1/(z-1)‖ ≤ 4 := by
    rw [norm_div,norm_one,div_le_iff₀ (by linarith : 0 < ‖z-1‖)]
    linarith
  have hr : ‖z‖/z.re ≤ 4008 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  apply (norm_riemannZeta_le z (mem_zetaAbelContinuationDomain_of_re
    (avoid_one hz) (by unfold zetaAbelContinuationReLower;linarith))).trans
  linarith

/-- One root lies within the stated vertical distance of the center.
No estimate for the phase of the gamma factor is used. -/
theorem isolate (hRH : RiemannHypothesis) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1000)
    (hc : ‖riemannZeta (line x)‖ ≤ 1/10^16)
    (hv : 5/10^16 ≤ ‖riemannZeta (line (x+rho))‖) :
    ∃ g : ℝ, |g-x| ≤ rho ∧ riemannXi (line g) = 0 := by
  have hd : dist (line (x+rho)) (line x) = rho := by
    rw [dist_eq_norm,show line (x+rho)-line x = (rho:ℂ)*I by unfold line;push_cast;ring]
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos rho_pos]
  obtain ⟨w,hw,hz⟩ := disk_test (zeta_shape x) (zeta_bound h0 h1) hc hd hv
  have hm := closedBall_subset_ball rho_lt hw
  have hr0 : 0 < w.re := lt_trans (by norm_num) (on_domain hm).1
  have hw0 : w ≠ 0 := by
    intro h
    rw [h,zero_re] at hr0
    exact lt_irrefl _ hr0
  have hxiz : riemannXi w = 0 := by
    rw [riemannXi_eq_mul_completedRiemannZeta hw0 (avoid_one hm)]
    have hc : completedRiemannZeta w = 0 :=
      (div_eq_zero_iff.mp ((riemannZeta_def_of_ne_zero hw0).symm.trans hz)).resolve_right
        (Gammaℝ_ne_zero_of_re_pos hr0)
    rw [hc,mul_zero,zero_div]
  have hr := SchoenfeldRH.riemannXi_zero_re_of_RH hRH hxiz
  refine ⟨w.im,?_,?_⟩
  · have ht := (Complex.abs_im_le_norm (w-line x)).trans (show ‖w-line x‖ ≤ rho by rwa [← dist_eq_norm])
    rwa [sub_im,line_im] at ht
  · rwa [show line w.im = w by exact Complex.ext ((line_re _).trans hr.symm) (line_im _)]

lemma line_dist (x y : ℝ) : dist (line x) (line y) = |x-y| := by
  rw [dist_eq_norm,show line x-line y=((x-y:ℝ):ℂ)*I by unfold line;push_cast;ring,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]

lemma close_slope {g : ℝ} (h0 : 0 < g) (h1 : g ≤ 1000)
    {z : ℂ} (hz : dist z (line g) ≤ 1/10^8) :
    |‖dslope riemannZeta (line g) z‖ - ‖dslope riemannZeta (line g) (line g)‖| ≤ 1/250 := by
  have hdf := (Complex.differentiableOn_dslope (f:=riemannZeta)
    (ball_mem_nhds (line g) (by norm_num : (0:ℝ)<1/4))).mpr (zeta_shape g)
  have h := first_bound hdf (first_bound (zeta_shape g) (zeta_bound h0 h1)) z
    (show z ∈ ball (line g) (1/4) from mem_ball.mpr (hz.trans_lt (by norm_num : (1:ℝ)/10^8 < 1/4)))
  apply (abs_norm_sub_norm_le _ _).trans
  rw [scale_dslope]
  exact (mul_le_mul hz h (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem far_from_double {x g t : ℝ} (h0 : 0 < g) (h1 : g ≤ 1000)
    (hg : |g-x| ≤ rho) (ht : |t-g| ≤ 1/10^8)
    (hz : riemannZeta (line g) = 0)
    (hv : 5/10^16 ≤ ‖riemannZeta (line (x+rho))‖) :
    dslope riemannZeta (line g) (line t) ≠ 0 := by
  have h₁ : dist (line (x+rho)) (line g) ≤ 2*rho := by
    rw [line_dist,abs_le]
    constructor <;> linarith [(abs_le.mp hg).1,(abs_le.mp hg).2]
  have h₂ := abs_le.mp (close_slope h0 h1 (h₁.trans (by norm_num [rho])))
  have h₃ := abs_le.mp (close_slope h0 h1 (show dist (line t) (line g) ≤ 1/10^8 by rwa [line_dist]))
  intro h
  rw [h,norm_zero] at h₃
  have hlo : ‖dslope riemannZeta (line g) (line (x+rho))‖ ≤ 1/100 :=
    by linarith only [h₂.2,h₃.1]
  have he := scale_dslope riemannZeta (line g) (line (x+rho))
  rw [hz,sub_zero] at he
  have hu := mul_le_mul h₁ hlo (norm_nonneg _) (by linarith [rho_pos])
  rw [← he] at hu
  norm_num [rho] at hu hv
  linarith

lemma nz_line (t : ℝ) : line t ≠ 0 ∧ line t ≠ 1 := by
  have hr := line_re t
  constructor <;> intro e <;> rw [e] at hr <;> norm_num at hr

lemma xi_to_zeta {g : ℝ} (hz : riemannXi (line g) = 0) : riemannZeta (line g) = 0 := by
  obtain ⟨h₀,h₁⟩ := nz_line g
  rw [riemannXi_eq_mul_completedRiemannZeta h₀ h₁] at hz
  have he : completedRiemannZeta (line g) = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right two_ne_zero)).resolve_left
      (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
  rw [riemannZeta_def_of_ne_zero h₀,he,zero_div]

lemma gamma_nonzero (t : ℝ) : Gammaℝ (line t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [line_re];norm_num)

lemma continuous_gamma (t : ℝ) : ContinuousAt (fun s => Gammaℝ (line s)) t := by
  simp only [Gammaℝ_def]
  have hn (n : ℕ) : line t / 2 ≠ -(n:ℂ) := by
    intro e
    have h := congrArg Complex.re e
    norm_num [line_re] at h
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply ContinuousAt.mul
  · have hp : ((Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [cpow_def_of_ne_zero hp]
    unfold line
    fun_prop
  · exact (Complex.continuousAt_Gamma _ hn).comp (f:=fun y => line y/2)
      (by unfold line;fun_prop)

/-- A continuous quotient on the vertical line, also at the zero itself. -/
def factor (g t : ℝ) :=
  line t * (line t - 1) * (Gammaℝ (line t) * (I * dslope riemannZeta (line g) (line t))) / 2

lemma factorization {g : ℝ} (hg : riemannZeta (line g) = 0) (t : ℝ) :
    ((t-g:ℝ):ℂ)*factor g t = riemannXi (line t) := by
  have he := sub_smul_dslope riemannZeta (line g) (line t)
  rw [hg,sub_zero,smul_eq_mul,show line t - line g = ((t-g:ℝ):ℂ)*I by
    unfold line;push_cast;ring] at he
  have hz : completedRiemannZeta (line t) = riemannZeta (line t) * Gammaℝ (line t) := by
    rw [riemannZeta_def_of_ne_zero (nz_line t).1,div_mul_cancel₀ _ (gamma_nonzero t)]
  rw [factor,riemannXi_eq_mul_completedRiemannZeta (nz_line t).1 (nz_line t).2,hz,← he]
  ring

lemma cont_factor {g t : ℝ} (ht : |t-g| < 1/4) :
    ContinuousAt (factor g) t := by
  have he : Continuous line := by unfold line;fun_prop
  have hd := (Complex.differentiableOn_dslope (f:=riemannZeta)
    (ball_mem_nhds (line g) (by norm_num : (0:ℝ)<1/4))).mpr (zeta_shape g)
  have hh : line t ∈ ball (line g) (1/4) := by rwa [mem_ball,line_dist]
  have ha : ContinuousAt (fun y => dslope riemannZeta (line g) (line y)) t :=
    (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hh)).comp he.continuousAt
  exact ((he.continuousAt.mul (he.continuousAt.sub continuousAt_const)).mul
    ((continuous_gamma t).mul (continuousAt_const.mul ha))).div_const _

open Filter Topology

lemma factor_real {g t : ℝ} (hg : riemannZeta (line g) = 0) (ht : |t-g| < 1/4) :
    (factor g t).im = 0 := by
  have hi (u : ℝ) (hu : u ≠ g) : (factor g u).im = 0 := by
    have h := xi_real u
    rw [← factorization hg u,im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hu)
  rcases eq_or_ne t g with rfl|hne
  · have hm : Tendsto (fun u => (factor t u).im) (𝓝[≠] t) (𝓝 (factor t t).im) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_im.continuousAt.comp (cont_factor ht))
    have eq : (fun u => (factor t u).im) =ᶠ[𝓝[≠] t] fun _ => (0:ℝ) :=
      by filter_upwards [self_mem_nhdsWithin] with u hu; exact hi u hu
    exact tendsto_nhds_unique (hm.congr' eq) tendsto_const_nhds
  exact hi _ hne

theorem sign_test (hRH : RiemannHypothesis) {x a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1000) (hl : a < x-rho) (hu : x+rho < b)
    (hw : b-a ≤ 1/10^8)
    (hc : ‖riemannZeta (line x)‖ ≤ 1/10^16)
    (hv : 5/10^16 ≤ ‖riemannZeta (line (x+rho))‖) :
    xi a * xi b < 0 := by
  obtain ⟨g,hg,hξ⟩ := isolate hRH (by linarith [rho_pos]) (by linarith [rho_pos]) hc hv
  have h1 : a < g := by linarith [(abs_le.mp hg).1]
  have h2 : g < b := by linarith [(abs_le.mp hg).2]
  have hz := xi_to_zeta hξ
  have dist (t : ℝ) (ht : t ∈ Set.Icc a b) : |t-g| ≤ 1/10^8 := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hh (t : ℝ) (ht : t ∈ Set.Icc a b) : |t-g| < 1/4 :=
    (dist t ht).trans_lt (by norm_num)
  let f : ℝ → ℝ := fun t => (factor g t).re
  have hne (t : ℝ) (ht : t ∈ Set.Icc a b) : f t ≠ 0 := by
    have hd := far_from_double (ha.trans h1) (h2.le.trans hb) hg (dist t ht) hz hv
    have ht' : factor g t ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (nz_line t).1 (sub_ne_zero.mpr (nz_line t).2))
        (mul_ne_zero (gamma_nonzero t) (mul_ne_zero I_ne_zero hd))) two_ne_zero
    exact fun e => ht' (Complex.ext e (factor_real hz (hh t ht)))
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (continuous_re.continuousAt.comp (cont_factor (hh t ht))).continuousWithinAt
  have hab := (h1.trans h2).le
  have ep : 0 < f a * f b := by
    have h₁ := hne a (Set.left_mem_Icc.mpr hab)
    have h₂ := hne b (Set.right_mem_Icc.mpr hab)
    rcases lt_or_gt_of_ne h₁ with h₁|h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂|h₂
    · exact mul_pos_of_neg_of_neg h₁ h₂
    · obtain ⟨t,ht,e⟩ := intermediate_value_Icc hab hcont
        (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨h₁.le,h₂.le⟩)
      exact (hne t ht e).elim
    · obtain ⟨t,ht,e⟩ := intermediate_value_Icc hab hcont.neg
        (show (0:ℝ) ∈ Set.Icc (-f a) (-f b) by constructor <;> linarith)
      exact (hne t ht (neg_eq_zero.mp e)).elim
    · exact mul_pos h₁ h₂
  rw [xi,xi,← factorization hz a,← factorization hz b,re_ofReal_mul,re_ofReal_mul,mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2)) ep

end
end G018Disk
#print axioms G018Disk.sign_test

namespace G018Zero
open G018Disk G018Phase

lemma close_bracket (hRH : RiemannHypothesis) {k u : ℤ}
    (hp : 0 < k) (hmax : k+1 ≤ 1000*2^32)
    (valid : validate ops = true) (count : ops.length = 512)
    (h : marked (k,u) = true) :
    xi ((k:ℝ)/2^32)*xi (((k:ℝ)+1)/2^32) < 0 := by
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,ht⟩ := h
  have ht' : (14:ℝ)*P < u := by unfold P;exact_mod_cast h₁
  have hu' : (u:ℝ)+10^10 < 1000*P := by unfold P;exact_mod_cast h₂
  have hk1 : (k:ℝ)*P < (u-10^10:ℝ)*(2^32) := by unfold P;exact_mod_cast h₃
  have hk2 : ((u:ℝ)+10^10)*2^32 < (k+1:ℝ)*P := by unfold P;exact_mod_cast h₄
  have hlo : (0:ℝ) < k := by exact_mod_cast hp
  have hhi : (k:ℝ)+1 ≤ 1000*2^32 := by exact_mod_cast hmax
  have he : ord (u+10^10) = ord u + rho := by unfold ord P T rho;push_cast;ring
  have hmin : 14 < ord u := (lt_div_iff₀ p_pos).mpr ht'
  have hupper : ord (u+10^10) < 1000 := (div_lt_iff₀ p_pos).mpr (by norm_num;norm_num at hu';exact hu')
  have hu : safe u := ⟨by linarith,by linarith [rho_pos]⟩
  have hv : safe (u+10^10) := ⟨by linarith [rho_pos],hupper.le⟩
  have hh := two_points hu hv valid count ht
  unfold critical at hh
  rw [he] at hh
  refine sign_test hRH (by positivity) ((div_le_iff₀ (by positivity)).mpr hhi) ?_ ?_
    (by linarith) hh.1 hh.2
  · rw [show ord u-rho=((u:ℝ)-10^10)/P by unfold ord P T rho;push_cast;ring,
      div_lt_div_iff₀ (by positivity) p_pos]
    exact hk1
  · rw [← he,ord,div_lt_div_iff₀ p_pos (by positivity)]
    push_cast
    norm_num at hk2 ⊢
    exact hk2

theorem certify_list (hRH : RiemannHypothesis) (valid : validate ops = true)
    (count : ops.length = 512) {v : List (ℤ × ℤ)} {ks : List ℤ} (hk : v.map Prod.fst = ks)
    (hb : ks.all (fun k => decide (0 < k ∧ k+1 ≤ 1000*2^32)) = true)
    (h : v.all marked = true) :
    ∀ k ∈ ks, xi ((k:ℝ)/2^32)*xi (((k:ℝ)+1)/2^32) < 0 := by
  intro k hmem
  have hm := of_decide_eq_true (List.all_eq_true.mp hb k hmem)
  rw [← hk,List.mem_map] at hmem
  obtain ⟨⟨j,u⟩,hu,e⟩ := hmem
  change j = k at e
  subst j
  exact close_bracket hRH hm.1 hm.2 valid count (List.all_eq_true.mp h _ hu)

end G018Zero
#print axioms G018Zero.certify_list
