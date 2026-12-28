import SignedZeros
import MeshCore

namespace G018Mesh
noncomputable section
open Complex Finset G018Phase

def S : ℝ := scale
def R : ℝ := base

lemma s_val : S = 2^120 := by norm_num [S,scale]
lemma r_val : R = 2^32 := by norm_num [R,base]
theorem s_pos : 0 < S := by rw [s_val]; norm_num
theorem r_pos : 0 < R := by rw [r_val]; norm_num

def value (z : Pt) : ℂ := ⟨(z.1:ℝ)/S,(z.2:ℝ)/S⟩

lemma rounding (a d : ℤ) (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) / S - (a:ℝ) / d / S| ≤ 1/S := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : ((a/d:ℤ):ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have h2 : (a:ℝ) < (((a/d:ℤ):ℝ)+1) * d := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  rw [← sub_div,abs_div,abs_of_pos s_pos]
  apply div_le_div_of_nonneg_right _ s_pos.le
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hp).mpr h1,(div_lt_iff₀ hp).mpr h2]

theorem times_error (z w : Pt) : ‖value (times z w) - value z * value w‖ ≤ 2/S := by
  have hs : (0:ℤ) < scale := by norm_num [scale]
  have h₁ := rounding (z.1*w.1-z.2*w.2) scale hs
  have h₂ := rounding (z.1*w.2+z.2*w.1) scale hs
  push_cast at h₁ h₂
  change |_- ((z.1:ℝ)*w.1-z.2*w.2)/S/S| ≤ 1/S at h₁
  change |_- ((z.1:ℝ)*w.2+z.2*w.1)/S/S| ≤ 1/S at h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,mul_re,mul_im]
  simp only [value,times]
  rw [show (z.1:ℝ)/S*(w.1/S) - z.2/S*(w.2/S) = (z.1*w.1-z.2*w.2:ℝ)/S/S by ring,
    show (z.1:ℝ)/S*(w.2/S) + z.2/S*(w.1/S) = (z.1*w.2+z.2*w.1:ℝ)/S/S by ring]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma rat_error (z : Pt) (a d : ℤ) (hd : 0 < d) :
    ‖value (rat z a d) - value z * (((a:ℝ)/d:ℝ):ℂ)‖ ≤ 2/S := by
  have h₁ := rounding (z.1*a) d hd
  have h₂ := rounding (z.2*a) d hd
  push_cast at h₁ h₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
  simp only [value,rat,mul_zero,sub_zero,zero_add]
  rw [show (z.1:ℝ)/S*(a/d) = (z.1*a:ℝ)/d/S by ring,
    show (z.2:ℝ)/S*(a/d) = (z.2*a:ℝ)/d/S by ring]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

@[simp] lemma strict_id {α : Type} (z : ℤ) (f : ℤ → α) : strictI z f = f z := by
  cases z <;> rfl
@[simp] lemma strict_pt {α : Type} (z : Pt) (f : Pt → α) : strictP z f = f z := by
  simp [strictP]

def allowance (n : ℕ) : ℝ := 4/10^27 * (201/100)^n

lemma allowance_le {j : ℕ} (hj : j ≤ 60) : allowance j ≤ 1/10^8 := by
  unfold allowance
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 201/100) hj) (by norm_num)).trans (by norm_num)

lemma allowance_succ (j : ℕ) : allowance (j+1) = 201/100 * allowance j := by
  unfold allowance
  rw [pow_succ]
  ring

lemma unit_square (z : Pt) (q : ℂ) (hq : ‖q‖ = 1) {j : ℕ}
    (hj : j ≤ 60) (h : ‖value z - q‖ + 2/S ≤ allowance j) :
    ‖value (times z z) - q*q‖ + 2/S ≤ allowance (j+1) := by
  have hs : 0 < 2/S := div_pos (by norm_num) s_pos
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
    (h : ‖value z - Complex.exp (t*I)‖ + 2/S ≤ allowance 0) (j : ℕ) (hj : j ≤ 60) :
    ‖value (squareSteps z j) - Complex.exp (((2^j*t:ℝ):ℂ)*I)‖ + 2/S ≤ allowance j := by
  induction j with
  | zero => simpa [squareSteps] using h
  | succ j ih =>
    have hh := unit_square (squareSteps z j) _ (Complex.norm_exp_ofReal_mul_I (2^j*t))
      (Nat.le_of_succ_le hj) (ih (Nat.le_of_succ_le hj))
    rw [← Complex.exp_add,← add_mul,← ofReal_add,
      show 2^j*t+2^j*t = 2^(j+1)*t by ring] at hh
    rw [show squareSteps z (j+1) = times (squareSteps z j) (squareSteps z j) by
      change strictP (squareSteps z j) (fun w => times w w) = _
      rw [strict_pt]]
    exact hh

def raw (u v : Int) : Pt := (scale, (scale*u)/(v*2^60))

lemma small_angle (u v : Int) (hv : 0 < v) (ht : |(u:ℝ)/v| ≤ 62000) :
    ‖value (raw u v) - Complex.exp ((((u:ℝ)/v/2^60:ℝ):ℂ)*I)‖ + 2/S ≤ allowance 0 := by
  let r : ℝ := (u:ℝ)/v/2^60
  have h₀ : ‖(r:ℂ)*I‖ ≤ 62000/2^60 := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
    unfold r
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^60)]
    exact div_le_div_of_nonneg_right ht (by positivity)
  have h₁ : ‖value (raw u v) - (1+r*I)‖ ≤ 1/S := by
    have e := rounding (scale*u) (v*2^60) (by positivity)
    have hs : (0:ℝ)<scale := s_pos
    have he : (((scale*u:ℤ):ℝ)/((v*2^60:ℤ):ℝ))/S = r := by
      unfold r S
      push_cast
      field_simp
      norm_num
    rw [he] at e
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hx : ((scale:ℤ):ℝ)/S = 1 := div_self hs.ne'
    simpa [value,raw,hx] using e
  have h₂ := (Complex.norm_exp_sub_one_sub_id_le
    (h₀.trans (by norm_num))).trans (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
  rw [sub_sub] at h₂
  have ht' := dist_triangle (value (raw u v)) (1+r*I) (Complex.exp (r*I))
  simp only [dist_eq_norm] at ht'
  rw [norm_sub_rev (1+r*I)] at ht'
  change ‖value (raw u v) - Complex.exp (r*I)‖ + 2/S ≤ _
  have hq : 1/S+(62000/2^60)^2+2/S ≤ allowance 0 := by norm_num [s_val,allowance]
  linarith only [h₁,h₂,ht',hq]

theorem phase_error (u v : Int) (hv : 0 < v) (ht : |(u:ℝ)/v| ≤ 62000) :
    ‖value (phase u v) - Complex.exp ((((u:ℝ)/v:ℝ):ℂ)*I)‖ ≤ 1/10^8 := by
  have hh := double_tower (small_angle u v hv ht) 60 le_rfl
  rw [show 2^60*((u:ℝ)/v/2^60) = u/v by ring] at hh
  exact (le_add_of_nonneg_right (div_nonneg (by norm_num) s_pos.le)).trans
    (hh.trans (allowance_le le_rfl))

def left (k : ℤ) : ℝ := k / R
def right (k : ℤ) : ℝ := (k+1) / R

structure Within (k : ℤ) (g : ℝ) : Prop where
  low : 14 ≤ left k
  lo : left k ≤ g
  hi : g ≤ right k
  high : right k ≤ 1200

variable {k : ℤ} {g : ℝ}

lemma Within.width (h : Within k g) : 0 ≤ g-left k ∧ g-left k ≤ 1/R := by
  rw [sub_nonneg,sub_le_iff_le_add]
  exact ⟨h.lo,h.hi.trans_eq (by unfold left right;ring)⟩
lemma Within.pos (h : Within k g) : 14 ≤ g := h.low.trans h.lo
lemma Within.posInt (h : Within k g) : 0 < k := by
  have h₁ : 0 < left k := lt_of_lt_of_le (by norm_num) h.low
  rw [left,lt_div_iff₀ r_pos,zero_mul] at h₁
  have ht : (0:ℝ) < k := h₁
  exact_mod_cast ht

lemma trig_shift {u v : ℝ} (h : |u-v| ≤ 51/R) :
    ‖Complex.exp (u*I) - Complex.exp (v*I)‖ ≤ 102/R := by
  let t := ((u-v:ℝ):ℂ)*I
  have hv : ‖t‖ ≤ 51/R := by simpa only [t,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one] using h
  have he : Complex.exp (u*I) - Complex.exp (v*I) =
      Complex.exp (v*I) * (Complex.exp t-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,
      show (v:ℂ)*I+t=(u:ℂ)*I by unfold t;push_cast;ring]
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hm := Complex.norm_exp_sub_one_le (hv.trans (by norm_num [r_val]))
  exact (hm.trans (mul_le_mul_of_nonneg_left hv (by norm_num))).trans_eq (by ring)

lemma angle_error (h : Within k g) {a d : ℤ} (hd : 0 < d)
    {t : ℝ} (ht : t = (a:ℝ)/d) (habs : |t| ≤ 51) :
    ‖value (phase (k*a) (base*d)) - Complex.exp (((g*t:ℝ):ℂ)*I)‖ ≤ 4/10^8 := by
  have hR := r_pos
  have hd' : (0:ℤ) < base*d := Int.mul_pos (by norm_num [base]) hd
  have he : (((k*a:ℤ):ℝ)/((base*d:ℤ):ℝ)) = left k*t := by
    rw [ht,left,R]
    push_cast;ring
  have hh : |(((k*a:ℤ):ℝ)/((base*d:ℤ):ℝ))| ≤ 62000 := by
    rw [he,abs_mul,abs_of_nonneg ((by norm_num : (0:ℝ)≤14).trans h.low)]
    exact (mul_le_mul (h.lo.trans (h.hi.trans h.high)) habs (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hp := phase_error _ _ hd' hh
  rw [he] at hp
  have hs := trig_shift (u:=left k*t) (v:=g*t) (by
    rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg h.width.1]
    exact (mul_le_mul h.width.2 habs (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have ht' := dist_triangle (value (phase (k*a) (base*d))) (Complex.exp (((left k*t:ℝ):ℂ)*I))
    (Complex.exp (((g*t:ℝ):ℂ)*I))
  simp only [dist_eq_norm] at ht'
  rw [r_val] at hs
  linarith only [ht',hp,hs]

lemma weight_shift (h : Within k g) :
    |2/left k-2/g| ≤ 2/R := by
  have hu : 0 < left k := by linarith [h.low]
  have hg : 0 < g := hu.trans_le h.lo
  rw [show 2/left k-2/g = 2*(g-left k)/(left k*g) by field_simp,
    abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) h.width.1) (by positivity))]
  have hq : 1 ≤ left k * g := (by norm_num : (1:ℝ)≤14*14).trans
    (mul_le_mul h.low h.pos (by norm_num) hu.le)
  exact (div_le_self (mul_nonneg (by norm_num) h.width.1) hq).trans
    ((mul_le_mul_of_nonneg_left h.width.2 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

lemma point_error (h : Within k g) (a : ℤ) (ha : |(a:ℝ)/1000| ≤ 51) :
    ‖value (start k a) - point g (a/1000)‖ ≤ 1/10^7 := by
  let z := phase (k*a) (base*1000)
  let u := left k
  let t : ℝ := a/1000
  let y := Complex.exp (((g*t:ℝ):ℂ)*I)
  have hv : ‖value z - y‖ ≤ 4/10^8 := angle_error h
    (a:=a) (d:=1000) (by decide) (by norm_num [t]) ha
  have hu : 0 < u := lt_of_lt_of_le (by norm_num) h.low
  have hk : (0:ℝ) < k := by exact_mod_cast h.posInt
  have hp := r_pos
  have h₁ : ‖value (start k a) - value z * ((2/u:ℝ):ℂ)‖ ≤ 2/S := by
    have he : ((2*base:ℤ):ℝ)/(k:ℝ) = 2/u := by
      rw [show u=(k:ℝ)/R by rfl];push_cast;unfold R;ring_nf;rw [inv_inv];ring
    rw [← he]
    exact rat_error z _ _ h.posInt
  have h₂ : ‖value z*((2/u:ℝ):ℂ) - y*((2/u:ℝ):ℂ)‖ ≤ 4/10^8 := by
    rw [← sub_mul,norm_mul,Complex.norm_of_nonneg (by positivity : (0:ℝ)≤2/u)]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one hu).mpr ((by norm_num : (2:ℝ) ≤ 14).trans h.low))).trans hv
  have h₃ : ‖y*((2/u:ℝ):ℂ) - point g t‖ ≤ 2/R := by
    rw [show point g t = y*((2/g:ℝ):ℂ) by unfold point y; push_cast;ring,
      ← mul_sub,← ofReal_sub,norm_mul,show ‖y‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      norm_real,Real.norm_eq_abs,one_mul]
    exact weight_shift h
  have h₄ := dist_triangle (value (start k a)) (value z*((2/u:ℝ):ℂ)) (point g t)
  have h₅ := dist_triangle (value z*((2/u:ℝ):ℂ)) (y*((2/u:ℝ):ℂ)) (point g t)
  simp only [dist_eq_norm] at h₄ h₅
  rw [s_val] at h₁
  rw [r_val] at h₃
  change ‖value (start k a) - point g t‖ ≤ _
  linarith only [h₁,h₂,h₃,h₄,h₅]

def width (d : ℤ) (m : ℕ) : ℝ := (d:ℝ)/(1000*m)

lemma rotation_error (h : Within k g) (d : ℤ) {m : ℕ} (hm : 0 < m)
    (hw : |width d m| ≤ 51) :
    ‖value (delta k d m) - rotate g (width d m)‖ ≤ 1/10^7 := by
  rw [delta,mul_assoc base]
  refine le_trans (angle_error h (a:=d) (d:=(1000:ℤ)*m)
    (by positivity) (by unfold width;push_cast;rfl) hw) (by norm_num)

def roll (r z : Pt) : ℕ → Pt := Nat.rec z (fun _ u => times u r)
def march (k a d : ℤ) (m n : ℕ) : ℂ := value (roll (delta k d m) (start k a) n)

lemma march_step (k a d : ℤ) (m n : ℕ) :
    ‖march k a d m (n+1) - march k a d m n * value (delta k d m)‖ ≤ 1/10^8 :=
  (times_error _ _).trans (by norm_num [s_val])

lemma march_bound (h : Within k g) {a d : ℤ} (ha : |(a:ℝ)/1000| ≤ 51)
    {m : ℕ} (hm : 0 < m) (hw : |width d m| ≤ 51) {n : ℕ} (hn : n ≤ 120) :
    ‖march k a d m n‖ ≤ 1/2 + n * (2/10^7) := by
  have hp : 0 < g := lt_of_lt_of_le (by norm_num) h.pos
  induction n with
  | zero =>
    have hz : ‖point g (a/1000)‖ ≤ 1/4 := by
      rw [point,norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
        norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
      norm_num
      linarith [h.pos]
    have he := (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (point_error h a ha))
    change ‖value (start k a)‖ ≤ _
    push_cast
    linarith only [hz,he]
  | succ n ih =>
    specialize ih (Nat.le_of_succ_le hn)
    have he := (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (rotation_error h d hm hw))
    rw [rotate_unit] at he
    have hr : ‖value (delta k d m)‖ ≤ 1+1/10^7 := by linarith
    have hc : (n:ℝ) ≤ 120 := by exact_mod_cast Nat.le_of_succ_le hn
    have hst := (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (march_step k a d m n))
    rw [norm_mul] at hst
    push_cast
    linarith only [hst,mul_le_mul_of_nonneg_left hr (norm_nonneg (march k a d m n)),ih,hc]

lemma roll_shift (r z : Pt) (j : ℕ) : roll r (times z r) j = roll r z (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change times (roll _ _ j) r = times (roll _ _ (j+1)) r
    rw [ih]

lemma trace_at (r z : Pt) {m j : ℕ} (hj : j ≤ m) :
    (trace r z m)[j]? = some (roll r z j).2 := by
  induction m generalizing z j with
  | zero =>
    have h0 : j = 0 := by omega
    rw [h0,trace]
    rfl
  | succ m ih =>
    cases j with
    | zero => rw [trace];rfl
    | succ j =>
      rw [trace,List.getElem?_cons_succ,strict_pt,ih _ (by omega),roll_shift]

lemma add_at {j : ℕ} {v w : List ℤ} {x y : ℤ} (hv : v[j]? = some x)
    (hw : w[j]? = some y) : (addV v w)[j]? = some (x+y) := by
  induction j generalizing v w with
  | zero =>
    cases v with
    | nil => simp at hv
    | cons a v =>
      cases w with
      | nil => simp at hw
      | cons b w =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hv hw
        simp [addV,hv,hw]
  | succ j ih =>
    cases v with
    | nil => simp at hv
    | cons a v =>
      cases w with
      | nil => simp at hw
      | cons b w =>
        rw [addV,strict_id,List.getElem?_cons_succ]
        exact ih hv hw

def rawCue (a d : ℤ) (m j : ℕ) (k : ℤ) : ℤ :=
  (roll (delta k d m) (start k a) j).2

lemma table_at (a d : ℤ) (ks : List ℤ) {j m : ℕ} (hj : j ≤ m) :
    (table a d m ks)[j]? = some (ks.map (rawCue a d m j)).sum := by
  induction ks with
  | nil =>
    simp [table,pushRows,hj]
  | cons k ks ih =>
    rw [List.map_cons,List.sum_cons,table,pushRows]
    exact add_at (by rw [chunk,strict_pt,strict_pt];exact trace_at _ _ hj) ih

lemma sum_entries {α : Type} [AddCommMonoid α] (ks : List ℤ) (f : ℤ → α) :
    (ks.map f).sum = ∑ i : Fin ks.length, f (ks.get i) := by
  conv_lhs => rw [← List.ofFn_get ks,List.map_ofFn,List.sum_ofFn]
  rfl

theorem check_sound {a d c : ℤ} {ks : List ℤ} {m : ℕ} (hc : check a d m c ks = true)
    (j : ℕ) (hj : j ≤ m) :
    |∑ i : Fin ks.length, (march (ks.get i) a d m j).im| ≤ (c:ℝ)/100 := by
  have h := List.all_eq_true.mp hc _ (List.mem_of_getElem? (table_at a d ks hj))
  rw [decide_eq_true_eq,sum_entries] at h
  have hs : (0:ℝ) < S := s_pos
  change |∑ i : Fin ks.length, (rawCue a d m j (ks.get i) : ℝ)/S| ≤ _
  rw [← sum_div,← Int.cast_sum,abs_div,abs_of_pos hs,div_le_div_iff₀ hs (by norm_num)]
  have h₁ : -(c:ℝ)*S ≤ 100* ((∑ i : Fin ks.length,rawCue a d m j (ks.get i):ℤ) : ℝ) := by
    unfold S
    exact_mod_cast h.1
  have h₂ : 100* ((∑ i : Fin ks.length,rawCue a d m j (ks.get i):ℤ) : ℝ) ≤ (c:ℝ)*S := by
    unfold S
    exact_mod_cast h.2
  rw [mul_comm _ (100:ℝ),← abs_of_pos (by norm_num : (0:ℝ) < 100),← abs_mul,abs_le]
  constructor <;> linarith only [h₁,h₂]

def lowAt (ks : List ℤ) (i : Fin ks.length) := left (ks.get i)
def highAt (ks : List ℤ) (i : Fin ks.length) := right (ks.get i)

lemma grid_report {ks : List ℤ} (hk : ks.length = 640) {m : ℕ} (hm : 0 < m)
    (hm' : m ≤ 120) {a d c : ℤ} (ha : |(a:ℝ)/1000| ≤ 51) (hd : |width d m| ≤ 51)
    (hc : check a d m c ks = true) {g : Fin ks.length → ℝ}
    (hb : ∀ i, Within (ks.get i) (g i)) :
    ∀ j : ℕ, j ≤ m → |signal g (a/1000+j*width d m)| ≤ (c:ℝ)/100+1/100 := by
  have hr (i) : ‖value (delta (ks.get i) d m) - rotate (g i) (width d m)‖ ≤ 1/10^7 :=
    rotation_error (hb i) d hm hd
  refine combine_points (A:=fun _ => 1/10^7) (B:=fun _ => 1/10^7)
    (z:=fun i j => march (ks.get i) a d m j)
    (r:=fun i => value (delta (ks.get i) d m)) (δ:=1/10^8)
    (fun i => point_error (hb i) a ha) hr ?_ (fun i j _ => march_step _ _ _ _ _) ?_
  · intro i j hj
    have ht := hj.le.trans hm'
    have hj' : (j:ℝ) ≤ 120 := by exact_mod_cast ht
    exact (march_bound (hb i) ha hm hd ht).trans (by linarith)
  · intro j hj
    have hj' : (j:ℝ) ≤ 120 := by exact_mod_cast hj.trans hm'
    have e := check_sound hc j hj
    simp only [sum_const,card_univ,Fintype.card_fin,hk,nsmul_eq_mul]
    push_cast
    linarith only [hj',e]

lemma valid_list {ks : List ℤ} {u : ℤ} (h : validKs ks u = true) :
    (∀ k ∈ ks, u < k ∧ 14*base ≤ k ∧ k+1 ≤ 1200*base) ∧
    ks.Pairwise (fun a b => a+1 < b) := by
  induction ks generalizing u with
  | nil => simp
  | cons k ks ih =>
    rw [validKs,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    exact ⟨fun j hj => (List.mem_cons.mp hj).elim
      (fun he => he.symm ▸ h.1)
      (fun hj' => ⟨by have := (h₁ _ hj').1;omega,(h₁ _ hj').2⟩),
      List.pairwise_cons.mpr ⟨fun j hj => (h₁ j hj).1,h₂⟩⟩

theorem intervals {ks : List ℤ} (val : validKs ks 0 = true) (i : Fin ks.length) :
    14 ≤ lowAt ks i ∧ lowAt ks i ≤ highAt ks i ∧ highAt ks i ≤ 1200 := by
  obtain ⟨_,ha,hb⟩ := (valid_list val).1 _ (ks.get_mem i)
  rw [lowAt,highAt,left,right,le_div_iff₀ r_pos,div_le_div_iff_of_pos_right r_pos,div_le_iff₀ r_pos]
  unfold R
  exact ⟨by exact_mod_cast ha,by linarith,by exact_mod_cast hb⟩

def SignTest (ks : List ℤ) :=
  ∀ i : Fin ks.length, xi (lowAt ks i) * xi (highAt ks i) < 0

theorem brackets {ks : List ℤ} (val : validKs ks 0 = true) (s : SignTest ks) :
    Boxes (lowAt ks) (highAt ks) := by
  refine ⟨fun i => (show (0:ℝ)<14 by norm_num).trans_le (intervals val i).1,
    fun i => (intervals val i).2.1,?_,s⟩
  have h (i j : Fin ks.length) (hij : i < j) : highAt ks i < lowAt ks j := by
    have h' := List.pairwise_iff_get.mp (valid_list val).2 i j hij
    rw [highAt,lowAt,right,left,div_lt_div_iff_of_pos_right r_pos]
    exact_mod_cast h'
  intro i j hne
  exact (lt_or_gt_of_ne hne).imp (h i j) (h j i)

lemma weight_lower {l : ℝ} (hl : 600000000 ≤ l) (h : Within k g) :
    (price k:ℝ)/priceUnit ≤ 2*cost l g := by
  have hk := h.posInt
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < g := by linarith [h.pos]
  have hu : (0:ℝ) < priceUnit := by norm_num [priceUnit]
  have hl' : 0 < l-1 := by linarith
  have ha : ((priceUnit*base/(k+1) : ℤ):ℝ) / priceUnit ≤ 1/g := by
    apply le_trans _ (one_div_le_one_div_of_le hp h.hi)
    rw [right,div_div_eq_mul_div,one_mul,div_le_div_iff₀ hu (by positivity),mul_comm R]
    unfold R
    exact_mod_cast Int.ediv_mul_le (priceUnit*base) (show k+1 ≠ 0 by omega)
  have hb : 1/g^2 ≤ (((priceUnit*base*base/(k*k)+1 : ℤ):ℝ) / priceUnit) := by
    have hq : 0 < left k := by linarith [h.low]
    apply le_trans (one_div_le_one_div_of_le (pow_pos hq 2) (pow_le_pow_left₀ hq.le h.lo 2))
    rw [left,div_pow,div_div_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) hu,mul_comm _ (priceUnit:ℝ),
      pow_two,pow_two]
    have he := (Int.lt_ediv_add_one_mul_self (priceUnit*base*base) (show 0 < k*k by positivity)).le
    rw [mul_assoc priceUnit base base] at he
    unfold R
    exact_mod_cast he
  have hc : 2/(l-1) ≤ 40/(priceUnit:ℝ) := by
    rw [div_le_div_iff₀ hl' hu]
    norm_num [priceUnit]
    linarith
  rw [price,cost,abs_of_pos hp,Int.cast_mul,Int.cast_sub,Int.cast_sub]
  norm_num only [Int.cast_ofNat]
  rw [mul_div_assoc, sub_div, sub_div]
  linarith only [ha,hb,hc]

lemma mass_sum (ks : List ℤ) : priced ks = ∑ i : Fin ks.length, price (ks.get i) := by
  rw [← sum_entries]
  induction ks <;> simp_all only [List.map_nil,List.sum_nil,priced,List.map_cons,List.sum_cons]

lemma curv_sum (ks : List ℤ) :
    curvature ks = ∑ i : Fin ks.length, (ks.get i+1) := by
  rw [← sum_entries ks (fun k => k+1)]
  induction ks <;> simp_all only [List.map_nil,List.sum_nil,curvature,List.map_cons,List.sum_cons]

theorem total_lower {ks : List ℤ} (h : 399*priceUnit ≤ 100*priced ks)
    {l : ℝ} (hl : 600000000 ≤ l)
    {g : Fin ks.length → ℝ} (hb : ∀ i, Within (ks.get i) (g i)) :
    3.99 ≤ ∑ i, 2 * cost l (g i) := by
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => weight_lower hl (hb i)))
  rw [← sum_div,← Int.cast_sum,← mass_sum,le_div_iff₀ (by norm_num [priceUnit])]
  have hh : 399 * (priceUnit:ℝ) ≤ 100 * (priced ks:ℝ) := by exact_mod_cast h
  linarith

theorem curv_upper {ks : List ℤ} (h : curvature ks ≤ 360000*base) :
    (∑ i, highAt ks i) ≤ 360000 := by
  simp only [highAt,right,← sum_div]
  rw [div_le_iff₀ r_pos]
  rw [curv_sum] at h
  unfold R
  exact_mod_cast h

structure Ready (ks : List ℤ) : Prop where
  size : ks.length = 640
  valid : validKs ks 0 = true
  price : 399*priceUnit ≤ 100*priced ks
  curvature : G018Mesh.curvature ks ≤ 360000*base

theorem band {ks : List ℤ} (r : Ready ks) (s : SignTest ks)
    (a d c : ℤ) (m : ℕ) (l D : ℝ)
    (hc : check a d m c ks = true) (ha : |(a:ℝ)/1000| ≤ 51)
    (hm : 0 < m) (hm' : m ≤ 120) (hw : 0 < width d m) (hd : |width d m| ≤ 51)
    (hl : 600000000 ≤ l)
    (margin : D ≤ 3.99 - ((c:ℝ)/100+1/100+360000*(width d m)^2/4)) :
    ∀ t : ℝ, a / 1000 ≤ t → t ≤ (a+d:ℝ)/1000 → Gain l t D := by
  have hb := brackets r.valid s
  have h (g : Fin ks.length → ℝ) (hg : ∀ i, g i ∈ Set.Icc (lowAt ks i) (highAt ks i))
      (i : Fin ks.length) : Within (ks.get i) (g i) :=
    ⟨(intervals r.valid i).1,(hg i).1,(hg i).2,(intervals r.valid i).2.2⟩
  apply grid_reduction hb (m:=m) (M:=(c:ℝ)/100+1/100) (C:=3.99) hw
  · exact le_of_eq (by unfold width;field_simp)
  · exact fun g hg => total_lower r.price hl (h g hg)
  · exact fun g hg => grid_report r.size hm hm' ha hd hc (h g hg)
  · exact margin.trans (sub_le_sub_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (curv_upper r.curvature) (sq_nonneg _)) (by norm_num))) _)

/-- A sign computation is the remaining numerical input in this version. -/
theorem three (ks : List ℤ) (r : Ready ks) (s : SignTest ks)
    (h40 : check 43600 300 112 70 ks = true)
    (h45 : check 44999 126 96 48 ks = true)
    (h50 : check 49999 101 96 48 ks = true) : Box40 ∧ Box45 ∧ Box50 := by
  refine ⟨?_,?_,?_⟩
  · have h := band r s _ _ _ _ 628299999 2.5 h40 (by norm_num) (by decide) (by decide)
      (by norm_num [width]) (by norm_num [width]) (by norm_num) (by norm_num [width])
    intro t ha hb
    exact h t (by norm_num;linarith) (by norm_num;linarith)
  · have h := band r s _ _ _ _ 942449999 3.0 h45 (by norm_num) (by decide) (by decide)
      (by norm_num [width]) (by norm_num [width]) (by norm_num) (by norm_num [width])
    intro t ha hb
    exact h t (by norm_num;linarith) (by norm_num;linarith)
  · have h := band r s _ _ _ _ 9424499999 3.3 h50 (by norm_num) (by decide) (by decide)
      (by norm_num [width]) (by norm_num [width]) (by norm_num) (by norm_num [width])
    intro t ha hb
    exact h t (by norm_num;linarith) (by norm_num;linarith)

end
end G018Mesh
#print axioms G018Mesh.phase_error
#print axioms G018Mesh.brackets
#print axioms G018Mesh.grid_report
#print axioms G018Mesh.three
#print axioms G018Phase.wide_reduce
