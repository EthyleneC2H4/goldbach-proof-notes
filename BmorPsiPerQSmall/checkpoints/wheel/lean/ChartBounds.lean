import Charts
import Packed
namespace G018Wheel
noncomputable section
open Finset G018Packed
variable {c : Cfg} {k u t i j n : Nat}
lemma logK_billion {p : ℕ} (h : 0 < p) (hu : p ≤ 2^34) :
    (logK p:ℝ) ≤ 1000000 * Real.log (p:ℝ) ∧
      1000000 * Real.log (p:ℝ) ≤ (logK p:ℝ) + 52 := by
  by_cases hone : p = 1
  · subst p; simp [logK]
  let k := p.log2
  let w := 2^k
  have kw : w ≤ p := Nat.log2_self_le h.ne'
  have hk : k < 35 := (Nat.log2_lt h.ne').mpr (by norm_num at hu ⊢; omega)
  have hh : (k:ℝ) ≤ 34 := by exact_mod_cast Nat.le_of_lt_succ hk
  have hp : p ≤ 2*w := by
    have j := Nat.lt_log2_self (n:=p)
    rw [pow_succ,mul_comm] at j
    exact j.le
  have hw : 0 < w := by dsimp [w];positivity
  let a := p-w
  let b := p+w
  let t := (a:ℝ)/b
  have ht : t = ((p:ℝ)-w)/(p+w) := by
    dsimp [t,a,b];rw [Nat.cast_sub kw,Nat.cast_add]
  obtain ⟨h₁,h₂,h₃⟩ := G018AP.ratio_log (n:=(p:ℝ)) (b:=(w:ℝ))
    (by positivity) (by exact_mod_cast kw) (by exact_mod_cast hp)
  rw [← ht] at h₁ h₂ h₃
  have e : Real.log (w:ℝ) = k * Real.log 2 := by
    dsimp [w];rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [e] at h₃
  have u := G018AP.series_error (n:=5) (S:=75000) h₁ h₂ (by norm_num) (by norm_num)
  have l := log_round (a:=a) (b:=b) (by dsimp [b];omega)
  have low := mul_le_mul_of_nonneg_left G018AP.log2_interval.1 (Nat.cast_nonneg k)
  have high := mul_le_mul_of_nonneg_left G018AP.log2_interval.2 (Nat.cast_nonneg k)
  rw [logK,ite_eq_right hone,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change 693147*(k:ℝ) + ↑(numer a b / denom b) ≤ _ ∧
    _ ≤ 693147*(k:ℝ) + ↑(numer a b / denom b) + 52
  constructor <;> linarith only [u.1,u.2,l.1,l.2,low,high,h₃,hh]


theorem lowerLog_bound {p : Nat} (hp : 1 < p) (h : p ≤ 2^34) :
    (lowerLog p:ℝ) ≤ 1000000*Real.log p ∧
    1000000*Real.log p ≤ (lowerLog p:ℝ)+52 ∧
    lowerLog p+52 ≤ 25000000 := by
  have h₁ : 0 < p := by omega
  have he : lowerLog p = logK p := by
    rw [logK,ite_eq_right (by omega : p ≠ 1)]
    simp only [lowerLog,force_eq,pow2_eq,numer,denom]
  rw [he]
  have hi := logK_billion h₁ h
  refine ⟨hi.1,hi.2,?_⟩
  have hl := Real.log_le_log (by positivity : (0:ℝ)<p) (show (p:ℝ) ≤ (2:ℝ)^34 from by exact_mod_cast h)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hu : (logK p:ℝ)+52 ≤ 25000000 := by linarith [G018AP.log2_interval.2,hi.1]
  exact_mod_cast hu

def logSum (S : Finset Nat) := ∑ i ∈ S, Real.log (i:ℝ)

theorem low_floor (k : Nat) : 3500 ≤ offset k := Nat.le_add_right _ _
theorem high_ceiling (hk : k < 1272) :
    30*(offset k+Width) ≤ last := by unfold offset Width last;omega

theorem logSum_cell (hc : Sound c) (hk : k < 1272) (hj : j < c.d) (t : Nat) :
    let u := offset k
    let l := lowerLog (c.low u t)
    let r := lowerLog (c.high u (t+1))+52
    let n := tally c u t j
    (n:ℝ)*l ≤ 1000000*logSum (cell c u t j) ∧
      1000000*logSum (cell c u t j) ≤ (n:ℝ)*r ∧ r ≤ 25000000 := by
  intro u l r n
  have hlo := low_floor k
  have hhi := high_ceiling hk
  have h1 := limits c u t
  have h2 := limits c u (t+1)
  have h3 := low_le_high c u t
  have h4 := low_le_high c u (t+1)
  change 3500 ≤ u at hlo
  change 30*(u+Width) ≤ last at hhi
  unfold last at hhi
  have ha : 1 < c.low u t := by omega
  have hb : 1 < c.high u (t+1) := by omega
  have hA := lowerLog_bound ha (by norm_num;omega)
  have hU := lowerLog_bound hb (by norm_num;omega)
  have hn : n = (cell c u t j).card := rfl
  have he (a : Nat) : (n:ℝ)*a = ∑ _i ∈ cell c u t j, (a:ℝ) := by
    rw [sum_const,nsmul_eq_mul,hn]
  rw [he l,he r,logSum,Finset.mul_sum]
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,hU.2.2⟩
  · intro i hi
    have hlt := (cell_bounds hc hj hi).1
    exact hA.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (show 0 < c.low u t by omega)) (by exact_mod_cast hlt)) (by norm_num))
  · intro i hi
    obtain ⟨hl,hh⟩ := cell_bounds hc hj hi
    dsimp only [r]
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0 < i by omega))
      (by exact_mod_cast hh.le)) (by norm_num)).trans hU.2.1

def bump (c : Cfg) (u t b : Nat) (v : Nat → Nat) (j : Nat) :=
  v j + tally c u t j*b

def bumpL (c : Cfg) (u t : Nat) := bump c u t (lowerLog (c.low u t))
def bumpH (c : Cfg) (u t : Nat) := bump c u t (lowerLog (c.high u (t+1))+52)

structure Accurate (c : Cfg) (u t : Nat) (l r : Nat → Nat) : Prop where
  small : ∀ j < c.d, r j ≤ (seen c u t j).card * 25000000
  lower : ∀ j < c.d, (l j:ℝ) ≤ 1000000*logSum (seen c u t j)
  upper : ∀ j < c.d, 1000000*logSum (seen c u t j) ≤ (r j:ℝ)

variable {l r : Nat → Nat}

theorem logSum_disjoint {S T : Finset Nat} (h : Disjoint S T) :
    logSum (S ∪ T) = logSum S + logSum T := sum_union h

lemma Accurate.start (c : Cfg) :
    Accurate c (offset 0) 0 (fun _ => 0) (fun _ => 0) := by
  constructor <;> intro j _ <;> simp [seen_start,logSum]

lemma Accurate.step (hc : Sound c) (hk : k < 1272)
    (h : Accurate c (offset k) t l r) :
    Accurate c (offset k) (t+1) (bumpL c (offset k) t l) (bumpH c (offset k) t r) := by
  let u := offset k
  constructor
  · intro j hj
    rw [seen_step hc (low_floor k) hj,card_union_of_disjoint (cell_disjoint hc hj _ _),Nat.add_mul]
    exact Nat.add_le_add (h.small j hj) (Nat.mul_le_mul_left _ (logSum_cell hc hk hj t).2.2)
  · intro j hj
    rw [seen_step hc (low_floor k) hj,logSum_disjoint (cell_disjoint hc hj _ _),mul_add]
    unfold bumpL bump
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (h.lower j hj) (logSum_cell hc hk hj t).1
  · intro j hj
    rw [seen_step hc (low_floor k) hj,logSum_disjoint (cell_disjoint hc hj _ _),mul_add]
    unfold bumpH bump
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (h.upper j hj) (logSum_cell hc hk hj t).2.1

lemma Accurate.advance (hc : Sound c)
    (h : Accurate c (offset k) c.rows l r) :
    Accurate c (offset (k+1)) 0 l r := by
  constructor <;> intro j hj <;> rw [← seen_end hc]
  · exact h.small j hj
  · exact h.lower j hj
  · exact h.upper j hj

lemma Accurate.bounded (hk : k < 1272)
    (h : Accurate c (offset k) t l r) (hj : j < c.d) :
    l j ≤ 300000000000000000 ∧ r j ≤ 300000000000000000 := by
  have hl : l j ≤ r j := by exact_mod_cast (h.lower j hj).trans (h.upper j hj)
  have hn : (seen c (offset k) t j).card ≤ last := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact (Nat.sub_le _ _).trans (high_ceiling hk)
  have hr := h.small j hj
  unfold last at hn
  omega

theorem tile_count_mul (c : Cfg) (u t b : Nat) (v : Nat → Nat) :
    tiles c.w c.d v + tiles c.w c.d (tally c u t) * b = tiles c.w c.d (bump c u t b v) := by
  rw [mul_comm (tiles _ _ _) b,tiles_mul, tiles_add]
  exact tiles_congr fun j _ => by rw [bump,mul_comm b]

theorem next_spec (φ ones heads flag corr A U z : Nat) (st : State) :
    next φ ones heads flag corr A U z st =
    ⟨st.lo+z*lowerLog A,st.hi+z*(lowerLog U+52),
      st.ok && cover φ ones heads flag corr A U st.lo (st.hi+z*(lowerLog U+52))⟩ := by
  rw [next,force_eq,force_eq]
  generalize (st.ok && cover φ ones heads flag corr A U st.lo (st.hi+z*(lowerLog U+52))) = b
  cases b <;> rfl

theorem fill_eq (w n : Nat) (f : Nat → Nat) : fill w f n = tiles w n f := by
  induction n with
  | zero => simp [fill,tiles]
  | succ n ih =>
    change fill w f n + (f n <<< (w*n)) = _
    rw [ih, tiles_succ,Nat.shiftLeft_eq,pow_mul]

theorem ones_mul (hc : Sound c) (m : Nat) :
    c.ones * m = tiles c.w c.d (fun _ => m) := by
  change M (c.w*c.d)/M c.w * m = _
  rw [tiles_ones hc.wp,mul_comm,tiles_mul]
  simp

theorem subtiles {w d : Nat} {f g : Nat → Nat}
    (h : ∀ i < d, g i ≤ f i) :
    tiles w d f - tiles w d g = tiles w d (fun i => f i-g i) := by
  have he : tiles w d (fun i => f i-g i) + tiles w d g = tiles w d f := by
    rw [tiles_add]
    exact tiles_congr fun i hi => Nat.sub_add_cancel (h i hi)
  exact Nat.sub_eq_of_eq_add he.symm

def Cfg.top (c : Cfg) (j : Nat) := c.w*j + (c.w-1)
lemma head_eq (c : Cfg) : c.heads = 2^(c.w-1) := pow2_eq _
lemma head_twice (hc : Sound c) : 2^c.w = 2*c.heads := by
  rw [head_eq,mul_comm, ← pow_succ,Nat.sub_add_cancel hc.wp]
lemma head_big (hc : Sound c) : 9223372036854775808 ≤ c.heads := by
  rw [head_eq]
  exact Nat.pow_le_pow_right (n:=2) (i:=63) (by decide) (by have h := hc.wlo;omega)

theorem tile_high (hc : Sound c) (hj : j < c.d) (h : ∀ i < c.d, l i < 2^c.w) :
    (tiles c.w c.d l).testBit (c.top j) = true ↔ c.heads ≤ l j := by
  have hw := hc.wp
  rw [Cfg.top,tiles_bit h hj (by omega),Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    ← head_eq]
  have hm := h j hj
  rw [head_twice hc] at hm
  have hv := head_big hc
  have hp : 0 < c.heads := by omega
  have hu := (Nat.div_lt_iff_lt_mul hp).mpr hm
  rw [Nat.mod_eq_of_lt hu,← Nat.one_le_div_iff hp]
  omega

theorem flag_high (hc : Sound c) (hj : j < c.d) (ha : (c.atR j).Coprime c.q) :
    c.flag.testBit (c.top j) = true := by
  change (c.heads * fill c.w (fun i => if (c.atR i).gcd c.q = 1 then 1 else 0)
    c.d).testBit (c.top j) = true
  rw [fill_eq,tiles_mul,tile_high hc hj]
  · simp [ha.gcd_eq_one]
  · intro i _
    have h := head_big hc
    rw [head_twice hc]
    split <;> omega

theorem sub_high (hc : Sound c) (hj : j < c.d) {f g : Nat → Nat}
    (hf : ∀ i < c.d, c.heads ≤ f i ∧ f i < 2*c.heads)
    (hg : ∀ i < c.d, g i ≤ c.heads)
    (h : (tiles c.w c.d f - tiles c.w c.d g).testBit (c.top j) = true) :
    c.heads + g j ≤ f j := by
  rw [subtiles (fun i hi => (hg i hi).trans (hf i hi).1),tile_high hc hj] at h
  · have ha := head_big hc
    omega
  · intro i hi
    rw [head_twice hc]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hf i hi).2

def rootCount (c : Cfg) (i : Nat) := rootsFor c.q (c.atR i) c.q
def bias (c : Cfg) (u i : Nat) := rootCount c i * (Nat.sqrt (30*u)*1000000/c.φ)

theorem corr_eq (c : Cfg) (u : Nat) : c.corr u = tiles c.w c.d (bias c u) := by
  change fill c.w (rootCount c) c.d * _ = _
  rw [fill_eq, mul_comm,tiles_mul]
  exact tiles_congr fun j _ => by rw [bias,mul_comm]

theorem roots_le (q a n : Nat) : rootsFor q a n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change (if n*n%q = a%q then rootsFor q a n+1 else rootsFor q a n) ≤ n+1
    split <;> omega

theorem bias_small (hc : Sound c) (hk : k < 1272) (i : Nat) :
    bias c (offset k) i ≤ 20000000000000 := by
  have h := high_ceiling hk
  have hs : Nat.sqrt (30*offset k) ≤ 110000 := by
    have h' := Nat.sqrt_le' (30*offset k)
    have hh : (Nat.sqrt (30*offset k))^2 ≤ 110000^2 :=
      h'.trans (by unfold last at h;norm_num;omega)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hm : rootCount c i ≤ 105 := (roots_le _ _ _).trans hc.qhi
  unfold bias
  refine (Nat.mul_le_mul hm ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right 1000000 hs))).trans ?_
  decide

def tol (A : Nat) := A*125/3
def mainPiece (c : Cfg) (a : Nat) := (a-first)*1000000/c.φ
def Budget (c : Cfg) (u A U j l h : Nat) : Prop :=
  mainPiece c U + 12000000001 ≤ tol A + l + bias c u j ∧
  h + bias c u j + 12000000000 ≤ tol A + mainPiece c A

lemma mainPiece_bound (c : Cfg) {x : Nat} (h : x ≤ last) :
    mainPiece c x ≤ 11000000000000000 := by
  unfold mainPiece
  exact (Nat.div_le_self _ _).trans (by unfold last at h;omega)

lemma guard_last {x y H : Nat} (hx : x ≤ 300000000000000000) (hy : y ≤ 20000000000000)
    (hh : 9223372036854775808 ≤ H) : x+y+12000000000 ≤ H := by omega

theorem cover_ok (hc : Sound c) (hk : k < 1272) {A U : Nat}
    (hA : A ≤ last) (hU : U ≤ last) (h₂ : 2000000000 ≤ U)
    (hl : ∀ i < c.d, l i ≤ 300000000000000000)
    (hr : ∀ i < c.d, r i ≤ 300000000000000000)
    (h : cover c.φ c.ones c.heads c.flag (c.corr (offset k)) A U
      (tiles c.w c.d l) (tiles c.w c.d r) = true)
    (hj : j < c.d) (ha : (c.atR j).Coprime c.q) :
    Budget c (offset k) A U j (l j) (r j) := by
  rw [cover,ite_eq_right (not_lt.mpr h₂),beq_iff_eq] at h
  change (c.flag &&& ((c.ones*(c.heads+tol A) + tiles c.w c.d l + c.corr (offset k) -
    c.ones*(mainPiece c U + 12000000001)) &&&
    (c.ones*(c.heads + tol A + mainPiece c A) -
      (tiles c.w c.d r + c.corr (offset k) + c.ones*12000000000)))) = c.flag at h
  have he := congrArg (fun x : Nat => x.testBit (c.top j)) h
  simp only [Nat.testBit_and,flag_high hc hj ha,Bool.true_and,Bool.and_eq_true,ones_mul hc,
    corr_eq,tiles_add] at he
  have hn := head_big hc
  have hv : tol A ≤ 500000000000000 := by
    unfold tol
    unfold last at hA
    omega
  have h1 := mainPiece_bound c hA
  have h3 := mainPiece_bound c hU
  have hleft := sub_high hc hj (h:=he.1) (by
      intro i hi
      have h4 := hl i hi
      have h5 := bias_small hc hk i
      omega) (by intro i hi;omega)
  have hright := sub_high hc hj (h:=he.2) (by intro i hi;omega) (by
      intro i hi
      exact guard_last (hr i hi) (bias_small hc hk i) hn)
  unfold Budget
  omega
end
end G018Wheel
#print axioms G018Wheel.Accurate.step
#print axioms G018Wheel.cover_ok
