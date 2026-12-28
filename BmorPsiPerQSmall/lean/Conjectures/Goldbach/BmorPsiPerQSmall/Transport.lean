import Conjectures.Goldbach.BmorPsiPerQSmall.Position
import Conjectures.Goldbach.BmorPsiPerQSmall.Initial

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
    change (if n*n % q = a % q then rootsFor q a n+1 else rootsFor q a n) ≤ n+1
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
namespace G018Wheel
noncomputable section
open Finset G018AP
variable {c : Cfg} {k u t i j n A U : Nat} {l r : Nat → Nat}

def sample (c : Cfg) (j : Nat) (x : ℝ) :=
  mass c.q (c.atR j) ⌊x⌋₊

def primePart (c : Cfg) (j : Nat) (x : ℝ) :=
  logSum (primeSlice c.q (c.atR j) ⌊x⌋₊)

def Correction (c : Cfg) : Prop :=
  ∀ k < 1272, ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x →
    ↑(30*offset k : Nat) ≤ x → x < ↑(30*(offset k+Width) : Nat) →
    |1000000*sample c j x - (1000000*(first:ℝ)/c.φ + 1000000*primePart c j x +
      bias c (offset k) j)| ≤ 12000000000

structure CheckedTo (c : Cfg) (A U : Nat) : Prop where
  upper : ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x < A →
    sample c j x ≤ x/c.φ + x/24000
  lower : ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x < U →
    x/c.φ ≤ sample c j x + x/24000

def Valid (c : Cfg) (k t : Nat) (st : State) : Prop :=
  st.ok = true → (∃ l r : Nat → Nat,
    st.lo = tiles c.w c.d l ∧ st.hi = tiles c.w c.d r ∧ Accurate c (offset k) t l r) ∧
    CheckedTo c (c.low (offset k) t) (c.high (offset k) t)

theorem tol_real {x : ℝ} (h : (A:ℝ) ≤ x) :
    (tol A:ℝ) ≤ 1000000*(x/24000) := by
  have h₁ : (tol A:ℝ)*3 ≤ (A:ℝ)*125 := by
    exact_mod_cast Nat.div_mul_le_self (A*125) 3
  linarith

theorem mainPiece_real (hc : Sound c) (h : first ≤ A) :
    let T := 1000000*(A:ℝ)/c.φ - 1000000*(first:ℝ)/c.φ
    (mainPiece c A:ℝ) ≤ T ∧ T ≤ (mainPiece c A:ℝ)+1 := by
  intro T
  have hφ : (0:ℝ) < c.φ := by exact_mod_cast hc.phip
  have he : T = (((A-first)*1000000:Nat):ℝ)/c.φ := by
    unfold T
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h,← sub_div]
    ring
  rw [he]
  constructor
  · rw [le_div_iff₀ hφ]
    exact_mod_cast Nat.div_mul_le_self ((A-first)*1000000) c.φ
  · apply le_of_lt
    rw [div_lt_iff₀ hφ]
    have hm : (A-first)*1000000 < (mainPiece c A + 1)*c.φ :=
      (Nat.div_lt_iff_lt_mul hc.phip).mp (Nat.lt_succ_self _)
    exact_mod_cast hm

theorem upper_sound (hc : Sound c) (hl : first ≤ A) {x ψ θ : ℝ}
    (ha : (A:ℝ) ≤ x) {v R : Nat}
    (hθ : 1000000*θ ≤ v)
    (hbox : |1000000*ψ - (1000000*(first:ℝ)/c.φ + 1000000*θ + R)| ≤ 12000000000)
    (hb : v + R + 12000000000 ≤ tol A + mainPiece c A) :
    ψ ≤ x/c.φ + x/24000 := by
  have h' : (v:ℝ) + R + 12000000000 ≤ (tol A:ℝ) + mainPiece c A := by exact_mod_cast hb
  have hu := (mainPiece_real hc hl).1
  have hv := div_le_div_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) c.φ)
  rw [mul_div_assoc] at hu
  linarith only [h',hu,hv,hθ,(abs_le.mp hbox).2,tol_real ha]

theorem lower_sound (hc : Sound c) (hl : first ≤ U) {x ψ θ : ℝ}
    (ha : (A:ℝ) ≤ x) (hx : x ≤ (U:ℝ)) {v R : Nat}
    (hθ : (v:ℝ) ≤ 1000000*θ)
    (hbox : |1000000*ψ - (1000000*(first:ℝ)/c.φ + 1000000*θ + R)| ≤ 12000000000)
    (hb : mainPiece c U + 12000000001 ≤ tol A + v + R) :
    x/c.φ ≤ ψ + x/24000 := by
  have h' : (mainPiece c U:ℝ) + 12000000001 ≤ (tol A:ℝ) + v + R := by exact_mod_cast hb
  have hu := (mainPiece_real hc hl).2
  have hv := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) c.φ)
  rw [mul_div_assoc] at hu
  linarith only [h',hu,hv,hθ,(abs_le.mp hbox).1,tol_real ha]

theorem logSum_mono {x y : Finset Nat} (h : x ⊆ y) : logSum x ≤ logSum y := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  by_cases he : i = 0
  · simp [he]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))

def ReadyBudget (c : Cfg) (u A U : Nat) (l r : Nat → Nat) : Prop :=
  2000000000 ≤ U → ∀ j < c.d, (c.atR j).Coprime c.q →
    Budget c u A U j (l j) (r j)

lemma first_le_low (c : Cfg) (k t : Nat) : first ≤ c.low (offset k) t := by
  have h := (limits c (offset k) t).1
  have he := low_floor k
  unfold first
  omega

theorem step_checked (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    (h₀ : Accurate c (offset k) t l r)
    {l' r' : Nat → Nat} (h₁ : Accurate c (offset k) (t+1) l' r')
    (hB : ReadyBudget c (offset k) (c.low (offset k) t) (c.high (offset k) (t+1)) l r')
    (hpre : CheckedTo c (c.low (offset k) t) (c.high (offset k) t)) :
    CheckedTo c (c.low (offset k) (t+1)) (c.high (offset k) (t+1)) := by
  let u := offset k
  let A := c.low u t
  let U := c.high u (t+1)
  have ha0 : first ≤ A := first_le_low _ _ _
  have hu0 : first ≤ U := (first_le_low c k (t+1)).trans (low_le_high _ _ _)
  have env (j : Nat) (hj : j < c.d) (ha : (c.atR j).Coprime c.q) (x : ℝ)
      (hb : 2000000000 ≤ x) (hs : (A:ℝ) ≤ x) (he : x < U) :
      Budget c u A U j (l j) (r' j) ∧
      |1000000*sample c j x - (1000000*(first:ℝ)/c.φ + 1000000*primePart c j x +
        bias c u j)| ≤ 12000000000 := by
    have he' : 2000000000 ≤ U := by exact_mod_cast (hb.trans he.le)
    refine ⟨hB he' j hj ha,hC k hk j hj ha x hb ?_ ?_⟩
    · exact (Nat.cast_le.mpr (limits c u t).1).trans hs
    · exact he.trans_le (Nat.cast_le.mpr (limits c u (t+1)).2)
  constructor
  · intro j hj ha x hb he
    by_cases h : x < A
    · exact hpre.upper j hj ha x hb h
    have hs := le_of_not_gt h
    have he' := he.trans_le (Nat.cast_le.mpr (low_le_high c u (t+1)))
    obtain ⟨bg,box⟩ := env j hj ha x hb hs he'
    apply upper_sound hc ha0 hs (v:=r' j) (θ:=primePart c j x) _ box bg.2
    apply le_trans _ (h₁.upper j hj)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply logSum_mono
    apply early_slice hc
    exact (Nat.floor_lt (by linarith : 0 ≤ x)).mpr he
  · intro j hj ha x hb he
    by_cases h : x < c.high u t
    · exact hpre.lower j hj ha x hb h
    have hs := le_of_not_gt h
    have hs' := (Nat.cast_le.mpr (low_le_high c u t)).trans hs
    obtain ⟨bg,box⟩ := env j hj ha x hb hs' he
    apply lower_sound hc hu0 hs' he.le (v:=l j) (θ:=primePart c j x) _ box bg.1
    apply le_trans (h₀.lower j hj)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact logSum_mono (late_slice hc (Nat.le_floor hs))

theorem next_valid (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    {st : State} (h : Valid c k t st) :
    Valid c k (t+1) (next c.φ c.ones c.heads c.flag (c.corr (offset k))
      (c.low (offset k) t) (c.high (offset k) (t+1))
      (tiles c.w c.d (tally c (offset k) t)) st) := by
  intro hok
  rw [next_spec] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨l,r,hl,hr,hacc⟩,hpre⟩ := h hok.1
  let u := offset k
  let l' := bumpL c u t l
  let r' := bumpH c u t r
  have hacc' : Accurate c u (t+1) l' r' := hacc.step hc hk
  constructor
  · refine ⟨l',r',?_,?_,hacc'⟩
    · rw [hl]
      exact tile_count_mul _ _ _ _ _
    · rw [hr]
      exact tile_count_mul _ _ _ _ _
  · refine step_checked hc hC hk hacc hacc' ?_ hpre
    intro hU j hj ha
    have hcov := hok.2
    rw [hl,hr,tile_count_mul] at hcov
    have hup := high_ceiling hk
    have hA := ((low_le_high c u t).trans (limits _ _ _).2).trans hup
    have hU' := (limits c u (t+1)).2.trans hup
    exact cover_ok (l:=l) (r:=r') hc hk hA hU' hU
      (fun _ hi => (hacc.bounded hk hi).1) (fun _ hi => (hacc'.bounded hk hi).2) hcov hj ha

theorem series_succ (c : Cfg) (u z mask modulus ones heads flag corr : Nat)
    (st : State) (t : Nat) :
    series c u z mask modulus ones heads flag corr st (t+1) =
    next c.φ ones heads flag corr (c.low u t) (c.high u (t+1))
      (counts c.h mask modulus z t) (series c u z mask modulus ones heads flag corr st t) := by
  change (match series c u z mask modulus ones heads flag corr st t with
    | ⟨p,q,r⟩ => force (counts c.h mask modulus z t) fun w =>
      force (c.low u t) fun A => force (c.high u (t+1)) fun U =>
        next c.φ ones heads flag corr A U w ⟨p,q,r⟩) = _
  cases series c u z mask modulus ones heads flag corr st t
  simp only [force_eq]

theorem applySheet_ok (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    {xs : List (Nat × Nat)} (hx : Bands k xs)
    {st : State} (h : Valid c k 0 st) :
    Valid c k c.rows (applySheet c (offset k) xs st) := by
  simp only [applySheet,force_eq]
  generalize c.rows = t
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [series_succ,counts_ok hc hx]
    exact next_valid hc hC hk ih

theorem Valid.advance (hc : Sound c) {st : State} (h : Valid c k c.rows st) :
    Valid c (k+1) 0 st := by
  intro hok
  obtain ⟨⟨l,r,hl,hr,hacc⟩,hpre⟩ := h hok
  refine ⟨⟨l,r,hl,hr,hacc.advance hc⟩,?_⟩
  rw [(edge_eq hc _).1,(edge_eq hc _).2] at hpre
  have he : offset (k+1) = offset k+Width := by
    rw [offset,offset,Nat.add_mul,one_mul,add_assoc]
  simpa [Cfg.low,Cfg.high,he] using hpre

theorem Valid.start (c : Cfg) : Valid c 0 0 ⟨0,0,true⟩ := by
  intro _
  refine ⟨⟨fun _ => 0,fun _ => 0,by simp [tiles],by simp [tiles], Accurate.start _⟩,?_⟩
  constructor <;> intro j hj ha x hx hu <;>
    norm_num [Cfg.low,Cfg.high,offset] at hu <;> linarith

def FullSheets : Nat → List (List (Nat × Nat)) → Prop
  | _,[] => True
  | k,x::xs => Bands k x ∧ FullSheets (k+1) xs

theorem history_valid (hc : Sound c) (hC : Correction c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272)
    {st : State} (h : Valid c k 0 st) :
    Valid c (k+xs.length) 0 (history c k xs st) := by
  induction xs generalizing k st with
  | nil => exact h
  | cons x xs ih =>
    rw [history_cons,List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega]
    rw [List.length_cons] at hk
    rw [FullSheets] at hx
    exact ih hx.2 (by omega) ((applySheet_ok hc hC (by omega) hx.1 h).advance hc)

theorem run_chunk (hc : Sound c) (hC : Correction c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272)
    {st : State} (h : Valid c k 0 st) (a : Final (cached c k xs st)) :
    Valid c (k+xs.length) 0 a.out := by
  rw [← a.eq,cached_eq]
  exact history_valid hc hC hx hk h
end
end G018Wheel
namespace G018Wheel
noncomputable section
open Finset G018AP ArithmeticFunction
variable {p n q a i m : Nat}

def limitOdd (i : Nat) : Nat :=
  [2154,100,26,12,8,5,4,3,3,2,2,2,2,2,2,2].getD i 0

theorem limitOdd_cut {p i : Nat} (hi : i < 16) (h : p^(2*i+3) ≤ last) :
    p ≤ limitOdd i := by
  have hc : ∀ k < 16, last < (limitOdd k + 1)^(2*k+3) := by decide
  by_contra! hp
  exact (not_lt.mpr ((Nat.pow_le_pow_left hp (2*i+3)).trans h)) (hc i hi)

def octaves := (range 16).sigma (fun i => (Icc 0 (limitOdd i)).filter Nat.Prime)
def oddNumber (w : Σ _i : Nat, Nat) := w.2^(2*w.1+3)
def oddPowers : Finset Nat := octaves.image oddNumber

theorem oddPowers_mass : (∑ n ∈ oddPowers, vonMangoldt n) ≤ 3300 := by
  have hn : (∑ i ∈ range 16, (limitOdd i:ℝ)) = 2329 := by
    norm_num [sum_range_succ,limitOdd,List.getD]
  have h4 : Real.log 4 ≤ (139:ℝ)/100 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  rw [oddPowers]
  refine (sum_image_le_of_nonneg (fun i _ => vonMangoldt_nonneg)).trans ?_
  rw [octaves,sum_sigma]
  calc
    _ = ∑ i ∈ range 16, Chebyshev.theta (limitOdd i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
      refine sum_congr rfl fun j hj => ?_
      exact (vonMangoldt_apply_pow (k:=2*i+3) (by omega)).trans
        (vonMangoldt_apply_prime (mem_filter.mp hj).2)
    _ ≤ ∑ i ∈ range 16, Real.log 4 * (limitOdd i:ℝ) :=
      sum_le_sum fun i _ => Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
    _ ≤ 3300 := by rw [← Finset.mul_sum,hn]; linarith

theorem oddPowers_mem {n : Nat} (hn : n ≤ last) (hl : vonMangoldt n ≠ 0)
    (hp : ¬n.Prime) (hs : ∀ k : Nat, n ≠ k^2) : n ∈ oddPowers := by
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hl)
  have h₂ := hp'.two_le
  have hne : k ≠ 1 := by intro h;rw [h,pow_one] at hp;exact hp hp'
  have he : k % 2 ≠ 0 := by
    intro hm
    exact hs (p^(k/2)) (by rw [← pow_mul,show k/2*2 = k by omega])
  have hu : k < 34 := by
    by_contra! hv
    have h0 : 2^34 ≤ p^k :=
      (Nat.pow_le_pow_left h₂ 34).trans (Nat.pow_le_pow_right hp'.pos hv)
    exact (not_lt.mpr (h0.trans hn)) (by decide)
  let i := (k-3)/2
  have hi : i < 16 := by unfold i;omega
  have hi' : 2*i+3 = k := by unfold i;omega
  have hb := limitOdd_cut (p:=p) hi (by rwa [hi'])
  exact mem_image.mpr ⟨⟨i,p⟩,mem_sigma.mpr ⟨mem_range.mpr hi, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.zero_le _,hb⟩,hp'⟩⟩, by simp [oddNumber,hi']⟩

def APInts (q a b n : Nat) := (Ioc b n).filter fun i => i % q = a % q
def sqInputs (q a n : Nat) :=
  (Ioc first.sqrt n.sqrt).filter fun i => i^2 % q = a % q
def squares (q a n : Nat) := (sqInputs q a n).image (fun i => i^2)
def rest (q a n : Nat) := APInts q a first n \ (primeSlice q a n ∪ squares q a n)

theorem mass_difference {b : Nat} (hb : b ≤ n) :
    mass q a n - mass q a b = ∑ k ∈ APInts q a b n, vonMangoldt k := by
  have h : Ico (b+1) (n+1) = Ioc b n := by ext; simp
  rw [APInts,sum_filter,← h, sum_Ico_eq_sub _ (by omega)]
  rfl

theorem rest_parts (q a n : Nat) :
    primeSlice q a n ∪ squares q a n ⊆ APInts q a first n := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨hl,_,hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl,hr⟩
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨h,ha⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mp h₁,Nat.le_sqrt'.mp h₂⟩,ha⟩

theorem rest_disjoint (q a n : Nat) : Disjoint (primeSlice q a n) (squares q a n) := by
  rw [disjoint_left]
  intro i hi hm
  obtain ⟨m,_,rfl⟩ := mem_image.mp hm
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (mem_filter.mp hi).2.1

theorem rest_subset (hn : n ≤ last) :
    ((rest q a n).filter fun i => vonMangoldt i ≠ 0) ⊆ oddPowers := by
  intro m hm
  obtain ⟨hr,hl⟩ := mem_filter.mp hm
  obtain ⟨hAP,hnot⟩ := mem_sdiff.mp hr
  obtain ⟨hi,hrm⟩ := mem_filter.mp hAP
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  apply oddPowers_mem (h₂.trans hn) hl
  · exact fun hp => hnot (mem_union_left _ (mem_filter.mpr ⟨hi,hp,hrm⟩))
  · rintro k rfl
    exact hnot (mem_union_right _ (mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mpr h₁,Nat.le_sqrt'.mpr h₂⟩,hrm⟩,rfl⟩))

def oddMass (q a n : Nat) := ∑ i ∈ rest q a n, vonMangoldt i

theorem oddMass_bound (hn : n ≤ last) : 0 ≤ oddMass q a n ∧ oddMass q a n ≤ 3300 := by
  constructor
  · exact sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  · have he : oddMass q a n = ∑ i ∈ rest q a n with vonMangoldt i ≠ 0, vonMangoldt i := by
      rw [oddMass,sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : vonMangoldt x = 0 <;> simp [h]
    rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (rest_subset hn) (fun _ _ _ => vonMangoldt_nonneg)).trans
      oddPowers_mass

theorem sum_squares (q a n : Nat) :
    (∑ i ∈ squares q a n, vonMangoldt i) = ∑ i ∈ sqInputs q a n, vonMangoldt i := by
  rw [squares,sum_image]
  · exact sum_congr rfl fun _ _ => vonMangoldt_apply_pow (by decide)
  · intro i _ j _ h
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) h

theorem mass_partition (hn : first ≤ n) :
    mass q a n = mass q a first + logSum (primeSlice q a n) +
      (∑ i ∈ sqInputs q a n, vonMangoldt i) + oddMass q a n := by
  have he := sum_sdiff (f:=fun i => vonMangoldt i) (rest_parts q a n)
  rw [sum_union (rest_disjoint q a n),sum_squares,← mass_difference hn] at he
  have hp : (∑ i ∈ primeSlice q a n, vonMangoldt i) = logSum (primeSlice q a n) :=
    sum_congr rfl fun i hi => vonMangoldt_apply_prime (mem_filter.mp hi).2.1
  rw [hp] at he
  unfold oddMass rest
  linarith

def roots (q a : Nat) := (range q).filter fun b => b^2 % q = a % q

theorem roots_card (q a : Nat) :
    rootsFor q a q = (roots q a).card := by
  suffices h : ∀ n, rootsFor q a n = ∑ b ∈ range n, if b^2 % q = a % q then 1 else 0 by
    rw [roots,card_filter,h]
  intro n
  induction n with
  | zero => simp [rootsFor]
  | succ n ih =>
    change (if n*n % q = a % q then rootsFor q a n + 1 else rootsFor q a n) = _
    rw [sum_range_succ,ih,pow_two]
    split <;> simp

theorem root_unit (ha : a.Coprime q) (hi : i ∈ roots q a) : i.Coprime q := by
  have he : i^2 ≡ a [MOD q] := (mem_filter.mp hi).2
  exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
    (Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one))

theorem sqInputs_sum (hq : 0 < q) (hn : first ≤ n) :
    (∑ i ∈ sqInputs q a n, vonMangoldt i) =
      ∑ b ∈ roots q a, (mass q b n.sqrt - mass q b first.sqrt) := by
  have hmap : ∀ i ∈ sqInputs q a n, i % q ∈ roots q a := by
    intro i hi
    have hh : (i % q)^2 ≡ i^2 [MOD q] := (Nat.mod_modEq i q).pow _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hq),
      (show (i % q)^2 % q = i^2 % q from hh).trans (mem_filter.mp hi).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun i => i % q) hmap]
  refine sum_congr rfl fun b hb => ?_
  rw [mass_difference (Nat.sqrt_le_sqrt hn)]
  obtain ⟨hbr,hba⟩ := mem_filter.mp hb
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [sqInputs,APInts,mem_filter,Nat.mod_eq_of_lt (mem_range.mp hbr)]
  constructor
  · exact fun ⟨⟨hi,_⟩,he⟩ => ⟨hi,he⟩
  · rintro ⟨hi,he⟩
    have hm : i ≡ b [MOD q] := by rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hbr)]; exact he
    exact ⟨⟨hi, (show i^2 % q = b^2 % q from hm.pow 2).trans hba⟩,he⟩

abbrev Early := APRange first (Real.sqrt 7/2)

theorem early_estimate (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hn : 1 ≤ n) (hb : n ≤ first) :
    |mass q a n - (n:ℝ)/q.totient| ≤ (Real.sqrt 7/2) * Real.sqrt n := by
  have hh := h q a hq hu ha n (by exact_mod_cast hn) (by exact_mod_cast hb)
  rwa [Nat.floor_natCast] at hh

theorem early_bound (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hn : 1 ≤ n) (hb : n ≤ first) :
    |mass q a n - (n:ℝ)/q.totient| ≤ 450 := by
  have he := early_estimate h hq hu ha hn hb
  have h7 : Real.sqrt 7/2 ≤ 4/3 := by
    nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hm : Real.sqrt n ≤ 325 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · exact_mod_cast (hb.trans (by decide : first ≤ 325^2))
  exact he.trans ((mul_le_mul h7 hm (by positivity) (by norm_num)).trans (by norm_num))

theorem start_root : Nat.sqrt first = 324 := by
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide)))
    (Nat.le_sqrt'.mpr (by decide))

theorem start_bound (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) :
    |mass q a first.sqrt - (first.sqrt:ℝ)/q.totient| ≤ 25 := by
  rw [start_root]
  have he := early_estimate (n:=324) h hq hu ha (by decide) (by decide)
  have h7 : Real.sqrt 7/2 ≤ 4/3 := by
    nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hm : Real.sqrt ((324:ℕ):ℝ) ≤ 18 := by rw [Real.sqrt_le_iff];norm_num
  exact he.trans ((mul_le_mul h7 hm (by positivity) (by norm_num)).trans (by norm_num))

theorem close_sqrts (hm : 1900000000 ≤ m) (hn : n ≤ m+7864320) :
    n.sqrt ≤ m.sqrt + 100 := by
  have h₁ : 43000 ≤ m.sqrt := Nat.le_sqrt'.mpr ((by decide : 43000^2 ≤ 1900000000).trans hm)
  have h₂ : m < (m.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  nlinarith

def rootBase (q m : Nat) := m.sqrt*1000000/q.totient

theorem rootBase_close (hq : 0 < q) (hm : m ≤ n)
    (hclose : n.sqrt ≤ m.sqrt + 100) :
    |1000000*((n.sqrt:ℝ)/q.totient - (first.sqrt:ℝ)/q.totient) - rootBase q m| ≤
      425000000 := by
  have ht := Nat.totient_pos.mpr hq
  have ht' : (0:ℝ) < q.totient := by exact_mod_cast ht
  have hl : (rootBase q m:ℝ)*q.totient ≤ (m.sqrt:ℝ)*1000000 := by
    exact_mod_cast Nat.div_mul_le_self (m.sqrt*1000000) q.totient
  have hu : (m.sqrt:ℝ)*1000000 < ((rootBase q m:ℝ)+1)*q.totient := by
    have hh : m.sqrt*1000000 < (rootBase q m+1)*q.totient :=
      (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
    exact_mod_cast hh
  have ha : (1:ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from ht)
  have hn' : (n.sqrt:ℝ) ≤ (m.sqrt:ℝ)+100 := by exact_mod_cast hclose
  have hm' : (m.sqrt:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_le_sqrt hm
  rw [start_root,abs_le]
  norm_num
  constructor <;> field_simp <;> linarith

theorem one_root (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hm : 1900000000 ≤ m) (hl : m ≤ n) (hr : n ≤ m+7864320) (hn : n ≤ last) :
    |1000000*(mass q a n.sqrt-mass q a first.sqrt) - rootBase q m| ≤ 900000000 := by
  have h₁ : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num;omega)
  have h₂ : n.sqrt ≤ first := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    (hn.trans_lt (by decide : last < (first+1)^2)))
  have hx := abs_le.mp (early_bound h hq hu ha h₁ h₂)
  have hy := abs_le.mp (start_bound h hq hu ha)
  have hz := abs_le.mp (rootBase_close (q:=q) (by omega) hl (close_sqrts hm hr))
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem all_roots (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hm : 1900000000 ≤ m) (hl : m ≤ n) (hr : n ≤ m+7864320) (hn : n ≤ last)
    (hsmall : rootsFor q a q ≤ 8) :
    |1000000*(∑ i ∈ sqInputs q a n, vonMangoldt i) -
      ↑(rootsFor q a q * rootBase q m)| ≤ 7200000000 := by
  have h₀ : first ≤ n := by unfold first;omega
  rw [sqInputs_sum (by omega) h₀,roots_card,Nat.cast_mul,
    ← nsmul_eq_mul, ← sum_const,Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ roots q a, (900000000:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact one_root h hq hu (root_unit ha hi) hm hl hr hn
    _ ≤ 7200000000 := by
      rw [sum_const,nsmul_eq_mul,← roots_card]
      have hh : (rootsFor q a q:ℝ) ≤ 8 := by exact_mod_cast hsmall
      linarith only [hh]

theorem analytic_shift (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hm : 1900000000 ≤ m) (hl : m ≤ n) (hr : n ≤ m+7864320) (hn : n ≤ last)
    (hsmall : rootsFor q a q ≤ 8) :
    |1000000*mass q a n - (1000000*(first:ℝ)/q.totient +
      1000000*logSum (primeSlice q a n) + ↑(rootsFor q a q * rootBase q m))| ≤
       12000000000 := by
  have he := abs_le.mp (all_roots h hq hu ha hm hl hr hn hsmall)
  have hf := abs_le.mp (early_bound h hq hu ha (n:=first) (by decide) le_rfl)
  have ho := oddMass_bound (q:=q) (a:=a) hn
  rw [mass_partition (by unfold first;omega),mul_div_assoc,abs_le]
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,ho.1,ho.2]

def guardRoots (q : Nat) : Nat → Bool :=
  Nat.rec true (fun i h => h && if i.gcd q = 1 then decide (rootsFor q i q ≤ 8) else true)

def guardAll : Nat → Bool :=
  Nat.rec true (fun i h => h && guardRoots i i)

theorem guard_ok {b : Nat} (h : guardRoots q b = true) (ha : a.Coprime q) (hb : a < b) :
    rootsFor q a q ≤ 8 := by
  induction b with
  | zero => omega
  | succ b ih =>
    change (guardRoots q b && if b.gcd q = 1 then decide (rootsFor q b q ≤ 8) else true) = true at h
    rw [Bool.and_eq_true] at h
    rcases (show a < b ∨ a = b by omega) with h₁|rfl
    · exact ih h.1 h₁
    · simpa [ha.gcd_eq_one] using h.2

theorem guardAll_ok {b : Nat} (h : guardAll b = true) (hq : q < b) :
    guardRoots q q = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    change (guardAll b && guardRoots b b) = true at h
    rw [Bool.and_eq_true] at h
    rcases (show q < b ∨ q = b by omega) with h₁|rfl
    · exact ih h.1 h₁
    · exact h.2

theorem roots_bounded_of_check (h : guardAll 106 = true) (hq : 3 ≤ q) (hu : q ≤ 105)
    (ha : a.Coprime q) : rootsFor q a q ≤ 8 := by
  have hg := guardAll_ok (q:=q) h (by omega)
  have ha' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hr := guard_ok hg ha' (Nat.mod_lt _ (by omega))
  rwa [roots_card,roots, Nat.mod_mod,← show
    rootsFor q a q = ((range q).filter fun b => b^2 % q = a % q).card from roots_card q a] at hr
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem all_guard : guardAll 106 = true := by decide +kernel

theorem correctOfEarly (h : Early) {c : Cfg} (hc : Sound c) : Correction c := by
  intro k hk j hj ha x hx hlow hhigh
  let u := offset k
  let m := 30*u
  let n := ⌊x⌋₊
  have ha' : (m:ℝ) ≤ x := hlow
  have hl : m ≤ n := Nat.le_floor ha'
  have hr : n < 30*(u+Width) :=
    (Nat.floor_lt (by linarith : 0 ≤ x)).mpr hhigh
  have he : 2000000000 ≤ n := Nat.le_floor (by norm_num; exact hx)
  have hr' : n ≤ m+7864320 := by unfold m;unfold Width at hr;omega
  have hm : 1900000000 ≤ m := by omega
  have hn : n ≤ last := hr.le.trans (high_ceiling hk)
  have hsmall := roots_bounded_of_check all_guard hc.qlo hc.qhi ha
  unfold sample primePart bias rootCount
  rw [hc.phi]
  exact analytic_shift h hc.qlo hc.qhi ha hm hl hr' hn hsmall

def Listed (c : Cfg) : Prop :=
  ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
    |mass c.q (c.atR j) ⌊x⌋₊ - x/c.q.totient| ≤ x/24000

lemma listed_of_valid {c : Cfg} (hc : Sound c) {st : State} (hs : st.ok = true)
    (hv : Valid c 1272 0 st) : Listed c := by
  have hh := (hv hs).2
  intro j hj ha x hl hu
  have he : x < (10003520040:ℝ) := by linarith
  have hu' := hh.upper j hj ha x hl (by
    rw [show c.low (offset 1272) 0 = 10003520040 by simp [Cfg.low,offset,Width]]
    exact_mod_cast he)
  have hl' := hh.lower j hj ha x hl (by
    rw [show c.high (offset 1272) 0 = 10003520040 by simp [Cfg.high,offset,Width]]
    exact_mod_cast he)
  rw [hc.phi] at hu' hl'
  unfold sample at hu' hl'
  rw [abs_le]
  constructor <;> linarith only [hu',hl']
end
end G018Wheel
/-! The 167 residue profiles and passage from odd moduli to all parities.
    OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section
open Finset G018AP
variable {c : Cfg} {a : Nat}

def cfgOK (c : Cfg) : Bool := decide (
  3 ≤ c.q ∧ c.q ≤ 105 ∧ 0 < c.g ∧ c.g ∣ 30 ∧ c.g*c.d = c.q ∧
  0 < c.d ∧ c.d ≤ 105 ∧ c.b < c.g ∧ (30/c.g)*c.v % c.d = 1 % c.d ∧
  0 < c.e ∧ c.e.gcd c.d = 1 ∧ 64 ≤ c.w ∧ c.w ≤ 125 ∧
  0 < c.h ∧ c.B ∣ c.h ∧ c.φ = G018Packed.countAt c.q c.q)

theorem sound_of_ok {c : Cfg} (h : cfgOK c = true) : Sound c := by
  rw [cfgOK,decide_eq_true_eq,G018Packed.count_correct] at h
  obtain ⟨a,b,c',d,e,f,g,i,j,k,l,m,n,o,p,r⟩ := h
  exact ⟨a,b,c',d,e,f,g,i,j,k,Nat.coprime_iff_gcd_eq_one.mpr l,m,n,o,p,r⟩

def matched (xs : List Cfg) (q a : Nat) :=
  xs.any fun c => (c.q == q) && (a % c.g == c.b)

def checkAs (xs : List Cfg) (q : Nat) : Nat → Bool :=
  Nat.rec true (fun i h => h && if i.gcd q = 1 then matched xs q i else true)

def checkQs (xs : List Cfg) : Nat → Bool :=
  Nat.rec true (fun q h => h && if 3 ≤ q ∧ q % 4 ≠ 2 then checkAs xs q q else true)

theorem checked_as {xs : List Cfg} {q a n : Nat} (h : checkAs xs q n = true)
    (ha : a.Coprime q) (hl : a < n) : matched xs q a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (checkAs xs q n && if n.gcd q = 1 then matched xs q n else true) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : a = n
    · subst n; simpa [ha.gcd_eq_one] using h.2
    exact ih h.1 (by omega)

theorem checked_qs {xs : List Cfg} {q n : Nat} (h : checkQs xs n = true)
    (hq : 3 ≤ q) (h4 : q % 4 ≠ 2) (hu : q < n) : checkAs xs q q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (checkQs xs n && if 3 ≤ n ∧ n % 4 ≠ 2 then checkAs xs n n else true) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : q = n
    · subst n; simpa [hq,h4] using h.2
    exact ih h.1 (by omega)

theorem find_lane (hc : Sound c) (ha : a % c.g = c.b) :
    ∃ j < c.d, c.atR j ≡ a [MOD c.q] := by
  let z := slot c.w c.d (a/c.g*c.v)
  let j := z % c.d
  refine ⟨j,Nat.mod_lt _ hc.dp,?_⟩
  have he : c.w*j ≡ a/c.g*c.v [MOD c.d] := by
    apply ((Nat.mod_modEq z c.d).mul_left c.w).trans
    unfold z
    rw [slot_spec hc.wp hc.wd,Nat.ModEq,Nat.add_mul_mod_self_right]
  apply (((he.mul_left' 30).of_dvd hc.qdiv).add_right c.b).trans
  have hs := (hc.inv.mul_left' c.g).mul_right (a/c.g)
  rw [hc.gq,← mul_assoc c.g _ c.v,Nat.mul_div_cancel' hc.gd,mul_one] at hs
  have hm := hs.add_right (a % c.g)
  rw [Nat.div_add_mod] at hm
  rw [← ha,mul_comm (a/c.g) c.v,← mul_assoc]
  exact hm

def DirectBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → q % 4 ≠ 2 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ x/24000

theorem listed_band {xs : List Cfg} (h₁ : xs.all cfgOK = true)
    (h₂ : checkQs xs 106 = true) (h₃ : ∀ c ∈ xs, Listed c) : DirectBand := by
  intro q a hq hu h4 ha x hx hy
  have hq' := checked_qs h₂ hq h4 (by omega)
  have ha' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hm := checked_as hq' ha' (Nat.mod_lt _ (by omega))
  obtain ⟨c,hc,hf⟩ := List.any_eq_true.mp hm
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hf
  obtain ⟨rfl,hb⟩ := hf
  have hs := sound_of_ok (List.all_eq_true.mp h₁ c hc)
  have hg : c.g ∣ c.q := by rw [←hs.gq];exact dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd _ hg] at hb
  obtain ⟨j,hj,he⟩ := find_lane hs hb
  have hc' := Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one)
  have hfinal := h₃ c hc j hj hc' x hx hy
  rw [Nat.ModEq] at he
  simpa only [mass,he] using hfinal

-- Lift from m to 2*m using the observation in the verified cut
-- Task2151d33a3e5e4c787ae85cb5. Here it suffices to count powers of two
-- through exponent 33. There is no assumption on logarithmic asymptotics.
open ArithmeticFunction

theorem loss_even {q a n : Nat} (hn : n ≤ 10000000000)
    (hq : Nat.Coprime 2 q) (ha : a.Coprime (2*q)) :
    |mass (2*q) a n - mass q a n| ≤ 24 := by
  let f (m : Nat) := (range (n+1)).filter fun i => i % m = a % m
  have hsub : f (2*q) ⊆ f q := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(show i ≡ a [MOD 2*q] from he).of_dvd (dvd_mul_left q 2)⟩
  have he (m : Nat) : mass m a n = ∑ i ∈ f m, vonMangoldt i := by rw [mass];simp [f,sum_filter]
  have ha' : ¬ 2 ∣ a := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 q) ha).symm
  let S := f q \ f (2*q)
  let T := S.filter fun i => vonMangoldt i ≠ 0
  have ht : T ⊆ (Icc 1 33).image (fun i : Nat => 2^i) := by
    intro i hi
    obtain ⟨hs,hne⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    obtain ⟨hr,hm⟩ := mem_filter.mp h1
    have hi₂ : 2 ∣ i := by
      by_contra h
      have hd : i ≡ a [MOD 2] := by unfold Nat.ModEq;omega
      exact h2 (mem_filter.mpr ⟨hr,(Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨hd,hm⟩⟩)
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hne)
    have h2p := Nat.prime_two.dvd_of_dvd_pow hi₂
    have heq : 2 = p := (hp.eq_one_or_self_of_dvd _ h2p).resolve_left (by decide)
    subst p
    have hb : k < 34 := by
      rw [mem_range] at hr
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      exact (Nat.le_of_lt_succ hr).trans_lt (hn.trans_lt (by decide))
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,rfl⟩
  have hpos : 0 ≤ ∑ i ∈ S, vonMangoldt i := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_sub_comm,he,he,← sum_sdiff_eq_sub hsub,abs_of_nonneg hpos]
  have hne : (∑ i ∈ S, vonMangoldt i) = ∑ i ∈ T, vonMangoldt i := by
    rw [show T = S.filter (fun i => vonMangoldt i ≠ 0) from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : vonMangoldt i = 0 <;> simp [h]
  rw [hne]
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)).trans ?_
  calc
    _ = ∑ _i ∈ Icc 1 33, Real.log 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [vonMangoldt_apply_pow (by have hh := (mem_Icc.mp hi).1;omega),
        vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    _ ≤ 24 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      norm_num
      linarith [Real.log_two_lt_d9]

theorem log_band {x : ℝ} (hx : 2000000000 ≤ x) (hy : x ≤ 10000000000) :
    x/24000 + 24 < 9600/10^7*x/Real.log x := by
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hu : Real.log x ≤ 2303/100 := by
    have ht := Real.log_le_log (by linarith : 0 < x)
      (show x ≤ (10:ℝ)^10 by norm_num;exact hy)
    rw [Real.log_pow,Real.log_ten_eq] at ht
    norm_num at ht
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  rw [lt_div_iff₀ hl]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by linarith))
  linarith

def SmallBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x

theorem all_parities (h : DirectBand) : SmallBand := by
  intro q a hq hu ha x hx hy
  refine lt_of_le_of_lt ?_ (log_band hx hy)
  by_cases h4 : q % 4 ≠ 2
  · exact (h q a hq hu h4 ha x hx hy).trans (le_add_of_nonneg_right (by norm_num))
  let m := q/2
  have hm : q = 2*m := by unfold m;omega
  have ho : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold m;omega)
  rw [hm] at ha ⊢
  have hn : ⌊x⌋₊ ≤ 10000000000 := Nat.floor_le_of_le (by exact_mod_cast hy)
  have h₁ := loss_even hn ho ha
  have h₂ := h m a (by omega) (by omega) (by unfold m;omega)
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) x hx hy
  rw [Nat.totient_mul ho,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact (abs_sub_le _ (mass m a ⌊x⌋₊) _).trans (by rw [add_comm (x/24000)];exact add_le_add h₁ h₂)

def profiles := [c3v1,c3v2,c4v1,c5v1,c5v2,c5v3,c5v4,c7v0,c8v1,c9v1,c9v2,c11v0,c12v1,c12v5,c13v0,c15v1,c15v2,c15v4,c15v7,c15v8,c15v11,c15v13,c15v14,c16v1,c17v0,c19v0,c20v1,c20v3,c20v7,c20v9,c21v1,c21v2,c23v0,c24v1,c24v5,c25v1,c25v2,c25v3,c25v4,c27v1,c27v2,c28v1,c29v0,c31v0,c32v1,c33v1,c33v2,c35v1,c35v2,c35v3,c35v4,c36v1,c36v5,c37v0,c39v1,c39v2,c40v1,c40v3,c40v7,c40v9,c41v0,c43v0,c44v1,c45v1,c45v2,c45v4,c45v7,c45v8,c45v11,c45v13,c45v14,c47v0,c48v1,c48v5,c49v0,c51v1,c51v2,c52v1,c53v0,c55v1,c55v2,c55v3,c55v4,c56v1,c57v1,c57v2,c59v0,c60v1,c60v7,c60v11,c60v13,c60v17,c60v19,c60v23,c60v29,c61v0,c63v1,c63v2,c64v1,c65v1,c65v2,c65v3,c65v4,c67v0,c68v1,c69v1,c69v2,c71v0,c72v1,c72v5,c73v0,c75v1,c75v2,c75v4,c75v7,c75v8,c75v11,c75v13,c75v14,c76v1,c77v0,c79v0,c80v1,c80v3,c80v7,c80v9,c81v1,c81v2,c83v0,c84v1,c84v5,c85v1,c85v2,c85v3,c85v4,c87v1,c87v2,c88v1,c89v0,c91v0,c92v1,c93v1,c93v2,c95v1,c95v2,c95v3,c95v4,c96v1,c96v5,c97v0,c99v1,c99v2,c100v1,c100v3,c100v7,c100v9,c101v0,c103v0,c104v1,c105v1,c105v2,c105v4,c105v7,c105v8,c105v11,c105v13,c105v14]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem profiles_ok : profiles.all cfgOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem coverage : checkQs profiles 106 = true := by decide +kernel

theorem catalogue_complete (h : ∀ c ∈ profiles, Listed c) : SmallBand :=
  all_parities (listed_band profiles_ok coverage h)

end
end G018Wheel
