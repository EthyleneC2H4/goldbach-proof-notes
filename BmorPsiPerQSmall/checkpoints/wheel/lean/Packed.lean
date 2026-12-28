import APReduction

/-!
Packed verification of the normalized AP error. Written with OpenAI GPT-6 (Codex).
The one-step lcm identity and forcing idiom are adapted from Andrew V. Sutherland's
Schoenfeld proof, Apache 2.0, in Conjectures.Goldbach.RhSchoenfeldPsi.
All certificate values are checked by Lean kernel reduction.
-/

namespace G018Packed
noncomputable section
open Finset
-- Force the operand before using it more than once in a natural number reduction.
def bindN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun i _ => k (Nat.succ i)) x

def radix (n : Nat) := Nat.shiftLeft 1 (Nat.mul 64 n)
def push (n x : Nat) := Nat.shiftLeft x (Nat.mul 64 n)
def numer (a b : Nat) : Nat :=
  2000000 * a * (315*b^8 + 105*a^2*b^6 + 63*a^4*b^4 + 45*a^6*b^2 + 35*a^8)

def denom (b : Nat) := 315*b^9

def logK (p : Nat) : Nat :=
  if p = 1 then 0 else
    let k := Nat.log2 p
    let a := p - 2^k
    let b := p + 2^k
    693147*k + numer a b / denom b

def stepBase (n r : Nat) := Nat.div n (Nat.gcd n r)

def binary (d : Nat) := Nat.shiftLeft 1 d
-- Return the lcm and the packed vector for a+1 through a+2^d.
def build (d : Nat) : Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun a r => bindN (stepBase (Nat.succ a) r) fun w =>
      bindN (Nat.mul r w) fun s => bindN (logK w) fun x => (s,x))
    (fun j prev a r =>
      let h := binary j
      match prev a r with
      | (s,x) =>
        match prev (Nat.add a h) s with
        | (u,y) => bindN (Nat.add x (push h y)) fun z => (u,z))
    d

def packed (d : Nat) := push 1 (build d 0 1).2

theorem bindN_eq {α : Type} (n : ℕ) (k : ℕ → α) : bindN n k = k n := by
  cases n <;> rfl

def base (n : ℕ) := stepBase n (n-1).lcmUpto
def valN (n : ℕ) := if n = 0 then 0 else logK (base n)

lemma step_lim {n : ℕ} (r : ℕ) (hn : 0 < n) :
    0 < stepBase n r ∧ stepBase n r ≤ n := by
  have h := Nat.gcd_dvd_left n r
  change 0 < n / n.gcd r ∧ n / n.gcd r ≤ n
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn h) (Nat.gcd_pos_of_pos_left r hn),Nat.div_le_self _ _⟩

lemma lcm_update (n : ℕ) :
    n.lcmUpto * stepBase (n+1) n.lcmUpto = (n+1).lcmUpto := by
  have hs : (n+1).lcmUpto = Nat.lcm n.lcmUpto (n+1) := by
    rw [Nat.lcmUpto,Nat.lcmUpto,← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.lcm_insert, Nat.lcm_comm]
    rfl
  rw [hs,Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),Nat.gcd_comm]
  rfl

lemma lambda_log (n : ℕ) (hn : 0 < n) :
    ArithmeticFunction.vonMangoldt n = Real.log (base n : ℝ) := by
  cases n with
  | zero => omega
  | succ i =>
    have hi : 0 < i.lcmUpto := Nat.lcmUpto_pos i
    have hj := (step_lim i.lcmUpto (Nat.succ_pos i)).1
    have he : Real.log ((i+1:ℕ).lcmUpto:ℝ) = Real.log (i.lcmUpto:ℝ) +
        ArithmeticFunction.vonMangoldt (i+1) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto,← Chebyshev.psi_eq_log_lcmUpto,
        Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
        Nat.floor_natCast, ← insert_Icc_right_eq_Icc_add_one (by omega),
        sum_insert (by simp), add_comm]
    rw [← lcm_update i,Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at he
    exact (add_left_cancel he).symm

theorem log_formula {a b : ℕ} (hb : 0 < b) :
    1000000 * G018AP.series 5 ((a:ℝ)/b) = (numer a b:ℝ) / denom b := by
  have h0 : (b:ℝ) ≠ 0 := by positivity
  unfold G018AP.series numer denom
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

lemma log_round {a b : ℕ} (hb : 0 < b) :
    let x := ((numer a b / denom b:ℕ):ℝ)
    x ≤ 1000000 * G018AP.series 5 ((a:ℝ)/b) ∧
    1000000 * G018AP.series 5 ((a:ℝ)/b) ≤ x + 1 := by
  intro x
  rw [log_formula hb]
  have hd : 0 < denom b := by unfold denom; positivity
  have hc : 0 < (denom b:ℝ) := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hc]
    dsimp [x]
    exact_mod_cast Nat.div_mul_le_self (numer a b) (denom b)
  · apply le_of_lt
    rw [div_lt_iff₀ hc]
    dsimp [x]
    have h : numer a b < (numer a b / denom b + 1)*denom b :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast h

lemma logK_approx {p : ℕ} (h : 0 < p) (hu : p ≤ 2^20) :
    (logK p:ℝ) ≤ 1000000 * Real.log (p:ℝ) ∧
      1000000 * Real.log (p:ℝ) ≤ (logK p:ℝ) + 36 := by
  by_cases hone : p = 1
  · subst p; simp [logK]
  let k := p.log2
  let w := 2^k
  have kw : w ≤ p := Nat.log2_self_le h.ne'
  have hk : k < 21 := (Nat.log2_lt h.ne').mpr (by norm_num at hu ⊢; omega)
  have hh : (k:ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ hk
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
    _ ≤ 693147*(k:ℝ) + ↑(numer a b / denom b) + 36
  constructor <;> linarith only [u.1,u.2,l.1,l.2,low,high,h₃,hh]

theorem val_sound (n : ℕ) (hu : n ≤ 2^20) :
    (valN n:ℝ) ≤ 1000000 * ArithmeticFunction.vonMangoldt n ∧
    1000000 * ArithmeticFunction.vonMangoldt n ≤ (valN n:ℝ) + 36 ∧
    valN n ≤ 14000000 := by
  by_cases h : n = 0
  · subst n; norm_num [valN,ArithmeticFunction.map_zero]
  have hb : 0 < base n ∧ base n ≤ n := step_lim _ (Nat.pos_of_ne_zero h)
  have hk := logK_approx hb.1 (hb.2.trans hu)
  rw [valN,ite_eq_right h,lambda_log n (Nat.pos_of_ne_zero h)]
  refine ⟨hk.1,hk.2,?_⟩
  have hv : (0:ℝ) < base n := by exact_mod_cast hb.1
  have hh : (base n:ℝ) ≤ 2^20 := by exact_mod_cast hb.2.trans hu
  have hle := Real.log_le_log hv hh
  rw [Real.log_pow] at hle
  have hw : (logK (base n):ℝ) ≤ 14000000 := by
    push_cast at hle
    linarith only [hk.1,hle,G018AP.log2_interval.2]
  exact_mod_cast hw

def B : ℕ := 2^64
def G : ℕ := 2^63
theorem Bpos : 0 < B := by decide
theorem radix_eq (n : ℕ) : radix n = B^n := by
  change (1:ℕ) <<< (64*n) = (2^64)^n
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]

lemma push_eq (n x : ℕ) : push n x = x * B^n := by
  change x <<< (64*n) = x * (2^64)^n
  rw [Nat.shiftLeft_eq,pow_mul]

lemma binary_eq (d : ℕ) : binary d = 2^d := by
  change (1:ℕ) <<< d = _
  rw [Nat.shiftLeft_eq,one_mul]

def box (N : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * B^i

theorem box_split (n m : ℕ) (f : ℕ → ℕ) :
    box (n+m) f = box n f + box m (fun i => f (n+i)) * B^n := by
  unfold box
  rw [sum_range_add,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem build_ok (d a : ℕ) : build d a a.lcmUpto =
    ((a+2^d).lcmUpto,box (2^d) fun i => valN (a+i+1)) := by
  induction d generalizing a with
  | zero =>
    change (bindN (stepBase a.succ a.lcmUpto) fun w =>
      bindN (Nat.mul a.lcmUpto w) fun s => bindN (logK w) fun x => (s,x)) = _
    rw [bindN_eq,bindN_eq,bindN_eq]
    change (a.lcmUpto * stepBase (a+1) a.lcmUpto,_) = _
    rw [lcm_update]
    simp [box,valN,base]
  | succ d ih =>
    change (let h := binary d
            match build d a a.lcmUpto with
            | (s,x) =>
              match build d (Nat.add a h) s with
              | (u,y) => bindN (Nat.add x (push h y)) fun z => (u,z)) = _
    dsimp only
    rw [binary_eq,ih a]
    dsimp only
    change (match build d (a+2^d) (a+2^d).lcmUpto with
      | (u,y) => bindN (Nat.add (box _ _) (push (2^d) y)) fun z => (u,z)) = _
    rw [ih (a+2^d)]
    dsimp only
    rw [bindN_eq,push_eq,pow_succ,mul_two,box_split]
    simp only [Nat.add_eq,add_assoc]

theorem packed_eq (d : ℕ) : packed d = box (2^d+1) valN := by
  have h : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
  have e := build_ok d 0
  rw [h] at e
  rw [packed,e,push_eq,add_comm (2^d) 1,box_split]
  simp [box,valN,add_comm]

-- Equality of packed vectors only concerns the first N columns.
def Rep (N v : ℕ) (f : ℕ → ℕ) : Prop := v ≡ box N f [MOD B^N]

lemma box_add (N : ℕ) (f g : ℕ → ℕ) :
    box N (fun i => f i + g i) = box N f + box N g := by
  simp [box,add_mul,sum_add_distrib]

lemma box_mul (N c : ℕ) (f : ℕ → ℕ) :
    box N (fun i => c * f i) = c * box N f := by
  simp [box,Finset.mul_sum,mul_assoc]

variable {N x y : ℕ} {f g : ℕ → ℕ}
lemma Rep.self (N : ℕ) (f : ℕ → ℕ) : Rep N (box N f) f := Nat.ModEq.refl _
lemma Rep.zero (N : ℕ) : Rep N 0 (fun _ => 0) := by simp [Rep,box,Nat.ModEq]

lemma Rep.add (hx : Rep N x f) (hy : Rep N y g) :
    Rep N (x+y) (fun i => f i + g i) := by
  rw [Rep,box_add]
  exact Nat.ModEq.add hx hy

lemma Rep.smul (c : ℕ) (hx : Rep N x f) : Rep N (c*x) (fun i => c * f i) := by
  rw [Rep,box_mul]
  exact Nat.ModEq.mul_left c hx

lemma Rep.of_le {M : ℕ} (hx : Rep N x f) (hm : M ≤ N) : Rep M x f := by
  apply Nat.ModEq.trans (Nat.ModEq.of_dvd (pow_dvd_pow B hm) hx)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [box_split]
  simp [Nat.ModEq,Nat.add_mod]

lemma Rep.congr (hx : Rep N x f) (he : ∀ i < N, f i = g i) : Rep N x g := by
  have e : box N f = box N g :=
    Finset.sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
  rwa [Rep,← e]

def lag (q : ℕ) (f : ℕ → ℕ) (i : ℕ) := if q ≤ i then f (i-q) else 0

theorem box_lag (N q : ℕ) (f : ℕ → ℕ) : box (q+N) (lag q f) = box N f * B^q := by
  rw [box_split]
  have h0 : box q (lag q f) = 0 := by
    exact sum_eq_zero fun i hi => by simp [lag, Nat.not_le_of_lt (mem_range.mp hi)]
  simp [h0,lag]

lemma Rep.lagged (q : ℕ) (hx : Rep N x f) : Rep N (push q x) (lag q f) := by
  apply Rep.of_le (N := q+N) _ (Nat.le_add_left _ _)
  rw [Rep,push_eq,box_lag,pow_add]
  rw [mul_comm x,mul_comm (box N f),Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact congrArg (B^q * ·) (show x % B^N = box N f % B^N from hx)

lemma Rep.unshifted {M : ℕ} (hx : Rep N x f) (hm : M ≤ N) :
    Rep M (x % radix M) f := by
  simp only [Rep,radix_eq,Nat.ModEq,Nat.mod_mod]
  exact hx.of_le hm

def gate (N x y : ℕ) := radix N + x - (y % radix N)

lemma Rep.minus (hx : Rep N x f) (hy : Rep N y g) (hc : ∀ i < N, g i ≤ f i) :
    Rep N (gate N x y) (fun i => f i - g i) := by
  have hp : 0 < B^N := pow_pos Bpos N
  have eq : box N (fun i => f i - g i) + box N g = box N f := by
    rw [← box_add]
    exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (hc i (mem_range.mp hi))]
  have hy' : y % B^N ≡ box N g [MOD B^N] := by
    rw [Nat.ModEq,Nat.mod_mod]; exact hy
  apply Nat.ModEq.add_right_cancel hy'
  rw [eq,gate,radix_eq,Nat.sub_add_cancel (le_trans (Nat.mod_lt _ hp).le (Nat.le_add_right _ _))]
  rw [Nat.ModEq,Nat.add_mod_left]
  exact hx

theorem box_small (h : ∀ i < N, f i < B) : box N f < B^N := by
  induction N with
  | zero => simp [box]
  | succ n ih =>
    have hh := ih fun i hi => h i (by omega)
    have h₁ := h n (by omega)
    have e : box (n+1) f = box n f + f n * B^n := sum_range_succ _ _
    rw [e,pow_succ]
    calc
      _ < B^n + f n * B^n := Nat.add_lt_add_right hh _
      _ = B^n * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₁

lemma Rep.digit (hx : Rep N x f) (hh : ∀ i < N, f i < B) {i : ℕ} (hi : i < N) :
    x / B^i % B = f i := by
  have he := hx.of_le (show i+1 ≤ N from hi)
  rw [Rep,Nat.ModEq,Nat.mod_eq_of_lt (box_small (fun k (hk : k < i+1) => hh k (by omega)))] at he
  rw [← Nat.mod_mul_right_div_self,← pow_succ,he]
  have ee : box (i+1) f = box i f + f i * B^i := sum_range_succ _ _
  rw [ee,Nat.add_mul_div_right _ _ (pow_pos Bpos _),
      Nat.div_eq_of_lt (box_small (fun k (hk : k < i) => hh k (by omega))),zero_add]

def bit (i : ℕ) := 64*i+63

lemma Rep.high (hx : Rep N x f) (hh : ∀ i < N, f i < B) {i : ℕ} (hi : i < N) :
    x.testBit (bit i) = true ↔ G ≤ f i := by
  have hg : G*2 = B := by decide
  have hm : f i / G < 2 := (Nat.div_lt_iff_lt_mul (by decide:0<G)).mpr
    (by simpa only [mul_comm 2 G,hg] using hh i hi)
  have ha : 2^(bit i) = B^i * G := by rw [bit,pow_add,pow_mul];rfl
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,ha,← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self (x / B^i) G 2,hg,hx.digit hh hi]
  rw [← Nat.one_le_div_iff (by decide : 0 < G)]
  omega

-- Guard bits certify every selected inequality at once. No borrow is
-- permitted between adjacent columns, even at indices outside the mask.
def fits (N mask left right : ℕ) : Bool :=
  (mask &&& gate N right left) == mask

theorem fits_sound {mask left right : ℕ} {M rhs lhs : ℕ → ℕ}
    (hm : Rep N mask M) (hmb : ∀ i < N, M i < B)
    (hl : Rep N left lhs) (hr : Rep N right (fun i => G + rhs i))
    (h₁ : ∀ i < N, lhs i ≤ G) (h₂ : ∀ i < N, rhs i < G)
    (hfit : fits N mask left right = true) {i : ℕ} (hi : i < N)
    (hsel : G ≤ M i) : lhs i ≤ rhs i := by
  have pe := hr.minus hl (fun k hk => (h₁ k hk).trans (Nat.le_add_right _ _))
  have hbit := (hm.high hmb hi).mpr hsel
  have hs : (gate N right left).testBit (bit i) = true := by
    have eq := congrArg (fun w : ℕ => w.testBit (bit i)) (beq_iff_eq.mp hfit)
    simpa only [Nat.testBit_and,hbit,Bool.true_and] using eq
  have hsmall : ∀ k < N, G + rhs k - lhs k < B := by
    intro k hk
    have hu := h₂ k hk
    have ht : G+G = B := by decide
    omega
  have hcomp := (pe.high hsmall hi).mp hs
  have hpos : 0 < G := by decide
  omega

-- Multiply by a finite geometric progression and retain the low N columns.
def rawSeries (N q x : ℕ) :=
    (push (q * (N / q + 1)) x - x) / (radix q - 1)
def accumulate (N q x : ℕ) := rawSeries N q x % radix N

lemma raw_id {q : ℕ} (hq : 0 < q) (N x : ℕ) :
    rawSeries N q x * (B^q-1) + x ≡ 0 [MOD B^N] := by
  let k := q * (N / q + 1)
  have hd : B^q-1 ∣ x * B^k - x := by
    rw [← mul_tsub_one]
    exact dvd_mul_of_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one B (dvd_mul_right _ _)) _
  have he : rawSeries N q x = (x * B^k-x)/(B^q-1) := by
    rw [rawSeries,radix_eq,push_eq]
  have hi : x ≤ x * B^k := Nat.le_mul_of_pos_right _ (pow_pos Bpos _)
  rw [he,Nat.div_mul_cancel hd,Nat.sub_add_cancel hi,Nat.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_right (pow_dvd_pow B (Nat.lt_mul_div_succ N hq).le) _

theorem Rep.acc {q : ℕ} (hq : 0 < q) (hx : Rep N x f)
    (hstep : ∀ i < N, g i = f i + lag q g i) :
    Rep N (accumulate N q x) g := by
  have h1 : 1 ≤ B^q := Nat.one_le_pow q B Bpos
  have hp : Nat.Coprime (B^N) (B^q-1) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.of_dvd_left (show B ∣ B^q from
      (by simpa using pow_dvd_pow B (show 1 ≤ q from hq))) ((Nat.coprime_self_sub_right h1).mpr (by simp))
  let z := box N g
  have ht : Rep N (x+push q z) g := (hx.add ((Rep.self N g).lagged q)).congr
    (fun i hi => (hstep i hi).symm)
  have he : z * (B^q-1) + x ≡ 0 [MOD B^N] := by
    have he₁ : x + z * B^q ≡ z [MOD B^N] := by rw [← push_eq];exact ht
    have he₂ : z * B^q = z * (B^q-1) + z := by
      rw [Nat.mul_sub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h1)]
    rw [he₂, show x + (z * (B^q-1) + z) = z * (B^q-1) + x + z by ring] at he₁
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl z) (by simpa only [zero_add] using he₁)
  have hg : rawSeries N q x ≡ z [MOD B^N] :=
    Nat.ModEq.cancel_right_of_coprime hp.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) ((raw_id hq N x).trans he.symm))
  rw [accumulate,radix_eq,Rep,Nat.ModEq,Nat.mod_mod]
  exact hg

def ones (N : ℕ) := (radix N-1) / (B-1)

theorem ones_spec (N : ℕ) : Rep N (ones N) (fun _ => 1) := by
  rw [Rep,ones,radix_eq,← Nat.geomSum_eq (by decide : 2 ≤ B)]
  simp [box,Nat.ModEq]

def ramp (N : ℕ) := accumulate N 1 (push 1 (ones N))

theorem ramp_spec (N : ℕ) : Rep N (ramp N) (fun i => i) := by
  apply ((ones_spec N).lagged 1).acc (by decide)
  intro i _
  by_cases hi : 1 ≤ i <;> simp only [lag,hi,ite_true,ite_false] <;> omega

def current (q : ℕ) (h : ℕ → ℕ) (n : ℕ) :=
  ∑ k ∈ range (n+1), if k % q = n % q then h k else 0

def prev (q : ℕ) (h : ℕ → ℕ) (n : ℕ) :=
  ∑ k ∈ range n, if k % q = n % q then h k else 0

theorem current_add (q : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    current q h n = h n + prev q h n := by
  simp only [current,prev,sum_range_succ,ite_true,add_comm]

theorem prev_lag {q : ℕ} (hq : 0 < q) (h : ℕ → ℕ) (n : ℕ) :
    prev q h n = lag q (current q h) n := by
  rw [lag]
  split
  next ht =>
    obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le ht
    rw [et,add_comm q t,Nat.add_sub_cancel,prev,current,Nat.add_mod_right]
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro k hk hn
    simp only [mem_range] at hk hn
    refine ite_eq_right fun he => ?_
    have hd := (Nat.modEq_iff_dvd' (show t ≤ k by omega)).mp (show t ≡ k [MOD q] from he.symm)
    have := Nat.le_of_dvd (show 0 < k-t by omega) hd
    omega
  next ht =>
    apply sum_eq_zero
    intro k hk
    have hl := mem_range.mp hk
    exact ite_eq_right (by rw [Nat.mod_eq_of_lt (show k < q by omega),
      Nat.mod_eq_of_lt (show n < q by omega)];omega)

theorem Rep.ap {q : ℕ} (hq : 0 < q) (hx : Rep N x f) :
    Rep N (accumulate N q x) (current q f) ∧
    Rep N (push q (accumulate N q x)) (prev q f) := by
  have h₁ : Rep N (accumulate N q x) (current q f) :=
    hx.acc hq fun i _ => by rw [current_add,prev_lag hq]
  exact ⟨h₁,(h₁.lagged q).congr (fun i _ => (prev_lag hq f i).symm)⟩

def unitAt (q i : ℕ) := if q.gcd i = 1 then 1 else 0
def coprimeBits (q i : ℕ) := G * unitAt q i
def firstBits (q i : ℕ) := if i < q then coprimeBits q i else 0

def countAt (q : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i n => n + unitAt q i)
def flagAt (q : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i n => n + push i (coprimeBits q i))
def mask (N q : ℕ) := accumulate N q (flagAt q q)

lemma count_correct (q : ℕ) : countAt q q = q.totient := by
  have h : ∀ s, countAt q s = ∑ i ∈ range s, unitAt q i := by
    intro s
    induction s with
    | zero => simp [countAt]
    | succ i ih =>
      rw [sum_range_succ,← ih]
      rfl
  rw [h,Nat.totient_eq_card_coprime,Finset.card_filter]
  simp only [unitAt, Nat.coprime_iff_gcd_eq_one]

lemma first_correct {q : ℕ} (h : q ≤ N) : Rep N (flagAt q q) (firstBits q) := by
  have h1 : flagAt q q = box q (coprimeBits q) := by
    suffices hh : ∀ s, flagAt q s = box s (coprimeBits q) from hh q
    intro s
    induction s with
    | zero => simp [flagAt,box]
    | succ i ih =>
      change flagAt q i + push i (coprimeBits q i) = _
      rw [ih,push_eq]
      exact (sum_range_succ _ _).symm
  have h2 : box N (firstBits q) = box q (coprimeBits q) := by
    unfold box firstBits
    simp only [ite_mul,zero_mul,← sum_filter]
    rw [show (range N).filter (fun i => i < q) = range q by
      ext i; simp only [mem_filter,mem_range];omega]
  rw [Rep,h1,h2]

theorem mask_correct {q : ℕ} (hq : 0 < q) (h : q ≤ N) :
    Rep N (mask N q) (coprimeBits q) := by
  apply (first_correct h).acc hq
  intro i _
  rcases lt_or_ge i q with hl|hl
  · simp [firstBits,hl,lag,Nat.not_le_of_lt hl]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [add_comm q t]
    simp [lag,firstBits,coprimeBits,unitAt,Nat.gcd_add_self_right]

theorem mask_small (q i : ℕ) : coprimeBits q i < B := by
  rw [coprimeBits,unitAt]
  split <;> simp only [mul_one,mul_zero] <;> decide

theorem mask_get {q i : ℕ} (h : i.Coprime q) : G ≤ coprimeBits q i := by
  simp [coprimeBits,unitAt,h.symm.gcd_eq_one]

-- Threshold k first contributes at ceil(k^2/28).
def start (k : ℕ) := (k*k+27)/28

theorem start_iff (k i : ℕ) : start k ≤ i ↔ k ≤ Nat.sqrt (28*i) := by
  rw [start,Nat.le_sqrt]
  omega

lemma start_mono : Monotone start := by
  intro i j hij
  exact (start_iff _ _).mpr (hij.trans ((start_iff _ _).mp le_rfl))

def sparks (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun a => radix (start (a+1) - start a))
    (fun j prev a =>
      let b := a + binary j
      prev a + push (start b - start a) (prev b)) d

lemma spark_sum (d a : ℕ) :
    sparks d a * B^(start a) =
    ∑ i ∈ range (2^d), B^(start (a+i+1)) := by
  induction d generalizing a with
  | zero =>
    change radix _ * B^(start a) = _
    simp only [radix_eq,← pow_add,Nat.sub_add_cancel (start_mono (Nat.le_succ a))]
    simp
  | succ d ih =>
    change (sparks d a + push (start (a + binary d) - start a)
      (sparks d (a + binary d))) * B^(start a) = _
    rw [binary_eq,push_eq,add_mul,ih a,mul_assoc,← pow_add,
      Nat.sub_add_cancel (start_mono (Nat.le_add_right a (2^d))),ih (a+2^d),
      pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]

def pulse (T n : ℕ) := ∑ i ∈ range T, if start (i+1) = n then 1 else 0
def rootCol (T n : ℕ) := min T (Nat.sqrt (28*n))

lemma singleton_rep (N k : ℕ) : Rep N (B^k) (fun i => if k = i then 1 else 0) := by
  by_cases h : k < N
  · have he : box N (fun i => if k = i then 1 else 0) = B^k := by
      unfold box
      simp [ite_mul,Finset.sum_ite_eq,h]
    rw [Rep,he]
  · have he : box N (fun i => if k = i then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have : k ≠ i := by have h' := mem_range.mp hi;omega
      simp [this]
    rw [Rep,he,Nat.modEq_zero_iff_dvd]
    exact pow_dvd_pow B (by omega)

theorem sparks_rep (N d : ℕ) : Rep N (sparks d 0) (pulse (2^d)) := by
  have he := spark_sum d 0
  simp only [zero_add,show start 0 = 0 by decide,pow_zero,mul_one] at he
  rw [he]
  suffices ∀ t : ℕ, Rep N (∑ i ∈ range t, B^(start (i+1))) (pulse t) from this _
  intro t
  induction t with
  | zero => rw [sum_range_zero];exact (Rep.zero N).congr (fun i _ => by simp [pulse])
  | succ t ih =>
    rw [sum_range_succ]
    exact (ih.add (singleton_rep N (start (t+1)))).congr (fun i _ => (sum_range_succ _ _).symm)

theorem counts (T n : ℕ) : (∑ j ∈ range (n+1), pulse T j) = rootCol T n := by
  unfold pulse rootCol
  rw [sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff,start_iff]
  rw [← Finset.card_filter]
  have h : (range T).filter (fun i => i+1 ≤ Nat.sqrt (28*n)) = range (min T (Nat.sqrt (28*n))) := by
    ext i
    simp only [mem_filter,mem_range,lt_min_iff]
    omega
  rw [h,Finset.card_range]

def rootVec (N d : ℕ) := accumulate N 1 (sparks d 0)

theorem rootVec_spec (N d : ℕ) : Rep N (rootVec N d) (rootCol (2^d)) := by
  apply ((sparks_rep N d).ap (by decide : 0 < 1)).1.congr
  intro i _
  simpa [current,Nat.mod_one] using counts (2^d) i

def compareOne (N q w r u s : ℕ) : Bool :=
  bindN (countAt q q) fun m =>
  bindN (mask N q) fun z =>
  bindN (accumulate N q w) fun y =>
    fits N z (1000000 * r) (G * u + m * (push q y + 250000*s)) &&
    fits N z (m * (y + 36 * (r+u))) (G * u + (1000000 * r + m * (250000*s)))

def runTests (N w r u s q : ℕ) : ℕ → Bool :=
  Nat.rec true (fun i seen => seen && compareOne N (q+i) w r u s)

def verify (d h q t : ℕ) : Bool :=
  bindN (binary d + 1) fun N =>
  bindN (packed d) fun w =>
  bindN (ramp N) fun r =>
  bindN (ones N) fun u =>
  bindN (rootVec N h) fun s =>
    runTests N w r u s q t

def ValidPoint (T q n : ℕ) : Prop :=
  1000000 * n ≤ q.totient * (prev q valN n + 250000 * rootCol T n) ∧
  q.totient * (current q valN n + 36 * (n+1)) ≤
    1000000 * n + q.totient * (250000 * rootCol T n)

lemma sum_caps (q n T : ℕ) (hn : n ≤ 2^20) :
    prev q valN n ≤ 15000000000000 ∧
    current q valN n ≤ 15000000000000 ∧ rootCol T n ≤ 5500 := by
  have hv : current q valN n ≤ (n+1)*14000000 := by
    calc
      _ ≤ ∑ _k ∈ range (n+1), 14000000 := by
        apply sum_le_sum
        intro k hk
        have h := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hn
        split
        · exact (val_sound k h).2.2
        · omega
      _ = _ := by simp
  have hu : Nat.sqrt (28*n) < 5501 := Nat.sqrt_lt.mpr (by norm_num at hn ⊢; omega)
  rw [current_add] at hv ⊢
  unfold rootCol
  norm_num at hn
  omega

lemma compare_sound {q w r u s T : ℕ} (hq : 0 < q) (hu : q ≤ 105)
    (hN : 105 ≤ N) (hcap : N ≤ 2^20+1)
    (hw : Rep N w valN) (hr : Rep N r (fun i => i))
    (ho : Rep N u (fun _ => 1)) (hs : Rep N s (rootCol T))
    (hc : compareOne N q w r u s = true) :
    ∀ i < N, i.Coprime q → ValidPoint T q i := by
  rw [compareOne,bindN_eq,bindN_eq,bindN_eq,count_correct,Bool.and_eq_true] at hc
  obtain ⟨hy,hz⟩ := hw.ap hq
  have maskOk := mask_correct hq (hu.trans hN)
  have maskBd : ∀ k < N, coprimeBits q k < B := fun k _ => mask_small q k
  have hf : q.totient ≤ 105 := (Nat.totient_le _).trans hu
  intro i hi hco
  refine ⟨fits_sound maskOk maskBd (hr.smul 1000000)
    ((ho.smul G).add ((hz.add (hs.smul 250000)).smul q.totient)) ?_ ?_ hc.1 hi (mask_get hco),
    fits_sound maskOk maskBd
    ((hy.add ((hr.add ho).smul 36)).smul q.totient)
    ((ho.smul G).add ((hr.smul 1000000).add ((hs.smul 250000).smul q.totient))) ?_ ?_ hc.2 hi
    (mask_get hco)⟩
  · intro k hk
    unfold G
    norm_num at hcap ⊢
    omega
  · intro k hk
    obtain ⟨hp,_,ht⟩ := sum_caps q k T (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul hf (Nat.add_le_add hp (Nat.mul_le_mul_left 250000 ht)))
      (by decide)
  · intro k hk
    obtain ⟨_,hc',_⟩ := sum_caps q k T (by omega)
    exact (Nat.mul_le_mul hf (Nat.add_le_add hc' (Nat.mul_le_mul_left 36
       (show k+1 ≤ 1048577 by norm_num at hcap;omega)))).trans (by decide)
  · intro k hk
    obtain ⟨_,_,ht⟩ := sum_caps q k T (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add
      (Nat.mul_le_mul_left 1000000 (show k ≤ 1048576 by norm_num at hcap;omega))
      (Nat.mul_le_mul hf (Nat.mul_le_mul_left 250000 ht))) (by decide)

theorem run_get {w r u s q t : ℕ} (h : runTests N w r u s q t = true) :
    ∀ i < t, compareOne N (q+i) w r u s = true := by
  induction t with
  | zero => intro i hi;omega
  | succ t ih =>
    change (runTests N w r u s q t && compareOne N (q+t) w r u s) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact h₂
    · exact ih h₁ i h'

theorem verified_point {d h a t : ℕ} (hn : 105 ≤ 2^d+1) (hd : d ≤ 20)
    (hv : verify d h a t = true) {q n : ℕ} (hq : 3 ≤ q) (hu : q ≤ 105)
    (h₁ : a ≤ q) (h₂ : q < a+t)
    (hi : n ≤ 2^d) (hc : n.Coprime q) : ValidPoint (2^h) q n := by
  rw [verify,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,binary_eq] at hv
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h₁
  have hx : Rep (2^d+1) (packed d) valN := by rw [packed_eq];exact Rep.self _ _
  have hb : 2^d+1 ≤ 2^20+1 := Nat.succ_le_succ (Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hd)
  exact compare_sound (by omega) hu hn hb hx (ramp_spec _) (ones_spec _) (rootVec_spec _ _)
    (run_get hv i (by omega)) n (by omega) hc

open G018AP

theorem current_close {q n : ℕ} (hn : n ≤ 2^20) :
    1000000 * mass q n n ≤ (current q valN n:ℝ) + 36 * ((n:ℝ)+1) := by
  rw [mass,current,Finset.mul_sum,Nat.cast_sum]
  have hu : 36*((n:ℝ)+1) = ∑ _k ∈ range (n+1), (36:ℝ) := by
    simp [mul_comm]
  rw [hu,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  split
  next => exact (val_sound k ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hn)).2.1
  next => simp

theorem prev_close {q n : ℕ} (hn : n ≤ 2^20) :
    (prev q valN n:ℝ) ≤ 1000000 *
      ∑ i ∈ range n, if i % q = n % q then ArithmeticFunction.vonMangoldt i else 0 := by
  rw [prev,Finset.mul_sum,Nat.cast_sum]
  apply sum_le_sum
  intro k hk
  split
  next => exact (val_sound k ((mem_range.mp hk).le.trans hn)).1
  next => simp

lemma slack_le (T n : ℕ) :
    250000 * (rootCol T n:ℝ) ≤ 1000000 * (Real.sqrt 7/2) * Real.sqrt n := by
  have h : rootCol T n ≤ Nat.sqrt (28*n) := min_le_right _ _
  have hsq := Nat.le_sqrt'.mp h
  have e : (rootCol T n:ℝ)^2 ≤ 28*(n:ℝ) := by exact_mod_cast hsq
  have e' := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq (by positivity),show (28:ℝ)*n = 2^2*(7*n) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (by norm_num)] at e'
  linarith

lemma coprime_shift {q a n : ℕ} (ha : a.Coprime q) (he : n % q = a % q) : n.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm n q,Nat.gcd_rec q n,he,← Nat.gcd_rec q a]
  exact ha.symm.gcd_eq_one

theorem right_test {q n a T : ℕ} (h : ValidPoint T q n) (hn : 0 < n)
    (hu : n ≤ 2^20) (he : n % q = a % q) :
    -((Real.sqrt 7/2)*(q.totient:ℝ)) ≤ R (scaled q a n) n := by
  have h₁ : (q.totient:ℝ)*((current q valN n:ℝ)+36*((n:ℝ)+1)) ≤
      1000000*(n:ℝ)+q.totient*(250000*(rootCol T n:ℝ)) := by exact_mod_cast h.2
  have hh := mul_le_mul_of_nonneg_left (current_close (q:=q) hu) (Nat.cast_nonneg q.totient)
  have hs := mul_le_mul_of_nonneg_left (slack_le T n) (Nat.cast_nonneg q.totient)
  have hₘ : mass q n n = mass q a n := by simp only [mass,he]
  rw [hₘ] at hh
  rw [R,scaled,le_div_iff₀ (by positivity)]
  linarith only [h₁,hh,hs]

lemma after {q a n : ℕ} (hq : 0 < q) :
    ∃ m, n < m ∧ m ≤ n+q ∧ m % q = a % q := by
  let x := n+1
  let d := (a+q-x % q) % q
  refine ⟨x+d,by dsimp [x];omega,?_ ,?_⟩
  · have hd : d < q := Nat.mod_lt _ hq
    dsimp [x];omega
  · have hh : x % q ≤ a+q := by have := Nat.mod_lt x hq;omega
    rw [Nat.add_mod]
    have hd : d % q = (a+q-x % q) % q := Nat.mod_mod _ _
    rw [hd, Nat.add_mod_mod, Nat.add_sub_of_le hh, Nat.add_mod_right]

lemma interval_flat {q n m a : ℕ} (hn : n < m) (hl : m ≤ n+q)
    (he : m % q = a % q) :
    mass q a n = ∑ k ∈ range m, if k % q = m % q then ArithmeticFunction.vonMangoldt k else 0 := by
  rw [mass,he]
  refine sum_subset (range_mono hn) ?_
  intro k hk hnk
  simp only [mem_range] at hk hnk
  refine ite_eq_right fun h' => ?_
  have hd := (Nat.modEq_iff_dvd' hk.le).mp (show k ≡ m [MOD q] from h'.trans he.symm)
  have := Nat.le_of_dvd (show 0 < m-k by omega) hd
  omega

theorem left_test {q n m a T : ℕ} (h : ValidPoint T q m) (hn : n < m)
    (hu : m ≤ 2^20) (hl : m ≤ n+q) (he : m % q = a % q) :
    R (scaled q a n) m ≤ (Real.sqrt 7/2)*(q.totient:ℝ) := by
  have h₁ : 1000000*(m:ℝ) ≤ (q.totient:ℝ)*((prev q valN m : ℝ)+250000*(rootCol T m:ℝ)) := by
    exact_mod_cast h.1
  have hh := mul_le_mul_of_nonneg_left (prev_close (q:=q) hu) (Nat.cast_nonneg q.totient)
  have hs := mul_le_mul_of_nonneg_left (slack_le T m) (Nat.cast_nonneg q.totient)
  rw [← interval_flat hn hl he] at hh
  have hp : 0 < m := by omega
  rw [R,scaled,div_le_iff₀ (by positivity)]
  linarith only [h₁,hh,hs]

theorem all_jumps {M q a T : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (hM : M+q ≤ 2^20)
    (check : ∀ i ≤ M+q, i.Coprime q → ValidPoint T q i) :
    Jumps q a 1 M (Real.sqrt 7/2) := by
  have left (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ M) (x : ℝ)
      (hx : 0 < x) (hx' : x ≤ (n:ℝ)+1) :
      R (scaled q a n) x ≤ (Real.sqrt 7/2)*(q.totient:ℝ) := by
    obtain ⟨m,hm,hl,he⟩ := after (n:=n) (a:=a) hq
    have hml : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    exact (up (nn q a n) hx (hx'.trans hml)).trans
      (left_test (check m (by omega) (coprime_shift ha he)) hm (by omega) hl he)
  refine ⟨?_,?_,?_⟩
  · intro n hn hm hw
    rcases hw with rfl|e
    · have hz : mass q a 1 = 0 := by
        have h1 : ArithmeticFunction.vonMangoldt 1 = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_one
        simp [mass,sum_range_succ,h1,ArithmeticFunction.map_zero]
      rw [R,scaled,hz]
      norm_num
      exact (neg_nonpos.mpr (by positivity)).trans (by norm_num)
    · exact right_test (check n (by omega) (coprime_shift ha e.1)) hn (by omega) e.1
  · intro n hn hu _
    exact left n hn hu.le _ (by positivity) le_rfl
  · by_cases h : M = 0
    · simp [h,R]
    · exact left M (by omega) le_rfl _ (by positivity) (by linarith)

theorem finite_check {d h M : ℕ} (hd : d ≤ 20) (hu : M+105 ≤ 2^d)
    (hv : verify d h 3 103 = true) : ReducedCheck M (Real.sqrt 7/2) := by
  intro q hq a ha
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hq
  have hd' : 2^d ≤ (2:ℕ)^20 := Nat.pow_le_pow_right (by decide) hd
  apply all_jumps (T := 2^h) (by omega) (Finset.mem_filter.mp ha).2 (by omega)
  intro i hi hc
  exact verified_point (by omega) hd hv hl hh hl (by omega) (by omega) hc

theorem finite_best {d h M : ℕ} (hd : d ≤ 20) (hu : M+105 ≤ 2^d) (hl : 7 ≤ M)
    (hv : verify d h 3 103 = true) :
    IsLeast {c : ℝ | APRange M c} (Real.sqrt 7/2) :=
  optimal_of_check hl (finite_check hd hu hv)


end
end G018Packed

#print axioms G018Packed.val_sound
#print axioms G018Packed.build_ok
#print axioms G018Packed.fits_sound
#print axioms G018Packed.Rep.ap
#print axioms G018Packed.compare_sound
#print axioms G018Packed.finite_best
