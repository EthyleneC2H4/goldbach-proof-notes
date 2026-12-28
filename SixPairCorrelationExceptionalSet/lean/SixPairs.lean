import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Exceptional
import Mathlib.NumberTheory.DiophantineApproximation.Basic


/-!
Dyadic exceptional sets for the six deep-arc Type II questions on the
Goldbach desk. This file makes no assertion that the exception set is
empty. See individual statements case1793,...,case1798 for power bounds,
and sparse1793,...,sparse1798 for exact equivalences, including the weak
real-part inequality for the last question. The cutoffs and definitions
come from the original Goldbach desk tasks. We rely on Mathlib and the
previous finite B12 development, including the divisor bound credited
there. Proof developed with OpenAI GPT-6 and Codex.
-/

namespace G018Balanced
open Finset Filter MeasureTheory G018Arc G018Rare
open scoped Classical Interval
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {n q b a t i j d s u X M : ℕ} {R x y ε η C : ℝ}

/- Choose the first return of the rotation to an interval of radius 1/T.
This avoids any assumption about reduction of the approximating fraction. -/
def back (T : ℕ) (x : ℝ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ a : ℤ, |(d:ℝ)*x-a| ≤ 1/(T:ℝ)

def gap (q : ℕ) : ℝ := 1/(2*q)

lemma gap_pos (h : 0 < q) : 0 < gap q := by unfold gap; positivity

lemma separated {T : ℕ} (ht : 0 < T) (hq : back T x q)
    (he : ∀ d < q, ¬ back T x d) (hd : 0 < d) (h : d < q) (b : ℤ) :
    gap q < |(d:ℝ)*x-b| := by
  obtain ⟨hq,a,ha⟩ := hq
  have hp : (1:ℝ)/T < |(d:ℝ)*x-b| :=
    lt_of_not_ge fun hz => he d h ⟨hd,b,hz⟩
  by_contra! hc
  have hq' : (0:ℝ) < q := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have hdq : (d:ℝ) < q := by exact_mod_cast h
  have hv := hp.trans_le hc
  rw [gap,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at hv
  have h₁ : (d:ℝ)*|(q:ℝ)*x-a| < 1/2 := by
    refine (mul_le_mul_of_nonneg_left ha hd'.le).trans_lt ?_
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith only [hdq,hv]
  have h₂ : (q:ℝ)*|(d:ℝ)*x-b| ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hc hq'.le).trans_eq ?_
    rw [gap]
    field_simp
  have h₃ : |((q:ℤ)*b - (d:ℤ)*a:ℤ)| < 1 := by
    have he' : |(q:ℝ)*b - (d:ℝ)*a| < 1 := by
      rw [show (q:ℝ)*b - (d:ℝ)*a = (d:ℝ)*((q:ℝ)*x-a) - (q:ℝ)*((d:ℝ)*x-b) by ring]
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul,abs_mul,abs_of_pos hd',abs_of_pos hq']
      linarith only [h₁,h₂]
    exact_mod_cast he'
  have hzero : (q:ℤ)*b - (d:ℤ)*a = 0 := by
    by_contra hn;exact (Int.one_le_abs hn).not_gt h₃
  have he' : (q:ℝ)*b - (d:ℝ)*a = 0 := by exact_mod_cast hzero
  have hlast : (q:ℝ)*|(d:ℝ)*x-b| = (d:ℝ)*|(q:ℝ)*x-a| := by
    have zv : (q:ℝ)*((d:ℝ)*x-b) = (d:ℝ)*((q:ℝ)*x-a) := by linarith only [he']
    have ez := congrArg (fun z : ℝ => |z|) zv
    rwa [abs_mul,abs_mul,abs_of_pos hd',abs_of_pos hq'] at ez
  have em := mul_lt_mul_of_pos_left hp hq'
  rw [hlast] at em
  exact em.not_ge (mul_le_mul hdq.le ha (abs_nonneg _) hq'.le)

lemma cube_edges (n : ℕ) :
    (Q2 n)^3 ≤ n ∧ n < (Q2 n+1)^3 := by
  have h : ((n:ℝ)^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hv := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))
  have hl := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  have hb := (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 3).trans_eq h
  have hc := (show (n:ℝ) < _ from h.symm.trans_lt
    (pow_lt_pow_left₀ hl (by positivity) (by decide : (3:ℕ) ≠ 0)))
  unfold Q2
  constructor
  · exact_mod_cast hb
  · exact_mod_cast hc

structure Mesh (x : ℝ) (u q : ℕ) : Prop where
  positive : 0 < q
  bottom : Q2 u < q
  top : q ≤ 8*(Q2 u)^2
  inside : 2*q ≤ u
  dist : ∀ {d : ℕ}, 0 < d → d < q → ∀ b : ℤ, gap q < |(d:ℝ)*x-b|

lemma mesh (hc : Control X R) (hu : u ∈ band X) (hX : 4096 ≤ X)
    (hx : x ∈ circle) (hout : x ∉ region u) : ∃ q, Mesh x u q := by
  have hup := in_pos hc hu
  have hQ := Qpos hup
  have hge : 16 ≤ Q2 u := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (by omega : Q2 u+1 ≤ 16) 3
    have hl := (cube_edges u).2
    have he := (in_band hu).1
    omega
  let T := 8 * (Q2 u)^2
  have hp : 0 < T := by unfold T;positivity
  have hT : 2*T ≤ u := by
    refine le_trans ?_ (cube_edges u).1
    rw [pow_succ' (Q2 u) 2]
    unfold T
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hge
  have hs : (1:ℝ)/T ≤ sep u := by
    have htu : u ≤ Q2 u*T := by
      refine (cube_edges u).2.le.trans ?_
      have hi := Nat.pow_le_pow_left (by omega : Q2 u+1 ≤ 2*Q2 u) 3
      exact hi.trans (by unfold T;exact le_of_eq (by ring))
    rw [sep,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast htu
  have ex : ∃ d, back T x d := by
    obtain ⟨k,hk,_,he⟩ := Real.exists_nat_abs_mul_sub_round_le x hp
    exact ⟨k,hk,_,he.trans (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
  let j := Nat.find ex
  have hj : back T x j := Nat.find_spec ex
  have hb : Q2 u < j := by
    by_contra! h
    obtain ⟨h₀,a,ha⟩ := hj
    exact (sep_mul hc hu hx hout h₀ h a).not_ge (ha.trans hs)
  have htop : j ≤ T := by
    obtain ⟨k,hk,ht,he⟩ := Real.exists_nat_abs_mul_sub_round_le x hp
    exact le_trans (Nat.find_min' ex ⟨hk,_,he.trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))⟩) ht
  exact ⟨j,hj.1,hb,htop,(Nat.mul_le_mul_left _ htop).trans hT,
    fun hd hf z => separated hp hj (fun _ => Nat.find_min ex) hd hf z⟩

def coord (e : Bool) (x : ℝ) (a b : ℕ) := edgeDist e (location x a b)
def slot (q : ℕ) (z : ℝ) := ⌊z/gap q⌋₊
def label (q : ℕ) (e : Bool) (x : ℝ) (a b : ℕ) := slot q (coord e x a b)

lemma coord_unit (e : Bool) (x : ℝ) (a b : ℕ) : 0 ≤ coord e x a b ∧ coord e x a b ≤ 1 := by
  have hp := Int.fract_nonneg (((a:ℝ)-b)*x)
  have hl := Int.fract_lt_one (((a:ℝ)-b)*x)
  cases e <;> simp only [coord,edgeDist,Bool.false_eq_true,ite_true,ite_false,location] <;>
    constructor <;> linarith

lemma label_cap (h : Mesh x u q) (a b : ℕ) (e : Bool) : label q e x a b ≤ u := by
  have hp := gap_pos h.positive
  refine le_trans ?_ h.inside
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hp,gap]
  push_cast
  rw [mul_one_div,div_self (by have := h.positive;positivity)]
  exact (coord_unit e x a b).2

lemma slot_near (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : slot q x = slot q y) :
    |x-y| < gap q := by
  have hp := gap_pos hq
  have h₁ : (slot q x:ℝ) ≤ x/gap q := Nat.floor_le (by positivity)
  have h₂ : x/gap q < (slot q x:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (slot q y:ℝ) ≤ y/gap q := Nat.floor_le (by positivity)
  have h₄ : y/gap q < (slot q y:ℝ)+1 := Nat.lt_floor_add_one _
  rw [he] at h₁ h₂
  rw [← div_lt_one hp,← abs_of_pos hp,← abs_div,sub_div,abs_lt]
  constructor <;> linarith

lemma shift_neq {c : ℕ} (h : Mesh x u q) (hd : b/q=c/q) (hne : b ≠ c) (k : ℤ) :
    gap q < |((c:ℝ)-b)*x-k| := by
  have h₁ := Nat.mod_add_div b q
  have h₂ := Nat.mod_add_div c q
  have h₃ := Nat.mod_lt b h.positive
  have h₄ := Nat.mod_lt c h.positive
  rw [hd] at h₁
  rcases lt_or_gt_of_ne hne with hv|hv
  · have hm := h.dist (show 0 < c-b by omega) (by omega) k
    rwa [Nat.cast_sub hv.le] at hm
  · have hm := h.dist (show 0 < b-c by omega) (by omega) (-k)
    rw [Nat.cast_sub hv.le,Int.cast_neg] at hm
    rwa [← abs_neg,show -(((c:ℝ)-b)*x-k)=((b:ℝ)-c)*x- -k by ring]

lemma inject {c : ℕ} (h : Mesh x u q) (a : ℕ) (e : Bool)
    (hd : b/q = c/q) (he : label q e x a b = label q e x a c) : b=c := by
  have hgap := slot_near h.positive (coord_unit e x a b).1 (coord_unit e x a c).1 he
  have hlt : |location x a b-location x a c| < gap q := by
    cases e
    · change |1-location x a b-(1-location x a c)| < gap q at hgap
      rw [show 1-location x a b-(1-location x a c) = -(location x a b-location x a c) by ring,
        abs_neg] at hgap
      exact hgap
    · exact hgap
  by_contra hbc
  let k := ⌊((a:ℝ)-b)*x⌋ - ⌊((a:ℝ)-c)*x⌋
  have hsep := shift_neq h hd hbc k
  have eq : ((c:ℝ)-b)*x-k = location x a b-location x a c := by
    unfold k location
    rw [Int.cast_sub,Int.fract,Int.fract]
    ring
  exact hlt.not_ge (eq ▸ hsep.le)

def bill (q s : ℕ) (e : Bool) (x : ℝ) (a b : ℕ) :=
  if label q e x a b = 0 then (s:ℝ)/b else 2*(q:ℝ)*(label q e x a b:ℝ)⁻¹

lemma bill_nn (q s : ℕ) (e : Bool) (x : ℝ) (a b : ℕ) : 0 ≤ bill q s e x a b := by
  unfold bill
  split <;> positivity

lemma nonzero_price {e : Bool} (hq : 0 < q) (s : ℕ) (h : label q e x a b ≠ 0) :
    0 < coord e x a b ∧ (coord e x a b)⁻¹ ≤ bill q s e x a b := by
  have hp := gap_pos hq
  have h₁ := (coord_unit e x a b).1
  have h₂ : (label q e x a b:ℝ) * gap q ≤ coord e x a b :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hl : 0 < (label q e x a b:ℝ)*gap q := by positivity
  refine ⟨hl.trans_le h₂,?_⟩
  rw [bill,ite_eq_right h]
  have he : 2*(q:ℝ)*(label q e x a b:ℝ)⁻¹ = ((label q e x a b:ℝ) * gap q)⁻¹ := by
    rw [mul_inv_rev,gap,inv_div,div_one]
  rw [he]
  simpa only [one_div] using one_div_le_one_div_of_le hl h₂

def line (s a b j : ℕ) (x : ℝ) :=
  ∑ i ∈ Ioc (max (U s) j) (min (s/a) (s/b)), E ((i:ℝ)*(((a:ℝ)-b)*x))

lemma line_bound (h : Mesh x u q) (s a b j : ℕ) :
    ‖line s a b j x‖ ≤ bill q s true x a b + bill q s false x a b := by
  have hh : ‖line s a b j x‖ ≤ (s:ℝ)/b := by
    unfold line
    refine (norm_sum_le _ _).trans ?_
    simp only [E_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (min_le_right _ _))).trans Nat.cast_div_le
  by_cases h₁ : label q true x a b = 0
  · exact hh.trans ((le_of_eq (by rw [bill,ite_eq_left h₁] : (s:ℝ)/b = bill q s true x a b)).trans
      (le_add_of_nonneg_right (bill_nn _ _ _ _ _ _)))
  by_cases h₂ : label q false x a b = 0
  · exact hh.trans ((le_of_eq (by rw [bill,ite_eq_left h₂] : (s:ℝ)/b = bill q s false x a b)).trans
      (le_add_of_nonneg_left (bill_nn _ _ _ _ _ _)))
  have ha := nonzero_price h.positive s h₁
  have hb := nonzero_price h.positive s h₂
  exact (geom_gap _ _ _ ha.1).trans (add_le_add ha.2 hb.2)

lemma charge_little (hq : 0 < q) (hc : 0 ≤ C) (hb : 0 < b)
    (hb₁ : (s:ℝ) / b ≤ C) (hq₁ : (s:ℝ)/q ≤ C) :
    (s:ℝ)/b ≤ 2*C*((b/q+1:ℕ):ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  rw [two_mul]
  apply add_le_add _ hb₁
  have hd := Nat.div_mul_le_self b q
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hq₁
  calc
    _ ≤ C*q*((b/q:ℕ):ℝ) := by gcongr
    _ = C*(((b/q:ℕ):ℝ)*q) := by ring
    _ ≤ C*b := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc

lemma sum_fiber (h : Mesh x u q) (hc : Control X R) (hu : u ∈ band X)
    {S : Finset ℕ} (hC : 0 ≤ C) (hq : (s:ℝ)/q ≤ C)
    (hb : ∀ b ∈ S, 0 < b ∧ (s:ℝ)/b ≤ C)
    (a j : ℕ) (e : Bool) :
    ∑ b ∈ S.filter (fun b => b/q+1 = j), bill q s e x a b ≤
      2*C*(j:ℝ)⁻¹ + 2*(q:ℝ)*R := by
  let Z := S.filter (fun b => b/q+1=j)
  let k := label q e x a
  let f (i : ℕ) := if i=0 then 2*C*(j:ℝ)⁻¹ else 2*(q:ℝ)*(i:ℝ)⁻¹
  have hn : Set.InjOn k ↑Z := by
    intro b hb' d hd' he
    exact inject h a e (Nat.succ.inj ((mem_filter.mp hb').2.trans (mem_filter.mp hd').2.symm)) he
  have hm : Z.image k ⊆ insert 0 (Icc 1 (2*X)) := by
    intro i hi
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hi
    have hk : k b ≤ 2*X := (label_cap h a b e).trans (in_band hu).2
    rw [mem_insert,mem_Icc]
    omega
  have hs : (∑ i ∈ insert 0 (Icc 1 (2*X)), f i) ≤ 2*C*(j:ℝ)⁻¹ + 2*(q:ℝ)*R := by
    rw [sum_insert (by simp),show f 0 = 2*C*(j:ℝ)⁻¹ from rfl]
    refine add_le_add le_rfl ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.harm (by positivity : 0 ≤ 2*(q:ℝ)))
    rw [G018Arc.harmonic,mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold f
    rw [ite_eq_right (show i ≠ 0 by have := (mem_Icc.mp hi).1;omega)]
  calc
    _ ≤ ∑ b ∈ Z, f (k b) := by
      refine sum_le_sum fun b hZ => ?_
      obtain ⟨hS,hj⟩ := mem_filter.mp hZ
      have hd := hb b hS
      unfold f k bill
      split
      · rw [← hj]
        exact charge_little h.positive hC hd.1 hd.2 hq
      · exact le_rfl
    _ = ∑ i ∈ Z.image k, f i := (sum_image hn).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => by unfold f;split <;> positivity)).trans hs

lemma all_fibers (h : Mesh x u q) (hc : Control X R) (hu : u ∈ band X)
    {S : Finset ℕ} {M : ℕ} (hC : 0 ≤ C) (hq : (s:ℝ)/q ≤ C)
    (hb : ∀ b ∈ S, 0 < b ∧ (s:ℝ)/b ≤ C)
    (hm : M ≤ 2*X) (hsize : ∀ b ∈ S, b ≤ M) (hM : (M:ℝ) ≤ C) (hQ : (q:ℝ) ≤ C)
    (a : ℕ) (e : Bool) :
    ∑ b ∈ S, bill q s e x a b ≤ 6*C*R := by
  let K := M/q+1
  have hk : K ≤ 2*X := by
    have hq' : 2 ≤ q := lt_of_le_of_lt (Qpos (in_pos hc hu)) h.bottom
    have hp := Nat.div_mul_le_self M q
    have ht := Nat.mul_le_mul_left (M/q) hq'
    have h₂ := hc.xge
    unfold K
    omega
  have hkv : (K:ℝ)*q ≤ 2*C := by
    have h' : ((M/q:ℕ):ℝ)*q ≤ M := by exact_mod_cast Nat.div_mul_le_self M q
    unfold K
    push_cast
    linarith only [h',hM,hQ]
  have hf : ∀ b ∈ S, b/q+1 ∈ Icc 1 K :=
    fun b hb' => mem_Icc.mpr ⟨Nat.le_add_left 1 _,Nat.add_le_add_right (Nat.div_le_div_right (hsize b hb')) _⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun b => b/q+1) hf]
  refine (sum_le_sum (fun j _ => sum_fiber h hc hu hC hq hb a j e)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
    show K+1-1 = K by simp]
  have hh : (∑ j ∈ Icc 1 K, (j:ℝ)⁻¹) ≤ R :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hk) (fun _ _ _ => by positivity)).trans hc.harm
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C by positivity),
    mul_le_mul_of_nonneg_right hkv hc.pos.le]

inductive Zone where
  | first | second | third
  deriving DecidableEq

def topCut (n : ℕ) := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
def lower (z : Zone) (s : ℕ) : ℕ :=
  match z with
  | .first => U s
  | .second => A1 s
  | .third => Q2 s
def upper (z : Zone) (s : ℕ) : ℕ :=
  match z with
  | .first => A1 s
  | .second => Q2 s
  | .third => topCut s
def alpha (z : Zone) : ℝ :=
  match z with
  | .first => 1/16
  | .second => 1/4
  | .third => 1/3
def beta (z : Zone) : ℝ := 1-alpha z
def strip (z : Zone) (s : ℕ) := Ioc (lower z s) (upper z s)
def budget (z : Zone) (X : ℕ) : ℝ := 16*(X:ℝ)^beta z

lemma top_mono (h : n ≤ s) : topCut n ≤ topCut s :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num))

lemma alpha_range (z : Zone) : 0 ≤ alpha z ∧ alpha z ≤ 1/3 := by
  cases z <;> norm_num [alpha]

lemma lower_eq (z : Zone) (s : ℕ) : lower z s = ⌊(s:ℝ)^alpha z⌋₊ := by
  cases z <;> rfl

lemma qtop (hs : 0 < s) : Q2 s ≤ topCut s :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hs) (by norm_num))

lemma top_n (hs : 0 < s) : topCut s ≤ s := by
  have h := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hs : (1:ℝ) ≤ s)
    (by norm_num : (2/3:ℝ) ≤ 1)
  rw [Real.rpow_one] at h
  exact Nat.floor_le_of_le h

lemma up_le (hs : 0 < s) (z : Zone) : upper z s ≤ topCut s := by
  cases z
  · exact (A_le_Q hs).trans (qtop hs)
  · exact qtop hs
  · exact le_rfl

lemma short_pos {z : Zone} (hb : b ∈ strip z s) : 0 < b :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hb).1

lemma grown (c : Control X R) (hs : s ∈ band X) (z : Zone) :
    (s:ℝ)^(2/3:ℝ) ≤ 2*(X:ℝ)^beta z := by
  have h : (s:ℝ) ≤ 2*X := by exact_mod_cast (in_band hs).2
  have hl : (1:ℝ) ≤ X := Nat.one_le_cast.mpr c.xp
  calc
    _ ≤ ((2:ℝ)*X)^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (2:ℝ)^(2/3:ℝ)*(X:ℝ)^(2/3:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      have ht : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
        simpa using (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2/3:ℝ) ≤ 1))
      have hu : (2:ℝ)/3 ≤ beta z := by unfold beta;linarith only [(alpha_range z).2]
      exact mul_le_mul ht (Real.rpow_le_rpow_of_exponent_le hl hu) (by positivity) (by norm_num)

lemma small_upper (c : Control X R) (hs : s ∈ band X) (z : Zone) :
    (upper z s:ℝ) ≤ budget z X := by
  unfold budget
  have hv : (topCut s:ℝ) ≤ (s:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  exact (Nat.cast_le.mpr (up_le (in_pos c hs) z)).trans
    (hv.trans ((grown c hs z).trans (by gcongr;norm_num)))

lemma small_mesh (c : Control X R) (hu : u ∈ band X) (h : Mesh x u q) (z : Zone) :
    (q:ℝ) ≤ budget z X := by
  have hh : (q:ℝ) ≤ 8*(Q2 u:ℝ)^2 := by exact_mod_cast h.top
  have hv : (Q2 u:ℝ) ≤ (u:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  refine hh.trans ?_
  calc
    _ ≤ 8*((u:ℝ)^(1/3:ℝ))^2 := by gcongr
    _ = 8*(u:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_mul_natCast (by positivity)];norm_num
    _ ≤ 8*(2*(X:ℝ)^beta z) := by gcongr; exact grown c hu z
    _ = _ := by unfold budget;ring

lemma low_div (c : Control X R) (hs : s ∈ band X) {z : Zone} (hb : lower z s < b) :
    (s:ℝ)/b ≤ budget z X := by
  have hp : 0 < b := Nat.zero_lt_of_lt hb
  have hx : (0:ℝ)<X := by exact_mod_cast c.xp
  have hk : (X:ℝ)^alpha z ≤ b := by
    refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (in_band hs).1)
      (alpha_range z).1).trans ?_
    rw [lower_eq] at hb
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hb)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*(X:ℝ) := by exact_mod_cast (in_band hs).2
    _ ≤ 16*(X:ℝ) := by gcongr;norm_num
    _ = budget z X * (X:ℝ)^alpha z := by
      rw [budget,mul_assoc,← Real.rpow_add hx, beta,sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by unfold budget;positivity)

lemma row (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X) (hsu : s ≤ u)
    (h : Mesh x u q) (z : Zone) (a j : ℕ) :
    ∑ b ∈ strip z s, ‖line s a b j x‖ ≤ 12*budget z X*R := by
  have hp := in_pos c hs
  have hlow : lower z s ≤ Q2 s := by
    cases z
    · exact (U_le_A hp).trans (A_le_Q hp)
    · exact A_le_Q hp
    · exact le_rfl
  have hq : lower z s < q := (hlow.trans (Q_mono hsu)).trans_lt h.bottom
  have hm := (up_le hp z).trans ((top_n hp).trans (in_band hs).2)
  have hh := all_fibers h c hu (by unfold budget;positivity : 0 ≤ budget z X) (low_div c hs hq)
    (S:=strip z s) (fun _ hb => ⟨short_pos hb,low_div c hs (mem_Ioc.mp hb).1⟩)
    hm (fun _ hb => (mem_Ioc.mp hb).2) (small_upper c hs z) (small_mesh c hu h z) a
  refine (sum_le_sum (fun b _ => line_bound h s a b j)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (hh true) (hh false)).trans (by exact le_of_eq (by ring))

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def waveAt (z : Zone) (s : ℕ) := P s (lower z s) (upper z s)
def column (z : Zone) (s i : ℕ) (x : ℝ) :=
  ∑ a ∈ strip z s, (w s a:ℂ)*place s a i x

lemma switch (z : Zone) (s : ℕ) (x : ℝ) :
    waveAt z s x = ∑ i ∈ Ioc (U s) s, (vonMangoldt i:ℂ)*column z s i x := by
  unfold waveAt P poly column strip
  rw [split_sum]
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s:=Ioc (U s) s)]
  refine sum_congr rfl fun a _ => ?_
  have he : (Ioc (U s) s).filter (fun i => i ≤ s/a) = Ioc (U s) (s/a) := by
    have hl := Nat.div_le_self s a
    ext i
    rw [mem_filter,mem_Ioc,mem_Ioc]
    omega
  simp only [place,mul_ite,mul_zero]
  rw [← sum_filter,he]
  exact sum_congr rfl fun _ _ => by ring

lemma passage (s a b j : ℕ) (x : ℝ) :
    (∑ i ∈ Ioc (U s) s, if j < i then star (place s b i x) * place s a i x else 0) =
      line s a b j x := by
  have he : (Ioc (U s) s).filter (fun i => j < i ∧ i ≤ min (s/a) (s/b)) =
      Ioc (max (U s) j) (min (s/a) (s/b)) := by
    have hl := Nat.div_le_self s a
    ext i
    rw [mem_filter,mem_Ioc,mem_Ioc]
    omega
  rw [line,← he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h₀ : j < i
  · by_cases h : i ≤ s/a
    · by_cases h' : i ≤ s/b
      · rw [ite_eq_left h₀,place,place,ite_eq_left h',ite_eq_left h,
          ite_eq_left ⟨h₀,le_min h h'⟩,E_conj,← E_add]
        congr 1
        push_cast
        ring
      · simp [place,h',h,h₀]
    · simp [place,h,h₀]
  · simp [h₀]

lemma weighted (s a b : ℕ) (x : ℝ) :
    (∑ i ∈ Ioc (U s) s, (i:ℂ)*(star (place s b i x) * place s a i x)) =
    ∑ j ∈ range (s/a), line s a b j x := by
  simp_rw [← passage]
  rw [sum_comm (s:=range (s/a))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ s/a
  · have he : (range (s/a)).filter (fun j => j < i) = range i := by
      ext j
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]
  · simp [place,h]

lemma weighted_sq (z : Zone) (s : ℕ) (x : ℝ) :
    (↑(∑ i ∈ Ioc (U s) s, (i:ℝ) * ‖column z s i x‖^2 : ℝ):ℂ) =
    ∑ a ∈ strip z s, ∑ b ∈ strip z s,
      (star (w s b:ℂ)*(w s a:ℂ))*(∑ j ∈ range (s/a),line s a b j x) := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast,column,square_sum]
  conv_lhs => simp only [mul_sum]
  rw [sum_comm,sum_comm (s:=strip z s) (t:=strip z s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← weighted, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma strip_sub (hs : 0 < s) (z : Zone) : strip z s ⊆ Icc 1 s := by
  intro b hb
  exact mem_Icc.mpr ⟨short_pos hb, (mem_Ioc.mp hb).2.trans ((up_le hs z).trans (top_n hs))⟩

lemma strip_harm (c : Control X R) (hs : s ∈ band X) (z : Zone) :
    ∑ a ∈ strip z s, ((s/a:ℕ):ℝ) ≤ (s:ℝ)*R := by
  have ha := (strip_sub (in_pos c hs) z).trans (Icc_subset_Icc le_rfl (in_band hs).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c.harm (Nat.cast_nonneg _))
  rw [G018Arc.harmonic,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity))
  exact sum_le_sum fun i _ => by rw [← div_eq_mul_inv];exact Nat.cast_div_le

lemma line_mass (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X)
    (hsu : s ≤ u) (h : Mesh x u q) (z : Zone) :
    (∑ a ∈ strip z s, ∑ b ∈ strip z s, ‖∑ j ∈ range (s/a),line s a b j x‖)
      ≤ (s:ℝ)*R*(12*budget z X*R) := by
  have hr := c.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (strip_harm c hs z)
    (by unfold budget;positivity : 0 ≤ 12*budget z X*R))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ b ∈ strip z s, ∑ j ∈ range (s/a), ‖line s a b j x‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (fun j _ => row c hs hu hsu h z a j)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,card_range]

lemma column_mass (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X)
    (hsu : s ≤ u) (h : Mesh x u q) (z : Zone) :
    ∑ i ∈ Ioc (U s) s, (i:ℝ)*‖column z s i x‖^2 ≤
      (X:ℝ)*(X:ℝ)^beta z * R^6 := by
  have hr := c.pos
  have hv (a : ℕ) (ha : a ∈ strip z s) : ‖(w s a:ℂ)‖ ≤ R :=
    w_bound c ((mem_Icc.mp (strip_sub (in_pos c hs) z ha)).2.trans (in_band hs).2) s
  have he := congrArg (fun z : ℂ => ‖z‖) (weighted_sq z s x)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ strip z s, ∑ b ∈ strip z s, R^2 * ‖∑ j ∈ range (s/a),line s a b j x‖ := by
      refine sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      rw [norm_mul,norm_mul,norm_star,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hv b hb) (hv a ha) (norm_nonneg _) hr.le)
        (norm_nonneg _)
    _ ≤ R^2*((s:ℝ)*R*(12*budget z X*R)) := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (line_mass c hs hu hsu h z) (sq_nonneg R)
    _ ≤ R^2*(2*(X:ℝ)*R*(12*budget z X*R)) := by
      have he' : (s:ℝ) ≤ 2*X := by exact_mod_cast (in_band hs).2
      have hb : 0 ≤ budget z X := by unfold budget;positivity
      gcongr
    _ = (X:ℝ)*(X:ℝ)^beta z * R^4 * 384 := by unfold budget;ring
    _ ≤ (X:ℝ)*(X:ℝ)^beta z * R^4 * R^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [c.big]
    _ = _ := by ring

lemma harmonic_weight (c : Control X R) (hs : s ∈ band X) :
    ∑ i ∈ Ioc (U s) s, (‖(vonMangoldt i:ℂ)‖ / Real.sqrt i)^2 ≤ R^3 := by
  have hr := c.pos
  have hi : Ioc (U s) s ⊆ Icc 1 (2*X) := by
    intro i h
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,
      (mem_Ioc.mp h).2.trans (in_band hs).2⟩
  calc
    _ ≤ ∑ i ∈ Ioc (U s) s, R^2*(i:ℝ)⁻¹ := by
      refine sum_le_sum fun i hh => ?_
      rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ vonMangoldt_nonneg (c.log i (mem_Icc.mp (hi hh)).2) 2) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, pow_succ R 2]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hi
        (fun _ _ _ => by positivity)).trans c.harm) (sq_nonneg _)

theorem point_bound (c : Control X R) (hX : 4096 ≤ X)
    (hs : s ∈ band X) (hu : u ∈ band X) (hsu : s ≤ u)
    (hx : x ∈ circle) (hout : x ∉ region u) (z : Zone) :
    ‖waveAt z s x‖^2 ≤ (X:ℝ)*(X:ℝ)^beta z * R^9 := by
  obtain ⟨q,h⟩ := mesh c hu hX hx hout
  rw [switch]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  let f (i : ℕ) := ‖(vonMangoldt i:ℂ)‖ / Real.sqrt i
  let g (i : ℕ) := Real.sqrt i * ‖column z s i x‖
  have he : (∑ i ∈ Ioc (U s) s, ‖(vonMangoldt i:ℂ)*column z s i x‖) =
      ∑ i ∈ Ioc (U s) s, f i * g i := by
    refine sum_congr rfl fun i hi => ?_
    have hp : 0 < i := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
    rw [norm_mul]
    unfold f g
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ f g).trans ?_
  have hR := c.pos
  have hg : ∑ i ∈ Ioc (U s) s, g i ^ 2 ≤ (X:ℝ)*(X:ℝ)^beta z * R^6 := by
    simp only [g,mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact column_mass c hs hu hsu h z
  exact (mul_le_mul (harmonic_weight c hs) hg (sum_nonneg fun i _ => sq_nonneg _)
    (by positivity)).trans (le_of_eq (by ring))

/- The same five endpoints are used throughout both stages of the grouping. -/
def size (n : ℕ) := score n + H (topCut n)
def stamp (R : ℝ) (n : ℕ) := ⌊R^24 * size n⌋₊
def active (M n s : ℕ) := unstable M n s ∪ shift M (topCut n) (topCut s)
lemma size_nn (n : ℕ) : 0 ≤ size n := add_nonneg (score_nonneg n) (H_nonneg _)

lemma stamp_limit (hc : Control X R) (hn : n ∈ band X) :
    (stamp R n:ℝ) ≤ R^26 := by
  have hr := hc.pos
  have hp := in_pos hc hn
  have hm := (in_band hn).2
  have hq := (Q_le hp).trans hm
  have ha := (A_le_Q hp).trans hq
  have hu := (U_le_A hp).trans ha
  have hh := (top_n hp).trans hm
  have hb : size n ≤ 5*R := by
    have hd : H (2*X) ≤ R := hc.harm
    unfold size score
    linarith only [H_mono hm,H_mono hu,H_mono ha,H_mono hq,H_mono hh,hd]
  refine (Nat.floor_le (mul_nonneg (pow_nonneg hr.le 24) (size_nn n))).trans ?_
  have hh' : 5 ≤ R := by linarith only [hc.big]
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hh' hr.le))
    (by positivity : 0 ≤ R^24)).trans (le_of_eq (by ring))

lemma moves (M : ℕ) (hle : n ≤ s) :
    ((active M n s).card:ℝ) ≤ M*(size s-size n) := by
  have hn := U_mono hle
  have ha := A_mono hle
  have hq := Q_mono hle
  have hi := top_mono hle
  have hs : (active M n s).card ≤ (shift M n s).card +
      (shift M (U n) (U s)).card + (shift M (A1 n) (A1 s)).card +
      (shift M (Q2 n) (Q2 s)).card + (shift M (topCut n) (topCut s)).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have h := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at h
  unfold size score
  linarith only [h,shift_count M hle,shift_count M hn,shift_count M ha,shift_count M hq,shift_count M hi]

lemma active_limit (hc : Control X R) (hle : n ≤ s) (he : stamp R n = stamp R s) :
    ((active (2*X) n s).card:ℝ) * R^24 ≤ 2*(X:ℝ) := by
  have hr := hc.pos
  have hidx : R^24*size s < (stamp R s:ℝ)+1 := Nat.lt_floor_add_one _
  rw [←he] at hidx
  have hj : (stamp R n:ℝ) ≤ R^24*size n := Nat.floor_le (mul_nonneg (by positivity) (size_nn _))
  have he' : (size s-size n)*R^24 ≤ 1 := by linarith only [hidx,hj]
  refine (mul_le_mul_of_nonneg_right (moves (2*X) hle) (pow_nonneg hr.le _)).trans ?_
  rw [mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) he'

def value (n : ℕ) (z : Zone) (i : ℕ) : ℂ :=
  if i ≤ n then (raw n (lower z n) (upper z n) vonMangoldt i:ℂ) else 0

lemma value_small (hc : Control X R) (hn : n ∈ band X) (z : Zone) (i : ℕ) :
    ‖value n z i‖ ≤ R^3 := by
  have := hc.pos
  unfold value
  split
  next hi => exact raw_bound hc _ _ _ (hi.trans (in_band hn).2)
  next => rw [norm_zero];positivity

lemma fixed (hle : n ≤ s) (hi : i ≤ 2*X) (hx : i ∉ active (2*X) n s) (z : Zone) :
    value n z i = value s z i := by
  by_cases he : i=0
  · subst i
    simp [value,raw]
  have h0 : 1 ≤ i ∧ i ≤ 2*X := ⟨by omega,hi⟩
  simp only [active,unstable,mem_union,not_or] at hx
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hx
  have hm : i ≤ n ↔ i ≤ s := by
    simpa only [not_lt] using not_congr (no_shift hle h0 h1 (dvd_refl i))
  have hv := raw_eq hle h0 h2 (U_mono hle) (A_mono hle) h2 h3
  have hw := raw_eq hle h0 h2 (A_mono hle) (Q_mono hle) h3 h4
  have ht := raw_eq hle h0 h2 (Q_mono hle) (top_mono hle) h4 h5
  cases z <;> simp only [value,lower,upper,hm,hv,hw,ht]

lemma expr (hn : n ∈ band X) (z : Zone) (α : ℝ) :
    waveAt z n α = trig (2*X+1) (value n z) α := by
  have hs : range (n+1) ⊆ range (2*X+1) := range_mono (Nat.succ_le_succ (in_band hn).2)
  have ht : (∑ j ∈ range (n+1), value n z j * E (j*α)) =
      trig (2*X+1) (value n z) α := by
    apply sum_subset hs
    intro x _ hx
    have hh : ¬ x ≤ n := by simp only [mem_range] at hx;omega
    simp [value,hh]
  rw [← ht,waveAt,P,poly]
  exact sum_congr rfl fun j hj => by simp [value,(Nat.le_of_lt_succ (mem_range.mp hj))]

lemma cont (z : Zone) (n : ℕ) : Continuous (waveAt z n) := poly_cont _ _

lemma global_energy (hc : Control X R) (hn : n ∈ band X) (b : Zone) :
    en (waveAt b n) circle ≤ (X:ℝ)*R^7 := by
  have hr := hc.pos
  have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hc.xp
  have hm : ((2*X+1:ℕ):ℝ) ≤ X*R := by
    push_cast
    have ht : (X:ℝ)*3 ≤ X*R := mul_le_mul_of_nonneg_left
      (by linarith only [hc.big]) (by positivity)
    linarith
  have he : waveAt b n = trig (2*X+1) (value n b) := funext (expr hn b)
  rw [en,circle,← intervalIntegral.integral_of_le zero_le_one, he]
  have h₁ := trig_parseval (2*X+1) (value n b) 0
  rw [zero_add] at h₁
  rw [h₁]
  calc
    _ ≤ ∑ _i ∈ range (2*X+1), (R^3)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (value_small hc hn b i) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range]
      exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_of_eq (by ring))

lemma diff_energy (hc : Control X R) (hn : n ∈ band X) (hs : s ∈ band X)
    (hle : n ≤ s) (he : stamp R n = stamp R s) (b : Zone) :
    en (fun α => waveAt b n α-waveAt b s α) circle * R^16 ≤ (X:ℝ) := by
  have hr := hc.pos
  let v := fun i => value n b i - value s b i
  have h : (fun α => waveAt b n α-waveAt b s α) = trig (2*X+1) v := by
    funext α
    rw [expr hn,expr hs,trig,trig,trig,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  have h1 := trig_parseval (2*X+1) v 0
  rw [zero_add] at h1
  rw [h,en,circle,← intervalIntegral.integral_of_le zero_le_one,h1]
  have hd : ∑ i ∈ range (2*X+1), ‖v i‖^2 ≤ ∑ _i ∈ active (2*X) n s, (2*R^3)^2 := by
    have heq : ∑ i ∈ range (2*X+1), ‖v i‖^2 =
        ∑ i ∈ (range (2*X+1)).filter fun i => i ∈ active (2*X) n s, ‖v i‖^2 := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hu
      have hne : i ∉ active (2*X) n s := fun hm => hu (mem_filter.mpr ⟨hi,hm⟩)
      unfold v
      rw [fixed hle (Nat.le_of_lt_succ (mem_range.mp hi)) hne b,sub_self,norm_zero]
      norm_num
    rw [heq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ((range (2*X+1)).filter fun i => i ∈ active (2*X) n s) ⊆ active (2*X) n s from
        fun i hi => (mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)) ?_
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (value_small hc hn b i) (value_small hc hs b i)
  rw [sum_const,nsmul_eq_mul] at hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^2)
  calc
    _ ≤ R^2*(((active (2*X) n s).card:ℝ)*(2*R^3)^2*R^16) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
    _ = 4*(((active (2*X) n s).card:ℝ)*R^24) := by ring
    _ ≤ 4*(2*(X:ℝ)) :=
      mul_le_mul_of_nonneg_left (active_limit hc hle he) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hc.big]) (by positivity)

variable (v z : Zone) {T : Set ℝ}

lemma tag_limit (c : Control X R) (hs : s ∈ band X) (ht : T ⊆ circle) :
    (mark R X (waveAt v s) T : ℝ) ≤ R^23 := by
  have hx := c.xp
  have hr := c.pos
  have h₁ := en_nn (waveAt v s) T
  have he : en (waveAt v s) T ≤ (X:ℝ)*R^7 :=
    (en_mono (cont v s) Set.Subset.rfl ht).trans (global_energy c hs v)
  refine (Nat.floor_le (by positivity : 0 ≤ en (waveAt v s) T * R^16 / X)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hr.le 16)).trans (le_of_eq (by ring))

def ident (R : ℝ) (X s n : ℕ) : ℕ × ℕ :=
  (mark R X (waveAt v s) (limitA X n), mark R X (waveAt v s) (limitB X n))

lemma moves_of_pair (c : Control X R) (ht : t ∈ band X) (hu : u ∈ band X)
    (he : ident v R X s t = ident v R X s u) :
    en (waveAt v s) (deep t \ deep u) * R^16 ≤ 2*X := by
  have hin : deep t \ deep u ⊆ (limitA X u \ limitA X t) ∪ (limitB X u \ limitB X t) := by
    rintro x ⟨⟨hs,hnt⟩,hnu⟩
    have hh : x ∈ region u := by by_contra h;exact hnu ⟨hs,h⟩
    have hv := (wide_eq c hu) ▸ (show x ∈ circle ∩ region u from ⟨hs,hh⟩)
    have ht' : x ∉ limitA X t ∩ limitB X t := by
      rw [← wide_eq c ht]
      exact fun h => hnt h.2
    change x ∈ limitA X u ∩ limitB X u at hv
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff] at *
    tauto
  have hA : limitA X u \ limitA X t ⊆ circle := Set.sdiff_subset.trans (subA _ _)
  have hB : limitB X u \ limitB X t ⊆ circle := Set.sdiff_subset.trans (subB _ _)
  have hB' : MeasurableSet (limitB X u \ limitB X t) :=
    (arcSet_meas _ _).diff (arcSet_meas _ _)
  have h1 := cost_diff c (cont v s) (compareA X u t) (subA X u)
    (arcSet_meas _ _) (congrArg Prod.fst he.symm)
  have h2 := cost_diff c (cont v s) (compareB X u t) (subB X u)
    (arcSet_meas _ _) (congrArg Prod.snd he.symm)
  have hz := (en_mono (cont v s) (Set.union_subset hA hB) hin).trans
    (en_union (cont v s) hA hB hB')
  have hr := c.pos
  refine (mul_le_mul_of_nonneg_right hz (pow_nonneg hr.le 16)).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add h1 h2
lemma err_domain (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (he : ident v R X s t = ident v R X s u) (n : ℕ) :
    ‖atFreq (deep t) (waveAt v s) (waveAt z s) n -
      atFreq (deep u) (waveAt v s) (waveAt z s) n‖ ≤ 2*(X / R^3) := by
  have h₁ : en (waveAt z s) circle ≤ X*R^7 := global_energy c hs z
  have h₂ := cont v s
  have h₃ := cont z s
  rw [atFreq_diff h₂ h₃ (deep_sub _) (deep_meas _) (deep_sub _) (deep_meas _),two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hs' : deep t \ deep u ⊆ circle := Set.sdiff_subset.trans (deep_sub t)
    exact atFreq_cost c h₂ h₃ hs' ((deep_meas t).diff (deep_meas u))
      (moves_of_pair v c ht hu he) ((en_mono h₃ Set.Subset.rfl hs').trans h₁) _
  · have hs' : deep u \ deep t ⊆ circle := Set.sdiff_subset.trans (deep_sub u)
    exact atFreq_cost c h₂ h₃ hs' ((deep_meas u).diff (deep_meas t))
      (moves_of_pair v c hu ht he.symm) ((en_mono h₃ Set.Subset.rfl hs').trans h₁) _
lemma err_wave (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hst : s ≤ t) (he : stamp R s = stamp R t) (hu : u ∈ band X)
    (b b' : Zone) (n : ℕ) :
    ‖atFreq (deep t) (waveAt b s) (waveAt b' u) n -
       atFreq (deep t) (waveAt b t) (waveAt b' u) n‖ ≤ X / R^3 := by
  have hf : Continuous (fun x => waveAt b s x-waveAt b t x) :=
    (cont _ _).sub (cont _ _)
  rw [atFreq_sub_left (deep_sub _) (cont _ _) (cont _ _) (cont _ _)]
  refine atFreq_cost c hf (cont _ _) (deep_sub _) (deep_meas t) ?_
    ((en_mono (cont _ _) Set.Subset.rfl (deep_sub _)).trans (global_energy c hu b')) n
  refine (mul_le_mul_of_nonneg_right (en_mono hf Set.Subset.rfl (deep_sub _))
    (pow_nonneg c.pos.le 16)).trans ((diff_energy c hs ht hst he b).trans ?_)
  linarith only [Nat.cast_nonneg (α:=ℝ) X]

theorem compare_wave (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (hst : s ≤ t) (he : stamp R s = stamp R t)
    (hu' : ident v R X s t = ident v R X s u) :
    ‖atFreq (deep t) (waveAt v t) (waveAt z t) t -
       atFreq (deep u) (waveAt v s) (waveAt z s) t‖ ≤ 4*(X / R^3) := by
  let A := atFreq (deep t) (waveAt v t) (waveAt z t) t
  let B := atFreq (deep t) (waveAt v s) (waveAt z t) t
  let C := atFreq (deep t) (waveAt v s) (waveAt z s) t
  have h1 : ‖A-B‖ ≤ X / R^3 := by
    rw [norm_sub_rev]
    exact err_wave c hs ht hst he ht v z t
  have h2 : ‖B-C‖ ≤ X / R^3 := by
    unfold B C
    rw [norm_sub_rev,atFreq_swap _ (waveAt v s) (waveAt z s),atFreq_swap _ (waveAt v s) (waveAt z t)]
    exact err_wave c hs ht hst he hs z v t
  have tri (a b d : ℂ) : ‖a-d‖ ≤ ‖a-b‖ + ‖b-d‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b d
  refine (tri A C _).trans
    ((add_le_add ((tri A B C).trans (add_le_add h1 h2))
      (err_domain v z c hs ht hu hu' t)).trans ?_)
  exact le_of_eq (by ring)

lemma two_energy (hX : 4096 ≤ X) (c : Control X R) (hs : s ∈ band X)
    (hu : u ∈ band X) (hsu : s ≤ u) :
    en (fun x => waveAt v s x*waveAt z s x) (deep u) ≤
      ((X:ℝ)*(X:ℝ)^beta z*R^9) * ((X:ℝ)*R^7) := by
  let Z := (X:ℝ)*(X:ℝ)^beta z*R^9
  have hr := c.pos
  have hz : 0 ≤ Z := by unfold Z;positivity
  have he : en (waveAt v s) (deep u) ≤ (X:ℝ)*R^7 :=
    (en_mono (cont v _) Set.Subset.rfl (deep_sub u)).trans (global_energy c hs v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hz)
  unfold en
  rw [← integral_const_mul]
  have h1 : IntegrableOn (fun x => ‖waveAt v s x*waveAt z s x‖^2) (deep u) volume :=
    int_on (((cont v s).mul (cont z s)).norm.pow 2) (deep_sub _)
  have h2 : IntegrableOn (fun x => Z*‖waveAt v s x‖^2) (deep u) volume :=
    int_on ((continuous_const (y:=Z)).mul ((cont v s).norm.pow 2)) (deep_sub _)
  refine setIntegral_mono_on h1 h2 (deep_meas _) ?_
  intro x hx
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (point_bound c hX hs hu hsu hx.1 hx.2 z) (sq_nonneg _)

def huge (X : ℕ) (R : ℝ) (t : ℕ) : Prop :=
  3*((X:ℝ)/R) ≤ ‖atFreq (deep t) (waveAt v t) (waveAt z t) t‖

theorem frozen_term (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (hst : s ≤ t) (he : stamp R s = stamp R t)
    (hu' : ident v R X s t = ident v R X s u) (hl : huge v z X R t) :
    (X:ℝ)/R ≤ ‖atFreq (deep u) (waveAt v s) (waveAt z s) t‖ := by
  have h₀ := compare_wave v z c hs ht hu hst he hu'
  have h₁ := abs_norm_sub_norm_le
    (atFreq (deep t) (waveAt v t) (waveAt z t) t) (atFreq (deep u) (waveAt v s) (waveAt z s) t)
  have hr := c.pos
  have hx := c.xp
  have h₂ : 4*((X:ℝ)/R^3) ≤ 2*((X:ℝ)/R) := by
    field_simp
    nlinarith only [c.big]
  unfold huge at hl
  linarith only [hl,h₀,(abs_le.mp h₁).2,h₂]

lemma estimated (hX : 4096 ≤ X) (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X) (hsu : s ≤ u)
    (Z : Finset ℕ) (h : ∀ t ∈ Z, (X:ℝ)/R ≤ ‖atFreq (deep u) (waveAt v s) (waveAt z s) t‖) :
    (Z.card:ℝ) ≤ (X:ℝ)^beta z * R^18 := by
  have hr := c.pos
  have hx := c.xp
  have hv := bessel (cont v s) (cont z s) (deep_sub u) (deep_meas u) Z
  apply le_of_mul_le_mul_right _ (show 0 < ((X:ℝ)/R)^2 by positivity)
  calc
    _ = ∑ _t ∈ Z, ((X:ℝ)/R)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ Z, ‖atFreq (deep u) (waveAt v s) (waveAt z s) t‖^2 :=
      sum_le_sum fun t ht => pow_le_pow_left₀ (by positivity) (h _ ht) 2
    _ ≤ _ := (hv.trans (two_energy v z hX c hs hu hsu)).trans
      (le_of_eq (by field_simp))
lemma coarse (hX : 4096 ≤ X) (c : Control X R) (Z : Finset ℕ) (hZ : ∀ t ∈ Z, t ∈ band X ∧ huge v z X R t)
    (hI : ∀ t ∈ Z, stamp R t = i) :
    (Z.card:ℝ) ≤ (X:ℝ)^beta z*R^66 := by
  have hr := c.pos
  rcases Z.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero];positivity
  let s := Z.min' h
  have hs₀ : s ∈ Z := Z.min'_mem h
  have hs := (hZ s hs₀).1
  have hl (t : ℕ) (ht : t ∈ Z) : s ≤ t := Z.min'_le _ ht
  let J := (tags R 23) ×ˢ (tags R 23)
  have hJ : (J.card:ℝ) ≤ R^48 := by
    rw [show J = (tags R 23) ×ˢ (tags R 23) from rfl,card_product,Nat.cast_mul]
    have hh := tag_count c 23
    exact (mul_le_mul hh hh (by positivity) (by positivity)).trans (by rw [← pow_add])
  have hm (t : ℕ) (_ht : t ∈ Z) : ident v R X s t ∈ J :=
    mem_product.mpr ⟨tag_mem (tag_limit v c hs (subA X t)),tag_mem (tag_limit v c hs (subB X t))⟩
  have hp : (Z.card:ℝ) ≤ (J.card:ℝ)*((X:ℝ)^beta z*R^18) := by
    refine tag_sum Z J (ident v R X s) hm (fun k _ => ?_)
    let T := Z.filter fun t => ident v R X s t=k
    change (T.card:ℝ) ≤ _
    rcases T.eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h,card_empty,Nat.cast_zero];positivity
    obtain ⟨huZ,hue⟩ := mem_filter.mp hu
    have hu' := (hZ _ huZ).1
    refine estimated v z hX c hs hu' (hl u huZ) T (fun t ht => ?_)
    obtain ⟨htZ,hte⟩ := mem_filter.mp ht
    obtain ⟨ht',hbig⟩ := hZ _ htZ
    exact frozen_term v z c hs ht' hu' (hl t htZ)
      ((hI _ hs₀).trans (hI _ htZ).symm) (hte.trans hue.symm) hbig
  exact hp.trans ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans (le_of_eq (by ring)))

theorem exception_count (hX : 4096 ≤ X) (c : Control X R) :
    (((band X).filter (huge v z X R)).card:ℝ) ≤ (X:ℝ)^beta z*R^93 := by
  let Z := (band X).filter (huge v z X R)
  have hr := c.pos
  have hm : ∀ t ∈ Z, stamp R t ∈ tags R 26 :=
    fun _ ht => tag_mem (stamp_limit c (mem_filter.mp ht).1)
  have hp : (Z.card:ℝ) ≤ ((tags R 26).card:ℝ)*((X:ℝ)^beta z*R^66) := by
    refine tag_sum Z _ _ hm (fun i _ => ?_)
    exact coarse v z hX (i:=i) c _ (fun _ ht => mem_filter.mp (mem_filter.mp ht).1)
      (fun _ ht => (mem_filter.mp ht).2)
  exact hp.trans ((mul_le_mul_of_nonneg_right (tag_count c 26) (by positivity)).trans (le_of_eq (by ring)))

def rawIntegral (t : ℕ) :=
  intervalIntegral (fun r => (region t)ᶜ.indicator
    (fun x => waveAt v t x * waveAt z t x * E (-(t : ℝ)*x)) r) 0 1 volume

lemma raw_eq_freq (t : ℕ) :
    rawIntegral v z t = atFreq (deep t) (waveAt v t) (waveAt z t) t := by
  rw [rawIntegral,intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator (meas_region t).compl]
  rfl

def strong (e : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/1000 → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((((Icc X (2*X)).filter fun (t : ℕ) => 3*(X:ℝ)^(1-δ) ≤ ‖f t‖).card:ℝ) ≤
      (X:ℝ)^(e+93*δ))

theorem power_estimate : strong (beta z) (rawIntegral v z) := by
  intro δ hδ hu
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 4096, eventual_control
    (by positivity : 0 < 100*δ)] with X hX hc
  have hfactor : factor (100*δ) X = (X:ℝ)^δ := by
    rw [factor,rate,show 100*δ/100=δ by ring,min_eq_left hu]
  rw [hfactor] at hc
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr hc.xp
  calc
    _ ≤ (((band X).filter (huge v z X ((X:ℝ)^δ))).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro t ht
      obtain ⟨hb,hj⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨hb,?_⟩
      unfold huge
      rwa [raw_eq_freq,Real.rpow_sub hx,Real.rpow_one] at hj
    _ ≤ _ := (exception_count v z hX hc).trans_eq (by
      rw [Real.rpow_add hx,mul_comm (93:ℝ),← Real.rpow_mul_natCast hx.le]
      norm_num)

def exceptionalAt (e : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((((Icc X (2*X)).filter fun (t : ℕ) => Even t ∧ η*(t:ℝ) < ‖f t‖).card:ℝ) ≤
      (X:ℝ)^(e+ε))

theorem at_proportion {e : ℝ} {f : ℕ → ℂ} (h : strong e f) : exceptionalAt e f := by
  intro η ε hη hε
  let δ := rate ε
  have hd : 0 < δ := by unfold δ rate;positivity
  have hmax : δ ≤ 1/1000 := min_le_right _ _
  have he : δ ≤ ε/100 := min_le_left _ _
  obtain ⟨Y,hY⟩ := h δ hd hmax
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop 1,
    (factor_big hε).eventually (eventually_ge_atTop (3/η))] with X hX hx hp
  have hx₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hx₀ : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hx₁
  refine le_trans ?_ ((hY X hX).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (show e+93*δ ≤ e+ε by linarith)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨hb,_,ht⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hb,le_trans ?_ ht.le⟩
  have hl : (X:ℝ) ≤ t := Nat.cast_le.mpr (mem_Icc.mp hb).1
  have hu : 3/(X:ℝ)^δ ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at hp
    rw [mul_comm]
    exact hp
  rw [Real.rpow_sub hx₀,Real.rpow_one,← mul_div_assoc,mul_comm (3:ℝ),mul_div_assoc,
    mul_comm (X:ℝ)]
  exact mul_le_mul hu hl hx₀.le hη.le


end
end G018Balanced

namespace G018Pairs
open G018Balanced
open scoped Classical
noncomputable section

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b1-b1. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1793 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (15/16) (fun n : ℕ => Jdeep n (τ₁ n) (τ₁ n)) ∧
    exceptionalAt (15/16) (fun n : ℕ => Jdeep n (τ₁ n) (τ₁ n))) := by
  have h := power_estimate .first .first
  rw [show G018Balanced.beta .first = (15/16:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b1-b2. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1794 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (3/4) (fun n : ℕ => Jdeep n (τ₁ n) (τ₂ n)) ∧
    exceptionalAt (3/4) (fun n : ℕ => Jdeep n (τ₁ n) (τ₂ n))) := by
  have h := power_estimate .first .second
  rw [show G018Balanced.beta .second = (3/4:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b1-b3. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1795 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (2/3) (fun n : ℕ => Jdeep n (τ₁ n) (τ₃ n)) ∧
    exceptionalAt (2/3) (fun n : ℕ => Jdeep n (τ₁ n) (τ₃ n))) := by
  have h := power_estimate .first .third
  rw [show G018Balanced.beta .third = (2/3:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b2-b2. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1796 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (3/4) (fun n : ℕ => Jdeep n (τ₂ n) (τ₂ n)) ∧
    exceptionalAt (3/4) (fun n : ℕ => Jdeep n (τ₂ n) (τ₂ n))) := by
  have h := power_estimate .second .second
  rw [show G018Balanced.beta .second = (3/4:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b2-b3. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1797 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (2/3) (fun n : ℕ => Jdeep n (τ₂ n) (τ₃ n)) ∧
    exceptionalAt (2/3) (fun n : ℕ => Jdeep n (τ₂ n) (τ₃ n))) := by
  have h := power_estimate .second .third
  rw [show G018Balanced.beta .third = (2/3:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

/- Power and fixed-proportion estimates for L-goldbach-frontier-type2-b3-b3-parity. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem case1798 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    strong (2/3) (fun n : ℕ => Jdeep n (τ₃ n) (τ₃ n)) ∧
    exceptionalAt (2/3) (fun n : ℕ => Jdeep n (τ₃ n) (τ₃ n))) := by
  have h := power_estimate .third .third
  rw [show G018Balanced.beta .third = (2/3:ℝ) by norm_num [beta,alpha]] at h
  exact ⟨h, at_proportion h⟩

end
end G018Pairs

namespace G018Pairs
open Finset Filter G018Rare G018Balanced
open scoped Classical
noncomputable section

def δ₀ : ℝ := 1/4000
def target (n : ℕ) := 3*(n:ℝ)^(1-δ₀)
def bad (v z : Zone) (n : ℕ) : Prop := target n ≤ ‖rawIntegral v z n‖
def exceptionalSet : Set ℕ := {n | ∃ v z : Zone, bad v z n}
def zones : Finset Zone := {.first,.second,.third}

lemma mem_zones (v : Zone) : v ∈ zones := by cases v <;> decide
lemma beta_le (z : Zone) : beta z ≤ 15/16 := by cases z <;> norm_num [beta,alpha]

lemma pair_count (v z : Zone) : ∀ᶠ X : ℕ in atTop,
    (((band X).filter (bad v z)).card : ℝ) ≤ (X:ℝ)^(3843/4000:ℝ) := by
  obtain ⟨Y,hY⟩ := power_estimate v z δ₀ (by norm_num [δ₀]) (by norm_num [δ₀])
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop 1] with X hx h₁
  have hp := Nat.one_le_cast (α:=ℝ) |>.mpr h₁
  refine le_trans ?_ ((hY X hx).trans (Real.rpow_le_rpow_of_exponent_le hp (by
    unfold δ₀
    linarith only [beta_le z])))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨hb,hh⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hb, le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (in_band hb).1)
      (by norm_num [δ₀] : 0 ≤ 1-δ₀)) (by norm_num : (0:ℝ) ≤ 3)) hh⟩

lemma union_bound (X : ℕ) :
    (((band X).filter fun n => n ∈ exceptionalSet).card:ℝ) ≤
      ∑ v ∈ zones, ∑ z ∈ zones, (((band X).filter (bad v z)).card : ℝ) := by
  let f (v z : Zone) := (band X).filter (bad v z)
  have hu : ((band X).filter fun n => n ∈ exceptionalSet) ⊆
      zones.biUnion fun v => zones.biUnion fun z => f v z := by
    intro n hn
    obtain ⟨h₁,v,z,h₂⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨v,mem_zones _,mem_biUnion.mpr ⟨z,mem_zones _,mem_filter.mpr ⟨h₁,h₂⟩⟩⟩
  have hh := (card_le_card hu).trans (card_biUnion_le.trans
    (sum_le_sum fun v _ => (card_biUnion_le (s:=zones) (t:=f v))))
  exact_mod_cast hh

theorem common_count : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (((Icc X (2*X)).filter fun t => t ∈ exceptionalSet).card:ℝ) ≤ (X:ℝ)^(31/32:ℝ) := by
  let θ : ℝ := 31/32-3843/4000
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [θ] : 0 < θ)).comp tendsto_natCast_atTop_atTop
  have hf : ∀ᶠ X : ℕ in atTop, ∀ v ∈ zones, ∀ z ∈ zones,
      (((band X).filter (bad v z)).card : ℝ) ≤ (X:ℝ)^(3843/4000:ℝ) :=
    (eventually_all_finset zones).mpr (fun v _ =>
      (eventually_all_finset zones).mpr fun z _ => pair_count v z)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,hf,ht.eventually (eventually_ge_atTop 9)] with X hx hf' ht'
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hx
  refine (union_bound X).trans ((sum_le_sum (fun v hv => sum_le_sum (fun z hz =>
    hf' v hv z hz))).trans ?_)
  simp only [sum_const,nsmul_eq_mul,show zones.card = 3 by decide,Nat.cast_ofNat]
  have he : (X:ℝ)^(31/32:ℝ) = (X:ℝ)^θ * (X:ℝ)^(3843/4000:ℝ) := by
    unfold θ
    rw [← Real.rpow_add hp,sub_add_cancel]
  rw [he,← mul_assoc,show (3:ℝ)*3=9 by norm_num]
  exact mul_le_mul_of_nonneg_right ht' (by positivity)

theorem small_elsewhere {n : ℕ} (hn : n ∉ exceptionalSet) (v z : Zone) :
    ‖rawIntegral v z n‖ < target n :=
  lt_of_not_ge fun h => hn ⟨v,z,h⟩

lemma target_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, target n ≤ η*n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^δ₀) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [δ₀] : 0 < δ₀)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (3/η))] with n hn h
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hu : 3/(n:ℝ)^δ₀ ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h
    rw [mul_comm]
    exact h
  rw [target,Real.rpow_sub hn',Real.rpow_one,← mul_div_assoc,mul_comm (3:ℝ),mul_div_assoc,
    mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right hu hn'.le

theorem on_sparse {P : ℕ → ℝ → Prop} (hc : ∀ n, n ∉ exceptionalSet →
    ∀ e : ℝ, target n ≤ e*n → P n e) :
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → P n e) ↔
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → n ∈ exceptionalSet → P n e := by
  constructor
  · intro h e he
    obtain ⟨N,hN⟩ := h e he
    exact ⟨N,fun n hn hev _ => hN n hn hev⟩
  · intro h e he
    obtain ⟨Y,hY⟩ := h e he
    apply eventually_atTop.mp
    filter_upwards [eventually_ge_atTop Y,target_small he] with n hn h₁ h₂
    by_cases hmem : n ∈ exceptionalSet
    · exact hY n hn h₂ hmem
    · exact hc n hmem e h₁

theorem norm_sparse (v z : Zone) :
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → ‖rawIntegral v z n‖ ≤ e*n) ↔
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → n ∈ exceptionalSet →
      ‖rawIntegral v z n‖ ≤ e*n :=
  on_sparse (P:=fun n e => ‖rawIntegral v z n‖ ≤ e*n)
    (fun _ hn _ h => (small_elsewhere hn v z).le.trans h)

theorem parity_sparse :
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n →
      -(e*n) ≤ (rawIntegral .third .third n).re) ↔
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, Even n → n ∈ exceptionalSet →
      -(e*n) ≤ (rawIntegral .third .third n).re := by
  apply on_sparse (P:=fun n e => -(e*n) ≤ (rawIntegral .third .third n).re)
  intro n hn e h
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans
    ((small_elsewhere hn .third .third).le.trans h))).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1793 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)) :=
  norm_sparse .first .first

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1794 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₂ n)‖ ≤ e * (n : ℝ)) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → ‖Jdeep n (τ₁ n) (τ₂ n)‖ ≤ e * (n : ℝ)) :=
  norm_sparse .first .second

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1795 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e * (n : ℝ)) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e * (n : ℝ)) :=
  norm_sparse .first .third

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1796 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) :=
  norm_sparse .second .second

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1797 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₃ n)‖ ≤ e * (n : ℝ)) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → ‖Jdeep n (τ₂ n) (τ₃ n)‖ ≤ e * (n : ℝ)) :=
  norm_sparse .second .third

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem sparse1798 :
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (Jdeep n (τ₃ n) (τ₃ n)).re) ↔
  (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n ∈ G018Pairs.exceptionalSet → -(e * (n : ℝ)) ≤ (Jdeep n (τ₃ n) (τ₃ n)).re) :=
  parity_sparse

end
end G018Pairs
