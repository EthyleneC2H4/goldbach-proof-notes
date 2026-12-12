import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

noncomputable section
namespace ShortDensity
open Finset Filter MeasureTheory
open scoped Topology BigOperators

abbrev I := Fin 19
abbrev Row := I → ℤ
abbrev RatRow := I → ℚ
abbrev Times := ℝ → ℝ
abbrev Speeds := I → ℝ

def av (f : Times) (T : ℝ) := (∫ x in (0:ℝ)..T, f x) / T
def M (f : Times) := limUnder atTop (av f)
def regular (f : Times) := Continuous f ∧ Tendsto (av f) atTop (𝓝 (M f))

variable {f g : Times}

lemma of_limit (hc : Continuous f) {a : ℝ} (h : Tendsto (av f) atTop (𝓝 a)) :
    regular f ∧ M f = a := by
  have e : M f = a := h.limUnder_eq
  exact ⟨⟨hc,by rw [e]; exact h⟩,e⟩

lemma av_add (hf : regular f) (hg : regular g) : av (f+g) = av f + av g := by
  funext T
  simp only [av,Pi.add_apply]
  rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),add_div]

lemma rAdd (hf : regular f) (hg : regular g) :
    regular (f+g) ∧ M (f+g) = M f + M g :=
  of_limit (hf.1.add hg.1) (by rw [av_add hf hg];exact hf.2.add hg.2)

lemma rScale (c : ℝ) (hf : regular f) :
    regular (c • f) ∧ M (c • f) = c * M f := by
  apply of_limit (f := c • f) (continuous_const.smul hf.1)
  have he : av (c • f) = fun x => c * av f x := by
    funext x
    simp only [av,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul,mul_div_assoc]
  rw [he]
  exact tendsto_const_nhds.mul hf.2

lemma rSub (hf : regular f) (hg : regular g) :
    regular (f-g) ∧ M (f-g) = M f - M g := by
  have h := rScale (-1) hg
  have e := rAdd hf h.1
  rw [h.2] at e
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using e

lemma rConst (a : ℝ) : regular (fun _ => a) ∧ M (fun _ => a) = a := by
  apply of_limit continuous_const
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [av, intervalIntegral.integral_const,sub_zero, smul_eq_mul]
  field_simp

lemma rOne : regular (1 : Times) := (rConst 1).1
lemma mOne : M (1 : Times) = 1 := (rConst 1).2
lemma rZero : regular (0 : Times) := (rConst 0).1
lemma mZero : M (0 : Times) = 0 := (rConst 0).2

lemma rSum {ι : Type} (s : Finset ι) (u : ι → Times) (h : ∀ i ∈ s, regular (u i)) :
    regular (∑ i ∈ s, u i) ∧ M (∑ i ∈ s, u i) = ∑ i ∈ s, M (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨rZero,mZero⟩
  | @insert i s hi ih =>
    obtain ⟨hr,he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi,sum_insert hi,← he]
    exact rAdd (h i (mem_insert_self ..)) hr

lemma monoM (hf : regular f) (hg : regular g) (h : ∀ t, f t ≤ g t) : M f ≤ M g := by
  apply le_of_tendsto_of_tendsto hf.2 hg.2
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hT.le
    (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _) (fun t _ => h t)) hT.le

lemma rStretch (hf : regular f) {d : ℝ} (hd : 0 < d) :
    regular (fun t => f (d*t)) ∧ M (fun t => f (d*t)) = M f := by
  apply of_limit (f := fun t => f (d*t)) (hf.1.comp (continuous_const.mul continuous_id))
  have he : av (fun t => f (d*t)) = fun T => av f (d*T) := by
    funext T
    simp only [av, intervalIntegral.integral_comp_mul_left f hd.ne',mul_zero,smul_eq_mul]
    ring
  rw [he]
  exact hf.2.comp (tendsto_id.const_mul_atTop hd)

def wave (r x : ℝ) : Times := fun t => Real.cos ((2 * Real.pi * r)*t + x)

lemma rWave (r x : ℝ) : regular (wave r x) ∧
    M (wave r x) = if r = 0 then Real.cos x else 0 := by
  by_cases hr : r = 0
  · rw [ite_eq_left hr, show wave r x = fun _ => Real.cos x by funext t; simp [wave,hr]]
    exact rConst (Real.cos x)
  rw [ite_eq_right hr]
  let b := 2 * Real.pi * r
  have hb : b ≠ 0 := mul_ne_zero (by positivity) hr
  apply of_limit (f := wave r x) (by unfold wave;fun_prop)
  have ht : Tendsto (fun T : ℝ => (|b⁻¹| * 2) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hbound (T : ℝ) (hT : 0 < T) : |av (wave r x) T| ≤ |b⁻¹| * 2 / T := by
    unfold av wave
    rw [intervalIntegral.integral_comp_mul_add Real.cos hb x, integral_cos, smul_eq_mul,
      abs_div,abs_of_pos hT,abs_mul]
    apply div_le_div_of_nonneg_right _ hT.le
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans (by norm_num))
  have hh : Tendsto (fun T : ℝ => -(|b⁻¹| * 2 / T)) atTop (𝓝 0) := by simpa using ht.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT using (abs_le.mp (hbound T hT)).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT using (abs_le.mp (hbound T hT)).2
-- Frequencies are labelled by integer rows. Products on disjoint sets add
-- their rows without increasing the allowed height.
def freq (v : Speeds) (u : Row) : ℝ := ∑ i, (u i : ℝ) * v i
def box (H : ℕ) (S : Finset I) (u : Row) :=
  (∀ i, (u i).natAbs ≤ H) ∧ ∀ i, i ∉ S → u i = 0
def alone (v : Speeds) (H : ℕ) (S : Finset I) :=
  ∀ u, box H S u → freq v u = 0 → ∀ i, u i = 0
def splitFreq (v : Speeds) (H : ℕ) (S T : Finset I) :=
  Disjoint S T ∧ ∀ u, box H (S ∪ T) u → freq v u = 0 → ∀ i ∈ S, u i = 0
def point (i : I) (k : ℤ) : Row := fun j => if i = j then k else 0

variable {v : Speeds} {H : ℕ} {S T : Finset I} {i j k : I}

lemma freq_add (v : Speeds) (x y : Row) : freq v (x+y) = freq v x + freq v y := by
  simp [freq,add_mul,sum_add_distrib]
lemma freq_neg (v : Speeds) (y : Row) : freq v (-y) = -freq v y := by
  simp [freq,sum_neg_distrib]
lemma freq_point (v : Speeds) (i : I) (k : ℤ) : freq v (point i k) = (k : ℝ) * v i := by
  simp [freq,point]
lemma box_point (i : I) {k : ℤ} (hk : k.natAbs ≤ H) : box H {i} (point i k) := by
  constructor
  · intro j
    by_cases h : i = j <;> simp [point,h,hk]
  · intro j hj
    simp only [mem_singleton] at hj
    simp [point,Ne.symm hj]

lemma box.mono {u} (h : box H S u) (hs : S ⊆ T) : box H T u :=
  ⟨h.1,fun i hi => h.2 i (fun hm => hi (hs hm))⟩
lemma box.neg {u} (h : box H S u) : box H S (-u) :=
  ⟨fun i => by simpa using h.1 i,fun i hi => by simp [h.2 i hi]⟩

lemma box.add {x y} (hx : box H S x) (hy : box H T y) (hd : Disjoint S T) :
    box H (S ∪ T) (x+y) := by
  constructor
  · intro l
    by_cases h : l ∈ S
    · have ht := hy.2 l (fun h' => disjoint_left.mp hd h h')
      simpa only [Pi.add_apply,ht,add_zero] using hx.1 l
    · simpa only [Pi.add_apply,hx.2 l h,zero_add] using hy.1 l
  · intro l h
    simp [hx.2 l (fun hl => h (mem_union_left _ hl)),hy.2 l (fun hl => h (mem_union_right _ hl))]

lemma alone.mono (h : alone v H T) (hsub : S ⊆ T) : alone v H S :=
  fun u hu => h u (hu.mono hsub)
lemma alone.split (h : alone v H (S ∪ T)) (hd : Disjoint S T) : splitFreq v H S T :=
  ⟨hd,fun u hu hf i _ => h u hu hf i⟩

inductive Band (v : Speeds) (H : ℕ) (S : Finset I) : Times → Prop
  | cos (u : Row) (hu : box H S u) (x : ℝ) : Band v H S (wave (freq v u) x)
  | plus {f g : Times} (hf : Band v H S f) (hg : Band v H S g) : Band v H S (f+g)
  | scale (c : ℝ) {f : Times} (hf : Band v H S f) : Band v H S (c • f)

lemma Band.reg (hf : Band v H S f) : regular f := by
  induction hf with
  | cos u hu x => exact (rWave ..).1
  | plus _ _ ih ik => exact (rAdd ih ik).1
  | scale c _ ih => exact (rScale c ih).1

lemma Band.one : Band v H S 1 := by
  have h : box H S 0 := ⟨by simp,by simp⟩
  have e : wave (freq v 0) 0 = (1 : Times) := by funext t; simp [wave,freq]
  rw [← e]
  exact Band.cos _ h _

lemma Band.zero : Band v H S 0 := by simpa using (Band.one (v := v) (H := H) (S := S)).scale 0

lemma Band.sub (hf : Band v H S f) (hg : Band v H S g) : Band v H S (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.plus (hg.scale (-1))

lemma Band.mono (hf : Band v H S f) (h : S ⊆ T) : Band v H T f := by
  induction hf with
  | cos u hu x => exact Band.cos u (hu.mono h) x
  | plus _ _ ih ik => exact ih.plus ik
  | scale c _ ih => exact ih.scale c

lemma Band.sum {α : Type} (s : Finset α) (a : α → Times)
    (h : ∀ i ∈ s, Band v H S (a i)) : Band v H S (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Band.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma wave_mul (s t a b : ℝ) :
    wave s a * wave t b = (1/2 : ℝ) • (wave (s+t) (a+b) + wave (s + -t) (a-b)) := by
  funext x
  let u := 2*Real.pi*s*x+a
  let w := 2*Real.pi*t*x+b
  simp only [wave,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [show 2*Real.pi*(s+t)*x+(a+b) = u+w by unfold u w;ring,
      show 2*Real.pi*(s + -t)*x+(a-b) = u-w by unfold u w;ring]
  change Real.cos u * Real.cos w = _
  rw [Real.cos_add u w, Real.cos_sub u w]
  ring

lemma Band.mul (hf : Band v H S f) (hg : Band v H T g) (hd : Disjoint S T) :
    Band v H (S ∪ T) (f*g) := by
  induction hf with
  | plus _ _ ih ik => rw [add_mul];exact ih.plus ik
  | scale c _ ih => rw [smul_mul_assoc];exact ih.scale c
  | cos u hu a =>
    induction hg with
    | plus _ _ ih ik => rw [mul_add];exact ih.plus ik
    | scale c _ ih => rw [mul_smul_comm];exact ih.scale c
    | cos w hw b =>
      rw [wave_mul, ← freq_neg, ← freq_add, ← freq_add]
      exact Band.scale _ ((Band.cos _ (hu.add hw hd) _).plus (Band.cos _ (hu.add hw.neg hd) _))

lemma Band.product (s : Finset I) (F : I → Times) (h : ∀ i ∈ s, Band v H {i} (F i)) :
    Band v H s (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact Band.one
  | @insert j s hj ih =>
    rw [prod_insert hj]
    have t := (h j (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))
      (disjoint_singleton_left.mpr hj)
    simpa using t

lemma meanWaveMul (s t a b : ℝ) :
    M (wave s a * wave t b) =
    (1 / 2 : ℝ) * ((if s + t = 0 then Real.cos (a+b) else 0) +
      (if s + -t = 0 then Real.cos (a-b) else 0)) := by
  have h := rAdd (rWave (s+t) (a+b)).1 (rWave (s + -t) (a-b)).1
  rw [wave_mul, (rScale _ h.1).2, h.2,(rWave ..).2,(rWave ..).2]

lemma splitFreq.no {u w : Row} (hs : splitFreq v H S T)
    (hu : box H S u) (hw : box H T w) (hz : freq v u + freq v w = 0) :
    freq v u = 0 := by
  have h := hs.2 _ (hu.add hw hs.1) ((freq_add ..).trans hz)
  have e : u = 0 := by
    funext l
    by_cases hl : l ∈ S
    · have ht := hw.2 l (fun hm => disjoint_left.mp hs.1 hl hm)
      simpa only [Pi.add_apply,ht,add_zero,Pi.zero_apply] using h l hl
    · exact hu.2 l hl
  simp [e,freq]

lemma factorM (hf : Band v H S f) (hg : Band v H T g) (hs : splitFreq v H S T) :
    M (f*g) = M f * M g := by
  have hd := hs.1
  induction hf with
  | plus h k ih ik =>
    rw [add_mul,(rAdd (h.mul hg hd).reg (k.mul hg hd).reg).2,(rAdd h.reg k.reg).2,ih,ik,add_mul]
  | scale c h ih =>
    rw [smul_mul_assoc,(rScale _ (h.mul hg hd).reg).2,(rScale _ h.reg).2,ih,mul_assoc]
  | cos u hu a =>
    have ha := Band.cos (v:=v) u hu a
    induction hg with
    | plus h k ih ik =>
      rw [mul_add,(rAdd (ha.mul h hd).reg (ha.mul k hd).reg).2,(rAdd h.reg k.reg).2,ih,ik,mul_add]
    | scale c h ih =>
      rw [mul_smul_comm,(rScale _ (ha.mul h hd).reg).2,(rScale _ h.reg).2,ih]
      ring
    | cos w hw b =>
      rw [meanWaveMul,(rWave ..).2,(rWave ..).2]
      by_cases h : freq v u = 0
      · by_cases k : freq v w = 0
        · simp [h,k,Real.cos_add,Real.cos_sub];ring
        · simp [h,k]
      · have h1 : freq v u + freq v w ≠ 0 := fun he => h (hs.no hu hw he)
        have h2 : freq v u + -freq v w ≠ 0 :=
          fun he => h (hs.no hu hw.neg (by rw [freq_neg];exact he))
        simp [h,h1,h2]

lemma factor_alone (hf : Band v H S f) (hg : Band v H T g)
    (hd : Disjoint S T) (hi : alone v H (S ∪ T)) :
    M (f*g) = M f * M g := factorM hf hg (hi.split hd)

lemma independent_prod (F : I → Times) (h : ∀ i, Band v H {i} (F i)) (hi : alone v H S) :
    M (∏ i ∈ S, F i) = ∏ i ∈ S, M (F i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,mOne]
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj,factor_alone (h j) (Band.product s F (fun i _ => h i))
      (disjoint_singleton_left.mpr hj) (by simpa using hi),ih (hi.mono (subset_insert ..))]

def ArcHyp : Prop := (by
  classical
  exact
    (∀ (n K : ℕ), 1 ≤ K → K < n → ∀ (a : ℝ),
      let L : ℝ := (K : ℝ) / (n : ℝ)
      let I : ℝ → ℝ := fun x => if Int.fract (x - a) ≤ L then 1 else 0
      let P : (ℤ → ℂ) → ℝ → ℝ := fun c x =>
        (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re
      ∃ (v q : ℤ → ℂ),
        v 0 = (K : ℂ) / (n : ℂ) ∧ q 0 = 1 / (n : ℂ) ∧
        (∀ k : ℤ, v (-k) = star (v k) ∧ q (-k) = star (q k)) ∧
        (∀ k : ℤ, n ≤ k.natAbs → v k = 0 ∧ q k = 0) ∧
        (∀ k : ℤ, k ≠ 0 →
          ‖v k‖ ≤ |Real.sin (Real.pi * (k : ℝ) * L)| /
            (Real.pi * (k.natAbs : ℝ)) ∧ ‖q k‖ ≤ 1 / (n : ℝ)) ∧
        (∀ x : ℝ, 0 ≤ P v x ∧ P v x ≤ 1 ∧ |I x - P v x| ≤ P q x)))

def piece (u a : ℝ) (z : ℂ) (k : ℤ) : Times := fun t =>
  (z * Complex.exp (2*(Real.pi : ℂ)*Complex.I*(k : ℂ)*((t*u+a : ℝ) : ℂ))).re

lemma piece_eq (u a : ℝ) (z : ℂ) (k : ℤ) :
    piece u a z k =
      z.re • wave (k*u) (2*Real.pi*k*a) - z.im • wave (k*u) (2*Real.pi*k*a-Real.pi/2) := by
  funext t
  let θ := 2*Real.pi*((k : ℝ)*u)*t + 2*Real.pi*k*a
  have he : 2*(Real.pi : ℂ)*Complex.I*(k : ℂ)*((t*u+a : ℝ) : ℂ) = (θ : ℂ)*Complex.I := by
    unfold θ
    push_cast
    ring
  simp only [piece,he,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,wave]
  rw [← add_sub_assoc,Real.cos_sub_pi_div_two]

lemma piece_info (hv : v i ≠ 0) (a : ℝ) (z : ℂ) (k : ℤ) (hk : k.natAbs ≤ H) :
    Band v H {i} (piece (v i) a z k) ∧ M (piece (v i) a z k) = if k = 0 then z.re else 0 := by
  have hw (b : ℝ) : Band v H {i} (wave ((k : ℝ)*v i) b) :=
    (freq_point v i k) ▸ (Band.cos (v := v) (point i k) (box_point i hk) b)
  constructor
  · rw [piece_eq]
    exact ((hw _).scale _).sub ((hw _).scale _)
  by_cases h : k = 0
  · subst k
    have he : piece (v i) a z 0 = fun _ => z.re := by funext t;simp [piece]
    rw [he,(rConst ..).2,ite_eq_left rfl]
  · have hn : (k:ℝ)*v i ≠ 0 := mul_ne_zero (by exact_mod_cast h) hv
    rw [piece_eq,(rSub ((hw _).scale _).reg ((hw _).scale _).reg).2,
      (rScale _ (hw _).reg).2,(rScale _ (hw _).reg).2,(rWave ..).2,(rWave ..).2]
    simp only [ite_eq_right hn,ite_eq_right h,mul_zero,sub_zero]

def trig (n : ℕ) (u a : ℝ) (c : ℤ → ℂ) : Times :=
  ∑ k ∈ Finset.Icc (1-(n:ℤ)) ((n:ℤ)-1), piece u a (c k) k

lemma trig_info (hv : v i ≠ 0) (a : ℝ) (c : ℤ → ℂ)
    {n : ℕ} (hn : 0 < n) (hb : n ≤ H+1) :
    Band v H {i} (trig n (v i) a c) ∧ M (trig n (v i) a c) = (c 0).re := by
  let T := Finset.Icc (1-(n:ℤ)) ((n:ℤ)-1)
  have h (k) (hk : k ∈ T) := piece_info (H:=H) hv a (c k) k
    (by have := mem_Icc.mp hk;omega)
  refine ⟨Band.sum T _ (fun k hk => (h k hk).1),?_⟩
  unfold trig
  rw [(rSum T (fun k => piece (v i) a (c k) k) (fun k hk => (h k hk).1.reg)).2]
  calc
    _ = ∑ k ∈ T, if k = 0 then (c k).re else 0 := sum_congr rfl fun k hk => (h k hk).2
    _ = (c 0).re := by simp [show (0:ℤ) ∈ T from mem_Icc.mpr (by omega)]

structure Patch (v : Speeds) (H : ℕ) (i : I) (P : ℝ → Prop) (p e : ℝ) where
  V : Times
  Q : Times
  bv : Band v H {i} V
  bq : Band v H {i} Q
  mv : M V = p
  mq : M Q = e
  lo : ∀ t, 0 ≤ V t
  hi : ∀ t, V t ≤ 1
  cost : ∀ t, 0 ≤ Q t
  inside : ∀ t, P t → 1 - V t ≤ Q t
  outside : ∀ t, ¬ P t → V t ≤ Q t

lemma patches (ar : ArcHyp) (hv : v i ≠ 0) (a b : ℝ) {n K : ℕ}
    (hK : 1 ≤ K) (hkn : K < n) (hn : n ≤ H+1) :
    Nonempty (Patch v H i (fun t => Int.fract (t*v i+a-b) ≤ (K:ℝ)/n)
      ((K:ℝ)/n) (1/(n:ℝ))) := by
  classical
  obtain ⟨u,q,hu,hq,_,_,_,hx⟩ := ar n K hK hkn b
  have ht := trig_info hv a u (by omega : 0 < n) hn
  have hs := trig_info hv a q (by omega : 0 < n) hn
  let V := trig n (v i) a u
  let Q := trig n (v i) a q
  have h (t : ℝ) : 0 ≤ V t ∧ V t ≤ 1 ∧
      |(if Int.fract (t*v i+a-b) ≤ (K:ℝ)/n then 1 else 0) - V t| ≤ Q t := by
    simpa only [V,Q,trig,Finset.sum_apply,piece,Complex.re_sum] using hx (t*v i+a)
  refine ⟨V,Q,ht.1,hs.1,?_,?_,fun t => (h t).1,fun t => (h t).2.1,
    fun t => (abs_nonneg _).trans (h t).2.2,?_,?_⟩
  · unfold V
    rw [ht.2,hu]
    simp [Complex.div_natCast_re]
  · unfold Q
    rw [hs.2,hq]
    simp
  · intro t hi
    have hp := (h t).2.2
    rw [ite_eq_left hi] at hp
    exact (le_abs_self _).trans hp
  · intro t hi
    have hp := (h t).2.2
    rw [ite_eq_right hi,zero_sub,abs_neg] at hp
    exact (le_abs_self _).trans hp

def near (x : ℝ) := min (Int.fract x) (1-Int.fract x)
def bad (x : ℝ) := near x ≤ 1 / 20

lemma bad_iff (x : ℝ) : bad x ↔ ∃ z : ℤ, |x-z| ≤ 1/20 := by
  unfold bad near
  rw [← abs_sub_round_eq_min]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨z,h⟩ => (round_le x z).trans h⟩

lemma bad_seg (x : ℝ) : bad x ↔ Int.fract (x - (-1/20)) ≤ 1 / 10 := by
  rw [bad_iff]
  constructor
  · rintro ⟨z,hz⟩
    rw [← Int.fract_sub_intCast _ z,Int.fract_eq_self.mpr]
    · rw [abs_le] at hz;linarith
    · rw [abs_le] at hz;constructor <;> linarith
  · intro h
    refine ⟨⌊x - (-1/20)⌋,?_⟩
    have h0 := Int.fract_nonneg (x - (-1/20))
    unfold Int.fract at h h0
    rw [abs_le];constructor <;> linarith

abbrev Data (v : Speeds) (a : Speeds) (H : ℕ) (e : ℝ) :=
  ∀ i, Patch v H i (fun t => bad (t * v i + a i)) (1/10) e

lemma getData (ar : ArcHyp) (hv : ∀ i, v i ≠ 0) (a : Speeds) {n K : ℕ}
    (hK : 1 ≤ K) (hkn : K < n) (hn : n ≤ H+1) (he : (K : ℝ)/n = 1/10) :
    Nonempty (Data v a H (1 / n)) := by
  have h (i : I) := patches ar (hv i) (a i) (-1/20) hK hkn hn
  simp only [he, ← bad_seg] at h
  exact ⟨fun i => Classical.choice (h i)⟩


end ShortDensity
end
