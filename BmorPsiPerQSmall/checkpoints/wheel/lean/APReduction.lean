import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace G018AP
open Finset Filter Topology

noncomputable section

def mass (q a n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0

def enter (q a n : ℕ) : Prop := n % q = a % q ∧ IsPrimePow n

def scaled (q a n : ℕ) := (q.totient : ℝ) * mass q a n

def R (y t : ℝ) := (t-y)/Real.sqrt t

lemma nn (q a n : ℕ) : 0 ≤ scaled q a n := by
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_)
  intro k _
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma flat {q a n : ℕ} (h : ¬ enter q a (n+1)) : scaled q a (n+1) = scaled q a n := by
  unfold scaled mass
  rw [Finset.sum_range_succ]
  by_cases e : (n+1)%q = a%q
  · have hu : ¬ IsPrimePow (n+1) := fun h₁ => h ⟨e,h₁⟩
    rw [ite_eq_left e,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hu,add_zero]
  · rw [ite_eq_right e,add_zero]

lemma up {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (h : x ≤ y) : R c x ≤ R c y := by
  have hle := Real.sqrt_le_sqrt h
  rw [R,R,sub_div,sub_div,Real.div_sqrt,Real.div_sqrt]
  exact sub_le_sub hle (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hx) hle)

lemma absolute_iff {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (w c : ℝ) :
    |w-x/m| ≤ c * Real.sqrt x ↔
    -(c*m) ≤ R (m*w) x ∧ R (m*w) x ≤ c*m := by
  rw [abs_sub_comm, ←mul_le_mul_iff_right₀ hm]
  have hh : m * |x/m-w| = |x-m*w| := by
    rw [←abs_of_pos hm, ←abs_mul]
    rw [abs_of_pos hm, mul_sub, mul_div_cancel₀ _ hm.ne']
  rw [hh,show m*(c*Real.sqrt x) = c*m*Real.sqrt x by ring,
    abs_le,R,le_div_iff₀ (Real.sqrt_pos.mpr hx),div_le_iff₀ (Real.sqrt_pos.mpr hx),neg_mul]

def Window (q a L U : ℕ) (c : ℝ) : Prop :=
  ∀ x : ℝ, (L:ℝ) ≤ x → x ≤ U →
    |mass q a ⌊x⌋₊ - x/(q.totient:ℝ)| ≤ c * Real.sqrt x

def Jumps (q a L U : ℕ) (c : ℝ) : Prop :=
  (∀ n : ℕ, L ≤ n → n ≤ U → (n=L ∨ enter q a n) →
    -(c*q.totient) ≤ R (scaled q a n) n) ∧
  (∀ n : ℕ, L ≤ n → n < U → (n+1=U ∨ enter q a (n+1)) →
    R (scaled q a n) ((n:ℝ)+1) ≤ c*q.totient) ∧
    R (scaled q a U) U ≤ c*q.totient

lemma from_window {q a L U : ℕ} {c : ℝ} (hq : 0 < q) (hl : 0 < L) (hu : L ≤ U)
    (h : Window q a L U c) : Jumps q a L U c := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have H (x : ℝ) (hx : (L:ℝ) ≤ x) (hy : x ≤ U) :
      -(c*q.totient) ≤ R (scaled q a ⌊x⌋₊) x ∧ R (scaled q a ⌊x⌋₊) x ≤ c*q.totient :=
    (absolute_iff hφ (hl'.trans_le hx) _ _).mp (h _ hx hy)
  refine ⟨?_,?_,?_⟩
  · intro n hn hn' _
    simpa only [Nat.floor_natCast] using (H n (by exact_mod_cast hn) (by exact_mod_cast hn')).1
  · intro n hn hn' _
    have hc : ContinuousAt (R (scaled q a n)) ((n : ℝ) + 1) :=
      (continuousAt_id.sub continuousAt_const).div continuousAt_id.sqrt
        (by change Real.sqrt ((n:ℝ)+1) ≠ 0; positivity)
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio ((n:ℝ)+1))).tendsto
    filter_upwards [Ioo_mem_nhdsLT (show (n:ℝ) < (n:ℝ)+1 by linarith)] with t ht
    have h₁ : (L : ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : (n : ℝ)+1 ≤ U := by exact_mod_cast hn'
    have h₃ := (H t (h₁.trans ht.1.le) (ht.2.le.trans h₂)).2
    rwa [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1.le)).mpr
      ⟨ht.1.le,ht.2⟩] at h₃
  · simpa only [Nat.floor_natCast] using (H U (by exact_mod_cast hu) le_rfl).2

lemma to_window {q a L U : ℕ} {c : ℝ} (hq : 0 < q) (hl : 0 < L)
    (h : Jumps q a L U c) : Window q a L U c := by
  obtain ⟨hlo,hhi,hend⟩ := h
  have lb (n : ℕ) (hn : L ≤ n) (hn' : n ≤ U) :
      -(c*q.totient) ≤ R (scaled q a n) n := by
    induction n,hn using Nat.le_induction with
    | base => exact hlo _ le_rfl hn' (Or.inl rfl)
    | succ n hn ih =>
      by_cases hz : enter q a (n+1)
      · exact hlo _ (by omega) hn' (Or.inr hz)
      · rw [flat hz]
        exact (ih (by omega)).trans (up (nn q a n)
          (by exact_mod_cast (show 0 < n by omega)) (by push_cast; linarith))
  have ub (n : ℕ) (hn : L ≤ n) (hn' : n < U) :
      R (scaled q a n) ((n:ℝ)+1) ≤ c*q.totient := by
    have hb : n ≤ U-1 := by omega
    have hU : 0 < U := by omega
    clear hn'
    induction hb using Nat.decreasingInduction with
    | self => exact hhi _ hn (by omega) (Or.inl (by omega))
    | of_succ n _ ih =>
      by_cases hz : enter q a (n+1)
      · exact hhi _ hn (by omega) (Or.inr hz)
      · have hnext := ih (by omega)
        rw [flat hz, Nat.cast_succ] at hnext
        exact (up (nn q a n) (by positivity)
          (show (n:ℝ)+1 ≤ (n:ℝ)+1+1 by linarith)).trans hnext
  intro t ht ht'
  have hpos : 0 < (L:ℝ) := by exact_mod_cast hl
  have hfloor := Nat.floor_le (hpos.le.trans ht)
  have hnext := Nat.lt_floor_add_one t
  have h₁ : L ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h₂ : ⌊t⌋₊ ≤ U := by exact_mod_cast hfloor.trans ht'
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (absolute_iff hφ (hpos.trans_le ht) _ _).mpr
  constructor
  · exact (lb _ h₁ h₂).trans (up (nn q a _)
      (by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)) hfloor)
  · rcases ht'.eq_or_lt with e|h'
    · rw [e,Nat.floor_natCast]; exact hend
    · have h₃ : ⌊t⌋₊ < U := by exact_mod_cast hfloor.trans_lt h'
      exact (up (nn q a _) (hpos.trans_le ht) hnext.le).trans (ub _ h₁ h₃)

theorem jumps_iff {q a L U : ℕ} {c : ℝ} (hq : 0 < q) (hl : 0 < L) (hu : L ≤ U) :
    Window q a L U c ↔ Jumps q a L U c :=
  ⟨from_window hq hl hu,to_window hq hl⟩

def APRange (M : ℕ) (c : ℝ) : Prop :=
  ∀ q a : ℕ, 3 ≤ q → q ≤ 105 → a.Coprime q → Window q a 1 M c

def ReducedCheck (M : ℕ) (c : ℝ) : Prop :=
  ∀ q ∈ Finset.Icc 3 105, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    Jumps q a 1 M c

lemma representative (q a n : ℕ) : mass q (a%q) n = mass q a n := by
  simp only [mass,Nat.mod_mod]

theorem residue_reduction (M : ℕ) (hM : 1 ≤ M) (c : ℝ) :
    APRange M c ↔ ReducedCheck M c := by
  constructor
  · intro h q hq a ha
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
    exact (jumps_iff (by omega) one_pos hM).mp (h q a hl hu (Finset.mem_filter.mp ha).2)
  · intro h q a hq hu ha
    have hqa : (a%q).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec q a,Nat.gcd_comm]
      exact ha
    have hv := h q (Finset.mem_Icc.mpr ⟨hq,hu⟩) (a%q)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),hqa⟩)
    intro x hx hy
    rw [← representative]
    exact (to_window (by omega) one_pos hv) x hx hy

-- The worst left limit is forced, independently of the computation.
lemma before_seven : scaled 6 1 6 = 0 := by
  unfold scaled mass
  have h : ArithmeticFunction.vonMangoldt 1 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_one
  norm_num [Finset.sum_range_succ,h]

theorem lower_constant {M : ℕ} {c : ℝ} (hM : 7 ≤ M) (h : APRange M c) :
    Real.sqrt 7 / 2 ≤ c := by
  have hj := from_window (q:=6) (a:=1) (by decide) (by decide) (show 1 ≤ M by omega)
    (h 6 1 (by decide) (by decide) (by decide))
  have ht := hj.2.1 6 (by decide) (by omega) (Or.inr
    ⟨by decide, (by decide : Nat.Prime 7).isPrimePow⟩)
  rw [before_seven,R,sub_zero,Real.div_sqrt,show Nat.totient 6=2 by decide] at ht
  norm_num at ht
  linarith

theorem optimal_of_check {M : ℕ} (hM : 7 ≤ M)
    (hc : ReducedCheck M (Real.sqrt 7/2)) :
    IsLeast {c : ℝ | APRange M c} (Real.sqrt 7/2) := by
  exact ⟨(residue_reduction M (by omega) _).mpr hc, fun _ h => lower_constant hM h⟩

lemma relax {M : ℕ} {c c' : ℝ} (h : APRange M c) (hc : c ≤ c') : APRange M c' := by
  intro q a hq hu ha x hx hy
  exact (h q a hq hu ha x hx hy).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

lemma sq_const : Real.sqrt 7 / 2 < (1.745 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]

-- The larger interval suffices simultaneously for every q in the requested range.
theorem range_cast {M : ℕ} {c : ℝ} (h : APRange M c) {q a : ℕ} {x : ℝ}
    (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) (hx : 1 ≤ x) (hy : x ≤ M) :
    |mass q a ⌊x⌋₊ - x / q.totient| ≤ c * Real.sqrt x :=
  h q a hq hu ha x (by simpa using hx) hy

def allRequested : Prop :=
  (∀ q ∈ Finset.Icc 3 100, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    Jumps q a 1 (10^13) 1.745) ∧
  (∀ q ∈ Finset.Icc 101 105, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    Jumps q a 1 (10^12) 1.745)

lemma from_residue {L U q a : ℕ} (hq : 0 < q) (hL : 0 < L) {c : ℝ}
    (hc : ∀ r ∈ (Finset.range q).filter (fun r => r.Coprime q), Jumps q r L U c)
    (ha : a.Coprime q) : Window q a L U c := by
  have hd : (a%q).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec q a,Nat.gcd_comm]
    exact ha
  intro x hx hy
  rw [← representative]
  exact to_window hq hL (hc (a%q) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt a hq),hd⟩)) x hx hy

def Initial : Prop := (
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (6 : ℕ)),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x)

def BMOR : Prop := (
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (13 : ℕ))
    (hqx : q ≤ 100 ∨ x ≤ (10 : ℝ) ^ (12 : ℕ)),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x)

theorem million_of_sharp (h : ReducedCheck (10^6) (Real.sqrt 7/2)) : Initial := by
  have h1 := (residue_reduction (10^6) (by decide) _).mpr h
  have h2 := relax h1 sq_const.le
  unfold Initial
  intro ψ q a x hq hu ha hx hy
  exact range_cast h2 hq hu ha hx (by exact_mod_cast hy)

theorem bmor_iff : BMOR ↔ allRequested := by
  constructor
  · intro h
    constructor
    · intro q hq a ha
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
      refine from_window (by omega) (by decide) (by decide) ?_
      intro x hx hy
      exact h q a x hl (by omega) (Finset.mem_filter.mp ha).2 (by simpa using hx)
        (by exact_mod_cast hy) (Or.inl hu)
    · intro q hq a ha
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
      refine from_window (by omega) (by decide) (by decide) ?_
      intro x hx hy
      have hxb : x ≤ (10:ℝ)^12 := by exact_mod_cast hy
      exact h q a x (by omega) hu (Finset.mem_filter.mp ha).2 (by simpa using hx)
        (hxb.trans (by norm_num)) (Or.inr hxb)
  · rintro ⟨h1,h2⟩
    unfold BMOR
    intro ψ q a x hl hu ha hxl hxu hx
    by_cases h : q ≤ 100
    · exact from_residue (by omega) (by decide) (h1 q (Finset.mem_Icc.mpr ⟨hl,h⟩))
        ha x (by simpa using hxl) (by exact_mod_cast hxu)
    · have e := hx.resolve_left h
      exact from_residue (by omega) (by decide) (h2 q (Finset.mem_Icc.mpr ⟨by omega,hu⟩))
        ha x (by simpa using hxl) (by exact_mod_cast e)

theorem bmor_of_sharp (h : ReducedCheck (10^13) (Real.sqrt 7/2)) : BMOR := by
  have h1 := (residue_reduction (10^13) (by decide) _).mpr h
  have h2 := relax h1 sq_const.le
  unfold BMOR
  intro ψ q a x hl hu ha hxl hxu _
  exact range_cast h2 hl hu ha hxl (by exact_mod_cast hxu)

-- Transfer an enclosure at two consecutive checkpoints to all real values in the block.
lemma mass_mono (q a : ℕ) : Monotone (mass q a) := by
  intro k l h
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h)) ?_
  intro i _ _
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem block_sound {q a L U : ℕ} {c B lo hi : ℝ}
    (hq : 0 < q) (hL : 0 < L) (hc : 0 ≤ c)
    (hsqrt : B ≤ Real.sqrt L)
    (hl : lo ≤ mass q a L) (hh : mass q a U ≤ hi)
    (h₁ : (U:ℝ) - (q.totient:ℝ)*lo ≤ c*q.totient*B)
    (h₂ : (q.totient:ℝ)*hi - L ≤ c*q.totient*B) : Window q a L U c := by
  intro x hx hy
  have h0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hL) hx
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h₃ := hl.trans (mass_mono q a (Nat.le_floor hx))
  have hU : ⌊x⌋₊ ≤ U := by exact_mod_cast (Nat.floor_le h0.le).trans hy
  have h₄ := (mass_mono q a hU).trans hh
  have h₅ := mul_le_mul_of_nonneg_left (hsqrt.trans (Real.sqrt_le_sqrt hx)) (mul_nonneg hc hφ.le)
  have hj := mul_le_mul_of_nonneg_left h₃ hφ.le
  have hk := mul_le_mul_of_nonneg_left h₄ hφ.le
  rw [absolute_iff hφ h0,R,le_div_iff₀ (Real.sqrt_pos.mpr h0),div_le_iff₀ (Real.sqrt_pos.mpr h0)]
  constructor <;> linarith only [hj,hk,hx,hy,h₁,h₂,h₅]

open scoped Classical

def events (q a L U : ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter (enter q a)

lemma log_increment (q a : ℕ) {L U : ℕ} (h : L ≤ U) :
    mass q a U - mass q a L =
      ∑ n ∈ events q a L U, Real.log (n.minFac:ℝ) := by
  have hs : Finset.Ico (L+1) (U+1) = Finset.Ioc L U := by
    ext i
    rw [Finset.mem_Ico, Finset.mem_Ioc];omega
  unfold mass events
  rw [←Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h),add_sub_cancel_left,
    hs,Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.vonMangoldt_apply]
  unfold enter
  split_ifs <;> tauto

lemma log_product (q a : ℕ) {L U : ℕ} (h : L ≤ U) :
    mass q a U - mass q a L =
      Real.log (∏ n ∈ events q a L U, (n.minFac:ℝ)) := by
  rw [log_increment q a h, Real.log_prod]
  exact fun i _ => by exact_mod_cast (Nat.minFac_pos i).ne'

lemma linear_log {a b t : ℝ} (ha : 0 < a) (hl : a ≤ t) (hu : t ≤ b) :
    Real.log a + (t-a)/b ≤ Real.log t ∧ Real.log t ≤ Real.log a + (t-a)/a := by
  have ht := ha.trans_le hl
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ha.ne' ht.ne'] at h₁
  rw [Real.log_div ht.ne' ha.ne'] at h₂
  refine ⟨?_,?_⟩
  · have ha' := div_le_div_of_nonneg_left (sub_nonneg.mpr hl) ht hu
    rw [sub_div t a t,div_self ht.ne'] at ha'
    linarith
  · rw [sub_div,div_self ha.ne']
    linarith

-- This identity justifies updating many primes at once by their count
-- and sum of offsets from L.
def offset (V : Finset ℕ) (L : ℕ) : ℕ := ∑ p ∈ V, (p-L)

theorem aggregated {L U : ℕ} (hL : 0 < L) (V : Finset ℕ)
    (hv : V ⊆ Ioc L U) :
    (V.card:ℝ) * Real.log L + (offset V L:ℝ)/U ≤ ∑ p ∈ V, Real.log p ∧
    ∑ p ∈ V, Real.log p ≤ (V.card:ℝ) * Real.log L + (offset V L:ℝ)/L := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hlog (p : ℕ) (hp : p ∈ V) :
      Real.log L + ((p-L:ℕ):ℝ)/U ≤ Real.log p ∧
      Real.log p ≤ Real.log L + ((p-L:ℕ):ℝ)/L := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (hv hp)
    rw [Nat.cast_sub ha.le]
    exact linear_log hL' (by exact_mod_cast ha.le) (by exact_mod_cast hb)
  have hl := Finset.sum_le_sum (s := V) fun p hp => (hlog p hp).1
  have hu := Finset.sum_le_sum (s := V) fun p hp => (hlog p hp).2
  simp only [offset,Nat.cast_sum,Finset.sum_div]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] using And.intro hl hu

def ordinary (q a L U : ℕ) := (events q a L U).filter Nat.Prime
def powers (q a L U : ℕ) := (events q a L U).filter (fun n => ¬ n.Prime)
def extra (q a L U : ℕ) : ℝ := ∑ n ∈ powers q a L U, Real.log (n.minFac:ℝ)

lemma weighted_step (q a : ℕ) {L U : ℕ} (hle : L ≤ U) :
    mass q a U = mass q a L + (∑ p ∈ ordinary q a L U, Real.log p) + extra q a L U := by
  have h := log_increment q a hle
  rw [← Finset.sum_filter_add_sum_filter_not (events q a L U) Nat.Prime] at h
  have hh : (∑ n ∈ ordinary q a L U, Real.log (n.minFac:ℝ)) =
      ∑ n ∈ ordinary q a L U, Real.log n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.mp hn).2.minFac_eq]
  change mass q a U - mass q a L =
    (∑ n ∈ ordinary q a L U, Real.log (n.minFac:ℝ))+ extra q a L U at h
  rw [hh] at h
  linarith

theorem checkpoint {L U q a : ℕ} (hL : 0 < L) (hle : L ≤ U) :
    let V := ordinary q a L U
    let W := mass q a L + (V.card:ℝ) * Real.log L + extra q a L U
    W + (offset V L:ℝ)/U ≤ mass q a U ∧
      mass q a U ≤ W + (offset V L:ℝ)/L := by
  intro V W
  have hv : V ⊆ Ioc L U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have h := aggregated hL V hv
  dsimp only [W]
  have hw : mass q a U = mass q a L + (∑ p ∈ V, Real.log p) + extra q a L U :=
    weighted_step q a hle
  constructor <;> linarith only [h.1,h.2,hw]

lemma log2_interval : (693147:ℝ)/1000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693148:ℝ)/1000000 :=
  ⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩

-- An alternative certificate for direct prime-product checks.
lemma product_endpoint {x a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : a ≤ b) (hl : 2^k * a ≤ x) (hu : x ≤ 2^k * b) :
    (k:ℝ)*(693147/1000000)+ (1-1/a) ≤ Real.log x ∧
      Real.log x ≤ (k:ℝ)*(693148/1000000) + (b-1) := by
  have hb' := ha.trans_le hb
  have hxl := Real.log_le_log (by positivity) hl
  have hxu := Real.log_le_log (lt_of_lt_of_le (by positivity) hl) hu
  rw [Real.log_mul (by positivity) ha.ne', Real.log_pow] at hxl
  rw [Real.log_mul (by positivity) hb'.ne',Real.log_pow] at hxu
  have hh := Real.log_le_sub_one_of_pos (one_div_pos.mpr ha)
  rw [Real.log_div one_ne_zero ha.ne',Real.log_one] at hh
  constructor
  · linarith only [hxl,hh,mul_le_mul_of_nonneg_left log2_interval.1 (Nat.cast_nonneg k)]
  · linarith only [hxu,Real.log_le_sub_one_of_pos hb',
      mul_le_mul_of_nonneg_left log2_interval.2 (Nat.cast_nonneg k)]

-- The convergence estimate for the scaled logarithm series uses the
-- slightly weaker geometric remainder as it still fits in one unit.
def series (n : ℕ) (x : ℝ) := 2 * ∑ i ∈ Finset.range n, x ^ (2*i+1) / (2*i+1)

lemma series_error {n : ℕ} {x S : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3)
    (hs : 0 < S) (hk : 2*(1/3:ℝ)^(2*n+1)*S ≤ 8/9) :
    series n x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ series n x + 1/S := by
  have h1 : x < 1 := by linarith
  have h₁ := Real.sum_range_le_log_div hx h1 n
  have h₂ := Real.log_div_le_sum_range_add hx h1 n
  have hden : 8/9 ≤ 1 - x^2 := by
    nlinarith [pow_le_pow_left₀ hx hu 2]
  have htail : 2*(x^(2*n+1)/(1-x^2)) ≤ 1/S := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) hs]
    have h := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu (2*n+1)) (by norm_num : (0:ℝ)≤2)) hs.le)
    exact h.trans (hk.trans (by linarith))
  unfold series
  constructor <;> linarith only [h₁,h₂,htail]

theorem atanh56 {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/3) :
    series 18 x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ series 18 x + 1/(2:ℝ)^56 :=
  series_error h hu (by positivity) (by norm_num)

theorem atanh44 {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/3) :
    series 15 x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ series 15 x + 1/(2:ℝ)^44 :=
  series_error h hu (by positivity) (by norm_num)

lemma ratio_log {n b : ℝ} (hb : 0 < b) (hn : b ≤ n) (hn' : n ≤ 2*b) :
    let x := (n-b)/(n+b)
    0 ≤ x ∧ x ≤ 1/3 ∧ Real.log n = Real.log b + Real.log ((1+x)/(1-x)) := by
  intro x
  have hp : 0 < n := hb.trans_le hn
  have hnb : 0 < n+b := by positivity
  have hx : x ≤ 1/3 := (div_le_iff₀ hnb).mpr (by linarith)
  refine ⟨div_nonneg (sub_nonneg.mpr hn) hnb.le,hx,?_⟩
  have e : (1+x)/(1-x)=n/b := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) hb.ne']
    dsimp only [x]
    field_simp
    ring
  rw [e,Real.log_div hp.ne' hb.ne'];ring

lemma sharp_comparison {c : ℝ} (hc : c ≤ (1322875:ℝ)/1000000) :
    c < Real.sqrt 7 / 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num),Real.sqrt_nonneg 7]

lemma join {q a i j k : ℕ} {c : ℝ} (h₁ : Window q a i j c) (h₂ : Window q a j k c) :
    Window q a i k c := by
  intro x hi hk
  rcases le_total x (j:ℝ) with hj|hj
  · exact h₁ x hi hj
  · exact h₂ x hj hk

-- A monotone prefix plus two rational endpoint enclosures suffices for all x.
lemma extend {q a L U : ℕ} {c B lo hi : ℝ}
    (hq : 0 < q) (hL : 0 < L) (hc : 0 ≤ c)
    (hsqrt : B ≤ Real.sqrt L)
    (hl : lo ≤ mass q a L) (hh : mass q a U ≤ hi)
    (h₁ : (U:ℝ) - (q.totient:ℝ)*lo ≤ c*q.totient*B)
    (h₂ : (q.totient:ℝ)*hi - L ≤ c*q.totient*B)
    (h : Window q a 1 L c) : Window q a 1 U c :=
  join h (block_sound hq hL hc hsqrt hl hh h₁ h₂)

theorem extended_sharp {M : ℕ} (hM : 10^6 ≤ M)
    (hs : ReducedCheck (10^6) (Real.sqrt 7/2))
    (hblocks : ∀ q ∈ Icc 3 105, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      Window q a (10^6) M ((1322875:ℝ)/1000000)) :
    IsLeast {c : ℝ | APRange M c} (Real.sqrt 7/2) := by
  apply optimal_of_check (by omega)
  intro q hq a ha
  have hp : 0 < q := by have := mem_Icc.mp hq;omega
  have h₀ := to_window hp (by decide) (hs q hq a ha)
  refine from_window hp (by decide) (by omega) (join h₀ ?_)
  intro x hx hy
  exact (hblocks q hq a ha x hx hy).trans
    (mul_le_mul_of_nonneg_right (sharp_comparison le_rfl).le (Real.sqrt_nonneg _))

-- Sharpness requires the left limit at 7. The following also separates
-- the finite initial segment from the larger computation at the weaker threshold.
def Blocks (M : ℕ) (c : ℝ) : Prop :=
  ∀ q ∈ Finset.Icc 3 105, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    Window q a (10^6) M c

lemma concatenate {M : ℕ} (hM : 10^6 ≤ M) {c : ℝ}
    (first : ReducedCheck (10^6) c) (rest : Blocks M c) :
    ReducedCheck M c := by
  intro q hq a ha
  have h0 : 0 < q := by have := Finset.mem_Icc.mp hq;omega
  exact from_window h0 (by decide) (by omega)
    (join (to_window h0 (by decide) (first q hq a ha)) (rest q hq a ha))

lemma sharp_initial_gives_initial (h : ReducedCheck (10^6) (Real.sqrt 7/2)) :
    ReducedCheck (10^6) 1.745 :=
  (residue_reduction _ (by decide) _).mp
    (relax ((residue_reduction _ (by decide) _).mpr h) sq_const.le)

end
end G018AP

namespace G018Tail
open Filter
noncomputable section

private theorem ten_bounds : (2.30:ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.31 := by
  rw [Real.log_ten_eq]
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma grow {x b : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    Real.sqrt b * Real.exp ((Real.log x - Real.log b) / 2) = Real.sqrt x := by
  have h := hb.trans_le hx
  rw [←Real.exp_log (Real.sqrt_pos.mpr hb), ←Real.exp_add, Real.log_sqrt hb.le,
    show Real.log b / 2 + (Real.log x - Real.log b)/2 = Real.log x/2 by ring,
    ←Real.log_sqrt h.le, Real.exp_log (Real.sqrt_pos.mpr h)]

lemma large_log {x : ℝ} (hx : (10:ℝ)^13 ≤ x) :
    29 ≤ Real.log x ∧ (Real.log x)^3 ≤ (9/1000:ℝ)*Real.sqrt x := by
  let b := (10:ℝ)^13
  have hb : 0 < b := by dsimp [b]; norm_num
  have hlo : 29 ≤ Real.log b := by
    rw [show b = (10:ℝ)^13 from rfl,Real.log_pow]
    norm_num
    linarith [ten_bounds.1]
  have hh : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  have hm := hlo.trans hh
  have hl : Real.log b ≤ 30 := by
    change Real.log ((10:ℝ)^13) ≤ _
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hs : 3000000 ≤ Real.sqrt b :=
    Real.le_sqrt_of_sq_le (by dsimp [b];norm_num)
  let z := (Real.log x - Real.log b)/6
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hh) (by norm_num)
  have hu : Real.log x ≤ 30 * Real.exp z := by
    have hl' := Real.add_one_le_exp z
    have he : Real.log x = Real.log b + 6*z := by dsimp [z];ring
    linarith
  have hw : 3000000 * Real.exp (3*z) ≤ Real.sqrt x := by
    rw [show 3*z = (Real.log x - Real.log b)/2 by dsimp [z];ring]
    exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans (grow hb hx).le
  refine ⟨hm,(pow_le_pow_left₀ (by linarith : 0 ≤ Real.log x) hu 3).trans ?_⟩
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  linarith only [hw]

lemma root_small {x : ℝ} (hx : 2*(10:ℝ)^9 ≤ x) :
    1.745 * Real.sqrt x ≤ (9600:ℝ) / 10^7 * x / Real.log x := by
  let b := 2*(10:ℝ)^9
  have hb : 0 < b := by dsimp [b];norm_num
  have hhi : Real.log b ≤ 22 := by
    dsimp only [b]
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
    linarith [ten_bounds.2,Real.log_two_lt_d9]
  have hh : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  have hs : 44000 ≤ Real.sqrt b :=
    Real.le_sqrt_of_sq_le (by dsimp [b];norm_num)
  have hw := (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans (grow hb hx).le
  let z := (Real.log x-Real.log b)/2
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hh) (by norm_num)
  have hhx : 2000 * Real.log x ≤ Real.sqrt x := by
    calc
      _ = 2000 * (Real.log b + 2*z) := by dsimp only [z];ring
      _ ≤ 44000 * (z+1) := by linarith only [hhi,hz]
      _ ≤ 44000 * Real.exp z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by norm_num)
      _ ≤ _ := hw
  have ha : 1.745 * Real.log x ≤ (9600:ℝ) / 10^7 * Real.sqrt x := by
    rw [show (9600:ℝ) / 10^7 = 96 / 100000 by norm_num]
    linarith only [hhx,Real.sqrt_nonneg x]
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ hl]
  have he := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg x)
  rw [mul_assoc _ (Real.sqrt x),Real.mul_self_sqrt (hb.le.trans hx)] at he
  linarith

def G (L m : ℝ) :=
  L^2 / (8*Real.pi) + m*L / (2*Real.pi) + (3/4:ℝ)*L + (1/2:ℝ)*m

lemma G_le {L m T : ℝ} (hL : 29 ≤ L) (hm : 0 ≤ m) (ht : m ≤ T) :
    G L m ≤ L^2 / 24 + T*L / 6 + 3/4 * L + T/2 := by
  have hp := Real.pi_gt_three
  have h0 : 0 ≤ L := by linarith
  have h1 := div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num : (0:ℝ) < 24)
    (by linarith : (24:ℝ) ≤ 8 * Real.pi)
  have h2 : m*L/(2*Real.pi) ≤ T*L/6 :=
    (div_le_div_of_nonneg_left (mul_nonneg hm h0) (by norm_num : (0:ℝ) < 6)
      (by linarith : 6 ≤ 2*Real.pi)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht h0) (by norm_num))
  unfold G
  linarith only [h1,h2,ht]

lemma tail_coeff {x q T k c : ℝ} (hx : (10:ℝ)^13 ≤ x)
    (hq : 1 ≤ q) (ht : Real.log q ≤ T)
    (hk : 0 < k) (h : ∀ L : ℝ, 29 ≤ L → L^2/24 + T*L/6 + 3/4*L + T/2 ≤ k*L^2)
    (hc : k*(9/1000) ≤ c) :
    Real.sqrt x * G (Real.log x) (Real.log q) ≤ c*x/Real.log x := by
  obtain ⟨hL,hs⟩ := large_log hx
  have hl : 0 < Real.log x := by linarith
  have hx' : 0 ≤ x := by linarith
  have hG := (G_le hL (Real.log_nonneg hq) ht).trans (h _ hL)
  rw [le_div_iff₀ hl]
  calc
    _ ≤ Real.sqrt x * (k*(Real.log x)^2) * Real.log x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)) hl.le
    _ = (k * Real.sqrt x) * (Real.log x)^3 := by ring
    _ ≤ (k * Real.sqrt x) * (9/1000*Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (k*(9/1000))*x := by
      rw [mul_mul_mul_comm,Real.mul_self_sqrt hx']
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hx'

theorem coeff_105 {x : ℝ} {q : ℕ} (hx : (10:ℝ)^13 ≤ x) (hl : 3 ≤ q) (hu : q ≤ 105) :
    Real.sqrt x * G (Real.log x) (Real.log q) ≤ (9600:ℝ) / 10^7 * x / Real.log x := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h5 : Real.log (q:ℝ) ≤ 5 := by
    refine (Real.log_le_log (by linarith : (0:ℝ)<q)
      (show (q:ℝ) ≤ 2^7 by exact_mod_cast (show q ≤ 2^7 by omega))).trans ?_
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine tail_coeff hx h1 h5 (show (0:ℝ)<1/10 by norm_num) ?_ (by norm_num)
  intro L hL
  nlinarith [sq_nonneg (L-29)]

theorem coeff_10000 {x : ℝ} {q : ℕ} (hx : (10:ℝ)^13 ≤ x) (hl : 3 ≤ q) (hu : q ≤ 10^4) :
    Real.sqrt x * G (Real.log x) (Real.log q) < x / (840 * Real.log x) := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h10 : Real.log (q:ℝ) ≤ 10 := by
    refine (Real.log_le_log (by linarith : (0:ℝ)<q)
      (show (q:ℝ) ≤ 10^4 by exact_mod_cast hu)).trans ?_
    rw [Real.log_pow]
    norm_num
    linarith [ten_bounds.2]
  have hx' : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  refine lt_of_le_of_lt (tail_coeff (c:=118/100000) hx h1 h10
    (show (0:ℝ)<131/1000 by norm_num) ?_ (by norm_num)) ?_
  · intro L hL'
    nlinarith [sq_nonneg (L-29)]
  · rw [div_lt_div_iff₀ hL (by positivity)]
    nlinarith [mul_pos hx' hL]

open G018AP

def SmallQ : Prop := (
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x)

def Blanket : Prop := (
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 10 ^ 4) (ha : a.Coprime q)
    (hx : (8 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| < x / (840 * Real.log x))

def HalfPlane : Prop := (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)

def Explicit : Prop := ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d → |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))

lemma ap_eq (x : ℝ) (q a : ℕ) :
    G018AP.mass q a ⌊x⌋₊ =
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a),
      ArithmeticFunction.vonMangoldt n := by
  classical
  rw [G018AP.mass, Finset.sum_filter]
  let F := fun n : ℕ => if n%q = a%q then ArithmeticFunction.vonMangoldt n else 0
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

theorem high_small (hg : Explicit) (q a : ℕ) (x : ℝ)
    (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) (hx : 10^13 ≤ x) :
    |G018AP.mass q a ⌊x⌋₊ - x/q.totient| ≤ (9600:ℝ)/10^7*x/Real.log x := by
  rw [ap_eq]
  exact (hg x q a (by linarith) hl ha).trans (coeff_105 hx hl hu)

theorem high_blanket (hg : Explicit) (q a : ℕ) (x : ℝ)
    (hl : 3 ≤ q) (hu : q ≤ 10^4) (ha : a.Coprime q) (hx : 10^13 ≤ x) :
    |G018AP.mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x) := by
  rw [ap_eq]
  exact lt_of_le_of_lt (hg x q a (by linarith) hl ha) (coeff_10000 hx hl hu)

def FiniteInput : Prop := G018AP.ReducedCheck (10^13) 1.745

theorem small_complete (hg : Explicit) (hf : FiniteInput) : SmallQ := by
  unfold SmallQ
  intro ψ q a x hl hu ha hx
  rcases le_total x ((10:ℝ)^13) with h|h
  · have hψ := (residue_reduction (10^13) (by decide) _).mpr hf
    exact (range_cast hψ hl hu ha (by linarith) (by exact_mod_cast h)).trans (root_small hx)
  · exact high_small hg q a x hl hu ha h

lemma small_blanket (hs : SmallQ) (q a : ℕ) (x : ℝ)
    (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) (hx : 8*10^9 ≤ x) :
    |G018AP.mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x) := by
  have hl' : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 < x := by linarith
  refine lt_of_le_of_lt (hs q a x hl hu ha (by linarith)) ?_
  rw [div_lt_div_iff₀ hl' (by positivity)]
  nlinarith [mul_pos hp hl']

def RemainingMedium : Prop :=
  ∀ q a : ℕ, ∀ x : ℝ, 106 ≤ q → q ≤ 10^4 → a.Coprime q →
    8*10^9 ≤ x → x < 10^13 →
      |G018AP.mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x)

theorem blanket_iff (hg : Explicit) (hf : FiniteInput) : Blanket ↔ RemainingMedium := by
  constructor
  · exact fun h q a x h1 h2 ha hl _ => h q a x (by omega) h2 ha hl
  · intro h
    unfold Blanket
    intro ψ q a x hq hu ha h0
    by_cases hq' : q ≤ 105
    · exact small_blanket (small_complete hg hf) q a x hq hq' ha h0
    rcases lt_or_ge x (10^13) with e|e
    · exact h q a x (by omega) hu ha h0 e
    · exact high_blanket hg q a x hq hu ha e

-- The finite certificate is isolated from the analytic input at infinity.
theorem two_targets (hgm : HalfPlane → Explicit) (hg : HalfPlane)
    (hf : FiniteInput) : G018AP.BMOR ∧ SmallQ ∧ (Blanket ↔ RemainingMedium) := by
  refine ⟨?_, small_complete (hgm hg) hf, blanket_iff (hgm hg) hf⟩
  have hw := (residue_reduction (10^13) (by decide) _).mpr hf
  unfold G018AP.BMOR
  intro ψ q a x hl hu ha hxl hxu _
  exact range_cast hw hl hu ha hxl (by exact_mod_cast hxu)

theorem two_sharp (hgm : HalfPlane → Explicit) (hg : HalfPlane)
    (hs : ReducedCheck (10^6) (Real.sqrt 7/2))
    (hblocks : ∀ q ∈ Finset.Icc 3 105,
       ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
       Window q a (10^6) (10^13) ((1322875:ℝ)/1000000)) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
      G018AP.BMOR ∧ SmallQ ∧ (Blanket ↔ RemainingMedium) := by
  have hop := G018AP.extended_sharp (by decide : 10^6 ≤ (10:ℕ)^13) hs hblocks
  refine ⟨hop,two_targets hgm hg ?_⟩
  apply (residue_reduction _ (by decide) _).mp
  exact relax hop.1 sq_const.le

theorem both_from_blocks (hgm : HalfPlane → Explicit) (hg : HalfPlane)
    (hi : ReducedCheck (10^6) (Real.sqrt 7/2))
    (hb : Blocks (10^13) 1.745) :
    G018AP.BMOR ∧ SmallQ ∧ (Blanket ↔ RemainingMedium) :=
  two_targets hgm hg
    (concatenate (by decide) (sharp_initial_gives_initial hi) hb)

end
end G018Tail

#print axioms G018AP.jumps_iff
#print axioms G018AP.bmor_iff
#print axioms G018AP.block_sound
#print axioms G018AP.checkpoint
#print axioms G018AP.atanh56
#print axioms G018AP.atanh44
#print axioms G018AP.lower_constant
#print axioms G018AP.extended_sharp
#print axioms G018Tail.two_sharp
#print axioms G018Tail.both_from_blocks
