import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
  A dyadic estimate for the B12 centered boundary correlation.
  This is an exceptional-set statement, with the inputs stated explicitly.
  It does not assert a pointwise bound. Source statements by @rtchou67,
  goldbach-proofs, commits 13de6120b06a and fd83726da7f1.
  See also B13BilateralVaughanReduction for the divisor-growth proof.
  Formalization assisted by OpenAI GPT-6 via Codex.
-/

namespace G018Rare
open Finset Filter MeasureTheory ArithmeticFunction G018Arc
open scoped Classical Interval
noncomputable section
variable {n q b a t i d s u X M : ℕ} {R x y ε η C : ℝ}

structure Control (X : ℕ) (R : ℝ) : Prop where
  big : 256 ≤ R
  xge : 2 ≤ X
  divs : ∀ m ≤ 2*X, (m.divisors.card:ℝ) ≤ R
  log : ∀ m ≤ 2*X, vonMangoldt m ≤ R
  harm : G018Arc.harmonic (2*X) ≤ R
  sep : 2*wide (2*X)*Q2 (2*X) < X

lemma Control.pos (h : Control X R) : 0 < R := by linarith only [h.big]
lemma Control.one (h : Control X R) : 1 ≤ R := by linarith only [h.big]
lemma Control.xp (h : Control X R) : 0 < X := by have := h.xge;omega

def band (X : ℕ) := Icc X (2*X)
lemma in_band (h : n ∈ band X) : X ≤ n ∧ n ≤ 2*X := mem_Icc.mp h
lemma in_pos (c : Control X R) (h : n ∈ band X) : 0 < n := c.xp.trans_le (in_band h).1
lemma xlo (c : Control X R) (h : n ∈ band X) : (1:ℝ) ≤ n :=
  Nat.one_le_cast.mpr (in_pos c h)

lemma U_mono (hle : n ≤ s) : U n ≤ U s :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by norm_num))
lemma A_mono (hle : n ≤ s) : A1 n ≤ A1 s :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by norm_num))
lemma Q_mono (hle : n ≤ s) : Q2 n ≤ Q2 s :=
  Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by norm_num))
lemma wide_mono (hle : n ≤ s) : wide n ≤ wide s :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Q_mono hle))
    (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) _)

lemma U_le_A (hn : 0 < n) : U n ≤ A1 n :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
lemma A_le_Q (hn : 0 < n) : A1 n ≤ Q2 n :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
lemma Q_le (hn : 0 < n) : Q2 n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (by norm_num))
lemma Qpos (hn : 0 < n) : 0 < Q2 n :=
  Nat.one_le_iff_ne_zero.mpr (by
    have he : 1 ≤ Q2 n := Nat.le_floor (by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num))
    omega)

lemma Q_le_wide (n : ℕ) : Q2 n ≤ wide n := by
  have hp : 1 ≤ Nat.log 2 (n+2) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num)
  exact (show Q2 n ≤ 256 * Q2 n by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hp _))

lemma w_bound (h : Control X R) (ha : a ≤ 2*X) (n : ℕ) :
    ‖(w n a:ℂ)‖ ≤ R := by
  rw [Complex.norm_real,Real.norm_eq_abs,w]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ a.divisors.filter (fun d => U n < d), (1:ℝ) :=
      sum_le_sum fun d _ => by
        unfold mob
        exact_mod_cast (show |moebius d| ≤ 1 from ArithmeticFunction.abs_moebius_le_one)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (h.divs a ha)

lemma raw_bound (hc : Control X R) (n lo hi : ℕ) (hx : i ≤ 2*X) :
    ‖(raw n lo hi vonMangoldt i:ℂ)‖ ≤ R^3 := by
  have hr := hc.pos
  let S := i.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < i/a)
  have hs : (S.card:ℝ) ≤ R := (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc.divs i hx)
  rw [raw,Complex.ofReal_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ S, R^2 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp (mem_filter.mp ha).1
      have ha' := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hx
      rw [Complex.ofReal_mul,norm_mul,Complex.norm_real (vonMangoldt _),
        Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,sq]
      exact mul_le_mul (w_bound hc ha' n) (hc.log _ ((Nat.div_le_self i _).trans hx))
        vonMangoldt_nonneg hr.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show R^3=R*R^2 by ring]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

def coeff (n : ℕ) (b : Bool) (i : ℕ) : ℂ :=
  if i ≤ n then if b then (vOne n i:ℂ) else (vTwo n i:ℂ) else 0

lemma coeff_small (hc : Control X R) (hn : n ∈ band X) (b : Bool) (i : ℕ) :
    ‖coeff n b i‖ ≤ R^3 := by
  have := hc.pos
  unfold coeff
  split
  next hi =>
    have hv := hi.trans (in_band hn).2
    split
    · exact raw_bound hc _ _ _ hv
    · exact raw_bound hc _ _ _ hv
  next => rw [norm_zero];positivity

def H (n : ℕ) := G018Arc.harmonic n
def index (R : ℝ) (n : ℕ) :=
  ⌊R^24 * (H n + H (U n) + H (A1 n) + H (Q2 n))⌋₊
def shift (M l h : ℕ) :=
  (Ioc l h).biUnion fun d => (Icc 1 M).filter fun i => d ∣ i

lemma mem_shift : i ∈ shift M n s ↔
    ∃ d, (n < d ∧ d ≤ s) ∧ (1 ≤ i ∧ i ≤ M) ∧ d ∣ i := by
  simp only [shift,mem_biUnion,mem_Ioc,mem_filter,mem_Icc]

lemma H_nonneg (n : ℕ) : 0 ≤ H n := by unfold H G018Arc.harmonic;exact sum_nonneg (fun _ _ => by positivity)
lemma H_mono (h : n ≤ s) : H n ≤ H s :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => by positivity)

lemma H_diff (h : n ≤ s) : H s - H n = ∑ d ∈ Ioc n s, (d:ℝ)⁻¹ := by
  have he : Icc 1 s = Icc 1 n ∪ Ioc n s := by
    ext d
    rw [mem_union,mem_Icc,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 n) (Ioc n s) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => ((mem_Ioc.mp h2).1.not_ge (mem_Icc.mp h1).2)
  unfold H G018Arc.harmonic
  rw [he,sum_union hd,add_sub_cancel_left]

lemma count_multiples (hd : 0 < d) (M : ℕ) :
    ((Icc 1 M).filter fun i => d ∣ i).card ≤ M/d := by
  have he : (Icc 1 (M/d)).card = M/d := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  rw [← he]
  apply card_le_card_of_injOn (fun a => a/d)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have h := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 h2) hd,Nat.div_le_div_right h.2⟩
  · intro i hi j hj hij
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (d*·) hij).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))

lemma shift_count (M : ℕ) (hn : n ≤ s) :
    ((shift M n s).card:ℝ) ≤ (M:ℝ)*(H s - H n) := by
  rw [H_diff hn,mul_sum]
  have hi : (shift M n s).card ≤ ∑ d ∈ Ioc n s, ((Icc 1 M).filter fun i => d ∣ i).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← div_eq_mul_inv]
  have h1 := (mem_Ioc.mp hj).1
  exact (Nat.cast_le.mpr (count_multiples (by omega : 0 < j) M)).trans Nat.cast_div_le

def unstable (M n s : ℕ) :=
  shift M n s ∪ shift M (U n) (U s) ∪ shift M (A1 n) (A1 s) ∪ shift M (Q2 n) (Q2 s)

def score (n : ℕ) := H n + H (U n) + H (A1 n) + H (Q2 n)

lemma score_nonneg (n : ℕ) : 0 ≤ score n :=
  add_nonneg (add_nonneg (add_nonneg (H_nonneg _) (H_nonneg _)) (H_nonneg _)) (H_nonneg _)

lemma unstable_count (hc : Control X R) (hle : n ≤ s) (he : index R n = index R s) :
    ((unstable (2*X) n s).card:ℝ) * R^24 ≤ 2*(X:ℝ) := by
  have hr := hc.pos
  have hn := U_mono hle
  have ha := A_mono hle
  have hq := Q_mono hle
  have hs : (unstable (2*X) n s).card ≤ (shift (2*X) n s).card +
      (shift (2*X) (U n) (U s)).card + (shift (2*X) (A1 n) (A1 s)).card +
      (shift (2*X) (Q2 n) (Q2 s)).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hv : ((unstable (2*X) n s).card:ℝ) ≤ ((2*X:ℕ):ℝ)*(score s - score n) := by
    have h : ((unstable (2*X) n s).card:ℝ) ≤
        (((shift (2*X) n s).card:ℝ) + (shift (2*X) (U n) (U s)).card +
        (shift (2*X) (A1 n) (A1 s)).card + (shift (2*X) (Q2 n) (Q2 s)).card) := by
      exact_mod_cast hs
    unfold score
    linarith only [h,shift_count (2*X) hle,shift_count (2*X) hn,shift_count (2*X) ha,shift_count (2*X) hq]
  have hidx : R^24*score s < (index R s:ℝ)+1 := Nat.lt_floor_add_one _
  rw [←he] at hidx
  have hj : (index R n:ℝ) ≤ R^24*score n := Nat.floor_le (mul_nonneg (by positivity) (score_nonneg _))
  have he' : (score s-score n)*R^24 ≤ 1 := by linarith only [hidx,hj]
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hr.le _)).trans ?_
  rw [mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) he'

lemma no_shift (hle : n ≤ s) (hi : 1 ≤ i ∧ i ≤ M) (hx : i ∉ shift M n s)
    (hd : d ∣ i) : n < d ↔ s < d := by
  constructor
  · intro h
    by_contra! hn
    exact hx (mem_shift.mpr ⟨d,⟨h,hn⟩,hi,hd⟩)
  · exact fun h => hle.trans_lt h

lemma w_eq (hle : n ≤ s) (hi : 1 ≤ i ∧ i ≤ M) (hx : i ∉ shift M (U n) (U s))
    (ha : a ∣ i) : w n a = w s a := by
  have he : (a.divisors.filter (fun d => U n < d)) =
      a.divisors.filter (fun d => U s < d) := by
    ext d
    rw [mem_filter,mem_filter]
    exact and_congr_right fun hd => no_shift (U_mono hle) hi hx
      (dvd_trans (Nat.mem_divisors.mp hd).1 ha)
  rw [w,w,he]

theorem raw_eq {l l' r r' : ℕ} (hle : n ≤ s) (hi : 1 ≤ i ∧ i ≤ M)
    (hx : i ∉ shift M (U n) (U s))
    (hl : l ≤ l') (hh : r ≤ r') (h₁ : i ∉ shift M l l') (h₂ : i ∉ shift M r r') :
    raw n l r vonMangoldt i = raw s l' r' vonMangoldt i := by
  unfold raw
  apply sum_congr
  · ext a
    rw [mem_filter,mem_filter]
    refine and_congr_right (fun ha => ?_)
    have had := (Nat.mem_divisors.mp ha).1
    have ht : i/a ∣ i := Nat.div_dvd_of_dvd had
    rw [no_shift hl hi h₁ had,show a ≤ r ↔ a ≤ r' by
      simpa only [not_lt] using not_congr (no_shift hh hi h₂ had),
      no_shift (U_mono hle) hi hx ht]
  · intro a ha
    rw [w_eq hle hi hx (Nat.mem_divisors.mp (mem_filter.mp ha).1).1]

lemma stable
    (hle : n ≤ s) (hi : i ≤ 2*X) (hx : i ∉ unstable (2*X) n s) (b : Bool) :
    coeff n b i = coeff s b i := by
  by_cases he : i=0
  · subst i
    simp [coeff,vOne,vTwo,raw]
  have h0 : 1 ≤ i ∧ i ≤ 2*X := ⟨by omega,hi⟩
  simp only [unstable, mem_union,not_or] at hx
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hx
  have hm : i ≤ n ↔ i ≤ s := by
    simpa only [not_lt] using not_congr (no_shift hle h0 h1 (dvd_refl i))
  have hv := raw_eq hle h0 h2 (U_mono hle) (A_mono hle) h2 h3
  have hw := raw_eq hle h0 h2 (A_mono hle) (Q_mono hle) h3 h4
  simp only [coeff,vOne,vTwo,hm,hv,hw]

def wave (n : ℕ) (b : Bool) (α : ℝ) := if b then left n α else right n α

lemma wave_expr (hn : n ∈ band X) (b : Bool) (α : ℝ) :
    wave n b α = trig (2*X+1) (coeff n b) α := by
  have hs : range (n+1) ⊆ range (2*X+1) := range_mono (Nat.succ_le_succ (in_band hn).2)
  have ht : (∑ j ∈ range (n+1), coeff n b j * E (j*α)) =
      trig (2*X+1) (coeff n b) α := by
    apply sum_subset hs
    intro x _ hx
    have hh : ¬ x ≤ n := by simp only [mem_range] at hx;omega
    simp [coeff,hh]
  rw [← ht]
  cases b <;> simp only [wave,left,right,P,poly,Bool.false_eq_true,ite_false,ite_true]
  · exact sum_congr rfl fun j hj => by simp [coeff,(Nat.le_of_lt_succ (mem_range.mp hj)),vTwo]
  · exact sum_congr rfl fun j hj => by simp [coeff,(Nat.le_of_lt_succ (mem_range.mp hj)),vOne]

open MeasureTheory
def en (f : ℝ → ℂ) (S : Set ℝ) := ∫ a in S, ‖f a‖^2
def circle : Set ℝ := Set.Ioc 0 1

lemma en_nn (f : ℝ → ℂ) (S : Set ℝ) : 0 ≤ en f S :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma wave_cont (n : ℕ) (b : Bool) : Continuous (wave n b) := by
  cases b
  · exact right_cont n
  · exact left_cont n

lemma power_wave (hc : Control X R) (hn : n ∈ band X) (b : Bool) :
    en (wave n b) circle ≤ (X:ℝ)*R^7 := by
  have hr := hc.pos
  have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hc.xp
  have hm : ((2*X+1:ℕ):ℝ) ≤ X*R := by
    push_cast
    have ht : (X:ℝ)*3 ≤ X*R := mul_le_mul_of_nonneg_left
      (by linarith only [hc.big]) (by positivity)
    linarith
  have he : wave n b = trig (2*X+1) (coeff n b) := funext (wave_expr hn b)
  rw [en,circle,← intervalIntegral.integral_of_le zero_le_one, he]
  have h₁ := trig_parseval (2*X+1) (coeff n b) 0
  rw [zero_add] at h₁
  rw [h₁]
  calc
    _ ≤ ∑ _i ∈ range (2*X+1), (R^3)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (coeff_small hc hn b i) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range]
      exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_of_eq (by ring))

lemma power_difference (hc : Control X R) (hn : n ∈ band X) (hs : s ∈ band X)
    (hle : n ≤ s) (he : index R n = index R s) (b : Bool) :
    en (fun α => wave n b α-wave s b α) circle * R^16 ≤ (X:ℝ) := by
  have hr := hc.pos
  let v := fun i => coeff n b i - coeff s b i
  have h : (fun α => wave n b α-wave s b α) = trig (2*X+1) v := by
    funext α
    rw [wave_expr hn,wave_expr hs,trig,trig,trig,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  have h1 := trig_parseval (2*X+1) v 0
  rw [zero_add] at h1
  rw [h,en,circle,← intervalIntegral.integral_of_le zero_le_one,h1]
  have hd : ∑ i ∈ range (2*X+1), ‖v i‖^2 ≤ ∑ _i ∈ unstable (2*X) n s, (2*R^3)^2 := by
    have heq : ∑ i ∈ range (2*X+1), ‖v i‖^2 =
        ∑ i ∈ (range (2*X+1)).filter fun i => i ∈ unstable (2*X) n s, ‖v i‖^2 := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hu
      have hne : i ∉ unstable (2*X) n s := fun hm => hu (mem_filter.mpr ⟨hi,hm⟩)
      unfold v
      rw [stable hle (Nat.le_of_lt_succ (mem_range.mp hi)) hne b,sub_self,norm_zero]
      norm_num
    rw [heq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ((range (2*X+1)).filter fun i => i ∈ unstable (2*X) n s) ⊆ unstable (2*X) n s from
        fun i hi => (mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)) ?_
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (coeff_small hc hn b i) (coeff_small hc hs b i)
  rw [sum_const,nsmul_eq_mul] at hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^2)
  calc
    _ ≤ R^2*(((unstable (2*X) n s).card:ℝ)*(2*R^3)^2*R^16) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
    _ = 4*(((unstable (2*X) n s).card:ℝ)*R^24) := by ring
    _ ≤ 4*(2*(X:ℝ)) :=
      mul_le_mul_of_nonneg_left (unstable_count hc hle he) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hc.big]) (by positivity)

lemma index_bound (hc : Control X R) (hn : n ∈ band X) :
    (index R n:ℝ) ≤ R^26 := by
  have hr := hc.pos
  have hp := in_pos hc hn
  have hm := (in_band hn).2
  have hq := (Q_le hp).trans hm
  have ha := (A_le_Q hp).trans hq
  have hu := (U_le_A hp).trans ha
  have hb : score n ≤ 4*R := by
    have hd : H (2*X) ≤ R := hc.harm
    unfold score
    linarith only [H_mono hm,H_mono hu,H_mono ha,H_mono hq,hd]
  refine (Nat.floor_le (mul_nonneg (pow_nonneg hr.le 24) (score_nonneg n))).trans ?_
  have hh : 4 ≤ R := by linarith only [hc.big]
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hh hr.le))
    (by positivity : 0 ≤ R^24)).trans (le_of_eq (by ring))

def sep (u : ℕ) := (Q2 u:ℝ) / u
lemma sep_pos (hu : 0 < u) : 0 < sep u := by
  have := Qpos hu
  unfold sep
  positivity

lemma sep_one (hc : Control X R) (hu : u ∈ band X) : sep u < 1 := by
  have hp := in_pos hc hu
  have hn := (in_band hu).1
  have hl := (in_band hu).2
  have hQ := Qpos hp
  have ht := (Q_le_wide u).trans (wide_mono hl)
  have hs := hc.sep
  have hb := Nat.le_mul_of_pos_right (2*wide (2*X)) (Qpos (n:=2*X) (by have := hc.xp;omega))
  rw [sep,div_lt_one (by positivity)]
  exact_mod_cast (show Q2 u < u by omega)

lemma coprime_fraction (hd : 0 < d) (hl : a ≤ d) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ d ∧ b ≤ q ∧ b.Coprime q ∧
      (b:ℝ)/q=(a:ℝ)/d := by
  let g := a.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hd
  have he : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg
  refine ⟨d/g,a/g,hq,Nat.div_le_self _ _, Nat.div_le_div_right hl,
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  have hv : (a/g)*(d:ℕ) = a*(d/g) := by
    calc
      _ = (a/g)*(g*(d/g)) := congrArg (fun i => (a/g)*i) hf.symm
      _ = g*(a/g)*(d/g) := by ring
      _ = _ := by rw [he]
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hv)

lemma sep_mul (hc : Control X R) (hu : u ∈ band X) (hx : x ∈ circle)
    (hout : x ∉ region u) (hd : 0 < d) (hQ : d ≤ Q2 u) (a : ℤ) :
    sep u < |(d:ℝ)*x - a| := by
  have hup := in_pos hc hu
  have hh := sep_one hc hu
  obtain ⟨hx₁,hx₂⟩ := hx
  by_contra! h
  have hv := abs_le.mp h
  have hpos : 0 ≤ (d:ℝ)*x := mul_nonneg (by positivity) hx₁.le
  have hmax : (d:ℝ)*x ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg _) hx₂
  have h₁ : -1 < (a:ℝ) := by linarith
  have h₂ : (a:ℝ) < (d:ℝ)+1 := by linarith
  have hlo : 0 ≤ a := by
    have : (-1:ℤ) < a := by exact_mod_cast h₁
    omega
  have hhi : a.toNat ≤ d := by
    have : a < (d:ℤ)+1 := by exact_mod_cast h₂
    omega
  obtain ⟨q,b,hq,hqd,hb,hc',he⟩ := coprime_fraction hd hhi
  apply hout
  refine ⟨q,b,hq,hqd.trans hQ,hb,hc',?_⟩
  rw [he,show (a.toNat:ℝ) = a by exact_mod_cast Int.toNat_of_nonneg hlo,width]
  calc
    _ = |(d:ℝ)*x-a|/(d:ℝ) := by
      rw [←abs_of_pos (show (0:ℝ)<d by positivity),← abs_div]
      simp only [abs_of_pos (by positivity : (0:ℝ)<d)]
      congr 1
      field_simp
    _ ≤ sep u/d := div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
    _ ≤ _ := by
      have hm := Q_le_wide u
      rw [sep,show (Q2 u:ℝ)/u/d = (Q2 u:ℝ)/(d*u) by ring]
      gcongr

lemma signed_sep (hc : Control X R) (hu : u ∈ band X) (hx : x ∈ circle)
    (hout : x ∉ region u) (ha : a ≤ Q2 u) (hb : b ≤ Q2 u) (hne : a ≠ b) (k : ℤ) :
    sep u < |((a:ℝ)-b)*x - k| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hs := sep_mul hc hu hx hout (show 0 < b-a by omega) (by omega) (-k)
    rw [Nat.cast_sub h.le,Int.cast_neg] at hs
    rwa [← abs_neg,show -(((a:ℝ)-b)*x-k) = ((b:ℝ)-a)*x- -k by ring]
  · have hs := sep_mul hc hu hx hout (show 0 < a-b by omega) (by omega) k
    rwa [Nat.cast_sub h.le] at hs

def location (x : ℝ) (a b : ℕ) := Int.fract (((a:ℝ)-b)*x)
def edgeDist (e : Bool) (y : ℝ) := if e then y else 1-y
def tile (u : ℕ) (z : ℝ) := ⌊z / sep u⌋₊

theorem loc_spacing (hc : Control X R) (hu : u ∈ band X) (hx : x ∈ circle)
    (hout : x ∉ region u) (ha : a ≤ Q2 u) (hb : b ≤ Q2 u) (hne : a ≠ b) (e : Bool) :
    sep u < edgeDist e (location x a b) ∧ edgeDist e (location x a b) ≤ 1 := by
  let z := ((a:ℝ)-b)*x
  have h1 := Int.fract_nonneg z
  have h2 := Int.fract_lt_one z
  have ht : location x a b = z - (⌊z⌋:ℝ) := rfl
  cases e
  · have he := signed_sep hc hu hx hout ha hb hne (⌊z⌋+1)
    rw [Int.cast_add, Int.cast_one,show ((a:ℝ)-b)*x - ((⌊z⌋:ℝ)+1) = Int.fract z-1 by
      change z-_=_
      rw [Int.fract]
      ring,abs_of_neg (by linarith only [h2] : Int.fract z-1<0)] at he
    change sep u < 1-Int.fract z ∧ 1-Int.fract z ≤ 1
    constructor <;> linarith only [he,h1]
  · have he := signed_sep hc hu hx hout ha hb hne ⌊z⌋
    rw [← ht, abs_of_nonneg (show 0 ≤ location x a b from h1)] at he
    exact ⟨he,h2.le⟩

lemma tile_pos (hu : 0 < u) (hy : sep u ≤ y) (h1 : y ≤ 1) :
    tile u y ∈ Icc 1 u := by
  have hp := sep_pos hu
  rw [mem_Icc]
  constructor
  · exact Nat.le_floor (by rw [Nat.cast_one,one_le_div hp];exact hy)
  · apply Nat.floor_le_of_le
    rw [div_le_iff₀ hp,sep,mul_div_cancel₀ _ (by positivity : (u:ℝ) ≠ 0)]
    exact h1.trans (Nat.one_le_cast.mpr (Qpos hu))

lemma tile_gap (hu : 0 < u) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : tile u x = tile u y) :
    |x-y| < sep u := by
  have hp := sep_pos hu
  have h₁ : (tile u x:ℝ) ≤ x/sep u := Nat.floor_le (by positivity)
  have h₂ : x/sep u < (tile u x:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (tile u y:ℝ) ≤ y/sep u := Nat.floor_le (by positivity)
  have h₄ : y/sep u < (tile u y:ℝ)+1 := Nat.lt_floor_add_one _
  rw [he] at h₁ h₂
  rw [← div_lt_one hp,← abs_of_pos hp,← abs_div,sub_div,abs_lt]
  constructor <;> linarith

lemma loc_inj (hc : Control X R) (hu : u ∈ band X) (hx : x ∈ circle)
    (hout : x ∉ region u) (a : ℕ) (e : Bool) {b c : ℕ} (hb : b ≤ Q2 u)
    (hc' : c ≤ Q2 u)
    (he : tile u (edgeDist e (location x a b)) = tile u (edgeDist e (location x a c))) :
    b=c := by
  have hh (d : ℕ) : 0 ≤ edgeDist e (location x a d) := by
    cases e
    · exact sub_nonneg.mpr (Int.fract_lt_one _).le
    · exact Int.fract_nonneg _
  have hd := tile_gap (in_pos hc hu) (hh b) (hh c) he
  have hlt : |location x a b-location x a c| < sep u := by
    cases e
    · change |1-location x a b-(1-location x a c)| < sep u at hd
      rw [show 1-location x a b-(1-location x a c) = -(location x a b-location x a c) by ring,
        abs_neg] at hd
      exact hd
    · exact hd
  by_contra hbc
  let k := ⌊((a:ℝ)-b)*x⌋ - ⌊((a:ℝ)-c)*x⌋
  have hsep := signed_sep hc hu hx hout hc' hb (Ne.symm hbc) k
  have eq : ((c:ℝ)-b)*x-k = location x a b-location x a c := by
    unfold k location
    rw [Int.cast_sub,Int.fract,Int.fract]
    ring
  exact hlt.not_ge (eq ▸ hsep.le)

/- Norm of a finite geometric progression. Related to the geometric
   character estimates of goldbach-proofs PRs 2468, 2489 and the
   B13BilateralVaughanReduction formalization, Apache-2.0. -/
lemma E_floor (z : ℝ) : E (Int.fract z) = E z := by
  have hi : E (⌊z⌋:ℝ) = 1 := by
    rw [E,Complex.exp_eq_one_iff]
    refine ⟨⌊z⌋,?_⟩
    push_cast
    ring
  calc
    _ = E ((⌊z⌋:ℝ)+Int.fract z) := by rw [E_add,hi,one_mul]
    _ = _ := by rw [Int.floor_add_fract]

lemma chord (z : ℝ) : ‖E z-1‖ = 2 * |Real.sin (Real.pi*z)| := by
  rw [E,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*z/2 = Real.pi*z by ring,Real.norm_eq_abs,abs_mul]
  norm_num

lemma sine_lower (hz : 0 < x) (hx : x < 1) :
    2*min x (1-x) ≤ |Real.sin (Real.pi*x)| := by
  refine le_trans ?_ (le_abs_self _)
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
    have h' := Real.le_sin_mul (x:=2*x) (by linarith) (by linarith)
    rwa [show Real.pi/2*(2*x) = Real.pi*x by ring] at h'
  · rw [min_eq_right h]
    have h' := Real.le_sin_mul (x:=2*(1-x)) (by linarith) (by linarith)
    rwa [show Real.pi/2*(2*(1-x))=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at h'

lemma phase_nat_mul (j : ℕ) (z : ℝ) : E (j*z) = (E z)^j := by
  unfold E
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma geom_gap (z : ℝ) (l r : ℕ) (hp : 0 < Int.fract z) :
    ‖∑ i ∈ Ioc l r, E ((i:ℝ)*z)‖ ≤ (Int.fract z)⁻¹ + (1-Int.fract z)⁻¹ := by
  have hm := Int.fract_lt_one z
  have hi : 0 < 1-Int.fract z := by linarith
  have hlt := lt_min hp hi
  have hc : 2*min (Int.fract z) (1-Int.fract z) ≤ ‖E z-1‖ := by
    rw [← E_floor z,chord]
    linarith only [sine_lower hp hm,abs_nonneg (Real.sin (Real.pi*Int.fract z))]
  have hno : E z ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hc
    linarith
  have he : ∑ i ∈ Ioc l r, E ((i:ℝ)*z) =
      (E z)^(l+1) * ∑ j ∈ range (r-l), (E z)^j := by
    rw [show Ioc l r=Ico (l+1) (r+1) by ext i;rw [mem_Ioc,mem_Ico];omega,
      sum_Ico_eq_sum_range,Nat.add_sub_add_right,mul_sum]
    exact sum_congr rfl fun i _ => by rw [phase_nat_mul,pow_add]
  rw [he,norm_mul,norm_pow,E_norm,one_pow,one_mul,geom_sum_eq hno,norm_div]
  calc
    _ ≤ 2/(2*min (Int.fract z) (1-Int.fract z)) := by
      refine div_le_div₀ (by norm_num) ?_ (by positivity) hc
      exact (norm_sub_le _ _).trans (by simp [norm_pow,E_norm];norm_num)
    _ = (min (Int.fract z) (1-Int.fract z))⁻¹ := by field_simp
    _ ≤ _ := by
      rcases le_total (Int.fract z) (1-Int.fract z) with hv|hv
      · rw [min_eq_left hv];exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hv];exact le_add_of_nonneg_left (by positivity)

lemma sum_inv_locations (hc : Control X R) (hu : u ∈ band X)
    (hx : x ∈ circle) (hout : x ∉ region u) (ha : a ≤ Q2 u)
    {S : Finset ℕ} (hv : ∀ b ∈ S, b ≤ Q2 u ∧ a ≠ b) (e : Bool) :
    ∑ b ∈ S, (edgeDist e (location x a b))⁻¹ ≤
      ((u:ℝ)/Q2 u)*R := by
  let f := fun b => edgeDist e (location x a b)
  let tag := fun b => tile u (f b)
  have hm := in_pos hc hu
  have hq := Qpos hm
  have hp := sep_pos hm
  have h₁ (b : ℕ) (hb : b ∈ S) : sep u < f b ∧ f b ≤ 1 :=
    loc_spacing hc hu hx hout ha (hv b hb).1 (hv b hb).2 e
  have hh (b : ℕ) (hb : b ∈ S) : tag b ∈ Icc 1 u :=
    tile_pos hm (h₁ b hb).1.le (h₁ b hb).2
  have hs : S.image tag ⊆ Icc 1 (2*X) := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact Icc_subset_Icc le_rfl (in_band hu).2 (hh b hb)
  have hinj : Set.InjOn tag ↑S :=
    fun b hb c hc' h => loc_inj hc hu hx hout a e (hv b hb).1 (hv c hc').1 h
  calc
    _ ≤ ∑ b ∈ S, ((u:ℝ)/Q2 u)*(tag b : ℝ)⁻¹ := by
      refine sum_le_sum fun b hb => ?_
      have hb1 : 0 < tag b := (mem_Icc.mp (hh b hb)).1
      have hfp := hp.trans (h₁ b hb).1
      have hl : (tag b:ℝ) * sep u ≤ f b :=
        (le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ f b / sep u by positivity))
      have he : ((u:ℝ)/Q2 u)*(tag b : ℝ)⁻¹ = ((tag b:ℝ)*sep u)⁻¹ := by
        rw [mul_inv_rev,sep,inv_div]
      rw [he]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hl
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sum_image (f:=fun j : ℕ => (j:ℝ)⁻¹) hinj]
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hc.harm

def chain (s a b : ℕ) (x : ℝ) :=
  ∑ i ∈ Ioc (U s) (min (s/a) (s/b)), E ((i:ℝ)*(((a:ℝ)-b)*x))

lemma row_estimate (hc : Control X R) (hu : u ∈ band X)
    (hx : x ∈ circle) (hout : x ∉ region u) (hsu : s ≤ u) (ha : a ≤ Q2 u) :
    ∑ b ∈ (Ioc (A1 s) (Q2 s)).erase a, ‖chain s a b x‖ ≤
      2*((u:ℝ)/Q2 u)*R := by
  let S := (Ioc (A1 s) (Q2 s)).erase a
  have hv (b : ℕ) (hb : b ∈ S) : b ≤ Q2 u ∧ a ≠ b := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hb
    exact ⟨(mem_Ioc.mp hm).2.trans (Q_mono hsu), Ne.symm hne⟩
  calc
    _ ≤ ∑ b ∈ S,
        ((edgeDist true (location x a b))⁻¹+(edgeDist false (location x a b))⁻¹) := by
      apply sum_le_sum
      intro b hb
      have h1 := (loc_spacing hc hu hx hout ha (hv b hb).1 (hv b hb).2 true).1
      exact geom_gap _ _ _ ((sep_pos (in_pos hc hu)).trans h1)
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul,add_mul]
      exact add_le_add (sum_inv_locations hc hu hx hout ha hv true)
        (sum_inv_locations hc hu hx hout ha hv false)

def short (s : ℕ) := Ioc (A1 s) (Q2 s)
def long (s : ℕ) := Ioc (U s) (s/(A1 s+1))
def place (s a i : ℕ) (x : ℝ) : ℂ :=
  if i ≤ s/a then E (((a*i:ℕ):ℝ)*x) else 0
def block (s i : ℕ) (x : ℝ) :=
  ∑ a ∈ short s, (w s a:ℂ)*place s a i x

lemma long_le {a s : ℕ} (ha : a ∈ short s) :
    s/a ≤ s/(A1 s+1) :=
  Nat.div_le_div_left (mem_Ioc.mp ha).1 (by omega)

lemma decompose (s : ℕ) (x : ℝ) :
    right s x = ∑ i ∈ long s, (vonMangoldt i:ℂ)*block s i x := by
  unfold right P poly block
  rw [split_sum]
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s:=long s)]
  refine sum_congr rfl fun a ha => ?_
  have he : (long s).filter (fun i => i ≤ s/a) = Ioc (U s) (s/a) := by
    have hl := long_le ha
    ext i
    rw [mem_filter,long,mem_Ioc,mem_Ioc]
    omega
  simp only [place,mul_ite,mul_zero]
  rw [← sum_filter,he]
  exact sum_congr rfl fun _ _ => by ring

lemma place_inner (s : ℕ) (x : ℝ) {a b : ℕ} (ha : a ∈ short s) (hb : b ∈ short s) :
    ∑ i ∈ long s, star (place s b i x) * place s a i x = chain s a b x := by
  have he : (long s).filter (fun i => i ≤ min (s/a) (s/b)) =
      Ioc (U s) (min (s/a) (s/b)) := by
    have hl := long_le ha
    have hu := long_le hb
    ext i
    rw [mem_filter,long,mem_Ioc,mem_Ioc]
    omega
  rw [chain,←he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ s/a
  · by_cases h' : i ≤ s/b
    · rw [place,place,ite_eq_left h',ite_eq_left h,ite_eq_left (le_min h h'),E_conj,← E_add]
      congr 1
      push_cast
      ring
    · simp [place,h',h]
  · simp [place,h]

lemma block_sq (s : ℕ) (x : ℝ) :
    (↑(∑ i ∈ long s, ‖block s i x‖^2 : ℝ):ℂ) =
    ∑ a ∈ short s, ∑ b ∈ short s,
      (star (w s b:ℂ)*(w s a:ℂ))*chain s a b x := by
  rw [Complex.ofReal_sum]
  simp only [block, square_sum]
  rw [sum_comm,sum_comm (s:=short s) (t:=short s)]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum,place_inner s x ha hb]

lemma chain_diag (s a : ℕ) (x : ℝ) : ‖chain s a a x‖ ≤ (s:ℝ)/a := by
  refine (norm_sum_le _ _).trans ?_
  simp only [min_self,E_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le

lemma short_size (hsu : s ≤ u) : (short s).card ≤ Q2 u :=
  (rows_range s).trans (Q_mono hsu)

lemma short_live (_hs : s ∈ band X) (hu : u ∈ band X) (hsu : s ≤ u)
    (c : Control X R) (ha : a ∈ short s) :
    a ∈ Icc 1 (2*X) ∧ a ≤ Q2 u := by
  have hh := mem_Ioc.mp ha
  have hx := (Q_le (in_pos c hu)).trans (in_band hu).2
  have hq := hh.2.trans (Q_mono hsu)
  exact ⟨mem_Icc.mpr ⟨by omega,hq.trans hx⟩,hq⟩

lemma chain_total (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X)
    (hx : x ∈ circle) (hout : x ∉ region u) (hsu : s ≤ u) :
    ∑ a ∈ short s, ∑ b ∈ short s, ‖chain s a b x‖ ≤ 6*X*R := by
  have hr := c.pos
  have hi := in_pos c hu
  have hq := Qpos hi
  have hl : ∑ a ∈ short s, (s:ℝ)/a ≤ 2*X*R := by
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum]
    have hsub : short s ⊆ Icc 1 (2*X) := fun _ ha => (short_live hs hu hsu c ha).1
    have hc : ∑ a ∈ short s, (a:ℝ)⁻¹ ≤ R :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans c.harm
    exact mul_le_mul (by exact_mod_cast (in_band hs).2) hc (by positivity) (by positivity)
  have hb : ∑ _a ∈ short s, 2*((u:ℝ)/Q2 u)*R ≤ 4*X*R := by
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (Q2 u:ℝ)*(2*((u:ℝ)/Q2 u)*R) := by gcongr; exact short_size hsu
      _ = 2*u*R := by field_simp
      _ ≤ _ := by
        have hh : (u:ℝ) ≤ 2*X := by exact_mod_cast (in_band hu).2
        exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  calc
    _ ≤ ∑ a ∈ short s, ((s:ℝ)/a + 2*((u:ℝ)/Q2 u)*R) := by
      refine sum_le_sum fun a ha => ?_
      rw [← add_sum_erase _ _ ha]
      exact add_le_add (chain_diag s a x)
        (row_estimate c hu hx hout hsu (short_live hs hu hsu c ha).2)
    _ ≤ _ := by rw [sum_add_distrib];linarith only [hl,hb]

lemma block_energy (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X)
    (hx : x ∈ circle) (hout : x ∉ region u) (hsu : s ≤ u) :
    ∑ i ∈ long s, ‖block s i x‖^2 ≤ 6*X*R^3 := by
  have hr := c.pos
  have hv (a : ℕ) (ha : a ∈ short s) : ‖(w s a:ℂ)‖ ≤ R :=
    w_bound c (mem_Icc.mp (short_live hs hu hsu c ha).1).2 s
  have he := congrArg (fun z : ℂ => ‖z‖) (block_sq s x)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ short s, ∑ b ∈ short s, R^2 * ‖chain s a b x‖ := by
      refine sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      rw [norm_mul,norm_mul,norm_star,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hv b hb) (hv a ha) (norm_nonneg _) hr.le)
        (norm_nonneg _)
    _ ≤ _ := by
      simp only [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (chain_total c hs hu hx hout hsu) (sq_nonneg R)).trans
        (le_of_eq (by ring))

lemma long_size (c : Control X R) (hs : s ∈ band X) :
    ((long s).card:ℝ) ≤ 2*(X:ℝ)^(3/4:ℝ) := by
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr c.xp
  have ha : (X:ℝ)^(1/4:ℝ) ≤ ((A1 s+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Real.rpow_le_rpow hx.le (Nat.cast_le.mpr (in_band hs).1)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans (Nat.lt_floor_add_one _).le
  have hy := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.succ_pos (A1 s))
  rw [long,Nat.card_Ioc]
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.cast_div_le.trans ?_)
  rw [div_le_iff₀ hy]
  have he : (s:ℝ) ≤ 2*X := by exact_mod_cast (in_band hs).2
  calc
    _ ≤ (2:ℝ)*X := he
    _ = 2*(X:ℝ)^(3/4:ℝ)*(X:ℝ)^(1/4:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem deep_sq (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X)
    (hx : x ∈ circle) (hout : x ∉ region u) (hsu : s ≤ u) :
    ‖right s x‖^2 ≤ (X:ℝ) * (X:ℝ)^(3/4:ℝ) * R^6 := by
  have hr := c.pos
  have hl : ∑ i ∈ long s, ‖(vonMangoldt i:ℂ)‖^2 ≤ (2*(X:ℝ)^(3/4:ℝ))*R^2 := by
    calc
      _ ≤ ∑ _i ∈ long s, R^2 := by
        refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact c.log _ ((mem_Ioc.mp hi).2.trans
          ((Nat.div_le_self _ _).trans (in_band hs).2))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (long_size c hs) (sq_nonneg _)
  rw [decompose]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun i => ‖(vonMangoldt i:ℂ)‖) (fun i => ‖block s i x‖)).trans ?_
  refine (mul_le_mul hl (block_energy c hs hu hx hout hsu)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  have h12 : 12 ≤ R := by linarith only [c.big]
  calc
    _ = (X:ℝ) * (X:ℝ)^(3/4:ℝ) * R^5 * 12 := by ring
    _ ≤ (X:ℝ) * (X:ℝ)^(3/4:ℝ) * R^5 * R := by gcongr
    _ = _ := by ring

def arcSet (D : ℕ) (y : ℝ) :=
  circle ∩ {x : ℝ | ∃ q a : ℕ, (1 ≤ q ∧ q ≤ D) ∧
    a ≤ q ∧ a.Coprime q ∧ |x-(a:ℝ)/q| ≤ y/q}

def limitA (X n : ℕ) := arcSet (Q2 n) ((wide (2*X):ℝ)/X)
def limitB (X n : ℕ) := arcSet (Q2 (2*X)) ((wide n:ℝ)/n)
def deep (n : ℕ) := circle \ region n

lemma arcSet_meas (D : ℕ) (y : ℝ) : MeasurableSet (arcSet D y) := by
  let J (q a : ℕ) := {x : ℝ | |x - (a:ℝ)/q| ≤ y/q}
  have hJ (q a : ℕ) : MeasurableSet (J q a) :=
    measurableSet_le (by fun_prop) measurable_const
  have he : arcSet D y = circle ∩
      ⋃ q ∈ Icc 1 D, ⋃ a ∈ primitive q, J q a := by
    ext x
    simp only [arcSet,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,J,primitive,
      mem_filter,mem_Icc,exists_prop]
    constructor
    · rintro ⟨hx,q,a,hq,ha,hc,hh⟩
      exact ⟨hx,q,hq,a,⟨⟨Nat.zero_le _,ha⟩,hc⟩,hh⟩
    · rintro ⟨hx,q,hq,a,⟨⟨_,ha⟩,hc⟩,hh⟩
      exact ⟨hx,q,a,hq,ha,hc,hh⟩
  rw [he]
  exact measurableSet_Ioc.inter (Finset.measurableSet_biUnion _ (fun q _ =>
    Finset.measurableSet_biUnion _ (fun a _ => hJ q a)))

lemma arc_mono {D F : ℕ} {z : ℝ} (hD : D ≤ F) (hy : y ≤ z) : arcSet D y ⊆ arcSet F z := by
  rintro x ⟨hx,q,a,⟨hq,hq'⟩,ha,hc,hh⟩
  exact ⟨hx,q,a,⟨hq,hq'.trans hD⟩,ha,hc,hh.trans (div_le_div_of_nonneg_right hy (by positivity))⟩

lemma compareA (X t u : ℕ) : limitA X t ⊆ limitA X u ∨ limitA X u ⊆ limitA X t :=
  (le_total (Q2 t) (Q2 u)).imp (fun h => arc_mono h le_rfl) (fun h => arc_mono h le_rfl)

lemma compareB (X t u : ℕ) : limitB X t ⊆ limitB X u ∨ limitB X u ⊆ limitB X t :=
  (le_total ((wide t:ℝ)/t) ((wide u:ℝ)/u)).imp
    (fun h => arc_mono le_rfl h) (fun h => arc_mono le_rfl h)

lemma threshold_le (c : Control X R) (hn : n ∈ band X) :
    (wide n:ℝ)/n ≤ (wide (2*X):ℝ)/X := by
  have := c.xp
  have h₁ := wide_mono (in_band hn).2
  have h₂ := (in_band hn).1
  gcongr

lemma to_set (n : ℕ) :
    circle ∩ region n = arcSet (Q2 n) ((wide n:ℝ)/n) := by
  ext x
  constructor
  · rintro ⟨hx,q,a,hq,hu,ha,hc,hh⟩
    refine ⟨hx,q,a,⟨hq,hu⟩,ha,hc,?_⟩
    rw [show (wide n:ℝ)/n/q = width n q by unfold width;ring]
    exact hh
  · rintro ⟨hx,q,a,⟨hq,hu⟩,ha,hc,hh⟩
    refine ⟨hx,q,a,hq,hu,ha,hc,?_⟩
    rw [show width n q=(wide n:ℝ)/n/q by unfold width;ring]
    exact hh

lemma same_center (c : Control X R) (hq : 0 < q) (hd : 0 < d)
    (hu : q ≤ Q2 (2*X)) (hv : d ≤ Q2 (2*X))
    (h : |x-(a:ℝ)/q| ≤ (wide (2*X):ℝ)/X/q)
    (h' : |x-(b:ℝ)/d| ≤ (wide (2*X):ℝ)/X/d) :
    (a:ℝ)/q = (b:ℝ)/d := by
  have hp := c.xp
  have ht : (wide (2*X):ℝ)*d+(wide (2*X):ℝ)*q < X := by
    have h₁ := Nat.mul_le_mul_left (wide (2*X)) hu
    have h₂ := Nat.mul_le_mul_left (wide (2*X)) hv
    have hs := c.sep
    rw [mul_assoc] at hs
    exact_mod_cast (show wide (2*X)*d+wide (2*X)*q < X by omega)
  have hv' := (abs_sub_le ((a:ℝ)/q) x ((b:ℝ)/d)).trans (add_le_add ((abs_sub_comm _ _).trans_le h) h')
  have hm : |(a:ℝ)/q-b/d| *((q:ℝ)*d) < 1 := by
    refine (mul_le_mul_of_nonneg_right hv' (by positivity : (0:ℝ) ≤ q*d)).trans_lt ?_
    field_simp
    linarith only [ht]
  rw [← abs_of_nonneg (show 0 ≤ (q:ℝ)*d by positivity), ← abs_mul,
    show ((a:ℝ)/q - b/d)*(q*d) = a*d-b*q by field_simp,abs_lt] at hm
  have h₁ : (a:ℝ)*d < b*q+1 := by linarith only [hm.2]
  have h₂ : (b:ℝ)*q < a*d+1 := by linarith only [hm.1]
  have hmul : a*d = b*q := by
    have ht₁ : a*d < b*q+1 := by exact_mod_cast h₁
    have ht₂ : b*q < a*d+1 := by exact_mod_cast h₂
    omega
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hmul)

lemma wide_eq (c : Control X R) (hn : n ∈ band X) :
    circle ∩ region n = limitA X n ∩ limitB X n := by
  have hh := threshold_le c hn
  have hm := Q_mono (in_band hn).2
  rw [to_set]
  refine Set.Subset.antisymm (Set.subset_inter (arc_mono le_rfl hh) (arc_mono hm le_rfl)) ?_
  rintro x ⟨⟨hx,q,a,hq,ha,h₁,ht⟩,⟨_,d,b,hd,hb,h₂,hw⟩⟩
  by_cases he : d ≤ Q2 n
  · exact ⟨hx,d,b,⟨hd.1,he⟩,hb,h₂,hw⟩
  have hs := same_center c hq.1 hd.1 (hq.2.trans hm) hd.2 ht
    (hw.trans (div_le_div_of_nonneg_right hh (by positivity)))
  refine ⟨hx,q,a,hq,ha,h₁,?_⟩
  rw [hs]
  have hqp : 0 < q := hq.1
  exact hw.trans (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < q)
    (Nat.cast_le.mpr (show q ≤ d by omega)))

variable {f g : ℝ → ℂ} {S T : Set ℝ}

lemma int_on {Y : Type} [NormedAddCommGroup Y] {f : ℝ → Y}
    (hf : Continuous f) (hs : S ⊆ circle) : IntegrableOn f S volume :=
  hf.integrableOn_Icc.mono_set (hs.trans Set.Ioc_subset_Icc_self)

lemma en_mono (hf : Continuous f) (ht : T ⊆ circle) (h : S ⊆ T) :
    en f S ≤ en f T := by
  exact setIntegral_mono_set (int_on (hf.norm.pow 2) ht)
    (Filter.Eventually.of_forall (fun x => sq_nonneg _)) (Filter.Eventually.of_forall h)

lemma en_union (hf : Continuous f) (hs : S ⊆ circle) (ht : T ⊆ circle)
    (ht' : MeasurableSet T) :
    en f (S ∪ T) ≤ en f S + en f T := by
  have he : S ∪ T = (S \ T) ∪ T := by ext x;simp
  have hd : Disjoint (S \ T) T := Set.disjoint_left.mpr fun _ h => h.2
  rw [he]
  refine (show en f (S \ T ∪ T) = en f (S \ T) + en f T from ?_).trans_le
    (add_le_add (en_mono hf hs Set.sdiff_subset) le_rfl)
  exact setIntegral_union hd ht' (int_on (hf.norm.pow 2) (Set.sdiff_subset.trans hs))
    (int_on (hf.norm.pow 2) ht)

lemma en_zero (f : ℝ → ℂ) : en f ∅ = 0 := by simp [en]
lemma deep_meas (n : ℕ) : MeasurableSet (deep n) := measurableSet_Ioc.diff (meas_region _)
lemma deep_sub (n : ℕ) : deep n ⊆ circle := Set.sdiff_subset
lemma subA (X n : ℕ) : limitA X n ⊆ circle := Set.inter_subset_left
lemma subB (X n : ℕ) : limitB X n ⊆ circle := Set.inter_subset_left

def mark (R : ℝ) (X : ℕ) (f : ℝ → ℂ) (S : Set ℝ) : ℕ :=
  ⌊en f S * R^16 / X⌋₊

lemma mark_bound (c : Control X R) (hs : s ∈ band X) (ht : T ⊆ circle) :
    (mark R X (left s) T : ℝ) ≤ R^23 := by
  have hx := c.xp
  have hr := c.pos
  have h₁ := en_nn (left s) T
  have he : en (left s) T ≤ (X:ℝ)*R^7 :=
    (en_mono (left_cont s) Set.Subset.rfl ht).trans (power_wave c hs true)
  refine (Nat.floor_le (by positivity : 0 ≤ en (left s) T * R^16 / X)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hr.le 16)).trans (le_of_eq (by ring))

lemma cost_diff (c : Control X R) (hf : Continuous f)
    (hST : S ⊆ T ∨ T ⊆ S) (hs : S ⊆ circle) (ht : MeasurableSet T)
    (he : mark R X f S = mark R X f T) :
    en f (S \ T) * R^16 ≤ X := by
  have hx := c.xp
  have hr := c.pos
  rcases hST with h|h
  · rw [Set.sdiff_eq_empty.mpr h,en_zero,zero_mul]
    positivity
  have hp := en_nn f T
  have h₁ : en f S * R^16 / X < (mark R X f S:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (mark R X f T:ℝ) ≤ en f T * R^16 / X :=
    Nat.floor_le (by positivity)
  rw [he] at h₁
  have hdiff : en f (S \ T) = en f S - en f T :=
    setIntegral_sdiff ht (int_on (hf.norm.pow 2) hs) h
  rw [hdiff,← div_le_one (by positivity : (0:ℝ)<X),sub_mul,sub_div]
  linarith only [h₁,h₂]

def code (R : ℝ) (X s n : ℕ) : ℕ × ℕ :=
  (mark R X (left s) (limitA X n), mark R X (left s) (limitB X n))

lemma deep_delta (c : Control X R) (ht : t ∈ band X) (hu : u ∈ band X)
    (he : code R X s t = code R X s u) :
    en (left s) (deep t \ deep u) * R^16 ≤ 2*X := by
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
  have h1 := cost_diff c (left_cont s) (compareA X u t) (subA X u)
    (arcSet_meas _ _) (congrArg Prod.fst he.symm)
  have h2 := cost_diff c (left_cont s) (compareB X u t) (subB X u)
    (arcSet_meas _ _) (congrArg Prod.snd he.symm)
  have hz := (en_mono (left_cont s) (Set.union_subset hA hB) hin).trans
    (en_union (left_cont s) hA hB hB')
  have hr := c.pos
  refine (mul_le_mul_of_nonneg_right hz (pow_nonneg hr.le 16)).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add h1 h2

def incident (n : ℕ) (x : ℝ) := E (-(n:ℝ)*x)
def atFreq (S : Set ℝ) (f g : ℝ → ℂ) (t : ℕ) := ∫ x in S, f x*g x*incident t x

lemma incident_cont (n : ℕ) : Continuous (incident n) :=
  E_cont.comp (continuous_const.mul continuous_id)

lemma atFreq_diff (hf : Continuous f) (hg : Continuous g) (hs : S ⊆ circle)
    (hS : MeasurableSet S) (ht : T ⊆ circle) (hT : MeasurableSet T) (n : ℕ) :
    atFreq S f g n - atFreq T f g n =
      atFreq (S \ T) f g n - atFreq (T \ S) f g n := by
  have hc := (hf.mul hg).mul (incident_cont n)
  have he : S \ T = S \ (S ∩ T) := by ext i;simp
  have he' : T \ S = T \ (S ∩ T) := by ext i;simp
  unfold atFreq
  have h1 : IntegrableOn (fun x => f x*g x*incident n x) S volume := int_on hc hs
  have h2 : IntegrableOn (fun x => f x*g x*incident n x) T volume := int_on hc ht
  rw [he,he',setIntegral_sdiff (hS.inter hT) h1 Set.inter_subset_left,
     setIntegral_sdiff (hS.inter hT) h2 Set.inter_subset_right]
  ring

lemma atFreq_cost (c : Control X R) (hf : Continuous f) (hg : Continuous g)
    (hs : S ⊆ circle) (hS : MeasurableSet S)
    (hu : en f S * R^16 ≤ 2*X) (hv : en g S ≤ X*R^7) (n : ℕ) :
    ‖atFreq S f g n‖ ≤ X / R^3 := by
  have hr := c.pos
  have hx := c.xp
  have hp := en_nn f S
  have hq := en_nn g S
  have h1 : IntegrableOn (fun x => R^11*‖f x‖^2) S volume :=
    int_on (continuous_const.mul (hf.norm.pow 2)) hs
  have h2 : IntegrableOn (fun x => (R^11)⁻¹*‖g x‖^2) S volume :=
    int_on (continuous_const.mul (hg.norm.pow 2)) hs
  have ht : IntegrableOn (fun x => ‖f x*g x*incident n x‖) S volume :=
    int_on ((hf.mul hg).mul (incident_cont n)).norm hs
  have hcost : ‖atFreq S f g n‖ ≤ R^11*en f S + (R^11)⁻¹*en g S := by
    refine (norm_integral_le_integral_norm _).trans ?_
    unfold en
    rw [← integral_const_mul, ← integral_const_mul,← integral_add h1 h2]
    refine setIntegral_mono_on ht (h1.add h2) hS ?_
    intro x _
    simp only [norm_mul,incident,E_norm,mul_one]
    exact scaled_ineq (by positivity) (norm_nonneg _) (norm_nonneg _)
  refine hcost.trans ?_
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < R^2 by positivity)
  have hsum : R^2*((R^11*en f S + (R^11)⁻¹*en g S)*R^3) =
      en f S*R^16 + en g S / R^6 := by field_simp
  rw [hsum]
  have hg0 : en g S / R^6 ≤ (X:ℝ)*R := by
    rw [div_le_iff₀ (by positivity)]
    exact hv.trans (le_of_eq (by ring))
  have hB : 2+R ≤ R^2 := by nlinarith only [c.big]
  have hh := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg X)
  linarith only [hh,hu,hg0]

lemma change_domain (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (he : code R X s t = code R X s u) (n : ℕ) :
    ‖atFreq (deep t) (left s) (right s) n -
      atFreq (deep u) (left s) (right s) n‖ ≤ 2*(X / R^3) := by
  have h₁ : en (right s) circle ≤ X*R^7 := power_wave c hs false
  have h₂ := left_cont s
  have h₃ := right_cont s
  rw [atFreq_diff h₂ h₃ (deep_sub _) (deep_meas _) (deep_sub _) (deep_meas _),two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hs' : deep t \ deep u ⊆ circle := Set.sdiff_subset.trans (deep_sub t)
    exact atFreq_cost c h₂ h₃ hs' ((deep_meas t).diff (deep_meas u))
      (deep_delta c ht hu he) ((en_mono h₃ Set.Subset.rfl hs').trans h₁) _
  · have hs' : deep u \ deep t ⊆ circle := Set.sdiff_subset.trans (deep_sub u)
    exact atFreq_cost c h₂ h₃ hs' ((deep_meas u).diff (deep_meas t))
      (deep_delta c hu ht he.symm) ((en_mono h₃ Set.Subset.rfl hs').trans h₁) _

lemma atFreq_sub_left {h : ℝ → ℂ} (hs : S ⊆ circle) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (n : ℕ) :
    atFreq S f g n - atFreq S h g n = atFreq S (fun x => f x-h x) g n := by
  have h1 : IntegrableOn (fun x => f x*g x*incident n x) S volume :=
    int_on ((hf.mul hg).mul (incident_cont n)) hs
  have h2 : IntegrableOn (fun x => h x*g x*incident n x) S volume :=
    int_on ((hh.mul hg).mul (incident_cont n)) hs
  unfold atFreq
  simp only [sub_mul,integral_sub h1 h2]

lemma atFreq_swap (S : Set ℝ) (f g : ℝ → ℂ) (n : ℕ) :
    atFreq S f g n = atFreq S g f n := by
  unfold atFreq
  simp_rw [mul_comm (f _) (g _)]

lemma wave_diff_cost (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hst : s ≤ t) (he : index R s = index R t) (hu : u ∈ band X)
    (b b' : Bool) (n : ℕ) :
    ‖atFreq (deep t) (wave s b) (wave u b') n -
       atFreq (deep t) (wave t b) (wave u b') n‖ ≤ X / R^3 := by
  have hf : Continuous (fun x => wave s b x-wave t b x) :=
    (wave_cont _ _).sub (wave_cont _ _)
  rw [atFreq_sub_left (deep_sub _) (wave_cont _ _) (wave_cont _ _) (wave_cont _ _)]
  refine atFreq_cost c hf (wave_cont _ _) (deep_sub _) (deep_meas t) ?_
    ((en_mono (wave_cont _ _) Set.Subset.rfl (deep_sub _)).trans (power_wave c hu b')) n
  refine (mul_le_mul_of_nonneg_right (en_mono hf Set.Subset.rfl (deep_sub _))
    (pow_nonneg c.pos.le 16)).trans ((power_difference c hs ht hst he b).trans ?_)
  linarith only [Nat.cast_nonneg (α:=ℝ) X]

theorem transfer (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (hst : s ≤ t) (he : index R s = index R t)
    (hu' : code R X s t = code R X s u) :
    ‖atFreq (deep t) (left t) (right t) t -
       atFreq (deep u) (left s) (right s) t‖ ≤ 4*(X / R^3) := by
  let A := atFreq (deep t) (left t) (right t) t
  let B := atFreq (deep t) (left s) (right t) t
  let C := atFreq (deep t) (left s) (right s) t
  have h1 : ‖A-B‖ ≤ X / R^3 := by
    rw [norm_sub_rev]
    exact wave_diff_cost c hs ht hst he ht true false t
  have h2 : ‖B-C‖ ≤ X / R^3 := by
    unfold B C
    rw [norm_sub_rev,atFreq_swap _ (left s) (right s),atFreq_swap _ (left s) (right t)]
    exact wave_diff_cost c hs ht hst he hs false true t
  have tri (a b d : ℂ) : ‖a-d‖ ≤ ‖a-b‖ + ‖b-d‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b d
  refine (tri A C _).trans
    ((add_le_add ((tri A B C).trans (add_le_add h1 h2))
      (change_domain c hs ht hu hu' t)).trans ?_)
  exact le_of_eq (by ring)

/- Bessel in a finite set of integral frequencies. -/
def tones (Z : Finset ℕ) (v : ℕ → ℂ) (x : ℝ) :=
  ∑ i ∈ Z, v i * E ((i:ℝ)*x)

lemma tones_cont (Z : Finset ℕ) (v : ℕ → ℂ) :
    Continuous (tones Z v) := by unfold tones E;fun_prop

lemma tones_energy (Z : Finset ℕ) (v : ℕ → ℂ) :
    en (tones Z v) circle = ∑ i ∈ Z, ‖v i‖^2 := by
  rw [en,circle,← intervalIntegral.integral_of_le zero_le_one]
  have hv : (0:ℝ)+1=1 := zero_add _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
  simp only [tones,square_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [sum_eq_single_of_mem i hi]
      · have he := orth_continuous 0 i i
        rw [hv,ite_eq_left rfl] at he
        rw [intervalIntegral.integral_const_mul,he,mul_one,scalar_sq]
      · intro j hj hji
        have he := orth_continuous 0 i j
        rw [hv,ite_eq_right (Ne.symm hji)] at he
        rw [intervalIntegral.integral_const_mul,he,mul_zero]
    · intro j _
      apply Continuous.intervalIntegrable
      unfold E
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    unfold E
    fun_prop

lemma bessel_eq (hf : Continuous f) (hg : Continuous g) (hs : S ⊆ circle)
    (hm : MeasurableSet S) (Z : Finset ℕ) :
    let v := atFreq S f g
    ((∑ i ∈ Z, ‖v i‖^2:ℝ):ℂ) =
      ∫ x in S, star (tones Z v x) * (f x*g x) := by
  intro v
  rw [Complex.ofReal_sum]
  simp only [tones,star_sum,Finset.sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i hi => ?_
    rw [← scalar_sq]
    change star (v i) * (∫ x in S, f x*g x*incident i x) = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hm (fun x _ => ?_)
    simp only [star_mul,E_conj,incident,neg_mul]
    ring
  · intro j _
    apply int_on _ hs
    unfold E
    fun_prop

lemma bessel (hf : Continuous f) (hg : Continuous g) (hs : S ⊆ circle)
    (hm : MeasurableSet S) (Z : Finset ℕ) :
    ∑ i ∈ Z, ‖atFreq S f g i‖^2 ≤ en (fun x => f x*g x) S := by
  let v := atFreq S f g
  let F := fun x => f x * g x
  let p := tones Z v
  have hc : Continuous p := tones_cont _ _
  have hF : Continuous F := hf.mul hg
  have h₁ : IntegrableOn (fun x => ‖p x‖^2) S volume := int_on (hc.norm.pow 2) hs
  have h₂ : IntegrableOn (fun x => ‖F x‖^2) S volume := int_on (hF.norm.pow 2) hs
  have h₃ : IntegrableOn (fun x => ‖star (p x) * F x‖) S volume :=
    int_on ((hc.star.mul hF).norm) hs
  have he := congrArg norm (bessel_eq hf hg hs hm Z)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  have h4 : 2 * (∑ i ∈ Z, ‖v i‖^2) ≤ en p S + en F S := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold en
    rw [← integral_const_mul, ← integral_add h₁ h₂]
    refine setIntegral_mono_on (h₃.const_mul 2) (h₁.add h₂) hm ?_
    intro x _
    change 2*‖star (p x)*F x‖ ≤ ‖p x‖^2+‖F x‖^2
    rw [norm_mul,norm_star]
    linarith only [sq_nonneg (‖p x‖-‖F x‖)]
  have h5 : en p S ≤ ∑ i ∈ Z, ‖v i‖^2 :=
    (en_mono hc Set.Subset.rfl hs).trans_eq (tones_energy Z v)
  change (∑ i ∈ Z, ‖v i‖^2) ≤ en F S
  linarith only [h4,h5]

lemma product_energy (c : Control X R) (hs : s ∈ band X)
    (hu : u ∈ band X) (hsu : s ≤ u) :
    en (fun x => left s x*right s x) (deep u) ≤
      ((X:ℝ)*(X:ℝ)^(3/4:ℝ)*R^6) * ((X:ℝ)*R^7) := by
  let Z := (X:ℝ)*(X:ℝ)^(3/4:ℝ)*R^6
  have hr := c.pos
  have hz : 0 ≤ Z := by unfold Z;positivity
  have he : en (left s) (deep u) ≤ (X:ℝ)*R^7 :=
    (en_mono (left_cont _) Set.Subset.rfl (deep_sub u)).trans (power_wave c hs true)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hz)
  unfold en
  rw [← integral_const_mul]
  have h1 : IntegrableOn (fun x => ‖left s x*right s x‖^2) (deep u) volume :=
    int_on (((left_cont s).mul (right_cont s)).norm.pow 2) (deep_sub _)
  have h2 : IntegrableOn (fun x => Z*‖left s x‖^2) (deep u) volume :=
    int_on ((continuous_const (y:=Z)).mul ((left_cont s).norm.pow 2)) (deep_sub _)
  refine setIntegral_mono_on h1 h2 (deep_meas _) ?_
  intro x hx
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (deep_sq c hs hu hx.1 hx.2 hsu) (sq_nonneg _)

def large (X : ℕ) (R : ℝ) (t : ℕ) : Prop :=
  3*((X:ℝ)/R) ≤ ‖atFreq (deep t) (left t) (right t) t‖

theorem frozen_large (c : Control X R) (hs : s ∈ band X) (ht : t ∈ band X)
    (hu : u ∈ band X) (hst : s ≤ t) (he : index R s = index R t)
    (hu' : code R X s t = code R X s u) (hl : large X R t) :
    (X:ℝ)/R ≤ ‖atFreq (deep u) (left s) (right s) t‖ := by
  have h₀ := transfer c hs ht hu hst he hu'
  have h₁ := abs_norm_sub_norm_le
    (atFreq (deep t) (left t) (right t) t) (atFreq (deep u) (left s) (right s) t)
  have hr := c.pos
  have hx := c.xp
  have h₂ : 4*((X:ℝ)/R^3) ≤ 2*((X:ℝ)/R) := by
    field_simp
    nlinarith only [c.big]
  unfold large at hl
  linarith only [hl,h₀,(abs_le.mp h₁).2,h₂]

lemma frozen_count (c : Control X R) (hs : s ∈ band X) (hu : u ∈ band X) (hsu : s ≤ u)
    (Z : Finset ℕ) (h : ∀ t ∈ Z, (X:ℝ)/R ≤ ‖atFreq (deep u) (left s) (right s) t‖) :
    (Z.card:ℝ) ≤ (X:ℝ)^(3/4:ℝ) * R^15 := by
  have hr := c.pos
  have hx := c.xp
  have hv := bessel (left_cont s) (right_cont s) (deep_sub u) (deep_meas u) Z
  apply le_of_mul_le_mul_right _ (show 0 < ((X:ℝ)/R)^2 by positivity)
  calc
    _ = ∑ _t ∈ Z, ((X:ℝ)/R)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ Z, ‖atFreq (deep u) (left s) (right s) t‖^2 :=
      sum_le_sum fun t ht => pow_le_pow_left₀ (by positivity) (h _ ht) 2
    _ ≤ _ := (hv.trans (product_energy c hs hu hsu)).trans
      (le_of_eq (by field_simp))

/- Count first by harmonic positions, then by masses of moving arcs. -/
lemma tag_sum {I : Type} [DecidableEq I] (Z : Finset ℕ) (P : Finset I) (h : ℕ → I)
    (hm : ∀ t ∈ Z, h t ∈ P) {B : ℝ}
    (hc : ∀ k ∈ P, (((Z.filter fun n => h n = k).card:ℕ):ℝ) ≤ B) :
    (Z.card:ℝ) ≤ (P.card:ℝ)*B := by
  rw [card_eq_sum_card_fiberwise (s:=Z) (f:=h) (t:=P) hm,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hc

def tags (R : ℝ) (k : ℕ) := range (⌊R^k⌋₊+1)
lemma tag_mem {j : ℕ} (h : (n:ℝ) ≤ R^j) : n ∈ tags R j :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))

lemma tag_count (c : Control X R) (k : ℕ) : ((tags R k).card:ℝ) ≤ R^(k+1) := by
  have hr := c.pos
  rw [tags,card_range,Nat.cast_add,Nat.cast_one,pow_succ]
  have h₂ : 2 ≤ R := by linarith only [c.big]
  have h₁ : 1 ≤ R^k := one_le_pow₀ c.one
  have ht := Nat.floor_le (pow_nonneg hr.le k)
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ R^k)]

lemma first_group (c : Control X R) (Z : Finset ℕ) (hZ : ∀ t ∈ Z, t ∈ band X ∧ large X R t)
    (hI : ∀ t ∈ Z, index R t = i) :
    (Z.card:ℝ) ≤ (X:ℝ)^(3/4:ℝ)*R^63 := by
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
  have hm (t : ℕ) (_ht : t ∈ Z) : code R X s t ∈ J :=
    mem_product.mpr ⟨tag_mem (mark_bound c hs (subA X t)),tag_mem (mark_bound c hs (subB X t))⟩
  have hp : (Z.card:ℝ) ≤ (J.card:ℝ)*((X:ℝ)^(3/4:ℝ)*R^15) := by
    refine tag_sum Z J (code R X s) hm (fun k _ => ?_)
    let T := Z.filter fun t => code R X s t=k
    change (T.card:ℝ) ≤ _
    rcases T.eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h,card_empty,Nat.cast_zero];positivity
    obtain ⟨huZ,hue⟩ := mem_filter.mp hu
    have hu' := (hZ _ huZ).1
    refine frozen_count c hs hu' (hl u huZ) T (fun t ht => ?_)
    obtain ⟨htZ,hte⟩ := mem_filter.mp ht
    obtain ⟨ht',hbig⟩ := hZ _ htZ
    exact frozen_large c hs ht' hu' (hl t htZ)
      ((hI _ hs₀).trans (hI _ htZ).symm) (hte.trans hue.symm) hbig
  exact hp.trans ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans (le_of_eq (by ring)))

theorem total_large (c : Control X R) :
    (((band X).filter (large X R)).card:ℝ) ≤ (X:ℝ)^(3/4:ℝ)*R^90 := by
  let Z := (band X).filter (large X R)
  have hr := c.pos
  have hm : ∀ t ∈ Z, index R t ∈ tags R 26 :=
    fun _ ht => tag_mem (index_bound c (mem_filter.mp ht).1)
  have hp : (Z.card:ℝ) ≤ ((tags R 26).card:ℝ)*((X:ℝ)^(3/4:ℝ)*R^63) := by
    refine tag_sum Z _ _ hm (fun i _ => ?_)
    exact first_group (i:=i) c _ (fun _ ht => mem_filter.mp (mem_filter.mp ht).1)
      (fun _ ht => (mem_filter.mp ht).2)
  exact hp.trans ((mul_le_mul_of_nonneg_right (tag_count c 26) (by positivity)).trans (le_of_eq (by ring)))

/- Divisor envelope from DyadicMixedB4DivisorGrowth.divisorPower in
   B13BilateralVaughanReduction.lean, in goldbach-proofs d5e808a6b95e.
   The same Apache-2.0 source is noted below. -/
/-- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
theorem thin_divisor_power (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

lemma harm_up {m : ℕ} (hm : 0 < m) :
    G018Arc.harmonic m ≤ 1+Real.log m := by
  induction m,hm using Nat.le_induction with
  | base => simp [G018Arc.harmonic]
  | succ m hm ih =>
    have hi : G018Arc.harmonic (m+1) = G018Arc.harmonic m + ((m:ℝ)+1)⁻¹ := by
      rw [← harm_range, ← harm_range, sum_range_succ]
    have hx : (0:ℝ)<m := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<((m:ℝ)+1)/m by positivity)
    rw [Real.log_div (by positivity) hx.ne'] at h
    have hv : 1-(((m:ℝ)+1)/m)⁻¹ = ((m:ℝ)+1)⁻¹ := by field_simp;ring
    rw [hv] at h
    rw [hi,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h]



def rate (ε : ℝ) := min (ε/100) (1/1000)
def factor (ε : ℝ) (X : ℕ) := (X:ℝ)^rate ε
lemma factor_big (hε : 0 < ε) : Tendsto (factor ε) atTop atTop :=
  (tendsto_rpow_atTop (by unfold rate;positivity : 0 < rate ε)).comp
    tendsto_natCast_atTop_atTop

lemma factor_budget (hε : 0 < ε) (hx : 2 ≤ X) :
    (X:ℝ)^(3/4:ℝ)*factor ε X^90 ≤ (X:ℝ)^(3/4+ε:ℝ) := by
  have hpos : (0:ℝ) < X := by positivity
  rw [factor,← Real.rpow_mul_natCast (Nat.cast_nonneg X), ← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
  have ht : rate ε ≤ ε/100 := min_le_left _ _
  norm_num
  linarith

lemma eventual_divisors (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m ≤ 2*X, (m.divisors.card:ℝ) ≤ factor ε X := by
  have hr : 0 < rate ε := by unfold rate; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / rate ε)
  have hk₀ : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : (2:ℝ) ≤ rate ε * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp hk).le
  obtain ⟨C,hC,hD⟩ := thin_divisor_power k (by exact_mod_cast hk₀)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C))]
    with X hX m hm
  have hx : 2*C ≤ (X:ℝ) := hX
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have h0 : 0 < (X:ℝ) := by linarith
  have hR : 0 < factor ε X := by unfold factor;positivity
  rcases eq_or_ne m 0 with rfl|hne
  · simpa using hR.le
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt (by exact_mod_cast hk₀ : 0 < k)) hR.le
  rw [factor,← Real.rpow_mul_natCast h0.le]
  have h₂ : (m:ℝ) ≤ 2*X := by exact_mod_cast hm
  calc
    _ ≤ C*m := hD m (Nat.pos_of_ne_zero hne)
    _ ≤ C*(2*X) := mul_le_mul_of_nonneg_left h₂ (by linarith)
    _ ≤ (X:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hx h0.le]
    _ = (X:ℝ)^(2:ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hk1

lemma log_eventually (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 16*Real.log X ≤ factor ε X := by
  have hr : 0 < rate ε := by unfold rate;positivity
  have hh := (isLittleO_log_rpow_atTop hr).bound (by norm_num : (0:ℝ)<1/16)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with X hX
  simp only [Real.norm_eq_abs] at hX
  have h : |Real.log (X:ℝ)| ≤ 1/16 * |factor ε X| := hX
  have hp : 0 ≤ factor ε X := by unfold factor;positivity
  rw [abs_of_nonneg hp] at h
  linarith only [h,le_abs_self (Real.log (X:ℝ))]

lemma log_upper (hx : 2 ≤ X) :
    Real.log (↑(2*X:ℕ):ℝ) ≤ 2*Real.log X := by
  have he : (2:ℝ) ≤ X := by exact_mod_cast hx
  have h := Real.log_le_log (by positivity : (0:ℝ)<2) he
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  linarith only [h]

lemma log_cut (hx : 2 ≤ X) (hl : 16*Real.log X ≤ R) (_hr : 256 ≤ R) :
    (Nat.log 2 (2*X+2):ℝ) ≤ R := by
  have h : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hb : (2:ℝ)^Nat.log 2 (2*X+2) ≤ (X:ℝ)^3 := by
    have hd := Nat.pow_log_le_self 2 (show 2*X+2≠0 by omega)
    have ht : 2*X+2 ≤ X^3 := by
      calc
        _ ≤ 2*X^2 := by nlinarith
        _ ≤ X^3 := by rw [pow_succ' X 2];exact Nat.mul_le_mul_right _ hx
    exact_mod_cast hd.trans ht
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  have hv := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*X+2)))
  linarith only [hv,he,hl,_hr]

lemma separation (hx : 2 ≤ X) (hl : 16*Real.log X ≤ R)
    (hr : 256 ≤ R) (hsmall : R^10 < X) :
    2*wide (2*X)*Q2 (2*X) < X := by
  have hR : 0 < R := by linarith
  have hx' : (0:ℝ) < X := by positivity
  have hq : (Q2 (2*X):ℝ)^3 ≤ 2*(X:ℝ) := by
    have hf : (Q2 (2*X):ℝ) ≤ ((2*X:ℕ):ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 3).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h2 : (512:ℝ)^3 * 4 < R^4 :=
    lt_of_lt_of_le (by norm_num : (512:ℝ)^3*4 < 256^4) (pow_le_pow_left₀ (by norm_num) hr 4)
  have h3 : (2*(wide (2*X):ℝ)*(Q2 (2*X):ℝ))^3 < (X:ℝ)^3 := by
    calc
      _ ≤ (512 * R^2 * ((Q2 (2*X):ℝ)^2))^3 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [wide]
        push_cast
        have hb := log_cut hx hl hr
        calc
          _ ≤ 2*(256*(Q2 (2*X):ℝ)*R^2)*Q2 (2*X) := by gcongr
          _ = _ := by ring
      _ = 512^3 * R^6 * ((Q2 (2*X):ℝ)^3)^2 := by ring
      _ ≤ 512^3 * R^6 * (2*(X:ℝ))^2 := by gcongr
      _ = (512^3*4)*R^6*(X:ℝ)^2 := by ring
      _ ≤ R^4 * R^6 * (X:ℝ)^2 := by gcongr
      _ = R^10*(X:ℝ)^2 := by ring
      _ < (X:ℝ)^3 := by rw [pow_succ' (X:ℝ) 2];exact mul_lt_mul_of_pos_right hsmall (by positivity)
  have h4 := (pow_lt_pow_iff_left₀ (by positivity) hx'.le (by decide : (3:ℕ) ≠ 0)).mp h3
  exact_mod_cast h4

lemma eventual_control (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, Control X (factor ε X) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventual_divisors hε,
    log_eventually hε,(factor_big hε).eventually (eventually_ge_atTop 256)] with X hx hd hl hr
  have hx' : (1:ℝ)<X := by exact_mod_cast hx
  have hlog := log_upper hx
  refine ⟨hr,hx,hd,?_,?_,separation hx hl hr ?_⟩
  · intro m hm
    by_cases hz : m=0
    · subst m
      refine vonMangoldt_le_log.trans ?_
      rw [Nat.cast_zero,Real.log_zero]
      linarith
    have hp : 0 < m := Nat.pos_of_ne_zero hz
    exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity)
      (Nat.cast_le.mpr hm)).trans (by linarith))
  · exact (harm_up (m:=2*X) (by omega)).trans (by linarith)
  · unfold factor
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    refine (Real.rpow_lt_rpow_of_exponent_lt hx' ?_).trans_eq (Real.rpow_one _)
    have ht : rate ε ≤ 1/1000 := min_le_right _ _
    norm_num
    linarith only [ht]

def base (t : ℕ) : ℝ := ∑ i ∈ range (t+1), vOne t i * vTwo t (t-i)

lemma total_cauchy (n : ℕ) (x : ℝ) :
    total n x = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      ((vOne n i:ℂ)*(vTwo n j:ℂ))*(star (E (n*x))*E (((i+j:ℕ):ℝ)*x)) := by
  unfold total left right P poly
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [vOne,vTwo,Nat.cast_add,add_mul,E_add,E_conj,neg_mul]
  ring

theorem zero_coefficient (n : ℕ) :
    (∫ x in circle, total n x) = (base n:ℂ) := by
  rw [circle,← intervalIntegral.integral_of_le zero_le_one,base,Complex.ofReal_sum]
  simp_rw [total_cauchy]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i hi => ?_
    have hab : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [intervalIntegral.integral_finsetSum]
    · rw [sum_eq_single_of_mem (n-i) (mem_range.mpr (by omega))]
      · have he := orth_continuous 0 n (i+(n-i))
        rw [zero_add,ite_eq_left (by omega)] at he
        rw [intervalIntegral.integral_const_mul,he,mul_one,Complex.ofReal_mul]
      · intro j hj hne
        have he := orth_continuous 0 n (i+j)
        rw [zero_add,ite_eq_right (by omega)] at he
        rw [intervalIntegral.integral_const_mul,he,mul_zero]
    · intro j _
      apply Continuous.intervalIntegrable
      unfold E
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    unfold E
    fun_prop

theorem complement (n : ℕ) :
    atFreq (deep n) (left n) (right n) n = (base n:ℂ) - original n := by
  have ht : IntegrableOn (total n) circle volume := int_on (total_cont n) Set.Subset.rfl
  have h₀ : original n = ∫ x in circle ∩ region n, total n x := by
    rw [original,intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator (meas_region _)]
    rfl
  have hd : deep n = circle \ (circle ∩ region n) := by
    unfold deep
    ext x
    simp
  change (∫ x in deep n, total n x) = _
  rw [hd,setIntegral_sdiff (show MeasurableSet (circle ∩ region n) from measurableSet_Ioc.inter (meas_region _)) ht Set.inter_subset_left,
    zero_coefficient,h₀]

def wideInput : Prop := ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, Even n →
  ‖original n‖ ≤ η*n
def centeredInput (B : ℕ → ℝ) : Prop := ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, Even n →
  ‖base n-B n‖ ≤ η*n

lemma significant {B : ℕ → ℝ} (hw : wideInput) (hb : centeredInput B)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ band X, Even n → η*n < ‖B n‖ →
      large X (factor ε X) n := by
  obtain ⟨A,hA⟩ := hw (η/4) (by positivity)
  obtain ⟨D,hD⟩ := hb (η/4) (by positivity)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop D,
    (factor_big hε).eventually (eventually_ge_atTop (6/η))]
    with X ha hd hR n hn he hlarge
  have hl := (in_band hn).1
  have ht : (X:ℝ) ≤ n := by exact_mod_cast hl
  have h₀ := hA n (ha.trans hl) he
  have h₁ := hD n (hd.trans hl) he
  have hp : 0 < factor ε X := (by positivity : 0 < (6:ℝ)/η).trans_le hR
  have hh : 3*((X:ℝ)/factor ε X) ≤ η/2 * n := by
    have hs : 3/factor ε X ≤ η/2 := by
      rw [div_le_iff₀ hη] at hR
      rw [div_le_iff₀ hp]
      linarith
    exact (le_of_eq (by ring : 3*((X:ℝ)/factor ε X) = 3/factor ε X * X)).trans
      (mul_le_mul hs ht (by positivity) (by positivity))
  unfold large
  rw [complement]
  have h₂ := norm_le_norm_sub_add (base n:ℂ) (original n)
  rw [Complex.norm_real] at h₂
  have h₃ := norm_le_norm_sub_add (B n) (base n)
  rw [norm_sub_rev] at h₃
  linarith only [hh,h₁,h₂,h₃,h₀,hlarge]

theorem exceptional {B : ℕ → ℝ} (hw : wideInput) (hb : centeredInput B)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc X (2*X)).filter fun n => Even n ∧ η*n < ‖B n‖).card:ℝ) ≤ (X:ℝ)^(3/4+ε:ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventual_control hε, significant hw hb hε hη] with X hc hv
  refine le_trans ?_ ((total_large hc).trans (factor_budget hε hc.xge))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hh,he,hs⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hh,hv n hh he hs⟩

end
end G018Rare
