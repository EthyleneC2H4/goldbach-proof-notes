import Conjectures.Goldbach.BmorPsiPerQSmall.Initial
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsZeroExpansionPart1

/- Use the verified Hadamard factorization from the ANT family and the
functional equation in GmDirichletZeroCount. The low ordinate estimate
at -1 and 2 is specific to this proof. OpenAI GPT-6 and Codex. -/
/- An explicit logarithmic derivative bound at 2. -/
namespace G018Tail65
noncomputable section
open ArithmeticFunction Finset G018Packed

def lam (n : ℕ) : ℝ := vonMangoldt n / (n:ℝ)^2

def charge (a k : Nat) := (logK a + 36)/(k*k)+1
def prefixCost : Nat → Nat × Nat :=
  Nat.rec (1,0) (fun i state =>
    match state with
    | (m,c) =>
      let a := stepBase (i+1) m
      (m*a,c+charge a (i+1)))

lemma cost_induction (n : Nat) :
    prefixCost n = (n.lcmUpto, ∑ i ∈ range n, charge (G018Packed.base (i+1)) (i+1)) := by
  induction n with
  | zero => simp [prefixCost,Nat.lcmUpto]
  | succ n ih =>
    change (match prefixCost n with
      | (m,c) => (m*stepBase (n+1) m,c+charge (stepBase (n+1) m) (n+1))) = _
    rw [ih,sum_range_succ]
    simp only [G018Packed.base,Nat.add_sub_cancel,lcm_update]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma prefixCheck : (prefixCost 512).2 ≤ 569000 := by decide +kernel

lemma charge_bound (k : ℕ) (hk : 0 < k) (hu : k ≤ 512) :
    1000000*lam k ≤ charge (G018Packed.base k) k := by
  have h := (val_sound k (by norm_num;omega)).2.1
  rw [valN,ite_eq_right hk.ne'] at h
  rw [lam, ← mul_div_assoc,div_le_iff₀ (by positivity),pow_two]
  have ha : logK (G018Packed.base k)+36 <
      charge (G018Packed.base k) k * (k*k) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hk)).mp (Nat.lt_succ_self _)
  exact h.trans (by exact_mod_cast ha.le)

set_option maxRecDepth 8192 in
lemma initial_charge : ∑ n ∈ range 513, lam n ≤ 569/1000 := by
  rw [show 513 = 512+1 from rfl,sum_range_succ']
  have hl : lam 0 = 0 := by simp [lam]
  rw [hl,add_zero]
  have hh := prefixCheck
  rw [cost_induction] at hh
  change (∑ i ∈ range 512, charge (G018Packed.base (i+1)) (i+1)) ≤ 569000 at hh
  have hh' : (∑ i ∈ range 512, (charge (G018Packed.base (i+1)) (i+1) : ℝ)) ≤ 569000 :=
    by exact_mod_cast hh
  have hb : 1000000 * (∑ i ∈ range 512, lam (i+1)) ≤ 569000 := by
    rw [Finset.mul_sum]
    refine (sum_le_sum ?_).trans hh'
    intro i hi
    exact charge_bound _ (Nat.succ_pos _) (mem_range.mp hi)
  linarith

def envelope (n : ℕ) := (Real.log (n:ℝ)+1)/n

lemma envelope_nonneg (n : ℕ) : 0 ≤ envelope n :=
  div_nonneg (add_nonneg (Real.log_natCast_nonneg _) zero_le_one) (Nat.cast_nonneg _)

lemma one_charge (n : ℕ) (hn : 512 ≤ n) : lam (n+1) ≤ envelope n - envelope (n+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have ha : 4 ≤ (n:ℝ)+1 := by linarith
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) ha
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hh
  have hr : (4:ℝ)/3 ≤ Real.log ((n:ℝ)+1) := by linarith [Real.log_two_gt_d9]
  have het := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at het
  have hlog : (n:ℝ) * (Real.log ((n:ℝ)+1)-Real.log n) ≤ 1 := by
    field_simp at het
    linarith
  unfold lam envelope
  refine (div_le_div_of_nonneg_right vonMangoldt_le_log (sq_nonneg _)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ n+1)
  have hh' := mul_le_mul_of_nonneg_left hr hp.le
  field_simp
  nlinarith only [hm,hh',hu]

lemma lambda_range (n : ℕ) : (∑ i ∈ range n, lam i) ≤ 584/1000 := by
  have h₁ := initial_charge
  by_cases h : n ≤ 513
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono h) ?_).trans
      (h₁.trans (by norm_num))
    exact fun _ _ _ => div_nonneg vonMangoldt_nonneg (sq_nonneg _)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 513 ≤ n by omega)
  have he : envelope 512 ≤ 15/1000 := by
    unfold envelope
    rw [show ((512:ℕ):ℝ) = 2^9 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have ht : (∑ i ∈ range m, lam (513+i)) ≤ envelope 512 - envelope (512+m) := by
    calc
      _ ≤ ∑ i ∈ range m, (envelope (512+i)-envelope (512+(i+1))) := by
        refine sum_le_sum fun i _ => ?_
        rw [show 513+i = 512+i+1 by omega,← add_assoc]
        exact one_charge _ (by omega)
      _ = _ := sum_range_sub' (fun i => envelope (512+i)) m
  rw [hm,sum_range_add]
  linarith only [h₁,ht,he,envelope_nonneg (512+m)]

def rebate (q : ℕ) : ℝ := (if 2 ∣ q then 0.21 else 0) +
  (if 3 ∣ q then 0.13 else 0) + (if 5 ∣ q then 0.06 else 0)

def credit (q n : ℕ) : ℝ :=
  (if n = 2 then (if 2 ∣ q then 0.17 else 0) else 0) +
  (if n = 4 then (if 2 ∣ q then 0.04 else 0) else 0) +
  (if n = 3 then (if 3 ∣ q then 0.12 else 0) else 0) +
  (if n = 9 then (if 3 ∣ q then 0.01 else 0) else 0) +
  (if n = 5 then (if 5 ∣ q then 0.06 else 0) else 0)

lemma sum_credit (q n : ℕ) (hn : 10 ≤ n) :
    ∑ i ∈ range n, credit q i = rebate q := by
  simp only [credit,sum_add_distrib,sum_ite_eq',mem_range]
  have h2 : 2 < n := by omega
  have h3 : 3 < n := by omega
  have h4 : 4 < n := by omega
  have h5 : 5 < n := by omega
  have h9 : 9 < n := by omega
  simp only [rebate,h2,h3,h4,h5,h9,ite_true]
  split_ifs <;> norm_num

lemma char_zero {q n p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : Nat.Prime p) (h : p ∣ n) (hd : p ∣ q) : χ (n:ZMod q) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hd⟩

lemma credit_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n:ZMod q)‖ * lam n + credit q n ≤ lam n := by
  have hb : ‖χ (n:ZMod q)‖ * lam n ≤ lam n := mul_le_of_le_one_left
    (div_nonneg vonMangoldt_nonneg (sq_nonneg _)) (χ.norm_le_one _)
  by_cases h : n = 2
  · subst n
    by_cases hd : 2 ∣ q
    · rw [char_zero χ Nat.prime_two (dvd_refl 2) hd,lam,vonMangoldt_apply_prime Nat.prime_two]
      norm_num [credit,hd]
      linarith [Real.log_two_gt_d9]
    · simpa [credit,hd] using hb
  by_cases h4 : n = 4
  · subst n
    by_cases hd : 2 ∣ q
    · have hV : vonMangoldt 4 = Real.log 2 := by
        rw [show (4:ℕ) = 2^2 from rfl, vonMangoldt_apply_pow (by decide),
          vonMangoldt_apply_prime Nat.prime_two];norm_num
      rw [char_zero χ Nat.prime_two (by decide : 2 ∣ 4) hd,lam,hV]
      norm_num [credit,hd]
      linarith [Real.log_two_gt_d9]
    · simpa [credit,hd] using hb
  by_cases h3 : n = 3
  · subst n
    by_cases hd : 3 ∣ q
    · rw [char_zero χ Nat.prime_three (dvd_refl 3) hd,lam,vonMangoldt_apply_prime Nat.prime_three]
      norm_num [credit,hd]
      linarith [Real.log_three_gt_d9]
    · simpa [credit,hd] using hb
  by_cases h9 : n = 9
  · subst n
    by_cases hd : 3 ∣ q
    · have hV : vonMangoldt 9 = Real.log 3 := by
        rw [show (9:ℕ) = 3^2 from rfl, vonMangoldt_apply_pow (by decide),
          vonMangoldt_apply_prime Nat.prime_three];norm_num
      rw [char_zero χ Nat.prime_three (by decide : 3 ∣ 9) hd,lam,hV]
      norm_num [credit,hd]
      linarith [Real.log_three_gt_d9]
    · simpa [credit,hd] using hb
  by_cases h5 : n = 5
  · subst n
    by_cases hd : 5 ∣ q
    · have hp : Nat.Prime 5 := by decide
      rw [char_zero χ hp (dvd_refl 5) hd,lam,vonMangoldt_apply_prime hp]
      norm_num [credit,hd]
      linarith [Real.log_five_gt_d9]
    · simpa [credit,hd] using hb
  simpa [credit,h,h3,h4,h5,h9] using hb

lemma char_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖LSeries.term (fun k : ℕ => χ (k:ZMod q)*(vonMangoldt k:ℂ)) 2 n‖ =
      ‖χ (n:ZMod q)‖ * lam n := by
  have h0 : (fun k : ℕ => χ (k:ZMod q)*(vonMangoldt k:ℂ)) 0 = 0 := by simp
  rw [LSeries.term_def₀ h0, Complex.cpow_neg,Complex.cpow_two, norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,norm_inv,norm_pow,Complex.norm_natCast]
  rw [lam,div_eq_mul_inv,mul_assoc]

lemma twist_price {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖LSeries (fun n : ℕ => χ (n:ZMod q)*(vonMangoldt n:ℂ)) 2‖ ≤
      584/1000 - rebate q := by
  let f := fun n : ℕ => χ (n:ZMod q)*(vonMangoldt n:ℂ)
  have ht : LSeriesSummable f 2 := χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  apply (norm_tsum_le_tsum_norm ht.norm).trans
  apply Summable.tsum_le_of_sum_range_le ht.norm
  intro n
  let m := n+10
  have hh : n ≤ m := Nat.le_add_right n 10
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ => norm_nonneg _)).trans ?_
  have hm : 10 ≤ m := Nat.le_add_left 10 n
  rw [le_sub_iff_add_le,← sum_credit q m hm,← sum_add_distrib]
  apply le_trans _ (lambda_range m)
  exact sum_le_sum fun i _ => by rw [char_norm]; exact credit_le χ i

theorem price {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖logDeriv χ.LFunction 2‖ ≤ 584/1000 - rebate q := by
  have h : 1 < (2:ℂ).re := by norm_num
  have he : LSeries (fun n : ℕ => χ (n:ZMod q)*(vonMangoldt n:ℂ)) 2 =
      -logDeriv χ.LFunction 2 := by
    rw [logDeriv_apply,χ.deriv_LFunction_eq_deriv_LSeries h, χ.LFunction_eq_LSeries h, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq h
  have hh := twist_price χ
  rwa [he,norm_neg] at hh

theorem price_jump {q d : ℕ} (hq : 2 ≤ q) (hd : q ∣ d) (hd' : 3 ≤ d) :
    Real.log q/2 - rebate q ≤ Real.log d/2 - rebate d := by
  by_cases h : d = q
  · rw [h]
  have hmul : 2*q ≤ d := by
    obtain ⟨t,ht⟩ := hd
    have ht' : 2 ≤ t := by
      by_contra! hle
      rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> simp_all
    rw [ht,mul_comm]
    exact Nat.mul_le_mul_left q ht'
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl := Real.log_le_log (by positivity : 0 < 2*(q:ℝ))
    (by exact_mod_cast hmul : 2*(q:ℝ) ≤ d)
  rw [Real.log_mul (by positivity) hp.ne'] at hl
  by_cases h3 : 3*q ≤ d
  · have h₃ := Real.log_le_log (by positivity : 0 < 3*(q:ℝ))
      (by exact_mod_cast h3 : 3*(q:ℝ) ≤ d)
    rw [Real.log_mul (by positivity) hp.ne'] at h₃
    have hm : ∀ k, 0 ≤ rebate k ∧ rebate k ≤ 0.4 := by
      intro k; unfold rebate; split_ifs <;> norm_num
    linarith only [hm q,hm d, Real.log_three_gt_d9,h₃]
  obtain ⟨t,rfl⟩ := hd
  have he : t = 2 := by
    by_contra hne
    by_cases ht : t < 2
    · have := Nat.mul_lt_mul_of_pos_left ht (show 0 < q by omega)
      nlinarith
    have := Nat.mul_le_mul_left q (show 3 ≤ t by omega)
    nlinarith
  subst t
  have h3' : 3 ∣ q*2 ↔ 3 ∣ q := by omega
  have h5' : 5 ∣ q*2 ↔ 5 ∣ q := by omega
  simp only [rebate,h3',h5',dvd_mul_left,ite_true]
  split <;> linarith only [hl,Real.log_two_gt_d9]

open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity

theorem digamma_half_bound :
    (Complex.digamma (((2:ℂ)+1)/2)).re ≤ 0.114 := by
  have hp : ∀ m : Nat, (1/2:ℂ) ≠ -(m:ℂ) := by
    intro m h
    have he := congrArg Complex.re h
    norm_num at he
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [show ((2:ℂ)+1)/2 = 1/2+1 by norm_num,Complex.digamma_apply_add_one _ hp,
    Complex.digamma_one_half, show (1/2:ℂ)⁻¹ = 2 by norm_num]
  norm_num [Complex.mul_re,Complex.log_re]
  linarith [Real.one_half_lt_eulerMascheroniConstant,Real.log_two_gt_d9]

lemma gamma_price {q : Nat} (χ : DirichletCharacter ℂ q) :
    (logDeriv (DirichletCharacter.gammaFactor χ) 2).re ≤ -(0.491:ℝ) := by
  have hp : 1.098 ≤ Real.log Real.pi := by
    exact (show (1.098:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three]))
  rw [logDeriv_gammaFactor_of_re_pos χ (by norm_num)]
  split
  · rw [show (2:ℂ)/2 = 1 by norm_num,Complex.digamma_one]
    norm_num [Complex.mul_re]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  · have hh := digamma_half_bound
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
    simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_im]
    linarith

def tariff (q : Nat) := Real.log q/2 + 0.10 - rebate q

theorem completed_price {q : Nat} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (logDeriv χ.completedLFunction 2).re ≤ 0.10 - rebate q := by
  rw [logDeriv_completed_eq_add_of_re_pos χ hχ (by norm_num)
    (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)), Complex.add_re]
  have hh := (Complex.re_le_norm _).trans (price χ)
  linarith [gamma_price χ]

theorem total_price {q : Nat} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    (logDeriv χ.completedLFunction 2 - logDeriv χ.completedLFunction (-1)).re ≤
      2*tariff q := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ1
  have hne : (χ⁻¹).completedLFunction ((1:ℂ)-(-1)) ≠ 0 := by
    apply GoldbachR581.completed_dirichletL_ne_zero_of_one_le_re
    · norm_num
    · exact .inr hi
  rw [logDeriv_completedLFunction_one_sub hχ hχ1 hne,show (1:ℂ)-(-1) = 2 by norm_num,
    Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,tariff]
  linarith [completed_price χ hχ1,completed_price χ⁻¹ hi]

def pweight (w : ℂ) : ℝ := (3/2) / (‖w‖^2 + 2)
def canonical (s w : ℂ) := 1 / (s - w) + 1 / w

lemma shift_square {w s : ℂ} (h : w.re = 1/2) (hs : s = 2 ∨ s = -1) :
    ‖s-w‖^2 = ‖w‖^2 + 2 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  rcases hs with rfl|rfl <;> norm_num [h] <;> ring

lemma canonical_re {w : ℂ} (h : w.re = 1/2) :
    (canonical 2 w - canonical (-1) w).re = 2*pweight w := by
  have h2 := shift_square (s:=2) h (.inl rfl)
  have h1 := shift_square (s:=-1) h (.inr rfl)
  rw [canonical,canonical,add_sub_add_right_eq_sub,Complex.sub_re,Complex.div_re,Complex.div_re]
  simp only [Complex.normSq_eq_norm_sq,h2,h1,Complex.one_re,Complex.one_im,
    Complex.sub_re,Complex.neg_re,(show (2:ℂ).re = 2 by norm_num),h,zero_mul,one_mul]
  unfold pweight
  ring

lemma canonical_bound {w s : ℂ} (h : w.re = 1/2) (hs : s = 2 ∨ s = -1) :
    ‖canonical s w‖ ≤ 2*‖w‖^(-2:ℝ) := by
  have he := shift_square h hs
  have hw : w ≠ 0 := by intro e;rw [e] at h;norm_num at h
  have hd : s-w ≠ 0 := by
    intro e
    rw [e,norm_zero] at he
    nlinarith [sq_nonneg ‖w‖]
  have hnorm : ‖w‖ ≤ ‖s-w‖ := by nlinarith [norm_nonneg (s-w)]
  have hs2 : ‖s‖ ≤ 2 := by rcases hs with rfl|rfl <;> norm_num
  rw [canonical, div_add_div 1 1 hd hw, one_mul, mul_one,add_sub_cancel,
    norm_div,norm_mul,Real.rpow_neg (norm_nonneg _), Real.rpow_two,← div_eq_mul_inv]
  apply div_le_div₀ (by norm_num) hs2 (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

lemma pweight_nonneg (w : ℂ) : 0 ≤ pweight w := by unfold pweight;positivity

open scoped Classical

lemma finite_poisson (Z : Finset ℂ) (zs : List ℂ) (ha : ∀ w ∈ zs, w.re = 1/2) :
    2*(∑ w ∈ Z, (zs.count w:ℝ)*pweight w) ≤
      ((zs.map (canonical 2)).sum - (zs.map (canonical (-1))).sum).re := by
  induction zs with
  | nil => simp
  | cons v zs ih =>
    have h0 := ha v (.head _)
    have h1 := ih (fun w hw => ha w (.tail _ hw))
    have hh : ∑ w ∈ Z, ((v::zs).count w:ℝ)*pweight w =
        ∑ w ∈ Z, (zs.count w:ℝ)*pweight w + if v ∈ Z then pweight v else 0 := by
      simp only [List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,sum_add_distrib]
      congr 1
      have hi : ∀ w, ((↑(if v=w then 1 else 0 : ℕ)):ℝ)*pweight w =
          if v=w then pweight w else 0 := by
        intro w;split <;> simp
      simp only [hi,sum_ite_eq]
    rw [hh,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons, add_sub_add_comm,Complex.add_re,canonical_re h0]
    split <;> linarith [pweight_nonneg v]

lemma infinite_poisson (Z : Finset ℂ) (a : ℕ → ℂ) (ha : ∀ i, (a i).re = 1/2)
    (hfin : ∀ R : ℝ, {i | ‖a i‖ ≤ R}.Finite)
    (hsum : Summable fun i => ‖a i‖^(-2:ℝ)) :
    2*(∑ w ∈ Z, ({i | a i = w}.ncard:ℝ)*pweight w) ≤
      ((∑' i, canonical 2 (a i)) - ∑' i, canonical (-1) (a i)).re := by
  have h1 : Summable fun i => canonical 2 (a i) :=
    Summable.of_norm_bounded (hsum.mul_left 2) (fun i => canonical_bound (ha i) (.inl rfl))
  have h2 : Summable fun i => canonical (-1) (a i) :=
    Summable.of_norm_bounded (hsum.mul_left 2) (fun i => canonical_bound (ha i) (.inr rfl))
  have h3 := h1.sub h2
  rw [← h1.tsum_sub h2,Complex.re_tsum h3]
  simp only [canonical_re (ha _)]
  have hs : Summable fun i => 2*pweight (a i) := by
    have hv := (Complex.hasSum_re h3.hasSum).summable
    simpa only [canonical_re (ha _)] using hv
  have hf (w : ℂ) : {i | a i = w}.Finite :=
    (hfin ‖w‖).subset fun i hi => by simp only [Set.mem_ofPred_eq] at hi ⊢;rw [hi]
  let f := fun w => (hf w).toFinset
  have he (w : ℂ) (i : ℕ) : i ∈ f w ↔ a i = w := by simp [f]
  have hdis : (↑Z : Set ℂ).PairwiseDisjoint f := by
    intro v _ w _ hne
    rw [Function.onFun,disjoint_left]
    exact fun i hi hj => hne (((he v i).mp hi).symm.trans ((he w i).mp hj))
  refine le_trans ?_ (hs.sum_le_tsum (Z.biUnion f) (fun i _ =>
    mul_nonneg (by norm_num) (pweight_nonneg _)))
  rw [sum_biUnion hdis,Finset.mul_sum]
  refine sum_le_sum fun w _ => le_of_eq ?_
  calc
    _ = ∑ _i ∈ f w, 2*pweight w := by
      rw [sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ (hf w)]
      dsimp [f];ring
    _ = _ := sum_congr rfl fun i hi => by rw [(he w i).mp hi]

theorem tariff_mono {q d : ℕ} (hq : 2 ≤ q) (hd : q ∣ d) (hd' : 3 ≤ d) :
    tariff q ≤ tariff d := by
  unfold tariff
  linarith only [price_jump hq hd hd']

theorem tariff_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ tariff q := by
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ q by exact_mod_cast hq)
  have h₂ : rebate q ≤ 0.4 := by unfold rebate; split_ifs <;> norm_num
  unfold tariff
  linarith [Real.log_two_gt_d9]

lemma low_point {w : ℂ} (h : w.re = 1/2) :
    1 / ‖w‖ ≤ 1 / 16 + 2.91*pweight w := by
  have hr : 1/2 ≤ ‖w‖ := h ▸ Complex.re_le_norm w
  have hp : 0 < ‖w‖ := by linarith
  have h2 : 0 < ‖w‖^2+2 := by positivity
  have hh := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ (‖w‖-7.75)^2 + 4.0275 by positivity)
  unfold pweight
  field_simp
  nlinarith only [hh]

lemma low_sum (Z : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ w ∈ Z, 0 ≤ m w)
    (hw : ∀ w ∈ Z, w.re = 1/2)
    {q : ℕ} (hcap : ∑ w ∈ Z, m w*pweight w ≤ tariff q) :
    ∑ w ∈ Z, m w/‖w‖ ≤ (∑ w ∈ Z, m w)/16 + 2.91*tariff q := by
  have h₁ : ∑ w ∈ Z, m w / ‖w‖ ≤ ∑ w ∈ Z, (m w/16 + 2.91*(m w*pweight w)) := by
    refine sum_le_sum fun w h => ?_
    have h₂ := mul_le_mul_of_nonneg_left (low_point (hw w h)) (hm w h)
    rw [mul_add,mul_one_div,mul_one_div,mul_left_comm _ (2.91:ℝ)] at h₂
    exact h₂
  rw [sum_add_distrib,←Finset.mul_sum,← Finset.sum_div] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap (by norm_num)))

open AnalyticNumberTheory.DirichletLFunctions

def Nonvanishing := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0

theorem critical_poisson (hgrh : Nonvanishing) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    (Z : Finset ℂ) (hZ : ∀ w ∈ Z, w ∈ CriticalStripZerosL χ) :
    ∑ w ∈ Z, (analyticOrderNatAt χ.LFunction w : ℝ)*pweight w ≤ tariff q := by
  have hne := isPrimitive_ne_one hχ hq
  have hyp (z : ℂ) (hz : z ∈ CriticalStripZerosL χ) : z.re = 1/2 :=
    GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ hz.1 hz.2.1 hz.2.2
  have hc (z : ℂ) (hz : z ∈ Z) : z ≠ 0 := by
    intro he
    have h := (hZ z hz).1
    rw [he] at h
    norm_num at h
  have ident (z : ℂ) (hz : z ∈ Z) : analyticOrderNatAt χ.LFunction z =
      analyticOrderNatAt χ.completedLFunction z :=
    analyticOrderNatAt_LFunction_eq_completedLFunction χ (hZ z hz).1 (.inl hne)
  have plus : χ.completedLFunction 2 ≠ 0 := by
    rw [Ne,completedLFunction_eq_zero_iff_criticalStrip hχ hq]
    intro h
    have hh := h.2.1
    norm_num at hh
  have minus : χ.completedLFunction (-1) ≠ 0 := by
    rw [Ne,completedLFunction_eq_zero_iff_criticalStrip hχ hq]
    intro h
    have hh := h.1
    norm_num at hh
  have price₂ := total_price hχ hne
  rw [logDeriv_apply,logDeriv_apply] at price₂
  rcases hadamard_logDeriv_completedLFunction hχ hq with
    ⟨zs,A,B,hm,hcount,_,hD⟩ | ⟨a,A,B,hm,hfin,hcount,hsum,_,hD⟩
  · have he := finite_poisson Z zs (fun w hw => hyp w (hm w hw))
    rw [hD 2 (by norm_num) plus,hD (-1) (by norm_num) minus,add_sub_add_left_eq_sub] at price₂
    have heq : ∑ w ∈ Z, (analyticOrderNatAt χ.LFunction w : ℝ)*pweight w =
        ∑ w ∈ Z, (zs.count w:ℝ)*pweight w :=
      sum_congr rfl fun w hw => by rw [ident w hw,hcount w (hc w hw)]
    rw [heq]
    exact le_of_mul_le_mul_left (he.trans price₂) (by norm_num)
  · have he := infinite_poisson Z a (fun i => hyp _ (hm i)) hfin hsum
    rw [hD 2 (by norm_num) plus,hD (-1) (by norm_num) minus,add_sub_add_left_eq_sub] at price₂
    have heq : ∑ w ∈ Z, (analyticOrderNatAt χ.LFunction w : ℝ)*pweight w =
        ∑ w ∈ Z, ({i | a i = w}.ncard:ℝ)*pweight w :=
      sum_congr rfl fun w hw => by rw [ident w hw,hcount w (hc w hw)]
    rw [heq]
    exact le_of_mul_le_mul_left (he.trans price₂) (by norm_num)

theorem critical_low (hgrh : Nonvanishing) {q d : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    (hd : 3 ≤ d) (hdq : q ∣ d)
    (Z : Finset ℂ) (hZ : ∀ w ∈ Z, w ∈ CriticalStripZerosL χ) :
    ∑ w ∈ Z, (analyticOrderNatAt χ.LFunction w : ℝ)/‖w‖ ≤
      (∑ w ∈ Z, (analyticOrderNatAt χ.LFunction w : ℝ))/16 + 2.91*tariff d := by
  apply low_sum Z _ (fun _ _ => Nat.cast_nonneg _)
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := hZ w hw
    exact GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ h₁ h₂ h₃
  · exact (critical_poisson hgrh hχ hq Z hZ).trans (tariff_mono hq hdq hd)

end
end G018Tail65
