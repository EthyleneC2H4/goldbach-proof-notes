import Conjectures.Goldbach.BmorPsiPerQSmall.InfiniteRange

/-!
BMOR Theorem 1.1 for the whole upper range from 640 billion onward.
Use the low-zero proof and truncate the smoothing width at sqrt(x)/128.
OpenAI GPT-6 and Codex.
-/
namespace G018Uniform
noncomputable section
open Finset G018Tail65 Conjectures.Goldbach.GmUnsmoothPsiApAux
def tiny : Finset ℕ := {2,3,5,7}

lemma small_prime {p : ℕ} (hp : p.Prime) (h : p ∉ tiny) : 11 ≤ p := by
  have ht := hp.two_le
  by_contra! h'
  interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp | exact h (by decide)

private lemma prodLow (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p ∈ s, 1 ≤ f p) :
    1 ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact one_le_mul_of_one_le_of_one_le (h _ (mem_insert_self _ _))
      (ih fun q hq => h _ (mem_insert_of_mem hq))

private lemma prodHigh (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1) :
    (∏ p ∈ s, f p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    obtain ⟨hl,hu⟩ := h p (mem_insert_self _ _)
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => h _ (mem_insert_of_mem hq)) hl).trans
      (by simpa using hu)

lemma product_min {n : ℕ} (f : ℕ → ℚ)
    (h : ∀ p ∈ tiny, 0 ≤ f p ∧ f p ≤ 1)
    (h' : ∀ p : ℕ, 11 ≤ p → 1 ≤ f p) :
    ∏ p ∈ tiny, f p ≤ ∏ p ∈ n.primeFactors, f p := by
  let u := n.primeFactors ∩ tiny
  have hu : u ⊆ tiny := inter_subset_right
  have hv : u ⊆ n.primeFactors := inter_subset_left
  have hn : 0 ≤ ∏ p ∈ u, f p := prod_nonneg fun p hp => (h p (hu hp)).1
  have hl := prodHigh (tiny \ u) f (fun p hp => h p (mem_sdiff.mp hp).1)
  have hr : 1 ≤ ∏ p ∈ n.primeFactors \ u, f p := by
    apply prodLow
    intro p hp
    obtain ⟨hm,he⟩ := mem_sdiff.mp hp
    exact h' p (small_prime (Nat.mem_primeFactors.mp hm).1 fun h₀ => he (mem_inter.mpr ⟨hm,h₀⟩))
  rw [← prod_sdiff hu,← prod_sdiff hv]
  exact mul_le_mul_of_nonneg_right (hl.trans hr) hn

theorem card_bound {n : ℕ} (hp : 0 < n) (hu : n ≤ 10000) : n.primeFactors.card ≤ 5 := by
  have hh := product_min (n:=n) (fun p => (p:ℚ)/11)
    (by intro p h; simp [tiny] at h; rcases h with rfl|rfl|rfl|rfl <;> norm_num)
    (by intro p h;rw [le_div_iff₀ (by norm_num),one_mul];exact_mod_cast h)
  rw [prod_div_distrib,prod_const] at hh
  have h1 : (∏ p ∈ tiny, (p:ℚ)) = 210 := by norm_num [tiny]
  have h2 : tiny.card = 4 := by decide
  rw [h1,h2,prod_div_distrib,prod_const] at hh
  have hq : (∏ p ∈ n.primeFactors, (p:ℚ)) ≤ 10000 := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd n)).trans hu
  by_contra! he
  have ht : (11:ℚ)^6 ≤ 11^n.primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) he
  rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hh
  linarith only [ht,hh,hq]

theorem phi_bound {n : ℕ} (hp : 0 < n) (hu : n ≤ 10000) : 16*n ≤ 77*n.totient := by
  have h₁ := product_min (n:=n) (fun p => (11/10:ℚ)*(1-(p:ℚ)⁻¹))
    (by intro p h; simp [tiny] at h; rcases h with rfl|rfl|rfl|rfl <;> norm_num)
    (by
      intro p h
      have hp' : (11:ℚ) ≤ p := by exact_mod_cast h
      have hi : (p:ℚ)⁻¹ ≤ 11⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp'
      linarith only [hi])
  have hh : (∏ p ∈ tiny, (11/10:ℚ)*(1-(p:ℚ)⁻¹)) = (11/10:ℚ)^5*(16/77) := by
    norm_num [tiny]
  rw [hh,prod_mul_distrib,prod_const] at h₁
  have hi := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) n)
  rw [mul_comm ((11/10:ℚ)^n.primeFactors.card),← mul_assoc _ _ ((11/10:ℚ)^n.primeFactors.card),
      ← Nat.totient_eq_mul_prod_factors] at hi
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 11/10) (card_bound hp hu))
    (Nat.cast_nonneg (α:=ℚ) n.totient)
  have hh' : (16:ℚ)*n ≤ 77*n.totient := by linarith only [hi,ht]
  exact_mod_cast hh'

lemma missing_factor {n : ℕ} (h : ¬6 ∣ n) :
    ∃ p, (p = 2 ∨ p = 3) ∧ p ∉ n.primeFactors := by
  by_cases h₂ : 2 ∣ n
  · exact ⟨3,Or.inr rfl,fun he => by have := (Nat.mem_primeFactors.mp he).2.1;omega⟩
  · exact ⟨2,Or.inl rfl,fun he => h₂ (Nat.mem_primeFactors.mp he).2.1⟩

theorem phi_without_six {n : ℕ} (hp : 0 < n) (hu : n ≤ 10000) (h : ¬6 ∣ n) :
    5*n ≤ 18*n.totient := by
  obtain ⟨k,hk,hm⟩ := missing_factor h
  let f (p : ℕ) : ℚ := if p=k then 1 else 11/10*(1-(p:ℚ)⁻¹)
  have h₁ := product_min (n:=n) f (by
      intro p hh
      dsimp [f]
      split
      · norm_num
      · simp [tiny] at hh
        rcases hh with rfl|rfl|rfl|rfl <;> norm_num)
    (by
      intro p hh
      have hp' : (11:ℚ) ≤ p := by exact_mod_cast hh
      have hi : (p:ℚ)⁻¹ ≤ 11⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp'
      dsimp [f]
      rw [ite_eq_right (by omega : p ≠ k)]
      linarith only [hi])
  have h₂ : (11/10:ℚ)^5*(5/18) ≤ ∏ p ∈ tiny, f p := by
    rcases hk with rfl|rfl <;> norm_num [tiny,f]
  have he : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors, (11/10:ℚ)*(1-(p:ℚ)⁻¹) := by
    refine prod_congr rfl fun p h₃ => ?_
    exact ite_eq_right (show p ≠ k from fun h' => hm (h' ▸ h₃))
  rw [he,prod_mul_distrib,prod_const] at h₁
  have hi := mul_le_mul_of_nonneg_left (h₂.trans h₁) (Nat.cast_nonneg (α:=ℚ) n)
  rw [mul_comm ((11/10:ℚ)^n.primeFactors.card),← mul_assoc _ _ ((11/10:ℚ)^n.primeFactors.card),
      ← Nat.totient_eq_mul_prod_factors] at hi
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 11/10) (card_bound hp hu))
    (Nat.cast_nonneg (α:=ℚ) n.totient)
  have hh' : (5:ℚ)*n ≤ 18*n.totient := by linarith only [hi,ht]
  exact_mod_cast hh'
lemma log_u_small {d : Nat} (hd : 3 ≤ d) (hu : d ≤ 10000) :
    0 ≤ Real.log (d:ℝ) ∧ Real.log (d:ℝ) ≤ 9.22 := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h := Real.log_le_log (by linarith : (0:ℝ) < d)
    (show (d:ℝ) ≤ 10^4 by norm_num;exact_mod_cast hu)
  rw [Real.log_pow,Real.log_ten_eq] at h
  norm_num at h
  exact ⟨Real.log_nonneg h1,by linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]⟩

lemma log256 : 5 ≤ Real.log 256 ∧ Real.log 256 ≤ 5.55 := by
  rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow];norm_num
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma rem_le {u U : ℝ} (hu : u ≤ 9.22) (hU : 256 ≤ U) :
    (0.35*u+6.5+0.35*(Real.log U+1/3))/U ≤ 0.05 := by
  have hp : 0 < U := by linarith
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < U/256)
  rw [Real.log_div hp.ne' (by norm_num)] at he
  rw [div_le_iff₀ hp]
  linarith only [he,hu,hU,log256.2]

set_option maxHeartbeats 4500000 in
lemma price_hi {d : Nat} (hd : 3 ≤ d) (hu : d ≤ 10000) {U : ℝ} (hU : 256 ≤ U) :
    price12 d U + zeroSumPart3 d U + 0.002 ≤
      major (Real.log U) (Real.log d) (rebate d)+0.04 := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₀ := log_u_small hd hu
  have ha : 2.7725 ≤ Real.log 16 ∧ Real.log 16 ≤ 2.7726 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow];norm_num
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have hz : 0.3183 ≤ 1/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d4])
  have hz' : 1/Real.pi ≤ 0.3184 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  have he := major_bound hz hz' ha.1 ha.2 log_two_pi_e_bounds.1 log_two_pi_e_bounds.2
    (Real.log_nonneg (by linarith : 1 ≤ U)) h₀.1 (rebate d)
  unfold price12 zeroSumPart3 tariff
  rw [Real.log_div hd0.ne' (by positivity),show 3/(2*Real.pi) = 1.5*(1/Real.pi) by ring]
  linarith only [he,rem_le h₀.2 hU]

lemma rebate_nn (n : Nat) : 0 ≤ rebate n := by
  unfold rebate;split_ifs <;> norm_num

lemma rounded {t u v L r : ℝ} (ht : 5 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 9.22)
    (hs : t+u ≤ L/2+v) :
    major t u r + 0.04 ≤ 0.1592*(L/2+v)^2 - 0.424*(L/2+v) + 4.54 - 2.91*r := by
  have hlt : 0 ≤ t := by linarith
  have hq : -0.1592*u^2+1.498*u ≤ 3.53 := by
    nlinarith only [sq_nonneg (u-1.498/(2*0.1592))]
  have hh : 0 ≤ 0.1592*((L/2+v)+(t+u))-0.424 := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hs) hh
  have he := mul_le_mul_of_nonneg_left hu' hlt
  unfold major
  linarith only [hp,hq,he,hu,hlt]

lemma no_six {t u L : ℝ} (ht : 5 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 9.22)
    (hL : 27.18 ≤ L) (hs : t+u ≤ L/2+0.60) (r : ℝ) (hr : 0 ≤ r) :
    major t u r + 0.04 ≤ 0.0417*L^2 := by
  refine (rounded ht hu hu' hs).trans ?_
  nlinarith only [hr,hL,sq_nonneg (L-27.18)]

lemma with_six {t u L : ℝ} (ht : 5 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 9.22)
    (hL : 27.18 ≤ L) (hs : t+u ≤ L/2+0.88) (r : ℝ) (hr : 0.34 ≤ r) :
    major t u r + 0.04 ≤ 0.0417*L^2 := by
  refine (rounded ht hu hu' hs).trans ?_
  nlinarith only [hr,hL,sq_nonneg (L-27.18)]

lemma fixed_width {u L : ℝ} (hu : u ≤ 9.22) (hL : 27.18 ≤ L)
    (r : ℝ) (hr : 0 ≤ r) :
    major (Real.log 256) u r + 0.04 ≤ 0.0417*L^2 := by
  have ht := log256
  have hm := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ Real.log 256)
  have hb := mul_nonneg (by linarith : 0 ≤ Real.log 256) (sub_nonneg.mpr ht.2)
  unfold major
  nlinarith only [hm,hb,ht.2,hr,hL,hu,sq_nonneg (L-27.18)]
lemma factor77 : Real.log ((77:ℝ)/32) ≤ 0.88 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(77/32)/(12/5))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num : (12:ℝ) ≠ 0)
    (by norm_num),show (12:ℝ) = 3*(2*2) by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)] at he
  linarith [Real.log_three_lt_d9,Real.log_two_lt_d9,Real.log_five_gt_d9]

lemma factor9 : Real.log ((9:ℝ)/5) ≤ 0.60 := by
  rw [Real.log_div (by norm_num) (by norm_num),show (9:ℝ) = 3*3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9,Real.log_five_gt_d9]

def width (d : ℕ) (Y : ℝ) := min (4 * d.totient : ℝ) (Y/128)

lemma width_size {d : ℕ} (hd : 3 ≤ d) {Y : ℝ} (hY : 800000 ≤ Y) :
    2 ≤ width d Y ∧ width d Y/Y ≤ 1/128 ∧ width d Y ≤ 4*d.totient := by
  have h : (1:ℝ) ≤ d.totient := by
    exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (by omega))
  have hp : 0 < Y := by linarith
  exact ⟨le_min (by linarith) (by linarith), (div_le_iff₀ hp).mpr
    ((min_le_right _ _).trans (by linarith)),min_le_left _ _⟩

set_option maxHeartbeats 4500000 in
lemma priced {d : ℕ} (hd : 3 ≤ d) (hu : d ≤ 10000)
    {x : ℝ} (hx : 0 < x) (hL : 27.18 ≤ Real.log x) (hY : 800000 ≤ Real.sqrt x) :
    priceTotal d (2/(width d (Real.sqrt x)/Real.sqrt x)) ≤ 0.0417*(Real.log x)^2 := by
  let Y := Real.sqrt x
  let U := 2/(width d Y/Y)
  have hD : 0 < d := by omega
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hD
  have hd' : (0:ℝ) < d := by positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hw := width_size hd hY
  have hw' : 0 < width d Y := lt_of_lt_of_le (by norm_num) hw.1
  have hU : 256 ≤ U := (le_div_iff₀ (div_pos hw' hy)).mpr (by unfold Y;linarith [hw.2.1])
  have ht : 5 ≤ Real.log U := log256.1.trans (Real.log_le_log (by norm_num) hU)
  have ht' := log_u_small hd hu
  apply max_le (by positivity)
  apply le_trans (price_hi hd hu hU)
  rcases le_total (4*d.totient:ℝ) (Y/128) with hm|hm
  · have hp : Real.log U + Real.log d =
        Real.log x/2 + Real.log ((d:ℝ)/(2*d.totient)) := by
      unfold U width
      rw [min_eq_left hm,show 2/(4*(d.totient:ℝ)/Y)= Y/(2*d.totient) by field_simp;ring,
        Real.log_div hy.ne' (by positivity),Real.log_div hd'.ne' (by positivity)]
      unfold Y
      rw [Real.log_sqrt hx.le];ring
    by_cases he : 6 ∣ d
    · have hrs : 0.34 ≤ rebate d := by
        have hl : 2 ∣ d := by omega
        have h₃ : 3 ∣ d := by omega
        rw [rebate,ite_eq_left hl, ite_eq_left h₃];split <;> norm_num
      refine with_six ht ht'.1 ht'.2 hL ?_ _ hrs
      rw [hp]
      apply add_le_add le_rfl
      refine (Real.log_le_log (by positivity) ?_).trans factor77
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm' : (16:ℝ)*d ≤ 77*d.totient := by exact_mod_cast phi_bound hD hu
      linarith
    · refine no_six ht ht'.1 ht'.2 hL ?_ _ (rebate_nn _)
      rw [hp]
      apply add_le_add le_rfl
      refine (Real.log_le_log (by positivity) ?_).trans factor9
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm' : (5:ℝ)*d ≤ 18*d.totient := by exact_mod_cast phi_without_six hD hu he
      linarith
  · have he : U = 256 := by unfold U width;rw [min_eq_right hm];field_simp;ring
    rw [he]
    exact fixed_width ht'.2 hL _ (rebate_nn _)
set_option maxHeartbeats 4500000 in
lemma bounds_uniform {P L δ u v m Y c : ℝ} (_hc : 2 ≤ c) (hc' : c ≤ 4*m) (hP : P ≤ 0.0417*L^2)
    (hL : 27.18 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/128)
    (hu : u ≤ 9.22) (hv : v ≤ 9.22) (hm : 1 ≤ m) (hY : 800000 ≤ Y) :
    ((m-1)/m)*((1+δ^2/8)*P + extra u v L δ/Y) + (1/m)*L^2/(8*Real.pi) +
      (1/m)*(v/Real.log 2)*L/Y + c/m ≤ 0.0419*L^2+4.04 ∧
    ((m-1)/m)*(Real.exp (δ/2)*(1+δ^2/8)*P + extra u v L δ/Y) +
      (1/m)*Real.exp δ*(L+2*δ)^2/(8*Real.pi) + (c/m)*(1+1.2*δ) ≤
       0.0419*L^2+4.04 := by
  have hp : 0 < L := by linarith
  have hy : 0 < Y := by linarith
  have hm' : 0 < m := by linarith
  have hd : Real.exp δ ≤ 1.008 := (exp_u hδ (by linarith)).trans (by linarith)
  have he : Real.exp (δ/2) ≤ 1.00395 :=
    (exp_u (by linarith : 0 ≤ δ/2) (by linarith)).trans (by linarith)
  have hf : 1+δ^2/8 ≤ 1.00001 := by nlinarith
  have hg : Real.exp (δ/2)*(1+δ^2/8) ≤ 1.004 :=
    (mul_le_mul he hf (by positivity) (by norm_num)).trans (by norm_num)
  have hlo : (1+δ^2/8)*P ≤ 1.004*(0.0417*L^2) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hhi : Real.exp (δ/2)*(1+δ^2/8)*P ≤ 1.004*(0.0417*L^2) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have hv' : v/Real.log 2 ≤ 14 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith [Real.log_two_gt_d9])
  have small : 24*L/Y ≤ 0.00001*L^2 := by
    rw [div_le_iff₀ hy]
    have h1 := mul_le_mul_of_nonneg_left hY (sq_nonneg L)
    nlinarith only [hL,h1]
  have h₃ : extra u v L δ/Y ≤ 0.00001*L^2 := by
    have h := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ L+2*δ)
    apply le_trans _ small
    apply div_le_div_of_nonneg_right _ hy.le
    unfold extra;linarith
  have h₄ : (1/m)*(v/Real.log 2)*L/Y ≤ 0.00001*L^2 := by
    have ht := (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 1/m)).trans
      (show 1/m*14 ≤ 14 by rw [div_mul_eq_mul_div,div_le_iff₀ hm'];linarith)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 1/m*(v/Real.log 2) ≤ 24)
        hp.le) hy.le).trans small
  have h₅ : L^2 / (8*Real.pi) ≤ 0.04188*L^2 := by
    rw [div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg L),sq_nonneg L]
  have h₆ : Real.exp δ*(L+2*δ)^2/(8*Real.pi) ≤ 0.04188*L^2 := by
    have h := mul_le_mul hd (pow_le_pow_left₀ (by positivity)
      (by linarith : L+2*δ ≤ 1.001*L) 2) (sq_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg L),h,sq_nonneg L]
  have hfrac : c/m ≤ 4 := (div_le_iff₀ hm').mpr hc'
  have hmul : c/m*(1+1.2*δ) ≤ 4.04 :=
    (mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ 1+1.2*δ)).trans (by linarith)
  constructor
  · have h := mix hm (show (1+δ^2/8)*P + extra u v L δ/Y ≤ 0.04188*L^2 by
      linarith only [hlo,h₃,sq_nonneg L]) h₅
    rw [← mul_div_assoc (1/m) (L^2)] at h
    linarith only [h,h₄,sq_nonneg L,hfrac]
  · have h := mix hm (show Real.exp (δ/2)*(1+δ^2/8)*P + extra u v L δ/Y ≤ 0.04188*L^2 by
      linarith only [hhi,h₃,sq_nonneg L]) h₆
    rw [← mul_div_assoc (1/m) (Real.exp δ * _),← mul_assoc (1/m)] at h
    linarith only [h,hmul,sq_nonneg L]
lemma mark_log : 27.18 ≤ Real.log 640000000000 ∧ Real.log 640000000000 ≤ 27.19 := by
  rw [show (640000000000:ℝ) = 2^6*10^10 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Real.log_pow,Real.log_ten_eq]
  norm_num
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_five_gt_d9,Real.log_five_lt_d9]

lemma large_log {x : ℝ} (hx : 640000000000 ≤ x) : 27.18 ≤ Real.log x :=
  mark_log.1.trans (Real.log_le_log (by norm_num) hx)

set_option maxHeartbeats 4500000 in
lemma margin_uniform {x : ℝ} (hx : 640000000000 ≤ x) :
    Real.sqrt x * (0.0419*(Real.log x)^2+4.04) < x/(840*Real.log x) := by
  let t := Real.log x - Real.log 640000000000
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log (by norm_num) hx)
  have hL : 0 < Real.log x := by linarith [large_log hx]
  have ht' : Real.log x ≤ 27.19+t := by unfold t;linarith only [mark_log.2]
  have hx' : 0 < x := by linarith
  have hY : 0 < Real.sqrt x := by positivity
  have hE : Real.sqrt x = 800000 * Real.exp (t/2) := by
    have hA : t/2 = Real.log (Real.sqrt x) - Real.log 800000 := by
      have hh : Real.log 640000000000 = 2*Real.log 800000 := by
        rw [show (640000000000:ℝ) = 800000^2 by norm_num,Real.log_pow];norm_num
      unfold t
      rw [hh,Real.log_sqrt hx'.le];ring
    rw [hA,Real.exp_sub,Real.exp_log hY,Real.exp_log (by norm_num)]
    ring
  have hE' : (1+t/6)^3 ≤ Real.exp (t/2) := by
    rw [show t/2 = ↑(3:ℕ)*(t/6) by push_cast;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t/6)]) 3
  have hB : (0.0419*Real.log x^2+4.04)*(840*Real.log x) < Real.sqrt x := by
    calc
      _ ≤ (0.0419*(27.19+t)^2+4.04)*(840*(27.19+t)) := by gcongr
      _ < 800000*(1+t/6)^3 := by linarith only [ht,sq_nonneg t,pow_nonneg ht 3]
      _ ≤ _ := by rw [hE];linarith only [hE']
  rw [lt_div_iff₀ (by positivity : 0 < 840*Real.log x),mul_assoc]
  exact (mul_lt_mul_of_pos_left hB hY).trans_eq (Real.mul_self_sqrt hx'.le)

set_option maxHeartbeats 4500000 in
theorem full_tail (h : Nonvanishing)
    (d a : ℕ) (x : ℝ) (hd : 3 ≤ d) (hu : d ≤ 10000) (ha : a.Coprime d)
    (hx : 640000000000 ≤ x) :
    |G018AP.mass d a ⌊x⌋₊ - x/d.totient| < x/(840*Real.log x) := by
  let Y := Real.sqrt x
  let m : ℝ := d.totient
  let c := width d Y
  let δ := c/Y
  have hy : 800000 ≤ Y := Real.le_sqrt_of_sq_le (by linarith)
  have hy' : 0 < Y := by linarith
  have hm : 1 ≤ m := by unfold m;exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (by omega))
  obtain ⟨hw,hδ',hw'⟩ := width_size hd hy
  have hcp : 0 < c := lt_of_lt_of_le (by norm_num) hw
  have hδ : 0 < δ := by unfold δ; positivity
  have hY : (d:ℝ)<Real.sqrt x :=
    lt_of_le_of_lt (show (d:ℝ) ≤ 10000 by exact_mod_cast hu) (by linarith)
  have hp := priced hd hu (by linarith : 0 < x) (large_log hx) hy
  have hv := (log_u_small hd hu).2
  have hu' : Real.log (qmaxNat d:ℝ) ≤ 9.22 :=
    (Real.log_le_log (by unfold qmaxNat;split <;> norm_cast <;> omega)
      (show (qmaxNat d:ℝ) ≤ d by unfold qmaxNat;split <;> norm_cast <;> omega)).trans hv
  have hb := bounds_uniform hw hw' hp (large_log hx) hδ.le hδ' hu' hv hm hy
  have he' := g018_price_part2_norm_error_bound h hd ha (by linarith) hY hw
    (hδ'.trans (by norm_num))
  refine lt_of_le_of_lt ?_ (margin_uniform hx)
  rw [G018Tail65.ap_eq]
  change |psiAP x d a - x/m| ≤ _
  rw [abs_le]
  have h₁ := mul_le_mul_of_nonneg_left hb.1 hy'.le
  have h₂ := mul_le_mul_of_nonneg_left hb.2 hy'.le
  dsimp only [extra,δ,c,Y,m] at h₁ h₂ ⊢
  dsimp only at he'
  constructor <;> linarith only [h₁,h₂,he'.1,he'.2]

end
end G018Uniform
