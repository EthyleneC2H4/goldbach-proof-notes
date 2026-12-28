import APReduction

/-! Tuned explicit estimates for the two BMOR targets. OpenAI GPT-6 and Codex. -/
namespace G018Fine
noncomputable section
open Finset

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

def zeroCost (t u : ℝ) :=
  (1/Real.pi)*(t^2/2+u*t) - 0.416*t + 1.922*u + 11.232

-- With smoothing width d, the combination log(2/delta)+log(qmax d)
-- is bounded independently of the modulus. The maximum in u is quadratic.
theorem kernel_cost {t u L : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hL : 28 ≤ L)
    (h : t+u ≤ L/2+0.7) : zeroCost t u ≤ 0.0615*L^2 := by
  have hp : 1/Real.pi ≤ 1/3.14 :=
    one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d2.le
  have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ t^2/2+u*t by positivity)
  have h1 := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (L/2+0.7) + (t+u) - 6.28*0.416 by linarith)
  unfold zeroCost
  nlinarith only [he,h1,hL,sq_nonneg (u-7.34132),sq_nonneg (L-28)]

theorem exp_u {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 0.008) :
    Real.exp t ≤ 1+1.01*t := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h
  have H := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
  rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at H
  apply le_of_mul_le_mul_right _ (show 0 < -t+1 by linarith)
  refine H.trans ?_
  nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu),hl]

theorem small_exp {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 0.008) :
    Real.exp (δ/2) ≤ 1.005 ∧ Real.exp δ ≤ 1.009 ∧ 1+δ^2/8 ≤ 1.00001 := by
  refine ⟨(exp_u (by linarith : 0 ≤ δ/2) (by linarith)).trans (by linarith),
    (exp_u hd hu).trans (by linarith),?_⟩
  nlinarith only [mul_nonneg hd (sub_nonneg.mpr hu),hu]

def minor (u v L δ : ℝ) :=
  (3/2:ℝ)*(2.62*u+11.78)+0.012+5*(L+2*δ)+(v/Real.log 2)*(L+2*δ)

lemma log_ratio_cap {v : ℝ} (h : v ≤ 10) : v/Real.log 2 ≤ 15 := by
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [h,Real.log_two_gt_d9]

lemma minor_lemma {u v L δ Y : ℝ}
    (h2 : u ≤ 10) (h4 : v ≤ 10)
    (h5 : 0 ≤ δ) (h6 : δ ≤ 0.008)
    (h7 : 28 ≤ L) (h8 : 1300000 ≤ Y) (h9 : 30000 * L ≤ Y) :
    minor u v L δ / Y ≤ 0.002 ∧ v/Real.log 2 * L / Y ≤ 0.001 := by
  have hy : 0 < Y := by linarith
  have hb := mul_le_mul_of_nonneg_right (log_ratio_cap h4) (show 0 ≤ L+2*δ by linarith)
  have hc := mul_le_mul_of_nonneg_right (log_ratio_cap h4) (show 0 ≤ L by linarith)
  unfold minor
  constructor
  · rw [div_le_iff₀ hy]
    linarith only [hb,h7,h8,h9,h2,h6]
  · rw [div_le_iff₀ hy];linarith only [hc,h8,h9]

lemma principal_cap {L δ : ℝ} (h1 : 28 ≤ L) (h2 : 0 ≤ δ) (h3 : δ ≤ 0.008) :
    L^2 / (8*Real.pi) ≤ 0.05*L^2 ∧
    Real.exp δ * (L+2*δ)^2 / (8*Real.pi) ≤ 0.05*L^2 := by
  have hp : 24 ≤ 8*Real.pi := by linarith only [Real.pi_gt_d2]
  have ht : (L+2*δ)^2 ≤ (1.001*L)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h := mul_le_mul (small_exp h2 h3).2.1 ht (sq_nonneg _) (by norm_num)
  have hk := mul_le_mul_of_nonneg_left hp (show 0 ≤ 0.05*L^2 by positivity)
  constructor <;> rw [div_le_iff₀ (by positivity)] <;>
    linarith only [h,hk,sq_nonneg L]

def ELo (t u v L δ Y m d : ℝ) :=
  ((m-1)/m)*((1+δ^2/8)*zeroCost t u + minor u v L δ/Y) +
    (1/m)*L^2/(8*Real.pi) + (1/m)*(v/Real.log 2)*L/Y + d/m

def EHi (t u v L δ Y m d : ℝ) :=
  ((m-1)/m)*(Real.exp (δ/2)*(1+δ^2/8)*zeroCost t u + minor u v L δ/Y) +
    (1/m)*Real.exp δ*(L+2*δ)^2/(8*Real.pi)+(d/m)*(1+1.2*δ)

lemma combine {A D E L m : ℝ} (h1 : 1 ≤ m) (hl : 28 ≤ L)
    (ha : A ≤ 0.062*L^2) (hd : D ≤ 0.062*L^2) (he : E ≤ 5) :
    ((m-1)/m)*A + (1/m)*D + E ≤ 0.0685*L^2 := by
  have hm : 0 < m := by linarith
  have hx := mul_le_mul_of_nonneg_left ha (show 0 ≤ (m-1)/m from
    div_nonneg (sub_nonneg.mpr h1) hm.le)
  have hy := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1/m by positivity)
  have hz : (m-1)/m*(0.062*L^2)+1/m*(0.062*L^2) = 0.062*L^2 := by
    field_simp;ring
  have hL : 28^2 ≤ L^2 := pow_le_pow_left₀ (by norm_num) hl _
  linarith only [hx,hy,hz,hL,he]

theorem error_cap {t u v L δ Y m d : ℝ}
    (hm : 1 ≤ m) (hd : d/m ≤ 77/16)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 0.008)
    (hl : 28 ≤ L) (hy : 1300000 ≤ Y) (hly : 30000 * L ≤ Y)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 10) (hv' : v ≤ 10)
    (hw : t+u ≤ L/2 + 0.7) :
    ELo t u v L δ Y m d ≤ 0.0685*L^2 ∧ EHi t u v L δ Y m d ≤ 0.0685*L^2 := by
  have hP := kernel_cost ht hu hl hw
  obtain ⟨he₁,_,he₂⟩ := small_exp hδ hδ'
  obtain ⟨hm₁,hm₂⟩ := minor_lemma hu' hv' hδ hδ' hl hy hly
  obtain ⟨hc₁,hc₂⟩ := principal_cap hl hδ hδ'
  have hL : 28^2 ≤ L^2 := pow_le_pow_left₀ (by norm_num) hl _
  have lower := (mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 + δ^2/8 by positivity)).trans
    (mul_le_mul_of_nonneg_right he₂ (show 0 ≤ 0.0615*L^2 by positivity))
  have high := (mul_le_mul_of_nonneg_left hP
    (show 0 ≤ Real.exp (δ/2)*(1+δ^2/8) by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul he₁ he₂ (by positivity) (by norm_num))
      (show 0 ≤ 0.0615*L^2 by positivity))
  constructor
  · have e : ELo t u v L δ Y m d = ((m-1)/m)*((1+δ^2/8)*zeroCost t u+minor u v L δ/Y)
        + (1/m)*(L^2/(8*Real.pi)+(v/Real.log 2)*L/Y) + d/m := by unfold ELo;ring
    rw [e]
    refine combine hm hl ?_ ?_ ?_
    · linarith only [lower,hm₁,hL]
    · linarith only [hc₁,hm₂,hL]
    · linarith only [hd]
  · have e : EHi t u v L δ Y m d =
        ((m-1)/m)*(Real.exp (δ/2)*(1+δ^2/8)*zeroCost t u + minor u v L δ/Y) +
        (1/m)*(Real.exp δ*(L+2*δ)^2/(8*Real.pi))+(d/m)*(1+1.2*δ) := by unfold EHi;ring
    rw [e]
    refine combine hm hl ?_ ?_ ?_
    · linarith only [high,hm₁,hL]
    · linarith only [hc₂,hL]
    · have hh := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+1.2*δ by positivity)
      linarith only [hh,hδ']
private lemma grow {x b : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    Real.sqrt b * Real.exp ((Real.log x - Real.log b) / 2) = Real.sqrt x := by
  have h := hb.trans_le hx
  rw [←Real.exp_log (Real.sqrt_pos.mpr hb), ←Real.exp_add, Real.log_sqrt hb.le,
    show Real.log b / 2 + (Real.log x - Real.log b)/2 = Real.log x/2 by ring,
    ←Real.log_sqrt h.le, Real.exp_log (Real.sqrt_pos.mpr h)]

lemma logs10 : (2.30:ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303 := by
  rw [Real.log_ten_eq]
  constructor
  · linarith only [Real.log_two_gt_d9,Real.log_five_gt_d9]
  · linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]

def threshold : ℝ := 17*10^11

lemma start_logs : 28 ≤ Real.log threshold ∧ Real.log threshold ≤ 28.2 := by
  have h1 : 0.4 ≤ Real.log 1.7 := by
    have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / 1.7 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at t
    linarith
  have h2 : Real.log 1.7 ≤ 0.56 := by
    apply (Real.log_le_log (by norm_num) (show (1.7:ℝ) ≤ (1.056:ℝ)^10 by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.056 by norm_num)]
  rw [show threshold = (1.7:ℝ)*10^12 by unfold threshold;norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num
  constructor <;> linarith only [h1,h2,logs10.1,logs10.2]

lemma log_control {x : ℝ} (hx : threshold ≤ x) :
    28 ≤ Real.log x ∧ 1300000 ≤ Real.sqrt x ∧
    (Real.log x)^3 ≤ 0.0173*Real.sqrt x ∧ 30000*Real.log x ≤ Real.sqrt x := by
  have h0 : 0 < threshold := by unfold threshold;norm_num
  have hh := Real.log_le_log h0 hx
  have hl := start_logs.1.trans hh
  have hs : 1300000 ≤ Real.sqrt threshold := Real.le_sqrt_of_sq_le (by unfold threshold;norm_num)
  let z := (Real.log x-Real.log threshold)/6
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hh) (by norm_num)
  have hu : Real.log x ≤ 28.2*Real.exp z := by
    have he : Real.log x = Real.log threshold+6*z := by dsimp [z]; ring
    linarith only [Real.add_one_le_exp z,he,hz,start_logs.2]
  have hw : 1300000*Real.exp (3*z) ≤ Real.sqrt x := by
    rw [show 3*z = (Real.log x-Real.log threshold)/2 by dsimp [z];ring]
    exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans (grow h0 hx).le
  have hv : (Real.log x)^3 ≤ 0.0173 * Real.sqrt x := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log x) hu 3).trans ?_
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    linarith only [hw,Real.exp_pos (3*z)]
  refine ⟨hl, hs.trans (Real.sqrt_le_sqrt hx), hv,?_⟩
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2)
    (show 0 ≤ Real.log x by linarith)
  linarith only [h,hv,hl]

lemma root_comparison {x b c T : ℝ} (hb : 0 < b) (h : b ≤ x) (ht : 0 < T)
    (hc : 0 ≤ c) (h1 : 2 ≤ Real.log b) (h2 : T*Real.log b ≤ Real.sqrt b)
    (h3 : 1.323 ≤ c*T) :
    (Real.sqrt 7/2)*Real.sqrt x ≤ c*x/Real.log x := by
  have hl := Real.log_le_log hb h
  have hx := hb.trans_le h
  let z := (Real.log x-Real.log b)/2
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hv : Real.log x ≤ Real.log b * Real.exp z := by
    have he : Real.log x = Real.log b+2*z := by dsimp [z];ring
    have ht' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by linarith : 0 ≤ Real.log b)
    nlinarith only [ht',h1,hz,he]
  have hw : T*Real.log x ≤ Real.sqrt x := by
    refine (mul_le_mul_of_nonneg_left hv ht.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (grow hb h).le
  have hc' : Real.sqrt 7 / 2 ≤ c*T := le_trans
    (show Real.sqrt 7 / 2 ≤ 1.323 by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]) h3
  have hx' : 0 < Real.log x := by linarith
  rw [le_div_iff₀ hx']
  calc
    _ = (Real.sqrt 7/2*Real.log x)*Real.sqrt x := by ring
    _ ≤ (c*T*Real.log x)*Real.sqrt x := by gcongr
    _ = c*(T*Real.log x)*Real.sqrt x := by ring
    _ ≤ c*Real.sqrt x*Real.sqrt x := by gcongr
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hx.le]

theorem finite1 {x : ℝ} (hx : 2*10^9 ≤ x) :
    (Real.sqrt 7/2)*Real.sqrt x ≤ 0.00064*x/Real.log x := by
  have h : Real.log (2*10^9) ≤ 21.5 ∧ 2 ≤ Real.log (2*10^9) := by
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
    constructor <;> linarith only [logs10.1,logs10.2,Real.log_two_gt_d9,Real.log_two_lt_d9]
  refine root_comparison (by norm_num) hx (show 0 < (2070:ℝ) by norm_num)
    (by norm_num) h.2 ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_left h.1 (by norm_num: (0:ℝ) ≤ 2070)).trans ?_
  exact le_trans (by norm_num : (2070:ℝ) * 21.5 ≤ 44720)
    (Real.le_sqrt_of_sq_le (by norm_num))

theorem finite2 {x : ℝ} (hx : 8*10^8 ≤ x) :
    (Real.sqrt 7/2)*Real.sqrt x ≤ 0.00096*x/Real.log x := by
  have h : Real.log (8*10^8) ≤ 20.51 ∧ 2 ≤ Real.log (8*10^8) := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
    constructor <;> linarith only [logs10.1,logs10.2,Real.log_two_gt_d9,Real.log_two_lt_d9]
  refine root_comparison (by norm_num) hx (show 0 < (1379:ℝ) by norm_num)
    (by norm_num) h.2 ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 1379)).trans ?_
  exact le_trans (by norm_num : (1379:ℝ) * 20.51 ≤ 28284)
    (Real.le_sqrt_of_sq_le (by norm_num))

lemma delta_bound {d : ℕ} {x : ℝ} (hd : d ≤ 10000) (hx : threshold ≤ x) :
    (d:ℝ)/Real.sqrt x ≤ 0.008 := by
  have hy := (log_control hx).2.1
  rw [div_le_iff₀ (by linarith : 0 < Real.sqrt x)]
  have h : (d:ℝ) ≤ 10000 := by exact_mod_cast hd
  linarith

theorem log_arguments {x : ℝ} {d z : ℕ}
    (hl : 3 ≤ d) (hu : d ≤ 10000) (hz : 1 ≤ z) (hz' : z ≤ d)
    (hx : threshold ≤ x) :
    let t := Real.log (2 / ((d:ℝ)/Real.sqrt x))
    let u := Real.log (z:ℝ)
    0 ≤ t ∧ 0 ≤ u ∧ u ≤ 10 ∧ Real.log (d:ℝ) ≤ 10 ∧
      t+u ≤ Real.log x/2+0.7 := by
  have hx' : 0 < x := lt_of_lt_of_le (show 0 < threshold by unfold threshold;norm_num) hx
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hzz : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hu' : Real.log (z:ℝ) ≤ Real.log (d:ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hz')
  have hL : Real.log (d:ℝ) ≤ 10 := by
    refine (Real.log_le_log hd (show (d:ℝ) ≤ 10^4 by exact_mod_cast hu)).trans ?_
    rw [Real.log_pow]
    norm_num
    linarith only [logs10.2]
  refine ⟨Real.log_nonneg ?_,Real.log_nonneg hzz,hu'.trans hL,hL,?_⟩
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (delta_bound hu hx).trans (by norm_num)
  · rw [Real.log_div (by norm_num) (by positivity),Real.log_div hd.ne' (by positivity),
      Real.log_sqrt hx'.le]
    linarith only [hu',Real.log_two_lt_d9]

def normalized (x : ℝ) (d z : ℕ) (w : ℝ) : Prop :=
  let m := (d.totient:ℝ)
  let Y := Real.sqrt x
  let δ := (d:ℝ)/Y
  let t := Real.log (2/δ)
  let u := Real.log (z:ℝ)
  let v := Real.log (d:ℝ)
  let L := Real.log x
  x/m - Y*ELo t u v L δ Y m d ≤ w ∧ w ≤ x/m + Y*EHi t u v L δ Y m d

theorem normalized_bound {x w : ℝ} {d z : ℕ}
    (hl : 3 ≤ d) (hu : d ≤ 10000) (hz : 1 ≤ z) (hz' : z ≤ d)
    (hx : threshold ≤ x) (h : normalized x d z w) :
    |w - x/d.totient| ≤ Real.sqrt x * (0.0685*(Real.log x)^2) := by
  have hx' : 0 < x := lt_of_lt_of_le (show 0 < threshold by unfold threshold;norm_num) hx
  have hdp : 0 < d := by omega
  have hmp := Nat.totient_pos.mpr hdp
  have hm : (1:ℝ) ≤ d.totient := by exact_mod_cast hmp
  have hh : (d:ℝ)/d.totient ≤ 77/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (16:ℝ)]
    exact_mod_cast phi_bound hdp hu
  obtain ⟨hL,hY,_,hly⟩ := log_control hx
  obtain ⟨ht,hz1,hz2,hv,htz⟩ := log_arguments hl hu hz hz' hx
  obtain ⟨h1,h2⟩ := error_cap hm hh (by positivity) (delta_bound hu hx)
    hL hY hly ht hz1 hz2 hv htz
  have hLo := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
  have hHi := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg x)
  rw [abs_le]
  constructor <;> linarith only [hLo,hHi,h.1,h.2]

lemma turn_log {x : ℝ} (hx : 1 < x) {a : ℝ}
    (h : (Real.log x)^3 ≤ a*Real.sqrt x) :
    Real.sqrt x*(0.0685*(Real.log x)^2) ≤ (0.0685*a)*x/Real.log x := by
  have hx' : 0 < x := by linarith
  rw [le_div_iff₀ (Real.log_pos hx)]
  calc
    _ = (0.0685*Real.sqrt x)*(Real.log x)^3 := by ring
    _ ≤ (0.0685*Real.sqrt x)*(a*Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_mul_mul_comm,Real.mul_self_sqrt hx'.le]

theorem at_1700 {x : ℝ} (hx : threshold ≤ x) :
    Real.sqrt x*(0.0685*(Real.log x)^2) < x/(840*Real.log x) := by
  have h : 1 < x := lt_of_lt_of_le (show 1 < threshold by unfold threshold;norm_num) hx
  have he := turn_log h (log_control hx).2.2.1
  apply lt_of_le_of_lt he
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos h
  rw [div_lt_div_iff₀ hl (by positivity)]
  nlinarith only [mul_pos hx' hl]

open G018AP G018Tail

def Tail : Prop := ∀ (d a : ℕ) (x : ℝ), 3 ≤ d → d ≤ 10000 → a.Coprime d →
  threshold ≤ x → |mass d a ⌊x⌋₊ - x/d.totient| ≤ Real.sqrt x * (0.0685*(Real.log x)^2)

def Medium : Prop := ∀ d a : ℕ, ∀ x : ℝ, 106 ≤ d → d ≤ 10000 → a.Coprime d →
    8*10^9 ≤ x → x < threshold → |mass d a ⌊x⌋₊ - x/d.totient| < x/(840*Real.log x)

def Stronger : Prop := ∀ d a : ℕ, ∀ x : ℝ, 3 ≤ d → d ≤ 105 → a.Coprime d →
    2*10^9 ≤ x → |mass d a ⌊x⌋₊ - x/d.totient| ≤ 0.00064*x/Real.log x

def Earlier : Prop := ∀ d a : ℕ, ∀ x : ℝ, 3 ≤ d → d ≤ 105 → a.Coprime d →
    8*10^8 ≤ x → |mass d a ⌊x⌋₊ - x/d.totient| ≤ 0.00096*x/Real.log x

theorem at_10000 {x : ℝ} (hx : 10^13 ≤ x) :
    Real.sqrt x * (0.0685*(Real.log x)^2) ≤ 0.00064*x/Real.log x := by
  have h : 1 < x := by linarith
  have hx' : 0 < x := by linarith
  refine (turn_log h (large_log hx).2).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx'.le)
    (Real.log_pos h).le

theorem strong_consequence (ht : Tail) (hc : APRange (10^13) (Real.sqrt 7/2)) : Stronger := by
  intro d a x hl hu ha hx
  rcases le_total x (10^13) with h|h
  · exact (range_cast hc hl hu ha (by linarith) (by exact_mod_cast h)).trans (finite1 hx)
  · exact (ht d a x hl (by omega) ha (by unfold threshold;linarith)).trans (at_10000 h)

theorem early_consequence (ht : Tail) (hc : APRange (10^13) (Real.sqrt 7/2)) : Earlier := by
  intro d a x hl hu ha hx
  rcases le_total x (10^13) with h|h
  · exact (range_cast hc hl hu ha (by linarith) (by exact_mod_cast h)).trans (finite2 hx)
  · have h1 := strong_consequence ht hc d a x hl hu ha (by linarith)
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
      (Real.log_pos (by linarith)).le

theorem small (h : Earlier) : SmallQ := by
  unfold SmallQ
  intro ψ d a x hl hu ha hx
  rw [show (9600:ℝ)/10^7 = 0.00096 by norm_num]
  exact h d a x hl hu ha (by linarith)

theorem blanket_reduction (ht : Tail) (hs : SmallQ) : Blanket ↔ Medium := by
  constructor
  · exact fun h d a x h1 h2 ha hl _ => h d a x (by omega) h2 ha hl
  · intro h
    unfold Blanket
    intro ψ d a x hl hu ha hx
    rcases le_or_gt d 105 with h'|h'
    · exact small_blanket hs d a x hl h' ha hx
    rcases lt_or_ge x threshold with h₁|h₁
    · exact h d a x h' hu ha hx h₁
    · exact lt_of_le_of_lt (ht d a x hl hu ha h₁) (at_1700 h₁)

theorem consequences (ht : Tail) (h₀ : ReducedCheck (10^6) (Real.sqrt 7/2))
    (hb : Blocks (10^13) (1322875/1000000)) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
      BMOR ∧ Stronger ∧ Earlier ∧ SmallQ ∧ (Blanket ↔ Medium) := by
  have hs := extended_sharp (by decide : 10^6 ≤ (10:ℕ)^13) h₀ hb
  have ha := early_consequence ht hs.1
  have h := small ha
  exact ⟨hs,bmor_of_sharp ((residue_reduction _ (by decide) _).mp hs.1),
    strong_consequence ht hs.1,ha,h,blanket_reduction ht h⟩
end
end G018Fine
#print axioms G018Fine.error_cap
#print axioms G018Fine.consequences
#print axioms G018Fine.phi_bound
#print axioms G018Fine.finite1
#print axioms G018Fine.finite2
#print axioms G018Fine.normalized_bound
#print axioms G018Fine.at_1700
