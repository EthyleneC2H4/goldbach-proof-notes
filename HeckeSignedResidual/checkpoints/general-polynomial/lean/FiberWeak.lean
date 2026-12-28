import FiberBridge

/-!
The aggregate cost of the unit model is bounded independently of the
logarithm of the main scale. This makes a much weaker average signed
prefix estimate sufficient for the four sign cells. The totient
comparison uses Gauss's identity and super-multiplicativity as in the
proof of CosetBlockEnergyRate. We sum the resulting divisor weights
over all moduli before applying the reciprocal-square estimate.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

def positive (N : ℕ) := Icc 1 N

lemma positive_mem {N : ℕ} : k ∈ positive N ↔ 0 < k ∧ k ≤ N := mem_Icc

lemma inverse_sq_sum (X : ℕ) :
    ∑ d ∈ positive X, 1/(d:ℝ)^2 ≤ 2 := by
  have ht : positive X = Ico 1 (X+1) := by ext i;simp [positive]
  let f := fun i : ℕ => -(2/(i:ℝ))
  have hh (d : ℕ) (hd : d ∈ positive X) : 1/(d:ℝ)^2 ≤ f (d+1)-f d := by
    have hp : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hv : 0 < (d:ℝ) := by linarith
    unfold f;push_cast
    field_simp
    nlinarith
  refine (sum_le_sum hh).trans ?_
  rw [ht,sum_Ico_sub f (by omega)]
  unfold f
  have : 0 ≤ 2 / ((X+1:ℕ):ℝ) := by positivity
  norm_num
  push_cast at this
  linarith

lemma positive_divisors (q : ℕ) : ∑ d ∈ q.divisors, (d.totient:ℝ) = q := by
  rw [← Nat.cast_sum]
  exact_mod_cast Nat.sum_totient q

lemma inv_tot (hq : 0 < q) : 1 / (q.totient:ℝ) ≤ (q.divisors.card:ℝ) / q := by
  have ht := Nat.totient_pos.mpr hq
  have he : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum (fun d hd =>
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

lemma ratio_div (hq : 0 < q) :
    (q:ℝ)/q.totient ≤ ∑ d ∈ q.divisors, 1/(d.totient:ℝ) := by
  have hp := Nat.totient_pos.mpr hq
  have he : (q:ℝ) = ∑ d ∈ q.divisors, ((q/d).totient:ℝ) :=
    ((Nat.sum_div_divisors q (fun i => (i.totient:ℝ))).trans (positive_divisors q)).symm
  nth_rw 1 [he]
  rw [sum_div]
  apply sum_le_sum
  intro d hd
  have ht := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hv := Nat.totient_super_multiplicative (q/d) d
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at hv
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hv

lemma sum_divisors (X : ℕ) (w : ℕ → ℝ) :
    ∑ q ∈ positive X, ∑ d ∈ q.divisors,w d =
      ∑ d ∈ positive X, ((X/d:ℕ):ℝ)*w d := by
  have he (q) (hq : q ∈ positive X) :
      q.divisors = (positive X).filter (fun d => d ∣ q) := by
    obtain ⟨hp,hx⟩ := positive_mem.mp hq
    ext d
    rw [Nat.mem_divisors,mem_filter]
    constructor
    · rintro ⟨hd,hq⟩
      exact ⟨positive_mem.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans hx⟩,hd⟩
    exact fun h => ⟨h.2,hp.ne'⟩
  have ht (d : ℕ) : ((positive X).filter (fun q => d ∣ q)).card = X/d := by
    rw [← Nat.card_multiples']
    congr 1
    ext q
    simp only [mem_filter,positive_mem,mem_range]
    omega
  have hh (q) (hq : q ∈ positive X) : ∑ d ∈ q.divisors,w d =
      ∑ d ∈ positive X, if d ∣ q then w d else 0 := by rw [he q hq,sum_filter]
  rw [sum_congr rfl hh,sum_comm]
  exact sum_congr rfl (fun d _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,ht])

lemma divisor_squares (X : ℕ) :
    ∑ d ∈ positive X, (d.divisors.card:ℝ)/(d:ℝ)^2 ≤ 4 := by
  let V := positive X ×ˢ positive X
  let wt := fun p : ℕ × ℕ => 1/(p.1:ℝ)^2 * (1/(p.2:ℝ)^2)
  let W := V.filter (fun p => p.1*p.2 ∈ positive X)
  have hz (p) (hp : p ∈ W) : p.1*p.2 ∈ positive X := (mem_filter.mp hp).2
  have h₀ (d) (hd : d ∈ positive X) :
      (d.divisors.card:ℝ)/(d:ℝ)^2 = ∑ p ∈ W with p.1*p.2=d, wt p := by
    have hpos := positive_mem.mp hd
    have he : W.filter (fun p => p.1*p.2=d) = d.divisorsAntidiagonal := by
      ext p
      constructor
      · intro hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hpos.1.ne'⟩
      intro hp
      have ha {a : ℕ} (ha : a ∈ d.divisors) : a ∈ positive X :=
        positive_mem.mpr ⟨Nat.pos_of_mem_divisors ha,
          (Nat.le_of_dvd hpos.1 (Nat.dvd_of_mem_divisors ha)).trans hpos.2⟩
      have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨ha (Nat.fst_mem_divisors_of_mem_antidiagonal hp),
         ha (Nat.snd_mem_divisors_of_mem_antidiagonal hp)⟩,he.symm ▸ hd⟩,he⟩
    rw [he]
    let g := fun (_ _ : ℕ) => 1/(d:ℝ)^2
    have ht : (d.divisors.card:ℝ)/(d:ℝ)^2 = ∑ p ∈ d.divisorsAntidiagonal,g p.1 p.2 := by
      rw [Nat.sum_divisorsAntidiagonal g]
      unfold g
      rw [sum_const,nsmul_eq_mul]
      ring
    rw [ht]
    apply sum_congr rfl
    intro p hp
    have hh : ((p.1:ℝ)*p.2) = (d:ℝ) := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    change 1/(d:ℝ)^2 = 1/(p.1:ℝ)^2*(1/(p.2:ℝ)^2)
    rw [← hh,mul_pow];ring
  rw [sum_congr rfl h₀,sum_fiberwise_of_maps_to hz wt]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (show W ⊆ V from filter_subset ..)
    (fun _ _ _ => by unfold wt;positivity))
  unfold V wt
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  have h₁ := inverse_sq_sum X
  have h₂ : 0 ≤ ∑ i ∈ positive X,1/(i:ℝ)^2 := sum_nonneg (fun _ _ => by positivity)
  nlinarith

lemma ratio_average (X : ℕ) :
    ∑ q ∈ positive X, (q:ℝ)/q.totient ≤ 4*X := by
  have hh := sum_le_sum (s:=positive X) (fun q hq => ratio_div (positive_mem.mp hq).1)
  rw [sum_divisors X (fun i => 1/(i.totient:ℝ))] at hh
  apply hh.trans
  have ht (d) (hd : d ∈ positive X) :
      ((X/d:ℕ):ℝ) * (1/(d.totient:ℝ)) ≤ X * ((d.divisors.card:ℝ)/(d:ℝ)^2) := by
    have hp := (positive_mem.mp hd).1
    have hl : ((X/d:ℕ):ℝ) ≤ X/(d:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X d
    apply le_trans (mul_le_mul hl (inv_tot hp) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  apply (sum_le_sum ht).trans
  rw [← mul_sum,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (divisor_squares X) (Nat.cast_nonneg _)

lemma baseline_ratio (hq : 0 < q) (hl : q ≤ n) :
    baseline n q ≤ 2*n*((q:ℝ)/q.totient) := by
  have hp := Nat.totient_pos.mpr hq
  let R := (range q).filter (fun r => q.Coprime r)
  have hu : baseline n q = ∑ r ∈ R, ((cell n q r).card:ℝ) * ((q:ℝ)/q.totient)^2 := by
    unfold baseline R
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    unfold localModel
    split
    · rename_i h
      split
      · rfl
      exact (‹¬Nat.Coprime q r› h.symm).elim
    · rename_i h
      split
      · exact (h (Nat.Coprime.symm ‹_›)).elim
      simp
  have hv (r) (hr : r ∈ R) : ((cell n q r).card:ℝ) ≤ 2*n/(q:ℝ) := by
    have h := mem_range.mp (mem_filter.mp hr).1
    have hs := cell_size (h.le.trans hl) hq
    rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_add] at hs
    have hh := Nat.div_mul_le_self (n-r) q
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show (cell n q r).card*q ≤ 2*n by rw [hs,add_mul,one_mul];omega)
  rw [hu]
  refine (sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hv r hr)
    (sq_nonneg ((q:ℝ)/q.totient)))).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,show R.card = q.totient from (Nat.totient_eq_card_coprime _).symm]
  field_simp

lemma baseline_average (hn : 4 ≤ n) :
    (∑ q ∈ Ioc (block n) (2*block n),baseline n q) ≤ 16*(n:ℝ)*block n := by
  have hh (q) (hq : q ∈ Ioc (block n) (2*block n)) :
      baseline n q ≤ 2*n*((q:ℝ)/q.totient) := by
    obtain ⟨hp,hl,_⟩ := inside hn hq
    exact baseline_ratio hp (by omega)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have ht : Ioc (block n) (2*block n) ⊆ positive (2*block n) := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hq
    exact positive_mem.mpr ⟨by omega,hb⟩
  have he := (sum_le_sum_of_subset_of_nonneg ht
    (f:=fun q : ℕ => (q:ℝ)/q.totient) (fun _ _ _ => by positivity)).trans (ratio_average _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*n)).trans ?_
  push_cast
  exact le_of_eq (by ring)

lemma gap_charge (hf : unitFloor) (hn : 4 ≤ n) (he : Even n)
    {b : ℝ} (hb : 1 ≤ b) (hh : q ∈ bad n) :
    (n:ℝ)/8 ≤ 8*b*combined n q + 1/(2*b)*baseline n q := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hh
  obtain ⟨hq,hv,_⟩ := inside hn ha
  have hu := model_floor hf he hq hv
  have hs : ∃ s t, projected n q (color s) (color t) ≤ (n:ℝ)/16 := by
    by_contra! hw
    exact hc (fun s t => ⟨hw s t,fun h => sign_residual h hq s t⟩)
  obtain ⟨s,t,hg⟩ := hs
  have hm := four_cells n hq s t hb
  linarith only [hu,hm,hg]

theorem bad_total (hu : unitFloor) (hn : 4 ≤ n) (he : Even n)
    {b : ℝ} (hb : 1 ≤ b) :
    ((bad n).card:ℝ) * (n/8 : ℝ) ≤
      8*b*(∑ q ∈ Ioc (block n) (2*block n), combined n q) +
        1/(2*b)*(16*n*block n) := by
  have h₀ : 0 < b := by linarith
  have hx := sum_le_sum (s:=bad n) (fun q hq => gap_charge hu hn he hb hq)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hx
  have hs : bad n ⊆ Ioc (block n) (2*block n) := filter_subset ..
  refine hx.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => combined_nonneg n q)
  apply le_trans _ (baseline_average hn)
  exact sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem variance_suffices (hu : unitFloor) (hn : 4 ≤ n) (he : Even n)
    {b : ℝ} (hb : 1 ≤ b)
    (hh : 32768*b^2*(∑ q ∈ Ioc (block n) (2*block n), combined n q) ≤ (n:ℝ)*block n) :
    ((bad n).card:ℝ) ≤ (block n:ℝ)/b := by
  have hx : 0 < b := by linarith
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := bad_total hu hn he (by linarith : 1 ≤ 128*b)
  have ht := mul_le_mul_of_nonneg_right hc hx.le
  rw [add_mul,mul_assoc (1/(2*(128*b))),mul_left_comm (1/(2*(128*b)))] at ht
  have h' : 1/(2*(128*b))*b = 1/256 := by field_simp; ring
  rw [h'] at ht
  rw [le_div_iff₀ hx]
  apply le_of_mul_le_mul_right _ hp
  have hg : 0 ≤ (n:ℝ)*block n := by positivity
  linarith only [hh,ht,hg]

def weakBudget (w : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  ∃ B, pfxData w n (Nat.log 2 n ^ 8) B ∧
    10000000*b^2*(∑ h ∈ Icc 1 (Nat.log 2 n ^ 8),B h) ≤ n

lemma signed_budget_weak (hw : logWeight w) (hn : 2 ≤ n) {b : ℝ}
    (hc : weakBudget w n b) :
    b^2*(∑ q ∈ Ioc (block n) (2*block n), energy w n q) ≤
      b^2 * (384*n*block n / Real.log n^4) + 96/10000000*n*block n := by
  obtain ⟨B,hb,hs⟩ := hc
  have he (q) (hq : q ∈ Ioc (block n) (2*block n)) := expand_energy w
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1)
    (quotient_cap (logH hn) (mem_Ioc.mp hq).1).le
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (diag_all hw hn) (sq_nonneg b)) ?_
  have ht := (le_abs_self _).trans
    (restricted_band hw (by omega : 0 < n) hb (block n) Subset.rfl)
  have ha := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*b^2)
  have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (block n))
  unfold pairSum at ha
  linarith only [ha,hh]

lemma unit_uniform {K b : ℝ} (hb : 1 ≤ b) (hl : b ≤ Real.log n)
    (hK : 0 < K) (hh : 1000000*(K+384) ≤ Real.log n) :
    b^2 * ((K+384)*n*block n / Real.log n^4) ≤ 1/1000000*n*block n := by
  have hx : 0 < Real.log n := by linarith
  have he : 1000000*(K+384)*b^2 ≤ Real.log n ^ 4 := by
    calc
      _ ≤ Real.log n * (Real.log n)^2 := mul_le_mul hh
        (pow_le_pow_left₀ (by linarith) hl _) (sq_nonneg _) hx.le
      _ ≤ _ := by
        rw [show Real.log n * Real.log n ^ 2 = Real.log n ^ 3 by ring]
        exact pow_le_pow_right₀ (hb.trans hl) (by decide)
  have hp := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)
  have hu := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (block n))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem weak_count (hu : unitFloor) (hn : 4 ≤ n) (he : Even n)
    {K b : ℝ} (hb : 1 ≤ b) (hl : b ≤ Real.log n)
    (hK : 0 < K) (hh : 1000000*(K+384) ≤ Real.log n)
    (hu₀ : unsignedControl K n) (hp : weakBudget marked n b) :
    ((bad n).card:ℝ) ≤ (block n:ℝ)/b := by
  have hc : (∑ q ∈ Ioc (block n) (2*block n),centering n q) ≤
      K*n*block n / Real.log n^4 := by
    apply hu₀.trans
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ (hb.trans hl) (by decide))
  have hs := signed_budget_weak marked_log (by omega : 2 ≤ n) hp
  have hv := unit_uniform hb hl hK hh
  rw [add_mul,add_mul,add_div,mul_add] at hv
  have hx := mul_le_mul_of_nonneg_left hc (sq_nonneg b)
  refine variance_suffices hu hn he hb ?_
  unfold combined
  rw [sum_add_distrib]
  have hnq : (0:ℝ) ≤ n*(block n:ℝ) := by positivity
  linarith only [hx,hs,hv,hnq]

def slowPrefix :=
  ∃ N : ℕ, ∀ n ≥ N, weakBudget marked n (Real.log (Real.log n))

lemma slow_count (hu : unitFloor) (hs : unsignedRate) (hp : slowPrefix) :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      ((bad n).card:ℝ) ≤ (block n:ℝ)/Real.log (Real.log n) := by
  obtain ⟨K,hK,X,hX⟩ := hs
  obtain ⟨T,hT⟩ := hp
  obtain ⟨Y,hY⟩ := log_after (max (Real.exp 1) (1000000*(K+384)))
  refine ⟨max 4 (max X (max T Y)),?_⟩
  intro n hn he
  have hl := hY n (by omega)
  have h₀ := (le_max_left ..).trans_lt hl
  have hx := (Real.exp_pos _).trans h₀
  have hv : 1 ≤ Real.log (Real.log n) := ((Real.lt_log_iff_exp_lt hx).mpr h₀).le
  exact weak_count hu (by omega) he hv
    ((Real.log_le_sub_one_of_pos hx).trans (by linarith)) hK
    ((le_max_right ..).trans hl.le) (hX _ (by omega)) (hT _ (by omega))

theorem residual_of_slow (hu : unitFloor) (hs : unsignedRate) (hp : slowPrefix) :
    residualGoal := by
  refine ⟨?_,?_⟩
  · intro n _ _ hm q hq s t
    exact sign_residual hm hq s t
  obtain ⟨N,hN⟩ := slow_count hu hs hp
  refine ⟨N,?_⟩
  intro n hn he
  refine le_trans ?_ (hN n hn he)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hh,hb⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hh,fun hz => hb (fun s t => hz s t)⟩

/-- Only this analytic estimate remains in the last application.
The bound is uniform in the height of the prefix, without any lower
bound on y. The sign at a zero Fourier coefficient is positive. -/
def signedAP :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ h ∈ Icc 1 (Nat.log 2 n ^ 8),
    prefixes marked n h
      ((n:ℝ) / (10000000000 * Real.log (Real.log n)^4) * (1/(h.totient:ℝ)))

def reciprocalLaw :=
  ∀ H : ℕ, (∑ q ∈ Icc 1 H, 1/(q.totient:ℝ)) ≤ (1+Real.log H)^2

lemma log_scale (hn : 4 ≤ n) (hl : 1 ≤ Real.log (Real.log n)) :
    (1 + Real.log ((Nat.log 2 n ^ 8 : ℕ):ℝ)) ^ 2 ≤ 289*Real.log (Real.log n)^2 := by
  have hn' : 0 < n := by omega
  have hp := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
  have ht := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at ht
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by norm_num at ht;linarith
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₀ : (1:ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n)
  have hv : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
    have hw : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne'
    have hg := Real.log_le_log (by positivity) hw
    rw [Real.log_pow] at hg
    nlinarith
  have hh := Real.log_le_log (by linarith) hv
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  rw [Nat.cast_pow,Real.log_pow]
  have hm := Real.log_nonneg h₀
  push_cast
  calc
    _ ≤ (17*Real.log (Real.log n))^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by ring

lemma slow_of_progressions (hr : reciprocalLaw) (hp : signedAP) : slowPrefix := by
  obtain ⟨N,hN⟩ := hp
  obtain ⟨T,hT⟩ := log_after (Real.exp 1)
  refine ⟨max 4 (max N T),?_⟩
  intro n hn
  have hx := hT n (by omega)
  have hl : 1 ≤ Real.log (Real.log n) :=
    ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).mpr hx).le
  let b := Real.log (Real.log n)
  let A := (n:ℝ) / (10000000000*b^4)
  have hb : 0 < b := by dsimp [b];linarith
  have ha : 0 ≤ A := by unfold A;positivity
  refine ⟨fun h => A*(1/(h.totient:ℝ)),⟨fun _ _ => by dsimp only;positivity,hN _ (by omega)⟩,?_⟩
  have hg := (hr _).trans (log_scale (by omega : 4 ≤ n) hl)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ha)
    (by positivity : 0 ≤ 10000000*b^2)).trans ?_
  change 10000000*b^2*(A*(289*b^2)) ≤ n
  unfold A
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem residual_of_progressions (hu : unitFloor) (hs : unsignedRate)
    (hr : reciprocalLaw) (hp : signedAP) : residualGoal :=
  residual_of_slow hu hs (slow_of_progressions hr hp)

#print axioms G018Fiber.ratio_div
#print axioms G018Fiber.divisor_squares
#print axioms G018Fiber.ratio_average
#print axioms G018Fiber.baseline_average
#print axioms G018Fiber.bad_total
#print axioms G018Fiber.variance_suffices
#print axioms G018Fiber.weak_count
#print axioms G018Fiber.residual_of_slow
#print axioms G018Fiber.slow_of_progressions
#print axioms G018Fiber.residual_of_progressions

end
end G018Fiber
