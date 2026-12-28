import FiberWeak

/-!
Uniform control for a fixed bounded prime weight from logarithmic
progression prefixes. Unlike a sign indicator, a fixed continuous
test function can be estimated using finitely many Chebyshev modes.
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
variable {A : ℝ}

def dominated (f : ℕ → ℝ) (A : ℝ) :=
  0 ≤ A ∧ ∀ k, |f k| ≤ A * plain k

lemma plain_nonneg (p : ℕ) : 0 ≤ plain p := by
  unfold plain
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

lemma plain_log : logWeight plain := by
  intro p
  rw [abs_of_nonneg (plain_nonneg p)];rfl

lemma dominated.support (hf : dominated f A) : primeSupport f := by
  intro k hk
  have hh := hf.2 k
  rw [plain_log.support k hk,mul_zero] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

lemma dominated.mass (hf : dominated f A) (n : ℕ) :
    ∑ k ∈ range (n+1), |f k| ≤ A * (3*n) := by
  refine (sum_le_sum (s:=range (n+1)) (fun k _ => hf.2 k)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hf.1
  simpa only [abs_of_nonneg (plain_nonneg _)] using plain_log.mass n

lemma dominated.diagonal (hf : dominated f A) (n q : ℕ) :
    diagonal f n q ≤ A^2*diagonal plain n q := by
  unfold G018Fiber.diagonal
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by unfold invSize;positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf.2 k) _

lemma dominated.pairs (hf : dominated f A) (hn : 2 ≤ n) (hb : pfxBudget f n C) :
    |pairSum f n (block n) (Icc 1 (Nat.log 2 n^8))| ≤
      48*A*C*n*block n/Real.log n^4 := by
  obtain ⟨B,hh,hg⟩ := hb
  have ha := hf.1
  have hn' : 0 < n := by omega
  have hx := weighted_band hn' hf.support (block n)
    (S:=Icc 1 (Nat.log 2 n^8)) (fun i hi => (mem_Icc.mp hi).1) hh.1 hh.2
  have h₀ : 0 ≤ ∑ h ∈ Icc 1 (Nat.log 2 n^8),B h := sum_nonneg hh.1
  have h₁ : 0 ≤ 16*(∑ h ∈ Icc 1 (Nat.log 2 n^8),B h)*block n/n := by positivity
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 16))
      (Nat.cast_nonneg (α:=ℝ) (block n))) (Nat.cast_nonneg (α:=ℝ) n)
  apply (hx.trans (mul_le_mul (hf.mass n) h₂ h₁ (by positivity))).trans
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  exact le_of_eq (by field_simp;ring)

lemma dominated.variance (hf : dominated f A) (hn : 2 ≤ n) (hb : pfxBudget f n C) :
    ∑ q ∈ Ioc (block n) (2*block n), energy f n q ≤
      (384*A^2+96*A*C)*(n:ℝ)*block n/Real.log n^4 := by
  have he (q) (hq : q ∈ Ioc (block n) (2*block n)) := expand_energy f
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1)
    (quotient_cap (logH hn) (mem_Ioc.mp hq).1).le
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum]
  have ha := sum_le_sum (s:=Ioc (block n) (2*block n)) (fun q _ => hf.diagonal n q)
  rw [← mul_sum] at ha
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left (diag_all plain_log hn) (sq_nonneg _))
  have h₂ := (le_abs_self _).trans (hf.pairs hn hb)
  unfold pairSum at h₂
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans
    (le_of_eq (by ring))

/-- The lower bound is one-sided. A signed approximant may be negative. -/
def floorTest (F : Bool → ℕ → ℝ) :=
  ∀ s p, 7/16 * plain p + F s p ≤ color s p

def noise (F : Bool → ℕ → ℝ) (s : Bool) (n q k : ℕ) :=
  7/16*(avg plain n q k - model q k) + avg (F s) n q k

def budget (F : Bool → ℕ → ℝ) (n q : ℕ) :=
  centering n q + energy (F true) n q + energy (F false) n q

variable {F : Bool → ℕ → ℝ}

lemma color_nonneg (s : Bool) (p : ℕ) : 0 ≤ color s p := by
  unfold color
  split
  · exact Real.log_natCast_nonneg p
  exact le_rfl

lemma model_nn (q k : ℕ) : 0 ≤ model q k := by
  unfold model localModel;split <;> positivity

lemma color_avg_nn (s : Bool) (n q k : ℕ) : 0 ≤ avg (color s) n q k :=
  div_nonneg (sum_nonneg fun _ _ => color_nonneg ..) (Nat.cast_nonneg _)

lemma floor_avg (hf : floorTest F) (s : Bool) (n q k : ℕ) :
    7/16 * model q k + noise F s n q k ≤ avg (color s) n q k := by
  have hs := sum_le_sum (s:=cell n q (k%q)) (fun p _ => hf s p)
  rw [sum_add_distrib,← mul_sum] at hs
  have ht := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (cell n q (k%q)).card)
  rw [add_div,mul_div_assoc] at ht
  change 7/16 * avg plain n q k + avg (F s) n q k ≤ avg (color s) n q k at ht
  unfold noise
  linarith

lemma energy_nonneg (f : ℕ → ℝ) (n q : ℕ) : 0 ≤ energy f n q :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma budget_nonneg (F : Bool → ℕ → ℝ) (n q : ℕ) : 0 ≤ budget F n q :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (energy_nonneg ..)) (energy_nonneg ..)

lemma noise_norm (F : Bool → ℕ → ℝ) (s : Bool) (n : ℕ) (hq : 0 < q) :
    normSq n (noise F s n q) ≤ 2 * budget F n q := by
  have hu : centering n q + energy (F s) n q ≤ budget F n q := by
    unfold budget
    cases s <;> linarith [energy_nonneg (F true) n q,energy_nonneg (F false) n q]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  rw [← centered_sq n hq,← avg_sq (F s) n hq]
  unfold normSq
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have hh (a b : ℝ) : (7/16*a+b)^2 ≤ 2*(a^2+b^2) := by
    nlinarith [sq_nonneg (7/16*a-b),sq_nonneg a]
  exact hh _ _

lemma lower_product {X Y U V a b T : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 < T)
    (ha : 7/16*U + a ≤ X) (hb : 7/16*V + b ≤ Y) :
    (7/16)^2 * (U*V) ≤ X*Y + T*(a^2+b^2) + 1/(4*T)*(U^2+V^2) := by
  have hl : (7/16)^2 * (U*V) ≤ X*Y + U*|b| + V*|a| := by
    have h₁ := neg_le_abs a
    have h₂ := neg_le_abs b
    rcases le_total (7/16*U) X with h|h
    · have h₀ := mul_le_mul_of_nonneg_right h hY
      have hh : 7/16*V ≤ Y+|b| := by linarith
      have hi := mul_le_mul_of_nonneg_left hh hu
      linarith only [h₀,hi,mul_nonneg hv (abs_nonneg a),mul_nonneg hu (abs_nonneg b)]
    have hx : 7/16*U ≤ X+|a| := by linarith
    have hy : 7/16*V ≤ Y+|b| := by linarith
    have h₀ := mul_le_mul_of_nonneg_right hx hv
    have h₃ := mul_le_mul_of_nonneg_left hy hX
    have h₄ := mul_le_mul_of_nonneg_right h (abs_nonneg b)
    linarith only [h₀,h₃,h₄,mul_nonneg hv (abs_nonneg a),mul_nonneg hu (abs_nonneg b)]
  have hj (p q : ℝ) : q*|p| ≤ T*p^2 + 1/(4*T)*q^2 := by
    field_simp
    nlinarith [sq_nonneg (2*T*|p|-q),congrArg (fun r : ℝ => 4*T^2*r) (sq_abs p)]
  linarith only [hl,hj b U,hj a V]

theorem projected_floor (hf : floorTest F) (n : ℕ) (hq : 0 < q) (s t : Bool) (ht : 0 < b) :
    (7/16)^2 * reflected n (model q) (model q) ≤ projected n q (color s) (color t) +
      4*b*budget F n q + 1/(2*b)*baseline n q := by
  let a := avg (color s) n q
  let a' := avg (color t) n q
  have he (k) : (7/16)^2 * (model q k * model q (n-k)) ≤ a k*a' (n-k) +
      b*(noise F s n q k ^ 2 + noise F t n q (n-k)^2) +
      1/(4*b)*(model q k ^2 + model q (n-k)^2) :=
    lower_product (color_avg_nn ..) (color_avg_nn ..) (model_nn ..) (model_nn ..) ht
      (floor_avg hf ..) (floor_avg hf ..)
  have hg := sum_le_sum (s:=range (n+1)) (fun k _ => he k)
  simp only [sum_add_distrib,← mul_sum] at hg
  rw [flip_sq n (noise F t n q),flip_sq n (model q)] at hg
  refine hg.trans ?_
  change projected n q (color s) (color t) +
    b*(normSq n (noise F s n q)+normSq n (noise F t n q)) +
    1/(4*b)*(normSq n (model q)+normSq n (model q)) ≤ _
  rw [model_sq n hq]
  apply add_le_add
  · apply add_le_add le_rfl
    have hc := mul_le_mul_of_nonneg_left
      (add_le_add (noise_norm F s n hq) (noise_norm F t n hq)) ht.le
    linarith only [hc]
  field_simp
  exact le_of_eq (by ring)

theorem failure_fee (hf : floorTest F) (hu : unitFloor) (hn : 4 ≤ n)
    (he : Even n) (ht : 0 < b) (hh : q ∈ bad n) :
    (n:ℝ)/128 ≤ 4*b*budget F n q + 1/(2*b)*baseline n q := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hh
  obtain ⟨hq,hv,_⟩ := inside hn ha
  have hp := model_floor hu he hq hv
  have hs : ∃ s t, projected n q (color s) (color t) ≤ (n:ℝ)/16 := by
    by_contra! hw
    exact hc (fun s t => ⟨hw s t,fun h => sign_residual h hq s t⟩)
  obtain ⟨s,t,hg⟩ := hs
  have hm := projected_floor hf n hq s t ht
  linarith only [hp,hm,hg,Nat.cast_nonneg (α:=ℝ) n]

theorem sum_fee (hf : floorTest F) (hu : unitFloor) (hn : 4 ≤ n)
    (he : Even n) (ht : 0 < b) :
    ((bad n).card:ℝ)*(n/128:ℝ) ≤
      4*b*(∑ q ∈ Ioc (block n) (2*block n),budget F n q) + 1/(2*b)*(16*n*block n) := by
  have hx := sum_le_sum (s:=bad n) (fun q hq => failure_fee hf hu hn he ht hq)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hx
  have hs : bad n ⊆ Ioc (block n) (2*block n) := filter_subset ..
  refine hx.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => budget_nonneg ..)
  apply le_trans _ (baseline_average hn)
  exact sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem small_fee (hf : floorTest F) (hu : unitFloor) (hn : 4 ≤ n)
    (he : Even n) (hl : 0 < Real.log n)
    (hg : ∑ q ∈ Ioc (block n) (2*block n), budget F n q ≤ C*n*block n/Real.log n^4) :
    ((bad n).card:ℝ)*Real.log n^2 ≤ (512*C+1024)*(block n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb := pow_pos hl 2
  have hc := (sum_fee hf hu hn he hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 4*Real.log n^2)) le_rfl)
  apply le_of_mul_le_mul_right _ hp
  have ht := mul_le_mul_of_nonneg_right hc hb.le
  have h₁ : (4*Real.log n ^ 2*(C*n*block n/Real.log n^4) +
      1/(2*Real.log n^2)*(16*n*block n))*Real.log n^2 =
      4*C*n*block n+8*n*block n := by field_simp;ring
  rw [h₁] at ht
  linarith only [ht]

def tame (w : ℕ → ℝ) :=
  (∃ A, dominated w A) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, pfxBudget w n C

lemma tame_zero : tame (fun _ => 0) := by
  refine ⟨⟨0,le_rfl,fun p => by simp⟩,0,le_rfl,0,?_⟩
  intro n _
  exact ⟨fun _ => 0,⟨fun _ _ => le_rfl,fun _ _ _ _ _ _ _ => by simp⟩,by simp⟩

lemma tame.add (hf : tame f) (hg : tame g) : tame (fun p => f p + g p) := by
  obtain ⟨⟨U,hu,ha⟩,C,hc,N,hf⟩ := hf
  obtain ⟨⟨V,hv,hb⟩,D,hd,T,hg⟩ := hg
  refine ⟨⟨U+V,add_nonneg hu hv,?_⟩,C+D,add_nonneg hc hd,max N T,?_⟩
  · intro p
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (ha p) (hb p))
  intro n hn
  obtain ⟨F,⟨hs,ht⟩,hm⟩ := hf n (by omega)
  obtain ⟨G,⟨hs',ht'⟩,hm'⟩ := hg n (by omega)
  refine ⟨fun h => F h+G h,⟨fun h hh => add_nonneg (hs h hh) (hs' h hh),?_⟩,?_⟩
  · intro h hh a ha hx y hy
    rw [sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add (ht h hh a ha hx y hy) (ht' h hh a ha hx y hy))
  rw [sum_add_distrib,add_mul,add_div]
  exact add_le_add hm hm'

lemma tame.scale (hf : tame f) (b : ℝ) : tame (fun p => b * f p) := by
  obtain ⟨⟨A,ha,hb⟩,C,hc,N,hf⟩ := hf
  refine ⟨⟨|b| * A,by positivity,?_⟩,|b| * C,by positivity,N,?_⟩
  · intro p
    dsimp only
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb p) (abs_nonneg _)
  intro n hn
  obtain ⟨F,⟨hs,ht⟩,hm⟩ := hf n hn
  refine ⟨fun h => |b| * F h,⟨fun h hh => mul_nonneg (abs_nonneg _) (hs h hh),?_⟩,?_⟩
  · intro h hh a ha hx y hy
    rw [← mul_sum,abs_mul]
    exact mul_le_mul_of_nonneg_left (ht h hh a ha hx y hy) (abs_nonneg _)
  rw [← mul_sum,mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

lemma tame_sum (S : Finset ℕ) (a : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ m ∈ S,tame (w m)) :
    tame (fun p => ∑ m ∈ S,a m*w m p) := by
  induction S using Finset.induction_on with
  | empty => simpa using tame_zero
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact ((hw i (mem_insert_self ..)).scale (a i)).add
      (ih (fun j hj => hw j (mem_insert_of_mem hj)))

lemma tame.rate (hf : tame f) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∑ q ∈ Ioc (block n) (2*block n),energy f n q ≤ C*n*block n / Real.log n^4 := by
  obtain ⟨⟨A,ha⟩,C,hc,N,hh⟩ := hf
  have hp := ha.1
  refine ⟨384*A^2+96*A*C+1,by positivity,max 2 N,?_⟩
  intro n hn
  refine (ha.variance (show 2 ≤ n by omega) (hh n (by omega))).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)) (by positivity)

theorem transfer_minorants (hu : unitFloor) (hs : unsignedRate)
    (hf : floorTest F) (ht : ∀ s, tame (F s)) : residualRate := by
  obtain ⟨K,hK,N,hN⟩ := hs
  obtain ⟨C,hC,T,hT⟩ := (ht true).rate
  obtain ⟨D,hD,U,hU⟩ := (ht false).rate
  obtain ⟨Y,hY⟩ := log_after 1
  refine ⟨512*(K+C+D)+1024,by positivity,max 4 (max N (max T (max U Y))),?_⟩
  intro n hn he
  have hl := hY n (by omega)
  have hx : ∑ q ∈ Ioc (block n) (2*block n), centering n q ≤
      K*n*block n / Real.log n ^ 4 := by
    refine (hN n (by omega)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ hl.le (by decide))
  refine small_fee hf hu (by omega) he (by linarith) ?_
  unfold budget
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add hx (hT n (by omega))) (hU n (by omega))).trans (le_of_eq (by ring))
#print axioms G018Fiber.dominated.variance
#print axioms G018Fiber.scalar_minor
#print axioms G018Fiber.lower_product
#print axioms G018Fiber.projected_floor
#print axioms G018Fiber.failure_fee
#print axioms G018Fiber.small_fee
#print axioms G018Fiber.tame_sum
#print axioms G018Fiber.tame.rate
#print axioms G018Fiber.transfer_minorants

end
end G018Fiber
