import FiberMinorant

/-!
An elementary uniform lower bound for the local Euler factors.
The finite check uses integer arithmetic in the Lean kernel. It
only needs that the test includes primes, not the converse.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

def screen (p : ℕ) : Bool :=
  [3,5,7,11,13,17,19,23,29,31].all (fun i : ℕ => decide (p=i ∨ p%i ≠ 0))

lemma screen_true (hp : p.Prime) : screen p = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h₁ : i ≠ 1 := by
    intro h
    subst i
    simp at hi
  apply decide_eq_true
  by_cases h : p%i=0
  · exact Or.inl ((hp.dvd_iff_eq h₁).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  exact Or.inr h

def minor (p : ℕ) : ℝ :=
  if p=2 then 1 else
    if screen p then 1 - 1 / ((p:ℝ)-1)^2 else 1

def fac (i : ℕ) := minor (2*i+1)
def series (m : ℕ) := ∏ i ∈ Icc 1 m,fac i

def top (i : ℕ) := if screen (2*i+1) then (2*i)^2-1 else (2*i)^2
def bot (i : ℕ) := (2*i)^2

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => acc f i * f (i+1)

lemma fac_eq (h : 0 < i) : fac i = (top i:ℝ)/(bot i:ℝ) := by
  have hp : 2*i+1 ≠ 2 := by omega
  have hv : (1:ℕ) ≤ (2*i)^2 := by nlinarith
  have ht : (0:ℝ) < i := by positivity
  unfold fac minor top bot
  by_cases hs : screen (2*i+1) = true
  · simp only [hp,hs,↓reduceIte,Nat.cast_sub hv,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_right]
    field_simp
  simp only [hp,hs,↓reduceIte]
  exact (div_self (by positivity : (((2*i)^2:ℕ):ℝ) ≠ 0)).symm

lemma acc_product (f : ℕ → ℕ) (m : ℕ) :
    ((acc f m:ℕ):ℝ) = ∏ i ∈ Icc 1 m, (f i:ℝ) := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [acc,Nat.cast_mul,ih,prod_Icc_succ_top (by omega)]

lemma bot_pos (m : ℕ) : 0 < acc bot m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => rw [acc,bot];positivity

lemma series_eq (m : ℕ) : series m = (acc top m:ℝ) / (acc bot m:ℝ) := by
  rw [acc_product,acc_product,← prod_div_distrib]
  exact prod_congr rfl fun i hi => fac_eq (mem_Icc.mp hi).1

lemma fac_range (hi : 0 < i) : 0 ≤ fac i ∧ fac i ≤ 1 ∧ 1 - 1/(4*(i:ℝ)^2) ≤ fac i := by
  have h₀ : 0 ≤ fac i := by rw [fac_eq hi];positivity
  have hp : 2*i+1 ≠ 2 := by omega
  refine ⟨h₀,?_⟩
  unfold fac minor
  simp only [hp,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    add_sub_cancel_right]
  split
  · rw [mul_pow];norm_num
  exact ⟨le_rfl,sub_le_self _ (by positivity)⟩

lemma series_range (m : ℕ) : 0 ≤ series m ∧ series m ≤ 1 := by
  have ha (i) (hi : i ∈ Icc 1 m) := fac_range (mem_Icc.mp hi).1
  exact ⟨prod_nonneg fun i hi => (ha i hi).1,
    (prod_le_prod₀ (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2.1)).trans (by simp)⟩

lemma partial_product : 33011*acc bot 600 ≤ 50000*acc top 600 := by decide +kernel

lemma small_range : 33011/50000 ≤ series 600 := by
  rw [series_eq,div_le_div_iff₀ (by norm_num)
    (by exact_mod_cast bot_pos 600 : 0 < (acc bot 600:ℝ)),mul_comm _ (50000:ℝ)]
  exact_mod_cast partial_product

lemma drop_bound (hi : 0 < i) :
    series i - 1/(4*(i:ℝ)) ≤ series (i+1) - 1/(4*(i+1:ℝ)) := by
  have hfac := (fac_range (Nat.succ_pos i)).2.2
  have hr := series_range i
  have he : series (i+1) = series i * fac (i+1) := prod_Icc_succ_top (by omega) _
  rw [Nat.cast_succ] at hfac
  have hm := mul_le_mul_of_nonneg_left hfac hr.1
  have hm' := mul_le_mul_of_nonneg_right hr.2 (by positivity : 0 ≤ 1/(4*((i:ℝ)+1)^2))
  have ht : 1/(4*((i:ℝ)+1)^2) + 1/(4*(i+1:ℝ)) ≤ 1/(4*(i:ℝ)) := by
    field_simp
    nlinarith
  rw [he]
  linarith

lemma series_floor (hi : 600 ≤ i) : 3299/5000 ≤ series i := by
  have hp : 33011/50000 - 1/(4*600:ℝ) ≤ series i - 1/(4*(i:ℝ)) := by
    induction i,hi using Nat.le_induction with
    | base => rw [Nat.cast_ofNat];exact sub_le_sub small_range le_rfl
    | succ j hj ih => rw [Nat.cast_add,Nat.cast_one];exact ih.trans (drop_bound (i:=j) (by omega))
  linarith [show 0 ≤ 1/(4*(i:ℝ)) by positivity]

def screenSet (q : ℕ) := insert 2 ((Icc 1 (q+600)).image fun j : ℕ => 2*j+1)

lemma screen_set_contains (q : ℕ) : q.primeFactors ⊆ screenSet q := by
  intro p hp
  have hu := Nat.le_of_mem_primeFactors hp
  have hh := Nat.prime_of_mem_primeFactors hp
  have hv := hh.two_le
  unfold screenSet
  rcases hh.eq_two_or_odd' with h|⟨i,he⟩
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_Icc.mpr (by omega),he.symm⟩))

lemma screen_range (hx : p ∈ screenSet q) : 0 ≤ minor p ∧ minor p ≤ 1 := by
  rcases mem_insert.mp hx with h|h
  · simp [h,minor]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hh := fac_range (mem_Icc.mp hi).1
  exact ⟨hh.1,hh.2.1⟩

lemma screen_prod (q : ℕ) : (∏ p ∈ screenSet q,minor p) = series (q+600) := by
  have hh : 2 ∉ ((Icc 1 (q+600)).image fun j : ℕ => 2*j+1) := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    omega
  rw [screenSet,prod_insert hh,show minor 2 = 1 by simp [minor],one_mul,prod_image]
  · rfl
  intro i _ j _ he
  dsimp at he
  omega

def localVal (n p : ℕ) := (p:ℝ)*(if p∣n then (p:ℝ)-1 else (p:ℝ)-2)/((p:ℝ)-1)^2

lemma screen_minor (he : Even n) (hp : p.Prime) : minor p ≤ localVal n p := by
  by_cases h : p=2
  · subst p
    norm_num [minor,localVal,even_iff_two_dvd.mp he]
  have hv : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0:ℝ) < (p:ℝ)-1 := by linarith
  unfold minor localVal
  rw [ite_eq_right h,ite_eq_left (screen_true hp)]
  split
  · field_simp
    linarith
  field_simp
  exact le_of_eq (by ring)

lemma product_bound (he : Even n) (q : ℕ) :
    3299/5000 ≤ ∏ p ∈ q.primeFactors,localVal n p := by
  let f := fun p : ℕ => if p ∈ q.primeFactors then localVal n p else 1
  have hs : (∏ p ∈ q.primeFactors,localVal n p) = ∏ p ∈ screenSet q,f p :=
    (prod_congr rfl (fun p hp => (ite_eq_left hp).symm : ∀ p ∈ q.primeFactors,
      localVal n p = f p)).trans (prod_subset (screen_set_contains q) fun _ _ h => ite_eq_right h)
  rw [hs]
  apply (series_floor (i:=q+600) (by omega)).trans
  rw [← screen_prod]
  apply prod_le_prod₀ (fun _ hp => (screen_range hp).1)
  intro p hp
  unfold f
  split
  · exact screen_minor he (Nat.prime_of_mem_primeFactors (by assumption))
  exact (screen_range hp).2

def fineFloor :=
  ∀ n q : ℕ, Even n → 0 < q →
    (3299:ℝ)/5000 ≤ (q:ℝ) * unitCount n q / (q.totient:ℝ)^2

lemma ratio_small (hn : 64 ≤ n) (h : q ∈ Ioc (block n) (2*block n)) :
    0 < q ∧ 100000*q ≤ n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  have he : 6 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have hp : 200000 ≤ Nat.log 2 n^8 :=
    le_trans (by decide : 200000 ≤ 6^8) (Nat.pow_le_pow_left he _)
  have ht := (Nat.mul_le_mul_left (block n) hp).trans
    (Nat.div_mul_le_self n (Nat.log 2 n^8))
  omega

lemma sharper_model (hu : fineFloor) (he : Even n) (hq : 0 < q) (hn : 100000*q ≤ n) :
    65975*(n:ℝ)/100000 ≤ reflected n (model q) (model q) := by
  let R := (range q).filter (fun r => r.Coprime q ∧ (adj n q r).Coprime q)
  have hr : 65975*(n:ℝ)/100000 ≤ ((n/q:ℕ):ℝ) * (q:ℝ) * ((3299:ℝ)/5000) := by
    have hh := Nat.mod_lt n hq
    have hz := Nat.mod_add_div n q
    rw [mul_comm q] at hz
    have ht : 99999*n ≤ 100000*(n/q*q) := by omega
    have hx : 99999*(n:ℝ) ≤ 100000*(((n/q:ℕ):ℝ)*q) := by exact_mod_cast ht
    linarith
  rw [model_product hq]
  calc
    _ ≤ _ := hr
    _ ≤ ((n/q:ℕ):ℝ) * (q:ℝ) * ((q:ℝ) * unitCount n q / (q.totient:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hu n q he hq) (by positivity)
    _ = ∑ _r ∈ R, ((n/q:ℕ):ℝ)*((q:ℝ)/q.totient)^2 := by
      rw [sum_const,nsmul_eq_mul]
      unfold unitCount
      unfold R
      ring
    _ ≤ ∑ r ∈ R, ((cell n q r).card:ℝ) * (localModel q r * localModel q (adj n q r)) := by
      apply sum_le_sum
      intro r h
      obtain ⟨hi,ha,hb⟩ := mem_filter.mp h
      change r.Coprime q at ha
      change (adj n q r).Coprime q at hb
      have hh := cell_floor n (mem_range.mp hi)
      have hz (i) (h : Nat.Coprime i q) : localModel q i = (q:ℝ)/q.totient := by
        unfold localModel
        split
        · rfl
        contradiction
      rw [hz r ha,hz _ hb,← sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (sq_nonneg ((q:ℝ)/q.totient))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro r _ _
      have h₀ (i : ℕ) : 0 ≤ localModel q i := by
        unfold localModel;split <;> positivity
      exact mul_nonneg (by positivity) (mul_nonneg (h₀ _) (h₀ _))

#print axioms partial_product
#print axioms series_floor
#print axioms product_bound
#print axioms ratio_small
#print axioms sharper_model

end
end G018Fiber
