import Mathlib

/-!
Window product in the colored ladder problem. Statement proposed in
goldbach-proofs PR 15423 by coldbean-s. The argument counts distinct
prime divisors by residue class, charges the remaining terms to the
length in bits and telescopes the sum of an inverse square majorant.
Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018Window
open Finset
noncomputable section
variable {p n N j k b m : ℕ}

def small := (Icc 5 192).filter Nat.Prime
def large (N : ℕ) := (Icc 193 N).filter Nat.Prime
def D (m : ℕ) := m.primeFactors.filter fun p => 5 ≤ p
def v (p : ℕ) := 1 / ((p:ℝ)-2)
def S (m : ℕ) := ∏ p ∈ D m, (1+v p)
def L (m : ℕ) := ∑ p ∈ D m, v p
def hits (b k p : ℕ) := (range (2*k+1)).filter fun i => p ∣ b+6*i

lemma v_pos (hp : 5 ≤ p) : 0 < v p := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  exact one_div_pos.mpr (by linarith)

lemma cnt (b k : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    (hits b k p).card ≤ 2*k/p+1 := by
  suffices (hits b k p).card ≤ (range (2*k/p+1)).card by rwa [card_range] at this
  have hc : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hh := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  apply card_le_card_of_injOn (fun i => i/p)
  · intro i hi
    simp only [Finset.mem_coe,hits,mem_filter,mem_range] at hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hi.1)))
  · intro i hi j hj he
    change i/p=j/p at he
    simp only [Finset.mem_coe,hits,mem_filter,mem_range] at hi hj
    have heq : b+6*i ≡ b+6*j [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hi.2).trans (Nat.modEq_zero_iff_dvd.mpr hj.2).symm
    have hx := (heq.add_left_cancel' b).cancel_left_of_coprime hc
    change i % p = j % p at hx
    rw [← Nat.mod_add_div i p,← Nat.mod_add_div j p,he,hx]

lemma cnt_real (b k : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    ((hits b k p).card:ℝ) ≤ 2*k/p+1 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (cnt b k hp hl)
  push_cast at h
  refine h.trans (add_le_add_left ?_ _)
  rw [le_div_iff₀ (by positivity : 0 < (p:ℝ))]
  exact_mod_cast Nat.div_mul_le_self (2*k) p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma small_table :
    (∑ p ∈ small, (2/(p:ℝ)+1/17)*v p) ≤ 34/100 := by
  have e : small = {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191} := by decide +kernel
  rw [e]
  norm_num [v, Finset.sum_insert]

lemma small_price (hk : 17 ≤ k) (b : ℕ) :
    (∑ p ∈ small, ((hits b k p).card:ℝ)*v p) ≤ k*(34/100:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left small_table (Nat.cast_nonneg k))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hl := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hh := cnt_real b k (mem_filter.mp hp).2 hl
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hh.trans ?_) (v_pos hl).le
  have h : (17:ℝ) ≤ k := by exact_mod_cast hk
  rw [mul_add,← mul_div_assoc,mul_comm (k:ℝ) 2]
  linarith only [h]

lemma L_nonneg (m : ℕ) : 0 ≤ L m := by
  apply sum_nonneg
  intro p hp
  exact (v_pos (mem_filter.mp hp).2).le

lemma point_price (hk : 17 ≤ k) (b : ℕ) (hp : p ∈ large N) :
    ((hits b k p).card:ℝ)*v p ≤
      6*k*(v p)^2 + ((hits b k p).card:ℝ)/(16*k) := by
  have hl := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hr : (193:ℝ) ≤ p := by exact_mod_cast hl
  have kr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have h : 1/(p:ℝ) ≤ v p := one_div_le_one_div_of_le
    (by linarith : (0:ℝ) < p-2) (by linarith)
  have hv := v_pos (show 5 ≤ p by omega)
  by_cases hc : (hits b k p).card = 0
  · rw [hc,Nat.cast_zero,zero_mul,zero_div,add_zero];positivity
  have hc' : (1:ℝ) ≤ (hits b k p).card := Nat.one_le_cast.mpr (by omega)
  have ht := cnt_real b k (mem_filter.mp hp).2 (by omega)
  have hh : ((hits b k p).card:ℝ) ≤ 2*k*v p+1 := by
    rw [div_eq_mul_one_div (2 * (k:ℝ))] at ht
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _)
  have he : v p ≤ 4*k*(v p)^2 + ((hits b k p).card:ℝ)/(16*k) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [hc',sq_nonneg (8*k*v p-1)]
  linarith only [mul_le_mul_of_nonneg_right hh hv.le,he]

lemma tail_cost (N : ℕ) :
    ∑ p ∈ large N, (v p)^2 ≤ 1/190 := by
  let f (i : ℕ) := 1 / ((i:ℝ)+190)
  have hf (i : ℕ) : 0 ≤ f i - f (i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast;linarith
  have hg : ∑ p ∈ large N, (v p)^2 ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
    refine sum_le_sum_of_injOn (fun p => p-193) ?_ ?_ ?_ ?_
    · intro p hp q hq he
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
      dsimp at he;omega
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp (mem_filter.mp hp).1
      rw [mem_range];omega
    · intro p hp
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hr : (193:ℝ) ≤ p := by exact_mod_cast hp'
      have h₁ : (0:ℝ) < p-3 := by linarith
      have h₂ : (0:ℝ) < p-2 := by linarith
      dsimp [v,f]
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hp',Nat.cast_ofNat,
        show (p:ℝ)-193+190=p-3 by ring,show (p:ℝ)-193+1+190=p-2 by ring]
      field_simp
      linarith
    · exact fun i _ _ => hf i
  rw [sum_range_sub'] at hg
  exact hg.trans ((sub_le_self _ (by unfold f;positivity)).trans (by norm_num [f]))

lemma at_one (hm : 0 < m) (h : m ≤ 2^(k+1)) (N : ℕ) :
    7 * ((large N).filter (fun p => p ∣ m)).card ≤ k+1 := by
  let T := (large N).filter fun p => p ∣ m
  have hs : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hm.ne'⟩
  have hd := (prod_dvd_prod_of_subset T m.primeFactors (fun i => i) hs).trans
    (Nat.prod_primeFactors_dvd m)
  have hpow : 2^(7*T.card) ≤ 2^(k+1) := by
    rw [pow_mul]
    refine (pow_card_le_prod T (fun p => p) (2^7) ?_).trans ((Nat.le_of_dvd hm hd).trans h)
    intro p hp
    exact le_trans (by decide : 2^7 ≤ 193) (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

lemma at_all (hk : 17 ≤ k) (hb : 0 < b) (hb' : b + 12*k ≤ 2^(k+1)) (N : ℕ) :
    ∑ p ∈ large N, ((hits b k p).card:ℝ) ≤ (k:ℝ)^2*(8/25) := by
  have h : 7 * ∑ p ∈ large N, (hits b k p).card ≤ (2*k+1)*(k+1) := by
    simp only [hits,Finset.card_filter]
    rw [sum_comm,mul_sum]
    apply le_trans (b:=∑ _i ∈ range (2*k+1), (k+1))
    · apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rw [← card_filter]
      exact at_one (by omega : 0 < b+6*i) (le_trans (by omega) hb') N
    · simp
  have hr : 7 * (∑ p ∈ large N, ((hits b k p).card:ℝ)) ≤
      (2*(k:ℝ)+1)*((k:ℝ)+1) := by exact_mod_cast h
  have hk' : (17:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [hr,hk',sq_nonneg ((k:ℝ)-17)]

lemma large_price (hk : 17 ≤ k) (hb : 0 < b) (hb' : b + 12*k ≤ 2^(k+1)) (N : ℕ) :
    (∑ p ∈ large N, ((hits b k p).card:ℝ)*v p) ≤ k*(52/1000:ℝ) := by
  have kr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  refine (sum_le_sum (s:=large N) fun p hp => point_price hk b hp).trans ?_
  rw [sum_add_distrib,← mul_sum,← Finset.sum_div]
  refine (add_le_add (mul_le_mul_of_nonneg_left (tail_cost N) (by positivity : 0 ≤ 6*(k:ℝ)))
    (div_le_div_of_nonneg_right (at_all hk hb hb' N) (by positivity))).trans ?_
  field_simp
  linarith

lemma price_on_interval (m N : ℕ) (hm : 0 < m) (hN : m ≤ N) (_hl : 192 ≤ N) :
    L m = (∑ p ∈ small, if p ∣ m then v p else 0) +
      ∑ p ∈ large N, if p ∣ m then v p else 0 := by
  have eq : D m = (small ∪ large N).filter (fun p => p ∣ m) := by
    ext p
    simp only [D,small,large,mem_union,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hd,_⟩,hh⟩
      have ha := (Nat.le_of_dvd hm hd).trans hN
      refine ⟨?_,hd⟩
      rcases le_or_gt p 192 with h|h
      · exact Or.inl ⟨⟨hh,h⟩,hp⟩
      exact Or.inr ⟨⟨h,ha⟩,hp⟩
    · rintro ⟨(⟨hh,hp⟩|⟨hh,hp⟩),hd⟩ <;> exact ⟨⟨hp,hd,hm.ne'⟩,by omega⟩
  have hh : Disjoint small (large N) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hv := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hv' := (mem_Icc.mp (mem_filter.mp hp').1).1
    omega
  rw [L,eq,sum_filter,sum_union hh]

lemma price_swap (b k : ℕ) (s : Finset ℕ) :
    (∑ i ∈ range (2*k+1), ∑ p ∈ s, if p ∣ b+6*i then v p else 0) =
      ∑ p ∈ s, ((hits b k p).card:ℝ) * v p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

lemma interval_bound (hk : 17 ≤ k) (hb : 0 < b) (hb' : b+12*k ≤ 2^(k+1)) :
    (∑ i ∈ range (2*k+1), L (b+6*i)) ≤ k*(392/1000:ℝ) := by
  let N := 2^(k+1)
  have hn : 192 ≤ N :=
    le_trans (by decide : 192 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := small_price hk b
  have hl := large_price hk hb hb' N
  calc
    _ = ∑ i ∈ range (2*k+1),
        ((∑ p ∈ small, if p ∣ b+6*i then v p else 0) +
          ∑ p ∈ large N, if p ∣ b+6*i then v p else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      exact price_on_interval _ N (by omega) (le_trans (by omega) hb') hn
    _ ≤ _ := by rw [sum_add_distrib,price_swap,price_swap];linarith only [hs,hl]

lemma sides (h : 6*k ≤ n) :
    ∑ i ∈ range (2*k+1), L (n-6*k+6*i) =
      (∑ j ∈ Icc 1 k, (L (n+6*j)+L (n-6*j))) + L n := by
  have he : Icc 1 k = Ico 1 (k+1) := by ext j;simp
  rw [he,sum_add_distrib,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel,
    show 2*k+1=k+(k+1) by omega,sum_range_add,sum_range_succ' (n:=k)]
  have heq : (∑ i ∈ range k, L (n-6*k+6*i)) =
      ∑ i ∈ range k, L (n-6*(1+i)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    omega
  have heq' : (∑ i ∈ range k, L (n-6*k+6*(k+(i+1)))) =
      ∑ i ∈ range k, L (n+6*(1+i)) := by
    apply sum_congr rfl
    intro i _
    congr 1
    omega
  rw [heq,heq',show n-6*k+6*(k+0)=n by omega]
  ring

lemma bit_window {n : ℕ} (hn : 65536 ≤ n) :
    let k := Nat.log 2 n + 1
    17 ≤ k ∧ 6*k < n ∧ n+6*k ≤ 2^(k+1) := by
  have ht : 16 ≤ Nat.log 2 n := by
    exact le_trans (by decide : 16 ≤ Nat.log 2 65536) (Nat.log_mono_right hn)
  have hc (t : ℕ) (h : 16 ≤ t) : 6*(t+1) < 2^t := by
    induction t,h using Nat.le_induction with
    | base => decide
    | succ t h ih => rw [pow_succ];omega
  have hl := (hc _ ht).trans_le (Nat.pow_log_le_self 2 (by omega : n≠0))
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  dsimp
  rw [pow_succ 2 (Nat.log 2 n+1)]
  omega

lemma S_pos (m : ℕ) : 0 < S m := by
  apply prod_pos
  intro p hp
  exact add_pos zero_lt_one (v_pos (mem_filter.mp hp).2)

lemma S_bound (m : ℕ) : S m ≤ Real.exp (L m) := by
  rw [L,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    exact (add_pos zero_lt_one (v_pos (mem_filter.mp hp).2)).le
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem window (hk : 17 ≤ k) (hn : 6*k < n) (hu : n+6*k ≤ 2^(k+1)) :
    (∏ j ∈ Icc 1 k, S (n+6*j)*S (n-6*j)) ≤ (3/2:ℝ)^k := by
  have hl := interval_bound hk (show 0 < n-6*k by omega) (by omega)
  rw [sides hn.le] at hl
  have hb : (392/1000:ℝ) ≤ Real.log (3/2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith only [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have ha : (∑ j ∈ Icc 1 k, (L (n+6*j)+L (n-6*j))) ≤ k*Real.log (3/2) :=
    (le_trans (le_add_of_nonneg_right (L_nonneg n)) hl).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k))
  have hw := Real.exp_le_exp.mpr ha
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3/2),Real.exp_sum] at hw
  apply le_trans _ hw
  apply prod_le_prod₀
  · intro i _
    exact (mul_pos (S_pos _) (S_pos _)).le
  intro i _
  rw [Real.exp_add]
  exact mul_le_mul (S_bound _) (S_bound _) (S_pos _).le (Real.exp_pos _).le

end
end G018Window

theorem Conjectures.Goldbach.Gn45LadderSingularProduct :
    (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n + 1
      let S := fun m : ℕ =>
        ∏ p ∈ m.primeFactors.filter (fun p => 5 ≤ p), (1 + 1 / ((p:ℝ)-2))
      (∏ j ∈ Finset.Icc 1 k, S (n+6*j) * S (n-6*j)) ≤ (3/2:ℝ)^k) := by
  intro n hn he
  obtain ⟨h1,h2,h3⟩ := G018Window.bit_window hn
  exact G018Window.window h1 h2 h3
