import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted in part from sesame7, LinnikPrivateOddPrimeSupport
-- (2df9bc2114cdc2528ec62de272ed206fc977d2f6). The set charged here
-- consists only of the shared primes at this shift.
-- Developed with OpenAI Codex.
namespace ShiftBudget
noncomputable section
open Finset Filter Real
open scoped Classical
private def rad (m : ℕ) := m.primeFactors.prod id

private theorem radle {m : ℕ} (hm : 0 < m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)

private theorem radmul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : rad (m*n) ≤ rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hm.ne' hn.ne',← prod_union_inter]
  apply Nat.le_mul_of_pos_right
  apply prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).1.pos

def shared (u J k : ℕ) :=
  (u-2^k).primeFactors.filter fun p =>
    ∃ i ∈ Icc 1 J, i ≠ k ∧ p ∣ (u-2^i)

def D (u J k : ℕ) := (shared u J k).prod id

def P (u J k : ℕ) :=
  ((u-2^k).primeFactors.filter (fun p =>
    Odd ((u-2^k).factorization p) ∧ ∀ i ∈ Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i))).prod id

theorem Dpos (u J k : ℕ) : 0 < D u J k :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos

theorem Ppos (u J k : ℕ) : 0 < P u J k :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos

lemma radical_sq {u J k : ℕ} (hm : 0 < u - 2^k) :
    rad (u-2^k) ^ 2 ≤ (u-2^k) * P u J k * D u J k := by
  let m := u-2^k
  unfold rad P D shared
  rw [prod_filter, prod_filter, ← prod_pow]
  conv => rhs; lhs; lhs; rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have h1 := hpr.one_le
  have hi : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]
    exact hp)
  change p^2 ≤ p^m.factorization p * (if _ then p else 1) * (if _ then p else 1)
  by_cases he : m.factorization p = 1
  · by_cases hl : ∃ i ∈ Icc 1 J, i ≠ k ∧ p ∣ (u-2^i)
    · rw [he, pow_one, ite_eq_left hl]
      split <;> nlinarith [Nat.mul_le_mul_right p (show p ≤ p*p by nlinarith)]
    · have hpriv : ∀ i ∈ Icc 1 J, i ≠ k → ¬p ∣ (u-2^i) :=
        fun i hi hn hd => hl ⟨i,hi,hn,hd⟩
      rw [ite_eq_left (And.intro (show Odd (m.factorization p) by rw [he]; decide) hpriv),
        he,pow_one,ite_eq_right hl,mul_one,pow_two]
  · have hl := Nat.pow_le_pow_right h1 (show 2 ≤ m.factorization p by omega)
    exact (hl.trans (Nat.le_mul_of_pos_right _ (by split <;> omega))).trans
      (Nat.le_mul_of_pos_right _ (by split <;> omega))

lemma log_ineq (δ L A B R V F Z : ℝ)
    (hd : 0 < δ) (hd' : δ < 1) (hL : 0 ≤ L) (hb : 0 ≤ B)
    (h₁ : L ≤ A + (1+δ/16) * (B + R + Z))
    (h₂ : R ≤ L) (h₃ : Z ≤ δ/16 * L) (h₄ : A + 2*B ≤ δ/16 * L)
    (h₅ : 2*R ≤ L + V + F) (h₆ : F ≤ δ/2 * L) :
    (1-δ)*L ≤ V := by
  have h₇ : δ/16 * B ≤ B := by nlinarith
  have h₈ : δ/16 * Z ≤ δ/16 * L := mul_le_mul_of_nonneg_left
    (h₃.trans (by nlinarith)) (by positivity)
  have h₉ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ δ/16 by positivity)
  linarith only [h₁,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

lemma private_large {u J k : ℕ} (ho : Odd u) (hu : 2^J < u) (hk : k ∈ Icc 1 J)
    {δ C : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C)
    (habc : ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      ((x+y:ℕ):ℝ) ≤ C * (rad (x*y*(x+y)):ℝ)^(1+δ/16))
    (hs : (rad u:ℝ) ≤ (u:ℝ)^(δ/16))
    (hU : log C + 2*log 2 ≤ δ/16 * log u)
    (hF : log (D u J k) ≤ δ/2 * log u) :
    (u:ℝ)^(1-δ) ≤ (P u J k:ℝ) := by
  let m := u-2^k
  have hkk := mem_Icc.mp hk
  have hku : 2^k < u := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hkk.2) hu
  have hm : 0 < m := Nat.sub_pos_of_lt hku
  have up := ho.pos
  have hsum : 2^k + m = u := Nat.add_sub_of_le hku.le
  have hcop : Nat.Coprime (2^k) m :=
    (Nat.coprime_sub_self_right hku.le).mpr ((Nat.coprime_two_left.mpr ho).pow_left k)
  have H := habc _ _ (by positivity : 0 < (2:ℕ)^k) hm hcop
  rw [hsum] at H
  have hr (n : ℕ) : 0 < rad n :=
    prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  have hrad : rad (2^k*m*u) ≤ 2 * rad m * rad u := by
    have ha := radmul (by positivity : 0 < (2:ℕ)^k) hm
    have ht : rad (2^k) = 2 := by
      simp [rad,Nat.primeFactors_pow _ (by omega : k ≠ 0), Nat.prime_two.primeFactors]
    rw [ht] at ha
    exact (radmul (by positivity : 0 < 2^k*m) up).trans (Nat.mul_le_mul_right _ ha)
  have hrm := hr m
  have hru := hr u
  have hp := Ppos u J k
  have hf := Dpos u J k
  have ha : (u:ℝ) ≤ C * (2*(rad m:ℝ)*rad u)^(1+δ/16) :=
    H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hrad) (by positivity)) hc.le)
  have hb := Real.log_le_log (by positivity) ha
  rw [log_mul hc.ne' (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hb
  have hz := log_le_log (by positivity) hs
  rw [log_rpow (by positivity)] at hz
  have hsq : (rad m : ℝ)^2 ≤ (u:ℝ) * (P u J k:ℝ) * (D u J k:ℝ) := by
    exact_mod_cast (radical_sq (J := J) hm).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show m ≤ u from Nat.sub_le u _)))
  have he := log_le_log (by positivity) hsq
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at he
  push_cast at he
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by positivity)]
  exact log_ineq _ _ _ _ _ _ _ _ hd hd' (log_natCast_nonneg _) (log_nonneg (by norm_num))
    hb (log_le_log (by positivity) (by exact_mod_cast (radle hm).trans (Nat.sub_le _ _))) hz hU he hF

def budgetProp : Prop := ∀ u J : ℕ, Odd u → 1 ≤ J → 2^J < u →
  ∑ k ∈ Icc 1 J, log (D u J k) ≤ 2*(J:ℝ)^2 * log 2

lemma many {J : ℕ} (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) (good : ℕ → Prop)
    (δ L : ℝ) (hd : 0 < δ) (hL : 0 < L)
    (hlen : (J:ℝ) * (8*log 2) ≤ δ^2*L)
    (hs : ∑ k ∈ Icc 1 J, F k ≤ 2*(J:ℝ)^2 * log 2)
    (ht : ∀ k ∈ Icc 1 J, F k ≤ δ/2 * L → good k) :
    (1-δ)*(J:ℝ) ≤ (((Icc 1 J).filter good).card:ℝ) := by
  let S := (Icc 1 J).filter fun k => ¬good k
  have hl : (S.card:ℝ)*(δ/2*L) ≤ ∑ k ∈ S, F k := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro k hk
    obtain ⟨ha,hb⟩ := mem_filter.mp hk
    exact le_of_not_ge (fun he => hb (ht k ha he))
  have hm := sum_le_sum_of_subset_of_nonneg (f := F)
    (show S ⊆ Icc 1 J from filter_subset _ _) (fun i _ _ => hF i)
  have hb : (S.card:ℝ) ≤ δ * J := by
    apply le_of_mul_le_mul_right _ (show 0 < δ/2*L by positivity)
    have hh := mul_le_mul_of_nonneg_left hlen (show (0:ℝ) ≤ J by positivity)
    linarith only [hl,hm,hs,hh,mul_nonneg (sq_nonneg δ) (mul_nonneg (Nat.cast_nonneg J) hL.le)]
  have hcard : ((Icc 1 J).filter good).card + S.card = J := by
    simpa only [S,Nat.card_Icc,Nat.add_sub_cancel] using
      (card_filter_add_card_filter_not (s := Icc 1 J) good)
  have hc : (((Icc 1 J).filter good).card:ℝ) + S.card = J := by exact_mod_cast hcard
  linarith only [hb,hc]

def ord (p : ℕ) := if h : ∃ d : ℕ, 0 < d ∧ p ∣ 2^d-1 then Nat.find h else 0

lemma ord_le {p d : ℕ} (hd : 0 < d) (h : p ∣ 2^d-1) :
    0 < ord p ∧ ord p ≤ d ∧ p ∣ 2^(ord p)-1 := by
  have he : ∃ r : ℕ, 0 < r ∧ p ∣ 2^r-1 := ⟨d,hd,h⟩
  rw [ord,dite_eq_left he]
  exact ⟨(Nat.find_spec he).1,Nat.find_min' he ⟨hd,h⟩,(Nat.find_spec he).2⟩

lemma gap {u J p i j : ℕ} (ho : Odd u) (hu : 2^J < u)
    (hi : i ∈ Icc 1 J) (hj : j ∈ Icc 1 J)
    (hpi : p ∣ u-2^i) (hpj : p ∣ u-2^j) (hij : i < j) :
    0 < ord p ∧ ord p ≤ j-i ∧ p ∣ 2^(ord p)-1 := by
  have hpow : 2^j < u := (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2).trans_lt hu
  have hp : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij.le
  have hc : p.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have h' := h.trans hpi
    have h2 : 2 ∣ (2:ℕ)^i := dvd_pow_self _ (by have := (mem_Icc.mp hi).1;omega)
    obtain ⟨v,hv⟩ := ho
    omega
  have ht := Nat.dvd_sub hpi hpj
  rw [show (u-2^i)-(u-2^j) = 2^j-2^i by omega,
    show 2^j-2^i = 2^i*(2^(j-i)-1) by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,← pow_add,show i+(j-i)=j by omega]] at ht
  exact ord_le (by omega : 0 < j-i) ((hc.pow_right i).dvd_of_dvd_mul_left ht)

def allP (u J : ℕ) := (Icc 1 J).biUnion (shared u J)
def hits (u J p : ℕ) := (Icc 1 J).filter (fun i => p ∈ shared u J i)

lemma order_data {u J p : ℕ} (ho : Odd u) (hu : 2^J < u) (hp : p ∈ allP u J) :
    ord p ∈ Icc 1 J ∧ p ∈ (2^(ord p)-1 : ℕ).primeFactors := by
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hp,i,hi,ne,hd⟩ := mem_filter.mp hp
  have hp' := Nat.mem_primeFactors.mp hp
  have h : 0 < ord p ∧ ord p ≤ J ∧ p ∣ 2^(ord p)-1 := by
    have := mem_Icc.mp hk
    have := mem_Icc.mp hi
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨ha,hb,hc⟩ := gap ho hu hi hk hd hp'.2.1 h
      exact ⟨ha,by omega,hc⟩
    · obtain ⟨ha,hb,hc⟩ := gap ho hu hk hi hp'.2.1 hd h
      exact ⟨ha,by omega,hc⟩
  have h2 : 2 ≤ (2:ℕ)^ord p := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ ord p from h.1)
  exact ⟨mem_Icc.mpr ⟨h.1,h.2.1⟩,Nat.mem_primeFactors.mpr ⟨hp'.1,h.2.2,by omega⟩⟩

lemma separated_count {u J p : ℕ} (ho : Odd u) (hu : 2^J < u) (hp : p ∈ allP u J) :
    (hits u J p).card ≤ J / ord p + 1 := by
  have hd : 0 < ord p := (mem_Icc.mp (order_data ho hu hp).1).1
  have aux (i j : ℕ) (hi : i ∈ hits u J p) (hj : j ∈ hits u J p)
      (he : i / ord p = j / ord p) (hlt : i < j) : False := by
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨_,h,_⟩ := gap ho hu hi hj
      (Nat.mem_primeFactors.mp (mem_filter.mp ha).1).2.1
      (Nat.mem_primeFactors.mp (mem_filter.mp hb).1).2.1 hlt
    have h1 := Nat.div_mul_le_self i (ord p)
    have h2 : j < (i / ord p + 1)*ord p := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    rw [add_mul,one_mul] at h2
    omega
  rw [← card_range (J / ord p + 1)]
  refine card_le_card_of_injOn (fun i => i / ord p) ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp (show i ∈ hits u J p from hi)).1).2))
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt (aux j i hj hi he.symm)) (le_of_not_gt (aux i j hi hj he))

lemma log_shared (u J k : ℕ) :
    log (D u J k) = ∑ p ∈ shared u J k, log p := by
  have h (p : ℕ) (hp : p ∈ shared u J k) : (p:ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.ne_zero
  rw [D,Nat.cast_prod]
  exact log_prod h

lemma by_prime (u J : ℕ) :
    ∑ k ∈ Icc 1 J, log (D u J k) =
    ∑ p ∈ allP u J, ((hits u J p).card:ℝ)*log p := by
  simp_rw [log_shared]
  trans ∑ k ∈ Icc 1 J, ∑ p ∈ allP u J, if p ∈ shared u J k then log p else 0
  · refine sum_congr rfl fun k hk => ?_
    have hs : shared u J k ⊆ allP u J := fun p hp => mem_biUnion.mpr ⟨k,hk,hp⟩
    rw [sum_ite_mem,inter_eq_right.mpr hs]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma order_cost {u J : ℕ} (ho : Odd u) (hu : 2^J < u)
    (d : ℕ) (hd : d ∈ Icc 1 J) :
    ∑ p ∈ (allP u J).filter (fun p => ord p = d),
      ((hits u J p).card:ℝ)*log p ≤ 2*(J:ℝ)*log 2 := by
  obtain ⟨hp,hj⟩ := mem_Icc.mp hd
  let A := (allP u J).filter (fun p => ord p = d)
  have hsub : A ⊆ (2^d-1:ℕ).primeFactors := by
    intro p h
    obtain ⟨ha,he⟩ := mem_filter.mp h
    rw [← he]
    exact (order_data ho hu ha).2
  have ht : ∑ p ∈ A, log p ≤ (d:ℝ) * log 2 := by
    have h : (∏ p ∈ A, p) ≤ 2^d := by
      have h2 : 2 ≤ (2:ℕ)^d := by
        simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hp
      apply le_trans _ (show 2^d-1 ≤ (2:ℕ)^d from Nat.sub_le _ _)
      exact Nat.le_of_dvd (by omega)
        ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
    have h0 (p : ℕ) (hy : p ∈ A) : 0 < (p:ℝ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp (hsub hy)).1.pos
    have hv := log_le_log (prod_pos h0) (show (∏ p ∈ A,(p:ℝ)) ≤ 2^d by rw [← Nat.cast_prod];exact_mod_cast h)
    rwa [log_prod (fun i hi => (h0 i hi).ne'),log_pow] at hv
  calc
    _ ≤ ∑ p ∈ A, (((J/d:ℕ):ℝ)+1)*log p := by
      refine sum_le_sum fun p h => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
      obtain ⟨ha,he⟩ := mem_filter.mp h
      have hh := separated_count ho hu ha
      rw [he] at hh
      exact_mod_cast hh
    _ = (((J/d:ℕ):ℝ)+1)*∑ p ∈ A, log p := (mul_sum ..).symm
    _ ≤ (((J/d:ℕ):ℝ)+1)*((d:ℝ)*log 2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
      have hm : (J/d+1)*d ≤ 2*J := by rw [add_mul,one_mul];have := Nat.div_mul_le_self J d;omega
      exact_mod_cast hm

theorem shared_budget : budgetProp := by
  intro u J ho _ hu
  rw [by_prime,← sum_fiberwise_of_maps_to (s := allP u J) (t := Icc 1 J) (g := ord)
    (fun p hp => (order_data ho hu hp).1)]
  refine (sum_le_sum (fun d hd => order_cost ho hu d hd)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end
end ShiftBudget
open ShiftBudget Finset Filter Real

theorem Conjectures.Goldbach.LinnikLogarithmicPrivateSupport : (by
  classical
  exact
    let privatePart := fun u J k : ℕ =>
      let m := u-2^k
      (m.primeFactors.filter fun p => Odd (m.factorization p) ∧
        ∀ i ∈ Finset.Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)).prod id
    let len := fun (δ : ℝ) (x : ℕ) => ⌊δ^2 * Real.log (x : ℝ) / (8 * Real.log 2)⌋₊
    let good := fun (δ : ℝ) (x u : ℕ) =>
      ((1-δ)*(len δ x : ℝ) ≤
        (((Finset.Icc 1 (len δ x)).filter fun k =>
           (x : ℝ)^(1-δ) ≤ (privatePart u (len δ x) k : ℝ)).card : ℝ))
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ U : ℕ, ∀ u ≥ U, Odd u →
      (rad u : ℝ) ≤ (u : ℝ)^(δ/16) → good δ u u) := by
  intro privatePart len good rad₀ abc δ hd hd'
  obtain ⟨C,hC,habc⟩ := abc (δ/16) (by positivity)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.1
  filter_upwards [ht.eventually_ge_atTop ((log C + 2*log 2) / (δ/16)),
    eventually_ge_atTop 2] with u h hu
  intro ho hs
  let J := len δ u
  have hl : 0 < log u := log_pos (by exact_mod_cast hu)
  have hlen : (J:ℝ) * (8*log 2) ≤ δ^2*log u :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hJ : 2^J < u := by
    have h1 := mul_lt_mul_of_pos_right (show δ^2 < 1 by nlinarith) hl
    have he : ((2:ℝ)^J) < u := by
      rw [← log_lt_log_iff (by positivity) (by positivity),log_pow]
      linarith only [hlen,h1,hl]
    exact_mod_cast he
  have hU : log C + 2*log 2 ≤ δ/16 * log u :=
    (div_le_iff₀' (by positivity)).mp h
  by_cases hj : 1 ≤ J
  · refine many (fun k => log (D u J k)) (fun _ => log_natCast_nonneg _)
      (fun k => (u:ℝ)^(1-δ) ≤ (privatePart u J k : ℝ)) δ (log u) hd hl hlen
      (shared_budget u J ho hj hJ) ?_
    exact fun k hk => private_large ho hJ hk hd hd' hC habc hs hU
  · have hz : len δ u = 0 := by change J = 0; omega
    simp [good,hz]
