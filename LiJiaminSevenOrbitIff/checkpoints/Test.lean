import Mathlib

/- Seven-orbit criterion of Jiamin Li. Source and rule of iteration:
   https://www.zhihu.com/question/46747265/answer/2120838103833355324
   The arithmetic verification and orbit proof were developed with OpenAI
   GPT-6 via Codex for the Goldbach desk. -/
noncomputable section

namespace G018Orbit
open ArithmeticFunction (cardFactors cardFactors_mul cardFactors_pow cardFactors_apply_prime
  cardFactors_eq_one_iff_prime cardFactors_pos_iff_one_lt)

def step (x : ℕ) :=
  if x = 1 then 1
  else if x % 4 = 3 then
    if cardFactors ((x+1)/2).divisors.card = 2 then x+1 else 3*x+1
  else if x % 4 = 2 then x / 2
  else if x % 4 = 1 then x-4
  else 6 * 2 ^ (cardFactors x) - 1

def val (a b : ℕ) := 2^a * 3^(b-1) - 1
def next (a b : ℕ) := if a.Prime ∧ b.Prime then val (a+b) 2 else val (a-1) (b+1)

lemma check_pair (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    cardFactors (a*b) = 2 ↔ a.Prime ∧ b.Prime := by
  rw [cardFactors_mul (by omega) (by omega),← cardFactors_eq_one_iff_prime,
    ← cardFactors_eq_one_iff_prime]
  have h := cardFactors_pos_iff_one_lt.mpr (show 1<a by omega)
  have g := cardFactors_pos_iff_one_lt.mpr (show 1<b by omega)
  omega

lemma transitions (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    step (step (val a b)) = next a b ∧ val a b ≠ 1 := by
  let m := 2^(a-1)*3^(b-1)
  have hm : 2 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a-1 ≠ 0)) _
  have hp : 0 < m := by unfold m; positivity
  have hq : 2*m = 2^a*3^(b-1) := by
    unfold m
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have hv : val a b + 1 = 2*m := by
    unfold val
    rw [← hq]
    omega
  have h3 : val a b % 4 = 3 := by omega
  have hne : val a b ≠ 1 := by omega
  refine ⟨?_,hne⟩
  have hv' : (val a b + 1)/2=m := by omega
  have hc : m.divisors.card=a*b := by
    have cop : Nat.Coprime (2^(a-1)) (3^(b-1)) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    rw [show m=_ from rfl,cop.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two,
      Nat.divisors_prime_pow (by decide : Nat.Prime 3),Finset.card_map,Finset.card_map,
      Finset.card_range,Finset.card_range,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  have hs : step (val a b) = if a.Prime ∧ b.Prime then val a b+1 else 3*val a b+1 := by
    rw [step,ite_eq_right hne,ite_eq_left h3,hv',hc]
    simp only [check_pair a b ha hb]
  rw [hs,next]
  split
  · have h0 := show (val a b+1) % 4=0 by omega
    have he : cardFactors (val a b+1) = a+b-1 := by
      rw [hv,hq,cardFactors_mul (by positivity) (by positivity),cardFactors_pow,cardFactors_pow,
        cardFactors_apply_prime Nat.prime_two,cardFactors_apply_prime (by decide : Nat.Prime 3)]
      omega
    rw [step,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),he,val]
    rw [show a+b=(a+b-1)+1 by omega] -- exponent
    simp only [Nat.add_sub_cancel,Nat.reduceSub,pow_succ]
    omega
  · have h0 : (3*val a b+1) % 4=2 := by omega
    rw [step,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left h0]
    have he : val (a-1) (b+1)=m*3-1 := by
      rw [val,Nat.add_sub_cancel]
      unfold m
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [he]
    omega

def Safe (x : ℕ) := ∀ k : ℕ, step^[k] x ≠ 1

lemma advance (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Safe (val a b)) :
    Safe (next a b) := by
  intro k
  rw [← (transitions a b ha hb).1]
  exact h (k+2)

lemma stop (x : ℕ) (h : x % 4=1) : ¬ Safe x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    have h1 : x ≠ 1 := hx 0
    have hs : step x = x-4 := by rw [step,ite_eq_right h1,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left h]
    refine ih (x-4) (by omega) (by omega) ?_
    intro k
    rw [← hs]
    exact hx (k+1)

lemma terminal (b : ℕ) : ¬ Safe (val 1 b) := by
  apply stop
  have hv : Odd (3^(b-1):ℕ) := (by decide : Odd (3:ℕ)).pow
  rw [Nat.odd_iff] at hv
  rw [val,pow_one]
  omega

def Rep (N : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N
def All := ∀ N : ℕ, 4 ≤ N → Even N → Rep N

lemma scan (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Safe (val a b)) :
    Rep (a+b) ∧ Safe (val (a+b) 2) := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    have hn := advance a b ha hb h
    by_cases hp : a.Prime ∧ b.Prime
    · rw [next,ite_eq_left hp] at hn
      exact ⟨⟨a,b,hp.1,hp.2,rfl⟩,hn⟩
    · rw [next,ite_eq_right hp] at hn
      have h3 : 3 ≤ a := by
        by_contra! hf
        rw [show a-1=1 by omega] at hn
        exact terminal _ hn
      have s := ih (a-1) (by omega) (b+1) (by omega) (by omega) hn
      rwa [show a-1+(b+1)=a+b by omega] at s

lemma start : step (step 7) = val 2 2 := by decide +kernel

lemma forward (h : Safe 7) : All := by
  have h₀ : Safe (val 2 2) := by
    rw [← start]
    exact fun k => h (k+2)
  intro N hN he
  suffices Safe (val (N-2) 2) by
    have he' := (scan (N-2) 2 (by omega) (by omega) this).1
    rwa [Nat.sub_add_cancel (by omega)] at he'
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h4 : N=4
    · subst N;exact h₀
    have hv : Even (N-2) := by rw [even_iff_two_dvd] at he ⊢;omega
    have h6 : 6 ≤ N := by rw [even_iff_two_dvd] at he;omega
    have hh := ih (N-2) (by omega) (by omega) hv
    have hr := (scan (N-2-2) 2 (by omega) (by omega) hh).2
    rwa [show N-2-2+2=N-2 by omega] at hr

lemma reach (a b p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (he : p+q=a+b) (hle : p ≤ a) (hb : 2 ≤ b) :
    ∃ k : ℕ, 0 < k ∧ step^[k] (val a b) = val (a+b) 2 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    have ha := hp.two_le.trans hle
    have ht := (transitions a b ha hb).1
    by_cases h : a.Prime ∧ b.Prime
    · rw [next,ite_eq_left h] at ht
      exact ⟨2,by decide,ht⟩
    · have hne : p ≠ a := by
        intro hpa
        exact h ⟨hpa ▸ hp,(show q=b by omega) ▸ hq⟩
      obtain ⟨k,_,hk⟩ := ih (a-1) (by omega) (b+1) (by omega) (by omega) (by omega)
      rw [next,ite_eq_right h] at ht
      refine ⟨k+2,by omega,?_⟩
      rw [Function.iterate_add_apply]
      change step^[k] (step (step (val a b))) = _
      rw [ht,hk,show a-1+(b+1)=a+b by omega]

lemma reverse (h : All) : Safe 7 := by
  have hv (k N : ℕ) (hn : 4 ≤ N) (he : Even N) :
      step^[k] (val (N-2) 2) ≠ 1 := by
    induction k using Nat.strong_induction_on generalizing N with
    | ind k ih =>
      obtain ⟨p,q,hp,hq,heq⟩ := h N hn he
      have hq' := hq.two_le
      obtain ⟨l,hl,hl'⟩ := reach (N-2) 2 p q hp hq (by omega) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hl'
      by_cases hk : l ≤ k
      · have hne := ih (k-l) (by omega) (N+2) (by omega) (he.add (by decide))
        rw [Nat.add_sub_cancel] at hne
        rw [show k=k-l+l by omega,Function.iterate_add_apply,hl']
        exact hne
      intro hh
      have hf : step 1 = 1 := by decide
      rw [show l=l-k+k by omega,Function.iterate_add_apply,hh,Function.iterate_fixed hf] at hl'
      exact (transitions N 2 (by omega) (by omega)).2 hl'.symm
  intro k
  match k with
  | 0 => decide
  | 1 => decide +kernel
  | k+2 =>
    rw [Function.iterate_add_apply]
    change step^[k] (step (step 7)) ≠ 1
    rw [start]
    exact hv k 4 (by decide) (by decide)

end G018Orbit

end


theorem Conjectures.Goldbach.LiJiaminSevenOrbitIff : (by
  classical
  let bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length
  let P (x : ℕ) : ℕ :=
    if x = 1 then 1
    else if x % 4 = 3 then
      if bigOmega ((x + 1) / 2).divisors.card = 2 then x + 1 else 3 * x + 1
    else if x % 4 = 2 then x / 2
    else if x % 4 = 1 then x - 4
    else 6 * 2 ^ (bigOmega x) - 1
  exact (∀ k : ℕ, P^[k] 7 ≠ 1) ↔
    (∀ N : ℕ, 4 ≤ N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N)) := by
  exact ⟨G018Orbit.forward,G018Orbit.reverse⟩
#print axioms Conjectures.Goldbach.LiJiaminSevenOrbitIff
