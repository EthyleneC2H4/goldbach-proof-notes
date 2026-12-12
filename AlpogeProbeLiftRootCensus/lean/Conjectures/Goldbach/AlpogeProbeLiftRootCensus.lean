import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Functor

namespace RootCensus
open Finset

-- Split the required power between the two factors, including zero factors.
lemma splitPower {p : ℤ} (hp : Prime p) (k : ℕ) (x y : ℤ)
    (h : p^k ∣ x*y) : ∃ i j : ℕ, i+j=k ∧ p^i ∣ x ∧ p^j ∣ y := by
  induction k generalizing x y with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ k ih =>
    have hd : p ∣ x*y := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
    rw [pow_succ'] at h
    rcases hp.dvd_or_dvd hd with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [mul_assoc] at h
      obtain ⟨i,j,he,hi,hj⟩ := ih u y ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
      exact ⟨i+1,j,by omega,by rw [pow_succ'];exact mul_dvd_mul_left p hi,hj⟩
    · rw [mul_left_comm x] at h
      obtain ⟨i,j,he,hi,hj⟩ := ih x u ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
      exact ⟨i,j+1,by omega,hi,by rw [pow_succ'];exact mul_dvd_mul_left p hj⟩

lemma countClass (m a b : ℕ) (hm : 0 < m) :
    ((range (m*b)).filter (fun x => x % m = a % m)).card = b := by
  rw [card_filter]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have h : (∑ x ∈ range m, if (m*b+x) % m = a % m then (1:ℕ) else 0) = 1 := by
      calc
        _ = ∑ x ∈ range m, if x = a % m then (1:ℕ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hx)]
        _ = 1 := by simp [Nat.mod_lt a hm]
    rw [h]

lemma countZero (p k t : ℕ) (hp : 0 < p) (ht : t ≤ k) :
    ((range (p^k)).filter (fun x : ℕ => (p : ℤ)^t ∣ (x : ℤ))).card = p^(k-t) := by
  have h (x : ℕ) : (p : ℤ)^t ∣ (x : ℤ) ↔ x % (p^t) = 0 % (p^t) := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact Nat.modEq_zero_iff_dvd.symm
  have hc := countClass (p^t) 0 (p^(k-t)) (pow_pos hp _)
  rw [← pow_add, Nat.add_sub_of_le ht] at hc
  simpa only [h] using hc

lemma countShift (N p k t : ℕ) (hp : 0 < p) (ht : t ≤ k) :
    ((range (p^k)).filter (fun x : ℕ => (p : ℤ)^t ∣ (N : ℤ) - x)).card = p^(k-t) := by
  have h (x : ℕ) : (p : ℤ)^t ∣ (N : ℤ)-x ↔ x % (p^t) = N % (p^t) := by
    rw [← Nat.cast_pow]
    exact Nat.modEq_iff_dvd.symm
  have hc := countClass (p^t) N (p^(k-t)) (pow_pos hp _)
  rw [← pow_add, Nat.add_sub_of_le ht] at hc
  simpa only [h] using hc

lemma shift {N x P : ℤ} (hN : P ∣ N) : P ∣ N-x ↔ P ∣ x := by
  constructor
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub hN h
  · exact fun h => dvd_sub hN h

end RootCensus

open RootCensus Finset

theorem Conjectures.Goldbach.AlpogeProbeLiftRootCensus : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → 0 < N →
      let v := N.factorization p
      ((Finset.range (p^k)).filter fun x => (↑p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x)).card = if k ≤ 2*v then p^(k/2) else 2*p^v) := by
  classical
  intro N p hp k _hk hN v
  have hd (t : ℕ) : (p : ℤ)^t ∣ (N : ℤ) ↔ t ≤ v := by
    rw [← Nat.cast_pow,Int.natCast_dvd_natCast]
    exact hp.pow_dvd_iff_le_factorization hN.ne'
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := fun _ _ h => Int.ofNat_inj.mp h
  simp only [Finset.bind_def, Finset.pure_def,Finset.sup_singleton_apply,Finset.filter_image]
  have hcard (s : Finset ℕ) : (@Finset.image ℕ ℤ (fun a b => Classical.propDecidable (a=b)) Nat.cast s).card = s.card := by
    let : DecidableEq ℤ := fun a b => Classical.propDecidable (a=b)
    exact Finset.card_image_of_injective s hinj
  refine (hcard _).trans ?_
  have hs := splitPower (Nat.prime_iff_prime_int.mp hp) k
  split
  · rename_i hk
    -- At shallow depth the roots form one residue class.
    let t := k-k/2
    have ht : t ≤ k := Nat.sub_le _ _
    have hn := (hd t).mpr (by dsimp [t];omega)
    have he (x : ℕ) :
        (p : ℤ)^k ∣ (x : ℤ)*((N : ℤ)-x) ↔ (p : ℤ)^t ∣ (x : ℤ) := by
      constructor
      · intro h
        obtain ⟨i,j,hij,hi,hj⟩ := hs _ _ h
        by_cases ht' : t ≤ i
        · exact (pow_dvd_pow _ ht').trans hi
        · exact (shift hn).mp ((pow_dvd_pow _ (by dsimp [t] at *;omega : t ≤ j)).trans hj)
      · intro hx
        have hy : (p : ℤ)^t ∣ (N : ℤ)-x := (shift hn).mpr hx
        have hd' := mul_dvd_mul hx hy
        rw [← pow_add] at hd'
        exact (pow_dvd_pow _ (by dsimp [t];omega : k ≤ t+t)).trans hd'
    simp only [he]
    rw [countZero p k t hp.pos ht]
    congr 1
    dsimp [t];omega
  · rename_i hk
    -- At greater depth the two classes separate at exponent k-v.
    let t := k-v
    have ht : t ≤ k := Nat.sub_le _ _
    have hvt : v < t := by dsimp [t];omega
    have hn := (hd v).mpr le_rfl
    have he (x : ℕ) :
        (p : ℤ)^k ∣ (x : ℤ)*((N : ℤ)-x) ↔
        ((p : ℤ)^t ∣ (x : ℤ) ∨ (p : ℤ)^t ∣ (N : ℤ)-x) := by
      constructor
      · intro h
        obtain ⟨i,j,hij,hi,hj⟩ := hs _ _ h
        have hh : min i j ≤ v := by
          apply (hd _).mp
          have hx := (pow_dvd_pow (p : ℤ) (min_le_left i j)).trans hi
          have hy := (pow_dvd_pow (p : ℤ) (min_le_right i j)).trans hj
          simpa using dvd_add hy hx
        by_cases hti : t ≤ i
        · exact Or.inl ((pow_dvd_pow _ hti).trans hi)
        · exact Or.inr ((pow_dvd_pow _ (by dsimp [t] at *;omega : t ≤ j)).trans hj)
      · rintro (hx|hy)
        · have hv := (pow_dvd_pow (p:ℤ) hvt.le).trans hx
          have h := mul_dvd_mul hx ((shift (x := (x:ℤ)) hn).mpr hv)
          rwa [← pow_add,show t+v=k by dsimp [t];omega] at h
        · have hv := (pow_dvd_pow (p:ℤ) hvt.le).trans hy
          have h := mul_dvd_mul ((shift hn).mp hv) hy
          rwa [← pow_add,show v+t=k by dsimp [t];omega] at h
    have hdis : Disjoint ((range (p^k)).filter fun x : ℕ => (p:ℤ)^t ∣ (x:ℤ))
        ((range (p^k)).filter fun x : ℕ => (p:ℤ)^t ∣ (N:ℤ)-x) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hu := dvd_add (mem_filter.mp hy).2 (mem_filter.mp hx).2
      exact (not_le.mpr hvt) ((hd _).mp (by simpa using hu))
    simp only [he,filter_or]
    rw [card_union_of_disjoint hdis,countZero p k t hp.pos ht,countShift N p k t hp.pos ht,
      show k-t=v by dsimp [t];omega,two_mul]
