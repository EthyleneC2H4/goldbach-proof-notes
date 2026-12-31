import NeighborGridSharp
import Mathlib.Data.Nat.Factors

/-!
The sieve bound in the original criterion permits four prime factors
with multiplicity. The least possible positive-step center at which
there are four is 998, with a unique tuple.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace NeighborGrid
variable {n p q h : ℕ}

lemma rough (hs : Admissible n p q h) :
    5 ≤ q.minFac ∧ q < q.minFac^5 ∧ 1 < q := by
  have hd := (wheel hs).1
  obtain ⟨he,hl,hr,hz,hf⟩ := hs
  obtain ⟨⟨_,_,_,u,v,_,_⟩,h₅⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h he hl hr).mp hf
  have hq := u.two_le
  have ha := v.eq_two_or_odd
  have hb := avoid (r:=3) v (by decide) (by omega)
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have ht := Nat.minFac_dvd q
  refine ⟨hm.five_le_of_ne_two_of_ne_three ?_ ?_,by omega,by omega⟩
  · intro hh
    rw [hh] at ht
    omega
  intro hh
  rw [hh] at ht
  omega

lemma gap_prod (l : List ℕ) (a : ℕ) (h : ∀ x ∈ l, a ≤ x) :
    a^l.length ≤ l.prod ∧
      (l.prod = a^l.length ∨ (a+1)*a^l.length ≤ a*l.prod) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : a ≤ x := h x (by simp)
    obtain ⟨hl,hg⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,List.prod_cons,pow_succ']
    refine ⟨Nat.mul_le_mul hx hl,?_⟩
    rcases hx.eq_or_lt with rfl|hu
    · rcases hg with hprod|hh
      · exact Or.inl (by rw [hprod])
      right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hh
    right
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hl)

lemma factors_floor (a : ℕ) (hq : 1 < q) (hm : a ≤ q.minFac) :
    a^q.primeFactorsList.length ≤ q ∧
    (q = a^q.primeFactorsList.length ∨ (a+1)*a^q.primeFactorsList.length ≤ a*q) := by
  have hx (x) (hx : x ∈ q.primeFactorsList) : a ≤ x :=
    hm.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
      (Nat.dvd_of_mem_primeFactorsList hx))
  simpa only [Nat.prod_primeFactorsList (by omega : q ≠ 0)] using gap_prod _ a hx

theorem factor_count (hs : Admissible n p q h) : q.primeFactorsList.length ≤ 4 := by
  obtain ⟨hm,h₅,hq⟩ := rough hs
  have hx := (factors_floor q.minFac hq le_rfl).1
  by_contra! hi
  have ht : q.minFac^5 ≤ q.minFac^q.primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega) hi
  omega

theorem first_four (hs : Admissible n p q h)
    (hc : q.primeFactorsList.length = 4) (hu : n ≤ 998) :
    n = 998 ∧ p = 373 ∧ q = 625 ∧ h = 24 := by
  obtain ⟨hm,_,hq⟩ := rough hs
  have h₄ := (factors_floor 5 hq hm).2
  rw [hc] at h₄
  norm_num at h₄
  have hd := (wheel hs).1
  obtain ⟨he,hl,hr,hz,hf⟩ := hs
  obtain ⟨⟨a,b,_,u,v,f,_⟩,_⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h he hl hr).mp hf
  have hq' : q = 625 := by omega
  subst q
  have hh : h = 24 := by
    have hx : h = 6 ∨ h = 12 ∨ h = 18 ∨ h = 24 ∨ h = 30 := by omega
    rcases hx with h'|h'|h'|h'|h' <;> subst h
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime (625+2*6)) v)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime (625+2*12)) v)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime (625-2*18)) u)
    · rfl
    exact False.elim ((by decide +kernel : ¬ Nat.Prime (625-2*30)) u)
  subst h
  have hb := b.eq_two_or_odd
  have hp : p = 373 := by
    have hx : p = 361 ∨ p = 363 ∨ p = 365 ∨ p = 367 ∨ p = 369 ∨ p = 371 ∨ p = 373 := by omega
    rcases hx with h'|h'|h'|h'|h'|h'|h' <;> subst p
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime 361) b)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime 363) b)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime 365) b)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime (367-24)) a)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime 369) b)
    · exact False.elim ((by decide +kernel : ¬ Nat.Prime 371) b)
    rfl
  exact ⟨by omega,hp,rfl,rfl⟩

theorem four_witness :
    Admissible 998 373 625 24 ∧ (625:ℕ).primeFactorsList.length = 4 := by
  refine ⟨⟨rfl,by decide,by decide,by decide,?_⟩,?_⟩
  · apply (Conjectures.Goldbach.NeighborPrimeGridCriterion 998 373 625 24
      rfl (by decide) (by decide)).mpr
    decide +kernel
  rw [show 625 = 5^4 by rfl, Nat.prime_five.primeFactorsList_pow]
  exact List.length_replicate

theorem sharp_four :
    IsLeast {n : ℕ | ∃ p q h, Admissible n p q h ∧ q.primeFactorsList.length = 4} 998 := by
  refine ⟨⟨373,625,24,four_witness⟩,?_⟩
  rintro n ⟨p,q,h,hs,h₄⟩
  rcases le_total n 998 with hl|hr
  · exact (first_four hs h₄ hl).1.ge
  exact hr

end NeighborGrid
#print axioms NeighborGrid.rough
#print axioms NeighborGrid.factor_count
#print axioms NeighborGrid.first_four
#print axioms NeighborGrid.four_witness
#print axioms NeighborGrid.sharp_four
