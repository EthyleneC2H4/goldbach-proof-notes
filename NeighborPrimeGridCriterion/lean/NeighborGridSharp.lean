import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- Among the six pairs, the two opposite corners give the tight
   inequalities. For the three filtered points the complementary
   integer is always q, so the largest sum gives the only sieve bound
   needed. The proof includes h = 0.
   Original proof for the Goldbach desk with OpenAI GPT-6 via Codex. -/


theorem Conjectures.Goldbach.NeighborPrimeGridCriterion : (by
  classical
  exact ∀ (n p q h : ℕ), p+q = n → h ≤ p → 2*h ≤ q →
    let pair := fun N x y : ℕ => x.Prime ∧ y.Prime ∧ x+y=N ∧ N < 3*x ∧ 3*x < 2*N
    let keep := fun N : ℕ => (Finset.range N).filter fun x =>
      x.Prime ∧ N < 3*x ∧ 3*x < 2*N ∧ 1 < N-x ∧ N < (N-x).minFac^5
    ((pair (n-3*h) (p-h) (q-2*h) ∧ pair (n-2*h) p (q-2*h) ∧
      pair (n-h) (p+h) (q-2*h) ∧ pair (n+h) (p-h) (q+2*h) ∧
      pair (n+2*h) p (q+2*h) ∧ pair (n+3*h) (p+h) (q+2*h)) ∧
      (p ∈ keep n ∧ p-h ∈ keep (n-h) ∧ p+h ∈ keep (n+h))) ↔
      ((p-h).Prime ∧ p.Prime ∧ (p+h).Prime ∧ (q-2*h).Prime ∧ (q+2*h).Prime ∧
      q+4*h < 2*p ∧ p+5*h < 2*q) ∧ n+h < q.minFac^5) := by
  intro n p q h hsum hp hq
  have e₀ : n - p = q := by omega
  have e₁ : n - h - (p - h) = q := by omega
  have e₂ : n + h - (p + h) = q := by omega
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_range, e₀, e₁, e₂]
  constructor
  · rintro ⟨⟨a,b,c,d,_,_⟩,_,_,g⟩
    exact ⟨⟨a.1,b.1,c.1,a.2.1,d.2.1,by have := d.2.2.2.1; omega,
      by have := c.2.2.2.2; omega⟩,g.2.2.2.2.2⟩
  · rintro ⟨⟨hm,hm₀,hm₁,hl,hu,hleft,hright⟩,hbound⟩
    have hprime := hl.one_lt
    repeat' first | exact hm | exact hm₀ | exact hm₁ | exact hl | exact hu | apply And.intro | omega

#print axioms Conjectures.Goldbach.NeighborPrimeGridCriterion

/-!
A sharp threshold for the positive-step configurations from the
neighboring prime grid problem. No enumeration is used in the lower
bound. The concrete witness has a composite middle complement.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace NeighborGrid

def pair (N x y : ℕ) :=
  x.Prime ∧ y.Prime ∧ x+y=N ∧ N < 3*x ∧ 3*x < 2*N

def keep (N : ℕ) := (Finset.range N).filter fun x =>
  x.Prime ∧ N < 3*x ∧ 3*x < 2*N ∧ 1 < N-x ∧ N < (N-x).minFac^5

def Fits (n p q h : ℕ) : Prop :=
  ((pair (n-3*h) (p-h) (q-2*h) ∧ pair (n-2*h) p (q-2*h) ∧
    pair (n-h) (p+h) (q-2*h) ∧ pair (n+h) (p-h) (q+2*h) ∧
    pair (n+2*h) p (q+2*h) ∧ pair (n+3*h) (p+h) (q+2*h)) ∧
    (p ∈ keep n ∧ p-h ∈ keep (n-h) ∧ p+h ∈ keep (n+h)))

def Admissible (n p q h : ℕ) : Prop :=
  p+q = n ∧ h ≤ p ∧ 2*h ≤ q ∧ 0 < h ∧ Fits n p q h

variable {n p q h : ℕ}

lemma avoid {a r : ℕ} (ha : Nat.Prime a) (hr : 1 < r) (har : r < a) : a % r ≠ 0 := by
  intro hz
  have h₀ := ha.eq_one_or_self_of_dvd r (Nat.dvd_iff_mod_eq_zero.mpr hz)
  omega

lemma mod_three (hm : h ≤ p) (ha : (p-h)%3 ≠ 0) (hb : p%3 ≠ 0)
    (hc : (p+h)%3 ≠ 0) : 3 ∣ h := by
  have hm₁ : p%3 = ((p-h)%3+h%3)%3 := by
    rw [← Nat.add_mod,Nat.sub_add_cancel hm]
  rw [Nat.add_mod] at hc
  have h1 : (p-h)%3=1 ∨ (p-h)%3=2 := by omega
  have h2 : h%3=0 ∨ h%3=1 ∨ h%3=2 := by omega
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2|h2 <;>
    norm_num [h1,h2] at hm₁ ⊢ <;> norm_num [hm₁,h2] at hb <;> norm_num [hm₁,h2] at hc
lemma wheel (hs : Admissible n p q h) :
    6 ∣ h ∧ 2 ∣ n ∧ 9*h < n ∧ 13*h < 3*p ∧ 14*h < 3*q := by
  obtain ⟨he,hl,hr,h₀,hf⟩ := hs
  obtain ⟨⟨a,b,c,_,e,f,g⟩,_⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h he hl hr).mp hf
  have ha := avoid (r:=3) a (by decide) (by omega)
  have hb := avoid (r:=3) b (by decide) (by omega)
  have hc := avoid (r:=3) c (by decide) (by omega)
  have ha' := a.eq_two_or_odd
  have hb' := b.eq_two_or_odd
  have he' := e.eq_two_or_odd
  have h₂ : 2 ∣ h := by omega
  have h₃ := mod_three hl ha hb hc
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h₂ h₃,
    by omega,by omega,by omega,by omega⟩

lemma initial (hs : Admissible n p q h) (hu : n ≤ 72) :
    n = 72 ∧ p = 37 ∧ q = 35 ∧ h = 6 := by
  obtain ⟨hd,he,hsum,hp,hq⟩ := wheel hs
  obtain ⟨ht,hl,hr,h₀,hf⟩ := hs
  obtain ⟨⟨a,b,c,_,_,f,g⟩,_⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h ht hl hr).mp hf
  have hz : h=6 := by omega
  have hb := b.eq_two_or_odd
  have h3 := avoid (r:=3) b (by decide) (by omega)
  have h5 := avoid (r:=5) b (by decide) (by omega)
  have ha := avoid (r:=5) a (by decide) (by omega)
  have hc := avoid (r:=5) c (by decide) (by omega)
  have hL : 37 ≤ p := by
    by_contra! hn
    have hw : p = 27 ∨ p = 29 ∨ p = 31 ∨ p = 33 ∨ p = 35 := by omega
    rcases hw with hw|hw|hw|hw|hw
    · exact h3 (by rw [hw])
    · exact hc (by rw [hw,hz])
    · exact ha (by rw [hw,hz])
    · exact h3 (by rw [hw])
    · exact h5 (by rw [hw])
  omega

theorem attained : Admissible 72 37 35 6 := by
  refine ⟨rfl,by decide,by decide,by decide,?_⟩
  apply (Conjectures.Goldbach.NeighborPrimeGridCriterion 72 37 35 6 rfl (by decide) (by decide)).mpr
  decide +kernel

theorem sharp : IsLeast {n : ℕ | ∃ p q h, Admissible n p q h} 72 := by
  refine ⟨⟨37,35,6,attained⟩,?_⟩
  rintro n ⟨p,q,h,hs⟩
  rcases le_total n 72 with hl|hr
  · exact (initial hs hl).1.ge
  exact hr
end NeighborGrid
#print axioms NeighborGrid.wheel
#print axioms NeighborGrid.initial
#print axioms NeighborGrid.attained
#print axioms NeighborGrid.sharp
