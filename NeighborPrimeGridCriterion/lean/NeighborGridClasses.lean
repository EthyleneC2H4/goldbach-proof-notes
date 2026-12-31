import NeighborGridFactors

/-!
Attainability of every possible factor count and the unique least
positive-step grid in each class. Only short bounded checks after the
analytic inequalities are evaluated by kernel reduction.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace NeighborGrid
variable {n p q h : ℕ}

def ClassGrid (k n p q h : ℕ) :=
  Admissible n p q h ∧ q.primeFactorsList.length = k

def LeastGrid (k u a b r : ℕ) :=
  ClassGrid k u a b r ∧
    ∀ n p q h : ℕ, ClassGrid k n p q h → n ≤ u → n=u ∧ p=a ∧ q=b ∧ h=r

theorem classes (hs : Admissible n p q h) :
    1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 4 := by
  have hq := (rough hs).2.2
  have he := Nat.prod_primeFactorsList (by omega : q ≠ 0)
  refine ⟨?_,factor_count hs⟩
  by_contra! hh
  have he' := List.length_eq_zero_iff.mp (show q.primeFactorsList.length = 0 by omega)
  rw [he',List.prod_nil] at he
  omega

theorem class_two : LeastGrid 2 72 37 35 6 :=
  ⟨⟨attained,by decide +kernel⟩,fun _ _ _ _ hs hu => initial hs.1 hu⟩

theorem class_four : LeastGrid 4 998 373 625 24 :=
  ⟨four_witness,fun _ _ _ _ hs hu => first_four hs.1 hs.2 hu⟩

theorem class_one : LeastGrid 1 78 37 41 6 := by
  constructor
  · refine ⟨⟨rfl,by decide,by decide,by decide,?_⟩,by decide +kernel⟩
    apply (Conjectures.Goldbach.NeighborPrimeGridCriterion 78 37 41 6
      rfl (by decide) (by decide)).mpr
    decide +kernel
  rintro n p q h ⟨hs,hc⟩ hu
  obtain ⟨hd,_,hv,h₁,_⟩ := wheel hs
  obtain ⟨he,hl,hr,hz,hf⟩ := hs
  obtain ⟨⟨a,b,c,u,v,_,g⟩,_⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h he hl hr).mp hf
  obtain rfl : h=6 := by omega
  have checkP : ∀ i : Fin 15, let p := i.val+27
    (p-6).Prime → p.Prime → (p+6).Prime → p=37 := by decide +kernel
  have hp : p=37 := by
    have hh := checkP ⟨p-27,by omega⟩
    dsimp only at hh
    rw [show p-27+27=p by omega] at hh
    exact hh a b c
  have checkQ : ∀ i : Fin 8, let q := i.val+34
    (q-12).Prime → (q+12).Prime → q.primeFactorsList.length=1 → q=41 := by decide +kernel
  have hq : q=41 := by
    have hh := checkQ ⟨q-34,by omega⟩
    dsimp only at hh
    rw [show q-34+34=q by omega] at hh
    exact hh u v hc
  exact ⟨by omega,hp,hq,rfl⟩

theorem class_three : LeastGrid 3 226 101 125 12 := by
  constructor
  · refine ⟨⟨rfl,by decide,by decide,by decide,?_⟩,by decide +kernel⟩
    apply (Conjectures.Goldbach.NeighborPrimeGridCriterion 226 101 125 12
      rfl (by decide) (by decide)).mpr
    decide +kernel
  rintro n p q h ⟨hs,hc⟩ hu
  have hd := (wheel hs).1
  obtain ⟨hm,_,hq⟩ := rough hs
  have hg := (factors_floor 5 hq hm).2
  rw [hc] at hg
  norm_num at hg
  obtain ⟨he,hl,hr,hz,hf⟩ := hs
  obtain ⟨⟨a,b,c,_,_,f,_⟩,_⟩ :=
    (Conjectures.Goldbach.NeighborPrimeGridCriterion n p q h he hl hr).mp hf
  have hq' : q = 125 := by omega
  have check : ∀ i : Fin 27, ∀ j : Fin 3, let p := i.val+75
    let h := (j.val+1)*6
    125+4*h < 2*p → (p-h).Prime → p.Prime → (p+h).Prime → p=101 ∧ h=12 := by
      decide +kernel
  have hP := check ⟨p-75,by omega⟩ ⟨h/6-1,by omega⟩
  dsimp only at hP
  rw [show p-75+75=p by omega,show (h/6-1+1)*6=h by omega] at hP
  obtain ⟨h₁,h₂⟩ := hP (by omega) a b c
  exact ⟨by omega,h₁,hq',h₂⟩

end NeighborGrid
#print axioms NeighborGrid.classes
#print axioms NeighborGrid.class_one
#print axioms NeighborGrid.class_two
#print axioms NeighborGrid.class_three
#print axioms NeighborGrid.class_four
