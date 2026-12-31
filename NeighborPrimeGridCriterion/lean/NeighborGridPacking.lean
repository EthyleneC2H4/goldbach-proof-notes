import NeighborGridSharp

/-! A long prime progression gives many simultaneous neighboring grids.
Rows and columns vary separately. Every multiple of the chosen step
up to the side length works, and the two endpoint sets are disjoint.
Original proof with OpenAI GPT-6 via Codex. -/

namespace NeighborGrid
open Finset

def LongProgressions (S : ℕ → Prop) :=
  ∀ (k N : ℕ), 3 ≤ k → ∃ a d : ℕ, N ≤ a ∧ 1 ≤ d ∧
    ∀ j ∈ range k, S (a+j*d)

def SetGrid (S : ℕ → Prop) (p q h : ℕ) :=
  Admissible (p+q) p q h ∧ p+h < q-2*h ∧
    S (p-h) ∧ S p ∧ S (p+h) ∧ S (q-2*h) ∧ S q ∧ S (q+2*h)

variable {n p q h a b k B i j s : ℕ} {S : ℕ → Prop}

lemma build_grid (hS : ∀ v, S v → v.Prime)
    (hm : S (p-h)) (hc : S p) (hp : S (p+h))
    (hl : S (q-2*h)) (hq : S q) (hr : S (q+2*h))
    (hu : h ≤ p) (hv : 0 < h) (ha : p+h < q-2*h) (hb : q+4*h < 2*p) :
    SetGrid S p q h := by
  have he : 2*h ≤ q := by omega
  have hh : p+5*h < 2*q := by omega
  have hn := hS q hq
  have ht : p+q+h < q.minFac^5 := by
    rw [hn.minFac_eq]
    have h₁ := hn.two_le
    have h₂ : q^2 ≤ q^5 := Nat.pow_le_pow_right hn.pos (by decide)
    nlinarith only [show p+q+h < 2*q by omega,h₁,h₂]
  refine ⟨⟨rfl,hu,he,hv,?_⟩,ha,hm,hc,hp,hl,hq,hr⟩
  exact (Conjectures.Goldbach.NeighborPrimeGridCriterion (p+q) p q h rfl hu he).mpr
    ⟨⟨hS _ hm,hS _ hc,hS _ hp,hS _ hl,hS _ hr,hb,hh⟩,ht⟩

theorem dilate (hS : LongProgressions S) (B M : ℕ) :
    ∃ a d : ℕ, B < a ∧ B < d ∧ ∀ j ≤ M, S (a+j*d) := by
  obtain ⟨a,d,hb,hd,hs⟩ := hS (M*(B+1)+3) (B+1) (by omega)
  refine ⟨a,(B+1)*d,hb,?_,?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_mul_of_pos_right _ hd)
  intro j hj
  rw [← mul_assoc]
  exact hs _ (mem_range.mpr (by have := Nat.mul_le_mul_right (B+1) hj;omega))

/-- A square of side k+1 of admissible grid centers with steps d,2d,...,kd. -/
def Square (S : ℕ → Prop) (a d k : ℕ) :=
  ∀ i ≤ k, ∀ j ≤ k, ∀ s : ℕ, 1 ≤ s → s ≤ k →
    SetGrid S (a+i*d) (a+(5*k+1+j)*d) (s*d)

theorem square_of_progressions (hS : ∀ v, S v → v.Prime) (hp : LongProgressions S)
    (B k : ℕ) : ∃ a d, B < a ∧ B < d ∧ Square S a d k := by
  obtain ⟨a,d,ha,hd,he⟩ := dilate hp B (18*k+3)
  let u := 10*k+2
  refine ⟨a+u*d,d,by omega,hd,?_⟩
  intro i hi j hj s hs hl
  let m := u+i
  let r := u+(5*k+1+j)
  have hd₀ : 0 < d := by omega
  have hm : s ≤ m := by unfold m u;omega
  have hr : 2*s ≤ r := by unfold r u;omega
  have h₁ := Nat.mul_le_mul_right d hm
  have h₂ := Nat.mul_le_mul_right d hr
  have h₃ := Nat.mul_lt_mul_of_pos_right (show m+3*s < r by unfold m r u;omega) hd₀
  have h₄ := Nat.mul_lt_mul_of_pos_right (show r+4*s < 2*m by unfold r m u;omega) hd₀
  rw [add_assoc,← add_mul,add_assoc a,← add_mul]
  apply build_grid hS
  · rw [add_tsub_assoc_of_le h₁,← Nat.sub_mul]
    exact he _ (by unfold m u;omega)
  · exact he _ (by unfold u;omega)
  · rw [add_assoc,← add_mul]
    exact he _ (by unfold u;omega)
  · rw [← mul_assoc, add_tsub_assoc_of_le h₂,← Nat.sub_mul]
    exact he _ (by unfold r u;omega)
  · exact he _ (by unfold u;omega)
  · rw [← mul_assoc,add_assoc,← add_mul]
    exact he _ (by unfold u;omega)
  · exact le_trans h₁ (Nat.le_add_left ..)
  · exact Nat.mul_pos hs hd₀
  · change a + m*d + s*d < a + r*d - 2*(s*d)
    rw [add_mul,mul_assoc] at h₃
    omega
  · change a + r*d + 4*(s*d) < 2*(a + m*d)
    rw [add_mul,mul_assoc,mul_assoc] at h₄
    omega

/-- For a single even center, the closed left and right endpoint intervals
of all the listed grids are pairwise disjoint. In particular all six
primes per grid, including the middle complement, are distinct. -/
def Packing (S : ℕ → Prop) (n h k : ℕ) :=
  ∃ p q : Fin (k+1) → ℕ,
    (∀ i, p i+q i = n ∧ SetGrid S (p i) (q i) h) ∧
    (∀ i j, i < j → p i+h < p j-h ∧ q j+2*h < q i-2*h) ∧
    (∀ i j, p i+h < q j-2*h)

lemma packing_of_square {d r : ℕ} (hd : 0 < d)
    (hsq : Square S a d (5*(k+1)*k+k+1))
    (hr : r ≤ k) (hs : 1 ≤ s) (ht : s ≤ k+1) :
    Packing S (2*a+(5*(5*(k+1)*k+k+1)+1+5*(k+1)*k)*d+r*d) (s*d) k := by
  let w := 5*(k+1)
  let m := w*k+k+1
  let i := fun v : Fin (k+1) => w*v.val
  let j := fun v : Fin (k+1) => w*k-i v+r
  have hi (v : Fin (k+1)) : i v ≤ w*k := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ v.isLt)
  have hi' (v : Fin (k+1)) : i v ≤ m := by dsimp only [m];have := hi v;omega
  have hj (v : Fin (k+1)) : j v ≤ m := by dsimp only [m,j];omega
  have hm : s ≤ m := by dsimp only [m];omega
  have hw (v z : Fin (k+1)) (hz : v < z) : i v + 5*s ≤ i z := by
    have hc := Nat.mul_le_mul_left w (show v.val+1 ≤ z.val from hz)
    rw [Nat.mul_succ] at hc
    exact (Nat.add_le_add_left (show 5*s ≤ w by dsimp only [w];omega) _).trans hc
  refine ⟨fun v => a+i v*d,fun v => a+(5*m+1+j v)*d,?_,?_,?_⟩
  · intro v
    refine ⟨?_,hsq _ (hi' v) _ (hj v) _ hs hm⟩
    have he : i v + j v = w*k+r := by dsimp only [j];have := hi v;omega
    change a+i v*d+(a+(5*m+1+j v)*d) = 2*a+(5*m+1+w*k)*d+r*d
    calc
      _ = 2*a + (5*m+1+(i v+j v))*d := by ring
      _ = _ := by rw [he];ring
  · intro v z hz
    have hc := hw v z hz
    have he : j z + 5*s ≤ j v := by dsimp only [j];have := hi z;omega
    have hm₁ := Nat.mul_le_mul_right d hc
    have hm₂ := Nat.mul_le_mul_right d he
    rw [add_mul,mul_assoc 5 s d] at hm₁ hm₂
    have hh := Nat.mul_pos hs hd
    dsimp only
    rw [add_mul (5*m+1),add_mul (5*m+1)]
    omega
  intro v z
  exact (hsq _ (hi' v) _ (hj z) _ hs hm).2.1

def Rich (S : ℕ → Prop) (n d k : ℕ) :=
  ∀ r ≤ k, ∀ s : ℕ, 1 ≤ s → s ≤ k+1 → Even (n+r*d) ∧ Packing S (n+r*d) (s*d) k

lemma packed_law (v : Packing S n h k) : 6 ∣ h ∧ Even n := by
  obtain ⟨p,q,H,_⟩ := v
  obtain ⟨rfl,hG⟩ := H 0
  have h₁ := wheel hG.1
  exact ⟨h₁.1,even_iff_two_dvd.mpr h₁.2.1⟩

theorem rich_of_progressions (hS : ∀ v, S v → v.Prime) (hp : LongProgressions S)
    (B k : ℕ) : ∃ n d : ℕ, B < n ∧ B < d ∧ 6 ∣ d ∧ Rich S n d k := by
  let m := 5*(k+1)*k+k+1
  obtain ⟨a,d,ha,hd,hg⟩ := square_of_progressions hS hp B m
  let n := 2*a+(5*m+1+5*(k+1)*k)*d
  have hx : ∀ r ≤ k, ∀ s : ℕ, 1 ≤ s → s ≤ k+1 → Packing S (n+r*d) (s*d) k :=
    fun _ hr _ hs ht => packing_of_square (by omega) hg hr hs ht
  refine ⟨n,d,by dsimp only [n];omega,hd,?_,?_⟩
  · simpa only [one_mul] using (packed_law (hx 0 (by omega) 1 le_rfl (by omega))).1
  intro r hr s hs ht
  exact ⟨(packed_law (hx r hr s hs ht)).2,hx r hr s hs ht⟩

end NeighborGrid

#print axioms NeighborGrid.build_grid
#print axioms NeighborGrid.dilate
#print axioms NeighborGrid.square_of_progressions
#print axioms NeighborGrid.packing_of_square
#print axioms NeighborGrid.rich_of_progressions
