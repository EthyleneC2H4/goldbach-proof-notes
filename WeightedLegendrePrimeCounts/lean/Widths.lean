import Init
/-!
Integer range audit for the exact BMOR computations. Explicit records of
the bounds used here are described in the accompanying notes. The numerical
statements in this file work on unbounded natural numbers.
OpenAI GPT-6 and Codex.
-/
namespace G018Widths
def S : Nat := 2^56
def K : Nat := 4000000000*S
def w : Nat := 3162277
def R : Nat := 3162278000

theorem first_bound (t : Nat) (h : t ≤ 105 * (1000000 * (32*S))) :
    t ≤ 1000000*S+K ∧ 1000000*S ≤ t+K := by
  exact ⟨Nat.le_trans h (by decide), Nat.le_trans (by decide : 1000000*S ≤ K)
    (Nat.le_add_left _ _)⟩

theorem base_product {a : Nat} (ha : a ≤ 10000000000000) :
    1000000*a < 2^64 ∧ 1000000*a < R*R := by
  have h := Nat.mul_le_mul_left 1000000 ha
  exact ⟨Nat.lt_of_le_of_lt h (by decide),Nat.lt_of_le_of_lt h (by decide)⟩

theorem packed {c d : Nat} (hc : c ≤ (w+2)/3) (hd : d ≤ w*(w+1)/2) :
    c*2^43 + d < 2^64 ∧ (c*2^43+d)/2^43 = c ∧ (c*2^43+d)%2^43 = d := by
  unfold w at *
  omega

theorem denominator {φ r : Nat} (hm : φ ≤ 105) (hr : r ≤ R) :
    r*φ*S ≤ R*105*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hm)

theorem endpoint {D den : Nat} (hd : den ≤ R*105*S)
    (ht : D*200000 ≤ 349*den) : D ≤ K := by
  have e := Nat.le_trans ht (Nat.mul_le_mul_left _ hd)
  have e' : D*200000 ≤ K*200000 := Nat.le_trans e (by decide)
  exact Nat.le_of_mul_le_mul_right e' (by decide : 0 < (200000 : Nat))

/-- The estimate is at most K at the previous endpoint. In this block
each high-weight contribution is bounded by 32*S. The left endpoint
of the lower bound stays fixed until the new range is verified. -/
theorem advance {a b φ L U H : Nat} (hm : φ ≤ 105) (hw : b ≤ a+w)
    (hl : a*S ≤ φ*L + K) (hu : φ*U ≤ a*S + K)
    (hh : H ≤ U+w*(32*S)) :
    φ*H-a*S ≤ 15000000000*S ∧ b*S-φ*L ≤ 15000000000*S := by
  have hi := Nat.mul_le_mul_left φ hh
  rw [Nat.mul_add] at hi
  have he := Nat.mul_le_mul_right (w*(32*S)) hm
  have hb := Nat.mul_le_mul_right S hw
  rw [Nat.add_mul] at hb
  have hk : K+105*(w*(32*S)) ≤ 15000000000*S := by decide
  have hk' : K+w*S ≤ 15000000000*S := by decide
  omega

theorem comparison {D den : Nat} (h : D ≤ 15000000000*S) (hd : den ≤ R*105*S) :
    D*1000000000+den < 2^127 ∧ 1745000*den < 2^127 ∧
    D*200000 < 2^127 ∧ 349*den < 2^127 :=
  ⟨Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ h) hd) (by decide),
   Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) (by decide),
   Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide),
   Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) (by decide)⟩

theorem previous_peak {a m u l s D : Nat} (hs : s ≤ a) (hu : m*u-s*S ≤ D)
    (hl : a*S-m*l ≤ D) (hD : D ≤ K) : m*u ≤ a*S + K ∧ a*S ≤ m*l + K := by
  have := Nat.mul_le_mul_right S hs
  omega

theorem mult_packed {a b c : Nat} (ha : a ≤ 10000000000000)
    (hb : b ≤ 105) (hc : c ≤ 32*S) : b*(a*c) < 2^127 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hb (Nat.mul_le_mul ha hc)) (by decide)

def M : Nat := 2^20
def last : Nat := 1700000000000

theorem medium64 {u q : Nat} (hq : 106 ≤ q) (hu : u ≤ last) :
    30*M*(u/q+1) < 2^64 ∧ M*u < 2^64 := by
  have hl : u/q ≤ last/106 :=
    Nat.le_trans (Nat.div_le_div_right hu) (Nat.div_le_div_left hq (by decide : 0 < 106))
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hu) (by decide)⟩

theorem medium128 {l a m D : Nat} (hl : l ≤ 30*M) (ha : a ≤ last)
    (hm : m ≤ 10000) (hd : D ≤ 30*M*(last+10000)) :
    D*840*l*1000000+a*m*M*M < 2^128 := by
  have h₁ := Nat.mul_le_mul_right 1000000 (Nat.mul_le_mul (Nat.mul_le_mul_right 840 hd) hl)
  have h₂ := Nat.mul_le_mul_right M (Nat.mul_le_mul_right M (Nat.mul_le_mul ha hm))
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h₁ h₂) (by decide)

theorem medium_discrepancy {q φ a b hi : Nat} (hm : φ ≤ q)
    (hq' : q ≤ 10000) (ha : a ≤ last) (hb : b ≤ last)
    (hi' : hi ≤ 30*M*(b/q+1)) :
    φ*hi-M*a ≤ 30*M*(last+10000) ∧ M*a ≤ 30*M*(last+10000) := by
  have hk : q*(b/q+1) ≤ last+10000 := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_div_le b q) hb) hq'
  have h := Nat.mul_le_mul hm hi'
  rw [Nat.mul_left_comm q] at h
  have he := Nat.le_trans h (Nat.mul_le_mul_left _ hk)
  exact ⟨Nat.le_trans (Nat.sub_le _ _) he,Nat.le_trans (Nat.mul_le_mul_left M ha) (by decide)⟩
end G018Widths
#print axioms G018Widths.packed
#print axioms G018Widths.endpoint
#print axioms G018Widths.advance
#print axioms G018Widths.comparison
#print axioms G018Widths.medium128
#print axioms G018Widths.medium_discrepancy
