import Mathlib

namespace TwistTests
open Finset
noncomputable section

def pairs (n : ℕ) := (Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)
def phase (a : ℤ) (d p : ℕ) :=
  Complex.exp (((2*Real.pi*((a:ℝ)*p/d) : ℝ):ℂ)*Complex.I)
def weighted (n : ℕ) (a : ℤ) (d : ℕ) :=
  ∑ p ∈ pairs n, phase a d p * (Real.log p:ℂ) * (Real.log (n-p:ℕ):ℂ)

theorem eight : pairs 8 = {3,5} ∧ weighted 8 1 4 = 0 := by
  have hp : pairs 8 = {3,5} := by decide +kernel
  have e : phase 1 4 5 = -phase 1 4 3 := by
    unfold phase
    rw [show (((2*Real.pi*(((1:ℤ):ℝ) * (5:ℕ) / (4:ℕ)) : ℝ):ℂ)*Complex.I) =
          (((2*Real.pi*(((1:ℤ):ℝ) * (3:ℕ) / (4:ℕ)) : ℝ):ℂ)*Complex.I) +
          Real.pi * Complex.I by push_cast;ring]
    rw [Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  refine ⟨hp,?_⟩
  unfold weighted
  rw [hp,sum_insert (by decide),sum_singleton,e,show (8:ℕ)-3=5 by decide,show (8:ℕ)-5=3 by decide]
  ring

theorem six (a : ℤ) (d : ℕ) : weighted 6 a d ≠ 0 := by
  have hp : pairs 6 = {3} := by decide +kernel
  unfold weighted
  rw [hp,sum_singleton,show (6:ℕ)-3=3 by decide]
  have h : (Real.log (3:ℕ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h) h

theorem noPair : pairs 11 = ∅ := by decide +kernel

end
end TwistTests
#print axioms TwistTests.eight
#print axioms TwistTests.six
#print axioms TwistTests.noPair
