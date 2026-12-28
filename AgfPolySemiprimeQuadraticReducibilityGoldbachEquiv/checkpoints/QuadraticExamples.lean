import Mathlib

namespace GoldbachQuadraticTests

open Polynomial

-- The smallest instance in the task permits two equal primes.
theorem repeated :
    (3 : ℕ).Prime ∧ 3 + 3 = (6 : ℕ) ∧ (3 : ℕ)*3 + 1 ≠ 6 ∧
      (X^2 - C (6:ℤ)*X + C (9:ℤ)) = (X - C (3:ℤ))^2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [map_ofNat]
  ring

-- Without the side condition, this reducible polynomial would suggest
-- the pair (3,5) for 16, although that pair has sum 8.
theorem trivial_split :
    (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧ 3 * 5 + 1 = (16 : ℕ) ∧ (3 : ℕ) + 5 ≠ 16 ∧
      (X^2 - C (16:ℤ)*X + C (15:ℤ)) = (X - 1)*(X - C (15:ℤ)) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  simp only [map_ofNat]
  ring

-- For the same target 16, the genuine pair (3,13) passes the test.
theorem genuine_split :
    (3 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ 3 + 13 = (16 : ℕ) ∧ (3 : ℕ) * 13 + 1 ≠ 16 ∧
      (X^2 - C (16:ℤ)*X + C (39:ℤ)) = (X - C (3:ℤ))*(X - C (13:ℤ)) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  simp only [map_ofNat]
  ring

end GoldbachQuadraticTests
#print axioms GoldbachQuadraticTests.repeated
#print axioms GoldbachQuadraticTests.trivial_split
#print axioms GoldbachQuadraticTests.genuine_split
