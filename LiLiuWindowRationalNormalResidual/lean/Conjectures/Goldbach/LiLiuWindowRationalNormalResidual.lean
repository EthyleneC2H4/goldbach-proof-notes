import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowRationalNormalResidual : (by
  classical
  exact ∀ (P D : Finset ℕ) (R : ℕ → ℕ → ℚ) (x : ℕ → ℚ),
    let v := fun p => ∑ d ∈ D, x d * R p d
    (∀ d ∈ D, ∑ p ∈ P, R p d * v p = ∑ p ∈ P, R p d) →
    (∑ p ∈ P, (1 - v p)^2) = (P.card : ℚ) - ∑ d ∈ D, x d * ∑ p ∈ P, R p d) := by
  classical
  intro P D R x v h
  have he : (∑ p ∈ P, v p) = ∑ d ∈ D, x d * ∑ p ∈ P, R p d := by
    dsimp only [v]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hn : (∑ p ∈ P, v p ^ 2) = ∑ p ∈ P, v p := by
    calc
      _ = ∑ p ∈ P, ∑ d ∈ D, x d * (R p d * v p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sq, show v p = ∑ d ∈ D, x d * R p d from rfl, Finset.sum_mul]
        simp only [mul_assoc]
      _ = _ := by
        rw [he, Finset.sum_comm]
        exact Finset.sum_congr rfl fun d hd => by rw [← Finset.mul_sum, h d hd]
  simp_rw [show ∀ a : ℚ, (1-a)^2 = 1 - a - a + a^2 by intro a; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hn, he]
  simp
