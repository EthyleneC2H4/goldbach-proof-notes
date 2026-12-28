import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.FrozenInputs
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem G018Rare.for_the_published_record : (by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let ram := fun (b m : ℕ) =>
      ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * μ (b / d)
    let sch := fun (C b : ℕ) =>
      ∑ t ∈ (Finset.Icc 1 (C / b)).filter (fun t => Nat.Coprime t b),
        μ t / (t : ℝ)
    let qwave := fun (n C B m : ℕ) =>
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ P₀ n < p ∧
        (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ)),
        ∑ b ∈ (Finset.Icc 1 C).filter (fun b : ℕ =>
          (C : ℝ) / (Real.log (n : ℝ)) ^ (1024 : ℕ) < (b : ℝ) ∧ ¬ p ∣ b),
          μ b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) *
            ram (b * p) m
    let Q := fun (n B m : ℕ) =>
      qwave n B B m - qwave n (U n) B m
    let corr := fun (n : ℕ) (f g : ℕ → ℝ) =>
      ∑ m ∈ Finset.range (n + 1), f m * g (n - m)
    let qcorr := fun n : ℕ =>
      corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)
    ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((((Finset.Icc X (2*X)).filter fun (n : ℕ) => Even n ∧ η*(n:ℝ) < ‖qcorr n‖).card : ℝ)
        ≤ (X:ℝ)^(3/4+ε:ℝ))) :=
  G018Rare.from_accepted Conjectures.Goldbach.B12FrozenWideLambdaCorrection
    Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison

#print axioms G018Rare.for_the_published_record
