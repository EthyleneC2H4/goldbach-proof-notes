import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Exceptional

namespace G018Rare

/- Dyadic exceptional-set variant of the pointwise centered boundary question.
    The inputs are exactly the two independently accepted B12 statements. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem from_accepted (hw : (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let F := fun n : ℕ =>
      intervalIntegral (fun t => (W n).indicator
        (fun x => S n (coeff n (U n) (B₁ n) Λ) x *
          S n (coeff n (B₁ n) (B₂ n) Λ) x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ))) (hp : (by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n a : ℕ) =>
      ∑ d ∈ a.divisors.filter (fun d => U n < d), μ d
    let V := fun (n lo hi m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        A n a * ArithmeticFunction.vonMangoldt (m / a)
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
    let F := fun n : ℕ =>
      corr n (V n (U n) (B₁ n)) (V n (B₁ n) (B₂ n)) - qcorr n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ))) :
    (by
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
        ≤ (X:ℝ)^(3/4+ε:ℝ))) := by
  intro u b₁ b₂ p₀ μ₀ r k z q c b η ε hη hε
  exact exceptional (B:=b) hw hp hη hε

end G018Rare
