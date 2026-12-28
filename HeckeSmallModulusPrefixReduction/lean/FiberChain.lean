import FiberBridge
import Conjectures.Goldbach.CosetEulerLower
import Conjectures.Goldbach.CosetUnitEnergyUpper
import Conjectures.Goldbach.CosetBlockEnergyRate

/-!
Direct application of the three verified Goldbach inputs, whose full
types are compared in FiberBridge. The signed prefix (or variance)
theorem remains explicit in the hypothesis.
Original combination assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber

theorem residual_of_variance (hv : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4)) :
    (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let w := fun (s : Bool) (p : ℕ) =>
      if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k%q=r)
    let avg := fun (s : Bool) (n q k : ℕ) =>
      let D := F n q (k%q)
      (∑ i ∈ D, w s i)/(D.card:ℝ)
    let G := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), avg s n q k * avg t n q (n-k)
    let E := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), (w s k - avg s n q k) * (w t (n-k) - avg t n q (n-k))
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) →
      ∀ q : ℕ, 0 < q → ∀ s t : Bool, E s t n q = -(G s t n q)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      let ok := fun q : ℕ => ∀ s t : Bool, (n:ℝ)/16 < G s t n q ∧
        ((¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → E s t n q = -(G s t n q))
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n)) :=
  from_variance Conjectures.Goldbach.CosetEulerLower
    Conjectures.Goldbach.CosetUnitEnergyUpper
    Conjectures.Goldbach.CosetBlockEnergyRate hv

theorem three_conclusions (hp : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let J := Finset.Icc 1 ((Nat.log 2 N)^8)
      ∃ B : ℕ → ℝ,
        (∀ h ∈ J, 0 ≤ B h) ∧
        (∀ h ∈ J, ∀ a < h, Nat.Coprime a h → ∀ y ≤ N,
          |∑ p ∈ (Finset.Icc 1 y).filter (fun p => p % h = a), w p| ≤ B h) ∧
        (∑ h ∈ J, B h) ≤ C*(N : ℝ)/(Real.log N)^4)) :
    (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Ioc (L^5) (n/q),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^4) ∧ (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4) ∧ residualRate ∧ (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let w := fun (s : Bool) (p : ℕ) =>
      if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k%q=r)
    let avg := fun (s : Bool) (n q k : ℕ) =>
      let D := F n q (k%q)
      (∑ i ∈ D, w s i)/(D.card:ℝ)
    let G := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), avg s n q k * avg t n q (n-k)
    let E := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), (w s k - avg s n q k) * (w t (n-k) - avg t n q (n-k))
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) →
      ∀ q : ℕ, 0 < q → ∀ s t : Bool, E s t n q = -(G s t n q)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      let ok := fun q : ℕ => ∀ s t : Bool, (n:ℝ)/16 < G s t n q ∧
        ((¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → E s t n q = -(G s t n q))
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n)) :=
  from_prefixes Conjectures.Goldbach.CosetEulerLower
    Conjectures.Goldbach.CosetUnitEnergyUpper
    Conjectures.Goldbach.CosetBlockEnergyRate hp

#print axioms Conjectures.Goldbach.CosetEulerLower
#print axioms Conjectures.Goldbach.CosetUnitEnergyUpper
#print axioms Conjectures.Goldbach.CosetBlockEnergyRate
#print axioms G018Fiber.residual_of_variance
#print axioms G018Fiber.three_conclusions
end G018Fiber
