import FiberAngle
import Conjectures.Goldbach.CosetEulerLower
import Conjectures.Goldbach.CosetBlockEnergyRate
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich

/-!
Direct calls to three verified Goldbach modules, with a single remaining
analytic input for fixed-degree nonconstant modes. The sign-variance and
signed-prefix challenges do not enter this proof.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber

theorem fixed_to_signed_residual (h : fixedModeAP) : residualRate ∧ (by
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
  fixed_modes_suffice Conjectures.Goldbach.CosetEulerLower
    Conjectures.Goldbach.CosetBlockEnergyRate
    Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich h

theorem small_mean_to_signed_residual (h : signedAP) : (by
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
  residual_of_progressions Conjectures.Goldbach.CosetEulerLower
    Conjectures.Goldbach.CosetBlockEnergyRate
    GoldbachEstermann.sum_inv_totient_le h

#print axioms Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
#print axioms GoldbachEstermann.sum_inv_totient_le
#print axioms G018Fiber.fixed_to_signed_residual
#print axioms G018Fiber.small_mean_to_signed_residual
end G018Fiber
