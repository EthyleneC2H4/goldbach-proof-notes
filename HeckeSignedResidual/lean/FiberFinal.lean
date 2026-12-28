import FiberOne
import FiberFive
import FiberPolynomial
import Conjectures.Goldbach.CosetNormalizedEuler
import Conjectures.Goldbach.CosetBlockEnergyRate

/-!
A conditional derivation of TH-8003 using only five primitive twist
bounds. The two upstream inputs are already proved on the main desk.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
noncomputable section

theorem unconditional_floor : fineFloor := by
  intro n q he hq
  exact (product_bound he q).trans_eq
    (Conjectures.Goldbach.CosetNormalizedEuler n q hq).symm

theorem five_rate (h : ∀ m ∈ five, primitiveOne m) : residualRate :=
  Five.transfer_minorants (F:=pilot) unconditional_floor
    Conjectures.Goldbach.CosetBlockEnergyRate pilot_floor
    (pilot_tame (fun m hm => tame_of_primitive (h m hm)))

theorem from_five (h : ∀ m ∈ ({1,2,3,4,8} : Finset ℕ), primitiveOne m) :
    residualRate ∧ (by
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
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n)  ) := ⟨five_rate h,exact_missed_and_rate (five_rate h)⟩

#print axioms Conjectures.Goldbach.CosetNormalizedEuler
#print axioms Conjectures.Goldbach.CosetBlockEnergyRate
#print axioms G018Fiber.unconditional_floor
#print axioms G018Fiber.five_rate
#print axioms G018Fiber.from_five

end
end G018Fiber
