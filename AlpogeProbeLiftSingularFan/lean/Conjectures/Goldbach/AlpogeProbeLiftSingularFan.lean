import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Functor
import Mathlib.Algebra.Ring.Divisibility.Basic

theorem Conjectures.Goldbach.AlpogeProbeLiftSingularFan : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k x : ℕ, 0 < k → x < p^k →
      (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x) → (p:ℤ) ∣ (N:ℤ)-2*x →
        ((Finset.range p).filter fun t => (p:ℤ)^(k+1) ∣ ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k)).card =
         if (p:ℤ)^(k+1) ∣ (x:ℤ)*((N:ℤ)-x) then p else 0) := by
  classical
  intro N p _hp k x hk _hx _hroot hs
  have hpow : (p : ℤ) ∣ (p : ℤ)^k := dvd_pow_self _ (Nat.ne_of_gt hk)
  -- In the singular case both terms in the change of the quadratic
  -- are multiples of the next modulus, independently of the digit.
  have lift (t : ℤ) :
      (p : ℤ)^(k+1) ∣ ((x : ℤ) + t*(p : ℤ)^k)*((N : ℤ)-x-t*(p : ℤ)^k) ↔
      (p : ℤ)^(k+1) ∣ (x : ℤ)*((N : ℤ)-x) := by
    have h : (p : ℤ) ∣ (N : ℤ)-2*x-t*(p : ℤ)^k :=
      dvd_sub hs (dvd_mul_of_dvd_right hpow _)
    obtain ⟨z,hz⟩ := h
    have he : ((x : ℤ) + t*(p : ℤ)^k)*((N : ℤ)-x-t*(p : ℤ)^k) =
        (x : ℤ)*((N : ℤ)-x) + (p : ℤ)^(k+1) * (t*z) := by
      calc
        _ = (x : ℤ)*((N : ℤ)-x) + (p : ℤ)^k * t * ((N : ℤ)-2*x-t*(p : ℤ)^k) := by ring
        _ = _ := by rw [hz,pow_succ];ring
    rw [he]
    constructor
    · intro hdiv
      simpa using dvd_sub hdiv (dvd_mul_right ((p : ℤ)^(k+1)) (t*z))
    · intro hdiv
      exact dvd_add hdiv (dvd_mul_right _ _)
  by_cases h : (p : ℤ)^(k+1) ∣ (x : ℤ)*((N : ℤ)-x)
  · let : DecidableEq ℤ := fun x y => Classical.propDecidable (x=y)
    have hi : Function.Injective (Nat.cast : ℕ → ℤ) := fun _ _ he => Int.ofNat_inj.mp he
    simp [lift,h]
    exact (Finset.card_image_of_injective (Finset.range p) hi).trans (Finset.card_range _)
  · simp [lift,h]
