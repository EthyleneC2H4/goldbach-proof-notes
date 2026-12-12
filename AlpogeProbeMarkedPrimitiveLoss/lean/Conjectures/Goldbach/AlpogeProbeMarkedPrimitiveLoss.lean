import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AlpogeProbeMarkedPrimitiveLoss : (by
  classical
  exact
    let R : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ d : ℕ, 0 < d → R (d*a*(d*b)*(d*(a+b))) * R (Nat.gcd d (a*b*(a+b))) = R d * R (a*b*(a+b))) := by
  classical
  intro R a b ha hb d hd
  let M := a * b * (a+b)
  have hm : M ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos ha hb) (Nat.add_pos_left ha b)).ne'
  -- Scaling all three entries contributes three copies of d, but only
  -- the support of d contributes to the product over distinct primes.
  have hs : (d*a*(d*b)*(d*(a+b))).primeFactors = (d*M).primeFactors := by
    rw [show d*a*(d*b)*(d*(a+b)) = d^3*M by unfold M; ring,
      Nat.primeFactors_mul (pow_ne_zero 3 hd.ne') hm,
      Nat.primeFactors_mul hd.ne' hm, Nat.primeFactors_pow d (by decide : 3 ≠ 0)]
  unfold R
  rw [hs, mul_comm]
  exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul d M (fun p => p)
