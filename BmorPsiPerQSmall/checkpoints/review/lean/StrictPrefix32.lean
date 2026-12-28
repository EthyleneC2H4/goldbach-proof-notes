import Conjectures.Goldbach.BmorPsiPerQSmall.BaseCase
import Conjectures.Goldbach.BmorPsiPerQSmall.Front

/-! Closed, strict, assumption-free beginning of the BMOR estimate.
The proof refers only to the 1272 certified sheets and an initial sieve.
Assisted by OpenAI GPT-6 and Codex. -/

open Finset ArithmeticFunction
open scoped BigOperators
theorem G018StrictPrefix32.complete :
  (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x) (hstop : x ≤ 10000000000),
        |ψAP x q a - x / (q.totient : ℝ)| < (9600 : ℝ) / 10 ^ 7 * x / Real.log x) := by
  intro ψAP q a x hq3 hq105 ha hx hstop
  exact G018Wheel.start_to_ten_billion G018Packed.small_base
    q a hq3 hq105 ha x (by norm_num at hx; exact hx) hstop

#print axioms G018StrictPrefix32.complete
