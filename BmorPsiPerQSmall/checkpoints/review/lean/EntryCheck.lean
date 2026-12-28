import Conjectures.Goldbach.BmorPsiPerQSmall.Front
import Conjectures.Goldbach.BmorPsiPerQSmall.BaseCase
import Conjectures.Goldbach.BmorPsiPerQSmall.FourLift
import Conjectures.Goldbach.BmorPsiPerQSmall.SixOutput

/-!
A proof for real arguments. The interval through ten billion uses an
integer wheel and weighted residue histograms, with an explicit
square correction from the initial range. The middle range combines
three imported cut statements with new 1042-denominator interval
tests for 27 larger odd moduli and the six primes from 29 to 47.
The grid computation is based on Task10797a62cd6af1a82d2f6e56.
For small odd primes, project coverage for the multiples of four onto
the two odd residue classes modulo 4q and include all powers of two.
The infinite range uses the half-plane theorem from Main and a new
Poisson bound on small ordinates via the ANT factorization and the
explicit formula of GmUnsmoothPsiAp. Numerical computations inside
the proof are checked by kernel reduction.

Upstream sources, all in CGandGameEngineLearner/goldbach-proofs
(Apache 2.0), include the FastSieve of xiao-qiu-qiu, the Gm estimates of
lokinko, the parity argument of Haor and the residue convolution of
yxydw98, the verified cuts named here and lfalive’s ANT zero expansion in
Refute266c09b7c2a91ad52f285e6a. The normalizations are those of the task.
The full development was assisted by OpenAI GPT-6 via Codex.
-/

section
variable (g018NV : G018Tail65.Nonvanishing)
  (g018Ten : G018Concat.Ten)
  (g018Co : G018Concat.OddComposite)
  (g018Quad : G018Concat.Four)
include g018NV g018Ten g018Co g018Quad
theorem Conjectures.Goldbach.BmorPsiPerQSmall :
  (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x) := by
  exact G018Combine.full g018NV
    (G018Wheel.start_to_ten_billion G018Packed.small_base)
    g018Ten
    g018Co
    g018Quad
    High1042Glue.high29
    High1042Glue.high31
    High1042Glue.high37
    High1042Glue.high41
    High1042Glue.high43
    High1042Glue.high47
end

#print axioms Conjectures.Goldbach.BmorPsiPerQSmall
#print axioms G018Combine.full
#print axioms G018Combine.strict
#print axioms High1042Glue.high29
#print axioms High1042Glue.high31
#print axioms High1042Glue.high37
#print axioms High1042Glue.high41
#print axioms High1042Glue.high43
#print axioms High1042Glue.high47
#print axioms G018Concat.upper_band
