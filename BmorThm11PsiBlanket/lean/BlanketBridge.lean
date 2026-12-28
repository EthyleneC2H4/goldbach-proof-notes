import BlanketTail640
import Conjectures.Goldbach.BmorPsiPerQSmall.Intervals


namespace G018Uniform
open G018AP G018Tail65
noncomputable section

def ShortTarget : Prop :=
  (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x)

def Whole : Prop :=
  (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 10 ^ 4) (ha : a.Coprime q)
    (hx : (8 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| < x / (840 * Real.log x))

def Middle : Prop :=
  ∀ (q a : ℕ) (x : ℝ), 106 ≤ q → q ≤ 10^4 → a.Coprime q →
    8*10^9 ≤ x → x < 640000000000 →
      |mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x)

theorem apply_small (hS : ShortTarget) {q a : ℕ} {x : ℝ}
    (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) (hx : 8*10^9 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x) := by
  have hx' : 0 < x := by linarith
  have h0 : 0 < Real.log x := Real.log_pos (by linarith)
  refine lt_of_le_of_lt (hS q a x hl hu ha (by linarith)) ?_
  rw [← div_div]
  exact div_lt_div_of_pos_right (by linarith) h0

theorem blanket_iff (hG : Nonvanishing) (hS : ShortTarget) :
    Whole ↔ Middle := by
  constructor
  · intro h q a x hl hu ha hx _
    exact h q a x (by omega) hu ha hx
  · intro h q a x hl hu ha hx
    by_cases h1 : 640000000000 ≤ x
    · exact full_tail hG q a x hl hu ha h1
    by_cases h2 : q ≤ 105
    · exact apply_small hS hl h2 ha hx
    exact h q a x (by omega) hu ha hx (not_le.mp h1)

end
end G018Uniform

#print axioms G018Uniform.full_tail
#print axioms G018Uniform.blanket_iff
#print axioms G018Tail65.critical_poisson
#print axioms G018Tail65.from_trillion
#print axioms G018Concat.complete
#print axioms G018Concat.assembled
