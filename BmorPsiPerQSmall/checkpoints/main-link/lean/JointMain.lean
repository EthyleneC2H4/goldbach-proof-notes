import Main
import FiniteBridge

/-!
Invoke the half-plane result in the desk's Main.lean for the variable
width estimates. All bounded-range inputs still appear in the types.
Original assembly assisted by OpenAI GPT-6 and Codex.
-/
namespace G018JointMain

open G018Tail65 G018Uniform G018Strong G018AP

theorem large (q a : ℕ) (x : ℝ) (hd : 3 ≤ q) (hu : q ≤ 10000) (ha : a.Coprime q)
    (hx : 640000000000 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < x/(840*Real.log x) :=
  full_tail LFunction_ne_zero_of_half_lt_re q a x hd hu ha hx

theorem sharper (q a : ℕ) (x : ℝ) (hd : 3 ≤ q) (hu : q ≤ 10000) (ha : a.Coprime q)
    (hx : 1700000000000 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < x/(1240*Real.log x) :=
  broader_tail LFunction_ne_zero_of_half_lt_re q a x hd hu ha hx

theorem small (q a : ℕ) (x : ℝ) (hd : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hx : 1000000000000 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x :=
  from_trillion LFunction_ne_zero_of_half_lt_re q a x hd hu ha hx

theorem medium_iff (h : ShortTarget) : Whole ↔ Middle :=
  blanket_iff LFunction_ne_zero_of_half_lt_re h

theorem from_bounded (h : FiniteInputs) : Strong ∧ ShortTarget ∧ Whole :=
  let hr := joined LFunction_ne_zero_of_half_lt_re h
  ⟨hr,implies_both hr⟩

end G018JointMain

#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms G018JointMain.large
#print axioms G018JointMain.sharper
#print axioms G018JointMain.small
#print axioms G018JointMain.medium_iff
#print axioms G018JointMain.from_bounded
