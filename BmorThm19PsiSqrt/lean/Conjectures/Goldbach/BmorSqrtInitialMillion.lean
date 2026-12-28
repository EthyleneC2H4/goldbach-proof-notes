import Conjectures.Goldbach.BmorSqrtInitialMillion.TapeOk
import Conjectures.Goldbach.BmorSqrtInitialMillion.Test105

namespace G018Packed
open G018AP

theorem cases_ok : Verified (2^20+1) 13 tape 3 106 :=
  (Verified.extend (Verified.extend (Verified.extend (Verified.extend (Verified.extend (Verified.extend (verified_of Q3) (Verified.extend (verified_of Q4) (verified_of Q5))) (Verified.extend (verified_of Q6) (Verified.extend (verified_of Q7) (verified_of Q8)))) (Verified.extend (Verified.extend (verified_of Q9) (Verified.extend (verified_of Q10) (verified_of Q11))) (Verified.extend (verified_of Q12) (Verified.extend (verified_of Q13) (verified_of Q14))))) (Verified.extend (Verified.extend (Verified.extend (verified_of Q15) (Verified.extend (verified_of Q16) (verified_of Q17))) (Verified.extend (verified_of Q18) (Verified.extend (verified_of Q19) (verified_of Q20)))) (Verified.extend (Verified.extend (verified_of Q21) (Verified.extend (verified_of Q22) (verified_of Q23))) (Verified.extend (Verified.extend (verified_of Q24) (verified_of Q25)) (Verified.extend (verified_of Q26) (verified_of Q27)))))) (Verified.extend (Verified.extend (Verified.extend (Verified.extend (verified_of Q28) (Verified.extend (verified_of Q29) (verified_of Q30))) (Verified.extend (verified_of Q31) (Verified.extend (verified_of Q32) (verified_of Q33)))) (Verified.extend (Verified.extend (verified_of Q34) (Verified.extend (verified_of Q35) (verified_of Q36))) (Verified.extend (Verified.extend (verified_of Q37) (verified_of Q38)) (Verified.extend (verified_of Q39) (verified_of Q40))))) (Verified.extend (Verified.extend (Verified.extend (verified_of Q41) (Verified.extend (verified_of Q42) (verified_of Q43))) (Verified.extend (verified_of Q44) (Verified.extend (verified_of Q45) (verified_of Q46)))) (Verified.extend (Verified.extend (verified_of Q47) (Verified.extend (verified_of Q48) (verified_of Q49))) (Verified.extend (Verified.extend (verified_of Q50) (verified_of Q51)) (Verified.extend (verified_of Q52) (verified_of Q53))))))) (Verified.extend (Verified.extend (Verified.extend (Verified.extend (Verified.extend (verified_of Q54) (Verified.extend (verified_of Q55) (verified_of Q56))) (Verified.extend (verified_of Q57) (Verified.extend (verified_of Q58) (verified_of Q59)))) (Verified.extend (Verified.extend (verified_of Q60) (Verified.extend (verified_of Q61) (verified_of Q62))) (Verified.extend (Verified.extend (verified_of Q63) (verified_of Q64)) (Verified.extend (verified_of Q65) (verified_of Q66))))) (Verified.extend (Verified.extend (Verified.extend (verified_of Q67) (Verified.extend (verified_of Q68) (verified_of Q69))) (Verified.extend (verified_of Q70) (Verified.extend (verified_of Q71) (verified_of Q72)))) (Verified.extend (Verified.extend (verified_of Q73) (Verified.extend (verified_of Q74) (verified_of Q75))) (Verified.extend (Verified.extend (verified_of Q76) (verified_of Q77)) (Verified.extend (verified_of Q78) (verified_of Q79)))))) (Verified.extend (Verified.extend (Verified.extend (Verified.extend (verified_of Q80) (Verified.extend (verified_of Q81) (verified_of Q82))) (Verified.extend (verified_of Q83) (Verified.extend (verified_of Q84) (verified_of Q85)))) (Verified.extend (Verified.extend (verified_of Q86) (Verified.extend (verified_of Q87) (verified_of Q88))) (Verified.extend (Verified.extend (verified_of Q89) (verified_of Q90)) (Verified.extend (verified_of Q91) (verified_of Q92))))) (Verified.extend (Verified.extend (Verified.extend (verified_of Q93) (Verified.extend (verified_of Q94) (verified_of Q95))) (Verified.extend (verified_of Q96) (Verified.extend (verified_of Q97) (verified_of Q98)))) (Verified.extend (Verified.extend (verified_of Q99) (Verified.extend (verified_of Q100) (verified_of Q101))) (Verified.extend (Verified.extend (verified_of Q102) (verified_of Q103)) (Verified.extend (verified_of Q104) (verified_of Q105))))))))

theorem checked_million : ReducedCheck (10^6) (Real.sqrt 7/2) :=
  checks_all (by decide) le_rfl (by decide) tape_ok cases_ok

theorem exact_million : IsLeast {c : ℝ | APRange (10^6) c} (Real.sqrt 7/2) :=
  optimal_of_check (by decide) checked_million

theorem extra : IsLeast {c : ℝ | APRange 1048471 c} (Real.sqrt 7/2) :=
  optimal_of_check (by decide)
    (checks_all (by decide) le_rfl (by decide) tape_ok cases_ok)

theorem initial_million : G018AP.Initial := G018AP.million_of_sharp checked_million
end G018Packed

theorem Conjectures.Goldbach.BmorSqrtInitialMillion : (
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (6 : ℕ)),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x) := by
  exact G018Packed.initial_million
