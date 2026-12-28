import Arrival0560

namespace G018Weave
open G018Wheel
noncomputable section

lemma more560 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 560 c) (ht : ∀ d ∈ xs, Sound d → ToPage 560 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 560 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached560 : ∀ c ∈ profiles, ToPage 560 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 560 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more560 (c:=c3v1) (fun hs => (page560q3v1 hs rfl).2) ?_
  refine more560 (c:=c3v2) (fun hs => (page560q3v2 hs rfl).2) ?_
  refine more560 (c:=c4v1) (fun hs => (page560q4v1 hs rfl).2) ?_
  refine more560 (c:=c5v1) (fun hs => (page560q5v1 hs rfl).2) ?_
  refine more560 (c:=c5v2) (fun hs => (page560q5v2 hs rfl).2) ?_
  refine more560 (c:=c5v3) (fun hs => (page560q5v3 hs rfl).2) ?_
  refine more560 (c:=c5v4) (fun hs => (page560q5v4 hs rfl).2) ?_
  refine more560 (c:=c7v0) (fun hs => (page560q7v0 hs rfl).2) ?_
  refine more560 (c:=c8v1) (fun hs => (page560q8v1 hs rfl).2) ?_
  refine more560 (c:=c9v1) (fun hs => (page560q9v1 hs rfl).2) ?_
  refine more560 (c:=c9v2) (fun hs => (page560q9v2 hs rfl).2) ?_
  refine more560 (c:=c11v0) (fun hs => (page560q11v0 hs rfl).2) ?_
  refine more560 (c:=c12v1) (fun hs => (page560q12v1 hs rfl).2) ?_
  refine more560 (c:=c12v5) (fun hs => (page560q12v5 hs rfl).2) ?_
  refine more560 (c:=c13v0) (fun hs => (page560q13v0 hs rfl).2) ?_
  refine more560 (c:=c15v1) (fun hs => (page560q15v1 hs rfl).2) ?_
  refine more560 (c:=c15v2) (fun hs => (page560q15v2 hs rfl).2) ?_
  refine more560 (c:=c15v4) (fun hs => (page560q15v4 hs rfl).2) ?_
  refine more560 (c:=c15v7) (fun hs => (page560q15v7 hs rfl).2) ?_
  refine more560 (c:=c15v8) (fun hs => (page560q15v8 hs rfl).2) ?_
  refine more560 (c:=c15v11) (fun hs => (page560q15v11 hs rfl).2) ?_
  refine more560 (c:=c15v13) (fun hs => (page560q15v13 hs rfl).2) ?_
  refine more560 (c:=c15v14) (fun hs => (page560q15v14 hs rfl).2) ?_
  refine more560 (c:=c16v1) (fun hs => (page560q16v1 hs rfl).2) ?_
  refine more560 (c:=c17v0) (fun hs => (page560q17v0 hs rfl).2) ?_
  refine more560 (c:=c19v0) (fun hs => (page560q19v0 hs rfl).2) ?_
  refine more560 (c:=c20v1) (fun hs => (page560q20v1 hs rfl).2) ?_
  refine more560 (c:=c20v3) (fun hs => (page560q20v3 hs rfl).2) ?_
  refine more560 (c:=c20v7) (fun hs => (page560q20v7 hs rfl).2) ?_
  refine more560 (c:=c20v9) (fun hs => (page560q20v9 hs rfl).2) ?_
  refine more560 (c:=c21v1) (fun hs => (page560q21v1 hs rfl).2) ?_
  refine more560 (c:=c21v2) (fun hs => (page560q21v2 hs rfl).2) ?_
  refine more560 (c:=c23v0) (fun hs => (page560q23v0 hs rfl).2) ?_
  refine more560 (c:=c24v1) (fun hs => (page560q24v1 hs rfl).2) ?_
  refine more560 (c:=c24v5) (fun hs => (page560q24v5 hs rfl).2) ?_
  refine more560 (c:=c25v1) (fun hs => (page560q25v1 hs rfl).2) ?_
  refine more560 (c:=c25v2) (fun hs => (page560q25v2 hs rfl).2) ?_
  refine more560 (c:=c25v3) (fun hs => (page560q25v3 hs rfl).2) ?_
  refine more560 (c:=c25v4) (fun hs => (page560q25v4 hs rfl).2) ?_
  refine more560 (c:=c27v1) (fun hs => (page560q27v1 hs rfl).2) ?_
  refine more560 (c:=c27v2) (fun hs => (page560q27v2 hs rfl).2) ?_
  refine more560 (c:=c28v1) (fun hs => (page560q28v1 hs rfl).2) ?_
  refine more560 (c:=c29v0) (fun hs => (page560q29v0 hs rfl).2) ?_
  refine more560 (c:=c31v0) (fun hs => (page560q31v0 hs rfl).2) ?_
  refine more560 (c:=c32v1) (fun hs => (page560q32v1 hs rfl).2) ?_
  refine more560 (c:=c33v1) (fun hs => (page560q33v1 hs rfl).2) ?_
  refine more560 (c:=c33v2) (fun hs => (page560q33v2 hs rfl).2) ?_
  refine more560 (c:=c35v1) (fun hs => (page560q35v1 hs rfl).2) ?_
  refine more560 (c:=c35v2) (fun hs => (page560q35v2 hs rfl).2) ?_
  refine more560 (c:=c35v3) (fun hs => (page560q35v3 hs rfl).2) ?_
  refine more560 (c:=c35v4) (fun hs => (page560q35v4 hs rfl).2) ?_
  refine more560 (c:=c36v1) (fun hs => (page560q36v1 hs rfl).2) ?_
  refine more560 (c:=c36v5) (fun hs => (page560q36v5 hs rfl).2) ?_
  refine more560 (c:=c37v0) (fun hs => (page560q37v0 hs rfl).2) ?_
  refine more560 (c:=c39v1) (fun hs => (page560q39v1 hs rfl).2) ?_
  refine more560 (c:=c39v2) (fun hs => (page560q39v2 hs rfl).2) ?_
  refine more560 (c:=c40v1) (fun hs => (page560q40v1 hs rfl).2) ?_
  refine more560 (c:=c40v3) (fun hs => (page560q40v3 hs rfl).2) ?_
  refine more560 (c:=c40v7) (fun hs => (page560q40v7 hs rfl).2) ?_
  refine more560 (c:=c40v9) (fun hs => (page560q40v9 hs rfl).2) ?_
  refine more560 (c:=c41v0) (fun hs => (page560q41v0 hs rfl).2) ?_
  refine more560 (c:=c43v0) (fun hs => (page560q43v0 hs rfl).2) ?_
  refine more560 (c:=c44v1) (fun hs => (page560q44v1 hs rfl).2) ?_
  refine more560 (c:=c45v1) (fun hs => (page560q45v1 hs rfl).2) ?_
  refine more560 (c:=c45v2) (fun hs => (page560q45v2 hs rfl).2) ?_
  refine more560 (c:=c45v4) (fun hs => (page560q45v4 hs rfl).2) ?_
  refine more560 (c:=c45v7) (fun hs => (page560q45v7 hs rfl).2) ?_
  refine more560 (c:=c45v8) (fun hs => (page560q45v8 hs rfl).2) ?_
  refine more560 (c:=c45v11) (fun hs => (page560q45v11 hs rfl).2) ?_
  refine more560 (c:=c45v13) (fun hs => (page560q45v13 hs rfl).2) ?_
  refine more560 (c:=c45v14) (fun hs => (page560q45v14 hs rfl).2) ?_
  refine more560 (c:=c47v0) (fun hs => (page560q47v0 hs rfl).2) ?_
  refine more560 (c:=c48v1) (fun hs => (page560q48v1 hs rfl).2) ?_
  refine more560 (c:=c48v5) (fun hs => (page560q48v5 hs rfl).2) ?_
  refine more560 (c:=c49v0) (fun hs => (page560q49v0 hs rfl).2) ?_
  refine more560 (c:=c51v1) (fun hs => (page560q51v1 hs rfl).2) ?_
  refine more560 (c:=c51v2) (fun hs => (page560q51v2 hs rfl).2) ?_
  refine more560 (c:=c52v1) (fun hs => (page560q52v1 hs rfl).2) ?_
  refine more560 (c:=c53v0) (fun hs => (page560q53v0 hs rfl).2) ?_
  refine more560 (c:=c55v1) (fun hs => (page560q55v1 hs rfl).2) ?_
  refine more560 (c:=c55v2) (fun hs => (page560q55v2 hs rfl).2) ?_
  refine more560 (c:=c55v3) (fun hs => (page560q55v3 hs rfl).2) ?_
  refine more560 (c:=c55v4) (fun hs => (page560q55v4 hs rfl).2) ?_
  refine more560 (c:=c56v1) (fun hs => (page560q56v1 hs rfl).2) ?_
  refine more560 (c:=c57v1) (fun hs => (page560q57v1 hs rfl).2) ?_
  refine more560 (c:=c57v2) (fun hs => (page560q57v2 hs rfl).2) ?_
  refine more560 (c:=c59v0) (fun hs => (page560q59v0 hs rfl).2) ?_
  refine more560 (c:=c60v1) (fun hs => (page560q60v1 hs rfl).2) ?_
  refine more560 (c:=c60v7) (fun hs => (page560q60v7 hs rfl).2) ?_
  refine more560 (c:=c60v11) (fun hs => (page560q60v11 hs rfl).2) ?_
  refine more560 (c:=c60v13) (fun hs => (page560q60v13 hs rfl).2) ?_
  refine more560 (c:=c60v17) (fun hs => (page560q60v17 hs rfl).2) ?_
  refine more560 (c:=c60v19) (fun hs => (page560q60v19 hs rfl).2) ?_
  refine more560 (c:=c60v23) (fun hs => (page560q60v23 hs rfl).2) ?_
  refine more560 (c:=c60v29) (fun hs => (page560q60v29 hs rfl).2) ?_
  refine more560 (c:=c61v0) (fun hs => (page560q61v0 hs rfl).2) ?_
  refine more560 (c:=c63v1) (fun hs => (page560q63v1 hs rfl).2) ?_
  refine more560 (c:=c63v2) (fun hs => (page560q63v2 hs rfl).2) ?_
  refine more560 (c:=c64v1) (fun hs => (page560q64v1 hs rfl).2) ?_
  refine more560 (c:=c65v1) (fun hs => (page560q65v1 hs rfl).2) ?_
  refine more560 (c:=c65v2) (fun hs => (page560q65v2 hs rfl).2) ?_
  refine more560 (c:=c65v3) (fun hs => (page560q65v3 hs rfl).2) ?_
  refine more560 (c:=c65v4) (fun hs => (page560q65v4 hs rfl).2) ?_
  refine more560 (c:=c67v0) (fun hs => (page560q67v0 hs rfl).2) ?_
  refine more560 (c:=c68v1) (fun hs => (page560q68v1 hs rfl).2) ?_
  refine more560 (c:=c69v1) (fun hs => (page560q69v1 hs rfl).2) ?_
  refine more560 (c:=c69v2) (fun hs => (page560q69v2 hs rfl).2) ?_
  refine more560 (c:=c71v0) (fun hs => (page560q71v0 hs rfl).2) ?_
  refine more560 (c:=c72v1) (fun hs => (page560q72v1 hs rfl).2) ?_
  refine more560 (c:=c72v5) (fun hs => (page560q72v5 hs rfl).2) ?_
  refine more560 (c:=c73v0) (fun hs => (page560q73v0 hs rfl).2) ?_
  refine more560 (c:=c75v1) (fun hs => (page560q75v1 hs rfl).2) ?_
  refine more560 (c:=c75v2) (fun hs => (page560q75v2 hs rfl).2) ?_
  refine more560 (c:=c75v4) (fun hs => (page560q75v4 hs rfl).2) ?_
  refine more560 (c:=c75v7) (fun hs => (page560q75v7 hs rfl).2) ?_
  refine more560 (c:=c75v8) (fun hs => (page560q75v8 hs rfl).2) ?_
  refine more560 (c:=c75v11) (fun hs => (page560q75v11 hs rfl).2) ?_
  refine more560 (c:=c75v13) (fun hs => (page560q75v13 hs rfl).2) ?_
  refine more560 (c:=c75v14) (fun hs => (page560q75v14 hs rfl).2) ?_
  refine more560 (c:=c76v1) (fun hs => (page560q76v1 hs rfl).2) ?_
  refine more560 (c:=c77v0) (fun hs => (page560q77v0 hs rfl).2) ?_
  refine more560 (c:=c79v0) (fun hs => (page560q79v0 hs rfl).2) ?_
  refine more560 (c:=c80v1) (fun hs => (page560q80v1 hs rfl).2) ?_
  refine more560 (c:=c80v3) (fun hs => (page560q80v3 hs rfl).2) ?_
  refine more560 (c:=c80v7) (fun hs => (page560q80v7 hs rfl).2) ?_
  refine more560 (c:=c80v9) (fun hs => (page560q80v9 hs rfl).2) ?_
  refine more560 (c:=c81v1) (fun hs => (page560q81v1 hs rfl).2) ?_
  refine more560 (c:=c81v2) (fun hs => (page560q81v2 hs rfl).2) ?_
  refine more560 (c:=c83v0) (fun hs => (page560q83v0 hs rfl).2) ?_
  refine more560 (c:=c84v1) (fun hs => (page560q84v1 hs rfl).2) ?_
  refine more560 (c:=c84v5) (fun hs => (page560q84v5 hs rfl).2) ?_
  refine more560 (c:=c85v1) (fun hs => (page560q85v1 hs rfl).2) ?_
  refine more560 (c:=c85v2) (fun hs => (page560q85v2 hs rfl).2) ?_
  refine more560 (c:=c85v3) (fun hs => (page560q85v3 hs rfl).2) ?_
  refine more560 (c:=c85v4) (fun hs => (page560q85v4 hs rfl).2) ?_
  refine more560 (c:=c87v1) (fun hs => (page560q87v1 hs rfl).2) ?_
  refine more560 (c:=c87v2) (fun hs => (page560q87v2 hs rfl).2) ?_
  refine more560 (c:=c88v1) (fun hs => (page560q88v1 hs rfl).2) ?_
  refine more560 (c:=c89v0) (fun hs => (page560q89v0 hs rfl).2) ?_
  refine more560 (c:=c91v0) (fun hs => (page560q91v0 hs rfl).2) ?_
  refine more560 (c:=c92v1) (fun hs => (page560q92v1 hs rfl).2) ?_
  refine more560 (c:=c93v1) (fun hs => (page560q93v1 hs rfl).2) ?_
  refine more560 (c:=c93v2) (fun hs => (page560q93v2 hs rfl).2) ?_
  refine more560 (c:=c95v1) (fun hs => (page560q95v1 hs rfl).2) ?_
  refine more560 (c:=c95v2) (fun hs => (page560q95v2 hs rfl).2) ?_
  refine more560 (c:=c95v3) (fun hs => (page560q95v3 hs rfl).2) ?_
  refine more560 (c:=c95v4) (fun hs => (page560q95v4 hs rfl).2) ?_
  refine more560 (c:=c96v1) (fun hs => (page560q96v1 hs rfl).2) ?_
  refine more560 (c:=c96v5) (fun hs => (page560q96v5 hs rfl).2) ?_
  refine more560 (c:=c97v0) (fun hs => (page560q97v0 hs rfl).2) ?_
  refine more560 (c:=c99v1) (fun hs => (page560q99v1 hs rfl).2) ?_
  refine more560 (c:=c99v2) (fun hs => (page560q99v2 hs rfl).2) ?_
  refine more560 (c:=c100v1) (fun hs => (page560q100v1 hs rfl).2) ?_
  refine more560 (c:=c100v3) (fun hs => (page560q100v3 hs rfl).2) ?_
  refine more560 (c:=c100v7) (fun hs => (page560q100v7 hs rfl).2) ?_
  refine more560 (c:=c100v9) (fun hs => (page560q100v9 hs rfl).2) ?_
  refine more560 (c:=c101v0) (fun hs => (page560q101v0 hs rfl).2) ?_
  refine more560 (c:=c103v0) (fun hs => (page560q103v0 hs rfl).2) ?_
  refine more560 (c:=c104v1) (fun hs => (page560q104v1 hs rfl).2) ?_
  refine more560 (c:=c105v1) (fun hs => (page560q105v1 hs rfl).2) ?_
  refine more560 (c:=c105v2) (fun hs => (page560q105v2 hs rfl).2) ?_
  refine more560 (c:=c105v4) (fun hs => (page560q105v4 hs rfl).2) ?_
  refine more560 (c:=c105v7) (fun hs => (page560q105v7 hs rfl).2) ?_
  refine more560 (c:=c105v8) (fun hs => (page560q105v8 hs rfl).2) ?_
  refine more560 (c:=c105v11) (fun hs => (page560q105v11 hs rfl).2) ?_
  refine more560 (c:=c105v13) (fun hs => (page560q105v13 hs rfl).2) ?_
  refine more560 (c:=c105v14) (fun hs => (page560q105v14 hs rfl).2) ?_
  simp

theorem prefix560 : G018AP.APRange 4404124199 1.74499 :=
  through reached560 (by decide) (by decide)

theorem checked560 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 4404124199) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix560 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked560
