import Arrival0880

namespace G018Weave
open G018Wheel
noncomputable section

lemma more880 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 880 c) (ht : ∀ d ∈ xs, Sound d → ToPage 880 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 880 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached880 : ∀ c ∈ profiles, ToPage 880 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 880 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more880 (c:=c3v1) (fun hs => (page880q3v1 hs rfl).2) ?_
  refine more880 (c:=c3v2) (fun hs => (page880q3v2 hs rfl).2) ?_
  refine more880 (c:=c4v1) (fun hs => (page880q4v1 hs rfl).2) ?_
  refine more880 (c:=c5v1) (fun hs => (page880q5v1 hs rfl).2) ?_
  refine more880 (c:=c5v2) (fun hs => (page880q5v2 hs rfl).2) ?_
  refine more880 (c:=c5v3) (fun hs => (page880q5v3 hs rfl).2) ?_
  refine more880 (c:=c5v4) (fun hs => (page880q5v4 hs rfl).2) ?_
  refine more880 (c:=c7v0) (fun hs => (page880q7v0 hs rfl).2) ?_
  refine more880 (c:=c8v1) (fun hs => (page880q8v1 hs rfl).2) ?_
  refine more880 (c:=c9v1) (fun hs => (page880q9v1 hs rfl).2) ?_
  refine more880 (c:=c9v2) (fun hs => (page880q9v2 hs rfl).2) ?_
  refine more880 (c:=c11v0) (fun hs => (page880q11v0 hs rfl).2) ?_
  refine more880 (c:=c12v1) (fun hs => (page880q12v1 hs rfl).2) ?_
  refine more880 (c:=c12v5) (fun hs => (page880q12v5 hs rfl).2) ?_
  refine more880 (c:=c13v0) (fun hs => (page880q13v0 hs rfl).2) ?_
  refine more880 (c:=c15v1) (fun hs => (page880q15v1 hs rfl).2) ?_
  refine more880 (c:=c15v2) (fun hs => (page880q15v2 hs rfl).2) ?_
  refine more880 (c:=c15v4) (fun hs => (page880q15v4 hs rfl).2) ?_
  refine more880 (c:=c15v7) (fun hs => (page880q15v7 hs rfl).2) ?_
  refine more880 (c:=c15v8) (fun hs => (page880q15v8 hs rfl).2) ?_
  refine more880 (c:=c15v11) (fun hs => (page880q15v11 hs rfl).2) ?_
  refine more880 (c:=c15v13) (fun hs => (page880q15v13 hs rfl).2) ?_
  refine more880 (c:=c15v14) (fun hs => (page880q15v14 hs rfl).2) ?_
  refine more880 (c:=c16v1) (fun hs => (page880q16v1 hs rfl).2) ?_
  refine more880 (c:=c17v0) (fun hs => (page880q17v0 hs rfl).2) ?_
  refine more880 (c:=c19v0) (fun hs => (page880q19v0 hs rfl).2) ?_
  refine more880 (c:=c20v1) (fun hs => (page880q20v1 hs rfl).2) ?_
  refine more880 (c:=c20v3) (fun hs => (page880q20v3 hs rfl).2) ?_
  refine more880 (c:=c20v7) (fun hs => (page880q20v7 hs rfl).2) ?_
  refine more880 (c:=c20v9) (fun hs => (page880q20v9 hs rfl).2) ?_
  refine more880 (c:=c21v1) (fun hs => (page880q21v1 hs rfl).2) ?_
  refine more880 (c:=c21v2) (fun hs => (page880q21v2 hs rfl).2) ?_
  refine more880 (c:=c23v0) (fun hs => (page880q23v0 hs rfl).2) ?_
  refine more880 (c:=c24v1) (fun hs => (page880q24v1 hs rfl).2) ?_
  refine more880 (c:=c24v5) (fun hs => (page880q24v5 hs rfl).2) ?_
  refine more880 (c:=c25v1) (fun hs => (page880q25v1 hs rfl).2) ?_
  refine more880 (c:=c25v2) (fun hs => (page880q25v2 hs rfl).2) ?_
  refine more880 (c:=c25v3) (fun hs => (page880q25v3 hs rfl).2) ?_
  refine more880 (c:=c25v4) (fun hs => (page880q25v4 hs rfl).2) ?_
  refine more880 (c:=c27v1) (fun hs => (page880q27v1 hs rfl).2) ?_
  refine more880 (c:=c27v2) (fun hs => (page880q27v2 hs rfl).2) ?_
  refine more880 (c:=c28v1) (fun hs => (page880q28v1 hs rfl).2) ?_
  refine more880 (c:=c29v0) (fun hs => (page880q29v0 hs rfl).2) ?_
  refine more880 (c:=c31v0) (fun hs => (page880q31v0 hs rfl).2) ?_
  refine more880 (c:=c32v1) (fun hs => (page880q32v1 hs rfl).2) ?_
  refine more880 (c:=c33v1) (fun hs => (page880q33v1 hs rfl).2) ?_
  refine more880 (c:=c33v2) (fun hs => (page880q33v2 hs rfl).2) ?_
  refine more880 (c:=c35v1) (fun hs => (page880q35v1 hs rfl).2) ?_
  refine more880 (c:=c35v2) (fun hs => (page880q35v2 hs rfl).2) ?_
  refine more880 (c:=c35v3) (fun hs => (page880q35v3 hs rfl).2) ?_
  refine more880 (c:=c35v4) (fun hs => (page880q35v4 hs rfl).2) ?_
  refine more880 (c:=c36v1) (fun hs => (page880q36v1 hs rfl).2) ?_
  refine more880 (c:=c36v5) (fun hs => (page880q36v5 hs rfl).2) ?_
  refine more880 (c:=c37v0) (fun hs => (page880q37v0 hs rfl).2) ?_
  refine more880 (c:=c39v1) (fun hs => (page880q39v1 hs rfl).2) ?_
  refine more880 (c:=c39v2) (fun hs => (page880q39v2 hs rfl).2) ?_
  refine more880 (c:=c40v1) (fun hs => (page880q40v1 hs rfl).2) ?_
  refine more880 (c:=c40v3) (fun hs => (page880q40v3 hs rfl).2) ?_
  refine more880 (c:=c40v7) (fun hs => (page880q40v7 hs rfl).2) ?_
  refine more880 (c:=c40v9) (fun hs => (page880q40v9 hs rfl).2) ?_
  refine more880 (c:=c41v0) (fun hs => (page880q41v0 hs rfl).2) ?_
  refine more880 (c:=c43v0) (fun hs => (page880q43v0 hs rfl).2) ?_
  refine more880 (c:=c44v1) (fun hs => (page880q44v1 hs rfl).2) ?_
  refine more880 (c:=c45v1) (fun hs => (page880q45v1 hs rfl).2) ?_
  refine more880 (c:=c45v2) (fun hs => (page880q45v2 hs rfl).2) ?_
  refine more880 (c:=c45v4) (fun hs => (page880q45v4 hs rfl).2) ?_
  refine more880 (c:=c45v7) (fun hs => (page880q45v7 hs rfl).2) ?_
  refine more880 (c:=c45v8) (fun hs => (page880q45v8 hs rfl).2) ?_
  refine more880 (c:=c45v11) (fun hs => (page880q45v11 hs rfl).2) ?_
  refine more880 (c:=c45v13) (fun hs => (page880q45v13 hs rfl).2) ?_
  refine more880 (c:=c45v14) (fun hs => (page880q45v14 hs rfl).2) ?_
  refine more880 (c:=c47v0) (fun hs => (page880q47v0 hs rfl).2) ?_
  refine more880 (c:=c48v1) (fun hs => (page880q48v1 hs rfl).2) ?_
  refine more880 (c:=c48v5) (fun hs => (page880q48v5 hs rfl).2) ?_
  refine more880 (c:=c49v0) (fun hs => (page880q49v0 hs rfl).2) ?_
  refine more880 (c:=c51v1) (fun hs => (page880q51v1 hs rfl).2) ?_
  refine more880 (c:=c51v2) (fun hs => (page880q51v2 hs rfl).2) ?_
  refine more880 (c:=c52v1) (fun hs => (page880q52v1 hs rfl).2) ?_
  refine more880 (c:=c53v0) (fun hs => (page880q53v0 hs rfl).2) ?_
  refine more880 (c:=c55v1) (fun hs => (page880q55v1 hs rfl).2) ?_
  refine more880 (c:=c55v2) (fun hs => (page880q55v2 hs rfl).2) ?_
  refine more880 (c:=c55v3) (fun hs => (page880q55v3 hs rfl).2) ?_
  refine more880 (c:=c55v4) (fun hs => (page880q55v4 hs rfl).2) ?_
  refine more880 (c:=c56v1) (fun hs => (page880q56v1 hs rfl).2) ?_
  refine more880 (c:=c57v1) (fun hs => (page880q57v1 hs rfl).2) ?_
  refine more880 (c:=c57v2) (fun hs => (page880q57v2 hs rfl).2) ?_
  refine more880 (c:=c59v0) (fun hs => (page880q59v0 hs rfl).2) ?_
  refine more880 (c:=c60v1) (fun hs => (page880q60v1 hs rfl).2) ?_
  refine more880 (c:=c60v7) (fun hs => (page880q60v7 hs rfl).2) ?_
  refine more880 (c:=c60v11) (fun hs => (page880q60v11 hs rfl).2) ?_
  refine more880 (c:=c60v13) (fun hs => (page880q60v13 hs rfl).2) ?_
  refine more880 (c:=c60v17) (fun hs => (page880q60v17 hs rfl).2) ?_
  refine more880 (c:=c60v19) (fun hs => (page880q60v19 hs rfl).2) ?_
  refine more880 (c:=c60v23) (fun hs => (page880q60v23 hs rfl).2) ?_
  refine more880 (c:=c60v29) (fun hs => (page880q60v29 hs rfl).2) ?_
  refine more880 (c:=c61v0) (fun hs => (page880q61v0 hs rfl).2) ?_
  refine more880 (c:=c63v1) (fun hs => (page880q63v1 hs rfl).2) ?_
  refine more880 (c:=c63v2) (fun hs => (page880q63v2 hs rfl).2) ?_
  refine more880 (c:=c64v1) (fun hs => (page880q64v1 hs rfl).2) ?_
  refine more880 (c:=c65v1) (fun hs => (page880q65v1 hs rfl).2) ?_
  refine more880 (c:=c65v2) (fun hs => (page880q65v2 hs rfl).2) ?_
  refine more880 (c:=c65v3) (fun hs => (page880q65v3 hs rfl).2) ?_
  refine more880 (c:=c65v4) (fun hs => (page880q65v4 hs rfl).2) ?_
  refine more880 (c:=c67v0) (fun hs => (page880q67v0 hs rfl).2) ?_
  refine more880 (c:=c68v1) (fun hs => (page880q68v1 hs rfl).2) ?_
  refine more880 (c:=c69v1) (fun hs => (page880q69v1 hs rfl).2) ?_
  refine more880 (c:=c69v2) (fun hs => (page880q69v2 hs rfl).2) ?_
  refine more880 (c:=c71v0) (fun hs => (page880q71v0 hs rfl).2) ?_
  refine more880 (c:=c72v1) (fun hs => (page880q72v1 hs rfl).2) ?_
  refine more880 (c:=c72v5) (fun hs => (page880q72v5 hs rfl).2) ?_
  refine more880 (c:=c73v0) (fun hs => (page880q73v0 hs rfl).2) ?_
  refine more880 (c:=c75v1) (fun hs => (page880q75v1 hs rfl).2) ?_
  refine more880 (c:=c75v2) (fun hs => (page880q75v2 hs rfl).2) ?_
  refine more880 (c:=c75v4) (fun hs => (page880q75v4 hs rfl).2) ?_
  refine more880 (c:=c75v7) (fun hs => (page880q75v7 hs rfl).2) ?_
  refine more880 (c:=c75v8) (fun hs => (page880q75v8 hs rfl).2) ?_
  refine more880 (c:=c75v11) (fun hs => (page880q75v11 hs rfl).2) ?_
  refine more880 (c:=c75v13) (fun hs => (page880q75v13 hs rfl).2) ?_
  refine more880 (c:=c75v14) (fun hs => (page880q75v14 hs rfl).2) ?_
  refine more880 (c:=c76v1) (fun hs => (page880q76v1 hs rfl).2) ?_
  refine more880 (c:=c77v0) (fun hs => (page880q77v0 hs rfl).2) ?_
  refine more880 (c:=c79v0) (fun hs => (page880q79v0 hs rfl).2) ?_
  refine more880 (c:=c80v1) (fun hs => (page880q80v1 hs rfl).2) ?_
  refine more880 (c:=c80v3) (fun hs => (page880q80v3 hs rfl).2) ?_
  refine more880 (c:=c80v7) (fun hs => (page880q80v7 hs rfl).2) ?_
  refine more880 (c:=c80v9) (fun hs => (page880q80v9 hs rfl).2) ?_
  refine more880 (c:=c81v1) (fun hs => (page880q81v1 hs rfl).2) ?_
  refine more880 (c:=c81v2) (fun hs => (page880q81v2 hs rfl).2) ?_
  refine more880 (c:=c83v0) (fun hs => (page880q83v0 hs rfl).2) ?_
  refine more880 (c:=c84v1) (fun hs => (page880q84v1 hs rfl).2) ?_
  refine more880 (c:=c84v5) (fun hs => (page880q84v5 hs rfl).2) ?_
  refine more880 (c:=c85v1) (fun hs => (page880q85v1 hs rfl).2) ?_
  refine more880 (c:=c85v2) (fun hs => (page880q85v2 hs rfl).2) ?_
  refine more880 (c:=c85v3) (fun hs => (page880q85v3 hs rfl).2) ?_
  refine more880 (c:=c85v4) (fun hs => (page880q85v4 hs rfl).2) ?_
  refine more880 (c:=c87v1) (fun hs => (page880q87v1 hs rfl).2) ?_
  refine more880 (c:=c87v2) (fun hs => (page880q87v2 hs rfl).2) ?_
  refine more880 (c:=c88v1) (fun hs => (page880q88v1 hs rfl).2) ?_
  refine more880 (c:=c89v0) (fun hs => (page880q89v0 hs rfl).2) ?_
  refine more880 (c:=c91v0) (fun hs => (page880q91v0 hs rfl).2) ?_
  refine more880 (c:=c92v1) (fun hs => (page880q92v1 hs rfl).2) ?_
  refine more880 (c:=c93v1) (fun hs => (page880q93v1 hs rfl).2) ?_
  refine more880 (c:=c93v2) (fun hs => (page880q93v2 hs rfl).2) ?_
  refine more880 (c:=c95v1) (fun hs => (page880q95v1 hs rfl).2) ?_
  refine more880 (c:=c95v2) (fun hs => (page880q95v2 hs rfl).2) ?_
  refine more880 (c:=c95v3) (fun hs => (page880q95v3 hs rfl).2) ?_
  refine more880 (c:=c95v4) (fun hs => (page880q95v4 hs rfl).2) ?_
  refine more880 (c:=c96v1) (fun hs => (page880q96v1 hs rfl).2) ?_
  refine more880 (c:=c96v5) (fun hs => (page880q96v5 hs rfl).2) ?_
  refine more880 (c:=c97v0) (fun hs => (page880q97v0 hs rfl).2) ?_
  refine more880 (c:=c99v1) (fun hs => (page880q99v1 hs rfl).2) ?_
  refine more880 (c:=c99v2) (fun hs => (page880q99v2 hs rfl).2) ?_
  refine more880 (c:=c100v1) (fun hs => (page880q100v1 hs rfl).2) ?_
  refine more880 (c:=c100v3) (fun hs => (page880q100v3 hs rfl).2) ?_
  refine more880 (c:=c100v7) (fun hs => (page880q100v7 hs rfl).2) ?_
  refine more880 (c:=c100v9) (fun hs => (page880q100v9 hs rfl).2) ?_
  refine more880 (c:=c101v0) (fun hs => (page880q101v0 hs rfl).2) ?_
  refine more880 (c:=c103v0) (fun hs => (page880q103v0 hs rfl).2) ?_
  refine more880 (c:=c104v1) (fun hs => (page880q104v1 hs rfl).2) ?_
  refine more880 (c:=c105v1) (fun hs => (page880q105v1 hs rfl).2) ?_
  refine more880 (c:=c105v2) (fun hs => (page880q105v2 hs rfl).2) ?_
  refine more880 (c:=c105v4) (fun hs => (page880q105v4 hs rfl).2) ?_
  refine more880 (c:=c105v7) (fun hs => (page880q105v7 hs rfl).2) ?_
  refine more880 (c:=c105v8) (fun hs => (page880q105v8 hs rfl).2) ?_
  refine more880 (c:=c105v11) (fun hs => (page880q105v11 hs rfl).2) ?_
  refine more880 (c:=c105v13) (fun hs => (page880q105v13 hs rfl).2) ?_
  refine more880 (c:=c105v14) (fun hs => (page880q105v14 hs rfl).2) ?_
  simp

theorem prefix880 : G018AP.APRange 6920706599 1.74499 :=
  through reached880 (by decide) (by decide)

theorem checked880 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 6920706599) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix880 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked880
