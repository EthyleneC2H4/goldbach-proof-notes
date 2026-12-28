import Arrival1040

namespace G018Weave
open G018Wheel
noncomputable section

lemma more1040 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 1040 c) (ht : ∀ d ∈ xs, Sound d → ToPage 1040 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 1040 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached1040 : ∀ c ∈ profiles, ToPage 1040 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 1040 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more1040 (c:=c3v1) (fun hs => (page1040q3v1 hs rfl).2) ?_
  refine more1040 (c:=c3v2) (fun hs => (page1040q3v2 hs rfl).2) ?_
  refine more1040 (c:=c4v1) (fun hs => (page1040q4v1 hs rfl).2) ?_
  refine more1040 (c:=c5v1) (fun hs => (page1040q5v1 hs rfl).2) ?_
  refine more1040 (c:=c5v2) (fun hs => (page1040q5v2 hs rfl).2) ?_
  refine more1040 (c:=c5v3) (fun hs => (page1040q5v3 hs rfl).2) ?_
  refine more1040 (c:=c5v4) (fun hs => (page1040q5v4 hs rfl).2) ?_
  refine more1040 (c:=c7v0) (fun hs => (page1040q7v0 hs rfl).2) ?_
  refine more1040 (c:=c8v1) (fun hs => (page1040q8v1 hs rfl).2) ?_
  refine more1040 (c:=c9v1) (fun hs => (page1040q9v1 hs rfl).2) ?_
  refine more1040 (c:=c9v2) (fun hs => (page1040q9v2 hs rfl).2) ?_
  refine more1040 (c:=c11v0) (fun hs => (page1040q11v0 hs rfl).2) ?_
  refine more1040 (c:=c12v1) (fun hs => (page1040q12v1 hs rfl).2) ?_
  refine more1040 (c:=c12v5) (fun hs => (page1040q12v5 hs rfl).2) ?_
  refine more1040 (c:=c13v0) (fun hs => (page1040q13v0 hs rfl).2) ?_
  refine more1040 (c:=c15v1) (fun hs => (page1040q15v1 hs rfl).2) ?_
  refine more1040 (c:=c15v2) (fun hs => (page1040q15v2 hs rfl).2) ?_
  refine more1040 (c:=c15v4) (fun hs => (page1040q15v4 hs rfl).2) ?_
  refine more1040 (c:=c15v7) (fun hs => (page1040q15v7 hs rfl).2) ?_
  refine more1040 (c:=c15v8) (fun hs => (page1040q15v8 hs rfl).2) ?_
  refine more1040 (c:=c15v11) (fun hs => (page1040q15v11 hs rfl).2) ?_
  refine more1040 (c:=c15v13) (fun hs => (page1040q15v13 hs rfl).2) ?_
  refine more1040 (c:=c15v14) (fun hs => (page1040q15v14 hs rfl).2) ?_
  refine more1040 (c:=c16v1) (fun hs => (page1040q16v1 hs rfl).2) ?_
  refine more1040 (c:=c17v0) (fun hs => (page1040q17v0 hs rfl).2) ?_
  refine more1040 (c:=c19v0) (fun hs => (page1040q19v0 hs rfl).2) ?_
  refine more1040 (c:=c20v1) (fun hs => (page1040q20v1 hs rfl).2) ?_
  refine more1040 (c:=c20v3) (fun hs => (page1040q20v3 hs rfl).2) ?_
  refine more1040 (c:=c20v7) (fun hs => (page1040q20v7 hs rfl).2) ?_
  refine more1040 (c:=c20v9) (fun hs => (page1040q20v9 hs rfl).2) ?_
  refine more1040 (c:=c21v1) (fun hs => (page1040q21v1 hs rfl).2) ?_
  refine more1040 (c:=c21v2) (fun hs => (page1040q21v2 hs rfl).2) ?_
  refine more1040 (c:=c23v0) (fun hs => (page1040q23v0 hs rfl).2) ?_
  refine more1040 (c:=c24v1) (fun hs => (page1040q24v1 hs rfl).2) ?_
  refine more1040 (c:=c24v5) (fun hs => (page1040q24v5 hs rfl).2) ?_
  refine more1040 (c:=c25v1) (fun hs => (page1040q25v1 hs rfl).2) ?_
  refine more1040 (c:=c25v2) (fun hs => (page1040q25v2 hs rfl).2) ?_
  refine more1040 (c:=c25v3) (fun hs => (page1040q25v3 hs rfl).2) ?_
  refine more1040 (c:=c25v4) (fun hs => (page1040q25v4 hs rfl).2) ?_
  refine more1040 (c:=c27v1) (fun hs => (page1040q27v1 hs rfl).2) ?_
  refine more1040 (c:=c27v2) (fun hs => (page1040q27v2 hs rfl).2) ?_
  refine more1040 (c:=c28v1) (fun hs => (page1040q28v1 hs rfl).2) ?_
  refine more1040 (c:=c29v0) (fun hs => (page1040q29v0 hs rfl).2) ?_
  refine more1040 (c:=c31v0) (fun hs => (page1040q31v0 hs rfl).2) ?_
  refine more1040 (c:=c32v1) (fun hs => (page1040q32v1 hs rfl).2) ?_
  refine more1040 (c:=c33v1) (fun hs => (page1040q33v1 hs rfl).2) ?_
  refine more1040 (c:=c33v2) (fun hs => (page1040q33v2 hs rfl).2) ?_
  refine more1040 (c:=c35v1) (fun hs => (page1040q35v1 hs rfl).2) ?_
  refine more1040 (c:=c35v2) (fun hs => (page1040q35v2 hs rfl).2) ?_
  refine more1040 (c:=c35v3) (fun hs => (page1040q35v3 hs rfl).2) ?_
  refine more1040 (c:=c35v4) (fun hs => (page1040q35v4 hs rfl).2) ?_
  refine more1040 (c:=c36v1) (fun hs => (page1040q36v1 hs rfl).2) ?_
  refine more1040 (c:=c36v5) (fun hs => (page1040q36v5 hs rfl).2) ?_
  refine more1040 (c:=c37v0) (fun hs => (page1040q37v0 hs rfl).2) ?_
  refine more1040 (c:=c39v1) (fun hs => (page1040q39v1 hs rfl).2) ?_
  refine more1040 (c:=c39v2) (fun hs => (page1040q39v2 hs rfl).2) ?_
  refine more1040 (c:=c40v1) (fun hs => (page1040q40v1 hs rfl).2) ?_
  refine more1040 (c:=c40v3) (fun hs => (page1040q40v3 hs rfl).2) ?_
  refine more1040 (c:=c40v7) (fun hs => (page1040q40v7 hs rfl).2) ?_
  refine more1040 (c:=c40v9) (fun hs => (page1040q40v9 hs rfl).2) ?_
  refine more1040 (c:=c41v0) (fun hs => (page1040q41v0 hs rfl).2) ?_
  refine more1040 (c:=c43v0) (fun hs => (page1040q43v0 hs rfl).2) ?_
  refine more1040 (c:=c44v1) (fun hs => (page1040q44v1 hs rfl).2) ?_
  refine more1040 (c:=c45v1) (fun hs => (page1040q45v1 hs rfl).2) ?_
  refine more1040 (c:=c45v2) (fun hs => (page1040q45v2 hs rfl).2) ?_
  refine more1040 (c:=c45v4) (fun hs => (page1040q45v4 hs rfl).2) ?_
  refine more1040 (c:=c45v7) (fun hs => (page1040q45v7 hs rfl).2) ?_
  refine more1040 (c:=c45v8) (fun hs => (page1040q45v8 hs rfl).2) ?_
  refine more1040 (c:=c45v11) (fun hs => (page1040q45v11 hs rfl).2) ?_
  refine more1040 (c:=c45v13) (fun hs => (page1040q45v13 hs rfl).2) ?_
  refine more1040 (c:=c45v14) (fun hs => (page1040q45v14 hs rfl).2) ?_
  refine more1040 (c:=c47v0) (fun hs => (page1040q47v0 hs rfl).2) ?_
  refine more1040 (c:=c48v1) (fun hs => (page1040q48v1 hs rfl).2) ?_
  refine more1040 (c:=c48v5) (fun hs => (page1040q48v5 hs rfl).2) ?_
  refine more1040 (c:=c49v0) (fun hs => (page1040q49v0 hs rfl).2) ?_
  refine more1040 (c:=c51v1) (fun hs => (page1040q51v1 hs rfl).2) ?_
  refine more1040 (c:=c51v2) (fun hs => (page1040q51v2 hs rfl).2) ?_
  refine more1040 (c:=c52v1) (fun hs => (page1040q52v1 hs rfl).2) ?_
  refine more1040 (c:=c53v0) (fun hs => (page1040q53v0 hs rfl).2) ?_
  refine more1040 (c:=c55v1) (fun hs => (page1040q55v1 hs rfl).2) ?_
  refine more1040 (c:=c55v2) (fun hs => (page1040q55v2 hs rfl).2) ?_
  refine more1040 (c:=c55v3) (fun hs => (page1040q55v3 hs rfl).2) ?_
  refine more1040 (c:=c55v4) (fun hs => (page1040q55v4 hs rfl).2) ?_
  refine more1040 (c:=c56v1) (fun hs => (page1040q56v1 hs rfl).2) ?_
  refine more1040 (c:=c57v1) (fun hs => (page1040q57v1 hs rfl).2) ?_
  refine more1040 (c:=c57v2) (fun hs => (page1040q57v2 hs rfl).2) ?_
  refine more1040 (c:=c59v0) (fun hs => (page1040q59v0 hs rfl).2) ?_
  refine more1040 (c:=c60v1) (fun hs => (page1040q60v1 hs rfl).2) ?_
  refine more1040 (c:=c60v7) (fun hs => (page1040q60v7 hs rfl).2) ?_
  refine more1040 (c:=c60v11) (fun hs => (page1040q60v11 hs rfl).2) ?_
  refine more1040 (c:=c60v13) (fun hs => (page1040q60v13 hs rfl).2) ?_
  refine more1040 (c:=c60v17) (fun hs => (page1040q60v17 hs rfl).2) ?_
  refine more1040 (c:=c60v19) (fun hs => (page1040q60v19 hs rfl).2) ?_
  refine more1040 (c:=c60v23) (fun hs => (page1040q60v23 hs rfl).2) ?_
  refine more1040 (c:=c60v29) (fun hs => (page1040q60v29 hs rfl).2) ?_
  refine more1040 (c:=c61v0) (fun hs => (page1040q61v0 hs rfl).2) ?_
  refine more1040 (c:=c63v1) (fun hs => (page1040q63v1 hs rfl).2) ?_
  refine more1040 (c:=c63v2) (fun hs => (page1040q63v2 hs rfl).2) ?_
  refine more1040 (c:=c64v1) (fun hs => (page1040q64v1 hs rfl).2) ?_
  refine more1040 (c:=c65v1) (fun hs => (page1040q65v1 hs rfl).2) ?_
  refine more1040 (c:=c65v2) (fun hs => (page1040q65v2 hs rfl).2) ?_
  refine more1040 (c:=c65v3) (fun hs => (page1040q65v3 hs rfl).2) ?_
  refine more1040 (c:=c65v4) (fun hs => (page1040q65v4 hs rfl).2) ?_
  refine more1040 (c:=c67v0) (fun hs => (page1040q67v0 hs rfl).2) ?_
  refine more1040 (c:=c68v1) (fun hs => (page1040q68v1 hs rfl).2) ?_
  refine more1040 (c:=c69v1) (fun hs => (page1040q69v1 hs rfl).2) ?_
  refine more1040 (c:=c69v2) (fun hs => (page1040q69v2 hs rfl).2) ?_
  refine more1040 (c:=c71v0) (fun hs => (page1040q71v0 hs rfl).2) ?_
  refine more1040 (c:=c72v1) (fun hs => (page1040q72v1 hs rfl).2) ?_
  refine more1040 (c:=c72v5) (fun hs => (page1040q72v5 hs rfl).2) ?_
  refine more1040 (c:=c73v0) (fun hs => (page1040q73v0 hs rfl).2) ?_
  refine more1040 (c:=c75v1) (fun hs => (page1040q75v1 hs rfl).2) ?_
  refine more1040 (c:=c75v2) (fun hs => (page1040q75v2 hs rfl).2) ?_
  refine more1040 (c:=c75v4) (fun hs => (page1040q75v4 hs rfl).2) ?_
  refine more1040 (c:=c75v7) (fun hs => (page1040q75v7 hs rfl).2) ?_
  refine more1040 (c:=c75v8) (fun hs => (page1040q75v8 hs rfl).2) ?_
  refine more1040 (c:=c75v11) (fun hs => (page1040q75v11 hs rfl).2) ?_
  refine more1040 (c:=c75v13) (fun hs => (page1040q75v13 hs rfl).2) ?_
  refine more1040 (c:=c75v14) (fun hs => (page1040q75v14 hs rfl).2) ?_
  refine more1040 (c:=c76v1) (fun hs => (page1040q76v1 hs rfl).2) ?_
  refine more1040 (c:=c77v0) (fun hs => (page1040q77v0 hs rfl).2) ?_
  refine more1040 (c:=c79v0) (fun hs => (page1040q79v0 hs rfl).2) ?_
  refine more1040 (c:=c80v1) (fun hs => (page1040q80v1 hs rfl).2) ?_
  refine more1040 (c:=c80v3) (fun hs => (page1040q80v3 hs rfl).2) ?_
  refine more1040 (c:=c80v7) (fun hs => (page1040q80v7 hs rfl).2) ?_
  refine more1040 (c:=c80v9) (fun hs => (page1040q80v9 hs rfl).2) ?_
  refine more1040 (c:=c81v1) (fun hs => (page1040q81v1 hs rfl).2) ?_
  refine more1040 (c:=c81v2) (fun hs => (page1040q81v2 hs rfl).2) ?_
  refine more1040 (c:=c83v0) (fun hs => (page1040q83v0 hs rfl).2) ?_
  refine more1040 (c:=c84v1) (fun hs => (page1040q84v1 hs rfl).2) ?_
  refine more1040 (c:=c84v5) (fun hs => (page1040q84v5 hs rfl).2) ?_
  refine more1040 (c:=c85v1) (fun hs => (page1040q85v1 hs rfl).2) ?_
  refine more1040 (c:=c85v2) (fun hs => (page1040q85v2 hs rfl).2) ?_
  refine more1040 (c:=c85v3) (fun hs => (page1040q85v3 hs rfl).2) ?_
  refine more1040 (c:=c85v4) (fun hs => (page1040q85v4 hs rfl).2) ?_
  refine more1040 (c:=c87v1) (fun hs => (page1040q87v1 hs rfl).2) ?_
  refine more1040 (c:=c87v2) (fun hs => (page1040q87v2 hs rfl).2) ?_
  refine more1040 (c:=c88v1) (fun hs => (page1040q88v1 hs rfl).2) ?_
  refine more1040 (c:=c89v0) (fun hs => (page1040q89v0 hs rfl).2) ?_
  refine more1040 (c:=c91v0) (fun hs => (page1040q91v0 hs rfl).2) ?_
  refine more1040 (c:=c92v1) (fun hs => (page1040q92v1 hs rfl).2) ?_
  refine more1040 (c:=c93v1) (fun hs => (page1040q93v1 hs rfl).2) ?_
  refine more1040 (c:=c93v2) (fun hs => (page1040q93v2 hs rfl).2) ?_
  refine more1040 (c:=c95v1) (fun hs => (page1040q95v1 hs rfl).2) ?_
  refine more1040 (c:=c95v2) (fun hs => (page1040q95v2 hs rfl).2) ?_
  refine more1040 (c:=c95v3) (fun hs => (page1040q95v3 hs rfl).2) ?_
  refine more1040 (c:=c95v4) (fun hs => (page1040q95v4 hs rfl).2) ?_
  refine more1040 (c:=c96v1) (fun hs => (page1040q96v1 hs rfl).2) ?_
  refine more1040 (c:=c96v5) (fun hs => (page1040q96v5 hs rfl).2) ?_
  refine more1040 (c:=c97v0) (fun hs => (page1040q97v0 hs rfl).2) ?_
  refine more1040 (c:=c99v1) (fun hs => (page1040q99v1 hs rfl).2) ?_
  refine more1040 (c:=c99v2) (fun hs => (page1040q99v2 hs rfl).2) ?_
  refine more1040 (c:=c100v1) (fun hs => (page1040q100v1 hs rfl).2) ?_
  refine more1040 (c:=c100v3) (fun hs => (page1040q100v3 hs rfl).2) ?_
  refine more1040 (c:=c100v7) (fun hs => (page1040q100v7 hs rfl).2) ?_
  refine more1040 (c:=c100v9) (fun hs => (page1040q100v9 hs rfl).2) ?_
  refine more1040 (c:=c101v0) (fun hs => (page1040q101v0 hs rfl).2) ?_
  refine more1040 (c:=c103v0) (fun hs => (page1040q103v0 hs rfl).2) ?_
  refine more1040 (c:=c104v1) (fun hs => (page1040q104v1 hs rfl).2) ?_
  refine more1040 (c:=c105v1) (fun hs => (page1040q105v1 hs rfl).2) ?_
  refine more1040 (c:=c105v2) (fun hs => (page1040q105v2 hs rfl).2) ?_
  refine more1040 (c:=c105v4) (fun hs => (page1040q105v4 hs rfl).2) ?_
  refine more1040 (c:=c105v7) (fun hs => (page1040q105v7 hs rfl).2) ?_
  refine more1040 (c:=c105v8) (fun hs => (page1040q105v8 hs rfl).2) ?_
  refine more1040 (c:=c105v11) (fun hs => (page1040q105v11 hs rfl).2) ?_
  refine more1040 (c:=c105v13) (fun hs => (page1040q105v13 hs rfl).2) ?_
  refine more1040 (c:=c105v14) (fun hs => (page1040q105v14 hs rfl).2) ?_
  simp

theorem prefix1040 : G018AP.APRange 8178997799 1.74499 :=
  through reached1040 (by decide) (by decide)

theorem checked1040 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 8178997799) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix1040 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked1040
