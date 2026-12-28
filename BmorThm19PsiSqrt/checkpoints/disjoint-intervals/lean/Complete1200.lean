import Arrival1200

namespace G018Weave
open G018Wheel
noncomputable section

lemma more1200 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 1200 c) (ht : ∀ d ∈ xs, Sound d → ToPage 1200 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 1200 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached1200 : ∀ c ∈ profiles, ToPage 1200 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 1200 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more1200 (c:=c3v1) (fun hs => (page1200q3v1 hs rfl).2) ?_
  refine more1200 (c:=c3v2) (fun hs => (page1200q3v2 hs rfl).2) ?_
  refine more1200 (c:=c4v1) (fun hs => (page1200q4v1 hs rfl).2) ?_
  refine more1200 (c:=c5v1) (fun hs => (page1200q5v1 hs rfl).2) ?_
  refine more1200 (c:=c5v2) (fun hs => (page1200q5v2 hs rfl).2) ?_
  refine more1200 (c:=c5v3) (fun hs => (page1200q5v3 hs rfl).2) ?_
  refine more1200 (c:=c5v4) (fun hs => (page1200q5v4 hs rfl).2) ?_
  refine more1200 (c:=c7v0) (fun hs => (page1200q7v0 hs rfl).2) ?_
  refine more1200 (c:=c8v1) (fun hs => (page1200q8v1 hs rfl).2) ?_
  refine more1200 (c:=c9v1) (fun hs => (page1200q9v1 hs rfl).2) ?_
  refine more1200 (c:=c9v2) (fun hs => (page1200q9v2 hs rfl).2) ?_
  refine more1200 (c:=c11v0) (fun hs => (page1200q11v0 hs rfl).2) ?_
  refine more1200 (c:=c12v1) (fun hs => (page1200q12v1 hs rfl).2) ?_
  refine more1200 (c:=c12v5) (fun hs => (page1200q12v5 hs rfl).2) ?_
  refine more1200 (c:=c13v0) (fun hs => (page1200q13v0 hs rfl).2) ?_
  refine more1200 (c:=c15v1) (fun hs => (page1200q15v1 hs rfl).2) ?_
  refine more1200 (c:=c15v2) (fun hs => (page1200q15v2 hs rfl).2) ?_
  refine more1200 (c:=c15v4) (fun hs => (page1200q15v4 hs rfl).2) ?_
  refine more1200 (c:=c15v7) (fun hs => (page1200q15v7 hs rfl).2) ?_
  refine more1200 (c:=c15v8) (fun hs => (page1200q15v8 hs rfl).2) ?_
  refine more1200 (c:=c15v11) (fun hs => (page1200q15v11 hs rfl).2) ?_
  refine more1200 (c:=c15v13) (fun hs => (page1200q15v13 hs rfl).2) ?_
  refine more1200 (c:=c15v14) (fun hs => (page1200q15v14 hs rfl).2) ?_
  refine more1200 (c:=c16v1) (fun hs => (page1200q16v1 hs rfl).2) ?_
  refine more1200 (c:=c17v0) (fun hs => (page1200q17v0 hs rfl).2) ?_
  refine more1200 (c:=c19v0) (fun hs => (page1200q19v0 hs rfl).2) ?_
  refine more1200 (c:=c20v1) (fun hs => (page1200q20v1 hs rfl).2) ?_
  refine more1200 (c:=c20v3) (fun hs => (page1200q20v3 hs rfl).2) ?_
  refine more1200 (c:=c20v7) (fun hs => (page1200q20v7 hs rfl).2) ?_
  refine more1200 (c:=c20v9) (fun hs => (page1200q20v9 hs rfl).2) ?_
  refine more1200 (c:=c21v1) (fun hs => (page1200q21v1 hs rfl).2) ?_
  refine more1200 (c:=c21v2) (fun hs => (page1200q21v2 hs rfl).2) ?_
  refine more1200 (c:=c23v0) (fun hs => (page1200q23v0 hs rfl).2) ?_
  refine more1200 (c:=c24v1) (fun hs => (page1200q24v1 hs rfl).2) ?_
  refine more1200 (c:=c24v5) (fun hs => (page1200q24v5 hs rfl).2) ?_
  refine more1200 (c:=c25v1) (fun hs => (page1200q25v1 hs rfl).2) ?_
  refine more1200 (c:=c25v2) (fun hs => (page1200q25v2 hs rfl).2) ?_
  refine more1200 (c:=c25v3) (fun hs => (page1200q25v3 hs rfl).2) ?_
  refine more1200 (c:=c25v4) (fun hs => (page1200q25v4 hs rfl).2) ?_
  refine more1200 (c:=c27v1) (fun hs => (page1200q27v1 hs rfl).2) ?_
  refine more1200 (c:=c27v2) (fun hs => (page1200q27v2 hs rfl).2) ?_
  refine more1200 (c:=c28v1) (fun hs => (page1200q28v1 hs rfl).2) ?_
  refine more1200 (c:=c29v0) (fun hs => (page1200q29v0 hs rfl).2) ?_
  refine more1200 (c:=c31v0) (fun hs => (page1200q31v0 hs rfl).2) ?_
  refine more1200 (c:=c32v1) (fun hs => (page1200q32v1 hs rfl).2) ?_
  refine more1200 (c:=c33v1) (fun hs => (page1200q33v1 hs rfl).2) ?_
  refine more1200 (c:=c33v2) (fun hs => (page1200q33v2 hs rfl).2) ?_
  refine more1200 (c:=c35v1) (fun hs => (page1200q35v1 hs rfl).2) ?_
  refine more1200 (c:=c35v2) (fun hs => (page1200q35v2 hs rfl).2) ?_
  refine more1200 (c:=c35v3) (fun hs => (page1200q35v3 hs rfl).2) ?_
  refine more1200 (c:=c35v4) (fun hs => (page1200q35v4 hs rfl).2) ?_
  refine more1200 (c:=c36v1) (fun hs => (page1200q36v1 hs rfl).2) ?_
  refine more1200 (c:=c36v5) (fun hs => (page1200q36v5 hs rfl).2) ?_
  refine more1200 (c:=c37v0) (fun hs => (page1200q37v0 hs rfl).2) ?_
  refine more1200 (c:=c39v1) (fun hs => (page1200q39v1 hs rfl).2) ?_
  refine more1200 (c:=c39v2) (fun hs => (page1200q39v2 hs rfl).2) ?_
  refine more1200 (c:=c40v1) (fun hs => (page1200q40v1 hs rfl).2) ?_
  refine more1200 (c:=c40v3) (fun hs => (page1200q40v3 hs rfl).2) ?_
  refine more1200 (c:=c40v7) (fun hs => (page1200q40v7 hs rfl).2) ?_
  refine more1200 (c:=c40v9) (fun hs => (page1200q40v9 hs rfl).2) ?_
  refine more1200 (c:=c41v0) (fun hs => (page1200q41v0 hs rfl).2) ?_
  refine more1200 (c:=c43v0) (fun hs => (page1200q43v0 hs rfl).2) ?_
  refine more1200 (c:=c44v1) (fun hs => (page1200q44v1 hs rfl).2) ?_
  refine more1200 (c:=c45v1) (fun hs => (page1200q45v1 hs rfl).2) ?_
  refine more1200 (c:=c45v2) (fun hs => (page1200q45v2 hs rfl).2) ?_
  refine more1200 (c:=c45v4) (fun hs => (page1200q45v4 hs rfl).2) ?_
  refine more1200 (c:=c45v7) (fun hs => (page1200q45v7 hs rfl).2) ?_
  refine more1200 (c:=c45v8) (fun hs => (page1200q45v8 hs rfl).2) ?_
  refine more1200 (c:=c45v11) (fun hs => (page1200q45v11 hs rfl).2) ?_
  refine more1200 (c:=c45v13) (fun hs => (page1200q45v13 hs rfl).2) ?_
  refine more1200 (c:=c45v14) (fun hs => (page1200q45v14 hs rfl).2) ?_
  refine more1200 (c:=c47v0) (fun hs => (page1200q47v0 hs rfl).2) ?_
  refine more1200 (c:=c48v1) (fun hs => (page1200q48v1 hs rfl).2) ?_
  refine more1200 (c:=c48v5) (fun hs => (page1200q48v5 hs rfl).2) ?_
  refine more1200 (c:=c49v0) (fun hs => (page1200q49v0 hs rfl).2) ?_
  refine more1200 (c:=c51v1) (fun hs => (page1200q51v1 hs rfl).2) ?_
  refine more1200 (c:=c51v2) (fun hs => (page1200q51v2 hs rfl).2) ?_
  refine more1200 (c:=c52v1) (fun hs => (page1200q52v1 hs rfl).2) ?_
  refine more1200 (c:=c53v0) (fun hs => (page1200q53v0 hs rfl).2) ?_
  refine more1200 (c:=c55v1) (fun hs => (page1200q55v1 hs rfl).2) ?_
  refine more1200 (c:=c55v2) (fun hs => (page1200q55v2 hs rfl).2) ?_
  refine more1200 (c:=c55v3) (fun hs => (page1200q55v3 hs rfl).2) ?_
  refine more1200 (c:=c55v4) (fun hs => (page1200q55v4 hs rfl).2) ?_
  refine more1200 (c:=c56v1) (fun hs => (page1200q56v1 hs rfl).2) ?_
  refine more1200 (c:=c57v1) (fun hs => (page1200q57v1 hs rfl).2) ?_
  refine more1200 (c:=c57v2) (fun hs => (page1200q57v2 hs rfl).2) ?_
  refine more1200 (c:=c59v0) (fun hs => (page1200q59v0 hs rfl).2) ?_
  refine more1200 (c:=c60v1) (fun hs => (page1200q60v1 hs rfl).2) ?_
  refine more1200 (c:=c60v7) (fun hs => (page1200q60v7 hs rfl).2) ?_
  refine more1200 (c:=c60v11) (fun hs => (page1200q60v11 hs rfl).2) ?_
  refine more1200 (c:=c60v13) (fun hs => (page1200q60v13 hs rfl).2) ?_
  refine more1200 (c:=c60v17) (fun hs => (page1200q60v17 hs rfl).2) ?_
  refine more1200 (c:=c60v19) (fun hs => (page1200q60v19 hs rfl).2) ?_
  refine more1200 (c:=c60v23) (fun hs => (page1200q60v23 hs rfl).2) ?_
  refine more1200 (c:=c60v29) (fun hs => (page1200q60v29 hs rfl).2) ?_
  refine more1200 (c:=c61v0) (fun hs => (page1200q61v0 hs rfl).2) ?_
  refine more1200 (c:=c63v1) (fun hs => (page1200q63v1 hs rfl).2) ?_
  refine more1200 (c:=c63v2) (fun hs => (page1200q63v2 hs rfl).2) ?_
  refine more1200 (c:=c64v1) (fun hs => (page1200q64v1 hs rfl).2) ?_
  refine more1200 (c:=c65v1) (fun hs => (page1200q65v1 hs rfl).2) ?_
  refine more1200 (c:=c65v2) (fun hs => (page1200q65v2 hs rfl).2) ?_
  refine more1200 (c:=c65v3) (fun hs => (page1200q65v3 hs rfl).2) ?_
  refine more1200 (c:=c65v4) (fun hs => (page1200q65v4 hs rfl).2) ?_
  refine more1200 (c:=c67v0) (fun hs => (page1200q67v0 hs rfl).2) ?_
  refine more1200 (c:=c68v1) (fun hs => (page1200q68v1 hs rfl).2) ?_
  refine more1200 (c:=c69v1) (fun hs => (page1200q69v1 hs rfl).2) ?_
  refine more1200 (c:=c69v2) (fun hs => (page1200q69v2 hs rfl).2) ?_
  refine more1200 (c:=c71v0) (fun hs => (page1200q71v0 hs rfl).2) ?_
  refine more1200 (c:=c72v1) (fun hs => (page1200q72v1 hs rfl).2) ?_
  refine more1200 (c:=c72v5) (fun hs => (page1200q72v5 hs rfl).2) ?_
  refine more1200 (c:=c73v0) (fun hs => (page1200q73v0 hs rfl).2) ?_
  refine more1200 (c:=c75v1) (fun hs => (page1200q75v1 hs rfl).2) ?_
  refine more1200 (c:=c75v2) (fun hs => (page1200q75v2 hs rfl).2) ?_
  refine more1200 (c:=c75v4) (fun hs => (page1200q75v4 hs rfl).2) ?_
  refine more1200 (c:=c75v7) (fun hs => (page1200q75v7 hs rfl).2) ?_
  refine more1200 (c:=c75v8) (fun hs => (page1200q75v8 hs rfl).2) ?_
  refine more1200 (c:=c75v11) (fun hs => (page1200q75v11 hs rfl).2) ?_
  refine more1200 (c:=c75v13) (fun hs => (page1200q75v13 hs rfl).2) ?_
  refine more1200 (c:=c75v14) (fun hs => (page1200q75v14 hs rfl).2) ?_
  refine more1200 (c:=c76v1) (fun hs => (page1200q76v1 hs rfl).2) ?_
  refine more1200 (c:=c77v0) (fun hs => (page1200q77v0 hs rfl).2) ?_
  refine more1200 (c:=c79v0) (fun hs => (page1200q79v0 hs rfl).2) ?_
  refine more1200 (c:=c80v1) (fun hs => (page1200q80v1 hs rfl).2) ?_
  refine more1200 (c:=c80v3) (fun hs => (page1200q80v3 hs rfl).2) ?_
  refine more1200 (c:=c80v7) (fun hs => (page1200q80v7 hs rfl).2) ?_
  refine more1200 (c:=c80v9) (fun hs => (page1200q80v9 hs rfl).2) ?_
  refine more1200 (c:=c81v1) (fun hs => (page1200q81v1 hs rfl).2) ?_
  refine more1200 (c:=c81v2) (fun hs => (page1200q81v2 hs rfl).2) ?_
  refine more1200 (c:=c83v0) (fun hs => (page1200q83v0 hs rfl).2) ?_
  refine more1200 (c:=c84v1) (fun hs => (page1200q84v1 hs rfl).2) ?_
  refine more1200 (c:=c84v5) (fun hs => (page1200q84v5 hs rfl).2) ?_
  refine more1200 (c:=c85v1) (fun hs => (page1200q85v1 hs rfl).2) ?_
  refine more1200 (c:=c85v2) (fun hs => (page1200q85v2 hs rfl).2) ?_
  refine more1200 (c:=c85v3) (fun hs => (page1200q85v3 hs rfl).2) ?_
  refine more1200 (c:=c85v4) (fun hs => (page1200q85v4 hs rfl).2) ?_
  refine more1200 (c:=c87v1) (fun hs => (page1200q87v1 hs rfl).2) ?_
  refine more1200 (c:=c87v2) (fun hs => (page1200q87v2 hs rfl).2) ?_
  refine more1200 (c:=c88v1) (fun hs => (page1200q88v1 hs rfl).2) ?_
  refine more1200 (c:=c89v0) (fun hs => (page1200q89v0 hs rfl).2) ?_
  refine more1200 (c:=c91v0) (fun hs => (page1200q91v0 hs rfl).2) ?_
  refine more1200 (c:=c92v1) (fun hs => (page1200q92v1 hs rfl).2) ?_
  refine more1200 (c:=c93v1) (fun hs => (page1200q93v1 hs rfl).2) ?_
  refine more1200 (c:=c93v2) (fun hs => (page1200q93v2 hs rfl).2) ?_
  refine more1200 (c:=c95v1) (fun hs => (page1200q95v1 hs rfl).2) ?_
  refine more1200 (c:=c95v2) (fun hs => (page1200q95v2 hs rfl).2) ?_
  refine more1200 (c:=c95v3) (fun hs => (page1200q95v3 hs rfl).2) ?_
  refine more1200 (c:=c95v4) (fun hs => (page1200q95v4 hs rfl).2) ?_
  refine more1200 (c:=c96v1) (fun hs => (page1200q96v1 hs rfl).2) ?_
  refine more1200 (c:=c96v5) (fun hs => (page1200q96v5 hs rfl).2) ?_
  refine more1200 (c:=c97v0) (fun hs => (page1200q97v0 hs rfl).2) ?_
  refine more1200 (c:=c99v1) (fun hs => (page1200q99v1 hs rfl).2) ?_
  refine more1200 (c:=c99v2) (fun hs => (page1200q99v2 hs rfl).2) ?_
  refine more1200 (c:=c100v1) (fun hs => (page1200q100v1 hs rfl).2) ?_
  refine more1200 (c:=c100v3) (fun hs => (page1200q100v3 hs rfl).2) ?_
  refine more1200 (c:=c100v7) (fun hs => (page1200q100v7 hs rfl).2) ?_
  refine more1200 (c:=c100v9) (fun hs => (page1200q100v9 hs rfl).2) ?_
  refine more1200 (c:=c101v0) (fun hs => (page1200q101v0 hs rfl).2) ?_
  refine more1200 (c:=c103v0) (fun hs => (page1200q103v0 hs rfl).2) ?_
  refine more1200 (c:=c104v1) (fun hs => (page1200q104v1 hs rfl).2) ?_
  refine more1200 (c:=c105v1) (fun hs => (page1200q105v1 hs rfl).2) ?_
  refine more1200 (c:=c105v2) (fun hs => (page1200q105v2 hs rfl).2) ?_
  refine more1200 (c:=c105v4) (fun hs => (page1200q105v4 hs rfl).2) ?_
  refine more1200 (c:=c105v7) (fun hs => (page1200q105v7 hs rfl).2) ?_
  refine more1200 (c:=c105v8) (fun hs => (page1200q105v8 hs rfl).2) ?_
  refine more1200 (c:=c105v11) (fun hs => (page1200q105v11 hs rfl).2) ?_
  refine more1200 (c:=c105v13) (fun hs => (page1200q105v13 hs rfl).2) ?_
  refine more1200 (c:=c105v14) (fun hs => (page1200q105v14 hs rfl).2) ?_
  simp

theorem prefix1200 : G018AP.APRange 9437288999 1.74499 :=
  through reached1200 (by decide) (by decide)

theorem checked1200 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 9437288999) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix1200 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked1200
