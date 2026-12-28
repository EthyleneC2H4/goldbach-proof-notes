import Arrival0240

namespace G018Weave
open G018Wheel
noncomputable section

lemma more240 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 240 c) (ht : ∀ d ∈ xs, Sound d → ToPage 240 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 240 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached240 : ∀ c ∈ profiles, ToPage 240 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 240 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more240 (c:=c3v1) (fun hs => (page240q3v1 hs rfl).2) ?_
  refine more240 (c:=c3v2) (fun hs => (page240q3v2 hs rfl).2) ?_
  refine more240 (c:=c4v1) (fun hs => (page240q4v1 hs rfl).2) ?_
  refine more240 (c:=c5v1) (fun hs => (page240q5v1 hs rfl).2) ?_
  refine more240 (c:=c5v2) (fun hs => (page240q5v2 hs rfl).2) ?_
  refine more240 (c:=c5v3) (fun hs => (page240q5v3 hs rfl).2) ?_
  refine more240 (c:=c5v4) (fun hs => (page240q5v4 hs rfl).2) ?_
  refine more240 (c:=c7v0) (fun hs => (page240q7v0 hs rfl).2) ?_
  refine more240 (c:=c8v1) (fun hs => (page240q8v1 hs rfl).2) ?_
  refine more240 (c:=c9v1) (fun hs => (page240q9v1 hs rfl).2) ?_
  refine more240 (c:=c9v2) (fun hs => (page240q9v2 hs rfl).2) ?_
  refine more240 (c:=c11v0) (fun hs => (page240q11v0 hs rfl).2) ?_
  refine more240 (c:=c12v1) (fun hs => (page240q12v1 hs rfl).2) ?_
  refine more240 (c:=c12v5) (fun hs => (page240q12v5 hs rfl).2) ?_
  refine more240 (c:=c13v0) (fun hs => (page240q13v0 hs rfl).2) ?_
  refine more240 (c:=c15v1) (fun hs => (page240q15v1 hs rfl).2) ?_
  refine more240 (c:=c15v2) (fun hs => (page240q15v2 hs rfl).2) ?_
  refine more240 (c:=c15v4) (fun hs => (page240q15v4 hs rfl).2) ?_
  refine more240 (c:=c15v7) (fun hs => (page240q15v7 hs rfl).2) ?_
  refine more240 (c:=c15v8) (fun hs => (page240q15v8 hs rfl).2) ?_
  refine more240 (c:=c15v11) (fun hs => (page240q15v11 hs rfl).2) ?_
  refine more240 (c:=c15v13) (fun hs => (page240q15v13 hs rfl).2) ?_
  refine more240 (c:=c15v14) (fun hs => (page240q15v14 hs rfl).2) ?_
  refine more240 (c:=c16v1) (fun hs => (page240q16v1 hs rfl).2) ?_
  refine more240 (c:=c17v0) (fun hs => (page240q17v0 hs rfl).2) ?_
  refine more240 (c:=c19v0) (fun hs => (page240q19v0 hs rfl).2) ?_
  refine more240 (c:=c20v1) (fun hs => (page240q20v1 hs rfl).2) ?_
  refine more240 (c:=c20v3) (fun hs => (page240q20v3 hs rfl).2) ?_
  refine more240 (c:=c20v7) (fun hs => (page240q20v7 hs rfl).2) ?_
  refine more240 (c:=c20v9) (fun hs => (page240q20v9 hs rfl).2) ?_
  refine more240 (c:=c21v1) (fun hs => (page240q21v1 hs rfl).2) ?_
  refine more240 (c:=c21v2) (fun hs => (page240q21v2 hs rfl).2) ?_
  refine more240 (c:=c23v0) (fun hs => (page240q23v0 hs rfl).2) ?_
  refine more240 (c:=c24v1) (fun hs => (page240q24v1 hs rfl).2) ?_
  refine more240 (c:=c24v5) (fun hs => (page240q24v5 hs rfl).2) ?_
  refine more240 (c:=c25v1) (fun hs => (page240q25v1 hs rfl).2) ?_
  refine more240 (c:=c25v2) (fun hs => (page240q25v2 hs rfl).2) ?_
  refine more240 (c:=c25v3) (fun hs => (page240q25v3 hs rfl).2) ?_
  refine more240 (c:=c25v4) (fun hs => (page240q25v4 hs rfl).2) ?_
  refine more240 (c:=c27v1) (fun hs => (page240q27v1 hs rfl).2) ?_
  refine more240 (c:=c27v2) (fun hs => (page240q27v2 hs rfl).2) ?_
  refine more240 (c:=c28v1) (fun hs => (page240q28v1 hs rfl).2) ?_
  refine more240 (c:=c29v0) (fun hs => (page240q29v0 hs rfl).2) ?_
  refine more240 (c:=c31v0) (fun hs => (page240q31v0 hs rfl).2) ?_
  refine more240 (c:=c32v1) (fun hs => (page240q32v1 hs rfl).2) ?_
  refine more240 (c:=c33v1) (fun hs => (page240q33v1 hs rfl).2) ?_
  refine more240 (c:=c33v2) (fun hs => (page240q33v2 hs rfl).2) ?_
  refine more240 (c:=c35v1) (fun hs => (page240q35v1 hs rfl).2) ?_
  refine more240 (c:=c35v2) (fun hs => (page240q35v2 hs rfl).2) ?_
  refine more240 (c:=c35v3) (fun hs => (page240q35v3 hs rfl).2) ?_
  refine more240 (c:=c35v4) (fun hs => (page240q35v4 hs rfl).2) ?_
  refine more240 (c:=c36v1) (fun hs => (page240q36v1 hs rfl).2) ?_
  refine more240 (c:=c36v5) (fun hs => (page240q36v5 hs rfl).2) ?_
  refine more240 (c:=c37v0) (fun hs => (page240q37v0 hs rfl).2) ?_
  refine more240 (c:=c39v1) (fun hs => (page240q39v1 hs rfl).2) ?_
  refine more240 (c:=c39v2) (fun hs => (page240q39v2 hs rfl).2) ?_
  refine more240 (c:=c40v1) (fun hs => (page240q40v1 hs rfl).2) ?_
  refine more240 (c:=c40v3) (fun hs => (page240q40v3 hs rfl).2) ?_
  refine more240 (c:=c40v7) (fun hs => (page240q40v7 hs rfl).2) ?_
  refine more240 (c:=c40v9) (fun hs => (page240q40v9 hs rfl).2) ?_
  refine more240 (c:=c41v0) (fun hs => (page240q41v0 hs rfl).2) ?_
  refine more240 (c:=c43v0) (fun hs => (page240q43v0 hs rfl).2) ?_
  refine more240 (c:=c44v1) (fun hs => (page240q44v1 hs rfl).2) ?_
  refine more240 (c:=c45v1) (fun hs => (page240q45v1 hs rfl).2) ?_
  refine more240 (c:=c45v2) (fun hs => (page240q45v2 hs rfl).2) ?_
  refine more240 (c:=c45v4) (fun hs => (page240q45v4 hs rfl).2) ?_
  refine more240 (c:=c45v7) (fun hs => (page240q45v7 hs rfl).2) ?_
  refine more240 (c:=c45v8) (fun hs => (page240q45v8 hs rfl).2) ?_
  refine more240 (c:=c45v11) (fun hs => (page240q45v11 hs rfl).2) ?_
  refine more240 (c:=c45v13) (fun hs => (page240q45v13 hs rfl).2) ?_
  refine more240 (c:=c45v14) (fun hs => (page240q45v14 hs rfl).2) ?_
  refine more240 (c:=c47v0) (fun hs => (page240q47v0 hs rfl).2) ?_
  refine more240 (c:=c48v1) (fun hs => (page240q48v1 hs rfl).2) ?_
  refine more240 (c:=c48v5) (fun hs => (page240q48v5 hs rfl).2) ?_
  refine more240 (c:=c49v0) (fun hs => (page240q49v0 hs rfl).2) ?_
  refine more240 (c:=c51v1) (fun hs => (page240q51v1 hs rfl).2) ?_
  refine more240 (c:=c51v2) (fun hs => (page240q51v2 hs rfl).2) ?_
  refine more240 (c:=c52v1) (fun hs => (page240q52v1 hs rfl).2) ?_
  refine more240 (c:=c53v0) (fun hs => (page240q53v0 hs rfl).2) ?_
  refine more240 (c:=c55v1) (fun hs => (page240q55v1 hs rfl).2) ?_
  refine more240 (c:=c55v2) (fun hs => (page240q55v2 hs rfl).2) ?_
  refine more240 (c:=c55v3) (fun hs => (page240q55v3 hs rfl).2) ?_
  refine more240 (c:=c55v4) (fun hs => (page240q55v4 hs rfl).2) ?_
  refine more240 (c:=c56v1) (fun hs => (page240q56v1 hs rfl).2) ?_
  refine more240 (c:=c57v1) (fun hs => (page240q57v1 hs rfl).2) ?_
  refine more240 (c:=c57v2) (fun hs => (page240q57v2 hs rfl).2) ?_
  refine more240 (c:=c59v0) (fun hs => (page240q59v0 hs rfl).2) ?_
  refine more240 (c:=c60v1) (fun hs => (page240q60v1 hs rfl).2) ?_
  refine more240 (c:=c60v7) (fun hs => (page240q60v7 hs rfl).2) ?_
  refine more240 (c:=c60v11) (fun hs => (page240q60v11 hs rfl).2) ?_
  refine more240 (c:=c60v13) (fun hs => (page240q60v13 hs rfl).2) ?_
  refine more240 (c:=c60v17) (fun hs => (page240q60v17 hs rfl).2) ?_
  refine more240 (c:=c60v19) (fun hs => (page240q60v19 hs rfl).2) ?_
  refine more240 (c:=c60v23) (fun hs => (page240q60v23 hs rfl).2) ?_
  refine more240 (c:=c60v29) (fun hs => (page240q60v29 hs rfl).2) ?_
  refine more240 (c:=c61v0) (fun hs => (page240q61v0 hs rfl).2) ?_
  refine more240 (c:=c63v1) (fun hs => (page240q63v1 hs rfl).2) ?_
  refine more240 (c:=c63v2) (fun hs => (page240q63v2 hs rfl).2) ?_
  refine more240 (c:=c64v1) (fun hs => (page240q64v1 hs rfl).2) ?_
  refine more240 (c:=c65v1) (fun hs => (page240q65v1 hs rfl).2) ?_
  refine more240 (c:=c65v2) (fun hs => (page240q65v2 hs rfl).2) ?_
  refine more240 (c:=c65v3) (fun hs => (page240q65v3 hs rfl).2) ?_
  refine more240 (c:=c65v4) (fun hs => (page240q65v4 hs rfl).2) ?_
  refine more240 (c:=c67v0) (fun hs => (page240q67v0 hs rfl).2) ?_
  refine more240 (c:=c68v1) (fun hs => (page240q68v1 hs rfl).2) ?_
  refine more240 (c:=c69v1) (fun hs => (page240q69v1 hs rfl).2) ?_
  refine more240 (c:=c69v2) (fun hs => (page240q69v2 hs rfl).2) ?_
  refine more240 (c:=c71v0) (fun hs => (page240q71v0 hs rfl).2) ?_
  refine more240 (c:=c72v1) (fun hs => (page240q72v1 hs rfl).2) ?_
  refine more240 (c:=c72v5) (fun hs => (page240q72v5 hs rfl).2) ?_
  refine more240 (c:=c73v0) (fun hs => (page240q73v0 hs rfl).2) ?_
  refine more240 (c:=c75v1) (fun hs => (page240q75v1 hs rfl).2) ?_
  refine more240 (c:=c75v2) (fun hs => (page240q75v2 hs rfl).2) ?_
  refine more240 (c:=c75v4) (fun hs => (page240q75v4 hs rfl).2) ?_
  refine more240 (c:=c75v7) (fun hs => (page240q75v7 hs rfl).2) ?_
  refine more240 (c:=c75v8) (fun hs => (page240q75v8 hs rfl).2) ?_
  refine more240 (c:=c75v11) (fun hs => (page240q75v11 hs rfl).2) ?_
  refine more240 (c:=c75v13) (fun hs => (page240q75v13 hs rfl).2) ?_
  refine more240 (c:=c75v14) (fun hs => (page240q75v14 hs rfl).2) ?_
  refine more240 (c:=c76v1) (fun hs => (page240q76v1 hs rfl).2) ?_
  refine more240 (c:=c77v0) (fun hs => (page240q77v0 hs rfl).2) ?_
  refine more240 (c:=c79v0) (fun hs => (page240q79v0 hs rfl).2) ?_
  refine more240 (c:=c80v1) (fun hs => (page240q80v1 hs rfl).2) ?_
  refine more240 (c:=c80v3) (fun hs => (page240q80v3 hs rfl).2) ?_
  refine more240 (c:=c80v7) (fun hs => (page240q80v7 hs rfl).2) ?_
  refine more240 (c:=c80v9) (fun hs => (page240q80v9 hs rfl).2) ?_
  refine more240 (c:=c81v1) (fun hs => (page240q81v1 hs rfl).2) ?_
  refine more240 (c:=c81v2) (fun hs => (page240q81v2 hs rfl).2) ?_
  refine more240 (c:=c83v0) (fun hs => (page240q83v0 hs rfl).2) ?_
  refine more240 (c:=c84v1) (fun hs => (page240q84v1 hs rfl).2) ?_
  refine more240 (c:=c84v5) (fun hs => (page240q84v5 hs rfl).2) ?_
  refine more240 (c:=c85v1) (fun hs => (page240q85v1 hs rfl).2) ?_
  refine more240 (c:=c85v2) (fun hs => (page240q85v2 hs rfl).2) ?_
  refine more240 (c:=c85v3) (fun hs => (page240q85v3 hs rfl).2) ?_
  refine more240 (c:=c85v4) (fun hs => (page240q85v4 hs rfl).2) ?_
  refine more240 (c:=c87v1) (fun hs => (page240q87v1 hs rfl).2) ?_
  refine more240 (c:=c87v2) (fun hs => (page240q87v2 hs rfl).2) ?_
  refine more240 (c:=c88v1) (fun hs => (page240q88v1 hs rfl).2) ?_
  refine more240 (c:=c89v0) (fun hs => (page240q89v0 hs rfl).2) ?_
  refine more240 (c:=c91v0) (fun hs => (page240q91v0 hs rfl).2) ?_
  refine more240 (c:=c92v1) (fun hs => (page240q92v1 hs rfl).2) ?_
  refine more240 (c:=c93v1) (fun hs => (page240q93v1 hs rfl).2) ?_
  refine more240 (c:=c93v2) (fun hs => (page240q93v2 hs rfl).2) ?_
  refine more240 (c:=c95v1) (fun hs => (page240q95v1 hs rfl).2) ?_
  refine more240 (c:=c95v2) (fun hs => (page240q95v2 hs rfl).2) ?_
  refine more240 (c:=c95v3) (fun hs => (page240q95v3 hs rfl).2) ?_
  refine more240 (c:=c95v4) (fun hs => (page240q95v4 hs rfl).2) ?_
  refine more240 (c:=c96v1) (fun hs => (page240q96v1 hs rfl).2) ?_
  refine more240 (c:=c96v5) (fun hs => (page240q96v5 hs rfl).2) ?_
  refine more240 (c:=c97v0) (fun hs => (page240q97v0 hs rfl).2) ?_
  refine more240 (c:=c99v1) (fun hs => (page240q99v1 hs rfl).2) ?_
  refine more240 (c:=c99v2) (fun hs => (page240q99v2 hs rfl).2) ?_
  refine more240 (c:=c100v1) (fun hs => (page240q100v1 hs rfl).2) ?_
  refine more240 (c:=c100v3) (fun hs => (page240q100v3 hs rfl).2) ?_
  refine more240 (c:=c100v7) (fun hs => (page240q100v7 hs rfl).2) ?_
  refine more240 (c:=c100v9) (fun hs => (page240q100v9 hs rfl).2) ?_
  refine more240 (c:=c101v0) (fun hs => (page240q101v0 hs rfl).2) ?_
  refine more240 (c:=c103v0) (fun hs => (page240q103v0 hs rfl).2) ?_
  refine more240 (c:=c104v1) (fun hs => (page240q104v1 hs rfl).2) ?_
  refine more240 (c:=c105v1) (fun hs => (page240q105v1 hs rfl).2) ?_
  refine more240 (c:=c105v2) (fun hs => (page240q105v2 hs rfl).2) ?_
  refine more240 (c:=c105v4) (fun hs => (page240q105v4 hs rfl).2) ?_
  refine more240 (c:=c105v7) (fun hs => (page240q105v7 hs rfl).2) ?_
  refine more240 (c:=c105v8) (fun hs => (page240q105v8 hs rfl).2) ?_
  refine more240 (c:=c105v11) (fun hs => (page240q105v11 hs rfl).2) ?_
  refine more240 (c:=c105v13) (fun hs => (page240q105v13 hs rfl).2) ?_
  refine more240 (c:=c105v14) (fun hs => (page240q105v14 hs rfl).2) ?_
  simp

theorem prefix240 : G018AP.APRange 1887541799 1.74499 :=
  through reached240 (by decide) (by decide)

theorem checked240 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 1887541799) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix240 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked240
