import Arrival0120

namespace G018Weave
open G018Wheel
noncomputable section

lemma more120 {c : Cfg} {xs : List Cfg}
    (h : Sound c → ToPage 120 c) (ht : ∀ d ∈ xs, Sound d → ToPage 120 d) :
    ∀ d ∈ c::xs, Sound d → ToPage 120 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem reached120 : ∀ c ∈ profiles, ToPage 120 c := by
  suffices H : ∀ c ∈ profiles, Sound c → ToPage 120 c from
    fun c h => H c h (have_cfg h)
  unfold profiles
  refine more120 (c:=c3v1) (fun hs => (page120q3v1 hs rfl).2) ?_
  refine more120 (c:=c3v2) (fun hs => (page120q3v2 hs rfl).2) ?_
  refine more120 (c:=c4v1) (fun hs => (page120q4v1 hs rfl).2) ?_
  refine more120 (c:=c5v1) (fun hs => (page120q5v1 hs rfl).2) ?_
  refine more120 (c:=c5v2) (fun hs => (page120q5v2 hs rfl).2) ?_
  refine more120 (c:=c5v3) (fun hs => (page120q5v3 hs rfl).2) ?_
  refine more120 (c:=c5v4) (fun hs => (page120q5v4 hs rfl).2) ?_
  refine more120 (c:=c7v0) (fun hs => (page120q7v0 hs rfl).2) ?_
  refine more120 (c:=c8v1) (fun hs => (page120q8v1 hs rfl).2) ?_
  refine more120 (c:=c9v1) (fun hs => (page120q9v1 hs rfl).2) ?_
  refine more120 (c:=c9v2) (fun hs => (page120q9v2 hs rfl).2) ?_
  refine more120 (c:=c11v0) (fun hs => (page120q11v0 hs rfl).2) ?_
  refine more120 (c:=c12v1) (fun hs => (page120q12v1 hs rfl).2) ?_
  refine more120 (c:=c12v5) (fun hs => (page120q12v5 hs rfl).2) ?_
  refine more120 (c:=c13v0) (fun hs => (page120q13v0 hs rfl).2) ?_
  refine more120 (c:=c15v1) (fun hs => (page120q15v1 hs rfl).2) ?_
  refine more120 (c:=c15v2) (fun hs => (page120q15v2 hs rfl).2) ?_
  refine more120 (c:=c15v4) (fun hs => (page120q15v4 hs rfl).2) ?_
  refine more120 (c:=c15v7) (fun hs => (page120q15v7 hs rfl).2) ?_
  refine more120 (c:=c15v8) (fun hs => (page120q15v8 hs rfl).2) ?_
  refine more120 (c:=c15v11) (fun hs => (page120q15v11 hs rfl).2) ?_
  refine more120 (c:=c15v13) (fun hs => (page120q15v13 hs rfl).2) ?_
  refine more120 (c:=c15v14) (fun hs => (page120q15v14 hs rfl).2) ?_
  refine more120 (c:=c16v1) (fun hs => (page120q16v1 hs rfl).2) ?_
  refine more120 (c:=c17v0) (fun hs => (page120q17v0 hs rfl).2) ?_
  refine more120 (c:=c19v0) (fun hs => (page120q19v0 hs rfl).2) ?_
  refine more120 (c:=c20v1) (fun hs => (page120q20v1 hs rfl).2) ?_
  refine more120 (c:=c20v3) (fun hs => (page120q20v3 hs rfl).2) ?_
  refine more120 (c:=c20v7) (fun hs => (page120q20v7 hs rfl).2) ?_
  refine more120 (c:=c20v9) (fun hs => (page120q20v9 hs rfl).2) ?_
  refine more120 (c:=c21v1) (fun hs => (page120q21v1 hs rfl).2) ?_
  refine more120 (c:=c21v2) (fun hs => (page120q21v2 hs rfl).2) ?_
  refine more120 (c:=c23v0) (fun hs => (page120q23v0 hs rfl).2) ?_
  refine more120 (c:=c24v1) (fun hs => (page120q24v1 hs rfl).2) ?_
  refine more120 (c:=c24v5) (fun hs => (page120q24v5 hs rfl).2) ?_
  refine more120 (c:=c25v1) (fun hs => (page120q25v1 hs rfl).2) ?_
  refine more120 (c:=c25v2) (fun hs => (page120q25v2 hs rfl).2) ?_
  refine more120 (c:=c25v3) (fun hs => (page120q25v3 hs rfl).2) ?_
  refine more120 (c:=c25v4) (fun hs => (page120q25v4 hs rfl).2) ?_
  refine more120 (c:=c27v1) (fun hs => (page120q27v1 hs rfl).2) ?_
  refine more120 (c:=c27v2) (fun hs => (page120q27v2 hs rfl).2) ?_
  refine more120 (c:=c28v1) (fun hs => (page120q28v1 hs rfl).2) ?_
  refine more120 (c:=c29v0) (fun hs => (page120q29v0 hs rfl).2) ?_
  refine more120 (c:=c31v0) (fun hs => (page120q31v0 hs rfl).2) ?_
  refine more120 (c:=c32v1) (fun hs => (page120q32v1 hs rfl).2) ?_
  refine more120 (c:=c33v1) (fun hs => (page120q33v1 hs rfl).2) ?_
  refine more120 (c:=c33v2) (fun hs => (page120q33v2 hs rfl).2) ?_
  refine more120 (c:=c35v1) (fun hs => (page120q35v1 hs rfl).2) ?_
  refine more120 (c:=c35v2) (fun hs => (page120q35v2 hs rfl).2) ?_
  refine more120 (c:=c35v3) (fun hs => (page120q35v3 hs rfl).2) ?_
  refine more120 (c:=c35v4) (fun hs => (page120q35v4 hs rfl).2) ?_
  refine more120 (c:=c36v1) (fun hs => (page120q36v1 hs rfl).2) ?_
  refine more120 (c:=c36v5) (fun hs => (page120q36v5 hs rfl).2) ?_
  refine more120 (c:=c37v0) (fun hs => (page120q37v0 hs rfl).2) ?_
  refine more120 (c:=c39v1) (fun hs => (page120q39v1 hs rfl).2) ?_
  refine more120 (c:=c39v2) (fun hs => (page120q39v2 hs rfl).2) ?_
  refine more120 (c:=c40v1) (fun hs => (page120q40v1 hs rfl).2) ?_
  refine more120 (c:=c40v3) (fun hs => (page120q40v3 hs rfl).2) ?_
  refine more120 (c:=c40v7) (fun hs => (page120q40v7 hs rfl).2) ?_
  refine more120 (c:=c40v9) (fun hs => (page120q40v9 hs rfl).2) ?_
  refine more120 (c:=c41v0) (fun hs => (page120q41v0 hs rfl).2) ?_
  refine more120 (c:=c43v0) (fun hs => (page120q43v0 hs rfl).2) ?_
  refine more120 (c:=c44v1) (fun hs => (page120q44v1 hs rfl).2) ?_
  refine more120 (c:=c45v1) (fun hs => (page120q45v1 hs rfl).2) ?_
  refine more120 (c:=c45v2) (fun hs => (page120q45v2 hs rfl).2) ?_
  refine more120 (c:=c45v4) (fun hs => (page120q45v4 hs rfl).2) ?_
  refine more120 (c:=c45v7) (fun hs => (page120q45v7 hs rfl).2) ?_
  refine more120 (c:=c45v8) (fun hs => (page120q45v8 hs rfl).2) ?_
  refine more120 (c:=c45v11) (fun hs => (page120q45v11 hs rfl).2) ?_
  refine more120 (c:=c45v13) (fun hs => (page120q45v13 hs rfl).2) ?_
  refine more120 (c:=c45v14) (fun hs => (page120q45v14 hs rfl).2) ?_
  refine more120 (c:=c47v0) (fun hs => (page120q47v0 hs rfl).2) ?_
  refine more120 (c:=c48v1) (fun hs => (page120q48v1 hs rfl).2) ?_
  refine more120 (c:=c48v5) (fun hs => (page120q48v5 hs rfl).2) ?_
  refine more120 (c:=c49v0) (fun hs => (page120q49v0 hs rfl).2) ?_
  refine more120 (c:=c51v1) (fun hs => (page120q51v1 hs rfl).2) ?_
  refine more120 (c:=c51v2) (fun hs => (page120q51v2 hs rfl).2) ?_
  refine more120 (c:=c52v1) (fun hs => (page120q52v1 hs rfl).2) ?_
  refine more120 (c:=c53v0) (fun hs => (page120q53v0 hs rfl).2) ?_
  refine more120 (c:=c55v1) (fun hs => (page120q55v1 hs rfl).2) ?_
  refine more120 (c:=c55v2) (fun hs => (page120q55v2 hs rfl).2) ?_
  refine more120 (c:=c55v3) (fun hs => (page120q55v3 hs rfl).2) ?_
  refine more120 (c:=c55v4) (fun hs => (page120q55v4 hs rfl).2) ?_
  refine more120 (c:=c56v1) (fun hs => (page120q56v1 hs rfl).2) ?_
  refine more120 (c:=c57v1) (fun hs => (page120q57v1 hs rfl).2) ?_
  refine more120 (c:=c57v2) (fun hs => (page120q57v2 hs rfl).2) ?_
  refine more120 (c:=c59v0) (fun hs => (page120q59v0 hs rfl).2) ?_
  refine more120 (c:=c60v1) (fun hs => (page120q60v1 hs rfl).2) ?_
  refine more120 (c:=c60v7) (fun hs => (page120q60v7 hs rfl).2) ?_
  refine more120 (c:=c60v11) (fun hs => (page120q60v11 hs rfl).2) ?_
  refine more120 (c:=c60v13) (fun hs => (page120q60v13 hs rfl).2) ?_
  refine more120 (c:=c60v17) (fun hs => (page120q60v17 hs rfl).2) ?_
  refine more120 (c:=c60v19) (fun hs => (page120q60v19 hs rfl).2) ?_
  refine more120 (c:=c60v23) (fun hs => (page120q60v23 hs rfl).2) ?_
  refine more120 (c:=c60v29) (fun hs => (page120q60v29 hs rfl).2) ?_
  refine more120 (c:=c61v0) (fun hs => (page120q61v0 hs rfl).2) ?_
  refine more120 (c:=c63v1) (fun hs => (page120q63v1 hs rfl).2) ?_
  refine more120 (c:=c63v2) (fun hs => (page120q63v2 hs rfl).2) ?_
  refine more120 (c:=c64v1) (fun hs => (page120q64v1 hs rfl).2) ?_
  refine more120 (c:=c65v1) (fun hs => (page120q65v1 hs rfl).2) ?_
  refine more120 (c:=c65v2) (fun hs => (page120q65v2 hs rfl).2) ?_
  refine more120 (c:=c65v3) (fun hs => (page120q65v3 hs rfl).2) ?_
  refine more120 (c:=c65v4) (fun hs => (page120q65v4 hs rfl).2) ?_
  refine more120 (c:=c67v0) (fun hs => (page120q67v0 hs rfl).2) ?_
  refine more120 (c:=c68v1) (fun hs => (page120q68v1 hs rfl).2) ?_
  refine more120 (c:=c69v1) (fun hs => (page120q69v1 hs rfl).2) ?_
  refine more120 (c:=c69v2) (fun hs => (page120q69v2 hs rfl).2) ?_
  refine more120 (c:=c71v0) (fun hs => (page120q71v0 hs rfl).2) ?_
  refine more120 (c:=c72v1) (fun hs => (page120q72v1 hs rfl).2) ?_
  refine more120 (c:=c72v5) (fun hs => (page120q72v5 hs rfl).2) ?_
  refine more120 (c:=c73v0) (fun hs => (page120q73v0 hs rfl).2) ?_
  refine more120 (c:=c75v1) (fun hs => (page120q75v1 hs rfl).2) ?_
  refine more120 (c:=c75v2) (fun hs => (page120q75v2 hs rfl).2) ?_
  refine more120 (c:=c75v4) (fun hs => (page120q75v4 hs rfl).2) ?_
  refine more120 (c:=c75v7) (fun hs => (page120q75v7 hs rfl).2) ?_
  refine more120 (c:=c75v8) (fun hs => (page120q75v8 hs rfl).2) ?_
  refine more120 (c:=c75v11) (fun hs => (page120q75v11 hs rfl).2) ?_
  refine more120 (c:=c75v13) (fun hs => (page120q75v13 hs rfl).2) ?_
  refine more120 (c:=c75v14) (fun hs => (page120q75v14 hs rfl).2) ?_
  refine more120 (c:=c76v1) (fun hs => (page120q76v1 hs rfl).2) ?_
  refine more120 (c:=c77v0) (fun hs => (page120q77v0 hs rfl).2) ?_
  refine more120 (c:=c79v0) (fun hs => (page120q79v0 hs rfl).2) ?_
  refine more120 (c:=c80v1) (fun hs => (page120q80v1 hs rfl).2) ?_
  refine more120 (c:=c80v3) (fun hs => (page120q80v3 hs rfl).2) ?_
  refine more120 (c:=c80v7) (fun hs => (page120q80v7 hs rfl).2) ?_
  refine more120 (c:=c80v9) (fun hs => (page120q80v9 hs rfl).2) ?_
  refine more120 (c:=c81v1) (fun hs => (page120q81v1 hs rfl).2) ?_
  refine more120 (c:=c81v2) (fun hs => (page120q81v2 hs rfl).2) ?_
  refine more120 (c:=c83v0) (fun hs => (page120q83v0 hs rfl).2) ?_
  refine more120 (c:=c84v1) (fun hs => (page120q84v1 hs rfl).2) ?_
  refine more120 (c:=c84v5) (fun hs => (page120q84v5 hs rfl).2) ?_
  refine more120 (c:=c85v1) (fun hs => (page120q85v1 hs rfl).2) ?_
  refine more120 (c:=c85v2) (fun hs => (page120q85v2 hs rfl).2) ?_
  refine more120 (c:=c85v3) (fun hs => (page120q85v3 hs rfl).2) ?_
  refine more120 (c:=c85v4) (fun hs => (page120q85v4 hs rfl).2) ?_
  refine more120 (c:=c87v1) (fun hs => (page120q87v1 hs rfl).2) ?_
  refine more120 (c:=c87v2) (fun hs => (page120q87v2 hs rfl).2) ?_
  refine more120 (c:=c88v1) (fun hs => (page120q88v1 hs rfl).2) ?_
  refine more120 (c:=c89v0) (fun hs => (page120q89v0 hs rfl).2) ?_
  refine more120 (c:=c91v0) (fun hs => (page120q91v0 hs rfl).2) ?_
  refine more120 (c:=c92v1) (fun hs => (page120q92v1 hs rfl).2) ?_
  refine more120 (c:=c93v1) (fun hs => (page120q93v1 hs rfl).2) ?_
  refine more120 (c:=c93v2) (fun hs => (page120q93v2 hs rfl).2) ?_
  refine more120 (c:=c95v1) (fun hs => (page120q95v1 hs rfl).2) ?_
  refine more120 (c:=c95v2) (fun hs => (page120q95v2 hs rfl).2) ?_
  refine more120 (c:=c95v3) (fun hs => (page120q95v3 hs rfl).2) ?_
  refine more120 (c:=c95v4) (fun hs => (page120q95v4 hs rfl).2) ?_
  refine more120 (c:=c96v1) (fun hs => (page120q96v1 hs rfl).2) ?_
  refine more120 (c:=c96v5) (fun hs => (page120q96v5 hs rfl).2) ?_
  refine more120 (c:=c97v0) (fun hs => (page120q97v0 hs rfl).2) ?_
  refine more120 (c:=c99v1) (fun hs => (page120q99v1 hs rfl).2) ?_
  refine more120 (c:=c99v2) (fun hs => (page120q99v2 hs rfl).2) ?_
  refine more120 (c:=c100v1) (fun hs => (page120q100v1 hs rfl).2) ?_
  refine more120 (c:=c100v3) (fun hs => (page120q100v3 hs rfl).2) ?_
  refine more120 (c:=c100v7) (fun hs => (page120q100v7 hs rfl).2) ?_
  refine more120 (c:=c100v9) (fun hs => (page120q100v9 hs rfl).2) ?_
  refine more120 (c:=c101v0) (fun hs => (page120q101v0 hs rfl).2) ?_
  refine more120 (c:=c103v0) (fun hs => (page120q103v0 hs rfl).2) ?_
  refine more120 (c:=c104v1) (fun hs => (page120q104v1 hs rfl).2) ?_
  refine more120 (c:=c105v1) (fun hs => (page120q105v1 hs rfl).2) ?_
  refine more120 (c:=c105v2) (fun hs => (page120q105v2 hs rfl).2) ?_
  refine more120 (c:=c105v4) (fun hs => (page120q105v4 hs rfl).2) ?_
  refine more120 (c:=c105v7) (fun hs => (page120q105v7 hs rfl).2) ?_
  refine more120 (c:=c105v8) (fun hs => (page120q105v8 hs rfl).2) ?_
  refine more120 (c:=c105v11) (fun hs => (page120q105v11 hs rfl).2) ?_
  refine more120 (c:=c105v13) (fun hs => (page120q105v13 hs rfl).2) ?_
  refine more120 (c:=c105v14) (fun hs => (page120q105v14 hs rfl).2) ?_
  simp

theorem prefix120 : G018AP.APRange 943823399 1.74499 :=
  through reached120 (by decide) (by decide)

theorem checked120 (q a : Nat) (x : ℝ) (h₁ : 3 ≤ q) (h₂ : q ≤ 105) (ha : a.Coprime q)
    (hx : 1 ≤ x) (hy : x ≤ 943823399) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
      if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) -
      x/q.totient| ≤ 1.74499 * Real.sqrt x :=
  prefix120 q a h₁ h₂ ha x hx (by exact_mod_cast hy)

end
end G018Weave
#print axioms G018Weave.checked120
