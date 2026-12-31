import TraceExamples

/-!
The length-74 boundary is more restrictive for a halt that is
actually reached. The additional 14-state witness agrees for 73
steps, then halts. The 15-state witness halts at time 255.
Independent formalization with OpenAI GPT-6 via Codex.
-/
namespace TraceProof
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
variable {n k i j : ℕ} {b : Bool}

lemma checked_halt [NeZero k] (M : Table k) (t : ℕ)
    (h : ((run M t).isSome && (instruction M t).isNone) = true) :
    haltAt M t := by
  cases he : run M t with
  | none => simp [he] at h
  | some u =>
    refine ⟨u,he,?_⟩
    cases h' : M u.1 (u.2 0) with
    | none => simp [step,h']
    | some a => simp [instruction,he,h'] at h

theorem halt13 : haltAt witness13 63 := checked_halt _ _ (by decide +kernel)
theorem halt15 : haltAt witness15 255 := checked_halt _ _ (by decide +kernel)

def Safe (t : Tape) := ∀ i : ℤ, -2 ≤ i → t i = decide (i=0)

lemma far (t : ℕ) (i : ℤ) (hi : (t:ℤ) < i) : target t i = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [target,advance]
    cases rt t <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      split <;> first | omega | apply ih;omega

lemma safe_at74 : Safe (target 74) := by
  have hb : (List.range 77).all (fun u =>
      (target 74 ((u:ℤ)-2) == decide ((u:ℤ)-2=0))) = true := by decide +kernel
  intro i hi
  by_cases ha : 74 < i
  · rw [far 74 i (by omega)];simp [show i≠0 by omega]
  have ht := eq_of_beq (List.all_eq_true.mp hb (i+2).toNat (List.mem_range.mpr (by omega)))
  rw [show ((i+2).toNat:ℤ)-2=i by omega] at ht
  exact ht

lemma makeLaw {M : Table k} {q : ℕ → Fin k} (h : trace M q n)
    (x : Fin k) (hx : M x b = none) : ∃ m : Law n k b, ∀ i ≤ n, m.q i = q i := by
  let Q := fun i => if i=n+1 then x else q i
  have ht : trace M Q n := by
    intro i hi
    simpa only [Q,show i≠n+1 by omega,show i+1≠n+1 by omega,↓reduceIte] using h i hi
  have hbad (i) (hi : i < n) (he : rd i=b) : Q i ≠ x := by
    intro hh
    have hm := ht i hi
    rw [hh,he,hx] at hm
    contradiction
  refine ⟨⟨Q,?_,?_⟩,?_⟩
  · intro i j hs he
    simp [same] at hs
    have hm := ht i hs.1.1
    rw [he,hs.2,ht j hs.1.2] at hm
    exact congrArg (fun a => a.2.2) (Option.some.inj hm.symm)
  · intro i j hs
    unfold apart at hs
    split at hs
    · rename_i hi
      simp at hs
      rw [hi,show Q (n+1)=x by simp [Q]]
      exact (hbad j hs.1 hs.2).symm
    split at hs
    · rename_i hj
      simp at hs
      rw [hj,show Q (n+1)=x by simp [Q]]
      exact hbad i hs.1 hs.2
    exact incompatible ht 6 i j hs
  intro i hi
  change Q i = q i
  simp [Q,show i≠n+1 by omega]

lemma motion {M : Table 14} {q : ℕ → Fin 14} {t : Tape}
    (h : trace M q 74) (hi : i < 74) (he : run M n = some (q i,t))
    (hr : t 0 = rd i) :
    run M (n+1) = some (q (i+1),advance t (wr i) (rt i)) := by
  simp [run,he,step,hr,h i hi]

lemma advance_seven {M : Table 14} {q : ℕ → Fin 14} {t : Tape}
    (h : trace M q 74) (hq : q 13 = q 20) (hi : Safe t)
    (he : run M n = some (q 13,t)) :
    ∃ u : Tape, Safe u ∧ run M (n+7) = some (q 13,u) := by
  have ha : t 0 = true := hi 0 (by decide)
  have hb : t 1 = false := hi 1 (by decide)
  have hc : t (-1) = false := hi (-1) (by decide)
  have hd : t (-2) = false := hi (-2) (by decide)
  have h₀ := motion h (by decide : 13 < 74) he ha
  have h₁ := motion h (by decide : 14 < 74) h₀ hb
  have h₂ := motion h (by decide : 15 < 74) h₁ rfl
  have h₃ := motion h (by decide : 16 < 74) h₂ hc
  have h₄ := motion h (by decide : 17 < 74) h₃ hd
  have h₅ := motion h (by decide : 18 < 74) h₄ rfl
  have h₆ := motion h (by decide : 19 < 74) h₅ rfl
  let f := fun r : Tape => advance r false true
  let l := fun r : Tape => advance r false false
  let u := f (f (f (l (l (advance (f t) true false)))))
  change run M (n+7) = some (q 20,u) at h₆
  rw [← hq] at h₆
  refine ⟨u,?_,h₆⟩
  intro i he'
  simp only [u,f,l,advance,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> first | omega | (rw [show i=0 by omega];rfl) | (simp [show i≠0 by omega])
  rw [hi _ (by omega)]
  simp only [decide_eq_false_iff_not]
  omega

lemma no_return {M : Table 14} (hs : haltAt M n) :
    ∀ j > n, run M j = none := by
  obtain ⟨c,hc,he⟩ := hs
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => rw [run,hc];exact he
  | succ i _ ih => simp [run,ih]

theorem drift {M : Table 14} (he : Follows M 74) (hq : state M 13 = state M 20)
    (hs : state M 13 = state M 74) (t : ℕ) : ¬haltAt M t := by
  have h (i : ℕ) : ∃ u, Safe u ∧ run M (74+7*i) = some (state M 13,u) := by
    induction i with
    | zero =>
      refine ⟨target 74,safe_at74,?_⟩
      rw [hs]
      exact known_config M he (le_refl 74)
    | succ i ih =>
      obtain ⟨u,hu,hh⟩ := ih
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact advance_seven (get_trace M he (inputs (by decide))) hq hu hh
  intro ht
  obtain ⟨u,_,hu⟩ := h t
  rw [no_return ht _ (by omega)] at hu
  contradiction

end TraceProof

#print axioms TraceProof.halt13
#print axioms TraceProof.halt15
#print axioms TraceProof.drift

namespace TraceProof

def reaches14 : Table 14 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 2) else some (true, false, 12)
  | 1 => if b then some (false, true, 9) else some (false, false, 8)
  | 2 => if b then some (false, false, 2) else some (false, false, 10)
  | 3 => if b then some (true, true, 3) else some (false, false, 0)
  | 4 => if b then some (true, true, 6) else some (false, true, 13)
  | 5 => if b then some (true, false, 7) else some (false, true, 1)
  | 6 => if b then some (true, true, 4) else some (false, true, 5)
  | 7 => if b then some (true, false, 9) else some (false, true, 3)
  | 8 => if b then some (false, true, 6) else some (false, true, 6)
  | 9 => if b then some (true, true, 9) else some (true, false, 11)
  | 10 => if b then some (true, false, 10) else some (true, false, 8)
  | 11 => if b then some (false, false, 3) else some (false, false, 1)
  | 12 => if b then some (true, false, 0) else some (true, true, 12)
  | _ => if b then some (false, true, 7) else none

def reaches14Path : ℕ → Fin 14 := listed
  986837859165173105995721677750054850763475781609772768554555097992929712401531799009744482046135961970169360768

theorem reaches14Run :
    Follows reaches14 73 ∧ run reaches14 73 = some (reaches14Path 73,target 73) := by
  apply follows_of_trace _ (q:=reaches14Path) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

theorem halt14 : haltAt reaches14 73 := checked_halt _ _ (by decide +kernel)
end TraceProof
#print axioms TraceProof.reaches14Run
#print axioms TraceProof.halt14
