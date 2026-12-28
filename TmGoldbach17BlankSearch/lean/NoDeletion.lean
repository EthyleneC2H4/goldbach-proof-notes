import Cycle17

/-!
A necessary condition for a halting controller. All 34 transitions of
the periodic search are exercised on a short prefix of the blank run.
Consequently no nonempty set of deletions alone can meet the time bound.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Sweep
namespace Loop
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def readCell (x : Snapshot) : Fin 17 × Bool := (x.1,x.2.2.headD false)

theorem cover (q : Fin 17) (b : Bool) :
    ∃ i ≤ 1024, (sim i).map readCell = some (q,b) := by
  fin_cases q <;> cases b
  · exact ⟨0,by decide,by decide +kernel⟩
  · exact ⟨26,by decide,by decide +kernel⟩
  · exact ⟨21,by decide,by decide +kernel⟩
  · exact ⟨77,by decide,by decide +kernel⟩
  · exact ⟨20,by decide,by decide +kernel⟩
  · exact ⟨18,by decide,by decide +kernel⟩
  · exact ⟨2,by decide,by decide +kernel⟩
  · exact ⟨1024,by decide,by decide +kernel⟩
  · exact ⟨75,by decide,by decide +kernel⟩
  · exact ⟨159,by decide,by decide +kernel⟩
  · exact ⟨60,by decide,by decide +kernel⟩
  · exact ⟨23,by decide,by decide +kernel⟩
  · exact ⟨81,by decide,by decide +kernel⟩
  · exact ⟨24,by decide,by decide +kernel⟩
  · exact ⟨25,by decide,by decide +kernel⟩
  · exact ⟨72,by decide,by decide +kernel⟩
  · exact ⟨8,by decide,by decide +kernel⟩
  · exact ⟨10,by decide,by decide +kernel⟩
  · exact ⟨1,by decide,by decide +kernel⟩
  · exact ⟨66,by decide,by decide +kernel⟩
  · exact ⟨74,by decide,by decide +kernel⟩
  · exact ⟨73,by decide,by decide +kernel⟩
  · exact ⟨22,by decide,by decide +kernel⟩
  · exact ⟨76,by decide,by decide +kernel⟩
  · exact ⟨67,by decide,by decide +kernel⟩
  · exact ⟨147,by decide,by decide +kernel⟩
  · exact ⟨3,by decide,by decide +kernel⟩
  · exact ⟨30,by decide,by decide +kernel⟩
  · exact ⟨7,by decide,by decide +kernel⟩
  · exact ⟨6,by decide,by decide +kernel⟩
  · exact ⟨5,by decide,by decide +kernel⟩
  · exact ⟨4,by decide,by decide +kernel⟩
  · exact ⟨11,by decide,by decide +kernel⟩
  · exact ⟨17,by decide,by decide +kernel⟩

def divided (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 2052) && (List.range 44).all
    (fun i => decide (n = i+2 ∨ n % (i+2) ≠ 0))

lemma divided_ok {n : ℕ} (h : divided n = true) : n.Prime := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hu⟩ := of_decide_eq_true h₁
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl,?_⟩
  intro d hd he hh
  have hr : d*d ≤ n := (Nat.mul_self_le_mul_self he).trans (Nat.sqrt_le _)
  have hd' : d ≤ 45 := by nlinarith
  have hk := List.all_eq_true.mp h₂ (d-2) (List.mem_range.mpr (by omega))
  have hz := of_decide_eq_true hk
  rw [show d-2+2=d by omega] at hz
  rcases hz with hz|hz
  · nlinarith
  exact hz (Nat.dvd_iff_mod_eq_zero.mp hh)

def smallGold (n : ℕ) :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].any
    (fun p : ℕ => decide (p ≤ n) && divided p && divided (n-p))

lemma small_ok (n : ℕ) (h : smallGold n = true) : gold n := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  obtain ⟨hr,hq⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨ht,hp'⟩ := Bool.and_eq_true_iff.mp hr
  have := of_decide_eq_true ht
  exact ⟨p,n-p,divided_ok hp',divided_ok hq,by omega⟩

theorem first_1025 :
    (List.range 1025).all (fun i => smallGold (2*i+4)) = true := by decide +kernel

lemma no_bad_2052 {n : ℕ} (h : n ≤ 2052) : ¬bad n := by
  intro hn
  obtain ⟨i,rfl,hg⟩ := bad_index hn
  exact hg (small_ok _ (List.all_eq_true.mp first_1025 i (List.mem_range.mpr (by omega))))

variable {m : Machine 17}

def eraseOnly (m : Machine 17) :=
  ∀ q b, action m q b = none ∨ action m q b = action drum q b

def meetsTime (m : Machine 17) :=
  ∀ t : ℕ, stopAt m (blank 0) t → ∃ n, bad n ∧ n ≤ 2*t+4

lemma visible {t : ℕ} {x : Snapshot} (h : sim t = some x) :
    view t = some (expand x) := sim_sound h

lemma forward {t : ℕ} (hm : eraseOnly m) (ht : meetsTime m) (hi : t ≤ 1024) :
    travel m (blank 0) t = view t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [travel_succ,ih (by omega)]
    change (view t).bind (step m) = (view t).bind (step drum)
    cases h : view t with
    | none => rfl
    | some x =>
      rcases hm x.1 (x.2 0) with hu|hu
      · have hhalt : step m x = none := by
          change (action m x.1 (x.2 0)).map _ = none
          rw [hu];rfl
        obtain ⟨n,hn,hn'⟩ := ht t ⟨x,(ih (by omega)).trans h,hhalt⟩
        exact (no_bad_2052 (by omega) hn).elim
      change (action m x.1 (x.2 0)).map _ = (action drum x.1 (x.2 0)).map _
      rw [hu]

lemma no_omission (hm : eraseOnly m) (ht : meetsTime m) (q : Fin 17) (b : Bool) :
    action m q b ≠ none := by
  intro hn
  obtain ⟨t,hi,hg⟩ := cover q b
  cases hx : sim t with
  | none => rw [hx] at hg;cases hg
  | some x =>
    rw [hx] at hg
    have he : readCell x = (q,b) := Option.some.inj hg
    have h₁ : (expand x).1 = q := congrArg Prod.fst he
    have h₂ : (expand x).2 0 = b := by
      have h : x.2.2.headD false = b := congrArg Prod.snd he
      change stream x.2.2 0 = b
      rw [← stream_pop]
      exact h
    have hhalt : step m (expand x) = none := by
      change (action m (expand x).1 ((expand x).2 0)).map _ = none
      rw [h₁,h₂,hn];rfl
    obtain ⟨n,hb,hc⟩ := ht t ⟨expand x,(forward hm ht hi).trans (visible hx),hhalt⟩
    exact no_bad_2052 (by omega) hb

theorem deletion_barrier (hm : eraseOnly m) (ht : meetsTime m) : m = drum := by
  have h (q : Fin 17) (b : Bool) : action m q b = action drum q b :=
    (hm q b).resolve_left (no_omission hm ht q b)
  funext q
  exact Prod.ext (h q false) (h q true)

theorem delete_cannot_certify (hm : eraseOnly m) (hx : ∃ q b, action m q b = none) :
    ¬certified m (blank 0) := by
  rintro ⟨_,ht⟩
  obtain ⟨q,b,hb⟩ := hx
  exact no_omission hm ht q b hb

#print axioms G018Sweep.Loop.cover
#print axioms G018Sweep.Loop.first_1025
#print axioms G018Sweep.Loop.no_bad_2052
#print axioms G018Sweep.Loop.no_omission
#print axioms G018Sweep.Loop.deletion_barrier
#print axioms G018Sweep.Loop.delete_cannot_certify

end
end Loop
end G018Sweep
