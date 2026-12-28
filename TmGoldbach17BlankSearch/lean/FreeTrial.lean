import Mathlib

/-!
Time-bounded blank-run correctness from a progress certificate.
Only strict progress between successive even targets is used.
The halted tape need not contain an answer in any particular encoding.
Original proof and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Sweep

section
set_option maxHeartbeats 1000000

abbrev Tape := ℤ → Bool
abbrev Cfg (k : ℕ) := Fin k × Tape
abbrev Op (k : ℕ) := Option (Bool × Bool × Fin k)
abbrev Machine (k : ℕ) := Fin k → Op k × Op k

variable {k : ℕ} {M : Machine k} {a b c : Cfg k} {s t n p q i j : ℕ}

def step (M : Machine k) (c : Cfg k) : Option (Cfg k) :=
  let row := M c.1
  (if c.2 0 then row.2 else row.1).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def travel (M : Machine k) (c : Cfg k) (t : ℕ) : Option (Cfg k) :=
  Nat.rec (motive := fun _ => Option (Cfg k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (q : Fin k) : Cfg k := (q,fun _ => false)

def reach (M : Machine k) (a b : Cfg k) := ∃ t, travel M a t = some b
def moves (M : Machine k) (a b : Cfg k) := ∃ t, 0 < t ∧ travel M a t = some b
def stopAt (M : Machine k) (a : Cfg k) (t : ℕ) :=
  ∃ b, travel M a t = some b ∧ step M b = none
def ends (M : Machine k) (a : Cfg k) := ∃ t, stopAt M a t

def gold (n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
def bad (n : ℕ) := 4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

lemma bad_iff : bad n ↔ 4 ≤ n ∧ Even n ∧ ¬gold n := by
  simp only [bad,gold,not_exists,not_and]

lemma travel_zero (M : Machine k) (c : Cfg k) : travel M c 0 = some c := rfl
lemma travel_succ (M : Machine k) (c : Cfg k) (t : ℕ) :
    travel M c (t+1) = (travel M c t).bind (step M) := rfl

lemma travel_add (M : Machine k) (c : Cfg k) (t s : ℕ) :
    travel M c (t+s) = (travel M c t).bind (fun a => travel M a s) := by
  induction s with
  | zero => simp [travel_zero]
  | succ s ih =>
    rw [← Nat.add_assoc,travel_succ,ih,Option.bind_assoc]
    rfl

lemma splice (h : travel M a t = some b) (g : travel M b s = some c) :
    travel M a (t+s) = some c := by rw [travel_add,h];exact g

lemma reach.refl (M : Machine k) (a : Cfg k) : reach M a a := ⟨0,rfl⟩
lemma reach.trans (h : reach M a b) (g : reach M b c) : reach M a c := by
  obtain ⟨t,ht⟩ := h;obtain ⟨s,hs⟩ := g
  exact ⟨t+s,splice ht hs⟩

lemma moves.after (h : moves M a b) (g : reach M b c) : moves M a c := by
  obtain ⟨t,ht,h⟩ := h;obtain ⟨s,g⟩ := g
  exact ⟨t+s,by omega,splice h g⟩

lemma moves.trans (h : moves M a b) (g : moves M b c) : moves M a c := by
  obtain ⟨s,_,hs⟩ := g
  exact h.after ⟨s,hs⟩

lemma moves.first (h : step M a = some b) : moves M a b := ⟨1,by decide,h⟩

lemma stops_before (h : stopAt M a t) (g : travel M a s = some b) : s ≤ t := by
  obtain ⟨c,hc,hs⟩ := h
  by_contra! hh
  obtain ⟨i,hi⟩ : ∃ i, s = t+1+i := ⟨s-(t+1),by omega⟩
  rw [hi,travel_add,travel_succ,hc] at g
  simp [hs] at g

lemma pull_stop (h : travel M a t = some b) (g : ends M b) : ends M a := by
  obtain ⟨s,c,hc,hs⟩ := g
  exact ⟨t+s,c,splice h hc,hs⟩

lemma grow (M : Machine k) (C : ℕ → Cfg k) (h : ∀ i < n, moves M (C i) (C (i+1))) :
    ∃ t, n ≤ t ∧ travel M (C 0) t = some (C n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,hg⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨u,hu,hv⟩ := h n (by omega)
    exact ⟨s+u,by omega,splice hg hv⟩

/-- A stage proof may also be used when the machine has a different tape format. -/
def certified (M : Machine k) (a : Cfg k) :=
  (ends M a ↔ ∃ n, bad n) ∧ ∀ t, stopAt M a t → ∃ n, bad n ∧ n ≤ 2*t+4

lemma bad_even (j : ℕ) (hn : ¬gold (2*j+4)) : bad (2*j+4) :=
  bad_iff.mpr ⟨by omega,⟨j+2,by omega⟩,hn⟩

lemma bad_index (hn : bad n) : ∃ j, n = 2*j+4 ∧ ¬gold n := by
  obtain ⟨h,⟨t,ht⟩,hf⟩ := bad_iff.mp hn
  exact ⟨t-2,by omega,hf⟩

theorem count_stages (C : ℕ → Cfg k) (h₀ : reach M a (C 0))
    (h₁ : ∀ i, gold (2*i+4) → moves M (C i) (C (i+1)))
    (h₂ : ∀ i, ¬gold (2*i+4) → ends M (C i)) : certified M a := by
  obtain ⟨t₀,ha⟩ := h₀
  have ht (t) (h : stopAt M a t) : ∃ n, bad n ∧ n ≤ 2*t+4 := by
    by_contra! hm
    have hg (i) (hi : i < t+1) : gold (2*i+4) := by
      by_contra hn
      have := hm _ (bad_even i hn)
      omega
    obtain ⟨s,hs,hc⟩ := grow M C (n:=t+1) (fun i hi => h₁ i (hg i hi))
    have := stops_before h (splice ha hc)
    omega
  refine ⟨⟨?_,?_⟩,ht⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,hn,_⟩ := ht t h
    exact ⟨n,hn⟩
  rintro ⟨n,hn⟩
  obtain ⟨j,rfl,hg⟩ := bad_index hn
  by_contra hh
  have all (i) : reach M a (C i) := by
    induction i with
    | zero => exact ⟨t₀,ha⟩
    | succ i ih =>
      obtain ⟨s,hs⟩ := ih
      have hv : gold (2*i+4) := by_contra fun he => hh (pull_stop hs (h₂ i he))
      obtain ⟨u,_,hu⟩ := h₁ i hv
      exact ⟨s+u,splice hs hu⟩
  obtain ⟨s,hs⟩ := all j
  exact hh (pull_stop hs (h₂ j hg))

theorem from_six (C : ℕ → Cfg k) (h₀ : moves M a (C 0))
    (h₁ : ∀ i, gold (2*i+6) → moves M (C i) (C (i+1)))
    (h₂ : ∀ i, ¬gold (2*i+6) → ends M (C i)) : certified M a := by
  let C' : ℕ → Cfg k := fun i => match i with
    | 0 => a
    | j+1 => C j
  refine count_stages C' (reach.refl ..) ?_ ?_
  · intro i hi
    cases i with
    | zero => exact h₀
    | succ j =>
      rw [show 2*(j+1)+4=2*j+6 by omega] at hi
      exact h₁ j hi
  intro i hi
  cases i with
  | zero => exact (hi ⟨2,2,Nat.prime_two,Nat.prime_two,rfl⟩).elim
  | succ j =>
    rw [show 2*(j+1)+4=2*j+6 by omega] at hi
    exact h₂ j hi

/-- A feasible pair remains among candidates whose first entry is at most p. -/
def win (p q : ℕ) :=
  ∃ u v : ℕ, 3 ≤ u ∧ u ≤ p ∧ 3 ≤ v ∧ u.Prime ∧ v.Prime ∧ u+v=p+q

def searchStep (M : Machine k) (C : ℕ → ℕ → Cfg k) (p q : ℕ) :=
  (win p q ∧ moves M (C p q) (C (p+q-1) 3)) ∨
  ∃ i, 1 ≤ i ∧ i ≠ 2 ∧ i < p ∧ (win p q → win i (p+q-i)) ∧
    moves M (C p q) (C i (p+q-i))

lemma gold_large_pair (h : Even n) (hn : 6 ≤ n) (hg : gold n) :
    ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ p.Prime ∧ q.Prime ∧ p+q=n := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hg
  obtain ⟨t,ht⟩ := h
  refine ⟨p,q,?_,?_,hp,hq,rfl⟩
  all_goals
    rcases hp.eq_two_or_odd with h₁|h₁ <;>
      rcases hq.eq_two_or_odd with h₂|h₂ <;>
      have h₃ := hp.two_le <;> have h₄ := hq.two_le <;> omega

lemma win_three (hp : 3 ≤ p) (he : Even (p+3)) (h : gold (p+3)) : win p 3 := by
  obtain ⟨a,b,ha,hb,h₁,h₂,h₃⟩ := gold_large_pair he (by omega) h
  exact ⟨a,b,ha,by omega,hb,h₁,h₂,h₃⟩

lemma reject_one {C : ℕ → ℕ → Cfg k} (hp : 3 ≤ p) (h : ¬p.Prime)
    (hm : moves M (C p q) (C (p-1) (q+1))) : searchStep M C p q := by
  have hp' : p ≠ 3 := by intro he;subst p;exact h (by decide)
  right
  refine ⟨p-1,by omega,by omega,by omega,?_,by rwa [show p+q-(p-1)=q+1 by omega]⟩
  rintro ⟨a,b,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have ha : a ≠ p := by intro he;subst a;contradiction
  exact ⟨a,b,h₁,by omega,h₃,h₄,h₅,by omega⟩

lemma reject_two {C : ℕ → ℕ → Cfg k} (hp : 3 ≤ p) (ho : Odd p)
    (h : ¬(p.Prime ∧ q.Prime))
    (hm : moves M (C p q) (C (p-2) (q+2))) : searchStep M C p q := by
  obtain ⟨s,hs⟩ := ho
  right
  refine ⟨p-2,by omega,by omega,by omega,?_,by rwa [show p+q-(p-2)=q+2 by omega]⟩
  rintro ⟨a,b,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have ha : a ≠ p := by
    intro he
    have hb : b = q := by omega
    subst a;subst b;exact h ⟨h₄,h₅⟩
  rcases h₄.eq_two_or_odd with h'|hu
  · omega
  exact ⟨a,b,h₁,by omega,h₃,h₄,h₅,by omega⟩

lemma success {C : ℕ → ℕ → Cfg k} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h : p.Prime ∧ q.Prime) (hm : moves M (C p q) (C (p+q-1) 3)) :
    searchStep M C p q :=
  Or.inl ⟨⟨p,q,hp,le_rfl,hq,h.1,h.2,rfl⟩,hm⟩

theorem dichotomy (C : ℕ → ℕ → Cfg k)
    (hb : ∀ q ≥ 3, Odd q → ends M (C 1 q))
    (hs : ∀ p ≥ 3, ∀ q ≥ 3, Even (p+q) → searchStep M C p q)
    (hp : 1 ≤ p) (hu : p ≠ 2) (hq : 3 ≤ q) (he : Even (p+q)) :
    (gold (p+q) ∧ moves M (C p q) (C (p+q-1) 3)) ∨
      (¬win p q ∧ ends M (C p q)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases hh : p=1
    · subst p
      obtain ⟨i,hi⟩ := he
      exact Or.inr ⟨by rintro ⟨_,_,_,_,_⟩;omega,hb q hq ⟨i-1,by omega⟩⟩
    rcases hs p (by omega) q hq he with ⟨hw,ht⟩|⟨i,hi,hi',hlt,hw,ht⟩
    · obtain ⟨a,b,_,_,_,ha,hb,hg⟩ := hw
      exact Or.inl ⟨⟨a,b,ha,hb,hg⟩,ht⟩
    have heq : i+(p+q-i)=p+q := by omega
    rcases ih i hlt hi hi' (q:=p+q-i) (by omega) (by rwa [heq]) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [heq] at h₁ h₂
      exact Or.inl ⟨h₁,ht.trans h₂⟩
    obtain ⟨t,_,ht⟩ := ht
    exact Or.inr ⟨fun h => h₁ (hw h),pull_stop ht h₂⟩

theorem by_pairs (C : ℕ → ℕ → Cfg k) (h₀ : moves M a (C 3 3))
    (hb : ∀ q ≥ 3, Odd q → ends M (C 1 q))
    (hs : ∀ p ≥ 3, ∀ q ≥ 3, Even (p+q) → searchStep M C p q) :
    certified M a := by
  have ht (i : ℕ) := dichotomy C hb hs (p:=2*i+3) (q:=3) (by omega)
    (by omega) le_rfl ⟨i+3,by omega⟩
  refine from_six (fun i => C (2*i+3) 3) h₀ ?_ ?_
  · intro i hi
    have hg := ht i
    rw [show 2*i+3+3=2*i+6 by omega] at hg
    rcases hg with ⟨_,hh⟩|⟨hh,_⟩
    · rwa [show 2*i+6-1=2*(i+1)+3 by omega] at hh
    exact (hh (win_three (by omega) ⟨i+3,by omega⟩ (by rwa [show 2*i+3+3=2*i+6 by omega]))).elim
  intro i hi
  have hg := ht i
  rw [show 2*i+3+3=2*i+6 by omega] at hg
  exact (hg.resolve_left (fun h => hi h.1)).2

structure Plan (k : ℕ) [NeZero k] where
  machine : Machine k
  phase : ℕ → ℕ → Cfg k
  boot : moves machine (blank 0) (phase 3 3)
  terminal : ∀ q ≥ 3, Odd q → ends machine (phase 1 q)
  descent : ∀ p ≥ 3, ∀ q ≥ 3, Even (p+q) → searchStep machine phase p q

theorem Plan.valid [NeZero k] (h : Plan k) :
    certified h.machine (blank 0) :=
  by_pairs h.phase h.boot h.terminal h.descent

#print axioms G018Sweep.grow
#print axioms G018Sweep.count_stages
#print axioms G018Sweep.from_six
#print axioms G018Sweep.reject_one
#print axioms G018Sweep.reject_two
#print axioms G018Sweep.dichotomy
#print axioms G018Sweep.by_pairs
#print axioms G018Sweep.Plan.valid

theorem exact17 (p : Plan 17) : (by
  exact (
    let Config := Fin 17 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 17
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 17 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )) := by
  exact ⟨p.machine,p.valid⟩

#print axioms G018Sweep.exact17

theorem exact16 (p : Plan 16) : (by
  exact (
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )) := by
  exact ⟨p.machine,p.valid⟩

#print axioms G018Sweep.exact16

end
end G018Sweep

/-!
A tape as two infinite streams, with the head at the start of the right
stream. This convention allows adjoining any unchanged contexts on both
sides of the work area, including single blank guards.
Original formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Sweep
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

abbrev Ray := ℕ → Bool
def addB (x : Bool) (a : Ray) : Ray
  | 0 => x
  | n+1 => a n

local infixr:67 " ◁ " => addB

def row (b : Bool) (k : ℕ) (a : Ray) : Ray :=
  Nat.rec a (fun _ v => b ◁ v) k

def wall : Ray := fun _ => false
def put (L R : Ray) : Tape
  | .ofNat j => R j
  | .negSucc j => L j
def pos {k : ℕ} (q : Fin k) (L R : Ray) : Cfg k := (q,put L R)
def action {k : ℕ} (M : Machine k) (q : Fin k) (b : Bool) :=
  if b then (M q).2 else (M q).1

variable {k : ℕ} {M : Machine k} {p q u : Fin k} {a b c d : Bool} {L R : Ray}

lemma row_next (x : Bool) (n : ℕ) (T : Ray) :
    row x (n+1) T = x ◁ row x n T := rfl

lemma row_join (x : Bool) (i j : ℕ) (T : Ray) :
    row x i (row x j T) = row x (i+j) T := by
  induction i with
  | zero => rw [zero_add];rfl
  | succ i ih => rw [row_next,ih,Nat.succ_add,row_next]

lemma row_more (x : Bool) (i : ℕ) (T : Ray) :
    row x i (x ◁ T) = row x (i+1) T := row_join x i 1 T

lemma wall_more : false ◁ wall = wall := by funext i;cases i <;> rfl
lemma zeros_wall (n : ℕ) : row false n wall = wall := by
  induction n with
  | zero => rfl
  | succ i ih => rw [row_next,ih,wall_more]

lemma right_step (h : action M p b = some (c,true,q)) (L R : Ray) :
    step M (pos p L (b ◁ R)) = some (pos q (c ◁ L) R) := by
  change (action M p b).map _ = _
  rw [h]
  simp only [Option.map_some,↓reduceIte]
  congr 2
  funext i
  cases i with
  | ofNat n =>
    change (if Int.ofNat (n+1) = 0 then c else R n) = R n
    simp;omega
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      rw [he]
      simp [pos,put,addB]

lemma left_step (h : action M p b = some (c,false,q)) (L R : Ray) (d : Bool) :
    step M (pos p (d ◁ L) (b ◁ R)) = some (pos q L (d ◁ c ◁ R)) := by
  change (action M p b).map _ = _
  rw [h]
  simp only [Option.map_some,Bool.false_eq_true,↓reduceIte]
  congr 2
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have he : Int.ofNat (n+1+1) + -1 = Int.ofNat (n+1) := by simp
        rw [he]
        have hx : Int.ofNat (n+1) ≠ 0 := by simp;omega
        simp only [hx,↓reduceIte]; rfl
  | negSucc n =>
    have he : Int.negSucc n + -1 = Int.negSucc (n+1) := by omega
    rw [he]
    simp [pos,put,addB]

def west (q : Fin k) (L R : Ray) : Cfg k := pos q (fun i => L (i+1)) (L 0 ◁ R)

lemma nil_eq (L : Ray) : L 0 ◁ (fun i => L (i+1)) = L := by funext i;cases i <;> rfl

lemma west_add (p : Fin k) (d : Bool) (L R : Ray) :
    west p (d ◁ L) R = pos p L (d ◁ R) := rfl

lemma goL (h : action M p b = some (c,false,q)) (L R : Ray) :
    moves M (pos p L (b ◁ R)) (west q L (c ◁ R)) := by
  apply moves.first
  have he := left_step h (fun i => L (i+1)) R (L 0)
  rw [nil_eq] at he
  exact he

lemma goR (h : action M p b = some (c,true,q)) (L R : Ray) :
    moves M (pos p L (b ◁ R)) (pos q (c ◁ L) R) :=
  moves.first (right_step h L R)

lemma moves.toReach {a b : Cfg k} (h : moves M a b) : reach M a b := by
  obtain ⟨i,_,hi⟩ := h
  exact ⟨i,hi⟩

lemma reach.thenMove {a b c : Cfg k} (h : reach M a b) (g : moves M b c) : moves M a c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hg⟩ := g
  exact ⟨i+j,by omega,splice hi hg⟩

lemma right_run (ha : action M p b = some (c,true,p)) (n : ℕ) (L R : Ray) :
    reach M (pos p L (row b n R)) (pos p (row c n L) R) := by
  induction n generalizing L with
  | zero => exact reach.refl ..
  | succ n ih =>
    rw [row_next,← row_more]
    exact (goR ha ..).toReach.trans (ih _)

lemma left_run (ha : action M p b = some (c,false,p)) (n : ℕ) (L R : Ray) :
    reach M (west p (row b n L) R) (west p L (row c n R)) := by
  induction n generalizing R with
  | zero => exact reach.refl ..
  | succ n ih =>
    rw [row_next,west_add,← row_more]
    exact (goL ha ..).toReach.trans (ih _)

lemma hard_stop (h : action M p b = none) (L R : Ray) :
    ends M (pos p L (b ◁ R)) := by
  refine ⟨0,_,rfl,?_⟩
  change (action M p b).map _ = none
  rw [h]
  rfl

lemma pad (q : Fin k) : pos q wall wall = blank q := by
  unfold pos blank
  congr 1
  funext i
  cases i <;> rfl

/- The sweep order is inspired by the public descending tests in
   google-deepmind/cryptids (Core12 and CatalanMersenne16),
   skayla2007's 18-state machine (published as 72da4dbca55f66fa6244700cfb5bf848726a9e13),
   and the Fresh12Clean work discussed at goldbach-proofs/discussions/9250.
   Here the two temporary alphabet choices and the final write are
   independent parameters. Only the listed action equations are used. -/
structure Scan (M : Machine k) (s c d : Bool) where
  A : Fin k
  B : Fin k
  D : Fin k
  E : Fin k
  F : Fin k
  G : Fin k
  H : Fin k
  I : Fin k
  K : Fin k
  L : Fin k
  T : Fin k
  N : Fin k
  aRun : action M A s = some (true,true,A)
  aEdge : action M A (!s) = some (true,true,K)
  bEnd : action M B false = some (false,false,E)
  bRun : action M B true = some (false,true,B)
  eBack : action M E false = some (c,false,G)
  fRun : action M F (!c) = some (false,true,F)
  fEdge : action M F c = some (true,false,T)
  gRun : action M G false = some (!c,false,G)
  gEnd : action M G true = some (!s,false,H)
  hRun : action M H false = some (s,false,H)
  hEnd : action M H true = some (s,false,I)
  iEnd : action M I false = some (false,true,A)
  iRun : action M I true = some (true,true,L)
  kHit : action M K c = some (d,true,D)
  kRetry : action M K (!c) = some (true,true,N)
  lRun : action M L s = some (false,true,L)
  lEdge : action M L (!s) = some (true,true,F)
  tLeft : action M T false = some (c,false,G)
  tRight : action M T true = some (true,true,B)
  nEdge : action M N c = some (false,true,B)
  nRun : action M N (!c) = some (false,true,N)

namespace Scan
variable {s : Bool} (U : Scan M s c d)

def trial (e t : ℕ) (L R : Ray) : Cfg k :=
  pos U.B (row false (e+1) (row true (t+2) (false ◁ L))) (false ◁ R)

def pass (a b m t : ℕ) (L R : Ray) : Cfg k :=
  west U.I (row true t (false ◁ L))
    (row s m ((!s) ◁ row (!c) b (c ◁ row true a (false ◁ R))))

def result (u a : ℕ) (L R : Ray) : Cfg k :=
  pos U.D (d ◁ row true u (false ◁ L)) (row true a (false ◁ R))

theorem begin_trial (e t : ℕ) (L R : Ray) :
    moves M (U.trial e t L R) (U.pass 0 e 1 t L R) := by
  let l := row true (t+2) (false ◁ L)
  have h₀ := goL U.bEnd (false ◁ row false e l) R
  have h₁ := goL U.eBack (row false e l) (false ◁ R)
  have h₂ := left_run U.gRun e l (c ◁ false ◁ R)
  have h₃ := goL U.gEnd (row true (t+1) (false ◁ L)) (row (!c) e (c ◁ false ◁ R))
  have h₄ := goL U.hEnd (row true t (false ◁ L)) ((!s) ◁ row (!c) e (c ◁ false ◁ R))
  exact (((h₀.trans h₁).after h₂).trans h₃).trans h₄

theorem home {w : Fin k} (hw : action M w false = some (c,false,U.G)) (a b m t : ℕ) (L R : Ray) :
    moves M (pos w (row false b (true ◁ row false m (row true (t+1) (false ◁ L))))
      (false ◁ row true a (false ◁ R))) (U.pass a b (m+1) t L R) := by
  let l := row true (t+1) (false ◁ L)
  let r := c ◁ row true a (false ◁ R)
  have h₀ := goL hw (row false b (true ◁ row false m l)) (row true a (false ◁ R))
  have h₁ := left_run U.gRun b (true ◁ row false m l) r
  have h₂ := goL U.gEnd (row false m l) (row (!c) b r)
  have h₃ := left_run U.hRun m l ((!s) ◁ row (!c) b r)
  have h₄ := goL U.hEnd (row true t (false ◁ L)) (row s m ((!s) ◁ row (!c) b r))
  exact (((h₀.after h₁).trans h₂).after h₃).trans h₄

lemma tick (a b m t : ℕ) (L R : Ray) :
    moves M (U.pass a (b+1) m (t+1) L R) (U.pass (a+1) b (m+1) t L R) := by
  let l := row true (t+1) (false ◁ L)
  let r := c ◁ row true a (false ◁ R)
  have h₀ := goR U.iRun (row true t (false ◁ L)) (row s m ((!s) ◁ row (!c) (b+1) r))
  have h₁ := right_run U.lRun m l ((!s) ◁ row (!c) (b+1) r)
  have h₂ := goR U.lEdge (row false m l) (row (!c) (b+1) r)
  have h₃ := right_run U.fRun (b+1) (true ◁ row false m l) r
  have h₄ := goL U.fEdge (row false (b+1) (true ◁ row false m l)) (row true a (false ◁ R))
  exact ((((h₀.after h₁).trans h₂).after h₃).trans h₄).trans
    (U.home U.tLeft (a+1) b m t L R)

lemma wrap (a m t : ℕ) (L R : Ray) :
    moves M (U.pass a 0 m (t+1) L R) (U.pass 0 a (m+1) t L R) := by
  let l := row true (t+1) (false ◁ L)
  let r := c ◁ row true a (false ◁ R)
  have h₀ := goR U.iRun (row true t (false ◁ L)) (row s m ((!s) ◁ r))
  have h₁ := right_run U.lRun m l ((!s) ◁ r)
  have h₂ := goR U.lEdge (row false m l) r
  have h₃ := goL U.fEdge (true ◁ row false m l) (row true a (false ◁ R))
  have h₄ := goR U.tRight (row false m l) (row true (a+1) (false ◁ R))
  have h₅ := right_run U.bRun (a+1) (true ◁ row false m l) (false ◁ R)
  have h₆ := goL U.bEnd (row false (a+1) (true ◁ row false m l)) R
  exact ((((((h₀.after h₁).trans h₂).trans h₃).trans h₄).after h₅).trans h₆).trans
    (U.home U.eBack 0 a m t L R)

lemma lap (e i t : ℕ) (L R : Ray) :
    reach M (U.pass 0 e 1 (t+i) L R)
      (U.pass (i%(e+1)) (e-i%(e+1)) (i+1) t L R) := by
  induction i generalizing t with
  | zero => simp only [Nat.add_zero,Nat.zero_mod,Nat.sub_zero];exact reach.refl ..
  | succ i ih =>
    rw [show t + (i+1) = t+1+i by omega]
    apply (ih (t+1)).trans
    have hm := Nat.mod_lt i (by omega : 0 < e+1)
    rw [← Nat.mod_add_mod]
    by_cases h : i%(e+1)=e
    · rw [h,Nat.sub_self,Nat.mod_self,Nat.sub_zero]
      exact (U.wrap e (i+1) t L R).toReach
    have hh : i%(e+1)+1 < e+1 := by omega
    rw [Nat.mod_eq_of_lt hh,show e-i%(e+1)=e-(i%(e+1)+1)+1 by omega]
    exact (U.tick _ _ _ _ L R).toReach

lemma cycle (e t : ℕ) (L R : Ray) :
    moves M (U.trial e t L R)
      (U.pass (t%(e+1)) (e-t%(e+1)) (t+1) 0 L R) := by
  have h := U.lap e t 0 L R
  rw [Nat.zero_add] at h
  exact (U.begin_trial ..).after h

lemma done_lap (a m : ℕ) (L R : Ray) :
    moves M (U.pass a 0 m 0 L R) (U.result (m+1) a L R) := by
  let r := c ◁ row true a (false ◁ R)
  have h₀ := goR U.iEnd L (row s m ((!s) ◁ r))
  have h₁ := right_run U.aRun m (false ◁ L) ((!s) ◁ r)
  have h₂ := goR U.aEdge (row true m (false ◁ L)) r
  have h₃ := goR U.kHit (row true (m+1) (false ◁ L)) (row true a (false ◁ R))
  exact ((h₀.after h₁).trans h₂).trans h₃

lemma retry (a b m : ℕ) (L R : Ray) :
    moves M (U.pass a (b+1) m 0 L R) (U.trial (a+b) m L R) := by
  let l := row true (m+2) (false ◁ L)
  let r := c ◁ row true a (false ◁ R)
  let y := (!s) ◁ row (!c) (b+1) r
  have h₀ := goR U.iEnd L (row s m y)
  have h₁ := right_run U.aRun m (false ◁ L) y
  have h₂ := goR U.aEdge (row true m (false ◁ L)) (row (!c) (b+1) r)
  have h₃ := goR U.kRetry (row true (m+1) (false ◁ L)) (row (!c) b r)
  have h₄ := right_run U.nRun b l r
  have h₅ := goR U.nEdge (row false b l) (row true a (false ◁ R))
  have h₆ := right_run U.bRun a (row false (b+1) l) (false ◁ R)
  rw [row_join,← Nat.add_assoc] at h₆
  exact (((((h₀.after h₁).trans h₂).trans h₃).after h₄).trans h₅).after h₆

lemma remainder (e t : ℕ) : e+1 ∣ e+t+2 ↔ t%(e+1) = e := by
  have h := Nat.mod_lt t (by omega : 0 < e+1)
  rw [Nat.dvd_iff_mod_eq_zero,show e+t+2=e+1+(t+1) by omega,Nat.add_mod_left,← Nat.mod_add_mod]
  by_cases hg : t%(e+1)=e
  · simp [hg]
  rw [Nat.mod_eq_of_lt (by omega : t%(e+1)+1 < e+1)]
  omega

lemma findHit (e t : ℕ) (L R : Ray) :
    ∃ a ≤ e, a+1 ∣ e+t+2 ∧ (∀ j, a+1 < j → j ≤ e+1 → ¬j ∣ e+t+2) ∧
      moves M (U.trial e t L R) (U.result (e+t+2-a) a L R) := by
  induction e using Nat.strong_induction_on generalizing t with
  | ind e ih =>
    have h := U.cycle e t L R
    by_cases hd : e+1 ∣ e+t+2
    · refine ⟨e,le_rfl,hd,fun j h hj => by omega,?_⟩
      rw [(remainder ..).mp hd,Nat.sub_self] at h
      rw [show e+t+2-e=t+1+1 by omega]
      exact h.trans (U.done_lap ..)
    have he := Nat.mod_lt t (by omega : 0 < e+1)
    have hn := mt (remainder e t).mpr hd
    set b := t % (e+1)
    have hu : e-b=e-b-1+1 := by omega
    rw [hu] at h
    have hy := h.trans (U.retry b (e-b-1) (t+1) L R)
    obtain ⟨a,ha,hb,hc,hh⟩ := ih (b+(e-b-1)) (by omega) (t+1)
    rw [show b+(e-b-1)+(t+1)+2=e+t+2 by omega] at hb hc hh
    refine ⟨a,by omega,hb,?_,hy.trans hh⟩
    intro j hj hj'
    rcases hj'.eq_or_lt with heq|hlt
    · rwa [heq]
    exact hc j hj (by omega)

/-- Every divisor omitted by this initial configuration is too large
to be a proper divisor. The offset t need not be zero or one. -/
theorem detect (e t : ℕ) (ht : t ≤ e+1) (L R : Ray) :
    ∃ u a : ℕ, u+a=e+t+2 ∧ t+2 ≤ u ∧
      (a=0 ↔ (e+t+2).Prime) ∧ (a+1 ∣ e+t+2) ∧
      moves M (U.trial e t L R) (U.result u a L R) := by
  obtain ⟨a,ha,hb,hc,he⟩ := U.findHit e t L R
  refine ⟨e+t+2-a,a,by omega,by omega,⟨?_,?_⟩,hb,he⟩
  · intro hg
    rw [Nat.prime_def_lt']
    refine ⟨by omega,?_⟩
    intro i hi hi' hid
    have hh : i ∣ e+t+2-i := Nat.dvd_sub hid (dvd_refl _)
    have hu := Nat.le_of_dvd (show 0 < e+t+2-i by omega) hh
    exact hc i (by omega) (by omega) hid
  intro hn
  have := (Nat.prime_def_lt.mp hn).2 (a+1) (by omega) hb
  omega

/-- A sweep over any remaining run of ones constructs the initial state. -/
theorem read_trial (e t : ℕ) (L R : Ray) :
    reach M (pos U.B (row true (t+2) (false ◁ L)) (row true (e+1) (false ◁ R)))
      (U.trial e t L R) :=
  right_run U.bRun (e+1) _ _

lemma left_unit (he : action M U.E true = none) (L R : Ray) :
    ends M (pos U.B (true ◁ L) (false ◁ R)) := by
  obtain ⟨i,_,hi⟩ := goL U.bEnd (true ◁ L) R
  exact pull_stop hi (hard_stop he L (false ◁ R))

end Scan

#print axioms G018Sweep.right_step
#print axioms G018Sweep.left_step
#print axioms G018Sweep.Scan.begin_trial
#print axioms G018Sweep.Scan.tick
#print axioms G018Sweep.Scan.wrap
#print axioms G018Sweep.Scan.cycle
#print axioms G018Sweep.Scan.retry
#print axioms G018Sweep.Scan.findHit
#print axioms G018Sweep.Scan.detect
#print axioms G018Sweep.Scan.left_unit

end
end G018Sweep

/-!
The outer controller need only handle four families of interfaces: start
the second trial, repair a left failure, repair a right failure, and start
a new target after a success. The boot path is separate.
-/
namespace G018Sweep
section
set_option maxHeartbeats 1400000
local infixr:67 " ◁ " => addB

variable {k : ℕ} {M : Machine k} {s c d : Bool} {p q u a : ℕ}
namespace Scan
variable (U : Scan M s c d)

def pair (R : ℕ → Ray) (p q : ℕ) :=
  pos U.B (row false (p-1) (true ◁ true ◁ false ◁ wall)) (false ◁ R q)

theorem leftTest (R : ℕ → Ray) (hp : 2 ≤ p) (q : ℕ) :
    ∃ u a, u+a=p ∧ 2 ≤ u ∧ (a=0 ↔ p.Prime) ∧ a+1 ∣ p ∧
      moves M (U.pair R p q) (U.result u a wall (R q)) := by
  obtain ⟨j,rfl⟩ : ∃ j, p=j+2 := ⟨p-2,by omega⟩
  have h := U.detect j 0 (by omega) wall (R q)
  exact h

structure Controller (U : Scan M s c d) (R L : ℕ → Ray) : Prop where
  stop : action M U.E true = none
  second : ∀ p ≥ 3, ∀ q ≥ 3, p.Prime → Even (p+q) →
    ∃ e t, e+t+2=q ∧ t ≤ e+1 ∧ reach M (U.result p 0 wall (R q)) (U.trial e t (L p) wall)
  firstComposite : ∀ p ≥ 3, ∀ q ≥ 3, Even (p+q) → ∀ u a, 2 ≤ u → 0 < a →
    u+a=p → a+1 ∣ p →
    reach M (U.result u a wall (R q)) (U.pair R (p-1) (q+1))
  secondComposite : ∀ p ≥ 3, ∀ q ≥ 3, p.Prime → Even (p+q) → ∀ u a, 2 ≤ u → 0 < a →
    u+a=q → a+1 ∣ q →
    reach M (U.result u a (L p) wall) (U.pair R (p-2) (q+2))
  next : ∀ p ≥ 3, ∀ q ≥ 3, p.Prime → q.Prime → Even (p+q) →
    reach M (U.result q 0 (L p) wall) (U.pair R (p+q-1) 3)

variable {U} {R L : ℕ → Ray}

lemma Controller.runPair (h : U.Controller R L) (hp : 3 ≤ p) (hq : 3 ≤ q) (he : Even (p+q)) :
    searchStep M (U.pair R) p q := by
  obtain ⟨u,a,ha,h₁,h₂,h₃,h₄⟩ := U.leftTest R (show 2 ≤ p by omega) q
  rcases Nat.eq_zero_or_pos a with rfl|ha'
  · rw [Nat.add_zero] at ha
    subst u
    have hp' := h₂.mp rfl
    obtain ⟨e,t,ht,ht',hr⟩ := h.second p hp q hq hp' he
    obtain ⟨v,b,hs,hu,hv,hw,hg⟩ := U.detect e t ht' (L p) wall
    rw [ht] at hs hv hw
    have hq' := (h₄.after hr).trans hg
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · rw [Nat.add_zero] at hs
      subst v
      have hb' := hv.mp rfl
      exact success hp hq ⟨hp',hb'⟩ (hq'.after (h.next p hp q hq hp' hb' he))
    have ho : Odd p := by
      rw [Nat.odd_iff]
      exact hp'.eq_two_or_odd.resolve_left (by omega)
    exact reject_two hp ho (fun h => hb.ne' (hv.mpr h.2))
      (hq'.after (h.secondComposite p hp q hq hp' he v b (by omega) hb hs hw))
  exact reject_one hp (fun h => ha'.ne' (h₂.mpr h))
    (h₄.after (h.firstComposite p hp q hq he u a h₁ ha' ha h₃))

def Controller.plan [NeZero k] (h : U.Controller R L)
    (h₀ : moves M (blank 0) (U.pair R 3 3)) : Plan k where
  machine := M
  phase := U.pair R
  boot := h₀
  terminal _q _ _ := U.left_unit h.stop _ _
  descent _ hp _ hq he := h.runPair hp hq he

end Scan

#print axioms G018Sweep.Scan.leftTest
#print axioms G018Sweep.Scan.Controller.runPair
#print axioms G018Sweep.Scan.Controller.plan

end
end G018Sweep
