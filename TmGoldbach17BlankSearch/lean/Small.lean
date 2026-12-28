import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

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

/-!
A 17-row blank tape construction with a period-two detector.
There is no undefined action. This theorem cannot be submitted to a
challenge requiring an undefined action.

The transition graph starts from the controller of skayla2007's
18-state table (verified public commit 72da4dbca55f66fa6244700cfb5bf848726a9e13).
Here the two backward entry states are identified, including the transition
which now returns to its predecessor at the unit boundary. State letters
below denote the old control roles in an explicit new indexing.
Independent derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Sweep
namespace Loop
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
local infixr:67 " ◁ " => addB

private abbrev A : Fin 17 := 0
private abbrev B : Fin 17 := 1
private abbrev C : Fin 17 := 2
private abbrev D : Fin 17 := 3
private abbrev F : Fin 17 := 4
private abbrev G : Fin 17 := 5
private abbrev H : Fin 17 := 6
private abbrev I : Fin 17 := 7
private abbrev J : Fin 17 := 8
private abbrev K : Fin 17 := 9
private abbrev L : Fin 17 := 10
private abbrev M : Fin 17 := 11
private abbrev N : Fin 17 := 12
private abbrev O : Fin 17 := 13
private abbrev P : Fin 17 := 14
private abbrev Q : Fin 17 := 15
private abbrev R : Fin 17 := 16

private def op (w r : Bool) (q : Fin 17) : Op 17 := some (w,r,q)

def drum : Machine 17 := ![
  (op true  true  K, op true  true  A),  -- A
  (op false false M, op false true  B),  -- B
  (op true  false B, op false true  C),  -- C
  (op true  true  O, op true  false O),  -- D
  (op true  false M, op false true  F),  -- F
  (op true  false G, op false false H),  -- G
  (op true  false H, op true  false I),  -- H
  (op false true  A, op true  true  L),  -- I
  (op false true  J, op true  true  R),  -- J
  (op false true  D, op true  true  N),  -- K
  (op true  true  F, op false true  L),  -- L
  (op false false G, op true  true  B),  -- M
  (op false true  B, op false true  N),  -- N
  (op true  false Q, op true  true  M),  -- O
  (op false false J, op true  false P),  -- P
  (op false false P, op true  false Q),  -- Q
  (op true  false P, op true  true  C)]  -- R

def core : Scan drum true false false where
  A := A
  B := B
  D := D
  E := M
  F := F
  G := G
  H := H
  I := I
  K := K
  L := L
  T := M
  N := N
  aRun := rfl
  aEdge := rfl
  bEnd := rfl
  bRun := rfl
  eBack := rfl
  fRun := rfl
  fEdge := rfl
  gRun := rfl
  gEnd := rfl
  hRun := rfl
  hEnd := rfl
  iEnd := rfl
  iRun := rfl
  kHit := rfl
  kRetry := rfl
  lRun := rfl
  lEdge := rfl
  tLeft := rfl
  tRight := rfl
  nEdge := rfl
  nRun := rfl

def dots (n : ℕ) := row true n wall
def count (p q : ℕ) := core.pair dots p q

variable {p q a u n t : ℕ}

lemma total (x : Cfg 17) : step drum x ≠ none := by
  change (action drum x.1 (x.2 0)).map _ ≠ none
  have ha (p : Fin 17) (b : Bool) : action drum p b ≠ none := by
    fin_cases p <;> cases b <;> decide
  exact fun h => ha _ _ (Option.map_eq_none_iff.mp h)

lemma unit_cycle (q : ℕ) : travel drum (count 1 q) 2 = some (count 1 q) := by
  have h := left_step core.bEnd (true ◁ false ◁ wall) (dots q) true
  have g := right_step core.tRight (true ◁ false ◁ wall) (false ◁ dots q)
  exact splice (t:=1) (s:=1) h g

lemma side_second (p : ℕ) (hq : 3 ≤ q) :
    moves drum (core.result p 0 wall (dots q))
      (core.trial (q-3) 1 (dots p) wall) := by
  obtain ⟨j,rfl⟩ : ∃ j, q=j+3 := ⟨q-3,by omega⟩
  let l := false ◁ dots p
  have h₁ := goR (show action drum D false = some (true,true,O) from rfl)
    l (row true (j+3) wall)
  have h₂ := goR (show action drum O true = some (true,true,M) from rfl)
    (true ◁ l) (row true (j+2) wall)
  have h₃ := goR core.tRight (true ◁ true ◁ l) (row true (j+1) wall)
  have h₄ := right_run core.bRun (j+1) (true ◁ true ◁ true ◁ l) wall
  have he := ((h₁.trans h₂).trans h₃).after h₄
  have hs : row true p (false ◁ wall) = dots p := by rw [wall_more];rfl
  unfold Scan.result Scan.trial
  rw [hs,Nat.add_sub_cancel,wall_more]
  exact he

private theorem back (u a : ℕ) (l r : Ray) :
    moves drum (core.result u (a+1) l r)
      (west P l (false ◁ row true (u+(a+2)) (false ◁ r))) := by
  let t := row true (a+1) (false ◁ r)
  let v := row true u (false ◁ l)
  have h₁ := goL (show action drum D true = some (true,false,O) from rfl)
    (false ◁ v) (row true a (false ◁ r))
  have h₂ := goL (show action drum O false = some (true,false,Q) from rfl) v t
  have h₃ := left_run (show action drum Q true = some (true,false,Q) from rfl)
    u (false ◁ l) (true ◁ t)
  have h₄ := goL (show action drum Q false = some (false,false,P) from rfl) l
    (row true u (true ◁ t))
  rw [← row_join true u (a+2)]
  exact ((h₁.trans h₂).after h₃).trans h₄

private theorem reset_head (z q : ℕ) (hp : 1 ≤ p) :
    moves drum (west P wall (row false z (row true (p+2) (false ◁ dots q))))
      (count p (q+1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
  let t := row true (j+3) (false ◁ dots q)
  have h₁ := goL (show action drum P false = some (false,false,J) from rfl)
    wall (row false z t)
  have h₂ := right_run (show action drum J false = some (false,true,J) from rfl)
    (z+2) wall t
  rw [zeros_wall] at h₂
  have h₃ := goR (show action drum J true = some (true,true,R) from rfl)
    wall (row true (j+2) (false ◁ dots q))
  have h₄ := goR (show action drum R true = some (true,true,C) from rfl)
    (true ◁ wall) (row true (j+1) (false ◁ dots q))
  have h₅ := right_run (show action drum C true = some (false,true,C) from rfl)
    (j+1) (true ◁ true ◁ wall) (false ◁ dots q)
  have h₆ := goL (show action drum C false = some (true,false,B) from rfl)
    (row false (j+1) (true ◁ true ◁ wall)) (dots q)
  unfold count Scan.pair
  rw [wall_more]
  exact ((((h₁.after h₂).trans h₃).trans h₄).after h₅).trans h₆

private theorem leftBack (hp : 3 ≤ p) (ha : 0 < a) (he : u+a=p) (q : ℕ) :
    reach drum (core.result u a wall (dots q)) (count (p-1) (q+1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  have h := back u j wall (dots q)
  rw [show u+(j+2) = p-1+2 by omega] at h
  exact (h.trans (reset_head 1 q (by omega : 1 ≤ p-1))).toReach

private theorem rightBack (hp : 3 ≤ p) (ha : 0 < a) (he : u+a=q) :
    reach drum (core.result u a (dots p) wall) (count (p-2) (q+2)) := by
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  have h₁ := back u j (dots p) wall
  rw [show u+(j+2) = q+1 by omega,wall_more] at h₁
  have h₂ := left_run (show action drum P true = some (true,false,P) from rfl)
    p wall (false ◁ dots (q+1))
  have h₃ := reset_head 0 (q+1) (by omega : 1 ≤ p-2)
  rw [show p-2+2 = p by omega] at h₃
  exact ((h₁.after h₂).trans h₃).toReach

private theorem bothBack (hp : 3 ≤ p) (q : ℕ) :
    moves drum (core.result q 0 (dots p) wall) (count (p+q-1) 3) := by
  let t := row true q (false ◁ dots p)
  let r := row true q (false ◁ dots 2)
  have h₁ := goR (show action drum D false = some (true,true,O) from rfl) (false ◁ t) wall
  have h₂ := goL (show action drum O false = some (true,false,Q) from rfl) (true ◁ false ◁ t) wall
  have h₃ := goL (show action drum Q true = some (true,false,Q) from rfl) (false ◁ t) (dots 1)
  have h₄ := goL (show action drum Q false = some (false,false,P) from rfl) t (dots 2)
  have h₅ := left_run (show action drum P true = some (true,false,P) from rfl)
    q (false ◁ dots p) (false ◁ dots 2)
  have h₆ := goL (show action drum P false = some (false,false,J) from rfl) (dots p) r
  have h₇ : moves drum (west J (dots p) (false ◁ r)) (pos R (dots p) (false ◁ r)) := by
    obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
    exact goR (show action drum J true = some (true,true,R) from rfl)
      (dots j) (false ◁ r)
  have h₈ := goL (show action drum R false = some (true,false,P) from rfl) (dots p) r
  have h₉ := left_run (show action drum P true = some (true,false,P) from rfl) p wall (true ◁ r)
  have hz := reset_head 0 2 (by omega : 1 ≤ p+q-1)
  rw [show p+q-1+2=p+(q+1) by omega,← row_join true p (q+1)] at hz
  unfold Scan.result
  rw [wall_more]
  rw [wall_more] at h₁
  have h₂' : moves drum (pos O (true ◁ false ◁ t) wall) (west Q (true ◁ false ◁ t) (dots 1)) := by
    rw [wall_more] at h₂
    exact h₂
  exact ((((((((h₁.trans h₂').trans h₃).trans h₄).after h₅).trans h₆).trans h₇).trans h₈).after h₉).trans hz

theorem one_round (hp : 3 ≤ p) (hq : 3 ≤ q) :
    searchStep drum count p q := by
  obtain ⟨u,a,hs,hu,hp',_,h₁⟩ := core.leftTest dots (show 2 ≤ p by omega) q
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rw [Nat.add_zero] at hs
    subst u
    have hprime := hp'.mp rfl
    have ho : Odd p := Nat.odd_iff.mpr (hprime.eq_two_or_odd.resolve_left (by omega))
    obtain ⟨v,b,hv,_,hq',_,h₃⟩ := core.detect (q-3) 1 (by omega) (dots p) wall
    rw [show q-3+1+2=q by omega] at hv hq'
    have hh := (h₁.trans (side_second p hq)).trans h₃
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · rw [Nat.add_zero] at hv
      subst v
      exact success hp hq ⟨hprime,hq'.mp rfl⟩ (hh.trans (bothBack hp q))
    exact reject_two hp ho (fun h => hb.ne' (hq'.mpr h.2)) (hh.after (rightBack hp hb hv))
  exact reject_one hp (fun h => ha.ne' (hp'.mpr h)) (h₁.after (leftBack hp ha hs q))

/-- Finite certificate language for a boot trace. Each list stores the
nearest positions first, with implicit zeroes beyond the last entry. -/
abbrev Snapshot := Fin 17 × List Bool × List Bool

def stream : List Bool → Ray
  | [] => wall
  | b::bs => b ◁ stream bs

def expand (x : Snapshot) := pos x.1 (stream x.2.1) (stream x.2.2)

def advance (x : Snapshot) : Option Snapshot :=
  let L := x.2.1
  let R := x.2.2
  (action drum x.1 (R.headD false)).map fun (w,dir,q) =>
    if dir then (q,w::L,R.tail)
    else (q,L.tail,L.headD false :: w :: R.tail)

lemma stream_pop (R : List Bool) : R.headD false ◁ stream R.tail = stream R := by
  cases R with
  | nil => exact wall_more
  | cons _ _ => rfl

lemma advance_sound {x y : Snapshot} (h : advance x = some y) :
    step drum (expand x) = some (expand y) := by
  rcases x with ⟨q,l,r⟩
  unfold advance at h
  dsimp only at h
  cases he : action drum q (r.headD false) with
  | none => rw [he] at h;cases h
  | some a =>
    rcases a with ⟨w,dir,k⟩
    cases dir
    · simp only [he,Option.map_some,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at h
      subst y
      have ht := left_step he (stream l.tail) (stream r.tail) (l.headD false)
      rw [stream_pop,stream_pop] at ht
      exact ht
    simp only [he,Option.map_some,↓reduceIte,Option.some.injEq] at h
    subst y
    have ht := right_step he (stream l) (stream r.tail)
    rw [stream_pop] at ht
    exact ht

def initial : Snapshot := (A,[],[])
def sim : ℕ → Option Snapshot
  | 0 => some initial
  | t+1 => (sim t).bind advance

lemma sim_sound {x : Snapshot} {t : ℕ} (h : sim t = some x) :
    travel drum (blank 0) t = some (expand x) := by
  induction t generalizing x with
  | zero =>
    change some initial = some x at h
    obtain rfl : initial = x := Option.some.inj h
    change some (blank A) = some (pos A wall wall)
    rw [pad]
  | succ t ih =>
    rw [sim] at h
    cases he : sim t with
    | none => simp [he] at h
    | some z =>
      rw [he] at h
      rw [travel_succ,ih he]
      exact advance_sound h

def after58 : Snapshot := (B,[false,false,true,true,false,false],[false,true,true,true])

lemma first_trace : sim 58 = some after58 := by decide +kernel

theorem boot : travel drum (blank 0) 58 = some (count 3 3) := by
  have he : expand after58 = count 3 3 := by
    simp only [expand,after58,count,Scan.pair,dots,stream,wall_more]
    rfl
  rw [← he]
  exact sim_sound first_trace

def stage (i : ℕ) := count (2*i+3) 3

theorem classified (hp : 1 ≤ p) (hu : p ≠ 2) (hq : 3 ≤ q) :
    (gold (p+q) ∧ moves drum (count p q) (count (p+q-1) 3)) ∨
      (¬win p q ∧ ∃ v, reach drum (count p q) (count 1 v)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases he : p=1
    · subst p
      exact Or.inr ⟨by rintro ⟨_,_,_,_,_⟩;omega,q,reach.refl ..⟩
    rcases one_round (by omega : 3 ≤ p) hq with ⟨hw,hg⟩|⟨i,hi,hi',hlt,hw,hg⟩
    · obtain ⟨a,b,_,_,_,ha,hb,hs⟩ := hw
      exact Or.inl ⟨⟨a,b,ha,hb,hs⟩,hg⟩
    rcases ih i hlt hi hi' (q:=p+q-i) (by omega) with ⟨h₁,h₂⟩|⟨hn,v,hv⟩
    · rw [show i+(p+q-i)=p+q by omega] at h₁ h₂
      exact Or.inl ⟨h₁,hg.trans h₂⟩
    exact Or.inr ⟨fun h => hn (hw h),v,hg.toReach.trans hv⟩

theorem round_all (i : ℕ) :
    (gold (2*i+6) ∧ moves drum (stage i) (stage (i+1))) ∨
    (¬gold (2*i+6) ∧ ∃ v, reach drum (stage i) (count 1 v)) := by
  have h := classified (p:=2*i+3) (q:=3) (by omega) (by omega) le_rfl
  rw [show 2*i+3+3=2*i+6 by omega,show 2*i+6-1=2*(i+1)+3 by omega] at h
  rcases h with hh|⟨hw,hv⟩
  · exact Or.inl hh
  refine Or.inr ⟨?_,hv⟩
  intro hg
  exact hw (win_three (by omega) ⟨i+3,by omega⟩ hg)

def view (i : ℕ) := travel drum (blank 0) i
def doubled (i : ℕ) := ∃ j, j < i ∧ view j = view i
def atUnit (i : ℕ) := ∃ v, view i = some (count 1 v)

lemma hit_unit (h : ∃ n, bad n) : ∃ i, atUnit i := by
  by_contra hn
  have all (i : ℕ) : reach drum (blank 0) (stage i) ∧ gold (2*i+6) := by
    induction i with
    | zero =>
      exact ⟨⟨58,boot⟩,⟨3,3,by decide,by decide,rfl⟩⟩
    | succ i ih =>
      have ha := ((round_all i).resolve_right (fun hr => hr.1 ih.2)).2
      have hb := ih.1.trans ha.toReach
      rcases round_all (i+1) with ⟨hg,_⟩|⟨_,v,hv⟩
      · exact ⟨hb,hg⟩
      obtain ⟨t,ht⟩ := hb.trans hv
      exact (hn ⟨t,v,ht⟩).elim
  obtain ⟨n,hb⟩ := h
  obtain ⟨j,rfl,hg⟩ := bad_index hb
  cases j with
  | zero => exact hg ⟨2,2,Nat.prime_two,Nat.prime_two,rfl⟩
  | succ j =>
    rw [show 2*(j+1)+4=2*j+6 by omega] at hg
    exact hg (all j).2

lemma unit_returns (ht : atUnit t) : view (t+2) = view t := by
  obtain ⟨v,hv⟩ := ht
  change travel drum (blank 0) t = some _ at hv
  unfold view
  rw [hv]
  exact splice hv (unit_cycle v)

lemma reduce_time (h : doubled n) (s : ℕ) : ∃ j < n, view s = view j := by
  obtain ⟨j,hj,he⟩ := h
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases lt_or_ge s n with hs|hs
    · exact ⟨s,hs,rfl⟩
    obtain ⟨i,rfl⟩ : ∃ i, s=n+i := ⟨s-n,by omega⟩
    obtain ⟨k,hk,hv⟩ := ih (j+i) (by omega)
    refine ⟨k,hk,?_⟩
    rw [← hv]
    unfold view at *
    rw [travel_add,travel_add,he]

lemma inside {i j : ℕ} (h : i < j) (b : Bool) (R : Ray) : row b j R i = b := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by omega)

lemma edge_cell (i : ℕ) (b : Bool) (R : Ray) : row b i R i = R 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

lemma stage_ne {i j : ℕ} (ht : i < j) : stage i ≠ stage j := by
  intro he
  have h := congrArg (fun x : Cfg 17 => x.2 (Int.negSucc (2*i+3-1))) he
  change row false (2*i+3-1) (true ◁ true ◁ false ◁ wall) (2*i+3-1) =
    row false (2*j+3-1) (true ◁ true ◁ false ◁ wall) (2*i+3-1) at h
  rw [edge_cell,inside (show 2*i+3-1 < 2*j+3-1 by omega)] at h
  exact (by decide : true ≠ false) h

lemma stage_inj : Function.Injective stage := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (stage_ne h he).elim
  · exact h
  exact (stage_ne h he.symm).elim

theorem repeat_bound (h : doubled n) : ∃ u, bad u ∧ u ≤ 2*n+4 := by
  by_contra! he
  have hj (i) (hi : i < n) : moves drum (stage i) (stage (i+1)) := by
    rcases round_all i with ⟨_,hh⟩|⟨hn,_⟩
    · exact hh
    have ht : bad (2*i+6) := bad_iff.mpr ⟨by omega,⟨i+3,by omega⟩,hn⟩
    have := he _ ht
    omega
  have ha (i : Fin (n+1)) : ∃ j : Fin n, view j.val = some (stage i.val) := by
    have hh : i.val ≤ n := by omega
    obtain ⟨s,_,hs⟩ := grow drum stage (n:=i.val) (fun j h => hj j (by omega))
    have ht : view (58+s) = some (stage i.val) := splice (b:=stage 0) boot hs
    obtain ⟨j,hj',hv⟩ := reduce_time h (58+s)
    exact ⟨⟨j,hj'⟩,hv.symm.trans ht⟩
  choose f hf using ha
  have hin : Function.Injective f := by
    intro i j hij
    have hv := hf i
    rw [hij,hf j] at hv
    exact Fin.ext (stage_inj (Option.some.inj hv).symm)
  have hz := Fintype.card_le_of_injective _ hin
  simp at hz

theorem any_return_iff : (∃ t, doubled t) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨n,hn,_⟩ := repeat_bound ht
    exact ⟨n,hn⟩
  intro h
  obtain ⟨t,ht⟩ := hit_unit h
  exact ⟨t+2,t,by omega,(unit_returns ht).symm⟩

theorem two_steps_iff : (∃ t, view (t+2) = view t) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨t,ht⟩
    exact any_return_iff.mp ⟨t+2,t,by omega,ht.symm⟩
  intro h
  obtain ⟨t,ht⟩ := hit_unit h
  exact ⟨t,unit_returns ht⟩

theorem no_stop : ¬ends drum (blank 0) := by
  rintro ⟨_,x,_,hx⟩
  exact total x hx

lemma unit_or_second (ht : atUnit t) {j : ℕ} (hj : t ≤ j) :
    ∃ v, view j = some (count 1 v) ∨ view j = step drum (count 1 v) := by
  obtain ⟨v,hv⟩ := ht
  have hcycle : view (t+2) = view t := unit_returns ⟨v,hv⟩
  refine ⟨v,?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j=t
    · exact Or.inl (h ▸ hv)
    by_cases h' : j=t+1
    · right
      subst j
      unfold view at *
      rw [travel_succ,hv]
      rfl
    obtain ⟨i,rfl⟩ : ∃ i, j=t+2+i := ⟨j-(t+2),by omega⟩
    have hs : view (t+2+i) = view (t+i) := by
      unfold view at *
      rw [travel_add _ _ (t+2) i,hcycle,travel_add _ _ t i]
    rw [hs]
    exact ih _ (by omega) (by omega)

lemma unit_bound (ht : atUnit t) : ∃ n, bad n ∧ n ≤ 2*t+4 := by
  by_contra! he
  have hj (i) (hi : i < t) : moves drum (stage i) (stage (i+1)) := by
    rcases round_all i with ⟨_,hh⟩|⟨hn,_⟩
    · exact hh
    have ht' : bad (2*i+6) := bad_iff.mpr ⟨by omega,⟨i+3,by omega⟩,hn⟩
    have := he _ ht'
    omega
  obtain ⟨s,hs,hh⟩ := grow drum stage hj
  have hu : view (58+s) = some (stage t) := splice (b:=stage 0) boot hh
  obtain ⟨v,hv⟩ := unit_or_second ht (by omega : t ≤ 58+s)
  rw [hu] at hv
  rcases hv with hv|hv
  · have hx := congrArg (fun z : Cfg 17 => z.2 (-1)) (Option.some.inj hv)
    exact (by decide : false ≠ true) hx
  have h := left_step core.bEnd (true ◁ false ◁ wall) (dots v) true
  change some (stage t) = step drum (pos core.B (true ◁ true ◁ false ◁ wall) (false ◁ dots v)) at hv
  rw [h] at hv
  exact (by decide : (B : Fin 17) ≠ M) (congrArg Prod.fst (Option.some.inj hv))

/-- Keep the absolute head position. Equality of two such records means
that the state, every tape cell and the absolute head position coincide. -/
abbrev Record := ℤ × Cfg 17
def stepWithHead (x : Record) : Option Record :=
  (action drum x.2.1 (x.2.2 0)).map fun (b,r,s) =>
    let δ : ℤ := if r then 1 else -1
    (x.1+δ, s, fun i =>
      let j := i+δ
      if j = 0 then b else x.2.2 j)

def record : ℕ → Option Record
  | 0 => some (0,blank 0)
  | i+1 => (record i).bind stepWithHead

lemma forget (t : ℕ) : (record t).map Prod.snd = view t := by
  unfold view
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [record,travel_succ,← ih]
    cases record i with
    | none => rfl
    | some x =>
      change (stepWithHead x).map Prod.snd = step drum x.2
      unfold stepWithHead step action
      simp [Function.comp_def]

lemma physical_at (ht : atUnit t) : record (t+2) = record t := by
  obtain ⟨v,hv⟩ := ht
  rw [← forget] at hv
  cases he : record t with
  | none => rw [he] at hv;cases hv
  | some x =>
    rcases x with ⟨y,z⟩
    rw [he] at hv
    have hz : z = count 1 v := Option.some.inj hv
    subst z
    have hl : stepWithHead (y,count 1 v) =
        some (y + -1,pos M (true ◁ false ◁ wall) (true ◁ false ◁ dots v)) := by
      have ht := left_step core.bEnd (true ◁ false ◁ wall) (dots v) true
      apply congrArg (Option.map (fun z => (y + -1,z))) at ht
      exact ht
    have hr : stepWithHead
        (y + -1,pos M (true ◁ false ◁ wall) (true ◁ false ◁ dots v)) =
        some (y + -1 + 1,count 1 v) := by
      have ht := right_step core.tRight (true ◁ false ◁ wall) (false ◁ dots v)
      apply congrArg (Option.map (fun z => (y + -1 + 1,z))) at ht
      exact ht
    rw [record,record,he,Option.bind_some,hl,Option.bind_some,hr]
    rw [show y + -1 + 1 = y by omega]

theorem full_repeat_iff :
    (∃ i j : ℕ, i < j ∧ record i = record j) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨i,j,hij,he⟩
    apply any_return_iff.mp
    exact ⟨j,i,hij,by rw [← forget,← forget,he]⟩
  intro h
  obtain ⟨t,ht⟩ := hit_unit h
  exact ⟨t,t+2,by omega,(physical_at ht).symm⟩

theorem physical_two_iff : (∃ i : ℕ, record (i+2) = record i) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨i,he⟩
    exact full_repeat_iff.mp ⟨i,i+2,by omega,he.symm⟩
  intro h
  obtain ⟨i,hi⟩ := hit_unit h
  exact ⟨i,physical_at hi⟩

lemma period_range (ht : view (t+2) = view t) (hj : t ≤ n) :
    view n = view t ∨ view n = view (t+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=t
    · exact Or.inl (congrArg view h)
    by_cases h' : n=t+1
    · exact Or.inr (congrArg view h')
    obtain ⟨s,rfl⟩ : ∃ s, n=t+2+s := ⟨n-(t+2),by omega⟩
    have he : view (t+2+s) = view (t+s) := by
      unfold view at *
      rw [travel_add _ _ (t+2) s,ht,travel_add _ _ t s]
    rw [he]
    exact ih _ (by omega) (by omega)

theorem physical_bound (ht : record (t+2)=record t) :
    ∃ n, bad n ∧ n ≤ 2*t+4 := by
  have hp : view (t+2)=view t := by rw [← forget,← forget,ht]
  by_contra! he
  let k := max t 2
  have hk : t ≤ k ∧ 2 ≤ k := ⟨le_max_left ..,le_max_right ..⟩
  have hw (i : ℕ) (hi : i < k) : gold (2*i+6) := by
    rcases lt_or_ge i t with h|h
    · by_contra hh
      have hbad : bad (2*i+6) := bad_iff.mpr ⟨by omega,⟨i+3,by omega⟩,hh⟩
      have := he _ hbad
      omega
    have hn : i=0 ∨ i=1 := by unfold k at hi;omega
    rcases hn with rfl|rfl
    · exact ⟨3,3,by decide,by decide,rfl⟩
    exact ⟨3,5,by decide,by decide,rfl⟩
  have ha (i : ℕ) (hi : i ≤ k) (hs : k ≤ i+2) :
      some (stage i) = view t ∨ some (stage i) = view (t+1) := by
    obtain ⟨s,hs',hg⟩ := grow drum stage (n:=i) (fun j hj =>
      ((round_all j).resolve_right (fun h => h.1 (hw j (by omega)))).2)
    have hu : view (58+s) = some (stage i) := splice (b:=stage 0) boot hg
    rw [← hu]
    exact period_range hp (by omega)
  have h₀ := ha k le_rfl (by omega)
  have h₁ := ha (k-1) (by omega) (by omega)
  have h₂ := ha (k-2) (by omega) (by omega)
  have ha₁ : (some (stage (k-2))) ≠ some (stage (k-1)) :=
    fun h => stage_ne (by omega) (Option.some.inj h)
  have ha₂ : (some (stage (k-1))) ≠ some (stage k) :=
    fun h => stage_ne (by omega) (Option.some.inj h)
  have ha₃ : (some (stage (k-2))) ≠ some (stage k) :=
    fun h => stage_ne (by omega) (Option.some.inj h)
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> first
    | exact ha₁ (h₂.trans h₁.symm)
    | exact ha₂ (h₁.trans h₀.symm)
    | exact ha₃ (h₂.trans h₀.symm)

theorem physical_certificate :
    ((∃ t : ℕ, record (t+2) = record t) ↔ ∃ n, bad n) ∧
    (∀ t : ℕ, record (t+2) = record t → ∃ n, bad n ∧ n ≤ 2*t+4) :=
  ⟨physical_two_iff,fun _ ht => physical_bound ht⟩

#print axioms G018Sweep.Loop.total
#print axioms G018Sweep.Loop.unit_cycle
#print axioms G018Sweep.Loop.one_round
#print axioms G018Sweep.Loop.first_trace
#print axioms G018Sweep.Loop.boot
#print axioms G018Sweep.Loop.round_all
#print axioms G018Sweep.Loop.hit_unit
#print axioms G018Sweep.Loop.stage_inj
#print axioms G018Sweep.Loop.repeat_bound
#print axioms G018Sweep.Loop.any_return_iff
#print axioms G018Sweep.Loop.two_steps_iff
#print axioms G018Sweep.Loop.no_stop
#print axioms G018Sweep.Loop.unit_bound
#print axioms G018Sweep.Loop.physical_at
#print axioms G018Sweep.Loop.full_repeat_iff
#print axioms G018Sweep.Loop.physical_two_iff
#print axioms G018Sweep.Loop.physical_bound
#print axioms G018Sweep.Loop.physical_certificate

end
end Loop
end G018Sweep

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
