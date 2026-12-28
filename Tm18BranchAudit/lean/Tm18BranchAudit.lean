import Mathlib

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0, included in the repository LICENSE.

The symbolic primality test and outer-controller proofs below are adapted from
Teruhashisama's formalization, with Gemini-neon assistance, in Google DeepMind's
Cryptids (Goldbach19.lean, Machines.lean, ErdosTernary14.lean, and Goldbach21.lean),
revision e525a72eafd243c034206e4a1ac2220f63661518.
https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518

The primality kernel is adapted from the project proof
Conjectures.Goldbach.TmGoldbach19PrimePairStep. This local version changes
the state space and verifies an modified 18-state controller. It supplies a
step-by-step interpretation of the trimmed tapes as functions on the integers,
and relates the divisor test to Mathlib's Nat.Prime.
-/

namespace Goldbach18Search

open Turing (Dir)

/-- Predicate that a `List Γ` has no trailing blank (`default`) symbol. -/
def ListBlank.IsTrimmed {Γ : Type*} [Inhabited Γ] : List Γ → Prop
  | [] => True
  | [a] => a ≠ default
  | _ :: b :: xs => ListBlank.IsTrimmed (b :: xs)

/-- Prepend `a` onto a blank-trimmed `List Γ`, dropping `a` iff `a = default` on `[]`. -/
def ListBlank.trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) : List Γ → List Γ
  | [] => if a = default then [] else [a]
  | b :: xs => a :: b :: xs

/-- Half-tape of a Turing machine, represented concretely as a `List Γ` in canonical blank-trimmed
normal form (no trailing `default` symbols) so `ListBlank`, `Tape`, and `Halts` require zero
axioms (`Quot`, `Quot.sound`, `propext`, and `Classical.choice` are all avoided). -/
structure ListBlank (Γ : Type*) [Inhabited Γ] where
  ofTrimmed ::
  toList : List Γ
  isTrimmed : ListBlank.IsTrimmed toList

instance ListBlank.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (ListBlank Γ) :=
  ⟨⟨[], trivial⟩⟩

/-- Head symbol of a `ListBlank`. -/
def ListBlank.head {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : Γ :=
  l.toList.headI

theorem ListBlank.isTrimmed_tail {Γ : Type*} [Inhabited Γ] {l : List Γ} :
    ListBlank.IsTrimmed l → ListBlank.IsTrimmed l.tail :=
  List.casesOn (motive := fun xs => ListBlank.IsTrimmed xs → ListBlank.IsTrimmed xs.tail) l
    (fun _ => trivial)
    (fun a tl =>
      List.casesOn (motive := fun ys => ListBlank.IsTrimmed (a :: ys) → ListBlank.IsTrimmed ys) tl
        (fun _ => trivial)
        (fun _ _ h => h))

/-- Tail of a `ListBlank`. -/
def ListBlank.tail {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : ListBlank Γ :=
  ⟨l.toList.tail, ListBlank.isTrimmed_tail l.isTrimmed⟩

theorem ListBlank.isTrimmed_trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    {l : List Γ} : ListBlank.IsTrimmed l → ListBlank.IsTrimmed (ListBlank.trimCons a l) :=
  List.casesOn (motive := fun xs =>
      ListBlank.IsTrimmed xs → ListBlank.IsTrimmed (ListBlank.trimCons a xs)) l
    (fun _ => by
      change ListBlank.IsTrimmed (if a = default then [] else [a])
      by_cases h : a = default
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact h)
    (fun b tl =>
      List.casesOn (motive := fun ys =>
          ListBlank.IsTrimmed (b :: ys) → ListBlank.IsTrimmed (a :: b :: ys)) tl
        (fun h => h)
        (fun _ _ h => h))

/-- Prepend a symbol onto a `ListBlank`. -/
def ListBlank.cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) (l : ListBlank Γ) :
    ListBlank Γ :=
  ⟨ListBlank.trimCons a l.toList, ListBlank.isTrimmed_trimCons a l.isTrimmed⟩

/-- Prepend a finite `List` of symbols onto a `ListBlank`. -/
@[simp]
def ListBlank.append {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] :
    List Γ → ListBlank Γ → ListBlank Γ
  | [], L => L
  | a :: l, L => ListBlank.cons a (ListBlank.append l L)

/-- Canonical map turning a `List Γ` into a `ListBlank Γ` by trimming trailing blanks. -/
def ListBlank.mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) : ListBlank Γ :=
  ListBlank.append l default

/-- Bidirectional Turing machine tape over alphabet `Γ`. -/
structure Tape (Γ : Type*) [Inhabited Γ] where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ

instance Tape.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (Tape Γ) :=
  ⟨⟨default, default, default⟩⟩

/-- Shift the tape in response to a head movement `Dir.left` or `Dir.right`. -/
def Tape.move {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] : Dir → Tape Γ → Tape Γ
  | Dir.left, ⟨a, L, R⟩ => ⟨L.head, L.tail, R.cons a⟩
  | Dir.right, ⟨a, L, R⟩ => ⟨R.head, L.cons a, R.tail⟩

/-- Replace the symbol under the head. -/
def Tape.write {Γ : Type*} [Inhabited Γ] (b : Γ) (T : Tape Γ) : Tape Γ :=
  { T with head := b }

/-- Construct a tape from a left half-tape and an inclusive right half-tape. -/
def Tape.mk' {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) : Tape Γ :=
  ⟨R.head, L, R.tail⟩

/-- A transition table: for a state and the symbol under the head, either the
symbol to write, the direction to move and the state to enter, or `none` to
halt. -/
structure Machine (states symbols : ℕ) where
  transition : Fin states → Fin symbols → Option (Fin symbols × Dir × Fin states)

variable {states symbols : ℕ} [NeZero states] [NeZero symbols]

/-- A configuration: the current state and the tape, whose `head` is the
symbol under the head. -/
structure Cfg (states symbols : ℕ) [NeZero symbols] where
  state : Fin states
  tape : Tape (Fin symbols)

/-- One step, or `none` when the transition is missing. -/
def step (M : Machine states symbols) : Cfg states symbols → Option (Cfg states symbols)
  | ⟨q, T⟩ => (M.transition q T.head).map fun ⟨a, d, q'⟩ => ⟨q', (T.write a).move d⟩

theorem ListBlank.ext {Γ : Type*} [Inhabited Γ] {l₁ l₂ : ListBlank Γ}
    (h : l₁.toList = l₂.toList) : l₁ = l₂ := by
  cases l₁; cases l₂; cases h; rfl

@[simp]
theorem ListBlank.cons_default_default {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] :
    (default : ListBlank Γ).cons default = default := by
  apply ListBlank.ext
  exact ite_eq_left rfl

@[simp]
theorem ListBlank.head_cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    (l : ListBlank Γ) : (l.cons a).head = a := by
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · change (if a = default then [] else [a]).headI = a
    by_cases h : a = default
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]; rfl
  · rfl

@[simp]
theorem ListBlank.tail_cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    (l : ListBlank Γ) : (l.cons a).tail = l := by
  apply ListBlank.ext
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · change (if a = default then [] else [a]).tail = []
    by_cases h : a = default
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; rfl
  · rfl

@[simp]
theorem ListBlank.cons_head_tail {Γ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (l : ListBlank Γ) : l.tail.cons l.head = l := by
  apply ListBlank.ext
  rcases l with ⟨_ | ⟨a, _ | ⟨b, xs⟩⟩, h⟩
  · exact ite_eq_left rfl
  · exact ite_eq_right h
  · rfl

@[simp]
theorem ListBlank.cons_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) (l : List Γ) :
    ListBlank.cons a (ListBlank.mk l) = ListBlank.mk (a :: l) :=
  rfl

@[simp]
theorem ListBlank.head_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) :
    ListBlank.head (ListBlank.mk l) = l.headI := by
  cases l with
  | nil => rfl
  | cons a xs => exact ListBlank.head_cons a (ListBlank.mk xs)

@[simp]
theorem ListBlank.tail_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) :
    ListBlank.tail (ListBlank.mk l) = ListBlank.mk l.tail := by
  cases l with
  | nil => rfl
  | cons a xs => exact ListBlank.tail_cons a (ListBlank.mk xs)

@[simp]
theorem Tape.write_self {Γ : Type*} [Inhabited Γ] : ∀ T : Tape Γ, T.write T.1 = T
  | ⟨_, _, _⟩ => rfl

@[simp]
theorem Tape.write_mk {Γ : Type*} [Inhabited Γ] (a b : Γ) (L R : ListBlank Γ) :
    (Tape.mk a L R).write b = Tape.mk b L R :=
  rfl

@[simp]
theorem Tape.mk'_left {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) : (Tape.mk' L R).left = L :=
  rfl

@[simp]
theorem Tape.mk'_head {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) :
    (Tape.mk' L R).head = R.head :=
  rfl

@[simp]
theorem Tape.mk'_right {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) :
    (Tape.mk' L R).right = R.tail :=
  rfl

/-- The `n`-th symbol of a `ListBlank`. -/
def ListBlank.nth {Γ : Type*} [Inhabited Γ] : ListBlank Γ → ℕ → Γ
  | l, 0 => l.head
  | l, n + 1 => l.tail.nth n

@[simp]
theorem ListBlank.nth_zero {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : l.nth 0 = l.head :=
  rfl

@[simp]
theorem ListBlank.nth_succ {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) (n : ℕ) :
    l.nth (n + 1) = l.tail.nth n :=
  rfl

theorem ListBlank.append_assoc {Γ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (l₁ l₂ : List Γ) (l₃ : ListBlank Γ) :
    ListBlank.append (l₁ ++ l₂) l₃ = ListBlank.append l₁ (ListBlank.append l₂ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons a xs ih => exact congrArg (ListBlank.cons a) ih

private abbrev FlatMove (k : ℕ) := Bool × Bool × Fin k
private abbrev FlatMachine (k : ℕ) := Fin k → Option (FlatMove k) × Option (FlatMove k)
private abbrev FlatCfg (k : ℕ) := Fin k × (ℤ → Bool)

private def table : FlatMachine 18 := ![
  (some (true, false, 10), some (true, false, 0)),
  (some (false, true, 12), some (false, false, 1)),
  (none, some (true, true, 3)),
  (some (false, true, 14), some (false, false, 4)),
  (some (false, false, 14), some (true, false, 13)),
  (some (true, true, 12), some (false, false, 5)),
  (some (true, true, 6), some (false, true, 7)),
  (some (true, true, 8), some (true, true, 7)),
  (some (false, false, 0), some (false, false, 11)),
  (some (true, true, 14), some (true, true, 2)),
  (some (true, true, 15), some (true, true, 9)),
  (some (true, false, 5), some (true, false, 11)),
  (some (false, true, 6), some (true, false, 1)),
  (some (false, false, 1), some (false, false, 13)),
  (some (true, false, 16), some (false, true, 9)),
  (some (false, true, 3), some (true, true, 15)),
  (some (false, true, 3), some (true, false, 17)),
  (some (false, false, 16), some (true, false, 17))]

private def readBit (a : Fin 2) : Bool := decide (a = 1)
private def symbol (b : Bool) : Fin 2 := if b then 1 else 0
private def direction (r : Bool) : Dir := if r then .right else .left
private def shift (r : Bool) : ℤ := if r then 1 else -1

private def flatAction (q : Fin 18) (b : Bool) : Option (FlatMove 18) :=
  if b then (table q).2 else (table q).1

private def liftMove : FlatMove 18 → Fin 2 × Dir × Fin 18
  | (b,r,q) => (symbol b, direction r, q)

private def goldbach18 : Machine 18 2 := ⟨fun q a => (flatAction q (readBit a)).map liftMove⟩

private def flatWrite (t : ℤ → Bool) : FlatMove 18 → FlatCfg 18
  | (b,r,q) => (q, fun i => let j := i + shift r; if j = 0 then b else t j)

private def flatStep (c : FlatCfg 18) : Option (FlatCfg 18) :=
  (flatAction c.1 (c.2 0)).map (flatWrite c.2)

private def iter {α : Type} (f : α → Option α) (c : α) (n : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some c) (fun _ prev => prev.bind f) n

private def nSteps {Q : ℕ} [NeZero Q] (m : Machine Q 2) (n : ℕ) (c : Cfg Q 2) : Option (Cfg Q 2) :=
  iter (step m) c n

private theorem step_one {Q : ℕ} [NeZero Q] {m : Machine Q 2} {a b : Cfg Q 2}
    (h : step m a = some b) : nSteps m 1 a = some b := h

private theorem nSteps_bind_eq {Q : ℕ} [NeZero Q] {M : Machine Q 2} {m n : ℕ} {a b c : Cfg Q 2}
    (h : nSteps M m a = some b) (h' : nSteps M n b = some c) : nSteps M (m+n) a = some c := by
  have hs : ∀ r, nSteps M (m+r) a = nSteps M r b := by
    intro r
    induction r with
    | zero => exact h
    | succ r ih =>
      change (nSteps M (m+r) a).bind (step M) = (nSteps M r b).bind (step M)
      rw [ih]
  exact (hs n).trans h'

private def B0 : ListBlank (Fin 2) := ListBlank.mk []
private theorem B0_cons_zero : B0.cons 0 = B0 := rfl
@[simp] private theorem blank_head : (ListBlank.mk ([] : List (Fin 2))).head = 0 := rfl
@[simp] private theorem blank_tail : (ListBlank.mk ([] : List (Fin 2))).tail = ListBlank.mk ([] : List (Fin 2)) := rfl
private def leftTape (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head,L.tail,R⟩

/-- `k` ones followed by `L`. -/
def ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 1) L

theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) := by
  rw [ones, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) := by
  rw [ones, List.replicate_add, ListBlank.append_assoc]
  rfl

private def NoFactorFrom (k p : ℕ) : Prop := ∀ d, k+2 ≤ d → d < p → ¬ d ∣ p
private def IsPrime (p : ℕ) : Prop := 2 ≤ p ∧ NoFactorFrom 0 p

/-! ### Tape Helpers & Positive-Step Reachability -/

private def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

private theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl

private theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

private theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros_zero]
  | succ a ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

private theorem zeros_succ_right (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

private theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl

private theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

private theorem mk'_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    leftTape (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [leftTape, ListBlank.head_cons, ListBlank.tail_cons]

private theorem stepR {q q' : Fin 18} {a b : Fin 2}
    (h : goldbach18.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach18 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 18} {a b : Fin 2}
    (h : goldbach18.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step goldbach18 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', leftTape L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, nSteps goldbach18 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps goldbach18 s c₁ = some c₂

private theorem reach_refl (c : Cfg 18 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 18 2} (h : step goldbach18 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 18 2} (h : step goldbach18 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 18 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 18 2} (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) :
    ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 18 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_to_reach {c₁ c₂ : Cfg 18 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

/-! ### Single-State Scanning Lemmas -/

private theorem scanL_q13_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨13, leftTape (ones k L) R⟩ ⟨13, leftTape L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 13) (q' := 13) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q1_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨1, leftTape (ones k L) R⟩ ⟨1, leftTape L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 1) (q' := 1) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q5_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨5, leftTape (ones k L) R⟩ ⟨5, leftTape L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL (q := 5) (q' := 5) (a := 1) (b := 0) rfl _ _))
      (ih (R.cons 0))

private theorem scanL_q11_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨11, leftTape (ones k L) R⟩ ⟨11, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 11) (q' := 11) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanL_q0_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨0, leftTape (ones k L) R⟩ ⟨0, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem scanR_q6_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨6, Tape.mk' L (zeros k R)⟩ ⟨6, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 6) (q' := 6) (a := 0) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q7_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨7, Tape.mk' L (ones k R)⟩ ⟨7, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 7) (q' := 7) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

private theorem scanR_q15_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨15, Tape.mk' L (ones k R)⟩ ⟨15, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR (q := 15) (q' := 15) (a := 1) (b := 1) rfl _ _))
      (ih (L.cons 1))

/-! ### 14-State Single-Zero-Safe Primality Kernel -/

private def entryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨14, ⟨1, L.cons 0, ones p (R.cons 0)⟩⟩

private def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨3, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨12, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

private def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨14, Tape.mk' ((ones p ((L.cons 0).cons 0)).cons 0) R⟩

private def compExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 18 2 :=
  ⟨15, ⟨0, ones (p + 1) (L.cons 0), R⟩⟩

private theorem entry_to_stage3 (p' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg (p' + 2) L R) (stage3Cfg 0 2 p' L R) := by
  have h1 := stepR (q := 14) (q' := 9) (a := 1) (b := 0) rfl (L.cons 0)
    (((ones p' (R.cons 0)).cons 1).cons 1)
  rw [mk'_cons] at h1
  have h2 := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl ((L.cons 0).cons 0)
    ((ones p' (R.cons 0)).cons 1)
  rw [mk'_cons] at h2
  have h3 := stepR (q := 2) (q' := 3) (a := 1) (b := 1) rfl (((L.cons 0).cons 0).cons 1)
    (ones p' (R.cons 0))
  exact reachPos_trans (reachPos_one h1) (reachPos_trans (reachPos_one h2) (reachPos_one h3))

private theorem stage3_prime_exit (p : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg 0 p 0 L R) (primeExitCfg p L R) := by
  unfold stage3Cfg primeExitCfg
  rw [ones_zero, ones_zero, mk'_cons]
  exact reachPos_one (stepR (q := 3) (q' := 14) (a := 0) (b := 0) rfl _ _)

private theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  let L0 := (ones a (L.cons 0)).cons 0
  let R0 := ones r' (R.cons 0)
  have h1 : step goldbach18 (stage3Cfg a (b + 2) (r' + 1) L R) =
      some ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage3Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 3) (q' := 4) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step goldbach18 ⟨4, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨13, leftTape (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 4) (q' := 13) (a := 1) (b := 1) rfl _ _
  have h3 := scanL_q13_1 (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step goldbach18 ⟨13, leftTape L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨1, leftTape (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]
    rw [mkL_cons]
    exact stepL (q := 13) (q' := 1) (a := 0) (b := 0) rfl _ _
  have h5 := scanL_q1_1 a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add, show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step goldbach18
        ⟨1, leftTape (L.cons 0) (zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0))⟩ =
      some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    rw [mkL_cons, hS]
    have hs := stepR (q := 1) (q' := 12) (a := 0) (b := 0) rfl L
      ((zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3
      (reach_trans (reach_one h4) (reach_trans h5 (reach_one h6)))))

private theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨5, leftTape (ones v ((ones u (L.cons 0)).cons 0))
        (ones (m + 2) ((ones q' (R.cons 0)).cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let Rq := (ones q' (R.cons 0)).cons 0
  let Rq1 := ((ones q' (R.cons 0)).cons 1).cons 0
  have h1 : step goldbach18 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m Rq1).cons 1)
  have h3 : step goldbach18 ⟨6, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) Rq1
  have h5 : step goldbach18 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach18
        ⟨8, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨11, leftTape (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 8) (q' := 11) (a := 1) (b := 0) rfl _ _
  have h7 := scanL_q11_1 (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step goldbach18 ⟨11, leftTape ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
      some ⟨5, leftTape (ones v Lu) (ones (m + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 11) (q' := 5) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := ones (m + 2) ((ones q' (R.cons 0)).cons 0)
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := scanL_q5_1 (v' + 1) ((ones u (L.cons 0)).cons 0) Rtail
  have h3 : step goldbach18 ⟨5, leftTape ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
      some (kernelCfg (u + 1) v' (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 5) (q' := 12) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((zeros v' Rtail).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans h2 (reach_one h3))

private theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := (ones q' (R.cons 0)).cons 0
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  have h2 : step goldbach18 ⟨5, leftTape ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 5) (q' := 12) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach18 ⟨12, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨1, leftTape (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 12) (q' := 1) (a := 1) (b := 1) rfl _ _
  have h4 := scanL_q1_1 (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step goldbach18 ⟨1, leftTape (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 1) (q' := 12) (a := 0) (b := 0) rfl
      L ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨10, leftTape (ones v ((ones u (L.cons 0)).cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step goldbach18 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨6, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 12) (q' := 6) (a := 0) (b := 0) rfl _ _
  have h2 := scanR_q6_0 v Lu ((ones m R00).cons 1)
  have h3 : step goldbach18 ⟨6, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨7, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h4 := scanR_q7_1 m ((ones v Lu).cons 0) R00
  have h5 : step goldbach18 ⟨7, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]
    rw [mk'_cons]
    have hs := stepR (q := 7) (q' := 8) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step goldbach18 ⟨8, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨0, leftTape (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 8) (q' := 0) (a := 0) (b := 0) rfl _ _
  have h7 := scanL_q0_1 (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step goldbach18 ⟨0, leftTape ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
      some ⟨10, leftTape (ones v Lu) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 0) (q' := 10) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) 0 L R) (compExitCfg (u + m + 2) L R) := by
  have h1 := kernel_sweep_q_zero u 0 m L R
  have h2 : step goldbach18 ⟨10, leftTape ((ones u (L.cons 0)).cons 0) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨15, Tape.mk' (ones (u + 1) (L.cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepR (q := 10) (q' := 15) (a := 0) (b := 1) rfl _ _
  have h3 := scanR_q15_1 (m + 2) (ones (u + 1) (L.cons 0)) (R.cons 0)
  have hEq : (⟨15, Tape.mk' (ones (m + 2) (ones (u + 1) (L.cons 0))) (R.cons 0)⟩ : Cfg 18 2) =
      compExitCfg (u + m + 2) L R := by
    unfold compExitCfg
    rw [mk'_cons, ← ones_add, show m + 2 + (u + 1) = u + m + 2 + 1 by omega]
  rw [hEq] at h3
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) h3)

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step goldbach18 ⟨10, leftTape (ones (v' + 1) Lu) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 10) (q' := 9) (a := 1) (b := 1) rfl
      (ones v' Lu) (((ones m (R.cons 0)).cons 1).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step goldbach18 ⟨9, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ =
      some ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 9) (q' := 2) (a := 1) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step goldbach18 ⟨2, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
      some (stage3Cfg u (v' + 3) m L R) :=
    stepR (q := 2) (q' := 3) (a := 1) (b := 1) rfl _ _
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

private theorem not_dvd_of_rem {d k r : ℕ} (hr1 : 0 < r) (hr2 : r < d) :
    ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  rcases Nat.lt_or_ge k q with hlt | hge
  · have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at h1
    omega
  · have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_comm d k] at h2
    omega

private theorem kernel_loop (q : ℕ) :
    ∀ (u v m k d p : ℕ) (L R : ListBlank (Fin 2)),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → ReachPos (kernelCfg u v (m + 1) q L R) (compExitCfg p L R)) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachPos (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hp : p = u + m + 2 := by omega
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _
        rw [hp]
        exact kernel_finish_dvd u m L R
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, fun hdp => by omega, ?_⟩
        rw [show p - (d + 1) = m by omega]
        exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩

private theorem stage3_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      (NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (primeExitCfg p L R)) ∧
      (¬ NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (compExitCfg p L R)) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _
      rw [ha, hbp]
      exact stage3_prime_exit p L R
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d (by omega) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnf' : NoFactorFrom (d + 1 - 2) p := fun x hx1 hx2 => hnf x (by omega) hx2
      exact reachPos_trans henter (reachPos_trans hnext (hrec.1 hnf'))
    · intro hnf
      by_cases hd : d ∣ p
      · exact reachPos_trans henter (hker.1 hd)
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ NoFactorFrom (d + 1 - 2) p := by
          intro hall
          apply hnf
          intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        exact reachPos_trans henter (reachPos_trans hnext (hrec.2 hnf'))

private theorem kernel_prime {p : ℕ} (hp : IsPrime p) (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnf⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hnf
  exact reachPos_trans h1 h2

private theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p)
    (L R : ListBlank (Fin 2)) :
    ReachPos (entryCfg p L R) (compExitCfg p L R) := by
  have hnf : ¬ NoFactorFrom 0 p := fun h => hnp ⟨hp2, h⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnf
  exact reachPos_trans h1 h2

/-! ### Entry configuration for the candidate controller -/

private def pairCfg (p q : ℕ) : Cfg 18 2 :=
  entryCfg p B0 (ones (q + 1) B0)

-- The 18-state candidate has a two-block return sweep. Q and R
-- move left over ones. R skips a single zero. Q turns on the second zero.
private theorem sweepR (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨17, leftTape (ones k L) R⟩ ⟨17, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL (q := 17) (q' := 17) (a := 1) (b := 1) rfl _ _))
      (ih (R.cons 1))

private theorem crossQ (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨16, leftTape (ones (k+1) (L.cons 0)) R⟩
      ⟨16, leftTape L ((ones (k+1) R).cons 0)⟩ := by
  rw [ones_succ, mkL_cons, ones_succ']
  refine reach_trans (reach_one (stepL (q:=16) (q':=17) (a:=1) (b:=1) rfl _ _)) ?_
  refine reach_trans (sweepR k _ _) ?_
  rw [mkL_cons]
  exact reach_one (stepL (q:=17) (q':=16) (a:=0) (b:=0) rfl _ _)

private theorem returnQ (k : ℕ) (R : ListBlank (Fin 2)) :
    Reach ⟨16, leftTape (ones (k+1) B0) R⟩
      ⟨14, Tape.mk' B0 (ones (k+1) R)⟩ := by
  have a := crossQ k B0 R
  rw [B0_cons_zero] at a
  refine reach_trans a ?_
  have h0 : leftTape B0 ((ones (k+1) R).cons 0) =
      Tape.mk 0 B0 ((ones (k+1) R).cons 0) := rfl
  rw [h0]
  refine reach_trans (reach_one (stepR (q:=16) (q':=3) (a:=0) (b:=0) rfl _ _)) ?_
  rw [mk'_cons,B0_cons_zero]
  exact reach_one (stepR (q:=3) (q':=14) (a:=0) (b:=0) rfl _ _)

private theorem pc (L R : ListBlank (Fin 2)) :
    Reach ⟨15, ⟨0, L.cons 1, R.cons 1⟩⟩
      ⟨16, leftTape L (((R.cons 1).cons 1).cons 0)⟩ := by
  refine reach_trans (reach_one (stepR (q:=15) (q':=3) (a:=0) (b:=0) rfl _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL (q:=3) (q':=4) (a:=1) (b:=0) rfl _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL (q:=4) (q':=14) (a:=0) (b:=0) rfl _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepR (q:=14) (q':=9) (a:=1) (b:=0) rfl _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepR (q:=9) (q':=14) (a:=0) (b:=1) rfl _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL (q:=14) (q':=16) (a:=0) (b:=1) rfl _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL (q:=16) (q':=17) (a:=1) (b:=1) rfl _ _)) ?_
  rw [mkL_cons]
  exact reach_one (stepL (q:=17) (q':=16) (a:=0) (b:=0) rfl _ _)

private theorem qc (L : ListBlank (Fin 2)) :
    Reach ⟨15, ⟨0,L,B0⟩⟩ ⟨16, leftTape L (B0.cons 1)⟩ := by
  have hz (l : ListBlank (Fin 2)) : Tape.mk' l B0 = ⟨0,l,B0⟩ := rfl
  refine reach_trans (reach_one (stepR (q:=15) (q':=3) (a:=0) (b:=0) rfl _ _)) ?_
  rw [hz]
  refine reach_trans (reach_one (stepR (q:=3) (q':=14) (a:=0) (b:=0) rfl _ _)) ?_
  rw [hz]
  refine reach_trans (reach_one (stepL (q:=14) (q':=16) (a:=0) (b:=1) rfl _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepR (q:=16) (q':=3) (a:=0) (b:=0) rfl _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL (q:=3) (q':=4) (a:=1) (b:=0) rfl _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL (q:=4) (q':=14) (a:=0) (b:=0) rfl _ _)) ?_
  rw [mkL_cons, B0_cons_zero]
  exact reach_one (stepL (q:=14) (q':=16) (a:=0) (b:=1) rfl _ _)

private theorem headPair (p q : ℕ) :
    (⟨14, Tape.mk' B0 (ones (p+1) ((ones (q+1) B0).cons 0))⟩ : Cfg 18 2) =
    pairCfg p q := by
  rw [ones_succ, mk'_cons]
  unfold pairCfg entryCfg
  rw [B0_cons_zero]

private theorem pairLeft {p q : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p) :
    ReachPos (pairCfg p q) (pairCfg (p-1) (q+1)) := by
  have a := kernel_composite hp2 hnp B0 (ones (q+1) B0)
  obtain ⟨n,rfl⟩ : ∃ n, p=n+2 := ⟨p-2,by omega⟩
  refine reachPos_trans_reach a ?_
  unfold compExitCfg
  rw [B0_cons_zero, ones_succ (n+2), ones_succ q]
  refine reach_trans (pc _ _) ?_
  rw [show n+2-1=n+1 by omega, ← headPair]
  exact returnQ (n+1) ((ones (q+2) B0).cons 0)

private theorem pair_p_prime_to_q {p q : ℕ} (hp : IsPrime p) :
    ReachPos (pairCfg p q) (entryCfg q (ones p B0) B0) := by
  have h1 := kernel_prime hp B0 (ones (q + 1) B0)
  have hEq : primeExitCfg p B0 (ones (q + 1) B0) = entryCfg q (ones p B0) B0 := by
    unfold primeExitCfg entryCfg
    rw [ones_succ, mk'_cons, B0_cons_zero, B0_cons_zero]
  rw [hEq] at h1
  exact h1

private theorem pairRight {p q : ℕ} (hp : IsPrime p) (hq2 : 2 ≤ q) (hnq : ¬ IsPrime q) :
    ReachPos (pairCfg p q) (pairCfg (p-1) (q+1)) := by
  have a := pair_p_prime_to_q (q:=q) hp
  have b := kernel_composite hq2 hnq (ones p B0) B0
  refine reachPos_trans_reach (reachPos_trans a b) ?_
  unfold compExitCfg
  refine reach_trans (qc _) ?_
  refine reach_trans (crossQ q _ _) ?_
  rw [← ones_succ' (q+1), ← headPair, Nat.sub_add_cancel (show 1 ≤ p from le_trans (by decide) hp.1)]
  obtain ⟨n,rfl⟩ : ∃ n, p=n+1 := ⟨p-1,by have := hp.1;omega⟩
  exact returnQ n ((ones (q+2) B0).cons 0)

private def look (t : Tape (Fin 2)) : ℤ → Fin 2
  | .ofNat 0 => t.head
  | .ofNat (n+1) => t.right.nth n
  | .negSucc n => t.left.nth n

private theorem look_left (t : Tape (Fin 2)) (i : ℤ) :
    look (t.move .left) i = look t (i + (-1)) := by
  cases t with
  | mk a l r =>
    cases i with
    | negSucc n =>
      rw [show Int.negSucc n + (-1) = Int.negSucc (n+1) by omega]; rfl
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.ofNat (n+1) + (-1) = Int.ofNat n by
          change ((n+1 : ℕ) : ℤ) + (-1) = (n : ℤ)
          push_cast; ring]
        cases n with
        | zero => exact ListBlank.head_cons _ _
        | succ k =>
          change ((r.cons a).tail).nth k = r.nth k
          rw [ListBlank.tail_cons]

private theorem look_right (t : Tape (Fin 2)) (i : ℤ) :
    look (t.move .right) i = look t (i + 1) := by
  cases t with
  | mk a l r =>
    cases i with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by
        change (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ)
        push_cast; ring]
      cases n <;> rfl
    | negSucc n =>
      cases n with
      | zero => exact ListBlank.head_cons _ _
      | succ k =>
        rw [show Int.negSucc (k+1) + 1 = Int.negSucc k by omega]
        change ((l.cons a).tail).nth k = l.nth k
        rw [ListBlank.tail_cons]

private theorem look_move (t : Tape (Fin 2)) (r : Bool) (i : ℤ) :
    look (t.move (direction r)) i = look t (i+shift r) := by
  cases r
  · exact look_left t i
  · exact look_right t i

private theorem look_write (t : Tape (Fin 2)) (b : Fin 2) (i : ℤ) :
    look (t.write b) i = if i = 0 then b else look t i := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem bit_symbol (b : Bool) : readBit (symbol b) = b := by cases b <;> decide
private theorem bit_zero : readBit 0 = false := by decide
private theorem bit_one : readBit 1 = true := by decide

private def toFlat (c : Cfg 18 2) : FlatCfg 18 :=
  (c.state, fun i => readBit (look c.tape i))

private theorem step_toFlat (c : Cfg 18 2) :
    (step goldbach18 c).map toFlat = flatStep (toFlat c) := by
  rcases c with ⟨q,t⟩
  change (((flatAction q (readBit t.head)).map liftMove).map
      (fun (a,d,q') => (⟨q', (t.write a).move d⟩ : Cfg 18 2))).map toFlat =
    (flatAction q (readBit t.head)).map (flatWrite (fun i => readBit (look t i)))
  cases h : flatAction q (readBit t.head) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨b,r,q'⟩
    change some (toFlat ⟨q', (t.write (symbol b)).move (direction r)⟩) =
      some (q', fun i => if i+shift r = 0 then b else readBit (look t (i+shift r)))
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      change readBit (look ((t.write (symbol b)).move (direction r)) i) = _
      rw [look_move, look_write]
      by_cases hz : i+shift r = 0 <;> simp [hz, bit_symbol]

private theorem run_toFlat (c : Cfg 18 2) (n : ℕ) :
    (nSteps goldbach18 n c).map toFlat = iter flatStep (toFlat c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nSteps goldbach18 n c).bind (step goldbach18)).map toFlat =
      (iter flatStep (toFlat c) n).bind flatStep
    rw [← ih]
    cases h : nSteps goldbach18 n c with
    | none => rfl
    | some s => exact step_toFlat s

private theorem nth_blank (n : ℕ) : B0.nth n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem nth_ones (k n : ℕ) (l : ListBlank (Fin 2)) :
    (ones k l).nth n = if n < k then 1 else l.nth (n-k) := by
  induction k generalizing n with
  | zero => simp [ones_zero]
  | succ k ih =>
    rw [ones_succ]
    cases n with
    | zero => simp
    | succ n =>
      simpa only [ListBlank.nth_succ, ListBlank.tail_cons, Nat.succ_lt_succ_iff,
        Nat.succ_sub_succ_eq_sub] using ih n

private theorem pair_right (p q n : ℕ) :
    readBit ((ones p ((ones (q+1) B0).cons 0)).nth n) =
      decide (n < p ∨ (p < n ∧ n ≤ p+q+1)) := by
  rw [nth_ones]
  by_cases hp : n < p
  · simp [hp, bit_one]
  · rw [ite_eq_right hp]
    by_cases he : n = p
    · subst n
      simp [bit_zero]
    · let r := n - (p+1)
      have hr : n-p = r+1 := by dsimp [r]; omega
      rw [hr, ListBlank.nth_succ, ListBlank.tail_cons, nth_ones]
      by_cases hq : r < q+1
      · have hc : n < p ∨ (p<n ∧ n ≤ p+q+1) := by omega
        simp [hq,hc,bit_one]
      · have hc : ¬ (n < p ∨ (p<n ∧ n ≤ p+q+1)) := by omega
        simp [hq,hc,nth_blank,bit_zero]

private def flatPair (p q : ℕ) : FlatCfg 18 := (14,fun i : ℤ =>
  decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ ((p : ℤ)+2 ≤ i ∧ i ≤ (p : ℤ)+(q : ℤ)+2)))

private theorem view_pair (p q : ℕ) : toFlat (pairCfg p q) = flatPair p q := by
  apply Prod.ext
  · rfl
  · funext i
    cases i with
    | negSucc n =>
      change readBit ((B0.cons 0).nth n) = decide _
      rw [B0_cons_zero, nth_blank, bit_zero]
      symm
      apply decide_eq_false
      omega
    | ofNat n =>
      cases n with
      | zero =>
        change readBit 1 = decide ((0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ p) ∨ ((p : ℤ)+2 ≤ 0 ∧ 0 ≤ (p : ℤ)+q+2))
        simp [bit_one]
      | succ n =>
        change readBit ((ones p ((ones (q+1) B0).cons 0)).nth n) = decide _
        rw [pair_right]
        apply decide_eq_decide.mpr
        rw [show Int.ofNat (n+1) = (n : ℤ) + 1 by
          change ((n+1 : ℕ) : ℤ) = _
          push_cast; ring]
        omega

private theorem prime_iff {p : ℕ} : Nat.Prime p ↔ IsPrime p := by
  simpa [IsPrime, NoFactorFrom] using (Nat.prime_def_lt' (p := p))

private def flatReaches (p q a b : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ iter flatStep (flatPair p q) t = some (flatPair a b)

private theorem transfer_pair {p q a b : ℕ} (h : ReachPos (pairCfg p q) (pairCfg a b)) :
    flatReaches p q a b := by
  obtain ⟨t,ht,hr⟩ := h
  refine ⟨t,by omega,?_⟩
  have hf := run_toFlat (pairCfg p q) t
  rw [hr, Option.map_some, view_pair, view_pair] at hf
  exact hf.symm


-- Names for the entry configuration, the stop output, and the candidate
-- table, so later certificates can use the frozen function-on-integers model.
def candidate := table
def startPair (p q : ℕ) := flatPair p q
def finalOutput (n : ℕ) : FlatCfg 18 :=
  (2, fun i => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
def next := flatStep
def after (c : FlatCfg 18) (t : ℕ) := iter next c t
def arrives (c d : FlatCfg 18) := ∃ t, 0 < t ∧ after c t = some d

theorem composite_shift (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : ¬ (Nat.Prime p ∧ Nat.Prime q)) :
    arrives (startPair p q) (startPair (p-1) (q+1)) := by
  apply transfer_pair
  by_cases h₁ : Nat.Prime p
  · exact pairRight (prime_iff.mp h₁) hq (fun h₂ => h ⟨h₁,prime_iff.mpr h₂⟩)
  · exact pairLeft hp (fun h₂ => h₁ (prime_iff.mpr h₂))

-- In states O and J the only two cells read when p = 1 are ones.
private def right (bit : Bool) (t : ℤ → Bool) (i : ℤ) : Bool :=
  if i+1 = 0 then bit else t (i+1)

theorem exits (q : ℕ) : after (startPair 1 q) 2 = some (finalOutput (q+1)) := by
  let t := (startPair 1 q).2
  have h₁ : next (startPair 1 q) = some (9, right false t) := by
    have h : t 0 = true := by norm_num [t,startPair,flatPair]
    change (flatAction 14 (t 0)).map (flatWrite t) = _
    rw [h]
    rfl
  have h₂ : next (9, right false t) = some (2, right true (right false t)) := by
    have h : right false t 0 = true := by norm_num [right,t,startPair,flatPair]
    change (flatAction 9 (right false t 0)).map (flatWrite _) = _
    rw [h]
    rfl
  change (next (startPair 1 q)).bind next = _
  rw [h₁, Option.bind_some, h₂]
  congr 1
  apply Prod.ext
  · rfl
  · funext i
    simp only [t,right,startPair,flatPair,finalOutput]
    split
    · rename_i h
      have : i = -1 := by omega
      subst i
      simp
    split
    · rename_i h
      have : i = -2 := by omega
      subst i
      norm_num
    apply decide_eq_decide.mpr
    push_cast
    omega

theorem terminal (n : ℕ) : next (finalOutput n) = none := by
  have h : (finalOutput n).2 0 = false := by norm_num [finalOutput]
  change (flatAction 2 ((finalOutput n).2 0)).map (flatWrite (finalOutput n).2) = none
  rw [h]
  rfl

-- A small observation suffices to rule out a visit to C(4,2).
def marker (v : Option (FlatCfg 18)) : Bool :=
  match v with
  | none => false
  | some (s,t) => s == 14 && t 0 && t 1 && t 2 && t 3 && t 4

def blank : FlatCfg 18 := (0,fun _ => false)
private theorem persists {v : FlatCfg 18} {m : ℕ} (h : after v m = none) (d : ℕ) :
    after v (m+d) = none := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change (after v (m+d)).bind next = none
    rw [ih]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem fail22 : ¬ arrives (startPair 2 2) (startPair 4 2) := by
  have hn : (after (startPair 2 2) 26).isNone = true := by decide +kernel
  have hc : (List.range 26).all (fun j => !(marker (after (startPair 2 2) j))) = true :=
    by decide +kernel
  rintro ⟨t,_,ht⟩
  by_cases he : t < 26
  · have f := List.all_eq_true.mp hc t (List.mem_range.mpr he)
    simp only [ht] at f
    exact (by decide +kernel : (!marker (some (startPair 4 2))) ≠ true) f
  · have h := persists (Option.isNone_iff_eq_none.mp hn) (t-26)
    rw [Nat.add_sub_of_le (by omega : 26 ≤ t),ht] at h
    contradiction

-- Permit arbitrary changes at every table entry outside the observed path.
abbrev Device := Fin 18 → Option (Bool × Bool × Fin 18) × Option (Bool × Bool × Fin 18)
abbrev Input := Fin 18 × (ℤ → Bool)
def atCell (m : Device) (s : Fin 18) (a : Bool) := if a then (m s).2 else (m s).1
def advance (m : Device) (c : Input) :=
  (atCell m c.1 (c.2 0)).map (flatWrite c.2)
def steps (m : Device) (c : Input) (t : ℕ) := iter (advance m) c t

def touched (c : Input) (t : ℕ) : List (Fin 18 × Bool) :=
  ((List.range t).filterMap fun j =>
    (after c j).map fun z => (z.1,z.2 0)).eraseDups

theorem paths_agree {m : Device} {c : Input} {t : ℕ}
    (h : ∀ v ∈ touched c t, atCell m v.1 v.2 = atCell candidate v.1 v.2)
    {k : ℕ} (hk : k ≤ t) : steps m c k = after c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (steps m c k).bind (advance m) = (after c k).bind next
    rw [ih (by omega)]
    cases hq : after c k with
    | none => rfl
    | some z =>
      have hu : (z.1, z.2 0) ∈ touched c t := by
        unfold touched
        rw [List.mem_eraseDups]
        apply List.mem_filterMap.mpr
        exact ⟨k,List.mem_range.mpr hk,by rw [hq];rfl⟩
      have he := h _ hu
      change atCell m z.1 (z.2 0) = atCell candidate z.1 (z.2 0) at he
      change (atCell m z.1 (z.2 0)).map (flatWrite z.2) = _
      rw [he]
      rfl

def support22 := touched (startPair 2 2) 26

set_option maxRecDepth 4096 in
theorem support22_size : support22.length = 12 := by decide +kernel

theorem excludes22 {m : Device}
    (h : ∀ v ∈ support22, atCell m v.1 v.2 = atCell candidate v.1 v.2) :
    ¬ ∃ t, 0 < t ∧ steps m (startPair 2 2) t = some (startPair 4 2) := by
  rintro ⟨t,ht,hp⟩
  by_cases hl : t ≤ 26
  · rw [paths_agree (t:=26) (c:=startPair 2 2) h hl] at hp
    exact fail22 ⟨t,ht,hp⟩
  have stop : steps m (startPair 2 2) 26 = none := by
    rw [paths_agree (t:=26) (c:=startPair 2 2) h le_rfl]
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  have stay (d : ℕ) : steps m (startPair 2 2) (26+d) = none := by
    induction d with
    | zero => exact stop
    | succ d ih =>
      change (steps m (startPair 2 2) (26+d)).bind _ = _
      rw [ih]
      rfl
  have eq := stay (t-26)
  rw [Nat.add_sub_of_le (by omega : 26 ≤ t), hp] at eq
  contradiction

theorem bad_boot : ¬ arrives blank (startPair 2 2) := by
  have hn : (after blank 37).isNone = true := by decide +kernel
  let test (z : Option Input) := match z with
    | none => false
    | some (s,t) => s == 14 && t 0 && t 1 && t 2 && !t 3 && t 4 && t 5 && t 6
  have hc : (List.range 37).all (fun j => !(test (after blank j))) = true := by
    decide +kernel
  rintro ⟨t,_,ht⟩
  by_cases he : t < 37
  · have f := List.all_eq_true.mp hc t (List.mem_range.mpr he)
    change (!test (after blank t)) = true at f
    rw [ht] at f
    exact (by decide +kernel : (!test (some (startPair 2 2))) ≠ true) f
  · have h := persists (Option.isNone_iff_eq_none.mp hn) (t-37)
    rw [Nat.add_sub_of_le (by omega : 37 ≤ t),ht] at h
    contradiction

end Goldbach18Search
#print axioms Goldbach18Search.composite_shift
#print axioms Goldbach18Search.exits
#print axioms Goldbach18Search.terminal
#print axioms Goldbach18Search.excludes22
#print axioms Goldbach18Search.support22_size
#print axioms Goldbach18Search.bad_boot
