import TraceLaw

/-!
The tape is relative to the head. Directions agree with the main
desk's blank-search statement: true moves right. The observation
retains only what is written and which way the head moves.
The input symbols are recovered by determinism from the blank tape.
Independent formalization with OpenAI GPT-6 via Codex.
-/
namespace TraceProof
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Table (k : ℕ) := Fin k → Bool → Option (Move k)
abbrev Tape := ℤ → Bool
abbrev Config (k : ℕ) := Fin k × Tape
variable {k n i j : ℕ} {b : Bool}

def advance (t : Tape) (w r : Bool) : Tape :=
  let d : ℤ := if r then 1 else -1
  fun j => if j+d=0 then w else t (j+d)

def step (M : Table k) (c : Config k) : Option (Config k) :=
  (M c.1 (c.2 0)).map fun (w,r,s) => (s,advance c.2 w r)

def target : ℕ → Tape
  | 0 => fun _ => false
  | i+1 => advance (target i) (wr i) (rt i)

def trace (M : Table k) (q : ℕ → Fin k) (n : ℕ) :=
  ∀ i < n, M (q i) (rd i) = some (wr i,rt i,q (i+1))

lemma incompatible {M : Table k} {q : ℕ → Fin k} (h : trace M q n) (d i j : ℕ)
    (hc : conflict n d i j = true) : q i ≠ q j := by
  induction d generalizing i j with
  | zero => simp [conflict] at hc
  | succ d ih =>
    rw [conflict] at hc
    obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hc
    simp [same] at hr
    intro he
    have hm := h i hr.1.1
    rw [he,hr.2,h j hr.1.2] at hm
    obtain ⟨hw,ht,hp⟩ := Prod.mk.inj (Option.some.inj hm) |>.imp_right Prod.mk.inj
    simp only [hw,ht,bne_self_eq_false,Bool.false_or] at hc
    exact ih _ _ hc hp.symm

lemma contradiction_of_missing {M : Table k} {q : ℕ → Fin k} (h : trace M q n)
    (hn : Law n k b → False) (x : Fin k) (hx : M x b = none) : False := by
  let Q := fun i => if i=n+1 then x else q i
  have ht : trace M Q n := by
    intro i hi
    simpa only [Q,show i≠n+1 by omega,show i+1≠n+1 by omega,↓reduceIte] using h i hi
  have hbad (i) (hi : i < n) (he : rd i=b) : Q i ≠ x := by
    intro hh
    have hm := ht i hi
    rw [hh,he,hx] at hm
    contradiction
  apply hn
  refine ⟨Q,?_,?_⟩
  · intro i j hs he
    simp [same] at hs
    have hm := ht i hs.1.1
    rw [he,hs.2,ht j hs.1.2] at hm
    exact congrArg (fun a => a.2.2) (Option.some.inj hm.symm)
  intro i j hs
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

variable [NeZero k]

def run (M : Table k) : ℕ → Option (Config k)
  | 0 => some (0,fun _ => false)
  | i+1 => (run M i).bind (step M)

def instruction (M : Table k) (i : ℕ) : Option (Move k) :=
  (run M i).bind fun c => M c.1 (c.2 0)
def obs (M : Table k) (i : ℕ) :=
  (instruction M i).map fun a => (a.1,a.2.1)
def Follows (M : Table k) (n : ℕ) := ∀ i < n, obs M i = some (wr i,rt i)
def missing (M : Table k) := ∃ x b, M x b = none
def haltAt (M : Table k) (i : ℕ) :=
  ∃ c, run M i = some c ∧ step M c = none

def state (M : Table k) (i : ℕ) := ((run M i).map Prod.fst).getD 0

lemma at_head (M : Table k) {s : Fin k} {t : Tape} (hr : run M i=some (s,t))
    (ho : obs M i = some (wr i,rt i)) :
    M s (t 0) = some (wr i,rt i,state M (i+1)) ∧
    run M (i+1) = some (state M (i+1),advance t (wr i) (rt i)) := by
  cases he : M s (t 0) with
  | none => simp [obs,instruction,hr,he] at ho
  | some a =>
    obtain ⟨w,r,p⟩ := a
    simp [obs,instruction,hr,he] at ho
    obtain ⟨rfl,rfl⟩ := ho
    simp [state,run,hr,step,he]

lemma known_config (M : Table k) (h : Follows M n) (hi : i ≤ n) :
    run M i = some (state M i,target i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [target]
    exact (at_head M (ih (by omega)) (h _ hi)).2

def Inputs (n : ℕ) := ∀ i < n, target i 0 = rd i

lemma get_trace (M : Table k) (h : Follows M n) (e : Inputs n) : trace M (state M) n := by
  intro i hi
  rw [← e _ hi]
  exact (at_head M (known_config M h hi.le) (h i hi)).1

lemma follows_of_trace (M : Table k) {q : ℕ → Fin k}
    (h₀ : q 0 = 0) (h : trace M q n) (e : Inputs n) :
    Follows M n ∧ run M n = some (q n,target n) := by
  have hu (j) (hj : j ≤ n) : run M j = some (q j,target j) := by
    induction j with
    | zero => rw [h₀];rfl
    | succ j ih =>
      simp only [run,ih (by omega),Option.bind_some,step,e _ hj,h _ hj,Option.map_some,target]
  refine ⟨?_,hu n le_rfl⟩
  intro j hj
  simp [obs,instruction,hu _ hj.le,e j hj,h _ hj]

theorem stops_has_missing (M : Table k) (h : haltAt M n) : missing M := by
  obtain ⟨c,_,hs⟩ := h
  exact ⟨_,_,Option.map_eq_none_iff.mp hs⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

lemma read_check :
    (List.range 205).all (fun i => target i 0 == rd i) = true := by decide +kernel

theorem inputs (hn : n ≤ 205) : Inputs n := by
  intro i hi
  exact eq_of_beq (List.all_eq_true.mp read_check i (List.mem_range.mpr (hi.trans_le hn)))

omit [NeZero k] in
lemma trace_check (M : Table k) (q : ℕ → Fin k)
    (h : (List.range n).all (fun i =>
       M (q i) (rd i) == some (wr i,rt i,q (i+1))) = true) : trace M q n := by
  exact fun i hi => eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))

section
variable {m : ℕ} [NeZero m]
def agrees (M : Table k) (U : Table m) (n : ℕ) :=
  ∀ i < n, obs M i = obs U i

lemma agree_of_known {M : Table k} {U : Table m} (h : Follows U n) :
    agrees M U n ↔ Follows M n := by
  constructor
  · exact fun he i hi => (he i hi).trans (h i hi)
  exact fun he i hi => (he i hi).trans (h i hi).symm
end
end TraceProof

#print axioms TraceProof.inputs
#print axioms TraceProof.get_trace
#print axioms TraceProof.contradiction_of_missing
#print axioms TraceProof.follows_of_trace
