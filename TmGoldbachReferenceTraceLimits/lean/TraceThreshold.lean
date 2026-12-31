import Mathlib.Data.Nat.Prime.Basic
import TraceExamples
import MissFull0
import MissFull1
import Trace13b0
import Trace13b1
import Trace14b0
import Trace14b1
import Trace15b0
import Trace15b1

/-!
Exact prefix capacities under a single unused-cell requirement.
These theorems impose no fixed relationship between the state names
of the reference and of a candidate. They concern the written symbols
and directions, and do not exclude machines with different actions.
Independent mathematical proof with OpenAI GPT-6 via Codex.
-/
namespace TraceProof
variable {k n i j : ℕ} [NeZero k]

def possible (k : ℕ) [NeZero k] (n : ℕ) :=
  ∃ M : Table k, missing M ∧ agrees M reference n

theorem tail_ref (hn : n ≤ 205) : Follows reference n :=
  fun _ hi => referenceRun.1 _ (hi.trans_le hn)

theorem exact_length (M : Table k) (hm : missing M) (hf : Follows M n)
    (hn : n+1 ≤ 205)
    (a : Law (n+1) k false → False) (b : Law (n+1) k true → False) :
    IsGreatest {L : ℕ | possible k L} n := by
  refine ⟨⟨M,hm,(agree_of_known (tail_ref (by omega))).mpr hf⟩,?_⟩
  rintro L ⟨U,⟨x,w,hx⟩,he⟩
  by_contra! h
  have hu : agrees U reference (n+1) := fun i hi => he i (hi.trans_le h)
  have hh := get_trace U ((agree_of_known (tail_ref hn)).mp hu) (inputs hn)
  cases w
  · exact contradiction_of_missing hh a x hx
  exact contradiction_of_missing hh b x hx

theorem exact13 : IsGreatest {L : ℕ | possible 13 L} 63 :=
  exact_length witness13 witness13Missing witness13Run.1 (by decide)
    Law.noTrace13b0 Law.noTrace13b1

theorem exact14 : IsGreatest {L : ℕ | possible 14 L} 74 :=
  exact_length witness14 witness14Missing witness14Run.1 (by decide)
    Law.noTrace14b0 Law.noTrace14b1

theorem exact15 : IsGreatest {L : ℕ | possible 15 L} 189 :=
  exact_length witness15 witness15Missing witness15Run.1 (by decide)
    Law.noTrace15b0 Law.noTrace15b1

theorem exact16 : IsGreatest {L : ℕ | possible 16 L} 204 :=
  exact_length witness16 witness16Missing witness16Run.1 (by decide)
    Law.noTrace16b0 Law.noTrace16b1

theorem total16 (M : Table 16) (he : agrees M reference 205)
    (s : Fin 16) (b : Bool) : M s b ≠ none := by
  intro h
  have hx : 205 ≤ 204 := exact16.2 (show possible 16 205 from ⟨M,⟨s,b,h⟩,he⟩)
  omega

theorem no_halt16 (M : Table 16) (he : agrees M reference 205)
    (t : ℕ) : ¬haltAt M t := by
  intro hh
  obtain ⟨i,b,h⟩ := stops_has_missing M hh
  exact total16 M he i b h

theorem maximal_reachable :
    IsGreatest {L : ℕ | ∃ M : Table 16, agrees M reference L ∧ ∃ t, haltAt M t} 204 := by
  refine ⟨⟨witness16,(agree_of_known (tail_ref (by decide : 204 ≤ 205))).mpr
    witness16Run.1,204,last_step⟩,?_⟩
  rintro L ⟨M,hh,t,ht⟩
  exact exact16.2 (show possible 16 L from ⟨M,stops_has_missing M ht,hh⟩)

def bad (n : ℕ) :=
  4 ≤ n ∧ Even n ∧
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q ≠ n

def required (M : Table 16) :=
  ((∃ t : ℕ, haltAt M t) ↔ ∃ n : ℕ, bad n) ∧
    (∀ t : ℕ, haltAt M t → ∃ n : ℕ, bad n ∧ n ≤ 2*t+4)

theorem remaining16 (M : Table 16) (he : agrees M reference 205) :
    required M ↔ ¬∃ n : ℕ, bad n := by
  constructor
  · intro hr h
    obtain ⟨t,ht⟩ := hr.1.mpr h
    exact no_halt16 M he t ht
  intro h
  refine ⟨⟨?_,fun hn => (h hn).elim⟩,fun t ht => (no_halt16 M he t ht).elim⟩
  rintro ⟨t,ht⟩
  exact (no_halt16 M he t ht).elim

end TraceProof
#print axioms TraceProof.exact13
#print axioms TraceProof.exact14
#print axioms TraceProof.exact15
#print axioms TraceProof.exact16
#print axioms TraceProof.total16
#print axioms TraceProof.no_halt16
#print axioms TraceProof.maximal_reachable
#print axioms TraceProof.remaining16
