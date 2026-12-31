import TraceDrift
import TraceThreshold
import Forced0J20
import Forced0J74
import Forced1J20
import Forced1J74

/-!
Reachable halts versus missing actions. For the reference action
sequence the capacities are identical except at 14 states.
Independent proof with OpenAI GPT-6 via Codex.
-/
namespace TraceProof

def reachable (k : ℕ) [NeZero k] (n : ℕ) :=
  ∃ M : Table k, agrees M reference n ∧ ∃ t, haltAt M t

theorem reachable13 : IsGreatest {L : ℕ | reachable 13 L} 63 := by
  refine ⟨⟨witness13,(agree_of_known (tail_ref (by decide : 63 ≤ 205))).mpr
    witness13Run.1,63,halt13⟩,?_⟩
  rintro L ⟨M,hh,t,ht⟩
  exact exact13.2 (show possible 13 L from ⟨M,stops_has_missing M ht,hh⟩)

theorem reachable15 : IsGreatest {L : ℕ | reachable 15 L} 189 := by
  refine ⟨⟨witness15,(agree_of_known (tail_ref (by decide : 189 ≤ 205))).mpr
    witness15Run.1,255,halt15⟩,?_⟩
  rintro L ⟨M,hh,t,ht⟩
  exact exact15.2 (show possible 15 L from ⟨M,stops_has_missing M ht,hh⟩)

theorem reachable16 : IsGreatest {L : ℕ | reachable 16 L} 204 := maximal_reachable

theorem forced {M : Table 14} (hm : missing M) (he : Follows M 74) :
    state M 13 = state M 20 ∧ state M 13 = state M 74 := by
  obtain ⟨x,b,hb⟩ := hm
  obtain ⟨m,hs⟩ := makeLaw (get_trace M he (inputs (by decide))) x hb
  rw [← hs 13 (by decide),← hs 20 (by decide),← hs 74 (by decide)]
  cases b
  · exact ⟨Law.eq0J20 m,Law.eq0J74 m⟩
  exact ⟨Law.eq1J20 m,Law.eq1J74 m⟩

theorem reachable14 : IsGreatest {L : ℕ | reachable 14 L} 73 := by
  refine ⟨⟨reaches14,(agree_of_known (tail_ref (by decide : 73 ≤ 205))).mpr
    reaches14Run.1,73,halt14⟩,?_⟩
  rintro L ⟨M,hh,t,ht⟩
  by_contra! hL
  have he := (agree_of_known (M:=M) (tail_ref (by decide : 74 ≤ 205))).mp
    (fun i hi => hh i (hi.trans_le hL))
  have hx := forced (stops_has_missing M ht) he
  exact drift he hx.1 hx.2 t ht

theorem all_bounds :
    IsGreatest {L : ℕ | reachable 13 L} 63 ∧
    IsGreatest {L : ℕ | reachable 14 L} 73 ∧
    IsGreatest {L : ℕ | reachable 15 L} 189 ∧
    IsGreatest {L : ℕ | reachable 16 L} 204 :=
  ⟨reachable13,reachable14,reachable15,reachable16⟩

end TraceProof
#print axioms TraceProof.forced
#print axioms TraceProof.drift
#print axioms TraceProof.reachable13
#print axioms TraceProof.reachable14
#print axioms TraceProof.reachable15
#print axioms TraceProof.reachable16
#print axioms TraceProof.all_bounds
