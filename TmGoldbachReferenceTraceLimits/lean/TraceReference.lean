import TraceFinal
import TraceCut
import Conjectures.Goldbach.TmGoldbach17BlankSearch

/-!
Compare every entry with the verified program in the Goldbach repository.
This check concerns the reference table, not the witness for any smaller size.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace TraceProof

theorem agrees_table (i : Fin 17) (b : Bool) :
    reference i b = (if b then (ZeroStart.Glory.machine i).2
      else (ZeroStart.Glory.machine i).1) := by
  fin_cases i <;> cases b <;> rfl

theorem agrees_step (c : Config 17) :
    step reference c = ZeroStart.update ZeroStart.Glory.machine c := by
  rw [step,agrees_table]
  rfl
end TraceProof
#print axioms TraceProof.agrees_table
#print axioms TraceProof.agrees_step
#print axioms TraceProof.all_bounds
#print axioms TraceProof.restricted_statement
