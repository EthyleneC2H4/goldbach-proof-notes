import TraceTape

/-!
Sharpness examples. The reference table is the public table of
dukedomlyx, commit 18907f35d5d7f9b31c3ae4941987166c03a012dc.
State 0 is the initial state for every program below.
All states in a candidate were renumbered after finite synthesis,
and all the asserted traces are checked directly by Lean.
Independent formalization with OpenAI GPT-6 via Codex.
-/
namespace TraceProof
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def listed {k : ℕ} [NeZero k] (data i : ℕ) : Fin k :=
  ⟨((data >>> (5*i)) % 32) % k,Nat.mod_lt _ (NeZero.pos k)⟩

def reference : Table 17 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 6) else some (true, false, 5)
  | 1 => if b then some (true, true, 1) else some (false, true, 10)
  | 2 => if b then some (true, true, 2) else some (false, false, 0)
  | 3 => if b then some (true, false, 15) else some (false, true, 2)
  | 4 => if b then some (false, true, 15) else some (false, false, 9)
  | 5 => if b then some (true, false, 12) else some (true, true, 5)
  | 6 => if b then some (false, false, 6) else some (false, false, 7)
  | 7 => if b then some (true, false, 7) else some (true, false, 8)
  | 8 => if b then some (false, true, 11) else some (false, true, 1)
  | 9 => if b then some (false, true, 15) else some (false, true, 9)
  | 10 => if b then some (false, true, 3) else some (false, true, 13)
  | 11 => if b then some (true, true, 11) else some (false, true, 5)
  | 12 => if b then some (true, false, 6) else some (false, true, 2)
  | 13 => if b then some (true, true, 2) else some (true, true, 13)
  | 14 => if b then some (true, true, 2) else none
  | 15 => if b then some (true, true, 15) else some (true, false, 16)
  | _ => if b then some (false, false, 14) else some (false, false, 4)

def referencePath : ℕ → Fin 17 := listed
  1855751159598010597443522000814127067405035986524935332557122441696495813340839889542840953191131500123198394564608028704465810677646159018402682582880185608084547594933802280451032920953407936415854672685570732223729367577441885496094419138345042969326960661602709533650452879730723307517555406442615466759328

theorem referenceRun :
    Follows reference 205 ∧ run reference 205 = some (referencePath 205,target 205) := by
  apply follows_of_trace _ (q:=referencePath) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

def witness13 : Table 13 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 2) else some (true, false, 12)
  | 1 => if b then some (false, true, 9) else some (false, false, 6)
  | 2 => if b then none else some (false, false, 10)
  | 3 => if b then some (true, true, 3) else some (false, false, 0)
  | 4 => if b then some (true, false, 7) else some (false, true, 5)
  | 5 => if b then some (false, true, 7) else some (false, true, 1)
  | 6 => if b then some (true, true, 9) else some (false, true, 4)
  | 7 => if b then some (true, false, 9) else some (false, true, 3)
  | 8 => if b then some (true, true, 4) else some (false, true, 8)
  | 9 => if b then some (true, true, 6) else some (true, false, 11)
  | 10 => if b then some (true, false, 0) else some (true, false, 8)
  | 11 => if b then some (false, false, 3) else some (false, false, 1)
  | _ => if b then some (false, true, 6) else some (true, true, 10)

def witness13Path : ℕ → Fin 13 := listed
  133701061464763497123246121969988495525086077475233920270792389894091875530984861055552480881024

theorem witness13Run :
    Follows witness13 63 ∧ run witness13 63 = some (witness13Path 63,target 63) := by
  apply follows_of_trace _ (q:=witness13Path) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

theorem witness13Missing : missing witness13 :=
  ⟨2, true,rfl⟩

def witness14 : Table 14 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 2) else some (true, false, 12)
  | 1 => if b then some (false, true, 9) else some (false, false, 8)
  | 2 => if b then some (false, false, 2) else some (false, false, 10)
  | 3 => if b then some (true, true, 3) else some (false, false, 0)
  | 4 => if b then some (true, true, 4) else some (false, true, 5)
  | 5 => if b then some (false, true, 7) else some (false, true, 1)
  | 6 => if b then some (true, true, 9) else some (false, true, 12)
  | 7 => if b then some (true, false, 9) else some (false, true, 3)
  | 8 => if b then some (false, true, 6) else some (false, true, 4)
  | 9 => if b then some (true, true, 6) else some (true, false, 11)
  | 10 => if b then some (true, false, 10) else some (true, false, 8)
  | 11 => if b then some (false, false, 3) else some (false, false, 1)
  | 12 => if b then some (true, false, 7) else some (true, true, 13)
  | _ => if b then some (true, false, 0) else none

def witness14Path : ℕ → Fin 14 := listed
  2790371635480390161058630643332034270818704099160803261278196643002324148386854759091990355530153290831539221888

theorem witness14Run :
    Follows witness14 74 ∧ run witness14 74 = some (witness14Path 74,target 74) := by
  apply follows_of_trace _ (q:=witness14Path) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

theorem witness14Missing : missing witness14 :=
  ⟨13, false,rfl⟩

def witness15 : Table 15 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 2) else some (true, false, 12)
  | 1 => if b then some (false, true, 9) else some (false, false, 14)
  | 2 => if b then some (false, false, 2) else some (false, false, 10)
  | 3 => if b then some (true, true, 3) else some (false, false, 0)
  | 4 => if b then some (true, true, 4) else some (false, true, 13)
  | 5 => if b then some (true, false, 7) else some (false, true, 1)
  | 6 => if b then some (true, true, 6) else some (false, true, 5)
  | 7 => if b then some (true, false, 9) else some (false, true, 3)
  | 8 => if b then some (false, true, 6) else some (false, true, 4)
  | 9 => if b then some (true, true, 9) else some (true, false, 11)
  | 10 => if b then some (true, false, 10) else some (true, false, 8)
  | 11 => if b then some (false, false, 3) else some (false, false, 1)
  | 12 => if b then some (true, false, 0) else some (true, true, 12)
  | 13 => if b then some (false, true, 7) else some (false, true, 3)
  | _ => if b then none else some (false, true, 6)

def witness15Path : ℕ → Fin 15 := listed
  1014230663196655130675003056299352794466799279882003619346643647379351536660817386952426108158392805823343771249874458734848133448800104773078259347164521834830081796130466350954600576963020387322338487387795186071366029169035333038931390834974283278612160769220200110284188566947901824

theorem witness15Run :
    Follows witness15 189 ∧ run witness15 189 = some (witness15Path 189,target 189) := by
  apply follows_of_trace _ (q:=witness15Path) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

theorem witness15Missing : missing witness15 :=
  ⟨14, true,rfl⟩

def witness16 : Table 16 := fun s b =>
  match s.val with
  | 0 => if b then some (true, false, 2) else some (true, false, 12)
  | 1 => if b then some (false, true, 9) else some (false, false, 5)
  | 2 => if b then some (false, false, 2) else some (false, false, 10)
  | 3 => if b then some (true, true, 3) else some (false, false, 0)
  | 4 => if b then some (true, true, 4) else some (false, true, 15)
  | 5 => if b then some (false, true, 9) else some (false, true, 5)
  | 6 => if b then some (true, true, 6) else some (false, true, 12)
  | 7 => if b then some (true, false, 9) else some (false, true, 3)
  | 8 => if b then some (false, true, 6) else some (false, true, 4)
  | 9 => if b then some (true, true, 9) else some (true, false, 11)
  | 10 => if b then some (true, false, 10) else some (true, false, 8)
  | 11 => if b then some (false, false, 3) else some (false, false, 1)
  | 12 => if b then some (true, false, 15) else some (true, true, 14)
  | 13 => if b then some (true, true, 3) else some (true, true, 13)
  | 14 => if b then some (true, false, 0) else none
  | _ => if b then some (false, true, 7) else some (false, true, 13)

def witness16Path : ℕ → Fin 16 := listed
  161579472461393465667710904243968673113550130143756303110892490460374994319601395118968368824809303081070160448727638871820586026595773879951032158044061590519633198727832773740490392176014133280214418044472034826069289706856602850612519048741998387630495758568867174542561348069236665032000439715787819727232

theorem witness16Run :
    Follows witness16 204 ∧ run witness16 204 = some (witness16Path 204,target 204) := by
  apply follows_of_trace _ (q:=witness16Path) (by decide +kernel) _ (inputs (by decide))
  exact trace_check _ _ (by decide +kernel)

theorem witness16Missing : missing witness16 :=
  ⟨14, false,rfl⟩

theorem last_step :
    haltAt witness16 204 := by
  refine ⟨_,witness16Run.2,?_⟩
  have h := inputs (n:=205) le_rfl 204 (by decide)
  change (witness16 (witness16Path 204) (target 204 0)).map _ = none
  rw [h,show witness16 (witness16Path 204) (rd 204) = none by decide +kernel]
  rfl

end TraceProof
#print axioms TraceProof.referenceRun
#print axioms TraceProof.witness13Run
#print axioms TraceProof.witness14Run
#print axioms TraceProof.witness15Run
#print axioms TraceProof.witness16Run
#print axioms TraceProof.last_step
