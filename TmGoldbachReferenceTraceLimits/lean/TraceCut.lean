import Early1
import TraceThreshold
import Early0

/-!
Sharp exclusion for a controller with any missing action. The
Goldbach time bound rules out a halt at time 204, so already the
204-step prefix is incompatible with every such solution.
Independent proof with OpenAI GPT-6 via Codex.
-/
namespace TraceProof
variable {k n : ℕ} {b : Bool}
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

lemma marked {M : Table k} {q : ℕ → Fin k} (h : trace M q n)
    (x : Fin k) (hx : M x b = none) : ∃ m : Law n k b, m.q (n+1) = x ∧ ∀ i ≤ n, m.q i = q i := by
  let Q := fun i => if i=n+1 then x else q i
  have ht : trace M Q n := by
    intro i hi
    simpa only [Q,show i≠n+1 by omega,show i+1≠n+1 by omega,↓reduceIte] using h i hi
  have hbad (i) (hi : i < n) (he : rd i=b) : Q i ≠ x := by
    intro hh
    have hm := ht i hi
    rw [hh,he,hx] at hm
    contradiction
  refine ⟨⟨Q,?_,?_⟩,show Q (n+1)=x by simp [Q],?_⟩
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

def smallTest (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].any
    (fun p => decide (p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (n-p)))

theorem range_test :
    (List.range 205).all (fun i => smallTest (2*i+4)) = true := by decide +kernel

theorem exclude412 {n : ℕ} (hn : n ≤ 412) : ¬bad n := by
  rintro ⟨hl,⟨t,ht⟩,hne⟩
  have h := List.all_eq_true.mp range_test (t-2) (List.mem_range.mpr (by omega))
  rw [show 2*(t-2)+4=n by omega] at h
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  obtain ⟨hle,ha,hb⟩ := of_decide_eq_true hp
  exact hne p (n-p) ha hb (by omega)

theorem forced204 {M : Table 16} (hf : Follows M 204)
    (hm : missing M) : haltAt M 204 := by
  obtain ⟨x,b,hx⟩ := hm
  have ht := get_trace M hf (inputs (by decide))
  obtain ⟨m,hs,he⟩ := marked ht x hx
  cases b with
  | true => exact (Law.Early1absurd m).elim
  | false =>
    have hz := Law.eq204 m
    rw [he 204 le_rfl,hs] at hz
    have hb : target 204 0 = false := inputs (n:=205) le_rfl 204 (by decide)
    refine ⟨_,known_config M hf le_rfl,?_⟩
    simp [step,hz,hb,hx]

theorem conditional204 {M : Table 16} (hf : agrees M reference 204)
    : required M ↔ ¬missing M ∧ ¬∃ n, bad n := by
  have hu := (agree_of_known (tail_ref (by decide : 204 ≤ 205))).mp hf
  constructor
  · intro hr
    have hm : ¬missing M := by
      intro hn
      obtain ⟨n,hb,hhi⟩ := hr.2 _ (forced204 hu hn)
      exact exclude412 hhi hb
    refine ⟨hm,?_⟩
    intro h
    obtain ⟨t,ht⟩ := hr.1.mpr h
    exact hm (stops_has_missing M ht)
  rintro ⟨hm,hb⟩
  refine ⟨⟨?_,fun h => (hb h).elim⟩,fun _ ht => (hm (stops_has_missing M ht)).elim⟩
  rintro ⟨t,ht⟩
  exact (hm (stops_has_missing M ht)).elim

def filled (s : Fin 16) (b : Bool) :=
  some ((witness16 s b).getD (false,true,0))

lemma filled_full : ¬missing filled := by
  rintro ⟨x,b,h⟩
  exact Option.some_ne_none _ h

lemma filled_tracks : agrees filled reference 204 := by
  apply (agree_of_known (tail_ref (by decide : 204 ≤ 205))).mpr
  let q := state witness16
  have h : trace filled q 204 := by
    intro i hi
    have he := get_trace witness16 witness16Run.1 (inputs (by decide)) i hi
    simp [filled,q,he]
  exact (follows_of_trace filled (q:=q) rfl h (inputs (by decide))).1

def StdRows := Fin 16 → Option (Move 16) × Option (Move 16)

def decode (x : StdRows) : Table 16 := fun s b => if b then (x s).2 else (x s).1
def encode (x : Table 16) : StdRows := fun s => (x s false,x s true)
lemma roundtrip (x : Table 16) : decode (encode x) = x := by
  funext s b
  cases b <;> rfl

def originalRun (M : StdRows) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (Config 16)) (some (0,fun _ => false))
    (fun _ previous => previous.bind (step (decode M))) t

lemma step_for_step (M : StdRows) : originalRun M = run (decode M) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (originalRun M t).bind _ = _
    rw [ih];rfl

theorem restricted_statement : (by
  exact (
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row, agrees (decode M) reference 204 ∧ (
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
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4))
  )) ↔ ¬∃ n, bad n := by
  change (∃ M : StdRows, agrees (decode M) reference 204 ∧
    (((∃ t c, originalRun M t = some c ∧ step (decode M) c = none) ↔ ∃ n, bad n) ∧
      (∀ t, (∃ c, originalRun M t = some c ∧ step (decode M) c = none) →
        ∃ n, bad n ∧ n ≤ 2*t+4))) ↔ _
  simp only [step_for_step]
  change (∃ M : StdRows, agrees (decode M) reference 204 ∧ required (decode M)) ↔ _
  constructor
  · rintro ⟨M,ha,hb⟩
    exact ((conditional204 ha).mp hb).2
  intro hb
  refine ⟨encode filled,?_⟩
  rw [roundtrip]
  exact ⟨filled_tracks,(conditional204 filled_tracks).mpr ⟨filled_full,hb⟩⟩

end TraceProof

#print axioms TraceProof.forced204
#print axioms TraceProof.exclude412
#print axioms TraceProof.conditional204
#print axioms TraceProof.filled_tracks
#print axioms TraceProof.step_for_step
#print axioms TraceProof.restricted_statement
