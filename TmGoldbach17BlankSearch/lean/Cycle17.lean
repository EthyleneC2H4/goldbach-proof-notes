import FreeTrial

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
