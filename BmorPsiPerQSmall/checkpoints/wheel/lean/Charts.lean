import Words
import Cached
namespace G018Wheel
noncomputable section
open Finset
variable {c : Cfg} {u n j : Nat}

def bank (e : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (e^n,bars (e^n) e)::bank e n

theorem withBank_eq {α : Type} (e l : Nat) (f : List (Nat × Nat) → α) :
    withBank e l f = f (bank e l) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    change (force (e^l) fun k =>
      force (bars k e) fun m => withBank e l (fun ms => f ((k,m)::ms))) = _
    rw [force_eq,force_eq,ih,bank]

theorem spread_eq (d e z n : Nat) :
    spread d e z (bank e n) = widen d e z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bank,spread,ih]
    change _ = force (widen d e z n) (fun x =>
      force (bars (e^n) e) (fun m => fragments (e^n) d x m e))
    simp only [force_eq]

theorem sprayed_eq (c : Cfg) (u : Nat) (xs : List (Nat × Nat)) :
    sprayed c (bank c.e c.l) u xs = chartSum c u xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨r,z⟩ := v
    rw [sprayed,chartSum,spread_eq,ih]

theorem history_cons (c : Cfg) (k : Nat) (x : List (Nat × Nat))
    (l : List (List (Nat × Nat))) (s : State) :
    history c k (x::l) s = history c (k+1) l (applySheet c (offset k) x s) := by
  rw [history]

theorem caches_eq (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) :
    cachedSheets c (bank c.e c.l) (M c.h) (M c.B) c.ones c.heads c.flag c.roots k xs st =
      history c k xs st := by
  induction xs generalizing k st with
  | nil => rfl
  | cons x xs ih =>
    rw [cachedSheets,force_eq,force_eq,sprayed_eq,force_eq,history_cons,← ih]
    simp only [applySheet,force_eq,Cfg.corr]

theorem cached_eq (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) :
    cached c k xs st = history c k xs st := by
  simp only [cached,force_eq,withBank_eq,caches_eq]

def cell (c : Cfg) (u t j : Nat) :=
  (batch c u t).filter (fun n => pos c u n % c.d = j)

def seen (c : Cfg) (u t j : Nat) :=
  (Ico first (30*(u+Width))).filter fun n =>
    n.Prime ∧ n % c.q = c.atR j % c.q ∧ (n < 30*u ∨ pos c u n / c.K < t)

variable {t : Nat}

theorem mem_seen :
    n ∈ seen c u t j ↔ (first ≤ n ∧ n < 30*(u+Width)) ∧
      n.Prime ∧ n % c.q = c.atR j % c.q ∧ (n < 30*u ∨ pos c u n / c.K < t) := by
  simp [seen]

theorem in_pool (hc : Sound c)
    (hr : 30*u ≤ n ∧ n < 30*(u+Width)) (hp : n.Prime)
    (ha : n % c.q = c.atR j % c.q) :
    n ∈ pool c u := by
  refine mem_pool.mpr ⟨hr,hp, ?_⟩
  have hg : c.g ∣ c.q := by rw [← hc.gq];exact dvd_mul_right _ _
  have he := (show n ≡ c.atR j [MOD c.q] from ha).of_dvd hg
  have hdiv : c.g ∣ 30*(c.w*j) := dvd_mul_of_dvd_left hc.gd _
  rw [Nat.mod_mod_of_dvd n hc.gd]
  rw [Nat.ModEq,Cfg.atR,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,
    zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hc.blt] at he
  exact he

theorem cell_iff (hc : Sound c) (hj : j < c.d) :
    n ∈ cell c u t j ↔ (30*u ≤ n ∧ n < 30*(u+Width)) ∧ n.Prime ∧
      n % c.q = c.atR j % c.q ∧ pos c u n / c.K = t := by
  rw [cell,batch,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨hn,ht⟩,h⟩
    obtain ⟨hr,hp,_⟩ := mem_pool.mp hn
    have hm : pos c u n ≡ j [MOD c.d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hj]; exact h
    exact ⟨hr,hp,(pos_class hc hn).symm.trans ((atR_mod hc).mpr hm),ht⟩
  · rintro ⟨hr,hp,ha,ht⟩
    have hn := in_pool hc hr hp ha
    have he := (atR_mod hc).mp ((pos_class hc hn).trans ha)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj] at he
    exact ⟨⟨hn,ht⟩,he⟩

theorem cell_disjoint (hc : Sound c) (hj : j < c.d) (u t : Nat) :
    Disjoint (seen c u t j) (cell c u t j) := by
  rw [disjoint_left]
  intro n hn hm
  rw [mem_seen] at hn
  rw [cell_iff hc hj] at hm
  omega

theorem seen_step (hc : Sound c) (hu : 3500 ≤ u) (hj : j < c.d) (t : Nat) :
    seen c u (t+1) j = seen c u t j ∪ cell c u t j := by
  ext n
  rw [mem_union, mem_seen,mem_seen,cell_iff hc hj]
  unfold first
  by_cases hp : n.Prime <;> by_cases ha : n % c.q = c.atR j % c.q <;>
    simp only [hp,ha,true_and,false_and,and_false,or_false]
  omega

theorem rows_enough (hc : Sound c) : Width+c.B ≤ c.rows*c.h := by
  have h := Nat.div_add_mod (Width+c.B+c.h-1) c.h
  have hr := Nat.mod_lt (Width+c.B+c.h-1) hc.hp
  unfold Cfg.rows
  rw [mul_comm _ c.h]
  omega

theorem low_le_high (c : Cfg) (u t : Nat) : c.low u t ≤ c.high u t := by
  unfold Cfg.low Cfg.high
  omega

theorem limits (c : Cfg) (u t : Nat) :
    30*u ≤ c.low u t ∧ c.high u t ≤ 30*(u+Width) := by
  unfold Cfg.low Cfg.high
  omega

theorem edge_eq (hc : Sound c) (u : Nat) :
    c.low u c.rows = 30*(u+Width) ∧ c.high u c.rows = 30*(u+Width) := by
  have h := rows_enough hc
  unfold Cfg.low Cfg.high
  omega

theorem before_time (hc : Sound c) (u n t : Nat) :
    pos c u n / c.K < t ↔ c.w * pos c u n < t*c.h := by
  rw [Nat.div_lt_iff_lt_mul hc.Kp, ← Nat.mul_lt_mul_left hc.wp,
    show c.w*(t*c.K) = t*c.h by rw [mul_left_comm, hc.hK]]

theorem seen_upper (hc : Sound c) (hn : n ∈ seen c u t j) : n < c.high u t := by
  obtain ⟨⟨_,hu⟩,hp,ha,h⟩ := mem_seen.mp hn
  rw [before_time hc] at h
  by_cases hlo : n < 30*u
  · exact hlo.trans_le (limits c u t).1 |>.trans_le (low_le_high _ _ _)
  have hh := pos_bounds hc (in_pool hc (u:=u) ⟨by omega,hu⟩ hp ha)
  unfold Cfg.high
  omega

theorem seen_lower (hc : Sound c) (h₁ : first ≤ n) (h₂ : n < c.low u t)
    (hp : n.Prime) (ha : n%c.q = c.atR j%c.q) :
    n ∈ seen c u t j := by
  have hu := (limits c u t).2
  have hlt := h₂.trans_le (low_le_high _ _ _)
  refine mem_seen.mpr ⟨⟨h₁, hlt.trans_le hu⟩,hp,ha,?_⟩
  rw [before_time hc]
  by_cases hlo : n < 30*u
  · exact Or.inl hlo
  have hh := pos_bounds hc (in_pool hc (u:=u) ⟨by omega,by omega⟩ hp ha)
  unfold Cfg.low at h₂
  omega

theorem cell_bounds (hc : Sound c) (hj : j < c.d) (hn : n ∈ cell c u t j) :
    c.low u t ≤ n ∧ n < c.high u (t+1) := by
  obtain ⟨hr,hp,ha,he⟩ := (cell_iff hc hj).mp hn
  have hh := pos_bounds hc (in_pool hc hr hp ha)
  have h1 := (before_time hc u n t).not.mp (not_lt.mpr he.ge)
  have h2 := (before_time hc u n (t+1)).mp (by omega)
  unfold Cfg.low Cfg.high
  omega

theorem seen_end (hc : Sound c) (k j : Nat) :
    seen c (offset k) c.rows j = seen c (offset (k+1)) 0 j := by
  have he : offset (k+1) = offset k + Width := by
    rw [offset,offset,Nat.add_mul,one_mul,add_assoc]
  ext n
  constructor
  · intro hn
    obtain ⟨⟨hl,hu⟩,hp,ha,_⟩ := mem_seen.mp hn
    exact mem_seen.mpr ⟨⟨hl,by rw [he];omega⟩,hp,ha,.inl (by rwa [he])⟩
  · intro hn
    obtain ⟨⟨hl,_⟩,hp,ha,hu⟩ := mem_seen.mp hn
    simp only [he,Nat.not_lt_zero,or_false] at hu
    exact seen_lower hc hl (by rwa [(edge_eq hc _).1]) hp ha

theorem seen_start (c : Cfg) (j : Nat) : seen c (offset 0) 0 j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  simp only [Nat.not_lt_zero,or_false,mem_seen,show offset 0 = 3500 by rfl,first] at hn
  omega

def primeSlice (q a n : Nat) :=
  (Ioc first n).filter fun i => i.Prime ∧ i%q = a%q

theorem early_slice (hc : Sound c) (h : n < c.low u t) :
    primeSlice c.q (c.atR j) n ⊆ seen c u t j := by
  intro i hi
  simp only [primeSlice, mem_filter, mem_Ioc] at hi
  exact seen_lower hc hi.1.1.le (hi.1.2.trans_lt h) hi.2.1 hi.2.2

theorem late_slice (hc : Sound c) (h : c.high u t ≤ n) :
    seen c u t j ⊆ primeSlice c.q (c.atR j) n := by
  intro i hi
  have hu := (seen_upper hc hi).trans_le h
  obtain ⟨⟨hl,_⟩,hp,ha,_⟩ := mem_seen.mp hi
  have he : i ≠ first := by
    intro e
    subst i
    have hs := hp.eq_one_or_self_of_dvd 2 (by unfold first; decide)
    unfold first at hs
    omega
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu.le⟩,hp,ha⟩
end
end G018Wheel
#print axioms G018Wheel.cached_eq
#print axioms G018Wheel.seen_end
