import TwoBlocks
import Mathlib.Tactic.NormNum

/-!
Explicit shifts for the original rough-shift search. This file proves the
new deterministic cost estimates from local interval estimates. The input
forms and constants come from the two accepted RoughShift papers by
@fchvvjchvccj-cmyk (0fd0ff43d1 and 0487b37fc9).
OpenAI GPT-6 and Codex.
-/
namespace G018Shift
noncomputable section
open Finset

def Control (N : ℕ) (B : Finset ℕ) (r e : ℝ) :=
  ∀ a b : ℕ, (N:ℝ)*((B.filter (fun u => a ≤ u ∧ u < b)).card:ℝ) ≤
    (r*((b-a:ℕ):ℝ)+e*N)*scale N

def clipped (N m : ℕ) (B : Finset ℕ) := B.filter fun u => 0 ≤ u ∧ u < N-m

def fringe (N m d : ℕ) :=
  Ico (N-m) (N+m) ∪ Ico (N-m+d) (N+d+m)

def mult (B : Finset ℕ) (m d j : ℕ) := ∑ a ∈ ends m d, hit B a j

def cap (N m d j : ℕ) (U : ℝ) :=
  (if j ∈ band N m 0 then U else 0)+(if j ∈ band N m d then U else 0)

lemma control_window {N : ℕ} {B : Finset ℕ} {r e c : ℝ}
    (hN : 2^30 ≤ N) (h : Control N B r e) (he : 0 ≤ e) (hr : r+100010*e ≤ c) :
    Window B (N/100000) (c*(N/100000:ℕ)*scale N/N) := by
  intro i
  let m := N/100000
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 ≤ scale N := by linarith [scale_large hN]
  have hbound := h i (i+m)
  rw [Nat.add_sub_cancel_left] at hbound
  have hl : (N:ℝ) ≤ 100010*m := by exact_mod_cast (show N ≤ 100010*m by unfold m;omega)
  have hh : r*m+e*N ≤ c*m := by
    linarith only [mul_le_mul_of_nonneg_left hl he,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) m)]
  rw [le_div_iff₀ hp,mul_comm _ (N:ℝ)]
  exact hbound.trans (mul_le_mul_of_nonneg_right hh hs)

lemma fringe_card (N m d : ℕ) : (fringe N m d).card ≤ 4*m := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

lemma outside {B : Finset ℕ} {N m d j : ℕ} (hB : ∀ u ∈ B, u < N)
    (hj : j ∉ fringe N m d) : mult B m d j = mult (clipped N m B) m d j := by
  refine sum_congr rfl fun a ha => ?_
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi he
  apply ite_eq_right
  intro h
  apply hj
  simp only [ends,mem_union,mem_Ico] at ha
  have hn := hB _ hi
  simp only [mem_filter,hi,true_and] at he
  simp only [fringe,mem_union,mem_Ico]
  omega

lemma cap_bound {B : Finset ℕ} {N m d : ℕ} {U : ℝ}
    (hB : ∀ u ∈ B, u < N) (hw : Window B m U) (hm : m ≤ d) (j : ℕ) :
    mult B m d j ^ 2 ≤ cap N m d j U ^2 := by
  refine pow_le_pow_left₀ (sum_nonneg fun i _ => sum_nonneg fun u _ => by split <;> norm_num) ?_ 2
  rw [mult,ends,sum_union (ends_disjoint hm)]
  simpa only [zero_add,cap] using add_le_add (local_hit hB hw 0 j) (local_hit hB hw d j)

lemma cap_loss {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) (N m d j : ℕ) :
    cap N m d j V ^ 2 ≤ cap N m d j U ^ 2 + 4*(V^2-U^2) := by
  have hz := pow_le_pow_left₀ hu hv 2
  unfold cap
  split <;> split <;> linarith

lemma clipped_bound {B : Finset ℕ} {N m d : ℕ} {U V : ℝ}
    (hB : ∀ u ∈ B, u < N) (hm : m ≤ d) (hd : d ≤ N)
    (hu : 0 ≤ U) (hv : U ≤ V) (hU : Window (clipped N m B) m U) (hV : Window B m V) :
    price B (ends m d) ≤ (4*(N:ℝ)+4*m-2*d)*U^2 + 16*m*(V^2-U^2) := by
  let S := range (N+(d+m))
  have ha : ∀ a ∈ ends m d, a < d+m := by
    intro a h
    simp only [ends,mem_union,mem_Ico] at h
    omega
  have a : band N m 0 ⊆ S := by
    intro i hi
    simp only [band,mem_Ico] at hi
    rw [mem_range];omega
  have b : band N m d ⊆ S := by
    intro i hi
    simp only [band,mem_Ico] at hi
    rw [mem_range];omega
  have he : band N m 0 ∩ band N m d = Ico d (N+m) := by
    ext i; simp only [band,mem_inter,mem_Ico];omega
  have all (j : ℕ) :
      mult B m d j ^ 2 ≤ cap N m d j U ^2 +
        (if j ∈ fringe N m d then 4*(V^2-U^2) else 0) := by
    split
    · exact (cap_bound hB hV hm j).trans (cap_loss hu hv ..)
    · rename_i hj
      rw [outside hB hj,add_zero]
      exact cap_bound (fun i hi => hB i (mem_filter.mp hi).1) hU hm j
  have hmain : ∑ j ∈ S, cap N m d j U^2 = (4*(N:ℝ)+4*m-2*d)*U^2 := by
    unfold cap
    rw [length_square a b,he]
    simp only [band,Nat.card_Ico,Nat.sub_zero]
    rw [Nat.cast_sub (by omega : d ≤ N+m),Nat.cast_sub (by omega : d ≤ N+d+m)]
    push_cast
    ring
  have htail : ∑ j ∈ S, (if j ∈ fringe N m d then 4*(V^2-U^2) else 0) ≤
      16*m*(V^2-U^2) := by
    have ht : (S.filter fun j => j ∈ fringe N m d).card ≤ 4*m :=
      (card_le_card (fun _ hi => (mem_filter.mp hi).2)).trans (fringe_card N m d)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hz := pow_le_pow_left₀ hu hv 2
    have hp := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht)
      (show 0 ≤ 4*(V^2-U^2) by linarith)
    push_cast at hp
    linarith only [hp]
  apply (energy_le hB ha).trans
  apply le_trans (sum_le_sum (s:=S) (fun j _ => all j))
  rw [sum_add_distrib,hmain]
  exact add_le_add le_rfl htail

def aN (N : ℕ) := ends (N/100000) (999*(N/100000))
def Works (D : ℝ) (N : ℕ) :=
  (∀ a ∈ aN N, 100*a ≤ N) ∧
    10*(N:ℝ) ≤ ((aN N).card:ℝ)*scale N ∧
    (N:ℝ)*price (badPool N) (aN N) ≤ D*(((aN N).card:ℝ)*scale N)^2

lemma size_bound {N : ℕ} (h : 2^30 ≤ N) :
    (∀ a ∈ aN N, 100*a ≤ N) ∧ 10*(N:ℝ) ≤ ((aN N).card:ℝ)*scale N := by
  let m := N/100000
  have hh : (N:ℝ) ≤ 100010*m := by
    exact_mod_cast (show N ≤ 100010*m by unfold m;omega)
  constructor
  · intro i hi
    simp only [aN,ends,mem_union,mem_Ico] at hi
    omega
  · unfold aN
    rw [ends_card (by omega),Nat.cast_mul,Nat.cast_ofNat]
    change 10*(N:ℝ) ≤ 2*(m:ℝ)*scale N
    linarith only [hh,mul_le_mul_of_nonneg_left (scale_large h)
      (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]

lemma apply_paid {N : ℕ} (hN : 2^30 ≤ N) {c v : ℝ} (hc : 0 ≤ c) (hv : c ≤ v)
    (hc' : Window (clipped N (N/100000) (badPool N)) (N/100000)
      (c*(N/100000:ℕ)*scale N/N))
    (hv' : Window (badPool N) (N/100000) (v*(N/100000:ℕ)*scale N/N))
    {D : ℝ} (hD : (995016/1000000)*c^2+4/100000*(v^2-c^2) ≤ D) :
    Works D N := by
  let m := N/100000
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hm : (N:ℝ) ≤ 100010*m := by exact_mod_cast (show N ≤ 100010*m by unfold m;omega)
  have hj : 100000*(m:ℝ) ≤ N := by exact_mod_cast (show 100000*m ≤ N by unfold m;omega)
  have hs : 0 ≤ scale N := by linarith [scale_large hN]
  obtain ⟨h₁,h₂⟩ := size_bound hN
  refine ⟨h₁,h₂,?_⟩
  have he : m ≤ 999*m := by omega
  have main := clipped_bound (N:=N) pool_lt he (by unfold m;omega) (by positivity)
    (by gcongr) hc' hv'
  change (N:ℝ)*price (badPool N) (ends m (999*m)) ≤ D*(((ends m (999*m)).card:ℝ)*scale N)^2
  apply (mul_le_mul_of_nonneg_left main hp.le).trans
  rw [ends_card he,mul_add (N:ℝ)]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  rw [add_mul]
  apply add_le_add (average_bound hp hm le_rfl)
  change (N:ℝ)*(16*(m:ℝ)*((v*m*scale N/N)^2 - (c*m*scale N/N)^2)) ≤ _
  have hq : 0 ≤ v^2-c^2 := sub_nonneg.mpr (pow_le_pow_left₀ hc hv _)
  have hk : (m:ℝ)/N ≤ 1/100000 := by
    rw [div_le_div_iff₀ hp (by norm_num)];linarith only [hj]
  calc
    _ = ((m:ℝ)/N) * (4*(v^2-c^2)) * ((2*m)*scale N)^2 := by field_simp;ring
    _ ≤ (1/100000) * (4*(v^2-c^2)) * ((2*m)*scale N)^2 := by gcongr
    _ = _ := by ring

def Ordinary (N : ℕ) :=
  Control N (badPool N) (4007649/1000000) (1/100000000000) ∧
  Control N (clipped N (N/100000) (badPool N)) (3682999/1000000) (1/10000000000)

def Regular (N : ℕ) :=
  Control N (badPool N) (3526667/1000000-1) (1/10000000000)

theorem explicit_cost {N : ℕ} (hN : 2^30 ≤ N) (h : Ordinary N) :
    Works (13497057/1000000) N :=
  apply_paid hN (c:=368301/100000) (v:=4007651/1000000) (by norm_num) (by norm_num)
    (control_window hN h.2 (by norm_num) (by norm_num))
    (control_window hN h.1 (by norm_num) (by norm_num)) (by norm_num)

theorem explicit_better {N : ℕ} (hN : 2^30 ≤ N) (h : Regular N) :
    Works (6352284/1000000) N := by
  let m := N/100000
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hm : (N:ℝ) ≤ 100010*m := by exact_mod_cast (show N ≤ 100010*m by unfold m;omega)
  have hw := control_window hN (show Control _ _ _ _ from h)
    (c:=2526678/1000000) (by norm_num) (by norm_num)
  have he : m ≤ 999*m := by omega
  have hc := end_energy pool_lt hw he (by unfold m;omega)
  unfold Regular at h
  obtain ⟨h₁,h₂⟩ := size_bound hN
  refine ⟨h₁,h₂,?_⟩
  apply (mul_le_mul_of_nonneg_left hc hp.le).trans
  change _ ≤ (6352284/1000000:ℝ)*(((ends m (999*m)).card:ℝ)*scale N)^2
  rw [ends_card he]
  push_cast
  exact average_bound hp hm (by norm_num)

def UniformInput :=
  ∃ M : ℕ, ∀ N ≥ M, Even N → Ordinary N

open scoped Classical in
def FullThin (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ((((range (X+1)).filter fun N => Even N ∧ ¬P N).card:ℝ) ≤ C*(X:ℝ)^(1/3 + ε))

theorem deterministic (h1 : UniformInput) (h2 : FullThin Regular) :
    (∃ M : ℕ, ∀ N ≥ M, Even N → Works (13497057/1000000) N) ∧
    Thin (Works (6352284/1000000)) := by
  classical
  constructor
  · obtain ⟨M,h⟩ := h1
    exact ⟨max M (2^30),fun N hn he =>
      explicit_cost (by omega) (h N (by omega) he)⟩
  apply move_exceptions (P:=Regular)
  · intro e he
    obtain ⟨C,hC,h⟩ := h2 e he
    refine ⟨C,hC,fun X hX => le_trans ?_ (h X hX)⟩
    exact Nat.cast_le.mpr (card_le_card (fun N hn => by
      obtain ⟨hr,hev,hn'⟩ := bad_member.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hr).2),hev,hn'⟩))
  · exact fun _ hn _ => explicit_better (by omega)

lemma works_search {D : ℝ} {N : ℕ} (h : Works D N) (hd : D ≤ 10) :
    Admissible N (badPool N) (scale N) 10 :=
  ⟨aN N,h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))⟩

/-- The same fixed interval recurs along any unbounded obstruction. -/
def obstruction (j N : ℕ) : Prop :=
  Even N ∧ ¬Regular N ∧ ¬fixed (317/100) j N ∧
  Works (13497057/1000000) N ∧ ¬Admissible N (badPool N) (scale N) 10

lemma many_bad (h : ¬Parent) (M : ℕ) :
    ∃ N ≥ M, Even N ∧ ¬Admissible N (badPool N) (scale N) 10 := by
  by_contra! he
  apply h
  change ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N → Admissible N (badPool N) (scale N) 10
  exact ⟨max M 4,by omega,fun N hn => he N (by omega)⟩

theorem one_interval (h : UniformInput) (h0 : ¬ Parent) :
    ∃ j < 10^10, ∀ M : ℕ, ∃ N ≥ M, obstruction j N := by
  classical
  obtain ⟨M,hM⟩ := h
  by_contra! only
  choose v hv using only
  obtain ⟨N,hn,he,hn'⟩ := many_bad h0
    (max (max M (10^11)) ((range (10^10)).sup (fun j => if hj : j < 10^10 then v j hj else 0)))
  have hl : 10^11 ≤ N := by omega
  have hu : 2^30 ≤ N := by omega
  have hr : ¬ Regular N := fun z => hn' (works_search (explicit_better hu z) (by norm_num))
  have ha : ∀ j < 10^10, fixed (317/100) j N := by
    intro j hj
    by_contra hf
    have hb := Finset.le_sup (s:=range (10^10)) (f:=fun i => if h : i < 10^10 then v i h else 0)
      (mem_range.mpr hj)
    simp only [dite_eq_left hj] at hb
    exact (hv j hj N (hb.trans ((le_max_right _ _).trans hn)))
      ⟨he,hr,hf,explicit_cost hu (hM N (by omega) he),hn'⟩
  apply hn'
  exact parent_criterion (by omega) pool_lt (scale_large hu)
    (transfer hl (by linarith only [(floor_bound hl).1,(floor_bound hl).2]) ha)

end
end G018Shift
#print axioms G018Shift.explicit_cost
#print axioms G018Shift.explicit_better
#print axioms G018Shift.deterministic
#print axioms G018Shift.one_interval
