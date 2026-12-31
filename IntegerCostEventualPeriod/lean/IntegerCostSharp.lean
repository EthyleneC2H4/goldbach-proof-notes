import IntegerCostOnset
import Mathlib.Algebra.BigOperators.Fin

/-!
Attainment of the uniform onset bound for every h ≥ 2. The single
constraint uses three nonnegative integral variables with weights
1,h,h+1, and the objective charges only the first variable.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace IntegerCostShift
namespace Coins
variable {h n : ℕ} {f : ℕ → ℕ}
def triple (a b c : ℕ) (i : Fin 3) :=
  if i=0 then a else if i=1 then b else c

def weights := triple 1 0 0
def size (h : ℕ) := triple 1 h (h+1)
def feasible (h : ℕ) :=
  SystemOK (fun _ : Unit => size h) (fun _ _ => 0) (fun _ => 0) (fun _ => 1)

lemma cost_eq (x : Fin 3 → ℕ) : cost weights x = x 0 := by
  simp [cost,weights,triple]

lemma feas (x : Fin 3 → ℕ) : feasible h n x ↔ x 0 + h*x 1 + (h+1)*x 2 = n := by
  simp [feasible,SystemOK,cost,size,triple,Fin.sum_univ_succ,add_assoc]

lemma make (a b c : ℕ) :
    feasible h (a+h*b+(h+1)*c) (triple a b c) := by
  rw [feas]
  simp [triple]

lemma unroll {x : Fin 3 → ℕ} (hopt : Optimal (feasible h) weights f)
    (hx : feasible h n x) : f n ≤ x 0 :=
  (hopt n).2 x hx |>.trans_eq (cost_eq x)

lemma add (h n m : ℕ) (x y : Fin 3 → ℕ)
    (hx : feasible h n x) (hy : feasible h m y) :
    feasible h (n+m) (fun i => x i+y i) := by
  rw [feas] at hx hy ⊢
  simp only [mul_add]
  omega

lemma sub (h n m : ℕ) (x y : Fin 3 → ℕ)
    (hx : feasible h n x) (hy : feasible h m y) (ht : n ≤ m) (hl : x ≤ y) :
    feasible h (m-n) (fun i => y i-x i) := by
  rw [feas] at hx hy ⊢
  have h₀ := hl 0
  have h₁ := Nat.mul_le_mul_left h (hl 1)
  have h₂ := Nat.mul_le_mul_left (h+1) (hl 2)
  rw [Nat.mul_sub,Nat.mul_sub]
  have := Nat.sub_add_cancel h₀
  have := Nat.sub_add_cancel h₁
  have := Nat.sub_add_cancel h₂
  have := Nat.sub_add_cancel ht
  omega

lemma exists_opt (h : ℕ) : ∃ f, Optimal (feasible h) weights f := by
  have hit (t : ℕ) : ∃ y, feasible h t y := by
    refine ⟨triple t 0 0,?_⟩
    simpa only [mul_zero,add_zero] using make (h:=h) t 0 0
  obtain ⟨f,hf,_⟩ := result (feasible h) weights hit (add h) (sub h)
  exact ⟨f,hf⟩

lemma subadd (ho : Optimal (feasible h) weights f) (n m : ℕ) :
    f (n+m) ≤ f n+f m := by
  obtain ⟨x,hx,he⟩ := (ho n).1
  obtain ⟨y,hy,hg⟩ := (ho m).1
  simpa only [cost_add,he,hg] using (ho (n+m)).2 _ (add h n m _ _ hx hy)

lemma make_le (ho : Optimal (feasible h) weights f) (a b c : ℕ) :
    f (a+h*b+(h+1)*c) ≤ a := unroll ho (make a b c)

lemma at_h (ho : Optimal (feasible h) weights f) : f h = 0 := by
  have := make_le ho 0 1 0
  simpa using this

lemma cuts (hh : 2 ≤ h) (ho : Optimal (feasible h) weights f) : Cut f (h+1) := by
  intro t ht
  obtain ⟨x,hx,he⟩ := (ho t).1
  rw [feas] at hx
  rw [cost_eq] at he
  have hh' (a b c v : ℕ) (hv : 0<v) (hv' : v ≤ h+1)
      (hg : a+h*b+(h+1)*c+v=t) (hu : a + f v ≤ f t) :
      ∃ u v, u+v=t ∧ 0<v ∧ v ≤ h+1 ∧ f t = f u + f v := by
    refine ⟨_,v,hg,hv,hv',le_antisymm ?_ ?_⟩
    · exact hg ▸ subadd ho (a+h*b+(h+1)*c) v
    exact (Nat.add_le_add_right (make_le ho a b c) _).trans hu
  by_cases h₀ : 0 < x 0
  · have hunit : f 1 ≤ 1 := by simpa using make_le ho 1 0 0
    exact hh' (x 0-1) (x 1) (x 2) 1 Nat.zero_lt_one (by omega) (by omega) (by omega)
  by_cases h₁ : 0 < x 1
  · have hmul := Nat.mul_add h (x 1-1) 1
    rw [Nat.sub_add_cancel h₁,mul_one] at hmul
    exact hh' (x 0) (x 1-1) (x 2) h (by omega) (by omega) (by omega)
      (by rw [at_h ho];omega)
  have h₂ : 0 < x 2 := by
    by_contra! h'
    rw [show x 1=0 by omega,show x 2=0 by omega,mul_zero,mul_zero] at hx
    omega
  have hy : f (h+1) ≤ 0 := by simpa using make_le ho 0 0 1
  have hmul := Nat.mul_add (h+1) (x 2-1) 1
  rw [Nat.sub_add_cancel h₂,mul_one] at hmul
  exact hh' (x 0) (x 1) (x 2-1) (h+1) (by omega) le_rfl (by omega) (by omega)

/-- The last failure is exactly one before (h-1)(H-1), for H=h+1. -/
theorem sharp (hh : 2 ≤ h) (ho : Optimal (feasible h) weights f) :
    Cut f (h+1) ∧ f h = 0 ∧
    ∀ N : ℕ, (∀ t ≥ N, f (t+h) = f t + f h) ↔ (h-1)*h ≤ N := by
  have ht := at_h ho
  have hc := cuts hh ho
  refine ⟨hc,ht,fun N => ⟨?_,?_⟩⟩
  · intro H
    by_contra! hl
    let t := (h-1)*h-1
    have he : t+1=(h-1)*h := Nat.sub_add_cancel (by omega : 1 ≤ (h-1)*h)
    have hm := H t (by unfold t;omega)
    rw [ht,add_zero] at hm
    have hnext := make_le ho 0 0 (h-1)
    have hx : 0+h*0+(h+1)*(h-1)=t+h := by
      rw [mul_zero,zero_add,add_mul,one_mul,mul_comm h]
      omega
    rw [hx,hm] at hnext
    obtain ⟨x,hhx,hc₀⟩ := (ho t).1
    rw [feas] at hhx
    rw [cost_eq] at hc₀
    have h₀ : x 0=0 := by omega
    rw [h₀,zero_add,add_mul,one_mul,← add_assoc,← mul_add] at hhx
    have hsm : x 1 + x 2 < h-1 := by
      by_contra! h₁
      have := Nat.mul_le_mul_left h h₁
      rw [mul_comm h (h-1)] at this
      omega
    have hlow := Nat.mul_le_mul_left h hsm
    rw [Nat.mul_succ,mul_comm h (h-1)] at hlow
    omega
  intro hN t ht'
  have h₀ (r) : f h*r ≤ f r*h := by simp [ht]
  exact onset hc (subadd ho) (by omega : 0 < h) h₀ (by simpa using hN.trans ht')

theorem examples (h : ℕ) (hh : 2 ≤ h) :
    ∃ f, Optimal (feasible h) weights f ∧ Cut f (h+1) ∧ f h = 0 ∧
      ∀ N : ℕ, (∀ t ≥ N, f (t+h) = f t + f h) ↔ (h-1)*h ≤ N := by
  obtain ⟨f,ho⟩ := exists_opt h
  exact ⟨f,ho,sharp hh ho⟩


lemma before (ho : Optimal (feasible h) weights f) (hl : n < h) : f n = n := by
  obtain ⟨x,hx,hc⟩ := (ho n).1
  rw [feas] at hx
  rw [cost_eq] at hc
  have hz : x 1 = 0 := by
    by_contra! hn
    have := Nat.le_mul_of_pos_right h (Nat.pos_of_ne_zero hn)
    omega
  have ht : x 2 = 0 := by
    by_contra! hn
    have := Nat.le_mul_of_pos_right (h+1) (Nat.pos_of_ne_zero hn)
    omega
  rw [hz,ht,mul_zero,mul_zero] at hx
  omega

theorem least_step (hh : 2 ≤ h) (ho : Optimal (feasible h) weights f) :
    IsLeast {r : ℕ | 0 < r ∧ ∀ t, f r*t ≤ f t*r} h := by
  have hz := at_h ho
  refine ⟨⟨by omega,fun _ => by simp [hz]⟩,?_⟩
  rintro r ⟨hr,hb⟩
  by_contra! hl
  have := hb h
  rw [before ho hl,hz,zero_mul] at this
  exact (Nat.mul_pos hr (by omega : 0<h)).not_ge this

theorem least_cut (hh : 2 ≤ h) (ho : Optimal (feasible h) weights f) :
    IsLeast {H : ℕ | Cut f H} (h+1) := by
  refine ⟨cuts hh ho,?_⟩
  intro H hH
  by_contra! hl
  obtain ⟨u,v,he,hv,hv',hf⟩ := hH (h+1) (by omega)
  have hz : f (h+1) ≤ 0 := by simpa using make_le ho 0 0 1
  rcases lt_or_ge v h with hl'|hl'
  · rw [before ho hl'] at hf
    omega
  rw [before ho (show u < h by omega)] at hf
  omega

end Coins
end IntegerCostShift
#print axioms IntegerCostShift.Coins.exists_opt
#print axioms IntegerCostShift.Coins.cuts
#print axioms IntegerCostShift.Coins.sharp
#print axioms IntegerCostShift.Coins.examples

#print axioms IntegerCostShift.Coins.least_step
#print axioms IntegerCostShift.Coins.least_cut
