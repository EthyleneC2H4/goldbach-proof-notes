import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Use Dickson's lemma on the positive feasible pairs. An extremal
slope is attained on their finite lower basis. After clearing the
denominator the cost defect is nonnegative and weakly decreases
after one period. A minimum of the sum over an entire period
then forces every step on the tail to be an equality.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace IntegerCostShift
open Finset
variable {V I : Type} [Fintype V]

def cost (w y : V → ℕ) := ∑ v, w v * y v

lemma cost_add (w x y : V → ℕ) :
    cost w (fun i => x i + y i) = cost w x + cost w y := by
  simp only [cost,mul_add,sum_add_distrib]

lemma cost_sub (w : V → ℕ) {x y : V → ℕ} (h : x ≤ y) :
    cost w (fun i => y i - x i) + cost w x = cost w y := by
  rw [← cost_add]
  exact congrArg _ (funext fun i => Nat.sub_add_cancel (h i))

lemma cost_mul (w x : V → ℕ) (t : ℕ) :
    cost w (fun i => t * x i) = t * cost w x := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm ..)

lemma finite_basis {α : Type} [PartialOrder α] [WellQuasiOrderedLE α] (S : Set α) :
    ∃ T : Finset α, (∀ a ∈ T, a ∈ S) ∧ ∀ a ∈ S, ∃ b ∈ T, b ≤ a := by
  classical
  let U := {b : α | Minimal (· ∈ S) b}
  have ha : IsAntichain (· ≤ ·) U := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hf : U.Finite := ha.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  refine ⟨hf.toFinset,fun a h => (show a ∈ U from hf.mem_toFinset.mp h).1,?_⟩
  intro a h
  obtain ⟨b,hb,hc⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal h
  exact ⟨b,hf.mem_toFinset.mpr hc,hb⟩

lemma periodic (g : ℕ → ℕ) (h : ℕ) (hstep : ∀ t, g (t+h) ≤ g t) :
    ∃ n, ∀ t ≥ n, g (t+h) = g t := by
  classical
  let c := fun n => ∑ i ∈ range h, g (n+i)
  have e (n : ℕ) : c (n+1) + g n = c n + g (n+h) := by
    let u := fun i => g (n+i)
    have hh := (sum_range_succ' u h).symm.trans (sum_range_succ u h)
    simpa only [c,u,Nat.add_zero,add_assoc,add_comm 1] using hh
  obtain ⟨n,hn⟩ := Nat.find_spec (show ∃ m, ∃ n, c n = m from ⟨_,0,rfl⟩)
  have hm (i : ℕ) : c n ≤ c i := by
    rw [hn]
    exact Nat.find_min' _ ⟨i,rfl⟩
  have hb (i : ℕ) (hi : n ≤ i) : c i = c n := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih => have := e i;have := hstep i;have := hm (i+1);omega
  refine ⟨n,fun t ht => ?_⟩
  have := e t
  have := hb t ht
  have := hb (t+1) (by omega)
  omega

lemma result (F : ℕ → (V → ℕ) → Prop) (w : V → ℕ)
    (ht : ∀ t, ∃ y, F t y)
    (hadd : ∀ t u x y, F t x → F u y → F (t+u) (fun v => x v+y v))
    (hsub : ∀ t u x y, F t x → F u y → t ≤ u → x ≤ y →
      F (u-t) (fun v => y v-x v)) :
    ∃ f : ℕ → ℕ, (∀ t, (∃ y, F t y ∧ cost w y = f t) ∧
      (∀ y, F t y → f t ≤ cost w y)) ∧
      ∃ h : ℕ, 0 < h ∧ (∀ t, f h * t ≤ f t * h) ∧
        ∃ N : ℕ, ∀ t ≥ N, f (t+h) = f t + f h := by
  classical
  have poss (t : ℕ) : ∃ m, ∃ y, F t y ∧ cost w y = m := by
    obtain ⟨y,hy⟩ := ht t
    exact ⟨_,y,hy,rfl⟩
  let f := fun t => Nat.find (poss t)
  have he (t) : ∃ y, F t y ∧ cost w y = f t := Nat.find_spec (poss t)
  have hm (t y) (hy : F t y) : f t ≤ cost w y := Nat.find_min' (poss t) ⟨y,hy,rfl⟩
  refine ⟨f,fun t => ⟨he t,hm t⟩,?_⟩
  let S : Set (ℕ × (V → ℕ)) := {z | 0 < z.1 ∧ F z.1 z.2}
  obtain ⟨T,hT,cover⟩ := finite_basis S
  obtain ⟨x,hx⟩ := ht 1
  obtain ⟨b,hb,_⟩ := cover (1,x) ⟨Nat.zero_lt_one,hx⟩
  obtain ⟨z,hz,hs⟩ := exists_min_image T (fun i => (cost w i.2:ℚ) / i.1) ⟨b,hb⟩
  let h := z.1
  have hp : 0 < h := (hT z hz).1
  have lower (t : ℕ) (y : V → ℕ) (hy : F t y) : f h * t ≤ cost w y * h := by
    induction t using Nat.strong_induction_on generalizing y with
    | ind t ih =>
      rcases Nat.eq_zero_or_pos t with rfl|ht'
      · simp
      obtain ⟨u,hu,hsu⟩ := cover (t,y) ⟨ht',hy⟩
      have hu' : 0 < u.1 := (hT u hu).1
      have hu₁ : u.1 ≤ t := hsu.1
      have hu₂ : u.2 ≤ y := hsu.2
      have hratio : cost w z.2*u.1 ≤ cost w u.2*h := by
        have h₀ : 0 < z.1 := hp
        exact_mod_cast (div_le_div_iff₀ (by positivity : (0:ℚ) < z.1)
          (by positivity : (0:ℚ) < u.1)).mp (hs u hu)
      have hsmall := (Nat.mul_le_mul_right u.1 (hm h z.2 (hT z hz).2)).trans hratio
      have hrest := ih (t-u.1) (by omega) _ (hsub _ _ _ _ (hT u hu).2 hy hu₁ hu₂)
      have hsum := Nat.add_le_add hrest hsmall
      rw [← Nat.mul_add,← Nat.add_mul,cost_sub w hu₂,Nat.sub_add_cancel hu₁] at hsum
      exact hsum
  have hlow (t) : f h * t ≤ f t * h := by
    obtain ⟨y,hy,ey⟩ := he t
    rw [← ey]
    exact lower t y hy
  have hadd' (t) : f (t+h) ≤ f t + f h := by
    obtain ⟨y,hy,ey⟩ := he t
    obtain ⟨z',hz',ez⟩ := he h
    simpa only [cost_add,ey,ez] using hm _ _ (hadd t h y z' hy hz')
  let g := fun t => f t*h - f h*t
  have hstep (t) : g (t+h) ≤ g t := by
    have hh := Nat.mul_le_mul_right h (hadd' t)
    rw [Nat.add_mul] at hh
    dsimp only [g]
    rw [Nat.mul_add];omega
  obtain ⟨N,hN⟩ := periodic g h hstep
  refine ⟨h,hp,hlow,N,fun t ht' => ?_⟩
  have hh := hN t ht'
  have hv := hlow t
  have hv' := hlow (t+h)
  apply Nat.eq_of_mul_eq_mul_right hp
  dsimp only [g] at hh
  rw [Nat.mul_add] at hh hv'
  rw [Nat.add_mul]
  omega

end IntegerCostShift
open IntegerCostShift in
theorem Conjectures.Goldbach.IntegerCostEventualPeriod : (by
  classical
  exact ∀ (V I : Type) [Fintype V] (L R : I → V → ℕ) (a b : I → ℕ)
    (w x : V → ℕ),
    let cost := fun u y : V → ℕ => ∑ v, u v * y v
    let ok := fun t (y : V → ℕ) => ∀ i, cost (L i) y + t*a i = cost (R i) y + t*b i
    ok 1 x → ∃ f : ℕ → ℕ,
      (∀ t, (∃ y, ok t y ∧ cost w y = f t) ∧ (∀ y, ok t y → f t ≤ cost w y)) ∧
      ∃ h : ℕ, 0 < h ∧ (∀ t, f h * t ≤ f t * h) ∧
        ∃ N : ℕ, ∀ t ≥ N, f (t+h) = f t + f h) := by
  intro V I inst L R a b w x
  dsimp only
  intro hx
  let F := fun t (y : V → ℕ) => ∀ i, cost (L i) y + t*a i = cost (R i) y + t*b i
  change F 1 x at hx
  apply result F w
  · intro t
    refine ⟨fun v => t*x v,fun i => ?_⟩
    rw [cost_mul,cost_mul,← mul_add,← mul_add]
    apply congrArg (t * ·)
    simpa only [one_mul] using hx i
  · intro t u y z hy hz i
    rw [cost_add,cost_add,add_mul,add_mul]
    have := hy i
    have := hz i
    omega
  intro t u y z hy hz ht hu i
  have := hy i
  have := hz i
  have hL := cost_sub (L i) hu
  have hR := cost_sub (R i) hu
  have ha := Nat.add_mul (u-t) t (a i)
  have hb := Nat.add_mul (u-t) t (b i)
  rw [Nat.sub_add_cancel ht] at ha hb
  omega
