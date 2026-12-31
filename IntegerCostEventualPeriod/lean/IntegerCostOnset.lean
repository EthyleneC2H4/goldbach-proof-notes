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

#print axioms Conjectures.Goldbach.IntegerCostEventualPeriod

/-!
A uniform onset bound. If H bounds the sizes of minimal positive
feasible pairs in the scale coordinate, an optimal period h starts
no later than (h-1)(H-1). This H is independent of the objective.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace IntegerCostShift
open Finset
variable {f g : ℕ → ℕ} {h H n k u v : ℕ}

def Defect (f : ℕ → ℕ) (h n : ℕ) := f n * h - f h * n

def Fresh (g : ℕ → ℕ) (h t : ℕ) :=
  ∀ s < t, s % h = t % h → g t < g s

def cheap (g : ℕ → ℕ) (h t : ℕ) :=
  ((range (t+1)).filter (fun s => g s ≤ g t)).image (fun s => s%h)

lemma mem_cheap : k ∈ cheap g h n ↔ ∃ s ≤ n, g s ≤ g n ∧ s%h=k := by
  simp only [cheap,mem_image,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc]

theorem fresh_bound (hp : 0 < h)
    (hsub : ∀ a b : ℕ, g (a+b) ≤ g a + g b)
    (hcut : ∀ t, 0 < t → ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ g t = g u+g v)
    (hf : Fresh g h n) : n ≤ (h-1)*H := by
  have bound (t : ℕ) (ht : Fresh g h t) : t+H ≤ (cheap g h t).card * H := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hit : t%h ∈ cheap g h t := mem_cheap.mpr ⟨t,le_rfl,le_rfl,rfl⟩
      rcases Nat.eq_zero_or_pos t with rfl|hu
      · have h₀ := card_pos.mpr ⟨_,hit⟩
        simpa only [zero_add,one_mul] using Nat.mul_le_mul_right H (show 1 ≤ _ from h₀)
      obtain ⟨a,b,he,hb,hB,hg⟩ := hcut t hu
      have ha : a < t := by omega
      have hf' : Fresh g h a := by
        intro r hr hs
        have hz : (r+b)%h = t%h := by
          rw [← he,Nat.add_mod,hs,← Nat.add_mod]
        have := ht (r+b) (by omega) hz
        have := hsub r b
        omega
      have hc : cheap g h a ⊂ cheap g h t := by
        constructor
        · intro j hj
          obtain ⟨r,hr,hy,hs⟩ := mem_cheap.mp hj
          exact mem_cheap.mpr ⟨r,by omega,by omega,hs⟩
        intro hh
        obtain ⟨r,hr,hy,hs⟩ := mem_cheap.mp (hh hit)
        have := ht r (by omega) hs
        omega
      have hm := Nat.mul_le_mul_right H (card_lt_card hc)
      rw [Nat.succ_mul] at hm
      have := ih a ha hf'
      omega
  have hs : cheap g h n ⊆ range h := by
    intro j hj
    obtain ⟨r,_,_,rfl⟩ := mem_cheap.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hh := (bound n hf).trans (Nat.mul_le_mul_right H (card_le_card hs))
  rw [card_range] at hh
  rw [Nat.sub_mul,one_mul]
  omega

lemma same_residue (hd : ∀ a, g (a+h) ≤ g a)
    (hu : u ≤ v) (he : u%h=v%h) : g v ≤ g u := by
  have e : v = u + h*(v/h-u/h) := by
    rw [Nat.mul_sub]
    have := Nat.mod_add_div u h
    have := Nat.mod_add_div v h
    omega
  have hstep (r : ℕ) : g (u+h*r) ≤ g u := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (hd _).trans ih
  exact e.symm ▸ hstep (v/h-u/h)

theorem threshold (hp : 0 < h)
    (hsub : ∀ a b : ℕ, g (a+b) ≤ g a + g b)
    (hcut : ∀ t, 0 < t → ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ g t = g u+g v)
    (hz : g h = 0) (ht : (h-1)*(H-1) ≤ n) : g (n+h) = g n := by
  have hd (a) : g (a+h) ≤ g a := by simpa only [hz,add_zero] using hsub a h
  refine le_antisymm (hd n) ?_
  by_contra! hv
  have hf : Fresh g h (n+h) := by
    intro s hs he
    rw [Nat.add_mod_right] at he
    have hsn : s ≤ n := by
      by_contra! ha
      have hd₁ : n / h < s / h := by
        by_contra! hu
        have := Nat.mul_le_mul_left h hu
        have := Nat.mod_add_div n h
        have := Nat.mod_add_div s h
        omega
      have := Nat.mul_le_mul_left h hd₁
      rw [Nat.mul_succ] at this
      have := Nat.mod_add_div n h
      have := Nat.mod_add_div s h
      omega
    exact hv.trans_le (same_residue hd hsn he)
  have hj := fresh_bound hp hsub hcut hf
  rw [Nat.mul_sub, mul_one] at ht
  omega

def Cut (f : ℕ → ℕ) (H : ℕ) := ∀ t, 0 < t →
  ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ f t = f u + f v

lemma shorten (hc : Cut f H) (hp : 0 < h)
    (hl : ∀ t, f h * t ≤ f t * h) :
    ∃ v, 0 < v ∧ v ≤ H ∧ ∀ t, f v * t ≤ f t * v := by
  obtain ⟨u,v,he,hv,hV,hf⟩ := hc _ hp
  have he' : f v*h=f h*v := by
    have ha := hl u
    have hb := hl v
    have hw : f u*h+f v*h = f h*u + f h*v := by
      rw [← add_mul,← mul_add,he,← hf]
    omega
  refine ⟨v,hv,hV,fun t => Nat.le_of_mul_le_mul_right ?_ hp⟩
  rw [mul_right_comm (f v),he',mul_right_comm (f h),mul_right_comm (f t)]
  exact Nat.mul_le_mul_right v (hl t)

theorem onset (hc : Cut f H) (ha : ∀ i j, f (i+j) ≤ f i+f j)
    (hp : 0 < h) (hl : ∀ t, f h * t ≤ f t * h)
    (ht : (h-1)*(H-1) ≤ n) : f (n+h) = f n + f h := by
  let g := Defect f h
  have hsub (i j) : g (i+j) ≤ g i + g j := by
    have hh := Nat.mul_le_mul_right h (ha i j)
    rw [add_mul] at hh
    dsimp only [g,Defect]
    rw [mul_add]
    omega
  have hcut : Cut g H := by
    intro t ht'
    obtain ⟨a,b,rfl,hb,hB,he⟩ := hc t ht'
    refine ⟨a,b,rfl,hb,hB,?_⟩
    have h₁ := hl a
    have h₂ := hl b
    dsimp only [g,Defect]
    rw [he,add_mul,mul_add]
    omega
  have hstep := threshold hp hsub hcut (by simp [g,Defect]) ht
  have hm := hl n
  have hu := hl (n+h)
  dsimp only [g,Defect] at hstep
  rw [mul_add] at hstep hu
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [add_mul]
  omega

variable {V I : Type} [Fintype V]
def Optimal (F : ℕ → (V → ℕ) → Prop) (w : V → ℕ) (f : ℕ → ℕ) :=
  ∀ t, (∃ y, F t y ∧ cost w y = f t) ∧ ∀ y, F t y → f t ≤ cost w y

lemma cuts_uniform (F : ℕ → (V → ℕ) → Prop)
    (hadd : ∀ t u x y, F t x → F u y → F (t+u) (fun v => x v+y v))
    (hsub : ∀ t u x y, F t x → F u y → t ≤ u → x ≤ y →
      F (u-t) (fun v => y v-x v)) :
    ∃ H : ℕ, 0 < H ∧ ∀ (w : V → ℕ) (f : ℕ → ℕ), Optimal F w f →
      Cut f H ∧ (∀ i j, f (i+j) ≤ f i+f j) := by
  classical
  let S : Set (ℕ × (V → ℕ)) := {z | 0 < z.1 ∧ F z.1 z.2}
  obtain ⟨T,hT,cover⟩ := finite_basis S
  refine ⟨max 1 (T.sup Prod.fst),by omega,?_⟩
  intro w f opt
  have hsum (i j) : f (i+j) ≤ f i+f j := by
    obtain ⟨x,hx,ex⟩ := (opt i).1
    obtain ⟨y,hy,ey⟩ := (opt j).1
    simpa only [cost_add,ex,ey] using (opt _).2 _ (hadd _ _ _ _ hx hy)
  refine ⟨?_,hsum⟩
  intro t ht
  obtain ⟨x,hx,ex⟩ := (opt t).1
  obtain ⟨a,ha,hax⟩ := cover (t,x) ⟨ht,hx⟩
  have hav : a.1 ≤ t := hax.1
  have hay : a.2 ≤ x := hax.2
  have hv := (hT a ha).2
  have hu := (opt _).2 _ (hsub a.1 t a.2 x hv hx hav hay)
  have hw := (opt _).2 _ hv
  have hm := Nat.add_le_add hu hw
  rw [cost_sub w hay,ex] at hm
  refine ⟨t-a.1,a.1,Nat.sub_add_cancel hav,(hT a ha).1,
    (le_sup (f:=Prod.fst) ha).trans (le_max_right _ _),le_antisymm ?_ hm⟩
  simpa only [Nat.sub_add_cancel hav] using hsum (t-a.1) a.1

theorem uniform_bound (F : ℕ → (V → ℕ) → Prop)
    (ht : ∀ t, ∃ y, F t y)
    (hadd : ∀ t u x y, F t x → F u y → F (t+u) (fun v => x v+y v))
    (hsub : ∀ t u x y, F t x → F u y → t ≤ u → x ≤ y →
      F (u-t) (fun v => y v-x v)) :
    ∃ H : ℕ, 0 < H ∧ ∀ w : V → ℕ, ∃ f : ℕ → ℕ, Optimal F w f ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ (∀ t, f h*t ≤ f t*h) ∧
        ∀ t ≥ (h-1)*(H-1), f (t+h) = f t + f h := by
  obtain ⟨H,hH,hC⟩ := cuts_uniform F hadd hsub
  refine ⟨H,hH,fun w => ?_⟩
  obtain ⟨f,hf,b,hb,hl,_⟩ := result F w ht hadd hsub
  obtain ⟨hc,ha⟩ := hC w f hf
  obtain ⟨h,hp,hh,hr⟩ := shorten hc hb hl
  exact ⟨f,hf,h,hp,hh,hr,fun _ h₀ => onset hc ha hp hr h₀⟩

def SystemOK (L R : I → V → ℕ) (a b : I → ℕ) (t : ℕ) (y : V → ℕ) :=
  ∀ i, cost (L i) y + t*a i = cost (R i) y + t*b i

theorem ray_bound (L R : I → V → ℕ) (a b : I → ℕ) (x : V → ℕ)
    (hx : SystemOK L R a b 1 x) :
    ∃ H : ℕ, 0 < H ∧ ∀ w : V → ℕ, ∃ f : ℕ → ℕ, Optimal (SystemOK L R a b) w f ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ (∀ t, f h*t ≤ f t*h) ∧
        ∀ t ≥ (h-1)*(H-1), f (t+h) = f t + f h := by
  apply uniform_bound (SystemOK L R a b)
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

theorem optimizer_lift {F : ℕ → (V → ℕ) → Prop} {w z x : V → ℕ}
    (hadd : ∀ t u x y, F t x → F u y → F (t+u) (fun v => x v+y v))
    (hx : F n x) (hz : F h z) (ex : cost w x = f n) (ez : cost w z = f h)
    (ht : ∀ t ≥ n, f (t+h) = f t+f h) (j : ℕ) :
    F (n+j*h) (fun v => x v+j*z v) ∧
    cost w (fun v => x v+j*z v) = f (n+j*h) := by
  induction j with
  | zero => simpa only [zero_mul,add_zero] using And.intro hx ex
  | succ j ih =>
    have hh := hadd _ _ _ _ ih.1 hz
    simp only [Nat.succ_mul,← add_assoc]
    refine ⟨hh,?_⟩
    rw [cost_add,ih.2,ez,ht _ (by omega)]

end IntegerCostShift
#print axioms IntegerCostShift.fresh_bound
#print axioms IntegerCostShift.threshold
#print axioms IntegerCostShift.shorten
#print axioms IntegerCostShift.onset
#print axioms IntegerCostShift.cuts_uniform
#print axioms IntegerCostShift.ray_bound
#print axioms IntegerCostShift.optimizer_lift
