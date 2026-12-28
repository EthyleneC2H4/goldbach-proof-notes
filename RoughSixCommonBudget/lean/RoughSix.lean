import Mathlib
import BadMass

/-!
# From six sector estimates to an eventual Goldbach statement

The six reviewed library estimates used in the assembly are recorded verbatim
in G018Net.Known. The open inputs have their own types below. The small-mass
result is imported as a proof. No argument assumes an unproved input silently.
-/

namespace G018Rough
open Finset Filter
open scoped Classical Topology
noncomputable section

private lemma hinge (t : ℝ) : (max t 0)^2 + (max (-t) 0)^2 = t^2 := by
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -t)]; ring
  · rw [max_eq_left h,max_eq_right (by linarith : -t ≤ 0)]; ring


-- The five-factor term has nonpositive sign. This follows from the shape of
-- the third centered difference of the squared hinge.
private lemma deriv_sq_pos (x : ℝ) :
    HasDerivAt (F []) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le,mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    change (max y 0)^2 = 0
    rw [max_eq_right (le_of_lt hy)];norm_num
  · subst x
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ => t⁻¹ • (F [] (0 + t) - F [] 0)) = fun t => max t 0 := by
      funext t
      change t⁻¹ * ((max (0+t) 0)^2 - (max (0:ℝ) 0)^2) = max t 0
      rcases le_or_gt t 0 with h|h
      · simp [max_eq_right h]
      · simp only [zero_add,max_eq_left h.le,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
        field_simp
    rw [he]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => max t 0) by fun_prop).continuousAt (x:=0)
  · rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    change (max y 0)^2 = y^2
    rw [max_eq_left (le_of_lt hy)]

private def T (x y t : ℝ) : ℝ :=
  max (t+x+y) 0 - max (t+x-y) 0 - (max (t-x+y) 0 - max (t-x-y) 0)

private lemma deriv_step {xs : List ℝ} {x t u v : ℝ}
    (h : HasDerivAt (F xs) u (t+x)) (g : HasDerivAt (F xs) v (t-x)) :
    HasDerivAt (F (x::xs)) (u-v) t := by
  have h₁ := h.comp t ((hasDerivAt_id' t).add_const x)
  have h₂ := g.comp t ((hasDerivAt_id' t).sub_const x)
  simp only [mul_one] at h₁ h₂
  exact h₁.sub h₂

private lemma deriv_two (x y t : ℝ) : HasDerivAt (F [x,y]) (2*T x y t) t := by
  have h (s : ℝ) := deriv_step (t:=s) (x:=y) (deriv_sq_pos (s+y)) (deriv_sq_pos (s-y))
  convert deriv_step (t:=t) (x:=x) (h (t+x)) (h (t-x)) using 1
  unfold T
  ring

private lemma tent_nonneg_arg {x y t : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (ht : 0 ≤ t) :
    T x y t = min (2*x) (max (x+y-t) 0) := by
  rw [T,max_eq_left (by linarith : 0 ≤ t+x+y),max_eq_left (by linarith : 0 ≤ t-x+y)]
  rcases le_or_gt (t+x-y) 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : t-x-y ≤ 0),
      min_eq_left (le_trans (by linarith : 2*x ≤ x+y-t) (le_max_left _ _))]
    ring
  rw [max_eq_left h.le]
  rcases le_total (t-x-y) 0 with h'|h'
  · rw [max_eq_right h',max_eq_left (by linarith : 0 ≤ x+y-t),
      min_eq_right (by linarith : x+y-t ≤ 2*x)]
    ring
  · rw [max_eq_left h',max_eq_right (by linarith : x+y-t ≤ 0),
      min_eq_right (by linarith : 0 ≤ 2*x)]
    ring

private lemma neg_pos (x : ℝ) : max (-x) 0 = max x 0 - x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ -x),max_eq_right h];ring
  · rw [max_eq_right (by linarith : -x ≤ 0),max_eq_left h];ring

private lemma tent_abs {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (t : ℝ) :
    T x y t = min (2*x) (max (x+y-|t|) 0) := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h];exact tent_nonneg_arg hx hy h
  rw [abs_of_nonpos h,← tent_nonneg_arg hx hy (neg_nonneg.mpr h)]
  unfold T
  rw [show -t+x+y = -(t-x-y) by ring,show -t+x-y = -(t-x+y) by ring,
    show -t-x+y = -(t+x-y) by ring,show -t-x-y = -(t+x+y) by ring,
    neg_pos,neg_pos,neg_pos,neg_pos]
  ring

private lemma reflect_two (x y t : ℝ) :
    F [x,y] t + F [x,y] (-t) = 8*x*y := by
  simp only [step]
  change (max (t+x+y) 0)^2 - (max (t+x-y) 0)^2 -
    ((max (t-x+y) 0)^2 - (max (t-x-y) 0)^2) +
    ((max (-t+x+y) 0)^2 - (max (-t+x-y) 0)^2 -
    ((max (-t-x+y) 0)^2 - (max (-t-x-y) 0)^2)) = 8*x*y
  rw [show -t+x+y = -(t-x-y) by ring,show -t+x-y = -(t-x+y) by ring,
    show -t-x+y = -(t+x-y) by ring,show -t-x-y = -(t+x+y) by ring]
  linear_combination hinge (t+x+y) - hinge (t+x-y) - hinge (t-x+y) + hinge (t-x-y)

private lemma even_three (x y z t : ℝ) : F [x,y,z] (-t) = F [x,y,z] t := by
  rw [step,step x [y,z] t, show -t+x = -(t-x) by ring, show -t-x = -(t+x) by ring]
  linarith only [reflect_two y z (t-x),reflect_two y z (t+x)]

private lemma flip_odd {l : List ℝ} (h : ∀ t, F l (-t) = F l t) (x t : ℝ) :
    F (x::l) (-t) = -F (x::l) t := by
  rw [step,step x l t, show -t+x = -(t-x) by ring, show -t-x = -(t+x) by ring,h,h]
  ring

private lemma flip_even {l : List ℝ} (h : ∀ t, F l (-t) = -F l t) (x t : ℝ) :
    F (x::l) (-t) = F (x::l) t := by
  rw [step,step x l t, show -t+x = -(t-x) by ring, show -t-x = -(t+x) by ring,h,h]
  ring

private lemma triple_falls {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : y ≤ z) :
    AntitoneOn (F [x,y,z]) (Set.Ici 0) := by
  have h (t : ℝ) :=
    deriv_step (t:=t) (x:=x) (deriv_two y z (t+x)) (deriv_two y z (t-x))
  have hf : Differentiable ℝ (F [x,y,z]) := fun t => (h t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn
    hf.differentiableOn ?_
  intro t ht
  have ht0 : 0 ≤ t := interior_subset ht
  have he : |t-x| ≤ |t+x| := by
    rw [abs_of_nonneg (add_nonneg ht0 hx),abs_le]
    constructor <;> linarith
  rw [(h t).deriv,tent_abs hy hz,tent_abs hy hz]
  have hm := min_le_min (le_refl (2*y)) (max_le_max
    (sub_le_sub_left he (y+z)) (le_refl (0:ℝ)))
  linarith

lemma mass_four (a b c d : ℝ) : F [a,b,c,d] 0 = 0 := by
  have h := flip_odd (even_three b c d) a 0
  rw [neg_zero] at h
  linarith

lemma mass_five (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hde : d ≤ e) : F [a,b,c,d,e] 0 ≤ 0 := by
  have h : |a-b| ≤ a+b := by rw [abs_le];constructor <;> linarith
  have h₀ := triple_falls hc hd hde (Set.mem_Ici.mpr (abs_nonneg (a-b))) (Set.mem_Ici.mpr (add_nonneg ha hb)) h
  have he : F [c,d,e] |a-b| = F [c,d,e] (a-b) := by
    rcases le_total 0 (a-b) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,even_three]
  rw [he] at h₀
  rw [step,zero_add,zero_sub,flip_odd (even_three c d e),step b [c,d,e] a]
  linarith

lemma mass_six (a b c d e f : ℝ) : F [a,b,c,d,e,f] 0 = 0 := by
  have h := flip_odd (flip_even (flip_odd (even_three d e f) c) b) a 0
  rw [neg_zero] at h
  linarith

lemma middle_zero (n : ℕ) (h4 : 4 ≤ n.primeFactorsList.length)
    (h6 : n.primeFactorsList.length ≤ 6) : weight n = 0 := by
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  unfold weight
  rcases e : n.primeFactorsList with
    _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨r,_|⟨f,l⟩⟩⟩⟩⟩⟩ <;>
    simp only [e,List.length_cons,List.length_nil] at h4 h6 <;> try omega
  · simp only [List.map_cons,List.map_nil,mass_four,max_self]
  · have hd : 1 ≤ d :=
      (Nat.prime_of_mem_primeFactorsList (n := n) (p := d) (by rw [e];simp)).one_lt.le
    rw [e] at hs
    have hdr : d ≤ r :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).2).1 _ List.mem_cons_self
    simp only [List.map_cons,List.map_nil]
    exact max_eq_right (mass_five _ _ _ _ _ (u_nn _ _) (u_nn _ _) (u_nn _ _) (u_nn _ _)
      (u_le n hd hdr))
  · have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [h,List.map_cons,List.map_nil,mass_six,max_self]

lemma one_factor (n : ℕ) (h : n.primeFactorsList.length = 1) :
    n.Prime ∧ weight n = 1 := by
  have hn : n ≠ 0 := by rintro rfl;simp at h
  have hp : n.Prime := by
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
    have he := Nat.prod_primeFactorsList hn
    rw [hp,List.prod_singleton] at he
    exact Nat.prime_of_mem_primeFactorsList (n:=n) (p:=n) (by rw [hp, he];simp)
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu : u n n = 1 := div_self hl.ne'
  refine ⟨hp,?_⟩
  unfold weight
  rw [Nat.primeFactorsList_prime hp,List.map_cons,List.map_nil,hu,step]
  change max ((max ((0:ℝ)+1) 0)^2 - (max (0-1) 0)^2) 0 = 1
  norm_num

lemma charge {n : ℕ} (hn : 2 ≤ n) (a s : ℝ) (ha : 0 ≤ a) :
    (if n.primeFactorsList.length ≤ 7 then weight n else 0) - a - s ≤
      (if n.Prime then 1 else (0:ℝ)) +
      (if n.primeFactorsList.length = 2 then weight n - a else 0) +
      ((if n.primeFactorsList.length = 3 then weight n - a else 0) - s) +
      (if n.primeFactorsList.length = 7 then weight n else 0) := by
  have h0 : 0 < n.primeFactorsList.length := by
    by_contra! h
    have he := List.length_eq_zero_iff.mp (by omega : n.primeFactorsList.length = 0)
    have hp := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [he,List.prod_nil] at hp
    omega
  have hm : 0 ≤ (if n.Prime then 1 else (0:ℝ)) := by split <;> norm_num
  by_cases h1 : n.primeFactorsList.length = 1
  · obtain ⟨hp,hw⟩ := one_factor n h1
    rw [ite_eq_left hp,hw,h1];norm_num;linarith
  by_cases h : 4 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 6
  · rw [middle_zero n h.1 h.2]
    split_ifs <;> first | omega | linarith
  split_ifs <;> first | omega | linarith

lemma total_bound {N : ℕ} (a s : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
  (∑ n ∈ hits N, ((if n.primeFactorsList.length ≤ 7 then weight n else 0) - a n - s n)) ≤
    (((hits N).filter Nat.Prime).card : ℝ) +
    (∑ n ∈ hits N, if n.primeFactorsList.length = 2 then weight n-a n else 0) +
    (∑ n ∈ hits N, ((if n.primeFactorsList.length = 3 then weight n-a n else 0)-s n)) +
    (∑ n ∈ hits N, if n.primeFactorsList.length = 7 then weight n else 0) := by
  have h : (((hits N).filter Nat.Prime).card:ℝ) =
      ∑ n ∈ hits N, if n.Prime then 1 else 0 := by
    rw [← Finset.sum_filter];simp
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n hn =>
    charge (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1 _ _ (ha n)

end
end G018Rough

namespace G018Net
open G018Rough

def Long : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let R := fun t : ℝ => -2*t*(1-t) -
      (-3*(max (1-4*t) 0)^2 + 8*(max (1-3*t) 0)^2 - 5*(max (1-2*t) 0)^2)/2
    let T := fun N : ℕ =>
      ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
        R (Real.log (d:ℝ)/Real.log (N:ℝ)) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    let A := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then a N n else 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      T N - A N ≤ (0.2466+ε)*Y N)

def SevenFirst : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone := fun N n : ℕ =>
      ∃ a b c d e f g : ℕ, n.primeFactorsList = [a,b,c,d,e,f,g] ∧ a^100 < N^9 ∧ N^9 ≤ c^100
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.0164+ε)*Y N)

def SevenThree : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone := fun N n : ℕ =>
      ∃ a b c d e f g : ℕ, n.primeFactorsList = [a,b,c,d,e,f,g] ∧ a^100 < N^9 ∧ c^100 < N^9
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.021738+ε)*Y N)

def TripLong : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let zone := fun N n : ℕ =>
      a N n = 0 ∧ s N n = 0 ∧ ∃ q r p : ℕ, n.primeFactorsList = [q,r,p] ∧ q*r ≤ p
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.852+ε)*Y N)

def TripTri : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let zone := fun N n : ℕ =>
      a N n = 0 ∧ s N n = 0 ∧ ∃ q r p : ℕ, n.primeFactorsList = [q,r,p] ∧ p < q*r
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.254889+ε)*Y N)

def Joint : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (3.57-ε)*Y N ≤
        ∑ n ∈ I N, ((if (X n).length ≤ 7 then b n else 0) - a N n - s N n))

def Semi : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, if (X n).length = 2 then b n - a N n else 0) ≤ (2.2466+ε)*Y N)

def Seven : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, if (X n).length = 7 then b n else 0) ≤ (0.0397+ε)*Y N)

def Triple : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, ((if (X n).length = 3 then b n - a N n else 0) - s N n)) ≤
        (1.2833+ε)*Y N)

def TripleAt (t : ℝ) : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, ((if (X n).length = 3 then b n - a N n else 0) - s N n)) ≤
        (t+ε)*Y N)

def Output (t : ℝ) : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (3.57-2.2466-t-0.0397-ε)*Y N ≤ (((I N).filter Nat.Prime).card:ℝ))

theorem net (t : ℝ) (hl : Joint) (h₂ : Semi) (h₇ : Seven) (h₃ : TripleAt t) :
    Output t := by
  classical
  let a := fun N n : ℕ =>
    if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
  let s := fun N n : ℕ =>
    if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
      n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
      (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
  have ha (N n) : 0 ≤ a N n := by unfold a;split <;> norm_num
  unfold Output
  intro C Y I ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨A,hA⟩ := hl _ hq
  obtain ⟨B,hB⟩ := h₂ _ hq
  obtain ⟨C',hC⟩ := h₇ _ hq
  obtain ⟨D,hD⟩ := h₃ _ hq
  refine ⟨A+B+C'+D,?_⟩
  intro N hn ev
  have H := hA N (by omega) ev
  have H₂ := hB N (by omega) ev
  have H₇ := hC N (by omega) ev
  have H₃ := hD N (by omega) ev
  simp only [log_map,List.length_map] at H H₂ H₇ H₃
  have t0 : (3.57 - ε/4)*Y N ≤ ∑ n ∈ hits N,
      ((if n.primeFactorsList.length ≤ 7 then weight n else 0)-a N n-s N n) := H
  have t2 : (∑ n ∈ hits N, if n.primeFactorsList.length = 2 then weight n-a N n else 0)
      ≤ (2.2466+ε/4)*Y N := H₂
  have t3 : (∑ n ∈ hits N, ((if n.primeFactorsList.length = 3 then weight n-a N n else 0)-s N n))
      ≤ (t+ε/4)*Y N := H₃
  have t7 : (∑ n ∈ hits N, if n.primeFactorsList.length = 7 then weight n else 0)
      ≤ (0.0397+ε/4)*Y N := H₇
  change _ ≤ (((hits N).filter Nat.Prime).card:ℝ)
  linarith only [t0,t2,t3,t7,total_bound (N:=N) (a N) (s N) (ha N)]

theorem four_inputs : Joint → Semi → Seven → Triple → Output 1.2833 :=
  net 1.2833

end G018Net

#print axioms G018Net.four_inputs

private lemma linear_short {I : Finset ℕ} (a v u : ℕ → ℝ) :
    (∑ d ∈ I, a d * ((-3*(max (1-4*u d) 0)^2 +
        8*(max (1-3*u d) 0)^2 - 5*(max (1-2*u d) 0)^2)/2) * v d) =
    (-3*(∑ d ∈ I, a d * (max (1-4*u d) 0)^2 * v d) +
      8*(∑ d ∈ I, a d * (max (1-3*u d) 0)^2 * v d) -
      5*(∑ d ∈ I, a d * (max (1-2*u d) 0)^2 * v d))/2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma measured_short {a b c Y ε : ℝ}
    (ha : |a-2*2*Y| ≤ 2*(ε/16)*Y)
    (hb : |b-2*3*Y| ≤ 2*(ε/16)*Y)
    (hc : |c-2*4*Y| ≤ 2*(ε/16)*Y) :
    (-3*c+8*b-5*a)/2 ≤ (2+ε)*Y := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2,(abs_le.mp hc).1]

theorem G018Net.semi_step
    (input0 : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    localLaw))
    (input1 : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    let Q := fun t : ℝ => (max t 0)^2
    let P := fun t : ℝ => (-3*Q (1-4*t) + 8*Q (1-3*t) - 5*Q (1-2*t))/2
    let R := fun t : ℝ => g t - P t
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let D := fun N d : ℕ => (((I N).filter (fun n => d ∣ n)).card : ℝ)
    let AP := fun (f : ℝ → ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) * f (u N d) * D N d
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let A := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then a N n else 0
    let W := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then b n - a N n else 0
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let upper := fun (f : ℕ → ℝ) (c : ℝ) => ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → f N ≤ (c+ε)*Y N
    localLaw →
      ((∀ t : ℝ, t ≤ 1/4 → R t = 0) ∧ (∀ t : ℝ, 1/2 ≤ t → P t = 0)) ∧
      (∀ N : ℕ, 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ < 1/6 →
        (1-6*δ)*W N ≤ AP P N + AP R N - A N + (N:ℝ)^(1-δ) + Real.sqrt (N:ℝ)) ∧
      (upper (AP P) 2 → upper (fun N : ℕ => AP R N - A N) 0.2466 → upper W 2.2466)))
    (input2 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |model j N - 2*j*Y N| ≤ (0+ε)*Y N))
    (input3 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    let AP := fun (j : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d * K j (u N d) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |AP j N - model j N| ≤ (0+ε)*Y N)) : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let R := fun t : ℝ => -2*t*(1-t) -
      (-3*(max (1-4*t) 0)^2 + 8*(max (1-3*t) 0)^2 - 5*(max (1-2*t) 0)^2)/2
    let T := fun N : ℕ =>
      ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
        R (Real.log (d:ℝ)/Real.log (N:ℝ)) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    let A := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then a N n else 0
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      T N - A N ≤ (0.2466+ε)*Y N) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, if (X n).length = 2 then b n - a N n else 0) ≤ (2.2466+ε)*Y N) := by
  classical
  intro C Y I X b a R T A hR
  let D := fun N d : ℕ => (((I N).filter (fun n => d ∣ n)).card:ℝ)
  let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
  let G := fun (j : ℝ) (N : ℕ) =>
    ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
      (max (1-j*u N d) 0)^2 * D N d
  have pair (j ε : ℝ) (hj : j=2 ∨ j=3 ∨ j=4) (hε : 0 < ε) :
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        |G j N - 2*j*Y N| ≤ 2*(ε/16)*Y N := by
    have h : 0 < ε/16 := by positivity
    obtain ⟨L,hl⟩ := input2 j hj _ h
    obtain ⟨M,hm⟩ := input3 j hj _ h
    refine ⟨L+M,fun N hn ev => ?_⟩
    have hk := add_le_add (hm N (by omega) ev) (hl N (by omega) ev)
    refine le_trans (abs_sub_le _ _ _) (hk.trans ?_)
    exact le_of_eq (by ring)
  apply (input1
    input0).2.2 _ hR
  intro ε hε
  obtain ⟨M₂,h₂⟩ := pair 2 ε (Or.inl rfl) hε
  obtain ⟨M₃,h₃⟩ := pair 3 ε (Or.inr (Or.inl rfl)) hε
  obtain ⟨M₄,h₄⟩ := pair 4 ε (Or.inr (Or.inr rfl)) hε
  refine ⟨M₂+M₃+M₄,fun N hn ev => ?_⟩
  have h := measured_short (h₂ N (by omega) ev) (h₃ N (by omega) ev) (h₄ N (by omega) ev)
  exact (linear_short (I := Finset.Ico 1 N) (fun d => (ArithmeticFunction.moebius d : ℝ))
    (D N) (u N)).le.trans h



private lemma list_seven {l : List ℕ} (h : l.length = 7) :
    ∃ a b c d e f g, l = [a,b,c,d,e,f,g] := by
  rcases l with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,d,e,f,g,by simp [h]⟩


private lemma log_length (n : ℕ) (l : List ℕ) :
    (l.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (t.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).length + 1 = t.length + 1
    rw [ih]

theorem G018Net.seven_step
    (input0 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone := fun N n : ℕ => ∃ a b c d e f g : ℕ,
      n.primeFactorsList = [a,b,c,d,e,f,g] ∧ N^9 ≤ a^100
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.001562+ε)*Y N)) : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone0 := fun N n : ℕ =>
      ∃ a b c d e f g : ℕ, n.primeFactorsList = [a,b,c,d,e,f,g] ∧ a^100 < N^9 ∧ N^9 ≤ c^100
    let zone1 := fun N n : ℕ =>
      ∃ a b c d e f g : ℕ, n.primeFactorsList = [a,b,c,d,e,f,g] ∧ a^100 < N^9 ∧ c^100 < N^9
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        (∑ n ∈ (I N).filter (fun n => ((X n).length = 3 ∨ (X n).length = 7) ∧
          ¬ good N n η), b n) ≤ ε * Y N) →
    (∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone0 N n), b n) ≤ (0.0164+ε)*Y N) →
    (∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone1 N n), b n) ≤ (0.021738+ε)*Y N) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, if (X n).length = 7 then b n else 0) ≤ (0.0397+ε)*Y N) := by
  classical
  intro C Y I X b good zone0 zone1 bad z0 z1 ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨η,hη,hη',M,hbad⟩ := bad (ε/4) he
  obtain ⟨M₀,h₀⟩ := z0 η hη hη' _ he
  obtain ⟨M₁,h₁⟩ := z1 η hη hη' _ he
  obtain ⟨M₂,h₂⟩ := input0 η hη hη' _ he
  refine ⟨M+M₀+M₁+M₂,?_⟩
  intro N hn ev
  let high (n : ℕ) := ∃ a b c d e f g : ℕ,
    n.primeFactorsList = [a,b,c,d,e,f,g] ∧ N^9 ≤ a^100
  have hb := hbad N (by omega) ev
  have h0 := h₀ N (by omega) ev
  have h1 := h₁ N (by omega) ev
  have h2 : (∑ n ∈ (I N).filter (fun n => good N n η ∧ high n), b n) ≤
      (0.001562+ε/4) * Y N := h₂ N (by omega) ev
  refine le_trans ?_ (le_trans (add_le_add (add_le_add (add_le_add hb h0) h1) h2)
    (le_of_eq (by ring)))
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have hnn : 0 ≤ b n := le_max_right _ _
  by_cases h : (X n).length = 7
  · rw [ite_eq_left h]
    by_cases hg : good N n η
    · have len : n.primeFactorsList.length = 7 := (log_length n _).symm.trans h
      obtain ⟨a,b',c,d,e,f,g,hl⟩ := list_seven len
      rcases lt_or_ge (a^100) (N^9) with hlt|hge
      · rcases lt_or_ge (c^100) (N^9) with hlt'|hge'
        · have hz : zone1 N n := ⟨a,b',c,d,e,f,g,hl,hlt,hlt'⟩
          rw [ite_eq_left (And.intro hg hz)]
          split_ifs <;> linarith
        · have hz : zone0 N n := ⟨a,b',c,d,e,f,g,hl,hlt,hge'⟩
          rw [ite_eq_left (And.intro hg hz)]
          split_ifs <;> linarith
      · have hz : high n := ⟨a,b',c,d,e,f,g,hl,hge⟩
        rw [ite_eq_left (And.intro hg hz)]
        split_ifs <;> linarith
    · rw [ite_eq_left (And.intro (Or.inr h : (X n).length = 3 ∨ (X n).length = 7) hg)]
      split_ifs <;> linarith
  · rw [ite_eq_right h]
    split_ifs <;> linarith



private lemma triple_log_length (n : ℕ) (l : List ℕ) :
    (l.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (t.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).length + 1 = t.length + 1
    rw [ih]

theorem G018Net.triple_step
    (input0 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let paid := fun N n : ℕ => a N n ≠ 0 ∨ s N n ≠ 0
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ E η N, if n.primeFactorsList.length = 3 ∧ paid N n
        then b n - (a N n + s N n) else 0) ≤ (0.176211+ε)*Y N)) : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let zone0 := fun N n : ℕ =>
      a N n = 0 ∧ s N n = 0 ∧ ∃ q r p : ℕ, n.primeFactorsList = [q,r,p] ∧ q*r ≤ p
    let zone1 := fun N n : ℕ =>
      a N n = 0 ∧ s N n = 0 ∧ ∃ q r p : ℕ, n.primeFactorsList = [q,r,p] ∧ p < q*r
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        (∑ n ∈ (I N).filter (fun n => ((X n).length = 3 ∨ (X n).length = 7) ∧
          ¬ good N n η), b n) ≤ ε * Y N) →
    (∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone0 N n), b n) ≤ (0.852+ε)*Y N) →
    (∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone1 N n), b n) ≤ (0.254889+ε)*Y N) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ I N, ((if (X n).length = 3 then b n - a N n else 0) - s N n)) ≤
        (1.2831+ε)*Y N) := by
  classical
  intro C Y I X b good a s zone0 zone1 bad z0 z1 ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨η,hη,hη',M,hbad⟩ := bad (ε/4) he
  obtain ⟨M₀,h₀⟩ := z0 η hη hη' _ he
  obtain ⟨M₁,h₁⟩ := z1 η hη hη' _ he
  obtain ⟨M₂,h₂⟩ := input0 η hη hη' _ he
  refine ⟨M+M₀+M₁+M₂,?_⟩
  intro N hn ev
  have hb := hbad N (by omega) ev
  have h0 := h₀ N (by omega) ev
  have h1 := h₁ N (by omega) ev
  have h2 : (∑ n ∈ (I N).filter (fun n => good N n η),
      if n.primeFactorsList.length = 3 ∧ (a N n ≠ 0 ∨ s N n ≠ 0)
      then b n - (a N n + s N n) else 0) ≤ (0.176211+ε/4)*Y N :=
    h₂ N (by omega) ev
  have hY : 0 ≤ Y N := by
    have hu := (Finset.sum_nonneg (fun n _ => show 0 ≤ b n from le_max_right _ _)).trans hb
    exact nonneg_of_mul_nonneg_right hu he
  refine le_trans ?_ (le_trans (add_le_add (add_le_add (add_le_add hb h0) h1) h2)
    (by linarith))
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have hl : (X n).length = n.primeFactorsList.length := triple_log_length n _
  have hnn : 0 ≤ b n := le_max_right _ _
  have ha : 0 ≤ a N n := by dsimp only [a];split <;> norm_num
  have hs : 0 ≤ s N n := by dsimp only [s];split <;> norm_num
  by_cases hL : (X n).length = 3
  · rw [ite_eq_left hL]
    have heq : n.primeFactorsList.length = 3 := hl.symm.trans hL
    by_cases hg : good N n η
    · by_cases hp : a N n ≠ 0 ∨ s N n ≠ 0
      · rw [ite_eq_left hg, ite_eq_left (And.intro heq hp)]
        split_ifs <;> linarith
      · push Not at hp
        obtain ⟨q,r,p,hl'⟩ : ∃ q r p, n.primeFactorsList = [q,r,p] := by
          rcases hl' : n.primeFactorsList with _|⟨q,_|⟨r,_|⟨p,t⟩⟩⟩ <;> simp [hl'] at heq
          exact ⟨q,r,p,by simp [heq]⟩
        rcases le_or_gt (q*r) p with h|h
        · have hZ : zone0 N n := ⟨hp.1,hp.2,q,r,p,hl',h⟩
          rw [ite_eq_left (And.intro hg hZ)]
          split_ifs <;> linarith
        · have hZ : zone1 N n := ⟨hp.1,hp.2,q,r,p,hl',h⟩
          rw [ite_eq_left (And.intro hg hZ)]
          split_ifs <;> linarith
    · rw [ite_eq_left (And.intro (Or.inl hL : (X n).length = 3 ∨ (X n).length = 7) hg),
        ite_eq_right hg]
      split_ifs <;> linarith
  · have hu : ¬ (n.primeFactorsList.length = 3 ∧ (a N n ≠ 0 ∨ s N n ≠ 0)) :=
      fun h => hL (hl.trans h.1)
    rw [ite_eq_right hL,ite_eq_right hu]
    split_ifs <;> linarith


namespace G018Net

structure Known : Prop where
  input0 : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    localLaw)
  input1 : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    let Q := fun t : ℝ => (max t 0)^2
    let P := fun t : ℝ => (-3*Q (1-4*t) + 8*Q (1-3*t) - 5*Q (1-2*t))/2
    let R := fun t : ℝ => g t - P t
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let D := fun N d : ℕ => (((I N).filter (fun n => d ∣ n)).card : ℝ)
    let AP := fun (f : ℝ → ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) * f (u N d) * D N d
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let A := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then a N n else 0
    let W := fun N : ℕ => ∑ n ∈ I N, if (X n).length = 2 then b n - a N n else 0
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let upper := fun (f : ℕ → ℝ) (c : ℝ) => ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → f N ≤ (c+ε)*Y N
    localLaw →
      ((∀ t : ℝ, t ≤ 1/4 → R t = 0) ∧ (∀ t : ℝ, 1/2 ≤ t → P t = 0)) ∧
      (∀ N : ℕ, 3 ≤ N → ∀ δ : ℝ, 0 < δ → δ < 1/6 →
        (1-6*δ)*W N ≤ AP P N + AP R N - A N + (N:ℝ)^(1-δ) + Real.sqrt (N:ℝ)) ∧
      (upper (AP P) 2 → upper (fun N : ℕ => AP R N - A N) 0.2466 → upper W 2.2466))
  input2 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |model j N - 2*j*Y N| ≤ (0+ε)*Y N)
  input3 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    let AP := fun (j : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d * K j (u N d) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |AP j N - model j N| ≤ (0+ε)*Y N)
  input4 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone := fun N n : ℕ => ∃ a b c d e f g : ℕ,
      n.primeFactorsList = [a,b,c,d,e,f,g] ∧ N^9 ≤ a^100
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.001562+ε)*Y N)
  input5 : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let paid := fun N n : ℕ => a N n ≠ 0 ∨ s N n ≠ 0
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ E η N, if n.primeFactorsList.length = 3 ∧ paid N n
        then b n - (a N n + s N n) else 0) ≤ (0.176211+ε)*Y N)

def SmallMass : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        (∑ n ∈ (I N).filter (fun n => ((X n).length = 3 ∨ (X n).length = 7) ∧
          ¬ good N n η), b n) ≤ ε * Y N)

theorem semi_of_long (k : Known) (h : Long) : Semi :=
  semi_step k.input0 k.input1 k.input2 k.input3 h

theorem seven_of_zones (k : Known) (b : SmallMass) (h₀ : SevenFirst) (h₁ : SevenThree) :
    Seven := seven_step k.input4 b h₀ h₁

theorem triple_of_zones (k : Known) (b : SmallMass) (h₀ : TripLong) (h₁ : TripTri) :
    TripleAt 1.2831 := triple_step k.input5 b h₀ h₁

theorem six_inputs (k : Known) (b : SmallMass) (h₀ : Long) (h₁ : SevenFirst)
    (h₂ : SevenThree) (h₃ : TripLong) (h₄ : TripTri) (h₅ : Joint) : Output 1.2831 :=
  net _ h₅ (semi_of_long k h₀) (seven_of_zones k b h₁ h₂) (triple_of_zones k b h₃ h₄)

def StrongConclusion : Prop := (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (0.0006-ε)*Y N ≤ (((I N).filter Nat.Prime).card:ℝ))

theorem improved (k : Known) (b : SmallMass) (h₀ : Long) (h₁ : SevenFirst)
    (h₂ : SevenThree) (h₃ : TripLong) (h₄ : TripTri) (h₅ : Joint) : StrongConclusion := by
  have hz := six_inputs k b h₀ h₁ h₂ h₃ h₄ h₅
  unfold Output at hz
  rw [show (3.57:ℝ)-2.2466-1.2831-0.0397 = 0.0006 by norm_num] at hz
  exact hz

end G018Net

#print axioms G018Net.improved

namespace G018Net
open G018Rough

-- Counting ordered summands in [2,N) gives a direct eventual representation.
def positive : Prop := ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N

lemma representation (hc : 0 < (∏' p : ℕ, if p.Prime ∧ 2 < p then
      1-1/((p:ℝ)-1)^2 else 1)) (h : StrongConclusion) : positive := by
  classical
  obtain ⟨M,hM⟩ := h (0.0003:ℝ) (by norm_num)
  refine ⟨M+4,?_⟩
  intro N hn he
  have hz := hM N (by omega) he
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < localFactor N := zero_lt_one.trans_le (local_ge N)
  have hmain : 0 < (0.0006 - 0.0003 : ℝ) * (2 *
      (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) *
        localFactor N * N / (Real.log N)^2) :=
    mul_pos (by norm_num) (by positivity)
  have hj : (0:ℝ) < ((hits N).filter Nat.Prime).card := hmain.trans_le hz
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hj)
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₁
  have := Finset.mem_Ico.mp h₃
  exact ⟨p,N-p,h₂,h₄,by omega⟩

theorem six_to_even (k : Known) (h₀ : Long) (h₁ : SevenFirst) (h₂ : SevenThree)
    (h₃ : TripLong) (h₄ : TripTri) (h₅ : Joint) : positive :=
  representation MV.tailConstant_pos
    (improved k Conjectures.Goldbach.RoughThreeSevenSharedBadMass h₀ h₁ h₂ h₃ h₄ h₅)

end G018Net

#print axioms G018Net.six_to_even
