import Mathlib
import Conjectures.Goldbach.RoughCommonMovingFloorLoss
import Conjectures.Goldbach.RoughUniformExceptionalHits

namespace G018Rough
open Finset Filter
open scoped Classical Topology
noncomputable section

def F (xs : List ℝ) : ℝ → ℝ :=
  xs.foldr (fun x (f : ℝ → ℝ) (t : ℝ) => f (t+x) - f (t-x)) (fun t => (max t 0)^2)

lemma step (x : ℝ) (xs : List ℝ) (t : ℝ) :
    F (x::xs) t = F xs (t+x) - F xs (t-x) := rfl

private lemma inc {x y t : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) :
    (max (x+t) 0)^2 - (max x 0)^2 ≤ (max (y+t) 0)^2 - (max y 0)^2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy,max_eq_right (hxy.trans hy)]
    exact sub_le_sub (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (add_le_add_left hxy t) le_rfl) 2) le_rfl
  rw [max_eq_left hy,max_eq_left (add_nonneg hy ht)]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    have hh : max (x+t) 0 ≤ t := max_le (by linarith) ht
    nlinarith [pow_le_pow_left₀ (le_max_right (x+t) 0) hh 2, mul_nonneg hy ht]
  · rw [max_eq_left hx,max_eq_left (add_nonneg hx ht)]
    nlinarith [mul_le_mul_of_nonneg_right hxy ht]

lemma convex_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    0 ≤ F [x,y] t := by
  have h := inc (show t-x-y ≤ t+x-y by linarith) (show 0 ≤ 2*y by linarith)
  rw [show t-x-y+2*y = t-x+y by ring,show t+x-y+2*y = t+x+y by ring] at h
  exact sub_nonneg.mpr h

private lemma hinge (t : ℝ) : (max t 0)^2 + (max (-t) 0)^2 = t^2 := by
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -t)]; ring
  · rw [max_eq_left h,max_eq_right (by linarith : -t ≤ 0)]; ring

lemma two_cap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    |F [x,y] t| ≤ 8*x*y := by
  rw [abs_of_nonneg (convex_diff hx hy t)]
  have h : F [x,y] t + F [x,y] (-t) = 8*x*y := by
    simp only [step]
    change (max (t+x+y) 0)^2 - (max (t+x-y) 0)^2 -
      ((max (t-x+y) 0)^2 - (max (t-x-y) 0)^2) +
      ((max (-t+x+y) 0)^2 - (max (-t+x-y) 0)^2 -
      ((max (-t-x+y) 0)^2 - (max (-t-x-y) 0)^2)) = 8*x*y
    rw [show -t+x+y = -(t-x-y) by ring,show -t+x-y = -(t-x+y) by ring,
      show -t-x+y = -(t+x-y) by ring,show -t-x-y = -(t+x+y) by ring]
    linear_combination hinge (t+x+y) - hinge (t+x-y) - hinge (t-x+y) + hinge (t-x-y)
  linarith [convex_diff hx hy (-t)]

lemma two_first {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (zs : List ℝ) (t : ℝ) :
    |F (x::y::zs) t| ≤ 2^zs.length * (8*x*y) := by
  induction zs generalizing t with
  | nil => simpa using two_cap hx hy t
  | cons z zs ih =>
    have h : F (x::y::z::zs) t =
        F (x::y::zs) (t+z) - F (x::y::zs) (t-z) := by
      simp only [step]
      ring_nf
    rw [h,List.length_cons,pow_succ]
    refine (abs_sub _ _).trans ((add_le_add (ih (t+z)) (ih (t-z))).trans ?_)
    exact le_of_eq (by ring)

def u (N p : ℕ) := Real.log p / Real.log N
def weight (n : ℕ) := max (F (n.primeFactorsList.map (u n)) 0) 0
def V (N : ℕ) (T : ℝ) (p : ℕ) := min 1 (Real.sqrt (T * Real.log p / Real.log N))
def major (N : ℕ) (T : ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, V N T p

lemma major_nn (N : ℕ) (T : ℝ) (n : ℕ) : 0 ≤ major N T n :=
  Finset.prod_nonneg fun _ _ => le_min zero_le_one (Real.sqrt_nonneg _)

lemma first_factor {n p : ℕ} {l : List ℕ} (hn : 2 ≤ n)
    (he : n.primeFactorsList = p :: l) : p = n.minFac := by
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  have hm : n.minFac ∈ n.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  have hp : p ∈ n.primeFactorsList := by rw [he]; exact List.mem_cons_self
  rw [he] at hs hm
  refine le_antisymm ?_ (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
    (((Nat.mem_primeFactorsList (by omega)).mp hp).2))
  rcases List.mem_cons.mp hm with h | h
  · exact h.ge
  · exact (List.pairwise_cons.mp hs).1 _ h

lemma u_nn (N p : ℕ) : 0 ≤ u N p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma u_pos {N p : ℕ} (hN : 2 ≤ N) (hp : 2 ≤ p) : 0 < u N p :=
  div_pos (Real.log_pos (by exact_mod_cast hp)) (Real.log_pos (by exact_mod_cast hN))

lemma u_le {p q : ℕ} (N : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) : u N p ≤ u N q :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)) (Real.log_natCast_nonneg _)

lemma cap_N {N n p r : ℕ} {l : List ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (he : n.primeFactorsList = p::r::l) (hl : l.length ≤ 5)
    (hs : Real.log N ≤ 2 * Real.log n) :
    weight n ≤ 1024 * (u N p * u N r) := by
  have heq (a : ℕ) : u n a ≤ 2 * u N a := by
    have h1 : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
    have h2 : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
    unfold u
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.log_natCast_nonneg a)]
  have hh := (le_abs_self _).trans (two_first (u_nn n p) (u_nn n r) (l.map (u n)) 0)
  rw [List.length_map] at hh
  have ht : (2:ℝ)^l.length ≤ 32 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans (by norm_num)
  unfold weight
  rw [he, List.map_cons, List.map_cons]
  have hpr := mul_le_mul (heq p) (heq r) (u_nn n r) (mul_nonneg (by norm_num) (u_nn N p))
  have hnn := mul_nonneg (u_nn N p) (u_nn N r)
  refine max_le (hh.trans ?_) (by positivity)
  have hnn' := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (u_nn n p)) (u_nn n r)
  exact (mul_le_mul_of_nonneg_right ht hnn').trans (by linarith)

lemma major_eq {N n p r : ℕ} {l : List ℕ} {T : ℝ}
    (he : n.primeFactorsList = p::r::l) (hT : 0 ≤ T)
    (hr : 1 ≤ T * u N r) : major N T n = V N T p := by
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  have hrp : r ∈ n.primeFactorsList := by rw [he]; simp
  rw [he] at hs
  have hm := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  unfold major
  rw [← Nat.toFinset_factors, he]
  refine Finset.prod_eq_single_of_mem p (by simp) ?_
  intro q hq hqp
  have hqr : r ≤ q := by
    have hq' := List.mem_cons.mp (List.mem_toFinset.mp hq)
    rcases List.mem_cons.mp (hq'.resolve_left hqp) with rfl | h
    · exact le_rfl
    · exact hm q h
  have ht := hr.trans (mul_le_mul_of_nonneg_left
    (u_le N (Nat.prime_of_mem_primeFactorsList hrp).one_lt.le hqr) hT)
  rw [V, mul_div_assoc]
  exact min_eq_left (by simpa [u] using Real.sqrt_le_sqrt ht)

lemma pick_scale {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, 1 ≤ (4:ℝ)^j * y ∧ (4:ℝ)^j * y ≤ 4 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/y) (show (1:ℝ)<4 by norm_num)
  have hex : ∃ j : ℕ, 1 ≤ (4:ℝ)^j * y := ⟨k,((div_lt_iff₀ hy).mp hk).le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases he : Nat.find hex with
  | zero => simpa using (hy1.trans (show (1:ℝ) ≤ 4 by norm_num))
  | succ j =>
    have hm : (4:ℝ)^j*y < 1 :=
      not_le.mp (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [pow_succ]
    linarith

-- On the scale of the second factor, all other factors after the first cost one.
lemma scale_bound {x y z : ℝ} {j : ℕ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z)
    (hxz : x ≤ z^2) (hy : (4:ℝ)^j*y ≤ 4) :
    1024 * (x*y) ≤ 8192*z*(1/8:ℝ)^j * min 1 (Real.sqrt (4^j*x)) := by
  let v := min 1 (Real.sqrt (4^j*x))
  have hv : 0 ≤ v := le_min zero_le_one (Real.sqrt_nonneg _)
  have hs : Real.sqrt x ≤ z := by
    exact (Real.sqrt_le_sqrt hxz).trans (Real.sqrt_sq hz).le
  have h₁ : (2:ℝ)^j * Real.sqrt x ≤ 2*v := by
    have e : Real.sqrt (4^j*x) = (2:ℝ)^j * Real.sqrt x := by
      rw [Real.sqrt_mul (by positivity),show (4:ℝ)^j = (2^j:ℝ)^2 by
        rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num,Real.sqrt_sq (by positivity)]
    rw [← e]
    have hu := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hxy
      (by positivity : (0:ℝ) ≤ 4^j)).trans hy)
    have ht : Real.sqrt (4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [ht] at hu
    dsimp [v]
    rcases le_total 1 (Real.sqrt (4^j*x)) with h|h
    · rw [min_eq_left h];linarith
    · rw [min_eq_right h];linarith [Real.sqrt_nonneg (4^j*x)]
  have h₂ : (2:ℝ)^j*x ≤ 2*v*z := by
    have hm := mul_le_mul h₁ hs (Real.sqrt_nonneg _) (by positivity)
    rwa [mul_assoc,Real.mul_self_sqrt hx] at hm
  have h₃ := mul_le_mul h₂ hy (mul_nonneg (by positivity) (hx.trans hxy)) (by positivity)
  rw [one_div, inv_pow, mul_right_comm, ←div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : (8:ℝ)^j = 2^j * 4^j := by rw [←mul_pow]; norm_num
  rw [he]
  change _ ≤ 8192 * z * v
  nlinarith only [h₃]

def hits (N : ℕ) := (Ico 2 N).filter (fun n => (N-n).Prime)

def peak (N j n : ℕ) := (1/8:ℝ)^j * major N (4^j) n

lemma point_bound {N n : ℕ} {z : ℝ} (hn : n ∈ hits N)
    (h2 : 2 ≤ n.primeFactorsList.length) (h7 : n.primeFactorsList.length ≤ 7)
    (hr : Real.log N ≤ 2 * Real.log n) (hz : 0 < z)
    (hx : (n.minFac:ℝ) < (N:ℝ)^(z^2:ℝ)) :
    ∃ j : ℕ, weight n ≤ 8192*z * peak N j n := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  have hN : 2 ≤ N := by omega
  obtain ⟨p,r,l,he⟩ : ∃ p r l, n.primeFactorsList = p::r::l := by
    rcases he : n.primeFactorsList with _ | ⟨p,_|⟨r,l⟩⟩
    · simp [he] at h2
    · simp [he] at h2
    · exact ⟨p,r,l,rfl⟩
  have hl : l.length ≤ 5 := by simp only [he,List.length_cons] at h7; omega
  have hp := first_factor hlo he
  have hpr : p ∈ n.primeFactorsList := by rw [he];simp
  have hrr : r ∈ n.primeFactorsList := by rw [he];simp
  have hp2 := (Nat.prime_of_mem_primeFactorsList hpr).two_le
  have hr2 := (Nat.prime_of_mem_primeFactorsList hrr).two_le
  have hxy : u N p ≤ u N r := by
    apply u_le N (by omega)
    have h := (Nat.primeFactorsList_sorted n).pairwise
    rw [he] at h
    exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self
  have hxz : u N p ≤ z^2 := by
    apply (div_le_iff₀ (Real.log_pos (show (1:ℝ)<N by exact_mod_cast hN))).mpr
    rw [hp,← Real.log_rpow (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N)]
    exact Real.log_le_log (by rw [← hp];exact_mod_cast (show 0 < p by omega)) hx.le
  have hyl : u N r ≤ 1 := by
    have hrd := ((Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp hrr).2
    have hrN : r ≤ N := (Nat.le_of_dvd (by omega) hrd).trans hhi.le
    exact (div_le_one (Real.log_pos (show (1:ℝ)<N by exact_mod_cast hN))).mpr
      (Real.log_le_log (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast hrN))
  obtain ⟨j,hj,hj'⟩ := pick_scale (u_pos hN hr2) hyl
  refine ⟨j, (cap_N hN hlo he hl hr).trans ?_⟩
  rw [peak,major_eq he (by positivity) hj,V,mul_div_assoc,← mul_assoc (8192*z)]
  exact scale_bound (u_nn _ _) hxy hz.le hxz hj'

lemma geom_budget (J : Finset ℕ) : ∑ j ∈ J, (1/2:ℝ)^j ≤ 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (h.summable.sum_le_tsum J (fun _ _ => by positivity)).trans
    (by rw [h.tsum_eq];norm_num)

lemma weigh_scales {N : ℕ} {z M : ℝ} (hz : 0 < z) (hM : 0 ≤ M)
    (hb : ∀ T : ℝ, 1 ≤ T → ∑ n ∈ hits N, major N T n ≤ M*T)
    (S : Finset ℕ) (hs : S ⊆ hits N)
    (hh : ∀ n ∈ S, ∃ j : ℕ, weight n ≤ 8192*z * peak N j n) :
    ∑ n ∈ S, weight n ≤ 16384*z*M := by
  choose! j hj using hh
  let J := S.image j
  have h₀ (i n : ℕ) : 0 ≤ peak N i n := mul_nonneg (by positivity) (major_nn _ _ _)
  calc
    _ ≤ ∑ n ∈ S, 8192*z * ∑ i ∈ J, peak N i n := by
      refine Finset.sum_le_sum fun n hn => (hj n hn).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => peak N i n) (fun i _ => h₀ i n)
          (Finset.mem_image_of_mem j hn)) (by positivity)
    _ ≤ 8192*z * ∑ i ∈ J, M * (1/2:ℝ)^i := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => h₀ i n)).trans ?_
      unfold peak
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hb (4^i) (one_le_pow₀ (by norm_num))) (by positivity)).trans ?_
      rw [mul_left_comm,← mul_pow,show (1/8:ℝ)*4=1/2 by norm_num]
    _ ≤ _ := by
      rw [← Finset.mul_sum,← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (geom_budget J) (by positivity)).trans (le_of_eq (by ring))

-- The four elementary exceptional sets can be paid before the lower cut on minFac.
def bad (N n : ℕ) := ¬ Squarefree n ∨ ¬ n.Coprime N ∨
      (n:ℝ)*(Real.log (N:ℝ))^3 < N ∨ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 < N

def err (N K : ℕ) :=
  (268 * Real.sqrt (N:ℝ) + 256) * (Real.log (N:ℝ))^2 + 256 * (N:ℝ) / Real.log (N:ℝ) +
    192 * (K:ℝ) * (N.primeCounting:ℝ) * (Real.log (K:ℝ))^2 +
    6144 * (N:ℝ) / Real.sqrt (K:ℝ)

lemma eventually_log_pow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^k ≤ c * Real.sqrt (N:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1/2)).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)] at hN
  exact hN

lemma eventually_log_ratio :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ hits N, ¬ bad N n → Real.log N ≤ 2 * Real.log n := by
  filter_upwards [eventually_log_pow 3 zero_lt_one,eventually_ge_atTop 4] with N hs hN
  intro n hn hb
  have h₁ : (N:ℝ) ≤ n*(Real.log (N:ℝ))^3 :=
    le_of_not_gt (fun h => hb (Or.inr (Or.inr (Or.inl h))))
  rw [one_mul] at hs
  have h₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have h₃ : Real.sqrt (N:ℝ) ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h₀)
    rwa [Real.mul_self_sqrt h₀.le]
  have h₄ := Real.log_le_log (Real.sqrt_pos.mpr h₀) h₃
  rw [Real.log_sqrt h₀.le] at h₄
  linarith

lemma eventually_err (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ N : ℕ in atTop, err N K ≤ δ*N := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((24576/δ)^2 + 2)
  have hK₂ : 2 ≤ K := by
    exact_mod_cast (show (2:ℝ) ≤ K by linarith [sq_nonneg (24576/δ)])
  have ht : 24576 ≤ δ * Real.sqrt (K:ℝ) := by
    have hx : 24576/δ ≤ Real.sqrt K :=
      (Real.sqrt_sq (by positivity : (0:ℝ) ≤ 24576/δ)).symm.le.trans
        (Real.sqrt_le_sqrt (by linarith))
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hx
  let A := (256:ℝ) + 192*K*(Real.log 4+1)*(Real.log (K:ℝ))^2
  have hpi := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K,hK₂,?_⟩
  filter_upwards [hpi, eventually_log_pow 2 (show 0 < δ/2096 by positivity),
    hl.eventually (eventually_ge_atTop (4*A/δ)),eventually_ge_atTop 4] with n hp hs hL hn
  rw [Nat.floor_natCast] at hp
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt h₁
  have h₃ : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsmall : (268*Real.sqrt n+256) * (Real.log (n:ℝ))^2 ≤ δ * n / 4 := by
    have h := mul_le_mul (show 268*Real.sqrt n+256 ≤ 524*Real.sqrt n by linarith)
      hs (sq_nonneg _) (by positivity)
    refine h.trans (le_of_eq ?_)
    calc
      _ = δ/4 * (Real.sqrt n)^2 := by ring
      _ = δ*n/4 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)];ring
  have hP : 256*(n:ℝ)/Real.log n+192*K*(n.primeCounting:ℝ)*(Real.log (K:ℝ))^2 ≤ δ*n/4 := by
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 192*K)) (sq_nonneg _))).trans ?_
    calc
      _ = A*n/Real.log (n:ℝ) := by dsimp [A];ring
      _ ≤ δ*n/4 := by
        rw [div_le_iff₀ h₃]
        have h := (div_le_iff₀ hδ).mp hL
        nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
  have hlast : 6144*(n:ℝ)/Real.sqrt K ≤ δ*n/4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr
      (show (0:ℝ) < K by exact_mod_cast (show 0 < K by omega)))]
    nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)]
  unfold err
  linarith [mul_pos hδ (show (0:ℝ)<n by linarith)]

def localFactor (N : ℕ) := ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
def scale (N : ℕ) := localFactor N * N / (Real.log (N:ℝ))^2

def good (N n : ℕ) (η : ℝ) :=
  Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
    (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
    (N:ℝ)^η ≤ (n.minFac:ℝ)

def Budget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 1 ≤ T →
    (∑ n ∈ hits N, major N T n) ≤ C * scale N * T

def Outer : Prop :=
  ∀ N K : ℕ, 4 ≤ N → 2 ≤ K → ∀ S : Finset ℕ, S ⊆ hits N →
    (∀ n ∈ S, n.primeFactorsList.length ≤ 7 ∧ bad N n) →
    (∑ n ∈ S, weight n) * (Real.log (N:ℝ))^2 ≤ err N K

lemma local_ge (N : ℕ) : 1 ≤ localFactor N := by
  refine Finset.one_le_prod₀ ?_
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)

lemma outer_small (δ : ℝ) (hδ : 0 < δ) (h : Outer) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ hits N →
      (∀ n ∈ S, n.primeFactorsList.length ≤ 7 ∧ bad N n) →
      (∑ n ∈ S, weight n) ≤ δ * scale N := by
  obtain ⟨K,hK,he⟩ := eventually_err δ hδ
  filter_upwards [he, eventually_ge_atTop 4] with N hE hN
  intro S hS hs
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [scale,← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact ((h N K hN hK S hS hs).trans hE).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) (local_ge N)) hδ.le)

-- All lengths from two through seven use the same floor and the same cutoff.
lemma common_budget (hb : Budget) (ho : Outer) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ S : Finset ℕ, S ⊆ hits N →
        (∀ n ∈ S, 2 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 7 ∧
          ¬ good N n η) →
        (∑ n ∈ S, weight n) ≤ 2 * δ * scale N := by
  obtain ⟨C,hC,h⟩ := hb
  let z := min (1/10:ℝ) (δ/(16384*C))
  have hz : 0 < z := by dsimp only [z]; positivity
  have hz1 : z^2 ≤ 0.01 :=
    (pow_le_pow_left₀ hz.le (min_le_left _ _) 2).trans (by norm_num)
  have hz2 : 16384*z*C ≤ δ := by
    have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 16384*C)).mp
      (min_le_right (1/10:ℝ) (δ/(16384*C)))
    change z * _ ≤ δ at h'
    linarith
  refine ⟨z^2,by positivity,hz1,?_⟩
  apply eventually_atTop.1
  filter_upwards [h, outer_small δ hδ ho, eventually_log_ratio] with N hmajor he hl
  intro S hS hs
  have hsc : 0 ≤ scale N :=
    div_nonneg (mul_nonneg (zero_le_one.trans (local_ge N)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have h₁ : (∑ n ∈ S.filter (bad N), weight n) ≤ δ * scale N := by
    refine he _ ((Finset.filter_subset _ _).trans hS) ?_
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    exact ⟨(hs n hn).2.1,hb⟩
  have h₂ : (∑ n ∈ S.filter (fun n => ¬ bad N n), weight n) ≤ δ * scale N := by
    refine (weigh_scales hz (mul_nonneg hC.le hsc) hmajor _
      ((Finset.filter_subset _ _).trans hS) ?_).trans ?_
    · intro n hn
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      obtain ⟨h2,h7,hng⟩ := hs n hn
      refine point_bound (hS hn) h2 h7 (hl n (hS hn) hn') hz ?_
      apply lt_of_not_ge
      intro ht
      apply hng
      unfold bad at hn'
      push Not at hn'
      exact ⟨hn'.1, hn'.2.1, hn'.2.2.1, hn'.2.2.2,ht⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz2 hsc
  rw [← Finset.sum_filter_add_sum_filter_not S (bad N)]
  linarith

-- The public statement elaborates the annotated lambda after a list coercion.
lemma log_map (n : ℕ) (l : List ℕ) :
    l.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ)) = l.map (u n) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (Real.log (a:ℝ) / Real.log (n:ℝ)) ::
      t.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ)) = _
    rw [ih];rfl

lemma sieve_budget (h : MV.Sieve) : Budget := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hN
  intro T hT
  have hu := hN 0 T hT
  simpa only [MV.hits, MV.scale, MV.S, MV.V, major, scale, localFactor, V, hits, MV.major,MV.B,MV.freq,Int.cast_zero,zero_mul,zero_div,Real.cos_zero,
    sub_self,add_zero,mul_one,abs_zero,Real.one_rpow] using hu

end
end G018Rough

open G018Rough

theorem Conjectures.Goldbach.RoughThreeSevenSharedBadMass : (by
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
          ¬ good N n η), b n) ≤ ε * Y N) := by
  classical
  intro C Y I X b good ε hε
  have hc : 0 < C := MV.tailConstant_pos
  have budget := sieve_budget (MV.sieve (MV.finishFixed MV.product_bound))
  have outer : Outer := by
    intro N K hN hK S hS hh
    have h := Conjectures.Goldbach.RoughUniformExceptionalHits N K hN hK S hS
    simp only [log_map, List.length_map] at h
    refine h ?_
    intro n hn
    refine ⟨?_,(hh n hn).2⟩
    exact (hh n hn).1
  obtain ⟨η,hη,hcap,M,hM⟩ := common_budget budget outer (mul_pos hε hc)
  refine ⟨η,hη,hcap,M,?_⟩
  intro N hN _
  let T := (I N).filter fun n => ((X n).length = 3 ∨ (X n).length = 7) ∧ ¬ good N n η
  have hle := hM N hN T (Finset.filter_subset _ _) (by
    intro n hn
    obtain ⟨_,hL,hb⟩ := Finset.mem_filter.mp hn
    simp only [X,log_map,List.length_map] at hL
    exact ⟨by omega,by omega,hb⟩)
  have he : b = weight := by
    funext n
    dsimp only [b,X,weight,F]
    rw [log_map]
  rw [he]
  refine hle.trans (le_of_eq ?_)
  dsimp only [Y,scale,localFactor]
  ring

#print axioms Conjectures.Goldbach.RoughThreeSevenSharedBadMass
