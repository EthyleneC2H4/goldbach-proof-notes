import WeightChange
import ThinMatch

/-!
Pointwise influence of a prime on the logarithmically weighted moment
functionals. Dyadic intervals use only sixty nested observation sets.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}


def mu (x : ℕ → ℝ) (c : ℝ) (r X i p : ℕ) :=
  2 * ∑ a : Tag, sens x c r (slice X a i) p

lemma tagCount : (univ : Finset Tag).card = 60 := by simp [Tag]

lemma mu_nn (x : ℕ → ℝ) (c : ℝ) (r X i p : ℕ) : 0 ≤ mu x c r X i p :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sens_nn ..)

lemma mu_sum (x : ℕ → ℝ) (c : ℝ) (r X i : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, mu x c r X i p ≤ 240*(r:ℝ) := by
  unfold mu
  rw [← mul_sum,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun a _ => sens_sum x c r (slice X a i) S) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,tagCount,nsmul_eq_mul]
  norm_num
  linarith

lemma mu_load (hs : mesh x c W (sites X)) (hX : (sites X).card ≤ 2^L) (r : ℕ) :
    loadSum (sites X) (mu x c r X) X ≤ 240*(topCount W L r:ℝ) := by
  let F := fun (a : Tag) i => sens x c r (slice X a i)
  have hf (a : Tag) : loadSum (sites X) (F a) X ≤ 2*(topCount W L r:ℝ) := by
    apply monotone_load (F:=slice X a) r (sites X)
    · exact fun i hi => hs.restrict ((slice_sub ..).trans (central_sub hi))
    · exact fun i hi => (card_le_card ((slice_sub ..).trans (central_sub hi))).trans hX
    exact slice_nest X a
  have ht (p) : upCost (fun i => mu x c r X i p) X ≤
      2 * ∑ a : Tag, upCost (fun i => F a i p) X := by
    unfold mu
    rw [up_mul _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (up_sum univ (fun a i => F a i p) X) (by norm_num)
  apply le_trans (sum_le_sum (s:=sites X) (fun p _ => ht p))
  rw [← mul_sum,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun a _ => hf a))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,tagCount,nsmul_eq_mul]
  norm_num
  linarith

def element (r : ℕ) (a : Fin 30) (j : ℕ) : Vec r :=
  fun k => if k.1 = a ∧ k.2.val = j then 1 else 0

lemma decompose (x : ℕ → ℝ) (r : ℕ) {a : Fin 30} (hp : p % 30 = a.val) :
    feat x r p = Real.log p •
      (∑ j ∈ range r, (x p ^ j) • element r a j) := by
  funext k
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem k.2.val (mem_range.mpr k.2.isLt)
    (fun j _ hj => by simp [element,Ne.symm hj])]
  by_cases he : k.1 = a
  · simp [feat,element,hp,he]
  have hn : a.val ≠ k.1.val := fun h => he (Fin.ext h.symm)
  simp [feat,element,hp,he,hn]

lemma eval_cell (x : ℕ → ℝ) (y : Vec r →ₗ[ℝ] ℝ) {a : Tag} (hp : p ∈ slice X a i) :
    y (feat x r p) = Real.log p * lin x r (fun j => y (element r a.1 j)) p := by
  have he : p % 30 = a.1.val := congrArg (fun a : Tag => a.1.val) (mem_filter.mp hp).2
  rw [decompose x r he,map_smul,map_sum,lin,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma log_twice {n : ℕ} (hp : p ∈ central n) (hq : q ∈ central n) :
    Real.log p ≤ 2 * Real.log q := by
  obtain ⟨ht,hh⟩ := log_ratio hp hq
  exact (div_le_iff₀ ht).mp ((le_abs_self _).trans hh)

lemma cash_cell (hs : mesh x c W (sites X)) (hi : i ≤ X) {a : Tag}
    (hp : p ∈ slice X a i) (y : Vec r →ₗ[ℝ] ℝ) :
    |y (feat x r p)| ≤ 2*sens x c r (slice X a i) p *
        ∑ q ∈ central (X+i), |y (feat x r q)| := by
  let S := slice X a i
  let b := fun j => y (element r a.1 j)
  have ht := slice_sub X i a
  have hpos := (log_ratio (ht hp) (ht hp)).1
  have hh := sens_le_total (hs.restrict (ht.trans (central_sub hi))) hp b r
  have hg (q) (hq : q ∈ S) : Real.log p * |lin x r b q| ≤ 2 * |y (feat x r q)| := by
    rw [eval_cell x y hq,abs_mul,abs_of_pos (log_ratio (ht hp) (ht hq)).1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (log_twice (ht hp) (ht hq)) (abs_nonneg _)
  have hu : Real.log p * ∑ q ∈ S, |lin x r b q| ≤
      2 * ∑ q ∈ central (X+i), |y (feat x r q)| := by
    rw [mul_sum,mul_sum]
    refine (sum_le_sum hg).trans ?_
    exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
  rw [eval_cell x y hp,abs_mul,abs_of_pos hpos]
  refine le_trans (mul_le_mul_of_nonneg_left hh hpos.le) ?_
  rw [mul_left_comm,mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (sens_nn ..)

lemma mu_control (hs : mesh x c W (sites X)) (hi : i ≤ X)
    (hp : p ∈ central (X+i)) (y : Vec r →ₗ[ℝ] ℝ) :
    |y (feat x r p)| ≤ mu x c r X i p *
        ∑ q ∈ central (X+i), |y (feat x r q)| := by
  have hh : p ∈ slice X (tag X p) i := mem_filter.mpr ⟨hp,rfl⟩
  refine (cash_cell hs hi hh y).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg (fun _ _ => abs_nonneg _)))
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun a => sens x c r (slice X a i) p)
    (fun _ _ => sens_nn ..) (mem_univ _)) (by norm_num)

#print axioms G018Thin.mu_sum
#print axioms G018Thin.mu_load
#print axioms G018Thin.decompose
#print axioms G018Thin.mu_control

end
end G018Thin

/-!
Finite Rademacher contraction. All averages are unnormalized finite
sums. The index set is finite, and only the tested vectors are used.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}


variable {ι : Type} [Fintype ι] [Nonempty ι] {f g : ι → ℕ → ℝ}

def best (f : ι → ℝ) := univ.sup' univ_nonempty f

lemma best_ge (f : ι → ℝ) (i : ι) : f i ≤ best f :=
  le_sup' _ (mem_univ _)

lemma best_wit (f : ι → ℝ) : ∃ i, best f = f i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i,hi⟩

lemma compress (a u v : ι → ℝ) (h : ∀ i j, |u i-u j| ≤ |v i-v j|) :
    best (fun i => a i + u i) + best (fun i => a i - u i) ≤
    best (fun i => a i + v i) + best (fun i => a i - v i) := by
  obtain ⟨i,hi⟩ := best_wit (fun i => a i + u i)
  obtain ⟨j,hj⟩ := best_wit (fun i => a i - u i)
  rw [hi,hj]
  have he := (le_abs_self _).trans (h i j)
  rcases le_total (v i) (v j) with hv|hv
  · rw [abs_of_nonpos (sub_nonpos.mpr hv)] at he
    linarith only [he,best_ge (fun i => a i + v i) j,best_ge (fun i => a i - v i) i]
  rw [abs_of_nonneg (sub_nonneg.mpr hv)] at he
  linarith only [he,best_ge (fun i => a i + v i) i,best_ge (fun i => a i - v i) j]

def spin (B : Finset ℕ) (p : ℕ) : ℝ := if p ∈ B then 1 else -1

def signed (S B : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ S, spin B p * z p

def rad (S : Finset ℕ) (f : ι → ℕ → ℝ) :=
  ∑ B ∈ S.powerset, best (fun i => signed S B (f i))

lemma signed_both (hp : p ∉ S) (hb : B ⊆ S) (z : ℕ → ℝ) :
    signed (insert p S) B z = signed S B z - z p ∧
    signed (insert p S) (insert p B) z = signed S B z + z p := by
  have he : signed S (insert p B) z = signed S B z := by
    apply sum_congr rfl
    intro q hq
    have hn : q ≠ p := by intro h;subst q;exact hp hq
    simp [spin,hn]
  have hn : p ∉ B := fun h => hp (hb h)
  unfold signed at he ⊢
  rw [sum_insert hp,sum_insert hp,he]
  simp only [spin,hn,mem_insert_self,↓reduceIte,neg_mul,one_mul]
  constructor <;> ring

lemma rad_one (hp : p ∉ S) (hs : ∀ i q, q ∈ S → f i q = g i q)
    (hh : ∀ i j, |f i p - f j p| ≤ |g i p - g j p|) :
    rad (insert p S) f ≤ rad (insert p S) g := by
  unfold rad
  rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro B hb
  have hB := mem_powerset.mp hb
  have he (i) : signed S B (f i) = signed S B (g i) :=
    sum_congr rfl fun q hq => by rw [hs i q hq]
  simp only [(signed_both hp hB _).1,(signed_both hp hB _).2,he]
  rw [add_comm,add_comm (best (fun i => signed S B (g i) - g i p))]
  exact compress (fun i => signed S B (g i)) (fun i => f i p) (fun i => g i p) hh

lemma rad_le (S : Finset ℕ) (hh : ∀ i j p, |f i p-f j p| ≤ |g i p-g j p|) :
    rad S f ≤ rad S g := by
  let mix := fun (B : Finset ℕ) (i : ι) (p : ℕ) => if p ∈ B then f i p else g i p
  have h (B : Finset ℕ) (hb : B ⊆ S) : rad S (mix B) ≤ rad S g := by
    induction B using Finset.induction_on with
    | empty => simp [mix]
    | @insert p B hp ih =>
      obtain ⟨hi,hb'⟩ := insert_subset_iff.mp hb
      refine le_trans ?_ (ih hb')
      have hz := rad_one (f:=mix (insert p B)) (g:=mix B) (p:=p) (S:=S.erase p)
      rw [insert_erase hi] at hz
      apply hz (notMem_erase _ _)
      · intro i q hq
        simp [mix,(mem_erase.mp hq).1]
      intro i j
      simpa [mix,hp] using hh i j p
  have he : rad S (mix S) = rad S f := by
    unfold rad
    apply sum_congr rfl
    intro B _
    congr 1
    funext i
    apply sum_congr rfl
    intro p hp
    simp [mix,hp]
  exact he ▸ h S Subset.rfl

lemma rad_pos (S : Finset ℕ) (g : ι → ℕ → ℝ) :
    rad S (fun i p => max (g i p) 0) ≤ rad S g := by
  apply rad_le
  intro i j p
  rcases le_total (g i p) 0 with hi|hi <;>
    rcases le_total (g j p) 0 with hj|hj
  · rw [max_eq_right hi,max_eq_right hj,sub_self,abs_zero];exact abs_nonneg _
  · rw [max_eq_right hi,max_eq_left hj,abs_of_nonpos (by linarith : 0-g j p ≤ 0),
      abs_of_nonpos (by linarith : g i p-g j p ≤ 0)]
    linarith
  · rw [max_eq_left hi,max_eq_right hj,sub_zero,abs_of_nonneg hi,
      abs_of_nonneg (by linarith : 0 ≤ g i p-g j p)]
    linarith
  rw [max_eq_left hi,max_eq_left hj]

lemma rad_diff (S : Finset ℕ) (f g : ι → ℕ → ℝ) :
    rad S (fun i p => max (f i p) 0 - max (g i p) 0) ≤
    rad S f + rad S (fun i p => -g i p) := by
  let u := fun i p => max (f i p) 0
  let v := fun i p => -(max (g i p) 0)
  have h₂ : rad S v ≤ rad S (fun i p => -g i p) := by
    apply rad_le
    intro i j p
    dsimp [v]
    simp only [neg_sub_neg]
    exact abs_max_sub_max_le_abs _ _ _
  refine le_trans ?_ (add_le_add (rad_pos S f) h₂)
  unfold rad
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro B _
  obtain ⟨i,hi⟩ := best_wit (fun i => signed S B (fun p => max (f i p) 0 - max (g i p) 0))
  rw [hi]
  have he : signed S B (fun p => max (f i p) 0 - max (g i p) 0) =
      signed S B (u i) + signed S B (v i) := by
    simp [signed,u,v,mul_add,sum_add_distrib,sub_eq_add_neg]
  rw [he]
  exact add_le_add (best_ge (fun i => signed S B (u i)) i) (best_ge (fun i => signed S B (v i)) i)

lemma signed_sq (S : Finset ℕ) (z : ℕ → ℝ) :
    ∑ B ∈ S.powerset, (signed S B z)^2 = (S.powerset.card:ℝ) * ∑ p ∈ S, (z p)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [signed]
  | @insert p S hp ih =>
    rw [sum_powerset_insert hp,← sum_add_distrib,sum_insert hp]
    have hh (B) (hb : B ∈ S.powerset) :
        (signed (insert p S) B z)^2 + (signed (insert p S) (insert p B) z)^2 =
        2 * ((signed S B z)^2 + (z p)^2) := by
      rw [(signed_both hp (mem_powerset.mp hb) z).1,(signed_both hp (mem_powerset.mp hb) z).2]
      ring
    rw [sum_congr rfl hh,← mul_sum,sum_add_distrib,ih,sum_const,nsmul_eq_mul,
      card_powerset,card_powerset,card_insert_of_notMem hp,pow_succ 2 S.card,Nat.cast_mul,Nat.cast_ofNat]
    ring

abbrev ArrayR (S : Finset ℕ) := EuclideanSpace ℝ (↥S)

def flatten (S : Finset ℕ) (z : ArrayR S) (p : ℕ) := if hp : p ∈ S then z ⟨p,hp⟩ else 0

lemma flatten_sq (S : Finset ℕ) (z : ArrayR S) :
    (∑ p ∈ S, (flatten S z p)^2) = ‖z‖^2 := by
  rw [sum_subtype S (p:=fun j => j ∈ S) (F:=inferInstanceAs (Fintype ↥S))
    (fun _ => Iff.rfl) (fun j => flatten S z j ^ 2)]
  simp [flatten,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma rad_unit (S : Finset ℕ) (z : ArrayR S) (hz : ‖z‖ = 1) :
    ∑ B ∈ S.powerset, signed S B (flatten S z)^2 = S.powerset.card := by
  rw [signed_sq,flatten_sq,hz,one_pow,mul_one]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def observe (S : Finset ℕ) (v : ℕ → E) : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ArrayR S where
  toFun y := WithLp.toLp 2 (fun p : ↥S => y (v p))
  map_add' y z := by ext p;simp
  map_smul' c y := by ext p;simp

lemma observe_dim (S : Finset ℕ) (v : ℕ → E) :
    Module.finrank ℝ (LinearMap.range (observe S v)) ≤ Module.finrank ℝ E := by
  have he := (observe S v).finrank_range_le
  simpa only [Module.finrank_linearMap,Module.finrank_self,mul_one] using he

omit [FiniteDimensional ℝ E] in
lemma signed_same (S B : Finset ℕ) (v : ℕ → E) (y : E →ₗ[ℝ] ℝ) :
    signed S B (fun p => y (v p)) = signed S B (flatten S (observe S v y)) := by
  exact sum_congr rfl fun p hp => by simp [flatten,hp,observe]

omit [FiniteDimensional ℝ E] in
lemma norm_observe (S : Finset ℕ) (v : ℕ → E) (y : E →ₗ[ℝ] ℝ) :
    ‖observe S v y‖^2 = ∑ p ∈ S, y (v p)^2 := by
  rw [← flatten_sq]
  exact sum_congr rfl fun p hp => by simp [flatten,hp,observe]

lemma signed_repr (S B : Finset ℕ) {U : Submodule ℝ (ArrayR S)}
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ U) (z : U) :
    signed S B (flatten S z) =
      ∑ j, (e.repr z) j * signed S B (flatten S (e j)) := by
  have he : ∑ j, (e.repr z) j • ((e j : U) : ArrayR S) = (z : ArrayR S) := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using
      congrArg (fun x : U => (x : ArrayR S)) (e.sum_repr z)
  unfold signed
  simp only [mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p hp
  have hh := congrArg (fun x : ArrayR S => x ⟨p,hp⟩) he
  rw [WithLp.ofLp_sum] at hh
  change (∑ j, (e.repr z) j • ((e j : U) : ArrayR S).ofLp : ↥S → ℝ) ⟨p,hp⟩ =
    (z : ArrayR S) ⟨p,hp⟩ at hh
  rw [Finset.sum_apply] at hh
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  simp only [flatten,hp,↓reduceDIte]
  rw [← hh,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma young {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    a*b ≤ t*a^2 + 1/(4*t)*b^2 := by
  field_simp
  nlinarith [sq_nonneg (2*t*a-b)]

lemma rad_linear (S : Finset ℕ) (v : ℕ → E) {K t : ℝ} (hK : 0 < K)
    (hf : ∀ i, ∃ y : E →ₗ[ℝ] ℝ, ∀ p ∈ S, f i p = y (v p))
    (ht : ∀ i, ∑ p ∈ S, (f i p)^2 ≤ t) :
    rad S f ≤ (S.powerset.card:ℝ) * (K*t + 1/(4*K)*(Module.finrank ℝ E:ℝ)) := by
  let U := LinearMap.range (observe S v)
  let d := Module.finrank ℝ U
  let e : OrthonormalBasis (Fin d) ℝ U := stdOrthonormalBasis ℝ U
  let s := fun B j => signed S B (flatten S (e j))
  have hv (i : ι) (B : Finset ℕ) :
      signed S B (f i) ≤ K*t + 1/(4*K) * ∑ j, (s B j)^2 := by
    obtain ⟨y,hy⟩ := hf i
    let z : U := ⟨observe S v y,⟨y,rfl⟩⟩
    have hz : ‖z‖^2 = ∑ p ∈ S, (f i p)^2 := by
      change ‖observe S v y‖^2 = _
      rw [norm_observe]
      exact sum_congr rfl (fun p hp => by rw [hy p hp])
    have hh : (∑ j, ((e.repr z) j)^2) ≤ t := by
      have hu := EuclideanSpace.norm_sq_eq (e.repr z)
      simp only [Real.norm_eq_abs,sq_abs] at hu
      rw [← hu,e.repr.norm_map,hz]
      exact ht i
    have he : signed S B (f i) = signed S B (flatten S z) :=
      (show signed S B (f i) = signed S B (fun p => y (v p)) by
        exact sum_congr rfl (fun p hp => by rw [hy p hp])).trans (signed_same ..)
    rw [he,signed_repr S B e z]
    refine le_trans (sum_le_sum (s:=univ) (fun j _ => young hK ((e.repr z) j) (s B j))) ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hh hK.le) le_rfl
  have hm (B : Finset ℕ) :
      best (fun i => signed S B (f i)) ≤ K*t + 1/(4*K) * ∑ j, (s B j)^2 := by
    obtain ⟨i,hi⟩ := best_wit (fun i => signed S B (f i))
    rw [hi]
    exact hv i B
  have he (j : Fin d) : ∑ B ∈ S.powerset, (s B j)^2 = S.powerset.card :=
    rad_unit S (e j) (e.norm_eq_one j)
  apply le_trans (sum_le_sum (s:=S.powerset) (fun B _ => hm B))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd : (d:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast observe_dim S v
  calc
    _ = (S.powerset.card:ℝ)*(K*t + 1/(4*K)*(d:ℝ)) := by ring
    _ ≤ _ := by gcongr

lemma orient_sides (S : Finset ℕ) (v w : ℕ → E) {K t : ℝ} (hK : 0 < K) :
    ∃ B ⊆ S, ∀ y : E →ₗ[ℝ] ℝ,
      (∑ p ∈ S, y (v p)^2) ≤ t → (∑ p ∈ S, y (w p)^2) ≤ t →
      signed S B (fun p => max (y (v p)) 0 - max (y (w p)) 0) ≤
        2 * (K*t + 1/(4*K)*(Module.finrank ℝ E:ℝ)) := by
  by_contra! hn
  choose y hy₁ hy₂ hy₃ using (fun B : ↥S.powerset => hn B (mem_powerset.mp B.property))
  let _ : Nonempty ↥S.powerset := ⟨⟨∅,by simp⟩⟩
  let l := fun (i : ↥S.powerset) p => y i (v p)
  let r := fun (i : ↥S.powerset) p => y i (w p)
  let T := K*t + 1/(4*K)*(Module.finrank ℝ E:ℝ)
  have hl : rad S l ≤ S.powerset.card * T :=
    rad_linear S v hK (fun i => ⟨y i,fun _ _ => rfl⟩) hy₁
  have hr : rad S (fun i p => -r i p) ≤ S.powerset.card * T :=
    rad_linear S w hK (fun i => ⟨-y i,fun _ _ => rfl⟩)
      (fun i => by simpa only [r,neg_sq] using hy₂ i)
  have hg := (rad_diff S l r).trans (add_le_add hl hr)
  let f := fun i p => max (l i p) 0 - max (r i p) 0
  have hu (B : Finset ℕ) (hB : B ∈ S.powerset) :
      2*T < best (fun i => signed S B (f i)) :=
    lt_of_lt_of_le (hy₃ ⟨B,hB⟩) (best_ge (fun i => signed S B (f i)) ⟨B,hB⟩)
  have hh : ∑ _B ∈ S.powerset, 2*T < rad S f :=
    sum_lt_sum_of_nonempty (show S.powerset.Nonempty from ⟨∅,by simp⟩) hu
  rw [sum_const,nsmul_eq_mul] at hh
  have hlt := hh.trans_le hg
  linarith

def level (r : ℕ) : ℝ := 1 / (100000*r)

lemma light_orientation (S : Finset ℕ) (v w : ℕ → E) (hr : 0 < r)
    (hd : Module.finrank ℝ E ≤ 30*r) :
    ∃ B ⊆ S, ∀ y : E →ₗ[ℝ] ℝ,
      (∑ p ∈ S, y (v p)^2) ≤ level r → (∑ p ∈ S, y (w p)^2) ≤ level r →
      signed S B (fun p => max (y (v p)) 0 - max (y (w p)) 0) ≤ 1/28 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd' : (Module.finrank ℝ E:ℝ) ≤ 30 * (r:ℝ) := by exact_mod_cast hd
  obtain ⟨B,hb,hh⟩ := orient_sides S v w (t:=level r)
    (show (0:ℝ) < 900*(r:ℝ) by positivity)
  refine ⟨B,hb,fun y hv hw => (hh y hv hw).trans ?_⟩
  unfold level
  field_simp
  linarith

#print axioms G018Thin.rad_le
#print axioms G018Thin.rad_diff
#print axioms G018Thin.signed_sq
#print axioms G018Thin.observe_dim
#print axioms G018Thin.signed_repr
#print axioms G018Thin.rad_linear
#print axioms G018Thin.orient_sides
#print axioms G018Thin.light_orientation

end
end G018Thin

/-!
Membership in the image of a finite coefficient box, by separation.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def collect (V : Finset ℕ) (f : ℕ → E) : (↥V → ℝ) →ₗ[ℝ] E where
  toFun a := ∑ i : ↥V, a i • f i.val
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' c a := by simp [mul_smul,smul_sum]

def positiveSum (V : Finset ℕ) (z : ℕ → ℝ) := ∑ i ∈ V, max (z i) 0

theorem box_image (f : ℕ → E)
    (h : ∀ y : E →ₗ[ℝ] ℝ,
      (∑ p ∈ P, y (f p)) ≤ 9/4 * positiveSum V (fun p => y (f p))) :
    ∃ a : ↥V → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 9/4) ∧ collect V f a = ∑ p ∈ P, f p := by
  let I := Set.Icc (0 : ↥V → ℝ) (fun _ => (9/4:ℝ))
  have hm : (∑ p ∈ P, f p) ∈ collect V f '' I := by
    by_contra hn
    have hc : Convex ℝ (collect V f '' I) := (convex_Icc _ _).linear_image _
    have ht : IsClosed (collect V f '' I) :=
      (isCompact_Icc.image (collect V f).continuous_of_finiteDimensional).isClosed
    obtain ⟨y,u,hu,hl⟩ := geometric_hahn_banach_closed_point hc ht hn
    let b := fun i : ↥V => if 0 ≤ y (f i.val) then (9/4:ℝ) else 0
    have hb : b ∈ I := by
      constructor <;> intro i <;> simp only [b,Pi.zero_apply] <;> split <;> norm_num
    have he : y (collect V f b) = 9/4 * positiveSum V (fun p => y (f p)) := by
      change y (∑ i : ↥V, b i • f i.val) = _
      unfold positiveSum
      rw [map_sum,mul_sum,Finset.sum_subtype V (p:=fun j => j ∈ V)
        (F:=inferInstanceAs (Fintype ↥V)) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul]
      by_cases hi : 0 ≤ y (f i.val)
      · simp [b,hi]
      simp [b,hi,max_eq_right (le_of_not_ge hi)]
    have hv := hu (collect V f b) ⟨b,hb,rfl⟩
    rw [he] at hv
    rw [map_sum] at hl
    exact (h y.toLinearMap).not_gt (hv.trans hl)
  obtain ⟨a,ha,hv⟩ := hm
  exact ⟨a,fun i => ⟨ha.1 i,ha.2 i⟩,hv⟩

lemma match_on (hv : V ⊆ P) (hf : ∀ i ∈ V, n-i ∉ V) (f : ℕ → E)
    (h : ∀ y : E →ₗ[ℝ] ℝ,
      (∑ p ∈ P, y (f p)) ≤ 9/4 * positiveSum V (fun p => y (f p))) :
    ∃ a : ℕ → ℝ, (∀ p, 0 ≤ a p ∧ a p ≤ 9/4) ∧ (∀ p ∉ P, a p = 0) ∧
      (∀ p, a p * a (n-p) = 0) ∧ (∑ p ∈ P, a p • f p) = ∑ p ∈ P, f p := by
  obtain ⟨a,ha,hg⟩ := box_image f h
  let b := fun p => if hp : p ∈ V then a ⟨p,hp⟩ else 0
  have hb (p) (hp : p ∉ V) : b p = 0 := by simp [b,hp]
  refine ⟨b,?_,fun p hp => hb p (fun h => hp (hv h)),?_,?_⟩
  · intro p
    dsimp [b]
    split
    · exact ha _
    norm_num
  · intro p
    by_cases hp : p ∈ V
    · rw [hb _ (hf p hp),mul_zero]
    rw [hb p hp,zero_mul]
  rw [← sum_subset hv (fun p _ hp => by rw [hb p hp,zero_smul]),
    Finset.sum_subtype V (p:=fun j => j ∈ V) (F:=inferInstanceAs (Fintype ↥V)) (fun _ => Iff.rfl)]
  simpa [b,collect] using hg

def lOne (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, |z p|

lemma pos_and_neg (P : Finset ℕ) (z : ℕ → ℝ) :
    (∑ p ∈ P, z p) + lOne P z = 2 * positiveSum P z := by
  unfold lOne positiveSum
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total (z p) 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h];ring
  rw [max_eq_left h,abs_of_nonneg h];ring

lemma pos_nn (S : Finset ℕ) (z : ℕ → ℝ) : 0 ≤ positiveSum S z :=
  sum_nonneg fun _ _ => le_max_right ..

lemma pos_le (h : S ⊆ T) (z : ℕ → ℝ) : positiveSum S z ≤ positiveSum T z :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_right ..)

lemma dual_arith {z : ℕ → ℝ} {t : ℝ}
    (hd : (∑ p ∈ P \ T, |z p|) ≤ 1/52*lOne P z)
    (hr : T ⊆ P)
    (he : positiveSum T z ≤ 2*positiveSum V z + t)
    (ht : t ≤ 1/28*lOne P z) :
    (∑ p ∈ P, z p) ≤ 9/4*positiveSum V z := by
  have hu : positiveSum (P \ T) z ≤ ∑ p ∈ P \ T, |z p| :=
    sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)
  have hv : positiveSum (P \ T) z + positiveSum T z = positiveSum P z := sum_sdiff hr
  have hz : ∑ p ∈ P, z p ≤ lOne P z := sum_le_sum fun _ _ => le_abs_self _
  have hh : 0 ≤ lOne P z := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [pos_and_neg P z,hd,he,ht,hu,hv,hz,hh]

def dominates (P : Finset ℕ) (f : ℕ → E) (w : ℕ → ℝ) :=
  (∀ p ∈ P, 0 ≤ w p) ∧ ∀ y : E →ₗ[ℝ] ℝ, ∀ p ∈ P,
    |y (f p)| ≤ w p * lOne P (fun i => y (f i))

lemma removed {f : ℕ → E} {w : ℕ → ℝ} (hd : dominates P f w)
    (hh : ∑ p ∈ P \ T, w p ≤ 1/52) (y : E →ₗ[ℝ] ℝ) :
    ∑ p ∈ P \ T, |y (f p)| ≤ 1/52*lOne P (fun p => y (f p)) := by
  have hv := sum_le_sum (s:=P \ T) (fun p hp => hd.2 y p (mem_sdiff.mp hp).1)
  rw [← sum_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ => abs_nonneg _))

lemma little_sq {f : ℕ → E} {w : ℕ → ℝ} {t : ℝ} (hd : dominates P f w)
    (ht : 0 ≤ t) (hv : V ⊆ P) (hh : ∀ p ∈ V, w p ≤ t) (y : E →ₗ[ℝ] ℝ) :
    (∑ p ∈ V, y (f p)^2) ≤ t*(lOne P (fun i => y (f i)))^2 := by
  let L := lOne P (fun i => y (f i))
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have he (p) (hp : p ∈ V) : y (f p)^2 ≤ t*L*|y (f p)| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right
      ((hd.2 y p (hv hp)).trans (mul_le_mul_of_nonneg_right (hh p hp) hL)) (abs_nonneg _)
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => abs_nonneg _)) (mul_nonneg ht hL)

def apart (n : ℕ) (z : ℕ → ℝ) (p : ℕ) := max (z p) 0 - max (z (n-p)) 0

lemma switch_scale {e : ℝ} (he : 0 ≤ e) (z : ℕ → ℝ) (S B : Finset ℕ) (n : ℕ) :
    signed S B (apart n (fun p => e*z p)) = e * signed S B (apart n z) := by
  unfold signed apart
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_left_comm e,mul_sub e,mul_max_of_nonneg _ _ he,mul_max_of_nonneg _ _ he,mul_zero]

lemma oriented_contrast {L : ℝ} (hL : 0 ≤ L)
    {v : ℕ → E} {y : E →ₗ[ℝ] ℝ} (hₗ : (∑ p ∈ S, y (v p)^2) ≤ level r * L^2)
    (hᵣ : (∑ p ∈ S, y (v (n-p))^2) ≤ level r * L^2)
    (h : ∀ w : E →ₗ[ℝ] ℝ, (∑ p ∈ S, w (v p)^2) ≤ level r →
      (∑ p ∈ S, w (v (n-p))^2) ≤ level r →
      signed S B (apart n (fun p => w (v p))) ≤ 1/28) :
    signed S B (apart n (fun p => y (v p))) ≤ 1/28 * L := by
  rcases hL.eq_or_lt with hL|hL
  · subst L
    have hp (p) (hp : p ∈ S) : y (v p) = 0 ∧ y (v (n-p)) = 0 := by
      have hl := (single_le_sum (f:=fun p => y (v p)^2) (fun _ _ => sq_nonneg _) hp).trans hₗ
      have hr := (single_le_sum (f:=fun p => y (v (n-p))^2) (fun _ _ => sq_nonneg _) hp).trans hᵣ
      constructor <;> nlinarith
    unfold signed
    rw [sum_eq_zero (fun p hq => by simp [apart,(hp p hq).1,(hp p hq).2]),mul_zero]
  have hg (a : ℕ → E) (ha : ∑ p ∈ S, y (a p)^2 ≤ level r * L^2) :
      ∑ p ∈ S, (L⁻¹ • y) (a p)^2 ≤ level r := by
    simp only [LinearMap.smul_apply,smul_eq_mul,mul_pow,← mul_sum,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity),mul_comm]
    exact ha
  have ht := h (L⁻¹ • y) (hg v hₗ) (hg (fun p => v (n-p)) hᵣ)
  simp only [LinearMap.smul_apply,smul_eq_mul] at ht
  rw [switch_scale (by positivity) (fun p => y (v p)),inv_mul_le_iff₀ hL,mul_comm L] at ht
  exact ht

#print axioms G018Thin.box_image
#print axioms G018Thin.match_on
#print axioms G018Thin.dual_arith
#print axioms G018Thin.little_sq
#print axioms G018Thin.oriented_contrast

end
end G018Thin

/-!
A matching is split by the signs on its smaller elements. Conditional on
the total influence of the preliminary deletions, every linear functional
satisfies the inequality needed for the coefficient box.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}


variable {R H : Finset ℕ} {z : ℕ → ℝ}

def revset (n : ℕ) (B : Finset ℕ) := B.image (fun p => n-p)

lemma revset_le (hb : B ⊆ lefts n R) : revset n B ⊆ rights n R :=
  image_subset_image hb

lemma revset_sum {M : Type} [AddCommMonoid M]
    (hb : B ⊆ lefts n R) (u : ℕ → M) :
    ∑ p ∈ revset n B, u p = ∑ p ∈ B, u (n-p) := by
  apply sum_image
  intro p hp q hq he
  have hp' := (ldata (hb hp)).2.1
  have hq' := (ldata (hb hq)).2.1
  dsimp only at he
  omega

lemma lr_disjoint (n : ℕ) (R : Finset ℕ) : Disjoint (lefts n R) (rights n R) :=
  disjoint_left.mpr fun _ h h' => (ldata h).2.1.not_ge (rdata h').2.1.le

def removedEnds (n : ℕ) (R B : Finset ℕ) := B ∪ revset n (lefts n R \ B)
def retained (n : ℕ) (R B : Finset ℕ) := R \ removedEnds n R B

lemma retained_disjoint (hc : clean R n) (B : Finset ℕ) :
    ∀ p ∈ retained n R B, n-p ∉ retained n R B := by
  have ht (p) (hp : p ∈ retained n R B) (hq : n-p ∈ retained n R B)
      (hh : p < n-p) : False := by
    obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
    obtain ⟨hq,he⟩ := mem_sdiff.mp hq
    have hl : p ∈ lefts n R := mem_filter.mpr ⟨hp,hh,hq⟩
    by_cases hb : p ∈ B
    · exact hd (mem_union_left _ hb)
    exact he (mem_union_right _ (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hl,hb⟩,rfl⟩))
  intro p hp hq
  obtain ⟨hx,hy⟩ := hc p (mem_sdiff.mp hp).1
  by_cases he : p < n-p
  · exact ht p hp hq he
  exact ht (n-p) hq (by rwa [show n-(n-p)=p by omega]) (by omega)

lemma dropped_eq (hb : B ⊆ lefts n R) (z : ℕ → ℝ) :
    2*positiveSum (removedEnds n R B) z =
      positiveSum (lefts n R ∪ rights n R) z + signed (lefts n R) B (apart n z) := by
  let g := fun p => max (z p) 0
  let T := lefts n R
  have htr : rights n R = revset n T := rfl
  have hh := (lr_disjoint n R).mono hb (revset_le (B:=T \ B) (sdiff_subset ..))
  have hsum : signed T B (apart n z) =
      (∑ p ∈ B, (g p - g (n-p))) - ∑ p ∈ T \ B, (g p - g (n-p)) := by
    unfold signed
    rw [← sum_sdiff hb]
    have hd (p) (hp : p ∈ B) : spin B p * apart n z p = g p - g (n-p) := by
      simp [spin,apart,g,hp]
    have hv (p) (hp : p ∈ T \ B) :
        spin B p * apart n z p = -(g p - g (n-p)) := by
      simp [spin,apart,g,(mem_sdiff.mp hp).2]
    rw [sum_congr rfl hd,sum_congr rfl hv,sum_neg_distrib]
    ring
  unfold removedEnds positiveSum
  rw [sum_union hh,sum_union (lr_disjoint ..),htr,
    revset_sum (show T \ B ⊆ lefts n R from sdiff_subset ..),
    revset_sum (show T ⊆ lefts n R from Subset.rfl)]
  have h₁ := sum_sdiff hb (f:=g)
  have h₂ := sum_sdiff hb (f:=fun p => g (n-p))
  rw [sum_sub_distrib,sum_sub_distrib] at hsum
  change 2*((∑ p ∈ B, g p) + ∑ p ∈ T \ B, g (n-p)) =
    (∑ p ∈ T, g p) + (∑ p ∈ T, g (n-p)) + signed T B (apart n z)
  unfold T at *
  linarith only [h₁,h₂,hsum]

lemma contrast (hb : B ⊆ lefts n R) (z : ℕ → ℝ) :
    positiveSum R z ≤ 2*positiveSum (retained n R B) z + signed (lefts n R) B (apart n z) := by
  have hl : lefts n R ⊆ R := filter_subset ..
  have hr : rights n R ⊆ R := fun _ hp => (rdata hp).1
  have hd : removedEnds n R B ⊆ R := union_subset (hb.trans hl)
    ((revset_le (sdiff_subset ..)).trans hr)
  have he : positiveSum (retained n R B) z + positiveSum (removedEnds n R B) z =
      positiveSum R z := sum_sdiff hd
  have hu := pos_le (union_subset hl hr) z
  linarith only [he,hu,dropped_eq hb z]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : ℕ → E} {w : ℕ → ℝ}

lemma match_light (hr : 0 < r) (hd : Module.finrank ℝ E ≤ 30*r) (hm : dominates P f w)
    (hc : clean R n) (hu : R ⊆ P) (hlost : ∑ p ∈ P \ R, w p ≤ 1/52)
    (ht : ∀ p ∈ R, n-p ∈ R → w p ≤ level r) :
    ∃ a : ℕ → ℝ, (∀ p, 0 ≤ a p ∧ a p ≤ 9/4) ∧ (∀ p ∉ P, a p = 0) ∧
      (∀ p, a p * a (n-p) = 0) ∧ (∑ p ∈ P, a p • f p) = ∑ p ∈ P, f p := by
  obtain ⟨B,hb,hz⟩ := light_orientation (lefts n R) f (fun p => f (n-p)) hr hd
  apply match_on ((show retained n R B ⊆ R from sdiff_subset ..).trans hu)
    (retained_disjoint hc B)
  intro y
  have h₀ : 0 ≤ level r := by unfold level;positivity
  have hl := little_sq hm h₀ (show lefts n R ⊆ P from fun p hp => hu (ldata hp).1)
    (fun p hp => ht p (ldata hp).1 (ldata hp).2.2) y
  have htr : rights n R ⊆ P := fun p hp => hu (rdata hp).1
  have ht' (p) (hp : p ∈ rights n R) : w p ≤ level r :=
    ht p (rdata hp).1 (ldata (rdata hp).2.2).1
  have hh := little_sq hm h₀ htr ht' y
  change (∑ p ∈ revset n (lefts n R), y (f p)^2) ≤ _ at hh
  rw [revset_sum (show lefts n R ⊆ lefts n R from Subset.rfl) (fun p => y (f p)^2)] at hh
  have hL : 0 ≤ lOne P (fun p => y (f p)) := sum_nonneg (fun _ _ => abs_nonneg _)
  exact dual_arith (removed hm hlost y) hu (contrast hb _)
    (oriented_contrast hL hl hh hz)

#print axioms G018Thin.retained_disjoint
#print axioms G018Thin.dropped_eq
#print axioms G018Thin.contrast
#print axioms G018Thin.match_light

variable {a : ℕ → ℕ → ℝ}

def risk (S : Finset ℕ) (a : ℕ → ℕ → ℝ) (r X i : ℕ) :=
  diag S a X i + (100000*r) * corr S a X i
def heavy (P : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  P.filter (fun p => level r < w p)

lemma risk_nn (S : Finset ℕ) (r X : ℕ) (h : ∀ p ∈ S, 0 ≤ a i p) :
    0 ≤ risk S a r X i := by
  unfold risk corr diag
  refine add_nonneg (sum_nonneg ?_) (mul_nonneg (by positivity) (sum_nonneg ?_))
  · intro p hp
    split
    · exact h _ hp
    exact le_rfl
  intro p hp
  apply sum_nonneg
  intro q hq
  split
  · exact mul_nonneg (h p hp) (h q hq)
  exact le_rfl

lemma risk_bound (hr : 0 < r) (hp : P ⊆ S) (hn : ∀ p ∈ P, p ≤ X+i)
    (hs : ∀ p ∈ S, 0 ≤ a i p) :
    ∑ p ∈ P \ keep (X+i) P (heavy P (a i) r), a i p ≤ risk S a r X i := by
  let n := X+i
  let H := heavy P (a i) r
  let g := fun p q => if p+q = n then a i p*a i q else 0
  have hg (p) (hp' : p ∈ S) (q) (hq' : q ∈ S) : 0 ≤ g p q := by
    dsimp [g];split
    · exact mul_nonneg (hs p hp') (hs q hq')
    exact le_rfl
  let K := (100000:ℝ)*r
  have hk : 0 < K := by unfold K; positivity
  let d := fun p => if p+p=n then a i p else 0
  have hd (p) (hp' : p ∈ S) : 0 ≤ d p := by
    dsimp [d];split
    · exact hs p hp'
    exact le_rfl
  let G := fun p => d p + K*(∑ q ∈ S, g p q)
  have hG (p) (hp' : p ∈ S) : 0 ≤ G p :=
    add_nonneg (hd p hp') (mul_nonneg hk.le (sum_nonneg (hg p hp')))
  have he (p) (h : p ∈ P \ keep n P H) : a i p ≤ G p := by
    obtain ⟨hh,hbad⟩ := mem_sdiff.mp h
    have hp' := hp hh
    by_cases hmid : p+p=n
    · have h₀ : d p = a i p := by simp [d,hmid]
      exact h₀.ge.trans (le_add_of_nonneg_right (mul_nonneg hk.le (sum_nonneg (hg p hp'))))
    have hm : n-p ∈ H := by_contra fun hz => hbad (mem_filter.mpr ⟨hh,hmid,hz⟩)
    obtain ⟨hq,hq'⟩ := mem_filter.mp hm
    have hv : 1/K < a i (n-p) := hq'
    have ht : p ≤ n := hn p hh
    have h₁ : 1 ≤ K * a i (n-p) := by
      rw [mul_comm]; exact ((div_lt_iff₀ hk).mp hv).le
    calc
      _ ≤ a i p * (K * a i (n-p)) := le_mul_of_one_le_right (hs p hp') h₁
      _ = K * g p (n-p) := by simp [g,show p+(n-p)=n by omega];ring
      _ ≤ K * ∑ q ∈ S,g p q := mul_le_mul_of_nonneg_left (single_le_sum (hg p hp') (hp hq)) hk.le
      _ ≤ _ := le_add_of_nonneg_left (hd p hp')
  have hd' : P \ keep n P H ⊆ S := (sdiff_subset ..).trans hp
  refine (sum_le_sum he).trans
    ((sum_le_sum_of_subset_of_nonneg hd' (fun p hp' _ => hG p hp')).trans ?_)
  unfold G
  rw [sum_add_distrib,← mul_sum]
  exact le_rfl

lemma low_risk (hr : 0 < r) (hd : Module.finrank ℝ E ≤ 30*r) (hp : P ⊆ S)
    (hn : ∀ p ∈ P, p ≤ X+i) (hs : ∀ p ∈ S, 0 ≤ a i p) (hm : dominates P f (a i))
    (hh : risk S a r X i ≤ 1/52) :
    ∃ b : ℕ → ℝ, (∀ p, 0 ≤ b p ∧ b p ≤ 9/4) ∧ (∀ p ∉ P, b p = 0) ∧
      (∀ p, b p * b (X+i-p) = 0) ∧ (∑ p ∈ P, b p • f p) = ∑ p ∈ P, f p := by
  let H := heavy P (a i) r
  let R := keep (X+i) P H
  have hc : clean R (X+i) :=
    fun p h => ⟨hn p (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine match_light hr hd hm hc (filter_subset ..) ((risk_bound hr hp hn hs).trans hh) ?_
  intro p hp' hq
  have ht := hn p (mem_filter.mp hp').1
  apply le_of_not_gt
  intro hbad
  have hu := (mem_filter.mp hq).2.2
  rw [show X+i-(X+i-p)=p by omega] at hu
  exact hu (mem_filter.mpr ⟨(mem_filter.mp hp').1,hbad⟩)

#print axioms G018Thin.risk_nn
#print axioms G018Thin.risk_bound
#print axioms G018Thin.low_risk

end
end G018Thin
