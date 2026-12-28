import Mathlib
import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01

-- Common-divisor mass bounds using two distinct boxes, with the zero numerator removed.
namespace G018Dsw
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def ν (T : Finset K[X]) (x : K[X]) : ℝ :=
  ∑ g ∈ T.filter (fun g => g ∣ x), (Fintype.card K:ℝ)^g.natDegree

lemma ν_nn (T : Finset K[X]) (x : K[X]) : 0 ≤ ν T x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma box_mass {T S : Finset K[X]} {A : ℝ}
    (hc : ∀ g ∈ T, ((S.filter (fun x => g ∣ x)).card : ℝ) *
        (Fintype.card K : ℝ)^g.natDegree ≤ A) :
    ∑ x ∈ S, ν T x ≤ (T.card : ℝ) * A := by
  simp only [ν, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _g ∈ T, A := by
      refine Finset.sum_le_sum fun g hg => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact hc g hg
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

variable [DecidableEq K]

lemma v_degree {i : ℕ} {x : K[X]} (hx : x ∈ (Mi.V K i).erase 0) :
    x.natDegree < i :=
  (Polynomial.natDegree_lt_iff_degree_lt (Finset.mem_erase.mp hx).1).mpr
    (Mi.memV.mp (Finset.mem_erase.mp hx).2)

lemma M_div {j : ℕ} {g : K[X]} (hg : g.Monic) :
    ((Mi.M K j).filter (fun x => g ∣ x)) ⊆ (Mi.M K (j-g.natDegree)).image (g * ·) := by
  intro x hx
  obtain ⟨hm,y,rfl⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxy,he⟩ := Mi.miff.mp hm
  have hy := hg.of_mul_monic_left hxy
  rw [natDegree_mul hg.ne_zero hy.ne_zero] at he
  exact mem_image.mpr ⟨y,Mi.miff.mpr ⟨hy,by omega⟩,rfl⟩

lemma M_mass {T : Finset K[X]} (hT : ∀ g ∈ T, Monic g) (j : ℕ) :
    ∑ x ∈ Mi.M K j, ν T x ≤ (T.card:ℝ) * (Fintype.card K:ℝ)^j := by
  refine box_mass ?_
  intro g hg
  rcases ((Mi.M K j).filter (fun x => g ∣ x)).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxm,hxj⟩ := Mi.miff.mp hm
  have hn := (natDegree_le_of_dvd hd hxm.ne_zero).trans hxj.le
  have hc := (Finset.card_le_card (M_div (j := j) (hT g hg))).trans card_image_le
  rw [Mi.cardM] at hc
  have hp : (((Mi.M K j).filter (fun x => g ∣ x)).card:ℝ) ≤
      (Fintype.card K:ℝ)^(j-g.natDegree) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← pow_add, Nat.sub_add_cancel hn]

lemma V_mass {T : Finset K[X]} (hT : ∀ g ∈ T, Monic g) (i : ℕ) :
    ∑ m ∈ (Mi.V K i).erase 0, ν T m ≤ (T.card:ℝ) * (Fintype.card K:ℝ)^i := by
  refine box_mass ?_
  intro g hg
  let A := ((Mi.V K i).erase 0).filter (fun x => g ∣ x)
  rcases A.eq_empty_or_nonempty with he|⟨x,hx⟩
  · dsimp only [A] at he
    rw [he, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hx
  have hn := (natDegree_le_of_dvd hd (Finset.mem_erase.mp hm).1).trans (v_degree hm).le
  have hi : A ⊆ (Mi.V K (i-g.natDegree)).image (g * ·) := by
    intro y hy
    obtain ⟨hy,z,rfl⟩ := Finset.mem_filter.mp hy
    have hz := right_ne_zero_of_mul (Finset.mem_erase.mp hy).1
    have hl := v_degree hy
    rw [natDegree_mul (hT g hg).ne_zero hz] at hl
    exact mem_image.mpr ⟨z,Mi.memV.mpr
      ((natDegree_lt_iff_degree_lt hz).mp (by omega)),rfl⟩
  have hc := (Finset.card_le_card hi).trans card_image_le
  rw [Mi.cardV] at hc
  have hp : (A.card:ℝ) ≤ (Fintype.card K:ℝ)^(i-g.natDegree) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← pow_add, Nat.sub_add_cancel hn]

section
variable (D : K[X] → Finset K[X])
  (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
include hD

omit [DecidableEq K] in
lemma weight_of_dvd {g Q m : K[X]} (hQ : Q ≠ 0) (ha : g ∣ Q) (hb : g ∣ m) :
    (Fintype.card K:ℝ)^g.natDegree ≤ ν (D Q) m := by
  have hg : normalize g ∈ (D Q).filter (fun x => x ∣ m) :=
    mem_filter.mpr ⟨(hD hQ).mpr ⟨monic_normalize (ne_zero_of_dvd_ne_zero hQ ha),
      normalize_dvd_iff.mpr ha⟩, normalize_dvd_iff.mpr hb⟩
  classical
  unfold ν
  simpa only [natDegree_normalize] using
    (Finset.single_le_sum (f := fun x : K[X] => (Fintype.card K:ℝ)^x.natDegree)
      (fun x _ => by positivity) hg)

-- Split each divisor of Qb between the fixed level and the varying cofactor.
-- Only the fixed-level part needs to be stripped of H.
omit [DecidableEq K] in
lemma ram_majorant {Q H b m : K[X]} (hQ : Q ≠ 0) (hb : b ≠ 0)
    (h : IsCoprime Q H) (hx : H*m ≠ 0) :
    ν (D (Q*b)) (H*m) ≤ ((D (H*m)).card : ℝ) * (ν (D Q) m * ν (D (H*m)) b) := by
  let A := (D (Q*b)).filter (fun g => g ∣ H*m)
  have hs : A ⊆ D (H*m) := by
    intro g hg
    obtain ⟨hg1,hg2⟩ := Finset.mem_filter.mp hg
    exact (hD hx).mpr ⟨((hD (mul_ne_zero hQ hb)).mp hg1).1,hg2⟩
  calc
    _ ≤ ∑ _ ∈ A, ν (D Q) m * ν (D (H*m)) b := by
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hc,hm⟩ := Finset.mem_filter.mp hg
      obtain ⟨x,y,hxQ,hyb,he⟩ := exists_dvd_and_dvd_of_dvd_mul
        (((hD (mul_ne_zero hQ hb)).mp hc).2)
      have hxm : x ∣ m :=
        (h.of_isCoprime_of_dvd_left hxQ).dvd_of_dvd_mul_left
          ((show x ∣ g by rw [he]; exact dvd_mul_right _ _).trans hm)
      have hyx : y ∣ H*m := (show y ∣ g by rw [he]; exact dvd_mul_left _ _).trans hm
      rw [he,natDegree_mul (ne_zero_of_dvd_ne_zero hQ hxQ) (ne_zero_of_dvd_ne_zero hb hyb),
        pow_add]
      exact mul_le_mul (weight_of_dvd D hD hQ hxQ hxm) (weight_of_dvd D hD hx hyx hyb)
        (by positivity) (ν_nn _ _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hs) (mul_nonneg (ν_nn _ _) (ν_nn _ _))

lemma divisor_sum_box {Q H m : K[X]} (hQ : Q.Monic) (hH : H ≠ 0)
    (h : IsCoprime Q H) (hm : m ≠ 0) (d : ℕ) :
    ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), ν (D c) (H*m) ≤
      ((D (H*m)).card : ℝ)^2 * (Fintype.card K:ℝ)^(d-Q.natDegree) * ν (D Q) m := by
  have hx := mul_ne_zero hH hm
  have hmon : ∀ g ∈ D (H*m), Monic g := fun _ hg => ((hD hx).mp hg).1
  let S := Mi.M K (d-Q.natDegree)
  calc
    _ ≤ ∑ c ∈ S.image (Q * ·), ν (D c) (H*m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (M_div hQ) (fun _ _ _ => ν_nn _ _)
    _ = ∑ b ∈ S, ν (D (Q*b)) (H*m) := by
      rw [Finset.sum_image (fun _ _ _ _ eq => mul_left_cancel₀ hQ.ne_zero eq)]
    _ ≤ ∑ b ∈ S, ((D (H*m)).card : ℝ) * (ν (D Q) m * ν (D (H*m)) b) := by
      refine Finset.sum_le_sum fun b hb => ?_
      exact ram_majorant D hD hQ.ne_zero (Mi.miff.mp hb).1.ne_zero h hx
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (M_mass hmon (d-Q.natDegree)) (ν_nn (D Q) m)) (Nat.cast_nonneg _)).trans ?_
      exact le_of_eq (by ring)
end

private lemma power_budget {q C ε : ℝ} {d r i : ℕ} (hq : 1 ≤ q)
    (hC : 0 < C) (hi : i ≤ r) (hr : r ≤ d) :
    ((C * q ^ (ε/5 * (2*(d:ℝ)))) ^ 2 * q^(d-r)) *
        ((C * q ^ (ε/5 * d)) * q^i) ≤ C^3 * q^((1+ε)*d : ℝ) := by
  have hp : 0 < q := by linarith
  calc
    _ = C^3 * q ^ (ε*(d:ℝ)) * q^(d-r+i) := by
      rw [pow_add, mul_pow, sq (q ^ (ε/5 * (2*(d:ℝ)))),
        ← Real.rpow_add hp,
        show ε * (d:ℝ) = ε/5 * (2*d) + ε/5 * (2*d) + ε/5 * d by ring,
        Real.rpow_add hp (_+_) (ε/5 * d)]
      ring
    _ ≤ C^3 * q ^ (ε*(d:ℝ)) * q^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity)
    _ = _ := by
      rw [show (1+ε)*(d:ℝ) = ε*d + d by ring, Real.rpow_add hp, Real.rpow_natCast, mul_assoc]

lemma divisor_total (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε)
    (ht : ∀ x : K[X], x ≠ 0 →
      ((D x).card:ℝ) ≤ C * (Fintype.card K:ℝ)^(ε/5 * (x.natDegree:ℝ)))
    {d r i : ℕ} {Q H : K[X]} (hQ : Q.Monic) (hqr : Q.natDegree = r)
    (hH : H ≠ 0) (hh : IsCoprime Q H) (hi : i ≤ r)
    (hr : r ≤ d) (hd : i + H.natDegree ≤ 2*d) :
    (∑ m ∈ (Mi.V K i).erase 0, ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c),
      ν (D c) (H*m)) ≤ C^3 * (Fintype.card K:ℝ)^((1+ε)*d : ℝ) := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by
    dsimp [q]; exact_mod_cast Fintype.card_pos (α := K)
  have ht' (x : K[X]) (hx : x ≠ 0) (b : ℝ) (hb : (x.natDegree:ℝ) ≤ b) :
      ((D x).card:ℝ) ≤ C * q^(ε/5 * b) :=
    (ht x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_left hb (by positivity))) hC.le)
  let B := (C * q ^ (ε/5 * (2*(d:ℝ)))) ^ 2 * q^(d-r)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : ∀ g ∈ D Q, Monic g := fun _ hg => ((hD hQ.ne_zero).mp hg).1
  calc
    _ ≤ ∑ m ∈ (Mi.V K i).erase 0, B * ν (D Q) m := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm0 := (Finset.mem_erase.mp hm).1
      have hs := divisor_sum_box D hD hQ hH hh hm0 d
      rw [hqr] at hs
      have hdeg : ((H*m).natDegree:ℝ) ≤ 2 * (d:ℝ) := by
        rw [natDegree_mul hH hm0]
        exact_mod_cast (show H.natDegree + m.natDegree ≤ 2*d by
          have := v_degree hm
          omega)
      refine hs.trans (mul_le_mul_of_nonneg_right ?_ (ν_nn _ _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (ht' (H*m) (mul_ne_zero hH hm0) _ hdeg) 2) (by positivity)
    _ ≤ B * ((C * q ^ (ε/5 * d)) * q^i) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((V_mass hT i).trans ?_) hB
      exact mul_le_mul_of_nonneg_right (ht' Q hQ.ne_zero d (by
        rw [hqr]; exact_mod_cast hr)) (by positivity)
    _ ≤ _ := power_budget hq hC hi hr

-- Collapse the inverse variable at l = 0. This works for composite c as well.
def Ksum (ψ : K → ℂ) (c A l : K[X]) :=
  ∑ x ∈ Mi.V K c.natDegree, ∑ y ∈ Mi.V K c.natDegree,
    if c ∣ x*y-1 then Mi.E ψ c (A*x+l*y) else 0

def Rsum (ψ : K → ℂ) (c A : K[X]) :=
  ∑ x ∈ (Mi.V K c.natDegree).filter (fun x => IsCoprime x c), Mi.E ψ c (x*A)

omit [Fintype K] [DecidableEq K] in
lemma unit_of_inverse {c x y : K[X]} (h : c ∣ x*y-1) : IsCoprime x c := by
  obtain ⟨t,ht⟩ := h
  exact ⟨y,-t,by linear_combination ht⟩

lemma find_inverse {c x : K[X]} (hc : c ≠ 0) (hx : IsCoprime x c) :
    ∃ y ∈ Mi.V K c.natDegree, c ∣ x*y-1 := by
  obtain ⟨a,b,hab⟩ := hx
  refine ⟨a%c, Mi.memV.mpr ?_, -(b+x*(a/c)), ?_⟩
  · rw [← degree_eq_natDegree hc]
    exact degree_mod_lt a hc
  · rw [EuclideanDomain.mod_eq_sub_mul_div]
    linear_combination hab

lemma inverse_unique {c x y z : K[X]}
    (hy : y ∈ Mi.V K c.natDegree) (hz : z ∈ Mi.V K c.natDegree)
    (ey : c ∣ x*y-1) (ez : c ∣ x*z-1) : y = z := by
  have hd : c ∣ x * (y-z) := by
    convert dvd_sub ey ez using 1
    ring
  have hd' := (unit_of_inverse ey).symm.dvd_of_dvd_mul_left hd
  by_contra hne
  have h0 := sub_ne_zero.mpr hne
  have hl := degree_sub_le y z
  have hlt := hl.trans_lt (max_lt (Mi.memV.mp hy) (Mi.memV.mp hz))
  exact (not_lt_of_ge (natDegree_le_of_dvd hd' h0))
    ((natDegree_lt_iff_degree_lt h0).mpr hlt)

lemma Ksum_zero (ψ : K → ℂ) {c : K[X]} (hc : c.Monic) (A : K[X]) :
    Ksum ψ c A 0 = Rsum ψ c A := by
  unfold Ksum Rsum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsCoprime x c
  · obtain ⟨y,hy,ey⟩ := find_inverse hc.ne_zero hx
    rw [ite_eq_left hx, Finset.sum_eq_single_of_mem y hy]
    · rw [ite_eq_left ey,zero_mul,add_zero,mul_comm A]
    · intro z hz hne
      exact ite_eq_right (fun h => hne (inverse_unique hz hy h ey))
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero (fun _ _ => ite_eq_right fun h => hx (unit_of_inverse h))

-- An ℓ¹ estimate suffices on one input column. No loss for the number of rows.
lemma zero_column_l1 (ψ : K → ℂ) (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε)
    (ht : ∀ x : K[X], x ≠ 0 →
      ((D x).card:ℝ) ≤ C * (Fintype.card K:ℝ)^(ε/5 * (x.natDegree:ℝ)))
    (hR : ∀ c A : K[X], c.Monic → ‖Rsum ψ c A‖ ≤ ν (D c) A)
    {d r i : ℕ} {Q H : K[X]} (hQ : Q.Monic) (hqr : Q.natDegree = r)
    (hH : H ≠ 0) (hh : IsCoprime Q H) (hi : i ≤ r)
    (hr : r ≤ d) (hd : i + H.natDegree ≤ 2*d) :
    (∑ m ∈ (Mi.V K i).erase 0,
      ‖∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) 0‖) ≤
      C^3 * (Fintype.card K:ℝ)^((1+ε)*d : ℝ) := by
  refine le_trans ?_ (divisor_total D hD hC he ht hQ hqr hH hh hi hr hd)
  refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun c hc => ?_
  have hmon := (Mi.miff.mp (Finset.mem_filter.mp hc).1).1
  rw [Ksum_zero ψ hmon]
  exact hR c _ hmon

omit [Fintype K] in
lemma single_column_bound {I J : Finset K[X]} (hz : 0 ∈ J)
    (A : K[X] → K[X] → ℂ) (f : K[X] → ℂ)
    (hf : ∀ l ∈ J.erase 0, f l = 0)
    {b : ℝ} (h : (∑ m ∈ I, ‖A m 0‖) ≤ b) :
    (∑ m ∈ I, ‖∑ l ∈ J, f l * A m l‖^2) ≤ b^2 * ∑ l ∈ J, ‖f l‖^2 := by
  have he (m : K[X]) : ∑ l ∈ J, f l * A m l = f 0 * A m 0 := by
    refine Finset.sum_eq_single_of_mem 0 hz (fun l hl hne => ?_)
    rw [hf _ (Finset.mem_erase.mpr ⟨hne,hl⟩),zero_mul]
  simp only [he,norm_mul,mul_pow,← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul ((Finset.sum_sq_le_sq_sum_of_nonneg (fun m _ =>
      norm_nonneg (A m 0))).trans (pow_le_pow_left₀
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) h 2))
    (Finset.single_le_sum (f := fun l => ‖f l‖^2) (fun _ _ => sq_nonneg _) hz)
    (sq_nonneg _) (sq_nonneg _)

lemma convert_power {q ε C : ℝ} (hq : 0 < q) (d : ℕ) :
    (C^3 * q^((1+ε)*d : ℝ))^2 =
    (C^3)^2 * Real.rpow q (2*(1+ε)*d) := by
  rw [mul_pow,sq (q^((1+ε)*d:ℝ)),← Real.rpow_add hq]
  change _ = _ * q ^ (2*(1+ε)*d:ℝ)
  rw [show 2 * (1+ε) * (d:ℝ) = (1+ε)*d + (1+ε)*d by ring]

-- Change from the polynomial enumeration in the question to the degreeLT subtype.
lemma box_eq_ram (ψ : AddChar K ℂ) (c A : K[X]) (hc : c.Monic)
    [Fintype (degreeLT K c.natDegree)] :
    Rsum ψ c A =
    ∑ x ∈ (Finset.univ : Finset (degreeLT K c.natDegree)).filter
      (fun x => IsCoprime x.val c),
      ψ (((x.val * A) %ₘ c).coeff (c.natDegree-1)) := by
  classical
  symm
  unfold Rsum
  apply Finset.sum_bij (fun (x : degreeLT K c.natDegree) _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Mi.memV.mpr (mem_degreeLT.mp x.property),
      (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    obtain ⟨hy1,hy2⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨y,mem_degreeLT.mpr (Mi.memV.mp hy1)⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hy2⟩, rfl⟩
  · intro x _
    dsimp only [Mi.E]
    rw [modByMonic_eq_mod _ hc]

omit [Fintype K] [DecidableEq K] in
lemma add_zero (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (h : ∀ x, ‖ψ x‖ = 1) : ψ 0 = 1 := by
  have hn : ψ 0 ≠ 0 := fun e => by simpa [e] using h 0
  apply mul_left_cancel₀ hn
  rw [← hψ, _root_.add_zero, mul_one]

lemma zero_estimate (ψ : K → ℂ) (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hR : ∀ c A : K[X], c.Monic → ‖Rsum ψ c A‖ ≤ ν (D c) A)
    (ht : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card:ℝ) ≤ C * (Fintype.card K:ℝ)^(η * (x.natDegree:ℝ)))
    (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : K[X] → ℂ, (∀ l ∈ (Mi.V K j).erase 0, f l = 0) →
      (∑ m ∈ (Mi.V K i).erase 0, ‖∑ l ∈ Mi.V K j,
        f l * ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l‖^2) ≤
      C * Real.rpow (Fintype.card K : ℝ) (2*(1+ε)*d) * (∑ l ∈ Mi.V K j, ‖f l‖^2) := by
  obtain ⟨C,hC,hτ⟩ := ht (ε/5) (by positivity)
  refine ⟨(C^3)^2, by positivity, ?_⟩
  intro Q H r i j d hQ hr hH hcop _ hi _ hrd hsize f hf
  have h₀ : (0 : K[X]) ∈ Mi.V K j := Mi.memV.mpr (by simp)
  rw [← convert_power (by positivity)]
  apply single_column_bound h₀
    (fun m l => ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l) f hf
  exact zero_column_l1 ψ D hD hC he hτ hR hQ hr hH hcop hi hrd (by omega)

end
end G018Dsw

open Polynomial OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure

theorem Conjectures.Goldbach.DswCuspShortRamanujanZeroColumn : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    let Kl := fun c m l : Polynomial K =>
      ∑ x ∈ V c.natDegree, ∑ y ∈ V c.natDegree,
        if c ∣ x*y-1 then E c (m*x+l*y) else 0
    Odd q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (Q H : Polynomial K) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : Polynomial K → ℂ, (∀ l ∈ (V j).erase 0, f l = 0) →
      (∑ m ∈ (V i).erase 0, ‖∑ l ∈ V j, f l * ∑ c ∈ (M d).filter (fun c => Q ∣ c), Kl c (H*m) l‖^2) ≤
        C * Real.rpow (q : ℝ) (2*(1+ε)*d) * (∑ l ∈ V j, ‖f l‖^2)) := by
  classical
  intro K _ _ q V M ψ ha hn hne E Kl _ ε hε
  let χ : AddChar K ℂ := ⟨ψ,G018Dsw.add_zero ψ ha hn,ha⟩
  have hχ : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := hne
    exact fun h => hx (show χ x = 1 by rw [h, one_apply])
  let D : K[X] → Finset K[X] := monicDivisors
  have hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A) :=
    by intro x A h; exact mem_monicDivisors_iff h
  have hR (c A : K[X]) (hc : c.Monic) :
      ‖G018Dsw.Rsum ψ c A‖ ≤ G018Dsw.ν (D c) A := by
    let Q : OddTwin.M K c.natDegree := ⟨c,hc,rfl⟩
    have hh : G018Dsw.Rsum ψ c A = ramanujanSum χ Q A :=
      G018Dsw.box_eq_ram χ c A hc
    rw [hh]
    exact norm_ramanujanSum_le_sum_divisors χ hχ Q A
  exact G018Dsw.zero_estimate ψ D hD hR (fun _ h => card_monicDivisors_le_rpow h) ε hε

#print axioms Conjectures.Goldbach.DswCuspShortRamanujanZeroColumn
