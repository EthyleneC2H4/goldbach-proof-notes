import Mathlib
import Ram0
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CompositeWeil

namespace G018Dsw
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

-- The full residue transform is an exact scaled isometry.
open scoped ComplexConjugate
def ft (ψ : K → ℂ) (c : K[X]) (S : Finset K[X]) (a : K[X] → ℂ) (t : K[X]) :=
  ∑ x ∈ S, a x * Mi.E ψ c (x*t)

omit [Fintype K] [DecidableEq K] in
lemma character_diff {ψ : K → ℂ}
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hn : ∀ x, ‖ψ x‖ = 1) (c x y : K[X]) :
    Mi.E ψ c x * conj (Mi.E ψ c y) = Mi.E ψ c (x-y) := by
  have hy : ‖Mi.E ψ c y‖ = 1 := hn _
  calc
    _ = (Mi.E ψ c (x-y) * Mi.E ψ c y) * conj (Mi.E ψ c y) := by
      rw [← Mi.eadd ψ ha,sub_add_cancel]
    _ = _ := by rw [mul_assoc,Complex.mul_conj',hy];simp

lemma short_dvd {c : K[X]} {i : ℕ} (hi : i ≤ c.natDegree)
    {x y : K[X]} (hx : x ∈ Mi.V K i) (hy : y ∈ Mi.V K i)
    (hd : c ∣ x-y) : x=y := by
  by_contra h
  have hn := sub_ne_zero.mpr h
  have hl := (degree_sub_le x y).trans_lt (max_lt (Mi.memV.mp hx) (Mi.memV.mp hy))
  exact (not_lt_of_ge (hi.trans (natDegree_le_of_dvd hd hn)))
    ((natDegree_lt_iff_degree_lt hn).mpr hl)

lemma unit_orth {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {c : K[X]} (hc : c.Monic) {x y : K[X]}
    (hx : x ∈ Mi.V K c.natDegree) (hy : y ∈ Mi.V K c.natDegree) :
    (∑ t ∈ Mi.V K c.natDegree, Mi.E ψ c (x*t) * conj (Mi.E ψ c (y*t))) =
      if x=y then (Fintype.card K:ℂ)^c.natDegree else 0 := by
  by_cases he : x=y
  · subst y
    have hn' (t : K[X]) : ‖Mi.E ψ c (x*t)‖ = 1 := hn _
    simp only [Complex.mul_conj',hn',Complex.ofReal_one,one_pow,Finset.sum_const,
      Mi.cardV,nsmul_eq_mul,Nat.cast_pow,mul_one,ite_true]
  rw [ite_eq_right he]
  simp only [character_diff ha hn,←sub_mul]
  exact Mi.cancel ψ ha ht c (x-y) hc (fun hd => he (short_dvd le_rfl hx hy hd))

lemma parseval {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {c : K[X]} (hc : c.Monic) (S : Finset K[X]) (hs : S ⊆ Mi.V K c.natDegree)
    (a : K[X] → ℂ) :
    (∑ t ∈ Mi.V K c.natDegree, ‖ft ψ c S a t‖ ^ 2) =
      (Fintype.card K:ℝ)^c.natDegree * ∑ x ∈ S, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.mul_conj',ft,map_sum,Finset.sum_mul_sum, map_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ S, a x * conj (a y) *
        (∑ t ∈ Mi.V K c.natDegree, Mi.E ψ c (x*t) * conj (Mi.E ψ c (y*t))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem x hx]
      · rw [unit_orth ha hn ht hc (hs hx) (hs hx),ite_eq_left rfl,mul_comm]
      · intro y hy hne
        rw [unit_orth ha hn ht hc (hs hx) (hs hy),ite_eq_right (Ne.symm hne),mul_zero]

def inverseOp (c : K[X]) (f : K[X] → ℂ) (x : K[X]) :=
  ∑ y ∈ Mi.V K c.natDegree, if c ∣ x*y-1 then f y else 0

lemma inverse_op_bound (c : K[X]) (f : K[X] → ℂ) :
    ∑ x ∈ Mi.V K c.natDegree, ‖inverseOp c f x‖^2 ≤
      ∑ y ∈ Mi.V K c.natDegree, ‖f y‖^2 := by
  let V := Mi.V K c.natDegree
  have single (a : K[X]) (b : K[X] → ℂ) :
      ‖inverseOp c b a‖^2 = ∑ y ∈ V, if c ∣ a*y-1 then ‖b y‖^2 else 0 := by
    unfold inverseOp
    by_cases h : ∃ y ∈ V, c ∣ a*y-1
    · obtain ⟨y,hy,hd⟩ := h
      have hu : ∀ z ∈ V, z ≠ y → ¬ c ∣ a*z-1 :=
        fun z hz hn he => hn (inverse_unique hz hy he hd)
      dsimp [V] at *
      rw [Finset.sum_eq_single_of_mem y hy (fun z hz hn => ite_eq_right (hu z hz hn)),
        Finset.sum_eq_single_of_mem y hy (fun z hz hn => ite_eq_right (hu z hz hn)),
        ite_eq_left hd, ite_eq_left hd]
    · push Not at h
      dsimp [V] at *
      rw [Finset.sum_eq_zero (fun z hz => ite_eq_right (h z hz)),
        Finset.sum_eq_zero (fun z hz => ite_eq_right (h z hz))]
      simp
  simp_rw [single]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ x ∈ V, c ∣ x*y-1
  · obtain ⟨x,hx,hd⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx,ite_eq_left hd]
    intro z hz hn
    refine ite_eq_right (fun h => hn (inverse_unique (x := y) hz hx ?_ ?_))
    · rwa [mul_comm y z]
    · rwa [mul_comm y x]
  · push Not at h
    rw [Finset.sum_eq_zero (fun z hz => ite_eq_right (h z hz))]
    exact sq_nonneg _

omit [Fintype K] [DecidableEq K] in
lemma reduce_multiplier (ψ : K → ℂ) (c a x : K[X]) :
    Mi.E ψ c (x*(a%c)) = Mi.E ψ c (a*x) := by
  unfold Mi.E
  have hd : c ∣ x*(a%c)-a*x :=
    ⟨-(x*(a/c)),by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  rw [Polynomial.mod_eq_of_dvd_sub hd]

lemma factor_column {ψ : K → ℂ} (ha : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (c a : K[X]) (S : Finset K[X]) (f : K[X] → ℂ) :
    (∑ l ∈ S, f l * Ksum ψ c a l) =
      ft ψ c (Mi.V K c.natDegree) (inverseOp c (ft ψ c S f)) (a%c) := by
  unfold Ksum
  rw [Finset.sum_congr rfl (fun l _ => Finset.mul_sum _ _ _), Finset.sum_comm]
  unfold ft inverseOp
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [reduce_multiplier, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : c ∣ x*y-1
  · simp only [hy,ite_true, Finset.sum_mul, Mi.eadd ψ ha]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp [hy]

lemma level_inj {Q H c : K[X]} {i : ℕ} (hd : Q ∣ c) (hi : i ≤ Q.natDegree)
    (h : IsCoprime Q H) :
    Set.InjOn (fun m => H*m%c) (↑((Mi.V K i).erase 0) : Set K[X]) := by
  intro x hx y hy he
  have h0 : c ∣ H*(x-y) := by
    rw [← EuclideanDomain.mod_eq_zero,mul_sub,Polynomial.sub_mod]
    exact sub_eq_zero.mpr he
  exact short_dvd hi (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2
    (h.dvd_of_dvd_mul_left (hd.trans h0))

-- H need only be a unit modulo Q. The full matrix modulo c is never assumed invertible.
lemma single_modulus {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {c Q H : K[X]} {i j : ℕ} (hc : c.Monic) (hd : Q ∣ c) (hh : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ c.natDegree) (f : K[X] → ℂ) :
    (∑ m ∈ (Mi.V K i).erase 0, ‖∑ l ∈ Mi.V K j, f l * Ksum ψ c (H*m) l‖^2) ≤
      ((Fintype.card K:ℝ)^c.natDegree)^2 * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  let V := Mi.V K c.natDegree
  let S := (Mi.V K i).erase 0
  let B := ft ψ c (Mi.V K j) f
  let A := inverseOp c B
  have hs : S.image (fun m => H*m%c) ⊆ V := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    apply Mi.memV.mpr
    rw [← degree_eq_natDegree hc.ne_zero]
    exact degree_mod_lt _ hc.ne_zero
  have hj' : Mi.V K j ⊆ V := by
    intro x hx
    exact Mi.memV.mpr ((Mi.memV.mp hx).trans_le (by exact_mod_cast hj))
  simp_rw [factor_column ha]
  calc
    _ = ∑ t ∈ S.image (fun m => H*m%c), ‖ft ψ c V A t‖ ^ 2 :=
      (Finset.sum_image (f := fun t => ‖ft ψ c V A t‖ ^ 2) (level_inj hd hi hh)).symm
    _ ≤ ∑ t ∈ V, ‖ft ψ c V A t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ = (Fintype.card K:ℝ)^c.natDegree * ∑ t ∈ V, ‖A t‖^2 :=
      parseval ha hn ht hc _ (Finset.Subset.refl _) _
    _ ≤ (Fintype.card K:ℝ)^c.natDegree * ∑ t ∈ V, ‖B t‖^2 :=
      mul_le_mul_of_nonneg_left (inverse_op_bound c B) (by positivity)
    _ = _ := by
      rw [show (∑ t ∈ V, ‖B t‖ ^ 2) =
        (Fintype.card K:ℝ)^c.natDegree * ∑ l ∈ Mi.V K j, ‖f l‖^2 from
        parseval ha hn ht hc _ hj' _,sq,mul_assoc]

omit [Fintype K] [DecidableEq K] [Field K] in
lemma finite_triangle {α β : Type} (S : Finset α) (T : Finset β)
    (F : α → β → ℂ) (B : ℝ) (h : ∀ y ∈ T, ∑ x ∈ S, ‖F x y‖^2 ≤ B) :
    (∑ x ∈ S, ‖∑ y ∈ T, F x y‖^2) ≤ (T.card:ℝ)^2 * B := by
  have h1 (x : α) : ‖∑ y ∈ T, F x y‖^2 ≤
      (T.card:ℝ) * ∑ y ∈ T, ‖F x y‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T (F x)) 2).trans ?_
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun y => ‖F x y‖))
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using (Finset.sum_le_sum h)

lemma modulus_block {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {Q H : K[X]} {i j d r : ℕ} (hQ : Q.Monic) (hqr : Q.natDegree = r)
    (hh : IsCoprime Q H) (hi : i ≤ r) (hj : j ≤ r) (hr : r ≤ d) (f : K[X] → ℂ) :
    (∑ m ∈ (Mi.V K i).erase 0,
       ‖∑ l ∈ Mi.V K j, f l * ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c),
         Ksum ψ c (H*m) l‖^2) ≤
    ((Fintype.card K:ℝ)^(d-r+d))^2 * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  let S := (Mi.M K d).filter (fun c => Q ∣ c)
  let V := (Mi.V K i).erase 0
  let B (m c : K[X]) := ∑ l ∈ Mi.V K j, f l * Ksum ψ c (H*m) l
  have he (m : K[X]) :
      (∑ l ∈ Mi.V K j, f l * ∑ c ∈ S, Ksum ψ c (H*m) l) = ∑ c ∈ S, B m c := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hS : (S.card:ℝ) ≤ (Fintype.card K:ℝ)^(d-r) := by
    have hm := (Finset.card_le_card (M_div (j := d) hQ)).trans Finset.card_image_le
    rw [hqr,Mi.cardM] at hm
    exact_mod_cast hm
  have hB (c : K[X]) (hc : c ∈ S) :
      (∑ m ∈ V, ‖B m c‖ ^ 2) ≤
      ((Fintype.card K:ℝ)^d)^2 * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
    obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcm,heq⟩ := Mi.miff.mp hm
    have h := single_modulus ha hn ht hcm hdiv hh (hi.trans hqr.ge)
      ((hj.trans hr).trans heq.ge) f
    rw [heq] at h
    exact h
  calc
    _ = ∑ m ∈ V, ‖∑ c ∈ S, B m c‖^2 := Finset.sum_congr rfl (fun m _ => by rw [he])
    _ ≤ _ := by
      refine (finite_triangle V S B _ hB).trans ?_
      rw [pow_add,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma thin_block {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {Q H : K[X]} {i j d r : ℕ} (hQ : Q.Monic) (hqr : Q.natDegree = r)
    (hh : IsCoprime Q H) (hi : i ≤ r) (hj : j ≤ r) (hr : r ≤ d)
    {ε : ℝ} (hε : ((d-r:ℕ):ℝ) ≤ ε*d) (f : K[X] → ℂ) :
    (∑ m ∈ (Mi.V K i).erase 0,
       ‖∑ l ∈ Mi.V K j, f l * ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c),
         Ksum ψ c (H*m) l‖^2) ≤
    Real.rpow (Fintype.card K:ℝ) (2*(1+ε)*d) * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  refine (modulus_block ha hn ht hQ hqr hh hi hj hr f).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← pow_mul,← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
  · exact_mod_cast Fintype.card_pos (α := K)
  · push_cast
    linarith

-- Translate the inverse-pair convention to a single sum with chosen representatives.
lemma inverse_reindex (ψ : AddChar K ℂ) (c a b : K[X]) (hc : c.Monic)
    [Fintype (degreeLT K c.natDegree)] (inv : K[X] → K[X])
    (hInv : ∀ {x y}, IsCoprime x c → c ∣ x*y-1 → c ∣ y-inv x) :
    Ksum ψ c a b =
      ∑ x ∈ (Finset.univ : Finset (degreeLT K c.natDegree)).filter
        (fun x => IsCoprime x.val c),
        ψ (((a*x.val + b*inv x.val) %ₘ c).coeff (c.natDegree-1)) := by
  classical
  let S := (Mi.V K c.natDegree).filter (fun x => IsCoprime x c)
  calc
    _ = ∑ x ∈ S, Mi.E ψ c (a*x + b*inv x) := by
      dsimp [Ksum,S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : IsCoprime x c
      · obtain ⟨y,hy,ey⟩ := find_inverse hc.ne_zero hx
        rw [ite_eq_left hx, Finset.sum_eq_single_of_mem y hy]
        · rw [ite_eq_left ey]
          have hd : c ∣ (a*x+b*y)-(a*x+b*inv x) := by
            rw [add_sub_add_left_eq_sub, ←mul_sub]
            exact dvd_mul_of_dvd_right (hInv hx ey) _
          unfold Mi.E
          rw [Polynomial.mod_eq_of_dvd_sub hd]
        · intro z hz hne
          exact ite_eq_right (fun h => hne (inverse_unique hz hy h ey))
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero (fun _ _ => ite_eq_right fun h => hx (unit_of_inverse h))
    _ = _ := by
      symm
      apply Finset.sum_bij (fun (x : degreeLT K c.natDegree) _ => x.val)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Mi.memV.mpr (mem_degreeLT.mp x.property),
          (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro y hy
        obtain ⟨hy1,hy2⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y,mem_degreeLT.mpr (Mi.memV.mp hy1)⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hy2⟩,rfl⟩
      · intro x _
        dsimp only [Mi.E]
        rw [modByMonic_eq_mod _ hc]

lemma common_majorant (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    {c a b : K[X]} (hc : c.Monic) {v A : ℝ}
    (ha : A ≤ (D c).card)
    (hv : v ≤ A * Real.sqrt ((Fintype.card K:ℝ)^c.natDegree) *
      Real.sqrt ((Fintype.card K:ℝ)^
        (EuclideanDomain.gcd c (EuclideanDomain.gcd a b)).natDegree))
    (hn : 0 ≤ v) :
    v^2 ≤ ((D c).card:ℝ)^2 * (Fintype.card K:ℝ)^c.natDegree * ν (D c) b := by
  let g := EuclideanDomain.gcd c (EuclideanDomain.gcd a b)
  have hx : g ∣ c := EuclideanDomain.gcd_dvd_left _ _
  have hy : g ∣ b :=
    (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
  have h := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hb := pow_le_pow_left₀ hn h 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (weight_of_dvd D hD hc.ne_zero hx hy) (by positivity))

omit [Fintype K] [DecidableEq K] [Field K] in
lemma cauchy {α : Type} (S : Finset α) (f g : α → ℂ) :
    ‖∑ l ∈ S, f l * g l‖^2 ≤ (∑ l ∈ S, ‖f l‖^2) * ∑ l ∈ S, ‖g l‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [norm_mul] using
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun l => ‖f l‖) (fun l => ‖g l‖))

-- For a nonzero column l, average the common divisor over l, at fixed c.
lemma weil_row (ψ : K → ℂ) (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hw : ∀ c a b : K[X], c.Monic →
      ‖Ksum ψ c a b‖ ^ 2 ≤ ((D c).card:ℝ)^2 *
        (Fintype.card K:ℝ)^c.natDegree * ν (D c) b)
    {c : K[X]} (hc : c.Monic) (a : K[X]) (j : ℕ) (f : K[X] → ℂ) (hf : f 0 = 0) :
    ‖∑ l ∈ Mi.V K j, f l * Ksum ψ c a l‖ ^ 2 ≤
      ((D c).card:ℝ)^3 * (Fintype.card K:ℝ)^(c.natDegree+j) *
        ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  let V := (Mi.V K j).erase 0
  have hsub : V ⊆ Mi.V K j := Finset.erase_subset _ _
  have hf' : (∑ l ∈ V, ‖f l‖^2) ≤ ∑ l ∈ Mi.V K j, ‖f l‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hk : (∑ l ∈ V, ‖Ksum ψ c a l‖^2) ≤
      ((D c).card:ℝ)^3 * (Fintype.card K:ℝ)^(c.natDegree+j) := by
    refine (Finset.sum_le_sum (s := V) fun l _ => hw c a l hc).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (V_mass (T := D c) (fun g h => ((hD hc.ne_zero).mp h).1) j) (by positivity)).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)
  have he : (∑ l ∈ Mi.V K j, f l * Ksum ψ c a l) = ∑ l ∈ V, f l * Ksum ψ c a l := by
    symm
    refine Finset.sum_subset hsub fun l hl hl' => ?_
    have h : l = 0 := by
      by_contra h
      exact hl' (Finset.mem_erase.mpr ⟨h,hl⟩)
    rw [h,hf,zero_mul]
  rw [he,mul_comm _ (∑ l ∈ Mi.V K j, ‖f l‖^2)]
  exact (cauchy V f (Ksum ψ c a)).trans (mul_le_mul hf' hk
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma wpow {q C ε : ℝ} {d r i j : ℕ} (hq : 1 ≤ q)
    (hC : 0 < C) (hr : r ≤ d)
    (hsize : (d:ℝ)+i+j ≤ 2*r+ε*d) :
    (q^(d-r))^2 * (q^i * ((C*q^(ε/3*(d:ℝ)))^3 * q^(d+j))) ≤
      C^3 * Real.rpow q (2*(1+ε)*d) := by
  have hp : 0 < q := by linarith
  calc
    _ = C^3 * (q ^ (ε/3*(d:ℝ))) ^ 3 * q ^ ((d-r)*2 + i + (d+j)) := by
      rw [pow_add q ((d-r)*2+i) (d+j),pow_add q ((d-r)*2) i,pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast q ((d-r)*2+i+(d+j)),
        ← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hq
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr]
      push_cast
      linarith

lemma weil_block (ψ : K → ℂ) (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hw : ∀ c a b : K[X], c.Monic →
      ‖Ksum ψ c a b‖ ^ 2 ≤ ((D c).card:ℝ)^2 *
        (Fintype.card K:ℝ)^c.natDegree * ν (D c) b)
    {C ε : ℝ} (hC : 0 < C)
    (ht : ∀ x : K[X], x ≠ 0 →
      ((D x).card:ℝ) ≤ C * (Fintype.card K:ℝ)^(ε/3 * (x.natDegree:ℝ)))
    {d r i j : ℕ} {Q H : K[X]} (hQ : Q.Monic) (hqr : Q.natDegree = r)
    (hr : r ≤ d) (hsize : (d:ℝ)+i+j ≤ 2*r+ε*d) (f : K[X] → ℂ) (hf : f 0 = 0) :
    (∑ m ∈ (Mi.V K i).erase 0,
       ‖∑ l ∈ Mi.V K j, f l * ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c),
         Ksum ψ c (H*m) l‖^2) ≤
    C^3 * Real.rpow (Fintype.card K:ℝ) (2*(1+ε)*d) * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hqp := zero_lt_one.trans_le hq
  let S := (Mi.M K d).filter (fun c => Q ∣ c)
  let V := (Mi.V K i).erase 0
  let B (m c : K[X]) := ∑ l ∈ Mi.V K j, f l * Ksum ψ c (H*m) l
  let L := ∑ l ∈ Mi.V K j, ‖f l‖^2
  let Z := ((C * q^(ε/3*(d:ℝ)))^3 * q^(d+j))
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have he (m : K[X]) :
      (∑ l ∈ Mi.V K j, f l * ∑ c ∈ S, Ksum ψ c (H*m) l) = ∑ c ∈ S, B m c := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hS : (S.card:ℝ) ≤ q^(d-r) := by
    have hm := (Finset.card_le_card (M_div (j := d) hQ)).trans Finset.card_image_le
    rw [hqr,Mi.cardM] at hm
    dsimp only [q]
    exact_mod_cast hm
  have hV : (V.card:ℝ) ≤ q^i := by
    have h := Finset.card_le_card (Finset.erase_subset (0:K[X]) (Mi.V K i))
    rw [Mi.cardV] at h
    dsimp only [q]
    exact_mod_cast h
  have hB (c : K[X]) (hc : c ∈ S) :
      (∑ m ∈ V, ‖B m c‖ ^ 2) ≤ q^i * (Z * L) := by
    obtain ⟨hcm,eh⟩ := Mi.miff.mp (mem_filter.mp hc).1
    have hrow (m : K[X]) : ‖B m c‖^2 ≤ Z * L := by
      have h := weil_row ψ D hD hw hcm (H*m) j f hf
      have ht' := ht c hcm.ne_zero
      rw [eh] at h ht'
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 3) (by positivity)) hL)
    refine (Finset.sum_le_sum (fun m (_ : m ∈ V) => hrow m)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hV (mul_nonneg hZ hL)
  calc
    _ = ∑ m ∈ V, ‖∑ c ∈ S, B m c‖^2 := Finset.sum_congr rfl (fun m _ => by rw [he])
    _ ≤ _ := by
      refine (finite_triangle V S B _ hB).trans ?_
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2)
        (mul_nonneg (pow_nonneg hqp.le _) (mul_nonneg hZ hL))).trans ?_
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (q ^ i) Z]
      exact mul_le_mul_of_nonneg_right (wpow hq hC hr hsize) hL

section
variable {α β : Type}
omit [Field K] [Fintype K] [DecidableEq K] in
lemma energy_split [Zero β] [DecidableEq β] (S : Finset α) (T : Finset β)
    (A : α → β → ℂ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₀ : ∀ a : β → ℂ, (∀ t ∈ T.erase 0, a t = 0) →
      (∑ x ∈ S, ‖∑ t ∈ T, a t * A x t‖^2) ≤ u * ∑ t ∈ T, ‖a t‖^2)
    (h₁ : ∀ b : β → ℂ, b 0 = 0 →
      (∑ x ∈ S, ‖∑ t ∈ T, b t * A x t‖^2) ≤ v * ∑ t ∈ T, ‖b t‖^2)
    (f : β → ℂ) :
    (∑ x ∈ S, ‖∑ t ∈ T, f t * A x t‖^2) ≤
      2 * (u+v) * ∑ t ∈ T, ‖f t‖^2 := by
  let a (t : β) := if t=0 then f t else 0
  let b (t : β) := if t=0 then 0 else f t
  have ha := h₀ a (fun t ht => ite_eq_right (mem_erase.mp ht).1)
  have hb := h₁ b (ite_eq_left rfl)
  have hE : (∑ t ∈ T, ‖a t‖^2) ≤ ∑ t ∈ T, ‖f t‖^2 := by
    refine sum_le_sum fun t _ => ?_
    by_cases h : t=0 <;> simp [h,a]
  have hF : (∑ t ∈ T, ‖b t‖^2) ≤ ∑ t ∈ T, ‖f t‖^2 := by
    refine sum_le_sum fun t _ => ?_
    by_cases h : t=0 <;> simp [h,b]
  have hrow (x : α) : ‖∑ t ∈ T, f t * A x t‖^2 ≤
      2 * (‖∑ t ∈ T, a t * A x t‖^2 + ‖∑ t ∈ T, b t * A x t‖^2) := by
    have hsum : (∑ t ∈ T, f t * A x t) = (∑ t ∈ T, a t * A x t) +
        ∑ t ∈ T, b t * A x t := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun t _ => by by_cases h : t = 0 <;> simp [a,b,h]
    rw [hsum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖∑ t ∈ T, a t * A x t‖ - ‖∑ t ∈ T, b t * A x t‖)]
  refine (sum_le_sum (fun x (_ : x ∈ S) => hrow x)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left hE hu))
    (hb.trans (mul_le_mul_of_nonneg_left hF hv))) (by norm_num)
end

-- A single reduced problem keeps only the range not covered by either estimate.
def Filtered (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (ψ : K → ℂ) (ε C : ℝ) (test : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
    ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      test r i j d →
    ∀ f : K[X] → ℂ, f 0 = 0 →
      (∑ m ∈ (Mi.V K i).erase 0, ‖∑ l ∈ Mi.V K j, f l *
        ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l‖^2) ≤
        C * Real.rpow (Fintype.card K : ℝ) (2*(1+ε)*d) * (∑ l ∈ Mi.V K j, ‖f l‖^2)

def deep (ε : ℝ) (r i j d : ℕ) : Prop :=
  ε * d < ((d-r:ℕ):ℝ) ∧ 2*(r:ℝ) + ε*d < (d:ℝ)+i+j

def small (ε : ℝ) (r i j d : ℕ) : Prop :=
  (d:ℝ)+i+j ≤ 2*(r:ℝ) + ε*d

lemma merge_filtered {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {ε B W : ℝ} (hB : 0 < B) (hW : 0 < W)
    (hb : Filtered K ψ ε B (deep ε)) (hw : Filtered K ψ ε W (small ε)) :
    Filtered K ψ ε (1+B+W) (fun _ _ _ _ => True) := by
  intro Q H r i j d hQ he hH hcop h1 hi hj hr hd _ f hf
  let Y := Real.rpow (Fintype.card K:ℝ) (2*(1+ε)*d)
  let T := ∑ l ∈ Mi.V K j, ‖f l‖^2
  have hY : 0 ≤ Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have up (C : ℝ) (hc : C ≤ 1+B+W) :
      C*Y*T ≤ (1+B+W)*Y*T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hY) hT
  by_cases h : ((d-r:ℕ):ℝ) ≤ ε*d
  · refine (thin_block ha hn ht hQ he hcop hi hj hr h f).trans ?_
    simpa only [one_mul] using up 1 (by linarith)
  by_cases hs : small ε r i j d
  · exact (hw Q H r i j d hQ he hH hcop h1 hi hj hr hd hs f hf).trans (up W (by linarith))
  · exact (hb Q H r i j d hQ he hH hcop h1 hi hj hr hd
      ⟨not_le.mp h,not_le.mp hs⟩ f hf).trans (up B (by linarith))

-- The zero-column bound and either filtered bound have independent constants.
lemma after_split {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    {ε B W Z : ℝ} (hB : 0 < B) (hW : 0 < W) (hZ : 0 < Z)
    (hb : Filtered K ψ ε B (deep ε)) (hw : Filtered K ψ ε W (small ε))
    (hz : ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : K[X] → ℂ, (∀ l ∈ (Mi.V K j).erase 0, f l = 0) →
      (∑ m ∈ (Mi.V K i).erase 0, ‖∑ l ∈ Mi.V K j, f l *
        ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l‖^2) ≤
        Z * Real.rpow (Fintype.card K : ℝ) (2*(1+ε)*d) * (∑ l ∈ Mi.V K j, ‖f l‖^2)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : K[X] → ℂ,
      (∑ m ∈ (Mi.V K i).erase 0, ‖∑ l ∈ Mi.V K j, f l *
        ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l‖^2) ≤
        C * Real.rpow (Fintype.card K : ℝ) (2*(1+ε)*d) * (∑ l ∈ Mi.V K j, ‖f l‖^2) := by
  refine ⟨2*(Z+(1+B+W)),by positivity,?_⟩
  intro Q H r i j d hQ he hH hcop h1 hi hj hr hd f
  have h₀ := hz Q H r i j d hQ he hH hcop h1 hi hj hr hd
  have h₁ := merge_filtered ha hn ht hB hW hb hw Q H r i j d hQ he hH hcop h1 hi hj hr hd trivial
  let Y := Real.rpow (Fintype.card K:ℝ) (2*(1+ε)*d)
  have hY : 0 ≤ Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [mul_assoc 2,add_mul Z]
  exact energy_split ((Mi.V K i).erase 0) (Mi.V K j)
    (fun m l => ∑ c ∈ (Mi.M K d).filter (fun c => Q ∣ c), Ksum ψ c (H*m) l)
    (mul_nonneg hZ.le hY) (mul_nonneg (by positivity : (0:ℝ) ≤ 1+B+W) hY) h₀ h₁ f

end
noncomputable section
open Polynomial Finset OddTwin.Char3Prop26Closure OddTwin.Char3ReflectionEngine
open scoped Classical
variable {K : Type} [Field K] [Fintype K]


set_option maxHeartbeats 1600000 in
lemma small_complete {ψ : K → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (hne : ∃ x, ψ x ≠ 1) (ho : Odd (Fintype.card K))
    {ε : ℝ} (hε : 0 < ε) : ∃ W : ℝ, 0 < W ∧ Filtered K ψ ε W (small ε) := by
  let χ : AddChar K ℂ := ⟨ψ,G018Dsw.add_zero ψ ha hn,ha⟩
  have hχ : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := hne
    exact fun h => hx (show χ x = 1 by rw [h, one_apply])
  let D : K[X] → Finset K[X] := monicDivisors
  have hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A) :=
    by intro x A h; exact mem_monicDivisors_iff h
  have hw (c a b : K[X]) (hc : c.Monic) :
      ‖Ksum ψ c a b‖ ^ 2 ≤ ((D c).card:ℝ)^2 *
        (Fintype.card K:ℝ)^c.natDegree * ν (D c) b := by
    have eq : Ksum ψ c a b = polyKloostermanSum χ c a b :=
      inverse_reindex χ c a b hc (polyModInv c) (fun {x y} h e =>
        dvd_sub_polyModInv_of_mul_sub_one h e)
    rw [eq]
    have hh := FruitG1Affine.CompositeWeil.bound ho hc hχ a b
    have hn' : (2:ℝ) ^ (OddTwin.AsymmetricRough.factorSet c).card ≤ ((D c).card:ℝ) := by
      dsimp only [D]
      exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hc.ne_zero
    exact common_majorant D hD (a := a) (b := b) hc hn' hh (norm_nonneg _)
  obtain ⟨C,hC,hτ⟩ := card_monicDivisors_le_rpow (F := K)
    (show (0:ℝ) < ε/3 by positivity)
  refine ⟨C^3, by positivity, ?_⟩
  intro Q H r i j d hQ he _ _ _ _ _ hr _ hsize f hf
  exact weil_block ψ D hD hw hC hτ hQ he hr hsize f hf

def Remaining : Prop := (by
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
    ε*d < ((d-r:ℕ):ℝ) → 2*(r:ℝ)+ε*d < (d:ℝ)+i+j →
    ∀ f : Polynomial K → ℂ, f 0 = 0 →
      (∑ m ∈ (V i).erase 0, ‖∑ l ∈ V j, f l * ∑ c ∈ (M d).filter (fun c => Q ∣ c), Kl c (H*m) l‖^2) ≤
        C * Real.rpow (q : ℝ) (2*(1+ε)*d) * (∑ l ∈ V j, ‖f l‖^2))

theorem original_iff :
    (by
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
    ∀ f : Polynomial K → ℂ,
      (∑ m ∈ (V i).erase 0, ‖∑ l ∈ V j, f l * ∑ c ∈ (M d).filter (fun c => Q ∣ c), Kl c (H*m) l‖^2) ≤
        C * Real.rpow (q : ℝ) (2*(1+ε)*d) * (∑ l ∈ V j, ‖f l‖^2)) ↔ Remaining := by
  classical
  constructor
  · intro g K _ _ q V M ψ ha hn ht E Kl ho ε hε
    obtain ⟨C,hC,h⟩ := g K ψ ha hn ht ho ε hε
    refine ⟨C,hC,?_⟩
    intro Q H r i j d hQ hr hH hc h1 hi hj hrd hs _ _ f _
    exact h Q H r i j d hQ hr hH hc h1 hi hj hrd hs f
  · intro g K _ _ q V M ψ ha hn ht E Kl ho ε hε
    obtain ⟨Z,hZ,hz⟩ := Conjectures.Goldbach.DswCuspShortRamanujanZeroColumn K ψ ha hn ht ho ε hε
    obtain ⟨W,hW,hw⟩ := small_complete ha hn ht ho hε
    obtain ⟨B,hB,h⟩ := g K ψ ha hn ht ho ε hε
    have hb : Filtered K ψ ε B (deep ε) := by
      intro Q H r i j d hQ hr hH hc h1 hi hj hrd hs hg f hf
      exact h Q H r i j d hQ hr hH hc h1 hi hj hrd hs hg.1 hg.2 f hf
    exact after_split ha hn ht hB hW hZ hb hw hz

end
end G018Dsw

#print axioms G018Dsw.original_iff
