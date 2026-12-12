import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorUpper
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorConstants
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeHarmonicBlock

open Finset Filter
open scoped BigOperators Topology

namespace Conjectures.Goldbach.HeathBrownArtin

noncomputable def massPrimes (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter (fun q : ℕ => q.Prime ∧ (X : ℝ) ^ hbAlpha < (q : ℝ))

theorem mem_massPrimes {X p : ℕ} :
    p ∈ massPrimes X ↔ (2 ≤ p ∧ p ≤ X) ∧ p.Prime ∧ (X : ℝ) ^ hbAlpha < (p : ℝ) := by
  classical
  rw [massPrimes, mem_filter, mem_Icc]

noncomputable def massPrimePairs (X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (massPrimes X ×ˢ massPrimes X).filter
    (fun t => (t.1 : ℝ) * (t.2 : ℝ) < (X : ℝ) ^ (3 / 4 : ℝ))

noncomputable def massPairSum (X : ℕ) : ℝ :=
  ∑ t ∈ massPrimePairs X, (1 : ℝ) / ((t.1 : ℝ) * (t.2 : ℝ))

noncomputable def cappedMassTriples (X : ℕ) (R : ℝ) : Finset FactorTriple := by
  classical
  exact (orderedFactorTriples hbAlpha X).filter (fun t => (tripleProduct t : ℝ) ≤ R)

theorem mem_cappedMassTriples {X : ℕ} {R : ℝ} {t : FactorTriple} :
    t ∈ cappedMassTriples X R ↔ t.1 ∈ massPrimes X ∧ t.2.1 ∈ massPrimes X ∧
      t.2.2 ∈ massPrimes X ∧ tripleShift t ≤ X ∧ (tripleProduct t : ℝ) ≤ R := by
  classical
  simp only [cappedMassTriples, orderedFactorTriples, massPrimes, mem_filter, mem_product, and_assoc]

theorem fourth_power_lt_of_mem_massPrimes {X p : ℕ} (hX : 1 < X) (hp : p ∈ massPrimes X) :
    (X : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num [hbAlpha])).trans_lt
    (mem_massPrimes.mp hp).2.2

private theorem capped_pair_mem {X : ℕ} {R : ℝ} {t : FactorTriple} (hX : 1 < X)
    (ht : t ∈ cappedMassTriples X R) : (t.1, t.2.1) ∈ massPrimePairs X := by
  classical
  obtain ⟨ha, hb, hc, hShift, _⟩ := mem_cappedMassTriples.mp ht
  have haP := (mem_massPrimes.mp ha).2.1
  have hbP := (mem_massPrimes.mp hb).2.1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hpos : 0 < (t.1 : ℝ) * (t.2.1 : ℝ) := mul_pos (by exact_mod_cast haP.pos) (by exact_mod_cast hbP.pos)
  have hcap : tripleProduct t ≤ X := by
    unfold tripleShift at hShift
    omega
  have hmul : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ≤ X := by
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast hcap
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩
  change (t.1 : ℝ) * (t.2.1 : ℝ) < (X : ℝ) ^ (3 / 4 : ℝ)
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hXpos, Real.rpow_one]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hXpos _)).mpr
    ((mul_lt_mul_of_pos_left (fourth_power_lt_of_mem_massPrimes hX hc) hpos).trans_le hmul)

theorem eventually_mass_theta_le :
    ∀ᶠ y : ℝ in atTop, Chebyshev.theta y ≤ (101 / 100 : ℝ) * y := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 101 / 100))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  exact (div_le_iff₀ hy0).mp hy.le

/-- A logarithm on the third coordinate is summed using the prime number theorem
at the actual end of its fibre. Both the triple and its first two primes are ordered. -/
theorem cappedMassTriples_log_bound {X : ℕ} {R T₀ : ℝ} (hX : 1 < X) (hR : 0 ≤ R)
    (hcut : T₀ ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    (hTheta : ∀ y : ℝ, T₀ ≤ y → Chebyshev.theta y ≤ (101 / 100 : ℝ) * y) :
    (∑ t ∈ cappedMassTriples X R, Real.log (t.2.2 : ℝ)) ≤
      ((101 / 100 : ℝ) * R) * massPairSum X := by
  classical
  let S := cappedMassTriples X R
  let P := massPrimePairs X
  let f : FactorTriple → ℕ × ℕ := fun t => (t.1,t.2.1)
  have hMaps : ∀ t ∈ S, f t ∈ P := fun t ht => capped_pair_mem hX ht
  rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun t : FactorTriple => Real.log (t.2.2 : ℝ))]
  unfold massPairSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  let F := S.filter (fun t => f t = z)
  let y : ℝ := R / ((z.1 : ℝ) * (z.2 : ℝ))
  have hpos : 0 < (z.1 : ℝ) * (z.2 : ℝ) := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mul_pos (by exact_mod_cast (mem_massPrimes.mp ha).2.1.pos)
      (by exact_mod_cast (mem_massPrimes.mp hb).2.1.pos)
  have hF (t : FactorTriple) (ht : t ∈ F) : t.2.2 ∈ massPrimes X ∧ (t.2.2 : ℝ) ≤ y := by
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    obtain ⟨_, _, hq, _, hCap⟩ := mem_cappedMassTriples.mp ht
    have h₁ : t.1 = z.1 := congrArg Prod.fst hz
    have h₂ : t.2.1 = z.2 := congrArg Prod.snd hz
    refine ⟨hq, (le_div_iff₀ hpos).mpr ?_⟩
    calc
      (t.2.2 : ℝ) * ((z.1 : ℝ) * (z.2 : ℝ)) = (tripleProduct t : ℝ) := by
        rw [tripleProduct, h₁, h₂, Nat.cast_mul, Nat.cast_mul]
        ring
      _ ≤ R := hCap
  change (∑ t ∈ F, Real.log (t.2.2 : ℝ)) ≤
    ((101 / 100 : ℝ) * R) * (1 / ((z.1 : ℝ) * (z.2 : ℝ)))
  by_cases hNonempty : F.Nonempty
  · obtain ⟨t,ht⟩ := hNonempty
    have hθcut : T₀ ≤ y :=
      (hcut.trans (fourth_power_lt_of_mem_massPrimes hX (hF t ht).1).le).trans (hF t ht).2
    have hi : Set.InjOn (fun t : FactorTriple => t.2.2) (F : Set FactorTriple) := by
      intro a ha b hb he
      have h := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      have h₁ : a.1 = b.1 := congrArg (fun z : ℕ × ℕ => z.1) h
      have h₂ : a.2.1 = b.2.1 := congrArg (fun z : ℕ × ℕ => z.2) h
      exact Prod.ext h₁ (Prod.ext h₂ he)
    have hSub : F.image (fun t => t.2.2) ⊆ (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
      intro q hq
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      obtain ⟨htq,hT⟩ := hF t ht
      have hp := (mem_massPrimes.mp htq).2.1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hT⟩,hp⟩
    calc
      (∑ t ∈ F, Real.log (t.2.2 : ℝ)) =
          ∑ q ∈ F.image (fun t : FactorTriple => (t.2.2 : ℕ)), Real.log (q : ℝ) := by
        rw [sum_image hi]
      _ ≤ Chebyshev.theta y :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => Real.log_natCast_nonneg q)
      _ ≤ (101 / 100 : ℝ) * y := hTheta y hθcut
      _ = _ := by dsimp [y]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) hR) (div_nonneg zero_le_one hpos.le)

private def rotateMassTriple : FactorTriple ≃ FactorTriple where
  toFun := fun t => (t.2.1, t.2.2, t.1)
  invFun := fun t => (t.2.2, t.1, t.2.1)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

theorem sum_log_product_cappedMassTriples (X : ℕ) (R : ℝ) :
    (∑ t ∈ cappedMassTriples X R, Real.log (tripleProduct t : ℝ)) =
      3 * ∑ t ∈ cappedMassTriples X R, Real.log (t.2.2 : ℝ) := by
  classical
  let S := cappedMassTriples X R
  have hMem (t : FactorTriple) : t ∈ S ↔ rotateMassTriple t ∈ S := by
    simp only [S, mem_cappedMassTriples, rotateMassTriple, Equiv.coe_fn_mk, tripleShift, tripleProduct,
      mul_comm, mul_left_comm, mul_assoc]
    tauto
  have hFirst : (∑ t ∈ S, Real.log (t.1 : ℝ)) =
      ∑ t ∈ S, Real.log (t.2.2 : ℝ) := Finset.sum_equiv rotateMassTriple hMem (fun _ _ => rfl)
  have hSecond : (∑ t ∈ S, Real.log (t.2.1 : ℝ)) =
      ∑ t ∈ S, Real.log (t.1 : ℝ) := Finset.sum_equiv rotateMassTriple hMem (fun _ _ => rfl)
  change (∑ t ∈ S, Real.log (tripleProduct t : ℝ)) = _
  calc
    _ = ∑ t ∈ S, (Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ)) := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨ha,hb,hc,_,_⟩ := mem_cappedMassTriples.mp ht
      have ha0 : (t.1 : ℝ) ≠ 0 := by exact_mod_cast (mem_massPrimes.mp ha).2.1.ne_zero
      have hb0 : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast (mem_massPrimes.mp hb).2.1.ne_zero
      have hc0 : (t.2.2 : ℝ) ≠ 0 := by exact_mod_cast (mem_massPrimes.mp hc).2.1.ne_zero
      simp only [tripleProduct, Nat.cast_mul]
      rw [Real.log_mul ha0 (mul_ne_zero hb0 hc0), Real.log_mul hb0 hc0]
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, hSecond, hFirst]; ring

theorem cappedMassTriples_eq_full (X : ℕ) :
    cappedMassTriples X ((X : ℝ) / 4) = orderedFactorTriples hbAlpha X := by
  classical
  apply filter_eq_self.mpr
  intro t ht
  have ht' : 4 * tripleProduct t ≤ X := by
    have hs := (mem_filter.mp ht).2
    unfold tripleShift at hs
    omega
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  rw [mul_comm]
  exact_mod_cast ht'

end Conjectures.Goldbach.HeathBrownArtin

open Filter Finset
open scoped BigOperators Topology

namespace Conjectures.Goldbach.HeathBrownArtin

private noncomputable def massGridExponent (i : ℕ) : ℝ := (8 + (i : ℝ)) / 32

private noncomputable def massLogBlock (X i : ℕ) : Finset ℕ :=
  ChenP3.primeBlock (X : ℝ) (massGridExponent i) (massGridExponent (i + 1))

private noncomputable def massPrimeBin (X p : ℕ) : ℕ :=
  ⌊32 * (Real.log (p : ℝ) / Real.log (X : ℝ)) - 8⌋₊

private def massGridPairs : Finset (ℕ × ℕ) :=
  (range 8 ×ˢ range 8).filter (fun t => t.1 + t.2 < 8)

private def massBinWeight (i : ℕ) : ℕ := 1000 / (8 + i) + 1

private theorem massGridPair_weight_bound :
    (∑ t ∈ massGridPairs, massBinWeight t.1 * massBinWeight t.2) ≤ 370000 := by decide

private theorem massPrimeBin_mem {X p : ℕ} (hX : 1 < X) (hp : p.Prime)
    (hlo : (X : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ))
    (hhi : (p : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ)) :
    massPrimeBin X p < 8 ∧ p ∈ massLogBlock X (massPrimeBin X p) := by
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let ℓ : ℝ := Real.log (X : ℝ)
  have hℓ : 0 < ℓ := Real.log_pos hX1
  let u : ℝ := Real.log (p : ℝ) / ℓ
  have hu₁ : (1 / 4 : ℝ) < u := by
    refine (lt_div_iff₀ hℓ).mpr ?_
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hXpos _) hlo
    rw [Real.log_rpow hXpos] at h
    exact h
  have hu₂ : u < (1 / 2 : ℝ) := by
    refine (div_lt_iff₀ hℓ).mpr ?_
    have h := Real.log_lt_log hp0 hhi
    rw [Real.log_rpow hXpos] at h
    exact h
  let v := 32 * u - 8
  let i := massPrimeBin X p
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv8 : v < 8 := by dsimp [v]; linarith
  have hi₁ : (i : ℝ) ≤ v := Nat.floor_le hv0
  have hi₂ : v < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi8 : i < 8 := by exact_mod_cast hi₁.trans_lt hv8
  have hLow : massGridExponent i ≤ u := by
    unfold massGridExponent
    dsimp [v] at hi₁
    linarith
  have hHigh : u < massGridExponent (i + 1) := by
    unfold massGridExponent
    push_cast
    dsimp [v] at hi₂
    linarith
  refine ⟨hi8, ChenP3.mem_primeBlock.mpr ⟨hp, ?_, ?_⟩⟩
  · refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hXpos _) hp0).mp ?_
    rw [Real.log_rpow hXpos]
    exact (le_div_iff₀ hℓ).mp hLow
  · refine (Real.log_lt_log_iff hp0 (Real.rpow_pos_of_pos hXpos _)).mp ?_
    rw [Real.log_rpow hXpos]
    exact (div_lt_iff₀ hℓ).mp hHigh

private theorem smaller_than_half_power {x p q : ℝ} (hx : 0 < x)
    (hq : x ^ (1 / 4 : ℝ) < q) (hpq : p * q < x ^ (3 / 4 : ℝ)) :
    p < x ^ (1 / 2 : ℝ) := by
  by_contra! h
  have hmul := mul_le_mul h hq.le (Real.rpow_nonneg hx.le _) ((Real.rpow_nonneg hx.le _).trans h)
  rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at hmul
  exact hpq.not_ge hmul

private theorem mass_pair_bin_cover {X : ℕ} (hX : 1 < X) {z : ℕ × ℕ} (h : z ∈ massPrimePairs X) :
    let i := massPrimeBin X z.1
    let j := massPrimeBin X z.2
    (i,j) ∈ massGridPairs ∧ z.1 ∈ massLogBlock X i ∧ z.2 ∈ massLogBlock X j := by
  classical
  obtain ⟨hz,hprod⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hpL := fourth_power_lt_of_mem_massPrimes hX hp
  have hqL := fourth_power_lt_of_mem_massPrimes hX hq
  obtain ⟨hi,hpB⟩ := massPrimeBin_mem hX (mem_massPrimes.mp hp).2.1 hpL
    (smaller_than_half_power hX0 hqL hprod)
  obtain ⟨hj,hqB⟩ := massPrimeBin_mem hX (mem_massPrimes.mp hq).2.1 hqL
    (smaller_than_half_power hX0 hpL (by simpa only [mul_comm] using hprod))
  let i := massPrimeBin X z.1
  let j := massPrimeBin X z.2
  have hpow := mul_le_mul (ChenP3.mem_primeBlock.mp hpB).2.1 (ChenP3.mem_primeBlock.mp hqB).2.1
    (Real.rpow_nonneg hX0.le _) (Nat.cast_nonneg _)
  rw [← Real.rpow_add hX0] at hpow
  have hsum : massGridExponent i + massGridExponent j < (3 / 4 : ℝ) :=
    (Real.rpow_lt_rpow_left_iff hX1).mp (hpow.trans_lt hprod)
  have hijR : (i : ℝ) + (j : ℝ) < 8 := by unfold massGridExponent at hsum; linarith
  have hij : i + j < 8 := by exact_mod_cast hijR
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hij⟩,hpB,hqB⟩

private theorem eventually_massLogBlock_bound :
    ∀ᶠ X : ℕ in atTop, ∀ i ∈ range 8,
      (∑ p ∈ massLogBlock X i, 1 / (p : ℝ)) ≤ (massBinWeight i : ℝ) / 1000 := by
  apply (Filter.eventually_all_finset (range 8)).mpr
  intro i _
  have ha : 0 < massGridExponent i := by unfold massGridExponent; positivity
  have hab : massGridExponent i ≤ massGridExponent (i + 1) := by
    unfold massGridExponent
    push_cast
    linarith
  have hlimit := (ChenP3.primeBlock_tendsto ha hab).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpos : 0 < (8 : ℝ) + (i : ℝ) := by positivity
  have hnat := Nat.lt_mul_div_succ 1000 (b := 8 + i) (by omega)
  have hR : (1000 : ℝ) < (8 + (i : ℝ)) * (massBinWeight i : ℝ) := by
    unfold massBinWeight
    exact_mod_cast hnat
  have hratio : massGridExponent (i + 1) / massGridExponent i - 1 = 1 / (8 + (i : ℝ)) := by
    unfold massGridExponent
    push_cast
    field_simp [hpos.ne']
    ring
  have hlt : Real.log (massGridExponent (i + 1) / massGridExponent i) <
      (massBinWeight i : ℝ) / 1000 := calc
    _ ≤ massGridExponent (i + 1) / massGridExponent i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
    _ = 1 / (8 + (i : ℝ)) := hratio
    _ < _ := (div_lt_div_iff₀ hpos (by norm_num)).mpr (by simpa only [one_mul, mul_comm] using hR)
  exact (hlimit.eventually (gt_mem_nhds hlt)).mono (fun X hX => hX.le)

theorem eventually_massPairSum_le :
    ∀ᶠ X : ℕ in atTop, massPairSum X ≤ (37 / 100 : ℝ) := by
  classical
  filter_upwards [eventually_massLogBlock_bound, eventually_gt_atTop (1 : ℕ)] with X hBlock hX
  let f : ℕ × ℕ → ℕ × ℕ := fun z => (massPrimeBin X z.1, massPrimeBin X z.2)
  let w : ℕ × ℕ → ℝ := fun z => 1 / ((z.1 : ℝ) * (z.2 : ℝ))
  have hw (z : ℕ × ℕ) : 0 ≤ w z := by dsimp [w]; positivity
  have hM : ∀ z ∈ massPrimePairs X, f z ∈ massGridPairs :=
    fun z hz => (mass_pair_bin_cover hX hz).1
  have hOne (ij : ℕ × ℕ) (hij : ij ∈ massGridPairs) :
      (∑ z ∈ (massPrimePairs X).filter (fun z => f z = ij), w z) ≤
        (((massBinWeight ij.1 * massBinWeight ij.2 : ℕ)) : ℝ) / 1000000 := by
    have hSub : (massPrimePairs X).filter (fun z => f z = ij) ⊆
        massLogBlock X ij.1 ×ˢ massLogBlock X ij.2 := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨_,ha,hb⟩ := mass_pair_bin_cover hX hz
      have h₁ : massPrimeBin X z.1 = ij.1 := congrArg Prod.fst hz'
      have h₂ : massPrimeBin X z.2 = ij.2 := congrArg Prod.snd hz'
      exact mem_product.mpr ⟨h₁ ▸ ha,h₂ ▸ hb⟩
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
    calc
      _ ≤ ∑ z ∈ massLogBlock X ij.1 ×ˢ massLogBlock X ij.2, w z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => hw z)
      _ = (∑ p ∈ massLogBlock X ij.1, 1 / (p : ℝ)) *
            (∑ q ∈ massLogBlock X ij.2, 1 / (q : ℝ)) := by
        simp only [w, sum_product, ← one_div_mul_one_div, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ((massBinWeight ij.1 : ℝ) / 1000) * ((massBinWeight ij.2 : ℝ) / 1000) :=
        mul_le_mul (hBlock _ hi) (hBlock _ hj) (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  unfold massPairSum
  change (∑ z ∈ massPrimePairs X, w z) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hM w]
  refine (sum_le_sum hOne).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mpr
  have h : ((∑ t ∈ massGridPairs, massBinWeight t.1 * massBinWeight t.2 : ℕ) : ℝ) ≤ 370000 := by
    exact_mod_cast massGridPair_weight_bound
  linarith only [h]

end Conjectures.Goldbach.HeathBrownArtin

open Finset Filter
open scoped BigOperators Topology

namespace Conjectures.Goldbach.HeathBrownArtin

/-- An eventual upper bound for the full ordered prime triple pool at the
Heath–Brown cutoff. -/
theorem orderedFactorTriples_hbAlpha_card_le_29 :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((orderedFactorTriples hbAlpha X).card : ℝ) ≤
        (29 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
  classical
  obtain ⟨T₀, hTheta⟩ := Filter.eventually_atTop.mp eventually_mass_theta_le
  have hCut : ∀ᶠ X : ℕ in atTop, T₀ ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop T₀
  have hGrow : ∀ᶠ X : ℕ in atTop, (400 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 400
  have hGoal : ∀ᶠ X : ℕ in atTop,
      ((orderedFactorTriples hbAlpha X).card : ℝ) ≤
        (29 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
    filter_upwards [eventually_massPairSum_le, hCut, hGrow, eventually_ge_atTop (3 : ℕ)]
      with X hPair hCutX hGrowX hX
    have hX1 : 1 < X := by omega
    have hX' : (1 : ℝ) < X := by exact_mod_cast hX1
    have hx0 : (0 : ℝ) < X := by linarith
    let ℓ : ℝ := Real.log (X : ℝ)
    have hℓ : 0 < ℓ := Real.log_pos hX'
    let R : ℝ := (X : ℝ) ^ (99 / 100 : ℝ)
    have hR : 0 ≤ R := Real.rpow_nonneg hx0.le _
    let T := orderedFactorTriples hbAlpha X
    let S := cappedMassTriples X R
    let L := T \ S
    have hS : S ⊆ T := Finset.filter_subset _ _
    have hSplit : (L.card : ℝ) + (S.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hS
    have hWSmall :
        (∑ t ∈ S, Real.log (t.2.2 : ℝ)) ≤ ((101 / 100 : ℝ) * R) * (37 / 100 : ℝ) :=
      (cappedMassTriples_log_bound hX1 hR hCutX hTheta).trans
        (mul_le_mul_of_nonneg_left hPair (by positivity))
    have hLowerSmall : (S.card : ℝ) * ((1 / 4 : ℝ) * ℓ) ≤ ∑ t ∈ S, Real.log (t.2.2 : ℝ) := by
      calc
        _ = ∑ _t ∈ S, (1 / 4 : ℝ) * ℓ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hq := (mem_cappedMassTriples.mp ht).2.2.1
          have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
            (fourth_power_lt_of_mem_massPrimes hX1 hq)
          rw [Real.log_rpow hx0] at hlog
          exact hlog.le
    have hSmall : (S.card : ℝ) * ℓ ≤ 2 * R := by
      nlinarith only [hWSmall, hLowerSmall, hR]
    have hW :
        (∑ t ∈ T, Real.log (t.2.2 : ℝ)) ≤
          ((101 / 100 : ℝ) * ((X : ℝ) / 4)) * (37 / 100 : ℝ) := by
      have H := cappedMassTriples_log_bound (X := X) (R := (X : ℝ) / 4) hX1
        (by positivity) hCutX hTheta
      rw [cappedMassTriples_eq_full] at H
      exact H.trans (mul_le_mul_of_nonneg_left hPair (by positivity))
    have hWeightT :
        (∑ t ∈ T, Real.log (tripleProduct t : ℝ)) = 3 * ∑ t ∈ T, Real.log (t.2.2 : ℝ) := by
      simpa only [cappedMassTriples_eq_full] using
        sum_log_product_cappedMassTriples X ((X : ℝ) / 4)
    have hLowerBig :
        (L.card : ℝ) * ((99 / 100 : ℝ) * ℓ) ≤ ∑ t ∈ T, Real.log (tripleProduct t : ℝ) := by
      calc
        _ = ∑ _t ∈ L, (99 / 100 : ℝ) * ℓ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ L, Real.log (tripleProduct t : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
          have htgt : R < (tripleProduct t : ℝ) := lt_of_not_ge fun h =>
            htS (mem_filter.mpr ⟨htT,h⟩)
          have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hx0 (99 / 100 : ℝ)) htgt
          change Real.log ((X : ℝ) ^ (99 / 100 : ℝ)) < Real.log (tripleProduct t : ℝ) at hlog
          rw [Real.log_rpow hx0] at hlog
          exact hlog.le
        _ ≤ _ := by
          exact Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun t _ _ => Real.log_natCast_nonneg (tripleProduct t))
    have hBig : (L.card : ℝ) * ℓ ≤ (57 / 200 : ℝ) * (X : ℝ) := by
      rw [hWeightT] at hLowerBig
      nlinarith only [hW, hLowerBig, hx0]
    have hRsmall : 2 * R ≤ (X : ℝ) / 200 := by
      have hs := mul_le_mul_of_nonneg_left hGrowX hR
      have he : R * (X : ℝ) ^ (1 / 100 : ℝ) = (X : ℝ) := by
        dsimp only [R]
        rw [← Real.rpow_add hx0, show (99 / 100 : ℝ) + 1 / 100 = 1 by norm_num, Real.rpow_one]
      rw [he] at hs
      linarith
    apply (le_div_iff₀ hℓ).mpr
    change (T.card : ℝ) * ℓ ≤ (29 / 100 : ℝ) * (X : ℝ)
    rw [← hSplit, add_mul]
    linarith only [hSmall, hBig, hRsmall]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hGoal
  exact ⟨max 3 N, le_max_left _ _, fun X hX => hN X ((le_max_right _ _).trans hX)⟩

end Conjectures.Goldbach.HeathBrownArtin
