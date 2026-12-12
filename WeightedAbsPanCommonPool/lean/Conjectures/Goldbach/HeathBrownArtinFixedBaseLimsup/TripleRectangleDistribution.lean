import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorEstimates

import Conjectures.Goldbach.KcOmegaNestedSieveBound.RectangleDistribution

open Filter Finset
open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

private noncomputable def roughFactorPairs (α : ℝ) (X M : ℕ) : Finset (ℕ × ℕ) := by
  classical
  let P := (Icc 1 M).filter fun p : ℕ => p.Prime ∧ (X : ℝ) ^ α < (p : ℝ)
  exact (P ×ˢ P).filter fun t => t.1 * t.2 ≤ M

private theorem mem_roughFactorPairs {α : ℝ} {X M p q : ℕ} :
    (p, q) ∈ roughFactorPairs α X M ↔
      p.Prime ∧ q.Prime ∧ (X : ℝ) ^ α < (p : ℝ) ∧ (X : ℝ) ^ α < (q : ℝ) ∧ p * q ≤ M := by
  classical
  simp only [roughFactorPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · tauto
  · rintro ⟨hp, hq, hpα, hqα, hpq⟩
    exact ⟨⟨⟨⟨hp.one_le, (Nat.le_mul_of_pos_right p hq.pos).trans hpq⟩, hp, hpα⟩,
      ⟨⟨hq.one_le, (Nat.le_mul_of_pos_left q hp.pos).trans hpq⟩, hq, hqα⟩⟩, hpq⟩

private noncomputable def roughPairRepresentations (α : ℝ) (X a : ℕ) : Finset (ℕ × ℕ) :=
  (roughFactorPairs α X a).filter (fun t => t.1 * t.2 = a)

private theorem mem_roughPairRepresentations {α : ℝ} {X a p q : ℕ} :
    (p, q) ∈ roughPairRepresentations α X a ↔
      p.Prime ∧ q.Prime ∧ (X : ℝ) ^ α < (p : ℝ) ∧ (X : ℝ) ^ α < (q : ℝ) ∧ p * q = a := by
  simp only [roughPairRepresentations, mem_filter, mem_roughFactorPairs]
  constructor
  · tauto
  · rintro ⟨hp, hq, hpα, hqα, hprod⟩
    exact ⟨⟨hp, hq, hpα, hqα, hprod.le⟩, hprod⟩

/-- The number of ordered rough prime pairs with product `a`. -/
noncomputable def orderedRoughPairCount (α : ℝ) (X a : ℕ) : ℕ :=
  (roughPairRepresentations α X a).card

theorem orderedRoughPairCount_le_two (α : ℝ) (X a : ℕ) : orderedRoughPairCount α X a ≤ 2 := by
  classical
  let S := roughPairRepresentations α X a
  change S.card ≤ 2
  by_cases h : S.Nonempty
  · obtain ⟨⟨p, q⟩, hpq⟩ := h
    obtain ⟨hp, hq, _, _, heq⟩ := mem_roughPairRepresentations.mp hpq
    have hSub : S ⊆ ({(p, q), (q, p)} : Finset (ℕ × ℕ)) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, _, _, _, huvEq⟩ := mem_roughPairRepresentations.mp huv
      have hprod := huvEq.trans heq.symm
      have hdiv : u ∣ p * q := hprod ▸ dvd_mul_right u v
      rcases hu.dvd_mul.mp hdiv with h₁ | h₂
      · have hEq := (Nat.prime_dvd_prime_iff_eq hu hp).mp h₁
        subst u
        have hEq := Nat.mul_left_cancel hp.pos hprod
        subst v
        simp
      · have hEq := (Nat.prime_dvd_prime_iff_eq hu hq).mp h₂
        subst u
        have hEq := Nat.mul_left_cancel hq.pos (hprod.trans (Nat.mul_comm p q))
        subst v
        simp
    exact (card_le_card hSub).trans (by simpa only [card_singleton] using card_insert_le (p, q) {(q, p)})
  · simp [not_nonempty_iff_eq_empty.mp h]

private noncomputable def rectangleRoughPrimes (α : ℝ) (X L U : ℕ) : Finset ℕ := by
  classical
  exact (Icc L U).filter fun p : ℕ => p.Prime ∧ (X : ℝ) ^ α < (p : ℝ)

/-- Ordered triples from the prime interval and the rough cofactor pairs in one rectangle. -/
noncomputable def rectangleFactorTriples (α : ℝ) (X M L U : ℕ) : Finset FactorTriple :=
  rectangleRoughPrimes α X L U ×ˢ roughFactorPairs α X M

theorem mem_rectangleFactorTriples {α : ℝ} {X M L U : ℕ} {t : FactorTriple} :
    t ∈ rectangleFactorTriples α X M L U ↔
      L ≤ t.1 ∧ t.1 ≤ U ∧ t.2.1 * t.2.2 ≤ M ∧
        t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ (X : ℝ) ^ α < (t.1 : ℝ) ∧
        (X : ℝ) ^ α < (t.2.1 : ℝ) ∧ (X : ℝ) ^ α < (t.2.2 : ℝ) := by
  classical
  rcases t with ⟨r, p, q⟩
  simp only [rectangleFactorTriples, mem_product, rectangleRoughPrimes, mem_filter, mem_Icc,
    mem_roughFactorPairs]
  tauto

noncomputable def rectangleDivisibleTriples (α : ℝ) (X M L U d : ℕ) : Finset FactorTriple :=
  (rectangleFactorTriples α X M L U).filter fun t =>
    Nat.mod (tripleShift t) 240 = 53 ∧ d ∣ tripleShift t

noncomputable def rectangleCoprimeTriples (α : ℝ) (X M L U d : ℕ) : Finset FactorTriple :=
  (rectangleFactorTriples α X M L U).filter fun t => Nat.Coprime (tripleProduct t) (60 * d)

noncomputable def rectangleTripleDiscrepancy (α : ℝ) (X M L U d : ℕ) : ℝ :=
  ((rectangleDivisibleTriples α X M L U d).card : ℝ) -
    ((rectangleCoprimeTriples α X M L U d).card : ℝ) / ((60 * d).totient : ℝ)

private theorem roughPairRepresentations_fiber {α : ℝ} {X M a : ℕ} (ha : a ≤ M) :
    (roughFactorPairs α X M).filter (fun t => t.1 * t.2 = a) = roughPairRepresentations α X a := by
  classical
  ext t
  rcases t with ⟨p, q⟩
  simp only [mem_filter, mem_roughFactorPairs, mem_roughPairRepresentations]
  constructor
  · tauto
  · rintro ⟨hp, hq, hpα, hqα, heq⟩
    exact ⟨⟨hp, hq, hpα, hqα, heq.le.trans ha⟩, heq⟩

/-- Summing a function of the cofactor product counts each ordered pair in its product fiber. -/
private theorem sum_roughFactorPairs (α : ℝ) (X M : ℕ) (F : ℕ → ℝ) :
    (∑ t ∈ roughFactorPairs α X M, F (t.1 * t.2)) =
      ∑ a ∈ Icc 1 M, (orderedRoughPairCount α X a : ℝ) * F a := by
  classical
  have hMaps : ∀ t ∈ roughFactorPairs α X M, t.1 * t.2 ∈ Icc 1 M := by
    rintro ⟨p, q⟩ ht
    obtain ⟨hp, hq, _, _, hprod⟩ := mem_roughFactorPairs.mp ht
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.pos hq.pos, hprod⟩
  rw [← sum_fiberwise_of_maps_to' hMaps F]
  apply sum_congr rfl
  intro a ha
  rw [roughPairRepresentations_fiber (mem_Icc.mp ha).2, sum_const, nsmul_eq_mul]
  rfl

private theorem sum_rectangleFactorTriples (α : ℝ) (X M L U : ℕ) (F : ℕ → ℝ) :
    (∑ t ∈ rectangleFactorTriples α X M L U, F (tripleProduct t)) =
      ∑ a ∈ Icc 1 M, ∑ r ∈ rectangleRoughPrimes α X L U,
        (orderedRoughPairCount α X a : ℝ) * F (a * r) := by
  classical
  unfold rectangleFactorTriples
  rw [sum_product]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  simpa only [tripleProduct, Prod.fst, Prod.snd, Nat.mul_comm r] using
    (sum_roughFactorPairs α X M (fun a => F (r * a)))

private noncomputable def rectangleLower (α : ℝ) (X L : ℕ) : ℕ :=
  max L (⌊(X : ℝ) ^ α⌋₊ + 1)

private theorem rectangleRoughPrimes_eq (α : ℝ) (X L U : ℕ) :
    rectangleRoughPrimes α X L U =
      (Icc 1 U).filter (fun r => rectangleLower α X L ≤ r ∧ r.Prime) := by
  classical
  ext r
  simp only [rectangleRoughPrimes, mem_filter, mem_Icc, rectangleLower, max_le_iff, Nat.succ_le_iff]
  rw [Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg X) α)]
  constructor
  · rintro ⟨⟨hL, hU⟩, hp, hr⟩
    exact ⟨⟨hp.one_le, hU⟩, ⟨hL, hr⟩, hp⟩
  · rintro ⟨⟨_, hU⟩, ⟨hL, hr⟩, hp⟩
    exact ⟨⟨hL, hU⟩, hp, hr⟩

private noncomputable def rectanglePairWeight (α : ℝ) (X M a : ℕ) : ℝ :=
  if a ≤ M then (orderedRoughPairCount α X a : ℝ) / 2 else 0

private theorem abs_rectanglePairWeight_le_one (α : ℝ) (X M a : ℕ) :
    |rectanglePairWeight α X M a| ≤ 1 := by
  by_cases ha : a ≤ M
  · rw [rectanglePairWeight, ite_eq_left ha, abs_of_nonneg (by positivity)]
    have h := orderedRoughPairCount_le_two α X a
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast h)
  · simp [rectanglePairWeight, ha]

private theorem card_rectangle_factors_eq_pair_weight_sum (α : ℝ) (X M L U : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (((rectangleFactorTriples α X M L U).filter (fun t => P (tripleProduct t))).card : ℝ) =
      2 * ∑ a ∈ Icc 1 M, ∑ r ∈ Icc 1 U,
        rectanglePairWeight α X M a *
          (if rectangleLower α X L ≤ r ∧ r ≤ U ∧ r.Prime then 1 else 0) *
          (if P (a * r) then 1 else 0) := by
  classical
  let F : ℕ → ℝ := fun n => if P n then 1 else 0
  calc
    _ = ∑ t ∈ rectangleFactorTriples α X M L U, F (tripleProduct t) := by
      simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ a ∈ Icc 1 M, ∑ r ∈ rectangleRoughPrimes α X L U,
          (orderedRoughPairCount α X a : ℝ) * F (a * r) :=
      sum_rectangleFactorTriples α X M L U F
    _ = _ := by
      rw [rectangleRoughPrimes_eq α X L U, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hrU := (mem_Icc.mp hr).2
      by_cases h : rectangleLower α X L ≤ r ∧ r.Prime
      · have hFull := And.intro h.1 (And.intro hrU h.2)
        simp only [ite_eq_left h, rectanglePairWeight, ite_eq_left (mem_Icc.mp ha).2,
          ite_eq_left hFull, mul_one, F]
        ring
      · have hFull : ¬ (rectangleLower α X L ≤ r ∧ r ≤ U ∧ r.Prime) :=
          fun hh => h ⟨hh.1, hh.2.2⟩
        simp [h, hFull]

/-- The normalized class of the shifted divisor condition in a single modulus. -/
noncomputable def rectangleProductResidue (d : ℕ) : ℕ :=
  if hd : Nat.Coprime d 240 then Classical.choose (switched_product_residue hd) else 0

theorem rectangleProductResidue_spec {d : ℕ} (hd : Nat.Coprime d 240) :
    rectangleProductResidue d < 60 * d ∧ Nat.Coprime (rectangleProductResidue d) (60 * d) ∧
    ∀ m : ℕ, (Nat.mod (4 * m + 1) 240 = 53 ∧ d ∣ 4 * m + 1) ↔
      Nat.ModEq (60 * d) m (rectangleProductResidue d) := by
  classical
  simpa only [rectangleProductResidue, dite_eq_left hd] using
    Classical.choose_spec (switched_product_residue hd)

/-- The Pan level with room for the fixed factor 60 in the modulus. -/
noncomputable def switchedPanLevel (X : ℕ) : ℕ :=
  ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℕ)⌋₊

noncomputable def switchedPanModuli (X : ℕ) : Finset ℕ :=
  (Icc 1 (switchedPanLevel X)).filter fun d => Nat.Coprime d 240

private theorem sixty_mul_pan_level_le {X : ℕ} (hLog : (60 : ℝ) ≤ Real.log (X : ℝ)) :
    60 * switchedPanLevel X ≤ ⌊(X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (100 : ℕ)⌋₊ := by
  have hp : 0 < Real.log (X : ℝ) := (by norm_num : (0 : ℝ) < 60).trans_le hLog
  have hnn : 0 ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℕ) := by positivity
  have hratio : (60 : ℝ) / Real.log (X : ℝ) ≤ 1 := (div_le_one hp).mpr hLog
  apply Nat.le_floor
  push_cast
  calc
    (60 : ℝ) * (switchedPanLevel X : ℝ) ≤ 60 *
        (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℕ)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le hnn) (by norm_num)
    _ = (60 / Real.log (X : ℝ)) *
        (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (100 : ℕ)) := by
      rw [pow_succ]; field_simp [hp.ne']
    _ ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (100 : ℕ) :=
      mul_le_of_le_one_left (by positivity) hratio
    _ = (X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (100 : ℕ) := by rw [Real.sqrt_eq_rpow]

private theorem rectangle_sum_weighted (w : ℕ → ℝ) (M L U : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (M * U), KcNestedSieve.rectangleSequence w M L U n * F n) =
      ∑ a ∈ Icc 1 M, ∑ r ∈ Icc 1 U,
        w a * Taske724d7d203de1af512de02c5_primeInd L U r * F (a * r) := by
  classical
  unfold KcNestedSieve.rectangleSequence Taske724d7d203de1af512de02c5_convSeq
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r hr => ?_
  simp_rw [ite_mul, zero_mul]
  have hmem : a * r ∈ Icc 1 (M * U) := by
    obtain ⟨ha₁, haM⟩ := mem_Icc.mp ha
    obtain ⟨hr₁, hrU⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨Nat.mul_pos ha₁ hr₁, Nat.mul_le_mul haM hrU⟩
  simp [eq_comm, hmem]

private theorem card_rectangle_factors_eq_double_convolution (α : ℝ) (X M L U : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (((rectangleFactorTriples α X M L U).filter (fun t => P (tripleProduct t))).card : ℝ) =
      2 * ∑ n ∈ (Icc 1 (M * U)).filter P,
        KcNestedSieve.rectangleSequence (rectanglePairWeight α X M) M (rectangleLower α X L) U n := by
  classical
  have hFilter :
      (∑ n ∈ (Icc 1 (M * U)).filter P,
        KcNestedSieve.rectangleSequence (rectanglePairWeight α X M) M (rectangleLower α X L) U n) =
      ∑ n ∈ Icc 1 (M * U),
        KcNestedSieve.rectangleSequence (rectanglePairWeight α X M) M (rectangleLower α X L) U n *
          (if P n then 1 else 0) := by
    rw [sum_filter]
    exact sum_congr rfl fun n _ => by by_cases hn : P n <;> simp [hn]
  rw [hFilter, rectangle_sum_weighted]
  exact card_rectangle_factors_eq_pair_weight_sum α X M L U P

private theorem rectangle_discrepancy_eq_double_convolution (α : ℝ) (X M L U : ℕ)
    {d : ℕ} (hd : Nat.Coprime d 240) :
    rectangleTripleDiscrepancy α X M L U d =
      2 * KcNestedSieve.rectangleDiscrepancy (rectanglePairWeight α X M)
        M (rectangleLower α X L) U (60 * d) (rectangleProductResidue d) := by
  classical
  have hClass : rectangleDivisibleTriples α X M L U d =
      (rectangleFactorTriples α X M L U).filter (fun t =>
        Nat.ModEq (60 * d) (tripleProduct t) (rectangleProductResidue d)) := by
    unfold rectangleDivisibleTriples
    exact filter_congr fun t _ => (rectangleProductResidue_spec hd).2.2 (tripleProduct t)
  unfold rectangleTripleDiscrepancy rectangleCoprimeTriples
  rw [hClass,
    card_rectangle_factors_eq_double_convolution α X M L U
      (fun n => Nat.ModEq (60 * d) n (rectangleProductResidue d)),
    card_rectangle_factors_eq_double_convolution α X M L U (fun n => Nat.Coprime n (60 * d))]
  unfold KcNestedSieve.rectangleDiscrepancy Taske724d7d203de1af512de02c5_convDelta
  simp only [Nat.ModEq, KcNestedSieve.rectangleSequence]
  ring

/-- Ordered prime triples in one narrow rectangle satisfy the mixed distribution
estimate. The same constant and starting scale work for every rectangle. -/
theorem switched_rectangle_distribution :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (α : ℝ) (X M L U : ℕ), X₀ ≤ X →
        (M : ℝ) * (U : ℝ) ≤ (X : ℝ) →
        (Real.log (X : ℝ)) ^ (40 : ℕ) ≤ (M : ℝ) →
        (Real.log (X : ℝ)) ^ (40 : ℕ) ≤ (U : ℝ) →
        (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) →
        (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (X : ℝ)) ^ (-(20 : ℝ))) →
        (U : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (X : ℝ)) ^ (-(20 : ℝ))) →
        (∑ d ∈ switchedPanModuli X, |rectangleTripleDiscrepancy α X M L U d|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ) := by
  classical
  obtain ⟨K, hK, hSource⟩ := KcNestedSieve.rectangle_distribution 40 (by norm_num) (by norm_num)
  obtain ⟨NX, hNX⟩ := Filter.eventually_atTop.mp hSource
  have hTendsto := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.mp (hTendsto.eventually_ge_atTop 60)
  refine ⟨2 * K, by positivity, max 3 (max NX NL), le_max_left _ _, ?_⟩
  intro α X M L U hX hMU hM hU hL hWidth hTop
  have hN : max NX NL ≤ X := (le_max_right 3 _).trans hX
  have hLog : (60 : ℝ) ≤ Real.log (X : ℝ) := hNL X ((le_max_right _ _).trans hN)
  have hLogNonneg : 0 ≤ Real.log (X : ℝ) := (by norm_num : (0 : ℝ) ≤ 60).trans hLog
  have hBound : 60 * switchedPanLevel X ≤ pan_D X := sixty_mul_pan_level_le hLog
  let Q := (switchedPanModuli X).image (fun d => 60 * d)
  let a : ℕ → ℕ := fun q => rectangleProductResidue (q / 60)
  have hIndex (d : ℕ) : a (60 * d) = rectangleProductResidue d := by
    dsimp [a]
    rw [show 60 * d / 60 = d by omega]
  have hQ : Q ⊆ Icc 1 (pan_D X) := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    obtain ⟨hd₁, hdUpper⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨by omega, (Nat.mul_le_mul_left 60 hdUpper).trans hBound⟩
  have ha : ∀ q ∈ Q, a q < q ∧ (a q).Coprime q := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    rw [hIndex]
    have hc := (mem_filter.mp hd).2
    exact ⟨(rectangleProductResidue_spec hc).1, (rectangleProductResidue_spec hc).2.1⟩
  have hLower : L ≤ rectangleLower α X L := le_max_left _ _
  have hLowerR : (L : ℝ) ≤ (rectangleLower α X L : ℝ) := by exact_mod_cast hLower
  have hWidth' := hWidth.trans (mul_le_mul_of_nonneg_right hLowerR
    (by linarith [Real.rpow_nonneg hLogNonneg (-(20 : ℝ))]))
  have hSourceBound := hNX X ((le_max_left NX NL).trans hN) M (rectangleLower α X L) U
    (rectanglePairWeight α X M) Q a (fun m hm => by simp [rectanglePairWeight, not_le_of_gt hm])
    (abs_rectanglePairWeight_le_one α X M) hMU hM hU (hL.trans hLowerR) hWidth' hTop hQ ha
  calc
    (∑ d ∈ switchedPanModuli X, |rectangleTripleDiscrepancy α X M L U d|) =
        ∑ d ∈ switchedPanModuli X, 2 * |KcNestedSieve.rectangleDiscrepancy
          (rectanglePairWeight α X M) M (rectangleLower α X L) U (60 * d) (a (60 * d))| := by
      refine sum_congr rfl fun d hd => ?_
      rw [rectangle_discrepancy_eq_double_convolution α X M L U (mem_filter.mp hd).2,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hIndex]
    _ = 2 * ∑ q ∈ Q, |KcNestedSieve.rectangleDiscrepancy
          (rectanglePairWeight α X M) M (rectangleLower α X L) U q (a q)| := by
      rw [mul_sum]
      unfold Q
      have hInj : (switchedPanModuli X : Set ℕ).InjOn (fun d : ℕ => 60 * d) := by
        intro b _ c _ h
        change 60 * b = 60 * c at h
        exact Nat.mul_left_cancel (by decide) h
      rw [sum_image hInj]
    _ ≤ 2 * (K * (X : ℝ) * Real.log (X : ℝ) ^ (-(40 : ℝ))) :=
      mul_le_mul_of_nonneg_left hSourceBound (by norm_num)
    _ = (2 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ) := by
      have hpow : Real.log (X : ℝ) ^ (40 : ℝ) = Real.log (X : ℝ) ^ (40 : ℕ) :=
        Real.rpow_natCast _ 40
      rw [Real.rpow_neg hLogNonneg, hpow, div_eq_mul_inv]
      ring

end Conjectures.Goldbach.HeathBrownArtin
