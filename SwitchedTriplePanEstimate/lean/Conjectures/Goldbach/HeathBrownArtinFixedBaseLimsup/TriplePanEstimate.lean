import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleRectangleDistribution
import Conjectures.Goldbach.KcOmegaNestedSieveBound.BoxGeometry
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli

open Filter Finset
open scoped BigOperators Topology

/- The boundary, geometry, sum estimates, and box interface are from execution B. -/
namespace Conjectures.Goldbach.HeathBrownArtin

def switchProductCutoff (X : ℕ) : ℕ := (X - 1) / 4

def tripleCofactor (t : FactorTriple) : ℕ := t.2.1 * t.2.2

noncomputable def strictFactorPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter (fun q : ℕ => q.Prime ∧ (X : ℝ) ^ α < (q : ℝ))

noncomputable def switchRectangleTriples (α : ℝ) (X M L U : ℕ) : Finset FactorTriple :=
  ((((Icc L U).filter Nat.Prime) ×ˢ (strictFactorPrimes α X ×ˢ strictFactorPrimes α X)).filter
    (fun t => tripleCofactor t ≤ M))

noncomputable def switchSlice (α : ℝ) (X L U : ℕ) : Finset FactorTriple :=
  (orderedFactorTriples α X).filter (fun t => L ≤ t.1 ∧ t.1 ≤ U)

def switchResidue (d : ℕ) (t : FactorTriple) : Prop :=
  Nat.mod (tripleShift t) 240 = 53 ∧ d ∣ tripleShift t

def switchUnit (d : ℕ) (t : FactorTriple) : Prop :=
  Nat.Coprime (tripleProduct t) (60 * d)

noncomputable def switchDiscrepancy (S : Finset FactorTriple) (d : ℕ) : ℝ := by
  classical
  exact ((S.filter (switchResidue d)).card : ℝ) -
    ((S.filter (switchUnit d)).card : ℝ) / ((60 * d).totient : ℝ)

noncomputable def switchPanModuli (X : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℝ)⌋₊).filter (fun d => d.Coprime 240)

def SwitchRectangleGeometry (X M L U : ℕ) : Prop :=
  (M : ℝ) * (U : ℝ) ≤ (X : ℝ) ∧
    (Real.log (X : ℝ)) ^ (40 : ℕ) ≤ (M : ℝ) ∧
    (Real.log (X : ℝ)) ^ (40 : ℕ) ≤ (U : ℝ) ∧
    (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) ∧
    (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (X : ℝ)) ^ (-(20 : ℝ))) ∧
    (U : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (X : ℝ)) ^ (-(20 : ℝ)))

def SwitchRectangleEstimate (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X M L U : ℕ, N ≤ X → SwitchRectangleGeometry X M L U →
    (∑ d ∈ switchPanModuli X, |switchDiscrepancy (switchRectangleTriples α X M L U) d|)
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ)

theorem tripleShift_le_iff_product_le {X : ℕ} (hX : 0 < X) (t : FactorTriple) :
    tripleShift t ≤ X ↔ tripleProduct t ≤ switchProductCutoff X := by
  unfold tripleShift switchProductCutoff
  omega

theorem switchDiscrepancy_ordered (α : ℝ) (X d : ℕ) :
    switchDiscrepancy (orderedFactorTriples α X) d =
      ((switchedDivisibleTriples α X d).card : ℝ) -
        ((switchedCoprimeTriples α X d).card : ℝ) / ((60 * d).totient : ℝ) := by
  classical
  have h₁ : (orderedFactorTriples α X).filter (switchResidue d) = switchedDivisibleTriples α X d := by
    ext t
    simp only [switchedDivisibleTriples, mem_filter, switchResidue]
  have h₂ : (orderedFactorTriples α X).filter (switchUnit d) = switchedCoprimeTriples α X d := by
    ext t
    simp only [switchedCoprimeTriples, mem_filter, switchUnit]
  simp only [switchDiscrepancy, h₁, h₂]

theorem switchRectangle_inner_subset {α : ℝ} {X L U : ℕ}
    (hX : 0 < X) (hL : (X : ℝ) ^ α < (L : ℝ)) :
    switchRectangleTriples α X (switchProductCutoff X / U) L U ⊆ switchSlice α X L U := by
  classical
  intro t ht
  obtain ⟨hraw, hm⟩ := mem_filter.mp ht
  obtain ⟨hr, hpair⟩ := mem_product.mp hraw
  obtain ⟨hrI, hrP⟩ := mem_filter.mp hr
  obtain ⟨hLr, hrU⟩ := mem_Icc.mp hrI
  obtain ⟨hQ, hS⟩ := mem_product.mp hpair
  have hmul : tripleProduct t ≤ switchProductCutoff X := calc
    t.1 * tripleCofactor t ≤ U * (switchProductCutoff X / U) := Nat.mul_le_mul hrU hm
    _ ≤ switchProductCutoff X := Nat.mul_div_le _ _
  have hshift : tripleShift t ≤ X := (tripleShift_le_iff_product_le hX t).mpr hmul
  have hrX : t.1 ≤ X := by
    have hq0 := ((mem_Icc.mp (mem_filter.mp hQ).1).1 : 2 ≤ t.2.1)
    have hs0 := ((mem_Icc.mp (mem_filter.mp hS).1).1 : 2 ≤ t.2.2)
    have h₁ : 1 ≤ tripleCofactor t := Nat.mul_pos (by omega) (by omega)
    have h₂ : t.1 ≤ tripleProduct t := by
      change t.1 ≤ t.1 * tripleCofactor t
      simpa only [mul_one] using Nat.mul_le_mul_left t.1 h₁
    exact h₂.trans (hmul.trans (Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _)))
  have hrF : t.1 ∈ strictFactorPrimes α X :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hrP.two_le, hrX⟩, hrP, hL.trans_le (by exact_mod_cast hLr)⟩
  have htPool : t ∈ orderedFactorTriples α X :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hrF, mem_product.mpr ⟨hQ, hS⟩⟩, hshift⟩
  exact mem_filter.mpr ⟨htPool, hLr, hrU⟩

theorem switchSlice_subset_rectangle_outer {α : ℝ} {X L U : ℕ} (hL : 0 < L) :
    switchSlice α X L U ⊆ switchRectangleTriples α X (switchProductCutoff X / L) L U := by
  classical
  intro t ht
  obtain ⟨ht, hLr, hrU⟩ := mem_filter.mp ht
  obtain ⟨hraw, hshift⟩ := mem_filter.mp ht
  obtain ⟨hr, hpair⟩ := mem_product.mp hraw
  have hrP : t.1.Prime := (mem_filter.mp hr).2.1
  have hmul : tripleProduct t ≤ switchProductCutoff X := by
    unfold tripleShift switchProductCutoff at *
    omega
  have hM : tripleCofactor t ≤ switchProductCutoff X / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    simpa only [mul_comm (tripleCofactor t) L] using
      (Nat.mul_le_mul_right (tripleCofactor t) hLr).trans hmul
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hLr, hrU⟩, hrP⟩, hpair⟩, hM⟩

private theorem prime_pair_eq_or_swap {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : a * b = c * d) : (a, b) = (c, d) ∨ (a, b) = (d, c) := by
  have had : a ∣ c * d := h ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp had with h₁ | h₂
  · have h₃ := (Nat.prime_dvd_prime_iff_eq ha hc).mp h₁
    subst c
    exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos h))
  · have h₃ := (Nat.prime_dvd_prime_iff_eq ha hd).mp h₂
    subst d
    exact Or.inr (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos (by rwa [mul_comm a c])))

theorem prime_pair_product_card_le_two (P : Finset ℕ)
    (hP : ∀ a ∈ P, a.Prime) (m : ℕ) :
    (((P ×ˢ P).filter fun t => t.1 * t.2 = m).card) ≤ 2 := by
  classical
  let T := (P ×ˢ P).filter fun t => t.1 * t.2 = m
  by_cases h : T.Nonempty
  · obtain ⟨⟨c, d⟩, ht⟩ := h
    obtain ⟨hc, hd⟩ := mem_product.mp (mem_filter.mp ht).1
    have hsub : T ⊆ ({(c, d), (d, c)} : Finset (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨hpair, hm⟩ := mem_filter.mp hab
      have ha := (mem_product.mp hpair).1
      have he : a * b = c * d := hm.trans (mem_filter.mp ht).2.symm
      simpa only [mem_insert, mem_singleton] using prime_pair_eq_or_swap (hP a ha) (hP c hc) (hP d hd) he
    exact (card_le_card hsub).trans
      ((Finset.card_insert_le (s := {(d, c)}) (a := (c, d))).trans_eq (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    change T.card ≤ 2
    simp [h]

theorem switch_rectangle_boundary_card (α : ℝ) (X M₁ M₂ L U : ℕ) :
    ((switchRectangleTriples α X M₂ L U \ switchRectangleTriples α X M₁ L U).card) ≤
      2 * ((M₂ - M₁) * (U + 1 - L)) := by
  classical
  let S := switchRectangleTriples α X M₂ L U \ switchRectangleTriples α X M₁ L U
  let f : FactorTriple → ℕ × ℕ := fun t => (tripleCofactor t, t.1)
  let J := Ioc M₁ M₂ ×ˢ Icc L U
  have hraw (t : FactorTriple) (ht : t ∈ S) :
      t ∈ ((Icc L U).filter Nat.Prime) ×ˢ (strictFactorPrimes α X ×ˢ strictFactorPrimes α X) ∧
        M₁ < tripleCofactor t ∧ tripleCofactor t ≤ M₂ := by
    obtain ⟨htOut, htIn⟩ := mem_sdiff.mp ht
    obtain ⟨hP, hM₂⟩ := mem_filter.mp htOut
    refine ⟨hP, ?_, hM₂⟩
    by_contra! h
    exact htIn (mem_filter.mpr ⟨hP, h⟩)
  have hmap : Set.MapsTo f (S : Set FactorTriple) J := by
    intro t ht
    obtain ⟨hP, h₁, h₂⟩ := hraw t ht
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h₁, h₂⟩, (mem_filter.mp (mem_product.mp hP).1).1⟩
  have hFibre (ab : ℕ × ℕ) : (S.filter fun t => f t = ab).card ≤ 2 := by
    let T := (strictFactorPrimes α X ×ˢ strictFactorPrimes α X).filter
      (fun t => t.1 * t.2 = ab.1)
    have hPq (a : ℕ) (ha : a ∈ strictFactorPrimes α X) : a.Prime := (mem_filter.mp ha).2.1
    refine (Finset.card_le_card_of_injOn Prod.snd (t := T) ?_ ?_).trans
      (prime_pair_product_card_le_two _ hPq _)
    · intro t ht
      obtain ⟨hts, hte⟩ := mem_filter.mp ht
      have hpairs := (mem_product.mp (hraw t hts).1).2
      exact mem_filter.mpr ⟨hpairs, congrArg Prod.fst hte⟩
    · intro u hu v hv he
      have hu₁ := congrArg Prod.snd (mem_filter.mp hu).2
      have hv₁ := congrArg Prod.snd (mem_filter.mp hv).2
      exact Prod.ext (hu₁.trans hv₁.symm) he
  calc
    S.card = ∑ j ∈ J, (S.filter fun t => f t = j).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _j ∈ J, 2 := Finset.sum_le_sum (fun j _ => hFibre j)
    _ = 2 * ((M₂ - M₁) * (U + 1 - L)) := by
      simp [J, Nat.card_Ioc, Nat.card_Icc, mul_comm]

private theorem filter_boundary_card_le {S T : Finset FactorTriple} (hST : S ⊆ T)
    (P : FactorTriple → Prop) [DecidablePred P] :
    ((T.filter P).card : ℝ) ≤ (S.filter P).card + (T \ S).card := by
  have h₁ : S.filter P ⊆ T.filter P := filter_subset_filter _ hST
  have h₂ : T.filter P \ S.filter P ⊆ T \ S := by
    intro t ht
    obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
    obtain ⟨htT, htP⟩ := mem_filter.mp htT
    exact mem_sdiff.mpr ⟨htT, fun h => htS (mem_filter.mpr ⟨h, htP⟩)⟩
  exact_mod_cast ((card_sdiff_add_card_eq_card h₁).ge.trans
    ((Nat.add_le_add_right (card_le_card h₂) _).trans_eq (Nat.add_comm _ _)))

private theorem abs_switchDiscrepancy_le_of_sandwich {A S B : Finset FactorTriple}
    (hAS : A ⊆ S) (hSB : S ⊆ B) (d : ℕ) :
    |switchDiscrepancy S d| ≤ |switchDiscrepancy A d| + |switchDiscrepancy B d| +
      ((B \ A).card : ℝ) / ((60 * d).totient : ℝ) := by
  classical
  have hφ : 0 ≤ ((60 * d).totient : ℝ) := Nat.cast_nonneg _
  have hrA : ((A.filter (switchResidue d)).card : ℝ) ≤ (S.filter (switchResidue d)).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hAS))
  have hrB : ((S.filter (switchResidue d)).card : ℝ) ≤ (B.filter (switchResidue d)).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hSB))
  have hmA := div_le_div_of_nonneg_right
    (show ((A.filter (switchUnit d)).card : ℝ) ≤ (S.filter (switchUnit d)).card by
      exact_mod_cast card_le_card (filter_subset_filter _ hAS)) hφ
  have hmB := div_le_div_of_nonneg_right
    (show ((S.filter (switchUnit d)).card : ℝ) ≤ (B.filter (switchUnit d)).card by
      exact_mod_cast card_le_card (filter_subset_filter _ hSB)) hφ
  have herr := div_le_div_of_nonneg_right (filter_boundary_card_le (hAS.trans hSB) (switchUnit d)) hφ
  rw [add_div] at herr
  have hA : - |switchDiscrepancy A d| ≤ switchDiscrepancy A d := neg_abs_le _
  have hB : switchDiscrepancy B d ≤ |switchDiscrepancy B d| := le_abs_self _
  apply abs_le.mpr
  dsimp only [switchDiscrepancy] at *
  constructor
  · linarith [abs_nonneg (((B.filter (switchResidue d)).card : ℝ) -
          ((B.filter (switchUnit d)).card : ℝ) / ((60 * d).totient : ℝ))]
  · linarith [abs_nonneg (((A.filter (switchResidue d)).card : ℝ) -
          ((A.filter (switchUnit d)).card : ℝ) / ((60 * d).totient : ℝ))]

theorem abs_switchSlice_le_rectangles {α : ℝ} {X L U : ℕ} (hX : 0 < X) (hL : 0 < L)
    (hstrict : (X : ℝ) ^ α < (L : ℝ)) (d : ℕ) :
    |switchDiscrepancy (switchSlice α X L U) d| ≤
      |switchDiscrepancy (switchRectangleTriples α X (switchProductCutoff X / U) L U) d| +
      |switchDiscrepancy (switchRectangleTriples α X (switchProductCutoff X / L) L U) d| +
      (2 * (((switchProductCutoff X / L - switchProductCutoff X / U) * (U + 1 - L) : ℕ) : ℝ)) /
        ((60 * d).totient : ℝ) := by
  have h := abs_switchDiscrepancy_le_of_sandwich
    (switchRectangle_inner_subset (U := U) hX hstrict) (switchSlice_subset_rectangle_outer hL) d
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  exact_mod_cast switch_rectangle_boundary_card α X (switchProductCutoff X / U) (switchProductCutoff X / L) L U


theorem switchDiscrepancy_sum_slices (α : ℝ) (X d : ℕ) (J : Finset ℕ) (L U : ℕ → ℕ)
    (hCover : ∀ t ∈ orderedFactorTriples α X, ∃ j ∈ J, L j ≤ t.1 ∧ t.1 ≤ U j)
    (hUnique : ∀ i ∈ J, ∀ j ∈ J, ∀ r : ℕ,
      L i ≤ r → r ≤ U i → L j ≤ r → r ≤ U j → i = j) :
    switchDiscrepancy (orderedFactorTriples α X) d =
      ∑ j ∈ J, switchDiscrepancy (switchSlice α X (L j) (U j)) d := by
  classical
  let S := orderedFactorTriples α X
  have hparts (P : FactorTriple → Prop) :
      ((S.filter P).card : ℝ) = ∑ j ∈ J, (((switchSlice α X (L j) (U j)).filter P).card : ℝ) := by
    let T := fun j => (switchSlice α X (L j) (U j)).filter P
    have hDis : (J : Set ℕ).PairwiseDisjoint T := by
      intro i hi j hj hn
      refine Finset.disjoint_left.mpr fun t hti htj => hn ?_
      obtain ⟨_, hLi, hUi⟩ := mem_filter.mp (mem_filter.mp hti).1
      obtain ⟨_, hLj, hUj⟩ := mem_filter.mp (mem_filter.mp htj).1
      exact hUnique i hi j hj t.1 hLi hUi hLj hUj
    have hEq : J.biUnion T = S.filter P := by
      ext t
      constructor
      · intro ht
        obtain ⟨j, hj, ht⟩ := mem_biUnion.mp ht
        obtain ⟨ht, hP⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hP⟩
      · intro ht
        obtain ⟨ht, hP⟩ := mem_filter.mp ht
        obtain ⟨j, hj, hL, hU⟩ := hCover t ht
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_filter.mpr ⟨ht, hL, hU⟩, hP⟩⟩
    change ((S.filter P).card : ℝ) = ∑ j ∈ J, ((T j).card : ℝ)
    rw [← hEq, Finset.card_biUnion hDis, Nat.cast_sum]
  unfold switchDiscrepancy
  rw [hparts (switchResidue d), hparts (switchUnit d), Finset.sum_div, Finset.sum_sub_distrib]

/-- The aggregate bound keeps the full reciprocal totient sum on the
boundary and does not replace the coprime mass by an unrestricted count. -/
theorem sum_switchDiscrepancy_le_rectangle_sums (α : ℝ) (X : ℕ) (D J : Finset ℕ)
    (L U : ℕ → ℕ) (hX : 0 < X)
    (hL : ∀ j ∈ J, 0 < L j ∧ (X : ℝ) ^ α < (L j : ℝ))
    (hCover : ∀ t ∈ orderedFactorTriples α X, ∃ j ∈ J, L j ≤ t.1 ∧ t.1 ≤ U j)
    (hUnique : ∀ i ∈ J, ∀ j ∈ J, ∀ r : ℕ,
      L i ≤ r → r ≤ U i → L j ≤ r → r ≤ U j → i = j) :
    (∑ d ∈ D, |switchDiscrepancy (orderedFactorTriples α X) d|) ≤
      ∑ j ∈ J,
        ((∑ d ∈ D, |switchDiscrepancy (switchRectangleTriples α X (switchProductCutoff X / U j) (L j) (U j)) d|) +
         (∑ d ∈ D, |switchDiscrepancy (switchRectangleTriples α X (switchProductCutoff X / L j) (L j) (U j)) d|) +
         (2 * (((switchProductCutoff X / L j - switchProductCutoff X / U j) * (U j + 1 - L j) : ℕ) : ℝ)) *
           ∑ d ∈ D, 1 / ((60 * d).totient : ℝ)) := by
  let A := fun j => switchRectangleTriples α X (switchProductCutoff X / U j) (L j) (U j)
  let B := fun j => switchRectangleTriples α X (switchProductCutoff X / L j) (L j) (U j)
  let w : ℕ → ℝ := fun j =>
    2 * (((switchProductCutoff X / L j - switchProductCutoff X / U j) * (U j + 1 - L j) : ℕ) : ℝ)
  change (∑ d ∈ D, |switchDiscrepancy (orderedFactorTriples α X) d|) ≤
    ∑ j ∈ J, ((∑ d ∈ D, |switchDiscrepancy (A j) d|) +
      (∑ d ∈ D, |switchDiscrepancy (B j) d|) + w j * ∑ d ∈ D, 1 / ((60 * d).totient : ℝ))
  calc
    (∑ d ∈ D, |switchDiscrepancy (orderedFactorTriples α X) d|) ≤
        ∑ d ∈ D, ∑ j ∈ J, (|switchDiscrepancy (A j) d| + |switchDiscrepancy (B j) d| +
          w j / ((60 * d).totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro d _
      rw [switchDiscrepancy_sum_slices α X d J L U hCover hUnique]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
      intro j hj
      exact abs_switchSlice_le_rectangles hX (hL j hj).1 (hL j hj).2 d
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [div_eq_mul_inv, one_mul]

noncomputable def switchBoxL (X j : ℕ) : ℕ :=
  max (pan_L X (1 / 20 : ℝ) hbAlpha j + 1) (⌊(X : ℝ) ^ hbAlpha⌋₊ + 1)

noncomputable def switchBoxU (X j : ℕ) : ℕ := pan_U X (1 / 20 : ℝ) hbAlpha j

noncomputable def switchBoxes (X : ℕ) : Finset ℕ :=
  (range (pan_J X (1 / 20 : ℝ) hbAlpha)).filter fun j => switchBoxL X j ≤ switchBoxU X j

theorem switchBoxL_pos (X j : ℕ) : 0 < switchBoxL X j :=
  (Nat.succ_pos _).trans_le (le_max_left _ _)

theorem switchBoxL_strict (X j : ℕ) : (X : ℝ) ^ hbAlpha < (switchBoxL X j : ℝ) := by
  let z : ℝ := (X : ℝ) ^ hbAlpha
  have hz : z < ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one z
  have hL : ⌊z⌋₊ + 1 ≤ switchBoxL X j :=
    le_max_right (pan_L X (1 / 20 : ℝ) hbAlpha j + 1) (⌊z⌋₊ + 1)
  exact hz.trans_le (Nat.cast_le.mpr hL)

private theorem eventual_log_power_mul_le_rpow (n : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, c * (Real.log (X : ℝ)) ^ n ≤ (X : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).def (one_div_pos.mpr hc)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with X hX
  change ‖Real.log (X : ℝ) ^ (n : ℝ)‖ ≤ (1 / c) * ‖(X : ℝ) ^ s‖ at hX
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hX
  calc
    c * (Real.log (X : ℝ)) ^ n ≤ c * (1 / c * (X : ℝ) ^ s) := mul_le_mul_of_nonneg_left hX hc.le
    _ = (X : ℝ) ^ s := by field_simp

private theorem first_factor_le_power {X : ℕ} (hX : 0 < X) {t : FactorTriple}
    (ht : t ∈ orderedFactorTriples hbAlpha X) : (t.1 : ℝ) ≤ (X : ℝ) ^ (1 - 2 * hbAlpha) := by
  classical
  obtain ⟨hraw, hShift⟩ := mem_filter.mp ht
  obtain ⟨_, hpair⟩ := mem_product.mp hraw
  obtain ⟨ha, hb⟩ := mem_product.mp hpair
  have ha' : (X : ℝ) ^ hbAlpha < (t.2.1 : ℝ) := (mem_filter.mp ha).2.2
  have hb' : (X : ℝ) ^ hbAlpha < (t.2.2 : ℝ) := (mem_filter.mp hb).2.2
  have hpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hCof : (X : ℝ) ^ (2 * hbAlpha) ≤ (tripleCofactor t : ℝ) := calc
    (X : ℝ) ^ (2 * hbAlpha) = (X : ℝ) ^ hbAlpha * (X : ℝ) ^ hbAlpha := by
      rw [two_mul, Real.rpow_add hpos]
    _ ≤ (t.2.1 : ℝ) * (t.2.2 : ℝ) := by gcongr
    _ = (tripleCofactor t : ℝ) := by simp [tripleCofactor, Nat.cast_mul]
  have hprod : (tripleProduct t : ℝ) ≤ X := by
    exact_mod_cast ((tripleShift_le_iff_product_le hX t).mp hShift).trans
      ((Nat.div_le_self (X - 1) 4).trans (Nat.sub_le _ _))
  calc
    (t.1 : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (2 * hbAlpha) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
      refine (mul_le_mul_of_nonneg_left hCof (by positivity)).trans ?_
      simpa [tripleProduct, tripleCofactor, Nat.cast_mul] using hprod
    _ = (X : ℝ) ^ (1 - 2 * hbAlpha) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]

private theorem eventually_first_factor_power_lt :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1 - 2 * hbAlpha) < pan_Rhi X (1 / 20 : ℝ) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp.eventually (eventually_ge_atTop 5), eventually_ge_atTop (1 : ℕ)] with X hX hX1
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change (5 : ℝ) ≤ (X : ℝ) ^ (1 / 500 : ℝ) at hX
  have h : 5 * (X : ℝ) ^ (1 - 2 * hbAlpha) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := calc
    5 * (X : ℝ) ^ (1 - 2 * hbAlpha)
        ≤ (X : ℝ) ^ (1 - 2 * hbAlpha) * (X : ℝ) ^ (1 / 500 : ℝ) := by
      rw [mul_comm 5]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx, show 1 - 2 * hbAlpha + 1 / 500 = (1 / 2 : ℝ) by norm_num [hbAlpha]]
  have hc : (1 / 5 : ℝ) < Real.sqrt (1 / 20 : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  calc
    (X : ℝ) ^ (1 - 2 * hbAlpha) ≤ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by linarith
    _ < Real.sqrt (1 / 20 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hx _)
    _ = pan_Rhi X (1 / 20 : ℝ) := by
      unfold pan_Rhi
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 20), Real.sqrt_eq_rpow (x := (X : ℝ))]

theorem eventually_switchBoxes_cover :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ orderedFactorTriples hbAlpha X,
      ∃ j ∈ switchBoxes X, switchBoxL X j ≤ t.1 ∧ t.1 ≤ switchBoxU X j := by
  have hGeom := KcNestedSieve.box_geometry (ε := (1 / 20 : ℝ)) (τ := hbAlpha)
    (by norm_num) (by norm_num) (by norm_num [hbAlpha]) (by norm_num [hbAlpha])
  filter_upwards [hGeom, eventually_first_factor_power_lt, eventually_ge_atTop (1 : ℕ)] with X hg hpow hX
  intro t ht
  classical
  have hr : t.1 ∈ strictFactorPrimes hbAlpha X := (mem_product.mp (mem_filter.mp ht).1).1
  have hrP := (mem_filter.mp hr).2.1
  have hrCut := (mem_filter.mp hr).2.2
  have hrlt : (t.1 : ℝ) < pan_Rhi X (1 / 20 : ℝ) :=
    (first_factor_le_power (by omega) ht).trans_lt hpow
  obtain ⟨j, hj, hLr, hrU⟩ := KcNestedSieve.box_cover hX hrP hg.2.2.1 hrCut.le hrlt
  have hrFloor : ⌊(X : ℝ) ^ hbAlpha⌋₊ < t.1 := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) hbAlpha)).trans_lt hrCut
  have hL : switchBoxL X j ≤ t.1 := max_le hLr (by omega)
  exact ⟨j, mem_filter.mpr ⟨hj, hL.trans hrU⟩, hL, hrU⟩

theorem eventually_switchBoxes_unique :
    ∀ᶠ X : ℕ in atTop, ∀ i ∈ switchBoxes X, ∀ j ∈ switchBoxes X, ∀ r : ℕ,
      switchBoxL X i ≤ r → r ≤ switchBoxU X i → switchBoxL X j ≤ r → r ≤ switchBoxU X j → i = j := by
  have hGeom := KcNestedSieve.box_geometry (ε := (1 / 20 : ℝ)) (τ := hbAlpha)
    (by norm_num) (by norm_num) (by norm_num [hbAlpha]) (by norm_num [hbAlpha])
  filter_upwards [hGeom, eventually_ge_atTop (1 : ℕ)] with X hg hX
  intro i _ j _ r hiL hiU hjL hjU
  exact KcNestedSieve.box_disjoint hX hg.2.2.1.le
    ⟨(le_max_left _ _).trans hiL, hiU⟩ ⟨(le_max_left _ _).trans hjL, hjU⟩

private theorem quotient_cast_lower {Y d : ℕ} (hd : 0 < d) :
    (Y : ℝ) / (d : ℝ) - 1 ≤ ((Y / d : ℕ) : ℝ) := by
  have h : (Y : ℝ) < (d : ℝ) * (((Y / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ Y hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := (div_lt_iff₀ hdR).mpr (by rwa [mul_comm] : (Y : ℝ) < (((Y / d : ℕ) : ℝ) + 1) * (d : ℝ))
  linarith

private theorem switch_boundary_budget_le {X L U : ℕ} {δ : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hδ : 0 ≤ δ)
    (hwidth : (U : ℝ) ≤ (L : ℝ) * (1 + δ))
    (hLδ : 1 ≤ (L : ℝ) * δ)
    (hYδ : 1 ≤ ((switchProductCutoff X : ℝ) / (L : ℝ)) * δ) :
    2 * (((switchProductCutoff X / L - switchProductCutoff X / U) * (U + 1 - L) : ℕ) : ℝ) ≤
      8 * (X : ℝ) * δ ^ 2 := by
  let Y := switchProductCutoff X
  have hXR : (Y : ℝ) ≤ X := by
    exact_mod_cast (Nat.div_le_self (X - 1) 4).trans (Nat.sub_le X 1)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hU : 0 < U := hL.trans_le hLU
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have hLUR : (L : ℝ) ≤ U := by exact_mod_cast hLU
  have hOrd : Y / U ≤ Y / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    calc
      Y / U * L ≤ Y / U * U := Nat.mul_le_mul_left _ hLU
      _ ≤ Y := by simpa only [mul_comm] using Nat.mul_div_le Y U
  have hdiv_order : (Y : ℝ) / (U : ℝ) ≤ (Y : ℝ) / (L : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLR hLUR
  have hratio : (Y : ℝ) / (L : ℝ) ≤ ((Y : ℝ) / (U : ℝ)) * (1 + δ) := calc
    (Y : ℝ) / (L : ℝ) = ((Y : ℝ) / (U : ℝ)) * ((U : ℝ) / (L : ℝ)) := by
      field_simp
    _ ≤ ((Y : ℝ) / (U : ℝ)) * (1 + δ) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hLR).mpr (by simpa only [mul_comm] using hwidth))
        (by positivity)
  have hdiff : (((Y / L - Y / U : ℕ)) : ℝ) ≤ 2 * ((Y : ℝ) / (L : ℝ)) * δ := by
    rw [Nat.cast_sub hOrd]
    have htop : ((Y / L : ℕ) : ℝ) ≤ (Y : ℝ) / (L : ℝ) := Nat.cast_div_le
    have hbot := quotient_cast_lower (Y := Y) hU
    have hYδ' : 1 ≤ ((Y : ℝ) / (L : ℝ)) * δ := hYδ
    have hm := mul_le_mul_of_nonneg_right hdiv_order hδ
    nlinarith only [htop, hbot, hm, hratio, hYδ']
  have hcols : (((U + 1 - L : ℕ)) : ℝ) ≤ 2 * (L : ℝ) * δ := by
    rw [Nat.cast_sub (hLU.trans (Nat.le_succ U)), Nat.cast_succ]
    nlinarith only [hwidth, hLδ]
  change 2 * ((((Y / L - Y / U) * (U + 1 - L) : ℕ) : ℝ)) ≤ 8 * (X : ℝ) * δ ^ 2
  calc
    2 * ((((Y / L - Y / U) * (U + 1 - L) : ℕ) : ℝ))
        ≤ 2 * ((2 * ((Y : ℝ) / (L : ℝ)) * δ) * (2 * (L : ℝ) * δ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hdiff hcols (Nat.cast_nonneg _) (by positivity))
        (by norm_num)
    _ = 8 * (Y : ℝ) * δ ^ 2 := by field_simp; ring
    _ ≤ 8 * (X : ℝ) * δ ^ 2 := by gcongr

private theorem switchProductCutoff_real_bounds {X : ℕ} (hX : 10 ≤ X) :
    (X : ℝ) / 8 ≤ (switchProductCutoff X : ℝ) ∧ (switchProductCutoff X : ℝ) ≤ (X : ℝ) / 4 := by
  have h₁ : X ≤ 8 * switchProductCutoff X := by unfold switchProductCutoff; omega
  have h₂ : 4 * switchProductCutoff X ≤ X := by unfold switchProductCutoff; omega
  have h₁' : (X : ℝ) ≤ 8 * (switchProductCutoff X : ℝ) := by exact_mod_cast h₁
  have h₂' : 4 * (switchProductCutoff X : ℝ) ≤ X := by exact_mod_cast h₂
  constructor <;> linarith

theorem eventually_switchBoxes_geometry :
    ∀ᶠ X : ℕ in atTop, ∀ j ∈ switchBoxes X,
      let L := switchBoxL X j
      let U := switchBoxU X j
      let Y := switchProductCutoff X
      SwitchRectangleGeometry X (Y / U) L U ∧ SwitchRectangleGeometry X (Y / L) L U ∧
        2 * (((Y / L - Y / U) * (U + 1 - L) : ℕ) : ℝ) ≤
          8 * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ) := by
  have hGeom := KcNestedSieve.box_geometry (ε := (1 / 20 : ℝ)) (τ := hbAlpha)
    (by norm_num) (by norm_num) (by norm_num [hbAlpha]) (by norm_num [hbAlpha])
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPow := eventual_log_power_mul_le_rpow 40 (s := 1 / 2) (c := 64) (by norm_num) (by norm_num)
  have hMin := eventual_log_power_mul_le_rpow 20 (s := hbAlpha) (c := 1)
    (by norm_num [hbAlpha]) (by norm_num)
  filter_upwards [hGeom, hLog.eventually_ge_atTop 1, hPow, hMin, eventually_ge_atTop (10 : ℕ)]
    with X hg hLog hPow hMin hX
  intro j hj
  dsimp only
  let L := switchBoxL X j
  let U := switchBoxU X j
  let Y := switchProductCutoff X
  let ℓ := Real.log (X : ℝ)
  let δ : ℝ := 1 / ℓ ^ (20 : ℕ)
  have hℓ : 1 ≤ ℓ := hLog
  have hℓpos : 0 < ℓ := by linarith
  have hℓpow : 1 ≤ ℓ ^ (20 : ℕ) := one_le_pow₀ hℓ
  have hℓ40 : 1 ≤ ℓ ^ (40 : ℕ) := one_le_pow₀ hℓ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    exact (div_le_iff₀ (pow_pos hℓpos _)).mpr (by simpa using hℓpow)
  have hδeq : ℓ ^ (-(20 : ℝ)) = δ := by
    have e : ℓ ^ (20 : ℝ) = ℓ ^ (20 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast ℓ 20
    rw [Real.rpow_neg hℓpos.le, e]
    exact (one_div (ℓ ^ (20 : ℕ))).symm
  have hj₀ : j < pan_J X (1 / 20 : ℝ) hbAlpha := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨_, hUg, hLg, hWidth, hUx⟩ := hg.2.2.2.2 j hj₀
  have hLU : L ≤ U := (mem_filter.mp hj).2
  have hLp : 0 < L := switchBoxL_pos X j
  have hUp : 0 < U := hLp.trans_le hLU
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLp
  have hUR : (0 : ℝ) < U := by exact_mod_cast hUp
  have hL0 : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) := hLg.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hw : (U : ℝ) ≤ (L : ℝ) * (1 + δ) := by
    refine hWidth.trans ?_
    change ((pan_L X (1 / 20 : ℝ) hbAlpha j + 1 : ℕ) : ℝ) * (1 + ℓ ^ (-(20 : ℝ))) ≤ _
    rw [hδeq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (by linarith)
  have hUroot : (U : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    refine hUx.trans ?_
    change (X : ℝ) ^ (1 / 2 : ℝ) * (1 + ℓ ^ (-(20 : ℝ))) ≤ _
    rw [hδeq, ← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (show 1 + δ ≤ 2 by linarith)
      (Real.sqrt_nonneg (X : ℝ))).trans_eq (mul_comm _ _)
  have hY := switchProductCutoff_real_bounds hX
  have hs : (Real.sqrt (X : ℝ)) * (U : ℝ) ≤ 2 * (X : ℝ) := calc
    Real.sqrt (X : ℝ) * (U : ℝ) ≤ Real.sqrt (X : ℝ) * (2 * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hUroot (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    _ = 2 * (X : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg X)]
  have hLow : Real.sqrt (X : ℝ) / 16 ≤ (Y : ℝ) / (U : ℝ) :=
    (le_div_iff₀ hUR).mpr (by linarith only [hs, hY.1])
  have hDiv : (Y : ℝ) / (U : ℝ) ≤ (Y : ℝ) / (L : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLR (by exact_mod_cast hLU)
  rw [← Real.sqrt_eq_rpow] at hPow
  change 64 * ℓ ^ (40 : ℕ) ≤ Real.sqrt (X : ℝ) at hPow
  have hLog20 : ℓ ^ (20 : ℕ) ≤ ℓ ^ (40 : ℕ) :=
    pow_le_pow_right₀ hℓ (by decide)
  have hLδ : 1 ≤ (L : ℝ) * δ := by
    change 1 ≤ (L : ℝ) * (1 / ℓ ^ (20 : ℕ))
    rw [mul_one_div, le_div_iff₀ (pow_pos hℓpos _), one_mul]
    have ht : ℓ ^ (20 : ℕ) ≤ (X : ℝ) ^ hbAlpha := by simpa only [one_mul] using hMin
    exact ht.trans (switchBoxL_strict X j).le
  have hYδ : 1 ≤ ((Y : ℝ) / (L : ℝ)) * δ := by
    change 1 ≤ ((Y : ℝ) / (L : ℝ)) * (1 / ℓ ^ (20 : ℕ))
    rw [mul_one_div, le_div_iff₀ (pow_pos hℓpos _), one_mul]
    linarith only [hLog20, hPow, hLow, hDiv, hℓ40]
  have hRect {M : ℕ} (hmlo : (Y : ℝ) / (U : ℝ) - 1 ≤ (M : ℝ))
      (hmhi : (M : ℝ) ≤ (Y : ℝ) / (L : ℝ)) : SwitchRectangleGeometry X M L U := by
    have hA : ℓ ^ (40 : ℕ) ≤ (M : ℝ) := by
      linarith only [hPow, hLow, hmlo, hℓ40]
    have hB : (M : ℝ) * (U : ℝ) ≤ X := calc
      (M : ℝ) * (U : ℝ) ≤ ((Y : ℝ) / (L : ℝ)) * ((L : ℝ) * (1 + δ)) :=
        mul_le_mul hmhi hw hUR.le (div_nonneg (Nat.cast_nonneg _) hLR.le)
      _ = (Y : ℝ) * (1 + δ) := by field_simp
      _ ≤ (Y : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (show 1 + δ ≤ 2 by linarith) (Nat.cast_nonneg _)
      _ ≤ X := by linarith only [hY.2, show (0 : ℝ) ≤ X by positivity]
    have hw' : (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (X : ℝ)) ^ (-(20 : ℝ))) := by
      change (U : ℝ) ≤ (L : ℝ) * (1 + ℓ ^ (-(20 : ℝ)))
      rw [hδeq]
      exact hw
    exact ⟨hB, hA, hUg, hL0, hw', hUx⟩
  have hLow_outer : (Y : ℝ) / (U : ℝ) - 1 ≤ ((Y / L : ℕ) : ℝ) :=
    (sub_le_sub_right hDiv 1).trans (quotient_cast_lower hLp)
  refine ⟨hRect (quotient_cast_lower hUp) (Nat.cast_div_le.trans hDiv),
    hRect hLow_outer Nat.cast_div_le, ?_⟩
  · have he := switch_boundary_budget_le (X := X) hLp hLU hδ hw hLδ hYδ
    refine he.trans_eq ?_
    change 8 * (X : ℝ) * (1 / ℓ ^ (20 : ℕ)) ^ 2 = 8 * (X : ℝ) / ℓ ^ (40 : ℕ)
    have hpow : (ℓ ^ (20 : ℕ)) ^ (2 : ℕ) = ℓ ^ (40 : ℕ) := by rw [← pow_mul]
    rw [div_pow, one_pow, hpow]
    ring

theorem eventually_switchBoxes_card_le :
    ∀ᶠ X : ℕ in atTop, ((switchBoxes X).card : ℝ) ≤ 6 * (Real.log (X : ℝ)) ^ (21 : ℕ) := by
  have hCount := KcNestedSieve.box_count (ε := (1 / 20 : ℝ)) (τ := hbAlpha)
    (by norm_num) (by norm_num) (by norm_num [hbAlpha]) (by norm_num [hbAlpha])
  have hlog : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hCount, hlog] with X hCount hlog
  have hCard : ((switchBoxes X).card : ℝ) ≤ pan_J X (1 / 20 : ℝ) hbAlpha := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have hpow : 1 ≤ (Real.log (X : ℝ)) ^ (21 : ℕ) := one_le_pow₀ hlog
  linarith only [hCount, hCard, hpow]

theorem switchPanModuli_inv_totient_le {X : ℕ} (hX : 1 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ d ∈ switchPanModuli X, 1 / ((60 * d).totient : ℝ)) ≤
      2 * Real.exp 1 * (Real.log (X : ℝ)) ^ (2 : ℕ) := by
  let D := ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℝ)⌋₊
  by_cases hD : D = 0
  · change (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 240), _) ≤ _
    simp [hD]
    positivity
  have hD1 : 1 ≤ D := by omega
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXR0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hXX : (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hXR hXR0
  have hDle : (D : ℝ) ≤ X := calc
    (D : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (101 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ Real.sqrt (X : ℝ) := div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hlog (by norm_num))
    _ ≤ X := Real.sqrt_le_iff.mpr ⟨hXR0, hXX⟩
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hLogD : Real.log (D : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hDR hDle
  have hMain := ExceptionalModuli.sum_inv_totient_mul_le 60 D (by decide) hD1
  have hφ : (60 : ℕ).totient = 16 := by decide
  have hpow : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 : ℕ) := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hlog)
  calc
    (∑ d ∈ switchPanModuli X, 1 / ((60 * d).totient : ℝ)) ≤
        ∑ d ∈ Icc 1 D, 1 / ((60 * d).totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ Real.exp 1 * (1 + Real.log (D : ℝ)) / ((60 : ℕ).totient : ℝ) := hMain
    _ ≤ 2 * Real.exp 1 * (Real.log (X : ℝ)) ^ (2 : ℕ) := by
      rw [hφ, Nat.cast_ofNat]
      nlinarith only [hLogD, hlog, hpow, Real.exp_pos 1,
        mul_le_mul_of_nonneg_left hLogD (Real.exp_pos 1).le,
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos 1).le,
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le]

set_option maxHeartbeats 800000 in
theorem switchedTriplePanEstimate_of_box_bounds
    (hBoxes : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ j ∈ switchBoxes X,
        let L := switchBoxL X j
        let U := switchBoxU X j
        let Y := switchProductCutoff X
        (∑ d ∈ switchPanModuli X,
            |switchDiscrepancy (switchRectangleTriples hbAlpha X (Y / U) L U) d|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ) ∧
        (∑ d ∈ switchPanModuli X,
            |switchDiscrepancy (switchRectangleTriples hbAlpha X (Y / L) L U) d|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ)) :
    SwitchedTriplePanEstimate hbAlpha := by
  obtain ⟨C, hC, N, hN⟩ := hBoxes
  have hel : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hFull := eventually_switchBoxes_cover.and
    (eventually_switchBoxes_unique.and (eventually_switchBoxes_card_le.and
      (eventually_switchBoxes_geometry.and hel)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hFull
  let N₁ := max 3 (max N N₀)
  refine ⟨101, 12 * C + 96 * Real.exp 1, by norm_num, by positivity, N₁,
    le_max_left _ _, fun X hXN => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left 3 _).trans hXN
  have hXp : 0 < X := by omega
  have hXN' : N ≤ X := ((le_max_left N N₀).trans (le_max_right 3 _)).trans hXN
  have hXN₀ : N₀ ≤ X := ((le_max_right N N₀).trans (le_max_right 3 _)).trans hXN
  obtain ⟨hCover, hUnique, hSize, hGeom, hlog⟩ := hN₀ X hXN₀
  let ℓ := Real.log (X : ℝ)
  let J := switchBoxes X
  let L := switchBoxL X
  let U := switchBoxU X
  let Y := switchProductCutoff X
  let D := switchPanModuli X
  have hℓ : 1 ≤ ℓ := hlog
  have hℓ0 : 0 < ℓ := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hXp
  have hTot := switchPanModuli_inv_totient_le (X := X) (by omega) hlog
  have hBound := sum_switchDiscrepancy_le_rectangle_sums hbAlpha X D J L U hXp
    (fun j _ => ⟨switchBoxL_pos X j, switchBoxL_strict X j⟩) hCover hUnique
  have hTotal : (∑ d ∈ D, |switchDiscrepancy (orderedFactorTriples hbAlpha X) d|) ≤
      (12 * C + 96 * Real.exp 1) * (X : ℝ) / ℓ ^ (3 : ℕ) := by
    calc
      (∑ d ∈ D, |switchDiscrepancy (orderedFactorTriples hbAlpha X) d|) ≤
          ∑ _j ∈ J, (2 * C * (X : ℝ) / ℓ ^ (40 : ℕ) +
            (8 * (X : ℝ) / ℓ ^ (40 : ℕ)) * (2 * Real.exp 1 * ℓ ^ (2 : ℕ))) := by
        refine hBound.trans (Finset.sum_le_sum ?_)
        intro j hj
        obtain ⟨hA, hB⟩ := hN X hXN' j hj
        have hG := (hGeom j hj).2.2
        have hErr : (2 * (((Y / L j - Y / U j) * (U j + 1 - L j) : ℕ) : ℝ)) *
              ∑ d ∈ D, 1 / ((60 * d).totient : ℝ) ≤
            (8 * (X : ℝ) / ℓ ^ (40 : ℕ)) * (2 * Real.exp 1 * ℓ ^ (2 : ℕ)) :=
          mul_le_mul hG hTot (by positivity) (by positivity)
        calc
          (∑ d ∈ D, |switchDiscrepancy (switchRectangleTriples hbAlpha X (Y / U j) (L j) (U j)) d|) +
              (∑ d ∈ D, |switchDiscrepancy (switchRectangleTriples hbAlpha X (Y / L j) (L j) (U j)) d|) +
              (2 * (((Y / L j - Y / U j) * (U j + 1 - L j) : ℕ) : ℝ)) *
                ∑ d ∈ D, 1 / ((60 * d).totient : ℝ) ≤
              (C * (X : ℝ) / ℓ ^ (40 : ℕ) + C * (X : ℝ) / ℓ ^ (40 : ℕ)) +
                (8 * (X : ℝ) / ℓ ^ (40 : ℕ)) * (2 * Real.exp 1 * ℓ ^ (2 : ℕ)) := by
            exact add_le_add (add_le_add hA hB) hErr
          _ = _ := by ring
      _ ≤ (6 * ℓ ^ (21 : ℕ)) * (2 * C * (X : ℝ) / ℓ ^ (40 : ℕ) +
            (8 * (X : ℝ) / ℓ ^ (40 : ℕ)) * (2 * Real.exp 1 * ℓ ^ (2 : ℕ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = 12 * C * (X : ℝ) / ℓ ^ (19 : ℕ) +
            96 * Real.exp 1 * (X : ℝ) / ℓ ^ (17 : ℕ) := by
        field_simp
        ring
      _ ≤ 12 * C * (X : ℝ) / ℓ ^ (3 : ℕ) +
            96 * Real.exp 1 * (X : ℝ) / ℓ ^ (3 : ℕ) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hℓ (by decide : (3 : ℕ) ≤ 19))
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hℓ (by decide : (3 : ℕ) ≤ 17))
      _ = (12 * C + 96 * Real.exp 1) * (X : ℝ) / ℓ ^ (3 : ℕ) := by ring
  simpa only [D, switchPanModuli, ℓ, switchDiscrepancy_ordered] using hTotal

theorem switchedTriplePanEstimate_of_rectangles (h : SwitchRectangleEstimate hbAlpha) :
    SwitchedTriplePanEstimate hbAlpha := by
  obtain ⟨C, hC, N, hN⟩ := h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp eventually_switchBoxes_geometry
  refine switchedTriplePanEstimate_of_box_bounds ⟨C, hC, max N N₀, ?_⟩
  intro X hX j hj
  have hX₁ : N ≤ X := (le_max_left _ _).trans hX
  have hX₂ : N₀ ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hA, hB, _⟩ := hN₀ X hX₂ j hj
  exact ⟨hN X _ _ _ hX₁ hA, hN X _ _ _ hX₁ hB⟩

theorem switchRectangleTriples_eq_rectangleFactorTriples {α : ℝ} {X M L U : ℕ}
    (hL : (X : ℝ) ^ α < (L : ℝ)) (hM : M ≤ X) :
    switchRectangleTriples α X M L U = rectangleFactorTriples α X M L U := by
  classical
  ext t
  rw [mem_rectangleFactorTriples]
  constructor
  · intro ht
    obtain ⟨ht, hcof⟩ := mem_filter.mp ht
    obtain ⟨hr, hpq⟩ := mem_product.mp ht
    obtain ⟨hrI, hrP⟩ := mem_filter.mp hr
    obtain ⟨hlo, hu⟩ := mem_Icc.mp hrI
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨_, hpP, hpCut⟩ := mem_filter.mp hp
    obtain ⟨_, hqP, hqCut⟩ := mem_filter.mp hq
    exact ⟨hlo, hu, hcof, hrP, hpP, hqP, hL.trans_le (by exact_mod_cast hlo), hpCut, hqCut⟩
  · rintro ⟨hrL, hrU, hcof, hrP, hpP, hqP, _, hpCut, hqCut⟩
    have hpX : t.2.1 ≤ X := (Nat.le_mul_of_pos_right _ hqP.pos).trans (hcof.trans hM)
    have hqX : t.2.2 ≤ X := (Nat.le_mul_of_pos_left _ hpP.pos).trans (hcof.trans hM)
    have hp : t.2.1 ∈ strictFactorPrimes α X :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.two_le, hpX⟩, hpP, hpCut⟩
    have hq : t.2.2 ∈ strictFactorPrimes α X :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hqP.two_le, hqX⟩, hqP, hqCut⟩
    have hr : t.1 ∈ (Icc L U).filter Nat.Prime := mem_filter.mpr ⟨mem_Icc.mpr ⟨hrL, hrU⟩, hrP⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr, mem_product.mpr ⟨hp, hq⟩⟩, hcof⟩

theorem switchRectangleDiscrepancy_eq {α : ℝ} {X M L U : ℕ}
    (hL : (X : ℝ) ^ α < (L : ℝ)) (hM : M ≤ X) (d : ℕ) :
    switchDiscrepancy (switchRectangleTriples α X M L U) d =
      rectangleTripleDiscrepancy α X M L U d := by
  classical
  rw [switchRectangleTriples_eq_rectangleFactorTriples hL hM]
  have h₁ : (rectangleFactorTriples α X M L U).filter (switchResidue d) =
      rectangleDivisibleTriples α X M L U d := by
    ext t
    simp only [rectangleDivisibleTriples, mem_filter, switchResidue]
  have h₂ : (rectangleFactorTriples α X M L U).filter (switchUnit d) =
      rectangleCoprimeTriples α X M L U d := by
    ext t
    simp only [rectangleCoprimeTriples, mem_filter, switchUnit]
  simp only [switchDiscrepancy, rectangleTripleDiscrepancy, h₁, h₂]

theorem switchPanModuli_eq_switchedPanModuli (X : ℕ) :
    switchPanModuli X = switchedPanModuli X := by
  have hp : (Real.log (X : ℝ)) ^ (101 : ℝ) = (Real.log (X : ℝ)) ^ (101 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log (X : ℝ)) 101
  simp only [switchPanModuli, switchedPanModuli, switchedPanLevel, hp]

theorem switchRectangleSum_le_of_rectangleTripleDiscrepancy {α C : ℝ} {X M L U : ℕ}
    (hL : (X : ℝ) ^ α < (L : ℝ)) (hM : M ≤ X)
    (h : (∑ d ∈ switchedPanModuli X, |rectangleTripleDiscrepancy α X M L U d|) ≤ C) :
    (∑ d ∈ switchPanModuli X, |switchDiscrepancy (switchRectangleTriples α X M L U) d|) ≤ C := by
  simpa only [switchPanModuli_eq_switchedPanModuli, switchRectangleDiscrepancy_eq hL hM] using h

/-- The Pan remainder for the ordered triples with the actual product cutoff. -/
theorem switchedTriplePanEstimate_hbAlpha : SwitchedTriplePanEstimate hbAlpha := by
  obtain ⟨C, hC, N, _, hRect⟩ := switched_rectangle_distribution
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp eventually_switchBoxes_geometry
  refine switchedTriplePanEstimate_of_box_bounds ⟨C, hC, max N N₀, ?_⟩
  intro X hX j hj
  let L := switchBoxL X j
  let U := switchBoxU X j
  let Y := switchProductCutoff X
  have hNX : N ≤ X := (le_max_left N N₀).trans hX
  have hN₀X : N₀ ≤ X := (le_max_right N N₀).trans hX
  obtain ⟨hInner, hOuter, _⟩ := hN₀ X hN₀X j hj
  have hY : Y ≤ X := (Nat.div_le_self (X - 1) 4).trans (Nat.sub_le _ _)
  have hAny {M : ℕ} (hMX : M ≤ X) (hg : SwitchRectangleGeometry X M L U) :
      (∑ d ∈ switchPanModuli X, |switchDiscrepancy (switchRectangleTriples hbAlpha X M L U) d|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ (40 : ℕ) := by
    obtain ⟨hMU, hM, hU, hL, hWidth, hTop⟩ := hg
    exact switchRectangleSum_le_of_rectangleTripleDiscrepancy (switchBoxL_strict X j) hMX
      (hRect hbAlpha X M L U hNX hMU hM hU hL hWidth hTop)
  exact ⟨hAny ((Nat.div_le_self Y U).trans hY) hInner,
    hAny ((Nat.div_le_self Y L).trans hY) hOuter⟩

end Conjectures.Goldbach.HeathBrownArtin
