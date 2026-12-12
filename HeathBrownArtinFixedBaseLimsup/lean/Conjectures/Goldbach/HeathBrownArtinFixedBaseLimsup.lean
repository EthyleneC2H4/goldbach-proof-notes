import Mathlib
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2

namespace Conjectures.Goldbach

/-- Primes up to `X` for which `a` has multiplicative order `p - 1` modulo `p`. -/
noncomputable def heathBrownArtinPrimes (a X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 X).filter (fun p => p.Prime ∧ orderOf (a : ZMod p) = p - 1)

/-- The quantitative input for the three-base union on an unbounded set of scales. -/
def HeathBrownArtinUnionLowerBound : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧
      K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        (((heathBrownArtinPrimes 2 X ∪ heathBrownArtinPrimes 3 X) ∪
          heathBrownArtinPrimes 5 X).card : ℝ)

theorem HeathBrownArtinFixedBaseLimsup_of_union_lower_bound
    (hUnion : HeathBrownArtinUnionLowerBound) : (by
  classical
  exact
    ∃ a : ℕ, (a=2 ∨ a=3 ∨ a=5) ∧ ∃ c : ℝ, 0<c ∧
        ∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧
          c*(X : ℝ)/(Real.log (X : ℝ))^2 ≤
            ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ orderOf (a : ZMod p)=p-1)).card) := by
  classical
  obtain ⟨K, hK, hUnion⟩ := hUnion
  let c : ℝ := K / 3
  have hc : 0 < c := div_pos hK (by norm_num)
  let threshold (X : ℕ) : ℝ := c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
  let good (a X : ℕ) : Prop := threshold X ≤ ((heathBrownArtinPrimes a X).card : ℝ)
  suffices hBase : ∃ a : ℕ, (a = 2 ∨ a = 3 ∨ a = 5) ∧
      ∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧ good a X by
    obtain ⟨a, ha, hUnbounded⟩ := hBase
    exact ⟨a, ha, c, hc, hUnbounded⟩
  by_contra hBase
  have cutoff (a : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 5) :
      ∃ B : ℕ, ∀ X : ℕ, max 3 B ≤ X → ¬ good a X := by
    have h : ¬ (∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧ good a X) :=
      fun hUnbounded => hBase ⟨a, ha, hUnbounded⟩
    obtain ⟨B, hB⟩ := not_forall.mp h
    exact ⟨B, fun X hX hGood => hB ⟨X, hX, hGood⟩⟩
  obtain ⟨B₂, h₂⟩ := cutoff 2 (Or.inl rfl)
  obtain ⟨B₃, h₃⟩ := cutoff 3 (Or.inr (Or.inl rfl))
  obtain ⟨B₅, h₅⟩ := cutoff 5 (Or.inr (Or.inr rfl))
  let B := max B₂ (max B₃ B₅)
  obtain ⟨X, hX, hCount⟩ := hUnion B
  have hCutoff {b : ℕ} (hb : b ≤ B) : max 3 b ≤ X :=
    (max_le_max_left 3 hb).trans hX
  have hSmall₂ : ((heathBrownArtinPrimes 2 X).card : ℝ) < threshold X :=
    lt_of_not_ge (h₂ X (hCutoff (le_max_left B₂ (max B₃ B₅))))
  have hSmall₃ : ((heathBrownArtinPrimes 3 X).card : ℝ) < threshold X :=
    lt_of_not_ge (h₃ X (hCutoff ((le_max_left B₃ B₅).trans (le_max_right B₂ _))))
  have hSmall₅ : ((heathBrownArtinPrimes 5 X).card : ℝ) < threshold X :=
    lt_of_not_ge (h₅ X (hCutoff ((le_max_right B₃ B₅).trans (le_max_right B₂ _))))
  let P₂ := heathBrownArtinPrimes 2 X
  let P₃ := heathBrownArtinPrimes 3 X
  let P₅ := heathBrownArtinPrimes 5 X
  have hCard : (((P₂ ∪ P₃) ∪ P₅).card : ℝ) ≤ (P₂.card : ℝ) + P₃.card + P₅.card := by
    exact_mod_cast (calc
      ((P₂ ∪ P₃) ∪ P₅).card ≤ (P₂ ∪ P₃).card + P₅.card := Finset.card_union_le _ _
      _ ≤ P₂.card + P₃.card + P₅.card := Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hBelow := (hCount.trans hCard).trans_lt (add_lt_add (add_lt_add hSmall₂ hSmall₃) hSmall₅)
  have hScale : threshold X + threshold X + threshold X =
      K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    dsimp [threshold, c]
    ring
  rw [hScale] at hBelow
  exact (lt_irrefl _) hBelow


end Conjectures.Goldbach

open Conjectures.Goldbach

theorem Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup : (by
  classical
  exact
    ∃ a : ℕ, (a=2 ∨ a=3 ∨ a=5) ∧ ∃ c : ℝ, 0<c ∧
        ∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧
          c*(X : ℝ)/(Real.log (X : ℝ))^2 ≤
            ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ orderOf (a : ZMod p)=p-1)).card) := by
  classical
  apply HeathBrownArtinFixedBaseLimsup_of_union_lower_bound
  obtain ⟨K, hK, X₀, _, hEvery⟩ := Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2
  refine ⟨K, hK, fun B => ?_⟩
  let X := max (max 3 B) X₀
  refine ⟨X, le_max_left _ _, ?_⟩
  have hSets : ((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧
      (orderOf (2 : ZMod p) = p - 1 ∨ orderOf (3 : ZMod p) = p - 1 ∨
        orderOf (5 : ZMod p) = p - 1))) =
      ((heathBrownArtinPrimes 2 X ∪ heathBrownArtinPrimes 3 X) ∪ heathBrownArtinPrimes 5 X) := by
    ext p
    simp only [heathBrownArtinPrimes, Finset.mem_filter, Finset.mem_union, Nat.cast_ofNat]
    tauto
  simpa only [← hSets] using hEvery X (le_max_right _ _)
