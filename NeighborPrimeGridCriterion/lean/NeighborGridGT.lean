import NeighborGridPacking
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi

/-!
Simultaneous disjoint prime configurations as an application of the
verified Green–Tao theorem. See https://arxiv.org/abs/math/0404188
for the underlying result. Original proof with OpenAI GPT-6 via Codex.
-/
namespace NeighborGrid
open scoped Classical

theorem abundant (B k : ℕ) :
    ∃ n d : ℕ, B < n ∧ B < d ∧ 6 ∣ d ∧ Rich Nat.Prime n d k :=
  rich_of_progressions (fun _ hp => hp)
    Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.1 B k

theorem abundant_in_subset (S : ℕ → Prop) (hS : ∀ v, S v → v.Prime)
    (hδ : (letI := Classical.propDecidable;
    (∃ δ : ℝ, 0 < δ ∧
    ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun p : ℕ => S p)).card : ℝ))))
    (B k : ℕ) : ∃ n d : ℕ, B < n ∧ B < d ∧ 6 ∣ d ∧ Rich S n d k :=
  rich_of_progressions hS
    (Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.2 S hS hδ) B k

end NeighborGrid
#print axioms NeighborGrid.abundant
#print axioms NeighborGrid.abundant_in_subset
