import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.MeasureTheory.Integral.Bochner.Basic

theorem Conjectures.Goldbach.BuchstabPairbUniformThreshold : (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    let bound := fun (η : ℝ) (N : ℕ) (i : Fin 15) =>
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      if i.val ∈ ([0, 1, 7, 8, 9] : List ℕ) then
        ((t : ℝ) - η) * Θ N ≤ (total : ℝ)
      else (total : ℝ) ≤ ((t : ℝ) + η) * Θ N
    (∀ i : Fin 15, ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → bound η N i) →
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ i : Fin 15, bound η N i) := by
  classical
  intro C2 Θ terms bound h η hη
  choose m hm using fun i => h i η hη
  refine ⟨Finset.univ.sup m, ?_⟩
  intro N hN he i
  exact hm i N ((Finset.le_sup (f := m) (Finset.mem_univ i)).trans hN) he

namespace G018Pair

def item : ℝ → ℕ → Fin 15 → Prop := by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    let bound := fun (η : ℝ) (N : ℕ) (i : Fin 15) =>
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      if i.val ∈ ([0, 1, 7, 8, 9] : List ℕ) then
        ((t : ℝ) - η) * Θ N ≤ (total : ℝ)
      else (total : ℝ) ≤ ((t : ℝ) + η) * Θ N
    bound


def eventuallyItem (i : Fin 15) :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → item η N i

theorem parent_iff :
    (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      ∀ i : Fin 15,
        let total : ℕ := ∑ p ∈ P, term i (N - p)
        let t : ℚ := terms.getD i.val 0 / 1000000000
        if i.val ∈ ([0, 1, 7, 8, 9] : List ℕ) then
          ((t : ℝ) - η) * Θ N ≤ (total : ℝ)
        else (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) ↔ ∀ i, eventuallyItem i := by
  change (∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∀ i : Fin 15, item η N i) ↔ _
  constructor
  · intro h i η hη
    obtain ⟨M,hM⟩ := h η hη
    exact ⟨M,fun N hn he => hM N hn he i⟩
  · exact Conjectures.Goldbach.BuchstabPairbUniformThreshold

theorem all_indices :
    (∀ i, eventuallyItem i) ↔
    eventuallyItem 0 ∧
    eventuallyItem 1 ∧
    eventuallyItem 2 ∧
    eventuallyItem 3 ∧
    eventuallyItem 4 ∧
    eventuallyItem 5 ∧
    eventuallyItem 6 ∧
    eventuallyItem 7 ∧
    eventuallyItem 8 ∧
    eventuallyItem 9 ∧
    eventuallyItem 10 ∧
    eventuallyItem 11 ∧
    eventuallyItem 12 ∧
    eventuallyItem 13 ∧
    eventuallyItem 14 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14

end G018Pair

#print axioms G018Pair.parent_iff
#print axioms G018Pair.all_indices

example : G018Pair.eventuallyItem 0 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨0, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      ((t : ℝ) - η) * Θ N ≤ (total : ℝ)) := by rfl

example : G018Pair.eventuallyItem 1 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨1, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      ((t : ℝ) - η) * Θ N ≤ (total : ℝ)) := by rfl

example : G018Pair.eventuallyItem 2 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨2, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 3 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨3, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 4 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨4, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 5 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨5, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 6 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨6, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 7 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨7, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      ((t : ℝ) - η) * Θ N ≤ (total : ℝ)) := by rfl

example : G018Pair.eventuallyItem 8 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨8, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      ((t : ℝ) - η) * Θ N ≤ (total : ℝ)) := by rfl

example : G018Pair.eventuallyItem 9 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨9, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      ((t : ℝ) - η) * Θ N ≤ (total : ℝ)) := by rfl

example : G018Pair.eventuallyItem 10 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨10, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 11 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨11, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 12 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨12, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 13 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨13, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl

example : G018Pair.eventuallyItem 14 ↔ (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    let terms : List ℚ := [
        14036356315, 6876221295, 12534831573, 3512079689, 256983796,
        4239500250, 4083075582, 3096721005, 1995623481, 1820534256,
        768224705, 4258787679, 3140669227, 255300929, 479529321]
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let z (t : ℚ) : ℝ := (N : ℝ) ^ (t : ℝ)
      let sift (u : ℝ) (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u ≤ (p : ℝ)
      let siftStrict (u m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → u < p
      let α := z (2 / 25)
      let β := z (5 / 32)
      let σ := z (13 / 50)
      let a := (N : ℝ) ^ ((25 : ℝ) / 128)
      let b := (N : ℝ) ^ ((1 : ℝ) / 4)
      let c := (N : ℝ) ^ ((57 : ℝ) / 224)
      let d := (N : ℝ) ^ ((1 : ℝ) / 3)
      let term (i : Fin 15) (m : ℕ) : ℕ :=
        let P := m.primeFactors
        let countOne (lo hi : ℝ) :=
          (P.filter fun p : ℕ => lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ sift α (m / p)).card
        let countPairs (f : ℕ → ℕ → Prop) := ((P ×ˢ P).filter fun (p, q) => f p q).card
        let countQuads (f : ℕ → ℕ → ℕ → ℕ → Prop) :=
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((p, q), (r, s)) => f p q r s).card
        let siftPair (p q : ℕ) := sift α (m / (p * q))
        let siftPairStrict (p q : ℕ) := siftStrict q (m / (p * q))
        let siftQuad (p q r s : ℕ) := siftStrict q (m / (p * q * r * s))
        match i.val with
        | 0 => if sift α m then 1 else 0
        | 1 => if sift β m then 1 else 0
        | 2 => countOne α a
        | 3 => countOne a b
        | 4 => countOne b c
        | 5 => countOne c d
        | 6 => countOne a σ
        | 7 => countPairs fun p q => α ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) < β ∧ siftPair p q
        | 8 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ β ≤ (q : ℝ) ∧
            (q : ℝ) < a ∧ siftPair p q
        | 9 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < β ∧ a ≤ (q : ℝ) ∧
            (q : ℝ) < σ ∧ siftPair p q
        | 10 => countPairs fun p q => σ ≤ (p : ℝ) ∧ p < q ∧ p * q ^ 2 < N ∧ siftPairStrict p q
        | 11 => countPairs fun p q => α ≤ (p : ℝ) ∧ (p : ℝ) < d ∧ d ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ siftPairStrict p q
        | 12 => countPairs fun p q => β ≤ (p : ℝ) ∧ (p : ℝ) < σ ∧ σ ≤ (q : ℝ) ∧
            p * q ^ 2 < N ∧ sift (Real.sqrt ((N : ℝ) / ((p : ℝ) * (q : ℝ)))) (m / (p * q))
        | 13 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ r < s ∧
            (s : ℝ) < β ∧ siftQuad p q r s
        | 14 => countQuads fun p q r s => α ≤ (p : ℝ) ∧ p < q ∧ q < r ∧ (r : ℝ) < β ∧
            β ≤ (s : ℝ) ∧ (s : ℝ) < σ ∧ siftQuad p q r s
        | _ => 0
      let P := (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)
      let i : Fin 15 := ⟨14, by decide⟩
      let total : ℕ := ∑ p ∈ P, term i (N - p)
      let t : ℚ := terms.getD i.val 0 / 1000000000
      (total : ℝ) ≤ ((t : ℝ) + η) * Θ N) := by rfl
