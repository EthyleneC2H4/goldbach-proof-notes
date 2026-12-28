import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Arc
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Grid

-- SPDX-License-Identifier: Apache-2.0
-- Independent local solution following lXiaoSel1's brief, with stronger density.
-- The tools from quietsmile, jq-qin and qubyyang are credited in Arc and Fourier.

-- We keep the stronger estimate independently accessible.
theorem SparseGrid.ten_thousand {h : ℕ} (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ)
    (hh : 0 < h) (hp : ∀ i, 150000 < h / Nat.gcd h (a i))
    (color : Fin 11 → Fin 3) (hs : Function.Surjective color)
    (hd : ∀ i j : Fin 11, color i ≠ color j → ∀ k m : ℤ,
      0 < k.natAbs → k.natAbs ≤ 378 → 0 < m.natAbs → m.natAbs ≤ 378 →
      ¬ ((h : ℤ) ∣ k * (a i:ℤ) + m * (a j:ℤ))) :
    h < 10000 * ((Finset.range h).filter (SparseGrid.Good (SparseGrid.point h a φ))).card :=
  SparseGrid.density GridArcProof.supplied a φ hh hp color hs hd

theorem Conjectures.LonelyRunner.SparseElevenBinaryGrid : (by
  classical
  exact ∀ (h : ℕ) (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ),
    0 < h → (∀ i, 150000 < h / Nat.gcd h (a i)) →
    let x : Fin 11 → ℕ → ℚ := fun i j =>
      Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
    let sparse : Prop := ∃ color : Fin 11 → Fin 3, Function.Surjective color ∧
      ∀ i j : Fin 11, color i ≠ color j → ∀ p q : ℤ,
        0 < p.natAbs → p.natAbs ≤ 378 → 0 < q.natAbs → q.natAbs ≤ 378 →
        ¬ ((h : ℤ) ∣ p * (a i : ℤ) + q * (a j : ℤ))
    let b := Nat.log 2 (h - 1) + 1
    let M := 2000000 * b
    let key : ℕ → Fin 11 → ℤ := fun j i => ⌊(M : ℚ) * x i j⌋
    let R : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0}
      (fun k A =>
        let C := A ∪ A.image (fun j => (j + 2 ^ k) % h)
        C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t))
    sparse →
      h < 125000 * ((Finset.range h).filter (fun j =>
        ∀ i : Fin 11, (50001 : ℚ) / 1000000 < x i j ∧
          x i j < (949999 : ℚ) / 1000000)).card ∧
      (∀ k ≤ b, (R k).card ≤ M ^ 11 ∧ R k ⊆ Finset.range h) ∧
      ∃ j ∈ R b, ∀ i : Fin 11, (1 : ℚ) / 20 < x i j ∧ x i j < (19 : ℚ) / 20) := by
  classical
  intro h a φ hh hp x sparse b M key R hs
  obtain ⟨color,hc,hd⟩ := hs
  have hgood := SparseGrid.ten_thousand a φ hh hp color hc hd
  refine ⟨?_,SparseGrid.compressed a φ hh hgood⟩
  change h < 125000 * ((Finset.range h).filter (SparseGrid.Good (SparseGrid.point h a φ))).card
  omega
