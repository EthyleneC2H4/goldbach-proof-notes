import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy

example : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let E := ∑ t ∈ Finset.range (2*N+1), (((S.filter fun x => x ≤ t ∧ t-x ∈ S).card:ℝ)^2)
    E*L^7 ≤ (N:ℝ)^3) := Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy
#print axioms Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy

theorem PairEnergyAllN : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let E := ∑ t ∈ Finset.range (2*N+1), (((S.filter fun x => x ≤ t ∧ t-x ∈ S).card:ℝ)^2)
    E*L^7 ≤ (N:ℝ)^3) := by
  classical
  obtain ⟨N₀,h⟩ := Filter.eventually_atTop.mp PairSieve.estimate
  exact ⟨N₀,fun N hN => h N hN⟩

#print axioms PairEnergyAllN
