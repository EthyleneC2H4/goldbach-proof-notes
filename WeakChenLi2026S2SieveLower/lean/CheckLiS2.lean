import LiS2Benchmark

example (hw : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let normalizedSieve : ℕ → ℝ := fun N =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
      (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
        (Classical.propDecidable (hasSurvived N (N - p))))
        1 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (9356847524533 / 750000000000 : ℝ) - ε ≤ normalizedSieve N)) (hband : LiS2.BandEstimate) : (by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    let sifted : ℕ → ℝ → Finset ℕ := fun N z =>
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((6533916/1000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := LiS2.transfer hw hband

example (g : ℝ) : LiS2.direct g (1/2) < LiS2.target :=
  LiS2.insufficient g (1/2) (by norm_num)
example (g : ℝ) : LiS2.direct g (4/7) < LiS2.target :=
  LiS2.insufficient g (4/7) (by norm_num)
example (g : ℝ) : LiS2.direct g (10927/20000) < LiS2.target :=
  LiS2.insufficient g (10927/20000) (by norm_num)

#print axioms LiS2.half
#print axioms LiS2.level_obstruction
#print axioms LiS2.above
#print axioms LiS2.buchstab
#print axioms LiS2.baseline
#print axioms LiS2.transfer
