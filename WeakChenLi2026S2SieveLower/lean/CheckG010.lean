import LiS2Direct
import LiS2Geometry

example (hh : LiS2.Direct.Tail58) : (by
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
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := LiS2.Direct.from_tail58 hh
example : (by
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
      ((589731252/100000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := LiS2.s2_explicit
example : (by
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
      ((8 * Real.log (209 / 100) : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := LiS2.s2_limit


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

#print axioms LiS2.firstAt_card
#print axioms LiS2.upper_AP
#print axioms LiS2.total_modulus
#print axioms LiS2.loss_bound
#print axioms LiS2.from_AP

#print axioms LiS2.gamma_factor
#print axioms LiS2.cost_test
#print axioms LiS2.profile_cost
#print axioms LiS2.low_uniform
#print axioms LiS2.low_part
#print axioms LiS2.from_high
#print axioms LiS2.rosser_bounds
#print axioms LiS2.concrete_valid
#print axioms LiS2.concrete_low
#print axioms LiS2.row_bounds
#print axioms LiS2.row_by_mark
#print axioms LiS2.four_terms
#print axioms LiS2.from_four
#print axioms LiS2.stages_small
#print axioms LiS2.reduce_four
#print axioms LiS2.from_marked
#print axioms LiS2.moving_density
#print axioms LiS2.box_limit
#print axioms LiS2.stage_model
#print axioms LiS2.mass_estimate
#print axioms LiS2.from_remaining
#print axioms LiS2.Direct.profile_low
#print axioms LiS2.Direct.lower_density
#print axioms LiS2.Direct.main_lower
#print axioms LiS2.Direct.mass_plus_tail
#print axioms LiS2.Direct.below_half
#print axioms LiS2.Direct.half_limit
#print axioms LiS2.Direct.explicit_lower
#print axioms LiS2.Direct.endpoint
#print axioms LiS2.Direct.margin58
#print axioms LiS2.Direct.from_tail58
#print axioms LiS2.s2_limit
#print axioms LiS2.s2_explicit
#print axioms LiS2.Geometry.one_le
#print axioms LiS2.Geometry.two_le
#print axioms LiS2.Geometry.three_le
#print axioms LiS2.Geometry.one_room
#print axioms LiS2.Geometry.two_room
#print axioms LiS2.Geometry.three_room
#print axioms LiS2.Geometry.tail_room
#print axioms LiS2.Geometry.old_cut_fails
