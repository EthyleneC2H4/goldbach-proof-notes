import OptimalRayThreshold

example : (by
  classical
  exact ∀ B N : ℕ, 0 < B →
    let det := fun x y z : ℤ × ℤ × ℤ =>
      x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
        x.2.2*(y.1*z.2.1-y.2.1*z.1)
    let best := fun (f : ℕ → ℕ) (h : ℕ) =>
      0 < h ∧ ∀ t, f h * t ≤ f t * h
    ((∀ (V : Type) [Fintype V] (A : V → ℤ × ℤ × ℤ) (b : ℤ × ℤ × ℤ) (w x : V → ℕ),
      let act := fun y : V → ℕ => ∑ i, y i • A i
      let cost := fun y : V → ℕ => ∑ i, w i * y i
      (∃ i j k, det (A i) (A j) (A k) ≠ 0) ∧
        (∃ d : ℤ, 0 < d ∧ ∀ i j k, d ∣ det (A i) (A j) (A k) ∧
          |det (A i) (A j) (A k)| ≤ d * B) →
      act x = b →
      ∃ f : ℕ → ℕ,
        (∀ t : ℕ, (∃ y, act y = t • b ∧ cost y = f t) ∧
          ∀ y, act y = t • b → f t ≤ cost y) ∧
        (∃ h, h ≤ B ∧ best f h) ∧
        (∀ h, best f h → ∀ t ≥ N, f (t+h) = f t + f h)) ↔
      (B-1)*(B-2) ≤ N)) := Conjectures.Goldbach.OptimalRayThreshold

#print axioms Conjectures.Goldbach.PrimitiveGainDivisor
#print axioms RayCost.cross_det
#print axioms RayCost.dotSum
#print axioms RayCost.dotAct
#print axioms RayCost.closeRank
#print axioms RayCost.rankB
#print axioms RayCost.good_sub
#print axioms RayCost.smallest
#print axioms RayCost.minor_proj
#print axioms RayCost.mixed
#print axioms RayCost.proj_eq
#print axioms RayCost.proj_sum
#print axioms RayCost.proj_zero
#print axioms RayCost.dot_mul
#print axioms RayCost.gcd_bound
#print axioms RayCost.transfer
#print axioms RayCost.gain_lemma
#print axioms RayCost.small_zero
#print axioms RayCost.mem_res
#print axioms RayCost.minimal_bound
#print axioms RayCost.atom
#print axioms RayCost.gain_sum
#print axioms RayCost.select
#print axioms RayCost.count_pool
#print axioms RayCost.count_act
#print axioms RayCost.ray_piece
#print axioms RayCost.act_add
#print axioms RayCost.act_sub
#print axioms RayCost.act_mul
#print axioms IntegerCostShift.cost_add
#print axioms IntegerCostShift.cost_sub
#print axioms IntegerCostShift.cost_mul
#print axioms IntegerCostShift.finite_basis
#print axioms IntegerCostShift.periodic
#print axioms IntegerCostShift.result
#print axioms IntegerCostShift.mem_cheap
#print axioms IntegerCostShift.fresh_bound
#print axioms IntegerCostShift.same_residue
#print axioms IntegerCostShift.threshold
#print axioms IntegerCostShift.shorten
#print axioms IntegerCostShift.onset
#print axioms IntegerCostShift.all_periods
#print axioms RayCost.upper
#print axioms RayCost.shapes
#print axioms RayCost.det_bound
#print axioms RayCost.vec_first
#print axioms RayCost.unit_cost
#print axioms RayCost.unit_act
#print axioms RayCost.exclude
#print axioms RayCost.necessary
#print axioms Conjectures.Goldbach.OptimalRayThreshold
