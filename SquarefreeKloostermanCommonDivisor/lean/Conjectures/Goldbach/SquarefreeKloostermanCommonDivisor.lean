import Conjectures.SieveParity.KloostermanGeneralWeilBound

theorem Conjectures.Goldbach.SquarefreeKloostermanCommonDivisor : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    ∀ n : ℕ, 1 < n → Squarefree n → ∀ h k : ℕ,
      let U := (Finset.range n).filter fun x => Nat.Coprime x n
      let K := ∑ x ∈ U, e (((h*x+k*((Nat.gcdA x n) % (n:ℤ)).toNat : ℕ) : ℝ)/n)
      ‖K‖^4 ≤ (16:ℝ)^n.primeFactors.card * (n:ℝ)^3 * Nat.gcd n (Nat.gcd h k)) := by
  classical
  intro e n hn hs h k U K
  have hpos : 0 < n := by omega
  let : NeZero n := ⟨hpos.ne'⟩
  let d := Nat.gcd n (Nat.gcd h k)
  have hWeil := Conjectures.SieveParity.KloostermanGeneralWeilBound n h k (by omega)
  dsimp only at hWeil
  simp only [dite_eq_right hpos.ne', Nat.gcd_comm (Nat.gcd h k) n] at hWeil
  have hi (u : (ZMod n)ˣ) :
      ((Nat.gcdA (u : ZMod n).val n) % (n : ℤ)).toNat = ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val := by
    rw [← ZMod.inv_coe_unit, ← ZMod.val_intCast, Int.toNat_natCast]
    have aux (m : ℕ) [NeZero m] (z : ZMod m) :
        ((Nat.gcdA z.val m : ℤ) : ZMod m) = z⁻¹ := by
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => rfl
    rw [aux]
  have hK : ‖K‖ ≤ (n.divisors.card : ℝ) * Real.sqrt ((d : ℝ) * n) := by
    refine le_trans (le_of_eq (congrArg (fun v : ℂ => ‖v‖) ?_)) hWeil
    symm
    refine Finset.sum_bij' (fun u _ => (u : ZMod n).val)
      (fun x hx => ZMod.unitOfCoprime x (Finset.mem_filter.mp hx).2)
      (fun u _ => Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩)
      (fun x _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u _
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro x hx
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)]
    · intro u _
      dsimp only [e]
      rw [hi]
      congr 1
      push_cast
      ring
  have hc : n.divisors.card = 2 ^ n.primeFactors.card := by
    rw [Nat.card_divisors hpos.ne']
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := by
        refine Finset.prod_congr rfl ?_
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree hs (Nat.mem_primeFactors.mp hp).1
          (Nat.mem_primeFactors.mp hp).2.1]
      _ = _ := by simp
  have hd : (d : ℝ) ≤ n := by exact_mod_cast Nat.gcd_le_left (Nat.gcd h k) hpos
  calc
    _ ≤ ((n.divisors.card : ℝ) * Real.sqrt ((d : ℝ) * n)) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hK _
    _ = (16 : ℝ)^n.primeFactors.card * (n:ℝ)^2 * d * d := by
      rw [mul_pow, hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
        Nat.mul_comm n.primeFactors.card, pow_mul, show (4:ℕ) = 2*2 by decide,
        pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
    _ ≤ (16:ℝ)^n.primeFactors.card * (n:ℝ)^2 * d * n :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (16:ℝ)^n.primeFactors.card * (n:ℝ)^3 * d := by ring
