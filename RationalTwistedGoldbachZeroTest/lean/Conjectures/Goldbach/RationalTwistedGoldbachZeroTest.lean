import Mathlib
import Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs

-- Use the verified prime-logarithm theorem of olivershould, adapted from OpenAI/math.
open MvPolynomial in
theorem Conjectures.Goldbach.RationalTwistedGoldbachZeroTest : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    ∀ n d : ℕ, 0 < d → ∀ a : ℤ,
      let P := (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)
      let z := fun p : ℕ => e ((a:ℝ)*p/d)
      let F := ∑ p ∈ P, z p * (Real.log p:ℂ) * (Real.log (n-p:ℕ):ℂ)
      (F=0 ↔ ∀ p ∈ P, p ≠ n-p ∧ z p + z (n-p) = 0) ∧
      (Odd d → (F ≠ 0 ↔ P.Nonempty))) := by
  have hind := Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs
  classical
  intro e n d hd a P z F
  have hz (p : ℕ) : z p ^ d = 1 := by
    dsimp only [z, e]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨a * (p : ℤ), ?_⟩
    push_cast
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  have rev (p : ℕ) (hp : p ∈ P) : n-p ∈ P := by
    obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.two_le, Nat.sub_le _ _⟩, h2,
      by rwa [Nat.sub_sub_self hle]⟩
  have twice (p : ℕ) (hp : p ∈ P) : n-(n-p) = p :=
    Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  -- Once the polynomial vanishes at the prime logarithms it vanishes
  -- for any assignment of values to the primes.
  have specialize (hf : F = 0) (v : ℕ → ℂ) :
      ∑ p ∈ P, z p * v p * v (n-p) = 0 := by
    let R := algebraicClosure ℚ ℂ
    let phaseCoeff (p : ℕ) : R := ⟨z p, by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow hd
      rw [hz]
      exact isAlgebraic_one⟩
    let idx (p : ℕ) : Option Nat.Primes := if h : p.Prime then some ⟨p,h⟩ else none
    let f : MvPolynomial (Option Nat.Primes) R :=
      ∑ p ∈ P, C (phaseCoeff p) * X (idx p) * X (idx (n-p))
    have ev (w : Option Nat.Primes → ℂ) :
        aeval w f = ∑ p ∈ P, z p * w (idx p) * w (idx (n-p)) := by
      simp only [f, map_sum, map_mul, aeval_C, aeval_X]
      rfl
    have hv : f = 0 := by
      apply hind.eq_zero_of_aeval_eq_zero
      rw [ev]
      refine Eq.trans ?_ hf
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      simp only [idx, dite_eq_left h1, dite_eq_left h2, Option.elim]
    let w := fun i : Option Nat.Primes => i.elim 0 (fun p => v p.val)
    have he := ev w
    rw [hv,map_zero] at he
    refine Eq.trans ?_ he.symm
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    simp only [w, idx, dite_eq_left h1, dite_eq_left h2, Option.elim]
  have crit : F = 0 ↔ ∀ p ∈ P, p ≠ n-p ∧ z p + z (n-p) = 0 := by
    constructor
    · intro hf p hp
      let v := fun r : ℕ => if r=p ∨ r=n-p then (1:ℂ) else 0
      have h := specialize hf v
      have sub : ({p,n-p} : Finset ℕ) ⊆ P := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact hp
        · exact rev _ hp
      have hr : ∑ r ∈ ({p,n-p} : Finset ℕ), z r * v r * v (n-r) = 0 := by
        refine (Finset.sum_subset sub ?_).trans h
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp [v,hi]
      by_cases hne : p = n-p
      · have hsingle : ({p,n-p} : Finset ℕ) = {p} := by rw [← hne, Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        rw [hsingle, Finset.sum_singleton] at hr
        have hz0 : z p ≠ 0 := Complex.exp_ne_zero _
        exact (hz0 (by simpa [v] using hr)).elim
      · refine ⟨hne,?_⟩
        rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, twice p hp] at hr
        simpa [v] using hr
    · intro h
      apply Finset.sum_involution (fun p _ => n-p)
      · intro p hp
        rw [twice p hp, eq_neg_of_add_eq_zero_left (h p hp).2]
        ring
      · intro p hp _
        exact (h p hp).1.symm
      · exact rev
      · exact twice
  refine ⟨crit, ?_⟩
  intro odd
  constructor
  · intro hf
    by_contra he
    exact hf (crit.mpr (fun p hp => (he ⟨p,hp⟩).elim))
  · rintro ⟨p,hp⟩ hf
    have eq := eq_neg_of_add_eq_zero_left ((crit.mp hf p hp).2)
    have hu := hz p
    rw [eq, odd.neg_pow, hz] at hu
    norm_num at hu
