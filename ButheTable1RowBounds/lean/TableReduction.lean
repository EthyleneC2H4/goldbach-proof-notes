import Mathlib
import Conjectures.Goldbach.ButheT1JumpEndpointIff
namespace G018Buthe

def rows : List (ℕ × ℤ × ℤ) := [
    (10000000000, -77, 85),
    (20000000000, -75, 64),
    (40000000000, -73, 80),
    (80000000000, -80, 86),
    (160000000000, -88, 68),
    (320000000000, -88, 78),
    (640000000000, -66, 74),
    (1000000000000, -80, 81),
    (2000000000000, -79, 76),
    (4000000000000, -73, 73),
    (8000000000000, -80, 76),
    (16000000000000, -80, 68),
    (32000000000000, -67, 93),
    (64000000000000, -78, 77),
    (100000000000000, -79, 72),
    (200000000000000, -60, 76),
    (400000000000000, -65, 73),
    (800000000000000, -81, 88),
    (1600000000000000, -66, 86),
    (3200000000000000, -74, 86),
    (6400000000000000, -73, 66),
    (10000000000000000, -88, 74),
    (20000000000000000, -87, 70),
    (40000000000000000, -65, 73),
    (80000000000000000, -82, 77),
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)]

theorem row_count : rows.length = 31 := by decide

private theorem rows_pos : ∀ r ∈ rows, 0 < r.1 := by
  have hw : rows.all (fun r => decide (0 < r.1)) = true := by decide
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp hw r hr)

-- All logarithms and square roots below have positive integer arguments.
def check (X : ℕ) (l h : ℝ) : Prop :=
    (∀ m ∈ Finset.Icc X (2*X), m = X ∨ IsPrimePow m →
      l ≤ ((m:ℝ) - Real.log (Nat.lcmUpto m)) / Real.sqrt m) ∧
    (∀ m ∈ Finset.Ico X (2*X), m+1 = 2*X ∨ IsPrimePow (m+1) →
      ((m:ℝ) + 1 - Real.log (Nat.lcmUpto m)) / Real.sqrt ((m:ℝ)+1) ≤ h)

theorem row_iff (X : ℕ) (l h : ℝ) (hx : 0 < X) :
    (∀ t : ℝ, (X : ℝ) ≤ t → t ≤ 2 * (X : ℝ) →
      l ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ h) ↔ check X l h := by
  rw [Conjectures.Goldbach.ButheT1JumpEndpointIff X l h hx]
  simp only [check, Finset.mem_Icc, Finset.mem_Ico, and_imp,
    ArithmeticFunction.vonMangoldt_ne_zero_iff, Chebyshev.psi_eq_log_lcmUpto]
  constructor
  · exact fun ⟨a,b,_⟩ => ⟨a,b⟩
  rintro ⟨a,b⟩
  refine ⟨a,b,?_⟩
  -- The value at 2X is bounded by the preceding left limit even if 2X is a jump.
  have ht := b (2*X-1) (by omega) (by omega) (Or.inl (by omega))
  rw [← Chebyshev.psi_eq_log_lcmUpto] at ht
  have H : ((2*X-1:ℕ) : ℝ) + 1 = 2 * (X:ℝ) := by
    exact_mod_cast (show 2*X-1+1 = 2*X by omega)
  rw [H] at ht
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub_left (Chebyshev.psi_mono (show ((2*X-1:ℕ):ℝ) ≤ 2*(X:ℝ) by linarith)) _)
    (Real.sqrt_nonneg _)) ht

-- This equivalence preserves the complete list and the original real quantifiers.
theorem table_iff :
    (let rows : List (ℕ × ℤ × ℤ) := [
    (10000000000, -77, 85),
    (20000000000, -75, 64),
    (40000000000, -73, 80),
    (80000000000, -80, 86),
    (160000000000, -88, 68),
    (320000000000, -88, 78),
    (640000000000, -66, 74),
    (1000000000000, -80, 81),
    (2000000000000, -79, 76),
    (4000000000000, -73, 73),
    (8000000000000, -80, 76),
    (16000000000000, -80, 68),
    (32000000000000, -67, 93),
    (64000000000000, -78, 77),
    (100000000000000, -79, 72),
    (200000000000000, -60, 76),
    (400000000000000, -65, 73),
    (800000000000000, -81, 88),
    (1600000000000000, -66, 86),
    (3200000000000000, -74, 86),
    (6400000000000000, -73, 66),
    (10000000000000000, -88, 74),
    (20000000000000000, -87, 70),
    (40000000000000000, -65, 73),
    (80000000000000000, -82, 77),
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)]
  ∀ r ∈ rows, ∀ t : ℝ, (r.1 : ℝ) ≤ t → t ≤ 2 * (r.1 : ℝ) →
    (r.2.1 : ℝ) / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ (r.2.2 : ℝ) / 100) ↔
    ∀ r ∈ rows, check r.1 ((r.2.1 : ℝ)/100) ((r.2.2 : ℝ)/100) := by
  constructor
  · intro h r hr
    exact (row_iff _ _ _ (rows_pos r hr)).mp (h r hr)
  · intro h _ r hr
    exact (row_iff _ _ _ (rows_pos r hr)).mpr (h r hr)

end G018Buthe
