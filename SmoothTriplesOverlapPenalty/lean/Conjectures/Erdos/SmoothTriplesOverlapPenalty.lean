import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Problem and square-completion hint by lXiaoSel1.
-- OpenAI Codex assisted with this proof.

theorem Conjectures.Erdos.SmoothTriplesOverlapPenalty : (by
  classical
  exact
    ∀ (H : ℕ) (z x : ℕ → ℝ),
    (∀ i, |z i| ≤ 1/2) → (∀ i, 0 ≤ x i) → (∀ i, 1/2 - 2*x i ≤ z i) →
    let I := Finset.range H
    let U := fun i => z (i+1) * z (i+2)
    let V := fun i => z i + z (i+3)
    let a := fun i => max 0 (3/28 - x (i+1) - x (i+2))
    (4:ℝ)/7 * |∑ i ∈ I, z i * U i| ≤
      (∑ i ∈ I, ((U i)^2 + (V i)^2/49 - (a i)^2)) + 1/14) := by
  classical
  intro H z x hz hx hl I U V a
  let T := fun i => z i * U i
  let F := fun i => (U i)^2 + (V i)^2/49 - (a i)^2
  have ht (i : ℕ) : |T i| ≤ 1/8 := by
    unfold T U
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (1/2) * ((1/2) * (1/2)) :=
        mul_le_mul (hz i) (mul_le_mul (hz _) (hz _) (abs_nonneg _) (by norm_num))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = _ := by norm_num
  have loc (i : ℕ) : (2/7)*(T i + T (i+1)) ≤ F i ∧
      -(2/7)*(T i + T (i+1)) ≤ F i := by
    have hv : -1 ≤ V i ∧ V i ≤ 1 := by
      unfold V
      constructor <;> linarith [(abs_le.mp (hz i)).1,(abs_le.mp (hz i)).2,
        (abs_le.mp (hz (i+3))).1,(abs_le.mp (hz (i+3))).2]
    have sq : (a i)^2 ≤ (U i - V i/7)^2 ∧ (a i)^2 ≤ (U i + V i/7)^2 := by
      unfold a
      by_cases h : 0 ≤ (3:ℝ)/28 - x (i+1) - x (i+2)
      · rw [max_eq_right h]
        have hg : 1/4 - x (i+1) - x (i+2) ≤ U i := by
          unfold U
          have h₁ : 0 ≤ 1/2 - 2*x (i+1) := by linarith [hx (i+2)]
          have h₂ : 0 ≤ 1/2 - 2*x (i+2) := by linarith [hx (i+1)]
          have h₃ := mul_le_mul (hl (i+1)) (hl (i+2)) h₂ (h₁.trans (hl _))
          linarith only [h₃,mul_nonneg (hx (i+1)) (hx (i+2))]
        constructor <;> apply pow_le_pow_left₀ h <;> linarith [hv.1,hv.2]
      · rw [max_eq_left (le_of_not_ge h),zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact ⟨sq_nonneg _,sq_nonneg _⟩
    have he : T i + T (i+1) = U i * V i := by
      unfold T U V
      ring
    rw [he]
    unfold F
    constructor <;> linarith only [sq.1,sq.2]
  have hp := Finset.sum_le_sum (s := I) (fun i _ => (loc i).1)
  have hn := Finset.sum_le_sum (s := I) (fun i _ => (loc i).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hp hn
  have hshift : (∑ i ∈ I, T i) + T H = (∑ i ∈ I, T (i+1)) + T 0 :=
    (Finset.sum_range_succ T H).symm.trans (Finset.sum_range_succ' T H)
  change (4:ℝ)/7 * |∑ i ∈ I, T i| ≤ (∑ i ∈ I, F i) + 1/14
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4/7),← abs_mul,abs_le]
  constructor <;> linarith only [hp,hn,hshift,(abs_le.mp (ht 0)).1,
    (abs_le.mp (ht 0)).2,(abs_le.mp (ht H)).1,(abs_le.mp (ht H)).2]
