import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
A finite certificate for the initial band in BKLNW Table 8.
Successive stretches have exactly one million equal subintervals.
All abscissae are explicit rational numbers. Exact real arguments
are needed only at the two ends of each subinterval.
Original proof and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Grid
noncomputable section
open Chebyshev

def center (i : ℕ) : ℝ := 480000000^2 * ((1017:ℝ)/1000)^i
def point (i j : ℕ) : ℝ := center i * (1+17*(j:ℝ)/10^9)
def Good (x : ℝ) : Prop := |psi ⌊x⌋₊ - x| ≤ 2/10^9 * x
def At (x : ℝ) : Prop := |psi x - x| < 193378/10^13 * x

def Certificate : Prop :=
  ∀ i < 224, ∀ j < 1000000, Good (point i j) ∧ Good (point i (j+1))

lemma pos (i : ℕ) : 0 < center i := by unfold center; positivity
lemma right_end (i : ℕ) : point i 1000000 = center (i+1) := by
  unfold point center
  rw [pow_succ]
  push_cast
  ring
lemma left_end (i : ℕ) : point i 0 = center i := by simp [point]
lemma leftmost : center 0 = 480000000^2 := by simp [center]

lemma step_size (i j : ℕ) :
    point i j ≤ point i (j+1) ∧
    point i (j+1) ≤ (1+17/10^9)*point i j := by
  have hp := pos i
  have hx := mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) j)
  unfold point
  push_cast
  constructor <;> linarith only [hp,hx]

lemma between {x a b : ℝ} (ha : Good a) (hb : Good b)
    (hp : 0 < a) (hl : a ≤ x) (hu : x ≤ b) (hs : b ≤ (1+17/10^9)*a) : At x := by
  have h₁ := psi_mono hl
  have h₂ := psi_mono hu
  unfold Good at ha hb
  rw [← psi_eq_psi_coe_floor] at ha hb
  exact abs_lt.mpr (by
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,h₁,h₂,hp,hl,hu,hs])

lemma span (a : ℕ → ℝ) (T : ℕ) (h : ∀ j < T, ∀ x : ℝ, a j ≤ x → x ≤ a (j+1) → At x)
    (ht : 0 < T) : ∀ x : ℝ, a 0 ≤ x → x ≤ a T → At x := by
  induction T with
  | zero => omega
  | succ m ih =>
    intro x hx hy
    by_cases ht : a m ≤ x
    · exact h m (by omega) x ht hy
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · contradiction
    exact ih (fun i hi => h i (by omega)) hm x hx (le_of_not_ge ht)

lemma covered (h : Certificate) : ∀ x : ℝ, center 0 ≤ x → x ≤ center 224 → At x := by
  apply span center 224 _ (by decide)
  intro i hi x hx hy
  rw [← left_end] at hx
  rw [← right_end] at hy
  refine span (point i) 1000000 ?_ (by decide) x hx hy
  intro j hj y hl hu
  have hp := pos i
  exact between (h i hi j hj).1 (h i hi j hj).2 (by unfold point; positivity)
    hl hu (step_size i j).2

lemma last_values :
    (3156000000:ℝ)^2 ≤ center 224 ∧ center 224 ≤ (10240000000000000000:ℝ) := by
  norm_num [center]

lemma point_pos (i j : ℕ) : 0 < point i j := by
  have := pos i
  unfold point
  positivity

/-- Avoid all square roots at the sample points. -/
def Samples := ∀ i < 224, ∀ j < 1000000, Good (point i j)

lemma all_from_samples (h : Samples) (h' : Good (center 224)) : Certificate := by
  intro i hi j hj
  refine ⟨h i hi j hj,?_⟩
  by_cases hj' : j+1 < 1000000
  · exact h i hi (j+1) hj'
  rw [show j+1 = 1000000 by omega,right_end]
  by_cases hi' : i+1 < 224
  · rw [← left_end];exact h (i+1) hi' 0 (by decide)
  rwa [show i+1 = 224 by omega]

lemma monotone_center : Monotone center := by
  apply monotone_nat_of_le_succ
  intro i
  unfold center
  rw [pow_succ _ i,← mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  norm_num

lemma bounded (i j : ℕ) (hi : i < 224) (hj : j ≤ 1000000) :
    480000000^2 ≤ point i j ∧ point i j ≤ 10240000000000000000 := by
  have ht : Monotone (point i) := monotone_nat_of_le_succ (fun a => (step_size i a).1)
  constructor
  · rw [← leftmost]
    have := ht (Nat.zero_le j)
    rw [left_end] at this
    exact (monotone_center (Nat.zero_le i)).trans this
  have := ht hj
  rw [right_end] at this
  exact this.trans ((monotone_center hi).trans last_values.2)

lemma enough_of_subunit (x : ℝ) (hp : 480000000^2 ≤ x)
    (h : |x - psi x| ≤ 0.96*Real.sqrt x) : Good x := by
  have hh : 0 < x := by linarith
  have hy := Real.sq_sqrt hh.le
  have h0 : 480000000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hp
  unfold Good
  rw [← psi_eq_psi_coe_floor,abs_sub_comm]
  refine h.trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr h0) (Real.sqrt_nonneg x)]

theorem from_subunit (h : ∀ x : ℝ, 480000000^2 ≤ x → x ≤ 10240000000000000000 →
    |x - psi x| ≤ 0.96*Real.sqrt x) : Certificate := by
  intro i hi j hj
  have hv (t : ℕ) (ht : t ≤ 1000000) : Good (point i t) := by
    obtain ⟨ha,hb⟩ := bounded i t hi ht
    exact enough_of_subunit _ ha (h _ ha hb)
  exact ⟨hv j hj.le,hv (j+1) hj⟩

#print axioms G018Grid.between
#print axioms G018Grid.covered
#print axioms G018Grid.last_values
#print axioms G018Grid.all_from_samples
#print axioms G018Grid.from_subunit

end
end G018Grid
