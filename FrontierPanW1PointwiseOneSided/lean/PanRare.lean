import PanEndpoint
import DensityTransfer

/-!
A single sparse exceptional set for the lower bound for ordered prime pairs
and for the whole Pan W1 family with δ bounded below by a positive constant.
The analytic assumption in this file is Dirichlet GRH. The statements below
do not require any asymptotic formula on a possible exceptional set.
Developed with OpenAI GPT-6 and Codex.
-/

namespace G018Near
open Filter Goldbach.SingleN G018Pan
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {r σ : ℝ} {N : ℕ}

lemma logs {u : ℝ} (hu : 0 < u) (hs : 0 < σ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.log n^k ≤ u*(n:ℝ)^σ := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).bound hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have h' : |Real.log n^(k:ℝ)| ≤ u*|(n:ℝ)^σ| := hn
  rw [Real.rpow_natCast, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h'
  exact h'

theorem simultaneous (hA : MajorControl) (hr : 0 < r) (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, r*n ≤ rN n → ∀ δ : ℝ, σ ≤ δ →
      2*target n δ ≤ refMain (cut δ n) n - panT (cut δ n) n := by
  obtain ⟨C,hC,hf⟩ := hA
  filter_upwards [eventually_ge_atTop 2,logs (by positivity : 0 < r/(2*C)) hs 3,
    logs (by positivity : 0<r/4) hs 4] with n hn h₁ h₂ hlarge δ hd
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hge : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hc : (n:ℝ)^σ ≤ (n:ℝ)^δ := Real.rpow_le_rpow_of_exponent_le hge hd
  have h₃ : C * Real.log n^3 + 2*Real.log n^4 ≤ r*(n:ℝ)^δ := by
    have h₄ := (mul_le_mul_of_nonneg_left h₁ hC.le)
    rw [← mul_assoc, show C*(r/(2*C)) = r/2 by field_simp] at h₄
    linarith only [h₄,h₂,mul_le_mul_of_nonneg_left hc hr.le]
  have hsum := mul_le_mul_of_nonneg_right h₃
    (by positivity : 0 ≤ (n:ℝ)^(1-δ))
  rw [mul_assoc r, ← Real.rpow_add hp,show δ+(1-δ)=1 by ring,Real.rpow_one] at hsum
  have hh := (abs_le.mp (hf δ n hn)).2
  unfold target
  linarith only [hsum,hlarge,hh]

theorem dense (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, r*n ≤ rN n →
      r/2*n ≤ ((pairs n).card:ℝ)*Real.log n^2 := by
  filter_upwards [logs (by positivity : 0 < r/6) (by norm_num : (0:ℝ)<1/2) 1]
    with n h hlarge
  rw [pow_one,← Real.sqrt_eq_rpow] at h
  have hv := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (n:ℝ))
  rw [← mul_assoc,mul_right_comm,Real.mul_self_sqrt (by positivity)] at hv
  refine le_trans ?_ (weighted_pairs n)
  linarith only [hv,hlarge,(G018Sharp.one_log n).2,
    mul_nonneg (Real.sqrt_nonneg n) (Real.log_natCast_nonneg n)]

theorem split_at (hA : MajorControl) (hr : 0 < r) :
    W ↔ ∀ᶠ n : ℕ in atTop, Even n → rN n ≤ r*n → Real.sqrt n*Real.log n^4 ≤ rN n := by
  rw [half_iff hA]
  constructor
  · intro hw
    filter_upwards [hw] with n hn he _
    exact hn he
  · intro hall
    filter_upwards [hall,simultaneous hA hr (by norm_num : (0:ℝ)<1/2)]
      with n hn ht he
    rcases le_total (rN n) (r*n) with h|h
    · exact hn he h
    have hz := ht h (1/2) le_rfl
    rw [half_cut,half_pair,half_target] at hz
    linarith only [hz, mul_nonneg (Real.sqrt_nonneg n) (by positivity : 0 ≤ Real.log n^4)]

end
end G018Near

open Filter Goldbach.SingleN G018Pan
open scoped Classical

theorem G018Near.major_result (h : Line) :
    ∃ r : ℝ, 0 < r ∧ G018Density.Scarce r ∧
      (∀ σ : ℝ, 0 < σ → ∀ᶠ n : ℕ in atTop, Even n → ¬G018Density.low r n →
        r/2*n ≤ ((pairs n).card:ℝ)*Real.log n^2 ∧
        ∀ δ : ℝ, σ ≤ δ → 2*target n δ ≤ refMain (cut δ n) n - panT (cut δ n) n) ∧
      (W ↔ ∀ᶠ n : ℕ in atTop, Even n → rN n ≤ r*n →
        Real.sqrt n*Real.log n^4 ≤ rN n) := by
  obtain ⟨r,hr,hs⟩ := G018Density.density h
  have hc := pan_control h
  refine ⟨r,hr,hs,?_, G018Near.split_at hc hr⟩
  intro σ hσ
  filter_upwards [G018Near.dense hr,G018Near.simultaneous hc hr hσ] with n hd ht he hn
  have hw : r*n ≤ rN n := le_of_lt (lt_of_not_ge (fun ha => hn ⟨Nat.even_iff.mp he,ha⟩))
  exact ⟨hd hw,ht hw⟩

#print axioms G018Near.logs
#print axioms G018Near.dense
#print axioms G018Near.simultaneous
#print axioms G018Near.split_at
#print axioms G018Near.major_result
