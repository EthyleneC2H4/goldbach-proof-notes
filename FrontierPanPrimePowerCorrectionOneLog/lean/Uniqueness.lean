import FrontierPanPrimePowerCorrectionOneLog
/-! The strict finite and continuous estimates localize the unique maximum to 361.
Written with OpenAI GPT-6 and Codex. -/

namespace G018Sharp
open Chebyshev Finset
noncomputable section
variable {x : ℝ}
def StrictGuard (j : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ⌊Real.sqrt x⌋₊ = j →
    x ≠ 361 → psi x - theta x < best * Real.sqrt x

def strictTest (a t b c : ℕ) : Bool :=
  decide ((t+1)^2 ≤ (b+1)^3 ∧ (t+1)^2 ≤ (c+1)^5 ∧
    (L t * L b * L c)^19 ≤ peak^a ∧ ((L t * L b * L c)^19 = peak^a → a=19))

lemma sharp_cell (a t b c : ℕ) (h : strictTest a t b c = true) : Span StrictGuard a t := by
  rw [strictTest,decide_eq_true_eq] at h
  obtain ⟨hb,hc,hs,hu⟩ := h
  intro j hlo hhi x hx he hne
  have hlow : (a:ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hlo).trans
    (by rw [← he];exact Nat.floor_le (Real.sqrt_nonneg x))
  have ht : Real.sqrt x < (t:ℝ)+1 := by
    have hh : ⌊Real.sqrt x⌋₊ < t+1 := by omega
    have hg := (Nat.floor_lt (Real.sqrt_nonneg x)).mp hh
    push_cast at hg
    exact hg
  have hx₂ : x < ((t:ℝ)+1)^2 := by
    exact (Real.sq_sqrt hx).symm.trans_lt (pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) (by decide))
  have hx₃ : x < ((b:ℝ)+1)^3 := hx₂.trans_le (by exact_mod_cast hb)
  have hx₅ : x < ((c:ℝ)+1)^5 := hx₂.trans_le (by exact_mod_cast hc)
  have hroot := add_le_add
    (add_le_add (root_bound (by decide : 0<2) hx hx₂) (root_bound (by decide : 0<3) hx hx₃))
    (root_bound (by decide : 0<5) hx hx₅)
  have h1 : (0:ℝ)<L t := by exact_mod_cast L_pos _
  have h2 : (0:ℝ)<L b := by exact_mod_cast L_pos _
  have h3 : (0:ℝ)<L c := by exact_mod_cast L_pos _
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at ha
  have hg := Real.log_le_log (by positivity) ha
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne'] at hg
  have hp : 0 ≤ Real.log (peak:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr peak_pos)
  norm_num only [Nat.cast_ofNat] at hg hroot
  simp only [one_div] at hroot
  refine (psi_sub_theta_le_psi_add_psi_add_psi x).trans_lt (hroot.trans_lt ?_)
  rw [best]
  rcases hs.lt_or_eq with hh|hh
  · have hl := Nat.cast_lt (α:=ℝ) |>.mpr hh
    push_cast at hl
    have he' := Real.log_lt_log (by positivity) hl
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) h3.ne',
      Real.log_mul h1.ne' h2.ne'] at he'
    norm_num only [Nat.cast_ofNat] at he'
    linarith only [he',mul_le_mul_of_nonneg_right hlow hp]
  · have hl : (a:ℝ) < Real.sqrt x := by
      refine lt_of_le_of_ne hlow (fun h₀ => hne ?_)
      have ha' := hu hh
      rw [← Real.sq_sqrt hx,← h₀,ha']
      norm_num
    have hp' : 0 < Real.log (peak:ℝ) := Real.log_pos (by norm_num [peak])
    linarith only [hg,mul_lt_mul_of_pos_right hl hp']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem sharp_start : Span StrictGuard 1 1023 :=
(span_join (span_join (span_join (span_join (span_join (sharp_cell 1 2 2 1 (by decide +kernel))
      (sharp_cell 3 4 2 1 (by decide +kernel)))
      (span_join (sharp_cell 5 6 3 2 (by decide +kernel))
      (sharp_cell 7 8 4 2 (by decide +kernel))))
      (span_join (span_join (sharp_cell 9 10 4 2 (by decide +kernel))
      (sharp_cell 11 12 5 2 (by decide +kernel)))
      (span_join (sharp_cell 13 14 6 2 (by decide +kernel))
      (sharp_cell 15 16 6 3 (by decide +kernel)))))
      (span_join (span_join (span_join (sharp_cell 17 18 7 3 (by decide +kernel))
      (sharp_cell 19 21 7 3 (by decide +kernel)))
      (span_join (sharp_cell 22 24 8 3 (by decide +kernel))
      (sharp_cell 25 28 9 3 (by decide +kernel))))
      (span_join (span_join (sharp_cell 29 30 9 3 (by decide +kernel))
      (sharp_cell 31 35 10 4 (by decide +kernel)))
      (span_join (sharp_cell 36 40 11 4 (by decide +kernel))
      (sharp_cell 41 45 12 4 (by decide +kernel))))))
      (span_join (span_join (span_join (span_join (sharp_cell 46 52 14 4 (by decide +kernel))
      (sharp_cell 53 60 15 5 (by decide +kernel)))
      (span_join (sharp_cell 61 70 17 5 (by decide +kernel))
      (sharp_cell 71 81 18 5 (by decide +kernel))))
      (span_join (span_join (sharp_cell 82 96 21 6 (by decide +kernel))
      (sharp_cell 97 109 22 6 (by decide +kernel)))
      (span_join (sharp_cell 110 128 25 6 (by decide +kernel))
      (sharp_cell 129 155 28 7 (by decide +kernel)))))
      (span_join (span_join (span_join (sharp_cell 156 180 31 7 (by decide +kernel))
      (sharp_cell 181 224 36 8 (by decide +kernel)))
      (span_join (sharp_cell 225 270 41 9 (by decide +kernel))
      (sharp_cell 271 336 48 10 (by decide +kernel))))
      (span_join (span_join (sharp_cell 337 420 56 11 (by decide +kernel))
      (sharp_cell 421 528 65 12 (by decide +kernel)))
      (span_join (sharp_cell 529 660 75 13 (by decide +kernel))
      (span_join (sharp_cell 661 840 89 14 (by decide +kernel))
      (sharp_cell 841 1023 101 15 (by decide +kernel))))))))

lemma tangent_strict {y u v : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : u^3=y) (h₂ : v^5=y) :
    (2*y-512) + 2*u^2 + 2*v^2 < 257/125*y := by
  have h₃ : 75*u^2 ≤ 2*y + 15625 := by
    linarith only [h₁,mul_nonneg (sq_nonneg (u-25)) (show 0 ≤ 2*u+25 by positivity)]
  have h₄ : 1715*v^2 ≤ 2*y + 3*7^5 := by
    linarith only [h₂,mul_nonneg (sq_nonneg (v-7))
      (show 0 ≤ 2*v^3+28*v^2+294*v+1029 by positivity)]
  linarith only [hy,h₃,h₄]

lemma large_strict (hx : 0 ≤ x) (ht : 1024 ≤ Real.sqrt x) :
    psi x - theta x < best*Real.sqrt x := by
  let u := x^(1/6:ℝ)
  let v := x^(1/10:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have h₁ : u^3 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    unfold u
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have h₂ : v^5 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    unfold v
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hu₂ : x^(3:ℝ)⁻¹ = u^2 := by
    unfold u
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hv₂ : x^(5:ℝ)⁻¹ = v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hh := psi_sub_theta_le_psi_add_psi_add_psi x
  rw [hu₂,hv₂,← one_div,← Real.sqrt_eq_rpow] at hh
  refine hh.trans_lt ?_
  refine (add_le_add (add_le_add (psi_slack ht) (psi_expl (sq_nonneg u)))
    (psi_expl (sq_nonneg v))).trans_lt ?_
  have hk := mul_lt_mul_of_pos_right (tangent_strict (Real.sqrt_nonneg x) hu hv h₁ h₂)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [hk,mul_le_mul_of_nonneg_right best_lb (Real.sqrt_nonneg x)]

theorem eq_iff (hx : 0 < x) :
    (psi x - theta x)/Real.sqrt x = best ↔ x = 361 := by
  constructor
  · intro eq
    rw [div_eq_iff (by positivity)] at eq
    by_contra ne
    apply (ne_of_lt (show psi x - theta x < best*Real.sqrt x from ?_)) eq
    by_cases h : x < 1
    · rw [psi_eq_zero_of_lt_two (by linarith),theta_eq_zero_of_le_one h.le,sub_zero]
      have hb : 0 < best := lt_of_lt_of_le (mul_pos (by norm_num)
        (Real.log_pos (by norm_num : (1:ℝ)<2))) best_lb
      positivity
    by_cases ht : 1024 ≤ Real.sqrt x
    · exact large_strict hx.le ht
    have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt (le_of_not_gt h)
    have hj : ⌊Real.sqrt x⌋₊ < 1024 :=
      (Nat.floor_lt (Real.sqrt_nonneg x)).mpr (by norm_num;linarith)
    exact sharp_start _ (Nat.le_floor (by rw [Nat.cast_one];exact h1)) (by omega) x hx.le rfl ne
  · intro he
    rw [he]
    exact optimal.2.1

end
end G018Sharp
#print axioms G018Sharp.eq_iff
