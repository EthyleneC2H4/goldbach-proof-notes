import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorUpper
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleFactorConstants
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

noncomputable def switchedDivisibleTriples (α : ℝ) (X d : ℕ) : Finset FactorTriple := by
  classical
  exact (orderedFactorTriples α X).filter fun t =>
    Nat.mod (tripleShift t) 240 = 53 ∧ d ∣ tripleShift t

noncomputable def switchedCoprimeTriples (α : ℝ) (X d : ℕ) : Finset FactorTriple :=
  (orderedFactorTriples α X).filter fun t => Nat.Coprime (tripleProduct t) (60 * d)

theorem tripleShift_progression_iff (t : FactorTriple) :
    Nat.mod (tripleShift t) 240 = 53 ↔ Nat.mod (tripleProduct t) 60 = 13 := by
  unfold tripleShift
  change (4 * tripleProduct t + 1) % 240 = 53 ↔ tripleProduct t % 60 = 13
  omega

theorem switched_product_residue {d : ℕ} (hd : Nat.Coprime d 240) :
    ∃ a : ℕ, a < 60 * d ∧ Nat.Coprime a (60 * d) ∧ ∀ m : ℕ,
      (Nat.mod (4 * m + 1) 240 = 53 ∧ d ∣ 4 * m + 1) ↔ Nat.ModEq (60 * d) m a := by
  let z := (Nat.chineseRemainder hd.symm 53 0).val
  let a := (z - 1) / 4
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  have hzlt : z < 240 * d := Nat.chineseRemainder_lt_mul hd.symm 53 0 (by decide) hd0
  have hzmod : Nat.ModEq 240 z 53 ∧ Nat.ModEq d z 0 :=
    (Nat.chineseRemainder hd.symm 53 0).property
  have hprog : Nat.mod z 240 = 53 := hzmod.1
  have haMod : Nat.ModEq 60 a 13 := (quotient_progression hprog).2
  have hzEq : z = 4 * a + 1 := by
    have h := (quotient_progression hprog).1
    have hle := progression_le hprog
    change z - 1 = 4 * a at h
    omega
  have ha60 : Nat.Coprime a 60 :=
    Nat.coprime_of_mul_modEq_one 37 ((haMod.mul_right 37).trans (by decide))
  have had : Nat.Coprime a d := by
    have hdiv : d ∣ 4 * a + 1 := hzEq ▸ Nat.modEq_zero_iff_dvd.mp hzmod.2
    have hlarge : a.gcd d ∣ 4 * a + 1 := (Nat.gcd_dvd_right _ _).trans hdiv
    have hsmall : a.gcd d ∣ 4 * a := (Nat.gcd_dvd_left _ _).trans (dvd_mul_left a 4)
    exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub hlarge hsmall)
  have hscale : 240 * d = 4 * (60 * d) := by ring
  have hmod (m : ℕ) : Nat.ModEq (240 * d) (4 * m + 1) z ↔ Nat.ModEq (60 * d) m a := by
    rw [hzEq, hscale]
    constructor
    · intro h
      exact Nat.ModEq.mul_left_cancel' (by decide : (4 : ℕ) ≠ 0)
        (Nat.ModEq.add_right_cancel' 1 h)
    · intro h
      exact (h.mul_left' 4).add_right 1
  refine ⟨a, by omega, ha60.mul_right had, fun m => ?_⟩
  constructor
  · rintro ⟨h53, hdiv⟩
    exact (hmod m).mp (Nat.chineseRemainder_modEq_unique hd.symm h53
      (Nat.modEq_zero_iff_dvd.mpr hdiv))
  · intro ha
    obtain ⟨h240, hd'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hd.symm).mpr ((hmod m).mpr ha)
    exact ⟨h240.trans hzmod.1, Nat.modEq_zero_iff_dvd.mp (hd'.trans hzmod.2)⟩

theorem switchedDivisibleTriples_eq_product_class {d : ℕ} (hd : Nat.Coprime d 240)
    (α : ℝ) (X : ℕ) : ∃ a : ℕ, a < 60 * d ∧ Nat.Coprime a (60 * d) ∧
      switchedDivisibleTriples α X d =
        (orderedFactorTriples α X).filter (fun t => Nat.ModEq (60 * d) (tripleProduct t) a) := by
  obtain ⟨a, ha, hcop, hmem⟩ := switched_product_residue hd
  refine ⟨a, ha, hcop, ?_⟩
  unfold switchedDivisibleTriples
  exact Finset.filter_congr fun t _ => hmem (tripleProduct t)

/-- The switched progression remainder at the log-cubed accuracy used by the upper sieve,
with the coprimality correction kept inside the main term. -/
def SwitchedTriplePanEstimate (α : ℝ) : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X →
      let D := ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B⌋₊
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 240),
        |((switchedDivisibleTriples α X d).card : ℝ) -
          ((switchedCoprimeTriples α X d).card : ℝ) / (Nat.totient (60 * d) : ℝ)|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3

/-- H is the twin prime Euler product divided by 24 in the fixed progression. -/
def OrderedTripleSwitchUpperBound (α H : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ((siftedFactorTriples α X).card : ℝ) ≤
      (16 * H * tripleSwitchIntegral α + ε) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

private theorem eventually_power_le_log_scale {s C ε : ℝ}
    (hs : s < 1) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → C * (X : ℝ) ^ s ≤
      ε * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := 1 - s) 2 (sub_pos.mpr hs)).def
    (div_pos hε hC)
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 3 N, fun X hX => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left 3 N).trans hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hb := hN X ((le_max_right 3 N).trans hX)
  change ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ (ε / C) * ‖(X : ℝ) ^ (1 - s)‖ at hb
  rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hb
  refine (le_div_iff₀ (sq_pos_of_pos hlog)).mpr ?_
  calc
    C * (X : ℝ) ^ s * Real.log (X : ℝ) ^ 2
        ≤ C * (X : ℝ) ^ s * (ε / C * (X : ℝ) ^ (1 - s)) := by gcongr
    _ = ε * ((X : ℝ) ^ s * (X : ℝ) ^ (1 - s)) := by field_simp
    _ = ε * (X : ℝ) := by rw [← Real.rpow_add hXpos, show s + (1 - s) = 1 by ring, Real.rpow_one]

theorem eventually_tripleFactor_error_le {α : ℝ} (hα : (1 / 4 : ℝ) < α) (hα' : α < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ X : ℕ, N ≤ X →
      (⌈(X : ℝ) ^ (1 - 2 * α)⌉₊ : ℝ) ^ 2 + (Nat.sqrt X : ℝ) ≤
        ε * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, h₁⟩ := eventually_power_le_log_scale
    (show (1 - 2 * α) * 2 < 1 by linarith) (by norm_num : (0 : ℝ) < 4) hε2
  obtain ⟨N₂, h₂⟩ := eventually_power_le_log_scale
    (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one hε2
  let N := max 3 (max N₁ N₂)
  refine ⟨N, le_max_left _ _, fun X hX => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left 3 _).trans hX
  have hX₁ : N₁ ≤ X := ((le_max_left N₁ N₂).trans (le_max_right 3 _)).trans hX
  have hX₂ : N₂ ≤ X := ((le_max_right N₁ N₂).trans (le_max_right 3 _)).trans hX
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let t : ℝ := (X : ℝ) ^ (1 - 2 * α)
  have ht : 1 ≤ t := Real.one_le_rpow hXR (by linarith)
  have hceil : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
    have ht0 : 0 ≤ t := by linarith
    linarith [Nat.ceil_lt_add_one ht0]
  have hrep : (⌈t⌉₊ : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ ((1 - 2 * α) * 2) := calc
    (⌈t⌉₊ : ℝ) ^ 2 ≤ (2 * t) ^ 2 := by gcongr
    _ = 4 * t ^ 2 := by ring
    _ = 4 * (X : ℝ) ^ ((1 - 2 * α) * 2) := by
      dsimp only [t]
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * α)), ← Real.rpow_mul (Nat.cast_nonneg X)]
      rfl
  have hsqrt : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt
  calc
    (⌈t⌉₊ : ℝ) ^ 2 + (Nat.sqrt X : ℝ) ≤
        4 * (X : ℝ) ^ ((1 - 2 * α) * 2) + 1 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [one_mul] using add_le_add hrep hsqrt
    _ ≤ (ε / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        (ε / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := add_le_add (h₁ X hX₁) (h₂ X hX₂)
    _ = ε * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

theorem tripleFactor_upper_of_ordered_switch {α H : ℝ}
    (hα : (1 / 4 : ℝ) < α) (hα' : α < 1 / 2) (hSwitch : OrderedTripleSwitchUpperBound α H) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ X : ℕ, N ≤ X →
      ((tripleFactorPrimes α X).card : ℝ) ≤
        ((8 / 3 : ℝ) * H * tripleSwitchIntegral α + ε) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  intro ε hε
  obtain ⟨N₁, hN₁, h₁⟩ := hSwitch (3 * ε) (by positivity)
  obtain ⟨N₂, _, h₂⟩ := eventually_tripleFactor_error_le hα hα' (half_pos hε)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), fun X hX => ?_⟩
  have hX₁ : N₁ ≤ X := (le_max_left N₁ N₂).trans hX
  have hX₂ : N₂ ≤ X := (le_max_right N₁ N₂).trans hX
  have hPos : 0 < X := by omega
  calc
    ((tripleFactorPrimes α X).card : ℝ) ≤ ((siftedFactorTriples α X).card : ℝ) / 6 +
        ((⌈(X : ℝ) ^ (1 - 2 * α)⌉₊ : ℝ) ^ 2 + (Nat.sqrt X : ℝ)) := by
      simpa only [add_assoc] using tripleFactorPrimes_card_le_sifted (α := α) hPos
    _ ≤ (((16 * H * tripleSwitchIntegral α + 3 * ε) * (X : ℝ) /
        (Real.log (X : ℝ)) ^ 2) / 6) + (ε / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      exact add_le_add (div_le_div_of_nonneg_right (h₁ X hX₁) (by norm_num)) (h₂ X hX₂)
    _ = ((8 / 3 : ℝ) * H * tripleSwitchIntegral α + ε) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end Conjectures.Goldbach.HeathBrownArtin
