import Bounds
import Trial97
import Trial3
import Trial80

namespace G018Weave
open G018Wheel
noncomputable section

theorem test_head : Bands 0 (V00.headD []) :=
  (chart 0 seeds4 (by decide) b0000_1 b0000_7 b0000_11 b0000_13 b0000_17 b0000_19 b0000_23 b0000_29).property

set_option maxHeartbeats 4000000 in
theorem spotq97v0 (hc : Sound c97v0) : Valid c97v0 1 start97v0n338.out := by
  have t0 := start c97v0
  have t1 := start_piece hc test_head t0 start97v0n338
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem spotq3v1 (hc : Sound c3v1) : Valid c3v1 1 start3v1n16384.out := by
  have t0 := start c3v1
  have t1 := start_piece hc test_head t0 start3v1n2048
  have t2 := start_piece hc test_head t1 start3v1n4096
  have t3 := start_piece hc test_head t2 start3v1n6144
  have t4 := start_piece hc test_head t3 start3v1n8192
  have t5 := start_piece hc test_head t4 start3v1n10240
  have t6 := start_piece hc test_head t5 start3v1n12288
  have t7 := start_piece hc test_head t6 start3v1n14336
  have t8 := start_piece hc test_head t7 start3v1n16384
  exact start_end t8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem spotq80v1 (hc : Sound c80v1) : Valid c80v1 1 start80v1n3641.out := by
  have t0 := start c80v1
  have t1 := start_piece hc test_head t0 start80v1n2048
  have t2 := start_piece hc test_head t1 start80v1n3641
  exact start_end t2 (by decide +kernel)

theorem test97 (a : Nat) (ha : a.Coprime 97) (x : ℝ) (hx : 1 ≤ x) (hy : x ≤ 7969319) :
    |G018AP.mass 97 a ⌊x⌋₊ - x / Nat.totient 97| ≤ 1.74499 * Real.sqrt x := by
  by_cases h : x ≤ 1048471
  · have he := G018Packed.extra.1 97 a (by decide) (by decide) ha x hx (by exact_mod_cast h)
    have hh : Real.sqrt 7/2 ≤ (1.74499:ℝ) := by
      nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
    exact he.trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg x))
  have hs : Sound c97v0 := sound_of_ok (by decide +kernel)
  have hh := (spotq97v0 hs rfl).2
  have hmod : a % c97v0.g = c97v0.b := Nat.mod_one _
  obtain ⟨j,hj,he⟩ := find_lane hs hmod
  have ha' := Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one)
  have hfinal := hh j hj ha' x (not_le.mp h).le (by
    change x < ((7969320:Nat):ℝ)
    norm_num
    linarith)
  have hu : Real.sqrt x ≤ 3000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  rw [Nat.ModEq] at he
  have ha97 : |G018AP.mass 97 a ⌊x⌋₊ - x / Nat.totient 97| ≤ 1.745 * Real.sqrt x - 25 := by
    simp only [sample,G018AP.mass,he,hs.phi] at hfinal
    exact hfinal
  linarith only [hu,ha97]

end
end G018Weave
#print axioms G018Weave.test97
