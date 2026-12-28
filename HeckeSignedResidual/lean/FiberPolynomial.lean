import FiberAngle

/-!
A rational lower polynomial for both sign sectors, with the same
constant 962/3125. Its five frequencies are exactly 1,2,3,4,8.
The nonnegativity certificates are valid on the whole real line.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}
open Real

def harmonic (t : ℝ) (m j : ℕ) := Real.cos ((2*(j:ℝ)-m)*t)

lemma character_cos (t : ℝ) (m : ℕ) :
    character m t = ∑ j ∈ Icc 0 m,harmonic t m j := by
  simp only [character,harmonic,Complex.re_sum,Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

lemma character_step (t : ℝ) (m : ℕ) :
    character (m+2) t = 2 * Real.cos t * character (m+1) t - character m t := by
  have aux (j) : 2*Real.cos t * harmonic t (m+1) j =
      harmonic t m j + harmonic t (m+2) j := by
    let x := (2*(j:ℝ)-((m+1:ℕ):ℝ))*t
    have hr : (2*(j:ℝ)-m)*t = x + t := by unfold x;push_cast;ring
    have hs : (2*(j:ℝ)-((m+2:ℕ):ℝ))*t = x - t := by unfold x;push_cast;ring
    unfold harmonic
    rw [hr,hs,Real.cos_add,Real.cos_sub]
    unfold x
    ring
  have edge : harmonic t m (m+1) = harmonic t (m+2) (m+2) := by
    unfold harmonic;congr 1;push_cast;ring
  simp only [character_cos,mul_sum,aux,sum_add_distrib]
  rw [sum_Icc_succ_top (Nat.zero_le (m+2)),sum_Icc_succ_top (Nat.zero_le (m+1)) (harmonic t m),edge]
  ring

lemma character_one (t : ℝ) : character 1 t = 2*Real.cos t := by
  rw [character_cos,sum_Icc_succ_top (Nat.zero_le (0+1))]
  norm_num [harmonic]
  ring

lemma ch2 (t : ℝ) : character 2 t = (4*Real.cos t^2 - 1) := by
  rw [character_step t 0,character_one,char_zero]
  ring

lemma ch3 (t : ℝ) : character 3 t = (8*Real.cos t^3 - 4*Real.cos t) := by
  rw [character_step t 1,ch2,character_one]
  ring

lemma ch4 (t : ℝ) : character 4 t = (16*Real.cos t^4 - 12*Real.cos t^2 + 1) := by
  rw [character_step t 2,ch3,ch2]
  ring

lemma ch5 (t : ℝ) : character 5 t = (32*Real.cos t^5 - 32*Real.cos t^3 + 6*Real.cos t) := by
  rw [character_step t 3,ch4,ch3]
  ring

lemma ch6 (t : ℝ) : character 6 t = (64*Real.cos t^6 - 80*Real.cos t^4 + 24*Real.cos t^2 - 1) := by
  rw [character_step t 4,ch5,ch4]
  ring

lemma ch7 (t : ℝ) : character 7 t = (128*Real.cos t^7 - 192*Real.cos t^5 + 80*Real.cos t^3 - 8*Real.cos t) := by
  rw [character_step t 5,ch6,ch5]
  ring

lemma ch8 (t : ℝ) : character 8 t = (256*Real.cos t^8 - 448*Real.cos t^6 + 240*Real.cos t^4 - 40*Real.cos t^2 + 1) := by
  rw [character_step t 6,ch7,ch6]
  ring

def poly8 (x : ℝ) := (-21948907264*x^8 + 38410587712*x^6 - 23203752928*x^4 - 1036576312*x^3 + 5631272068*x^2 + 1295853796*x - 5200)/1000000000

lemma poly8_nonpos (x : ℝ) (hx : 0 ≤ x) : poly8 (-x) ≤ 0 := by
  have he : 0 - poly8 (-x) =
    (((x - 374420/1000000)*(x - 837709/1000000))^2 *
      (21948901990*x^4 + 53209796041*x^3 + 44566343488*x^2 + 13171942373*x) +
      5200 +
      (12999505141057109892994067/2500000000000000000000)*x +
      (405856541323112042486411/78125000000000000000)*x^2 +
      (504795892285332741108919439/2500000000000000000000)*x^3 +
      (1315475672514162142911521/250000000000000000000)*x^4 +
      (12998755296787121319/2500000000000000)*x^5 +
      (507357507590001/100000000000)*x^6 +
      (259973671/50000)*x^7 +
      5274*x^8)/1000000000 := by
    unfold poly8
    ring
  rw [← sub_nonneg,he]
  positivity

lemma poly8_unit (x : ℝ) (hx : 0 ≤ x) : poly8 x ≤ 1 := by
  have he : 1 - poly8 x =
    (((x - 557091/1000000)*(x - 764700/1000000))^2 *
      (21948894133*x^4 + 58023696249*x^3 + 57931416518*x^2 + 27052893462*x + 5510176813) +
      (520008969420777089846123/100000000000000000000) +
      (260027356505126247266701/50000000000000000000)*x +
      (1136468408781731349639589/50000000000000000000)*x^2 +
      (519857182263591913018879/100000000000000000000)*x^3 +
      (526158726976586770371843/100000000000000000000)*x^4 +
      (26008446563410259031/5000000000000000)*x^5 +
      (5070953421316227/1000000000000)*x^6 +
      (2600452203/500000)*x^7 +
      13131*x^8)/1000000000 := by
    unfold poly8
    ring
  rw [← sub_nonneg,he]
  positivity

def pilot (s : Bool) (p : ℕ) :=
  (388782820/1000000000*sign s)*mode 1 p +
  (57941508/1000000000)*mode 2 p +
  (-129572039/1000000000*sign s)*mode 3 p +
  (-164165773/1000000000)*mode 4 p +
  (-85737919/1000000000)*mode 8 p

lemma pilot_eq (s : Bool) (p : ℕ) :
    962/3125 * plain p + pilot s p = poly8 (sign s * Real.cos (angle p)) * plain p := by
  unfold pilot mode
  rw [character_one,ch2,ch3,ch4,ch8]
  cases s <;> norm_num [sign,poly8] <;> ring

lemma pilot_floor (s : Bool) (p : ℕ) : 962/3125 * plain p + pilot s p ≤ color s p := by
  rw [pilot_eq]
  by_cases hp : p.Prime
  · have hn := Real.log_natCast_nonneg p
    have hu : 0 ≤ Real.cos (angle p) → poly8 (Real.cos (angle p)) ≤ 1 :=
      poly8_unit _
    have hf : Real.cos (angle p) ≤ 0 → poly8 (Real.cos (angle p)) ≤ 0 := by
      intro h
      simpa only [neg_neg] using poly8_nonpos (-Real.cos (angle p)) (neg_nonneg.mpr h)
    by_cases h : 0 ≤ tau p
    · have hc : 0 ≤ Real.cos (angle p) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          ((neg_nonpos.mpr (by positivity)).trans (Real.arccos_nonneg _))
          ((sign_angle hp.pos).mpr h)
      cases s
      · simpa [plain,color,hp,h,sign] using mul_nonpos_of_nonpos_of_nonneg (poly8_nonpos _ hc) hn
      simpa [plain,color,hp,h,sign] using mul_le_mul_of_nonneg_right (hu hc) hn
    have hs := le_of_not_ge (mt (sign_angle hp.pos).mp h)
    have hc : Real.cos (angle p) ≤ 0 := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hs
      rwa [Real.cos_pi_div_two] at this
    cases s
    · simpa [plain,color,hp,h,sign] using mul_le_mul_of_nonneg_right
        (poly8_unit _ (neg_nonneg.mpr hc)) hn
    simpa [plain,color,hp,h,sign] using mul_nonpos_of_nonpos_of_nonneg (hf hc) hn
  simp [plain,color,hp]

def five : Finset ℕ := {1,2,3,4,8}

lemma pilot_tame (h : ∀ m ∈ five, tame (mode m)) (s : Bool) : tame (pilot s) := by
  exact ((((h 1 (by decide)).scale _).add ((h 2 (by decide)).scale _)).add
    ((h 3 (by decide)).scale _)|>.add ((h 4 (by decide)).scale _)|>.add ((h 8 (by decide)).scale _))

#print axioms character_step
#print axioms poly8_nonpos
#print axioms poly8_unit
#print axioms pilot_eq
#print axioms pilot_floor
#print axioms pilot_tame

end
end G018Fiber
