import FiberMinorant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
A one-sided approximation of each sign cell by finitely many
nonconstant Chebyshev modes plus a positive constant. The polynomial
degree can be fixed once and for all before sending n to infinity.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}
open Real

def angle (p : ℕ) := Real.arccos ((tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ)))
def character (m : ℕ) (t : ℝ) :=
  ((Icc 0 m).sum (fun j =>
    Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re
def mode (m p : ℕ) := character m (angle p) * plain p

/-- This fixed-degree progression estimate is the sole analytic premise
in the final application. No uniformity in m is required. -/
def fixedModeAP :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ n ≥ X,
    ∀ h ∈ Icc 1 (Nat.log 2 n ^ 8),
      prefixes (mode m) n h (C*n/Real.log n^12)

lemma sign_angle (hp : 0 < p) : angle p ≤ π/2 ↔ 0 ≤ tau p := by
  have h : (0:ℝ) < 2*(p:ℝ)^(11/2:ℝ) := by positivity
  rw [angle,Real.arccos_le_pi_div_two,le_div_iff₀ h,zero_mul]
  exact_mod_cast Iff.rfl

lemma char_zero (t : ℝ) : character 0 t = 1 := by
  simp [character]

lemma char_bound (m : ℕ) (t : ℝ) : |character m t| ≤ (m:ℝ)+1 := by
  unfold character
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le ..).trans
  simp only [Complex.norm_exp_ofReal_mul_I,sum_const,Nat.card_Icc,Nat.sub_zero,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  exact le_rfl

lemma mode_dom (m : ℕ) : dominated (mode m) ((m:ℝ)+1) := by
  refine ⟨by positivity,fun p => ?_⟩
  rw [mode,abs_mul,abs_of_nonneg (plain_nonneg _)]
  exact mul_le_mul_of_nonneg_right (char_bound ..) (plain_nonneg _)

lemma logH_upper (hn : 2 ≤ n) :
    ((Nat.log 2 n ^ 8:ℕ):ℝ) ≤ 256*Real.log n^8 := by
  have h₀ : 0 < n := by omega
  have ht := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at ht
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by norm_num at ht;linarith
  have hv : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
    have hw : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 h₀.ne'
    have hg := Real.log_le_log (by positivity) hw
    rw [Real.log_pow] at hg
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 8).trans (le_of_eq (by ring))

lemma mode_tame (h : fixedModeAP) {m : ℕ} (hm : 0 < m) : tame (mode m) := by
  obtain ⟨C,hC,N,hN⟩ := h m hm
  refine ⟨⟨_,mode_dom m⟩,256*C,by positivity,max 2 N,?_⟩
  intro n hn
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  refine ⟨fun _ => C*n/Real.log n^12,⟨fun _ _ => by positivity,hN n (by omega)⟩,?_⟩
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (logH_upper (by omega : 2 ≤ n)) (by positivity))
  exact le_of_eq (by field_simp)

lemma half_mass : 2/π * intervalIntegral (fun t : ℝ => (Real.sin t)^2) 0 (π/2)
    MeasureTheory.volume = 1/2 := by
  rw [integral_sin_sq]
  simp only [Real.sin_zero,zero_mul,Real.cos_pi_div_two,mul_zero,sub_zero,zero_add]
  have h := Real.pi_pos
  field_simp

def polyPart (M : ℕ) (b : ℕ → ℝ) (p : ℕ) :=
  ∑ m ∈ Icc 1 M,b m*mode m p

lemma part_tame (h : fixedModeAP) (M : ℕ) (b : ℕ → ℝ) : tame (polyPart M b) :=
  tame_sum (Icc 1 M) b mode (fun _ hm => mode_tame h (mem_Icc.mp hm).1)

lemma polynomial_split (M : ℕ) (b : ℕ → ℝ) (p : ℕ) :
    (∑ m ∈ Icc 0 M,b m*character m (angle p)) * plain p =
      b 0 * plain p + polyPart M b p := by
  have hs : Icc 0 M = insert 0 (Icc 1 M) := by ext i;simp only [mem_insert,mem_Icc];omega
  rw [hs,sum_insert (by simp),char_zero,mul_one,add_mul,sum_mul]
  unfold polyPart
  congr 1
  exact sum_congr rfl fun i _ => by rw [mode,mul_assoc]

lemma marked_indicator (p : ℕ) :
    (if (0:ℝ) ≤ angle p ∧ angle p ≤ π/2 then (1:ℝ) else 0)*plain p = color true p := by
  by_cases h : p.Prime
  · have hz := Real.arccos_nonneg ((tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ)))
    change 0 ≤ angle p at hz
    by_cases hp : 0 ≤ tau p
    · simp [plain,color,h,hz,sign_angle h.pos,hp]
    simp [plain,color,h,hz,sign_angle h.pos,hp]
  simp [plain,color,h]

lemma color_sum (p : ℕ) : color true p + color false p = plain p := by
  have h := color_id true p
  have g := color_id false p
  simp only [sign,↓reduceIte,Bool.false_eq_true,one_mul,neg_mul] at h g
  linarith

def straddle (M : ℕ) (l u : ℕ → ℝ) :=
  7/16 ≤ l 0 ∧ u 0 ≤ 9/16 ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ π →
    (∑ j ∈ Icc 0 M,l j * character j t) ≤ (if 0 ≤ t ∧ t ≤ π/2 then (1:ℝ) else 0) ∧
    (if 0 ≤ t ∧ t ≤ π/2 then (1:ℝ) else 0) ≤ ∑ j ∈ Icc 0 M,u j * character j t

lemma straddle_tests {M : ℕ} {l u : ℕ → ℝ} (h : straddle M l u) (hm : fixedModeAP) :
    ∃ F, floorTest F ∧ ∀ s, tame (F s) := by
  let F := fun s : Bool => if s then polyPart M l else fun p => (-1)*polyPart M u p
  refine ⟨F,?_,?_⟩
  · intro s p
    obtain ⟨hx,hy⟩ := h.2.2 (angle p) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have h₁ := mul_le_mul_of_nonneg_right hx (plain_nonneg p)
    have h₂ := mul_le_mul_of_nonneg_right hy (plain_nonneg p)
    rw [polynomial_split,marked_indicator] at h₁
    rw [polynomial_split,marked_indicator] at h₂
    cases s
    · change 7/16*plain p + (-1)*polyPart M u p ≤ color false p
      linarith only [h₂,color_sum p,mul_le_mul_of_nonneg_right h.2.1 (plain_nonneg p)]
    change 7/16*plain p + polyPart M l p ≤ color true p
    exact (add_le_add (mul_le_mul_of_nonneg_right h.1 (plain_nonneg p)) le_rfl).trans h₁
  rintro (_|_)
  · exact (part_tame hm M u).scale (-1)
  exact part_tame hm M l


def vaalerSource : Prop :=
  (letI := Classical.propDecidable;
let U_cheb : ℕ → ℝ → ℝ := fun m t =>
  ((Finset.Icc 0 m).sum (fun j =>
    Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re
let mu_ST : ℝ → ℝ → ℝ := fun a b =>
  (2 / Real.pi) * intervalIntegral (fun t : ℝ => (Real.sin t) ^ 2) a b MeasureTheory.volume
(∀ (m : ℕ) (t : ℝ), Real.sin t * U_cheb m t = Real.sin (((m + 1 : ℕ) : ℝ) * t)) ∧
(∀ m : ℕ,
  (2 / Real.pi) *
    intervalIntegral (fun t : ℝ => U_cheb m t * (Real.sin t) ^ 2) 0 Real.pi MeasureTheory.volume =
    if m = 0 then 1 else 0) ∧
(∃ C_V : ℝ, 0 < C_V ∧
  ∀ (a b : ℝ) (M : ℕ), 0 ≤ a → a ≤ b → b ≤ Real.pi → 2 ≤ M →
    ∃ (b_minus b_plus : ℕ → ℝ),
      (∀ m ≤ M, |b_minus m| ≤ C_V ∧ |b_plus m| ≤ C_V) ∧
      |b_minus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
      |b_plus 0 - mu_ST a b| ≤ C_V / (M : ℝ) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
        (Finset.Icc 0 M).sum (fun m => b_minus m * U_cheb m t) ≤
          (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ∧
        (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ≤
          (Finset.Icc 0 M).sum (fun m => b_plus m * U_cheb m t)))

lemma straddle_exists (hv : vaalerSource) : ∃ M l u, straddle M l u := by
  obtain ⟨_,_,C,hC,h⟩ := hv
  obtain ⟨M,hM⟩ := exists_nat_gt (16*C+2)
  have hh : 2 ≤ M := by
    have : (2:ℝ) ≤ M := by linarith
    exact_mod_cast this
  obtain ⟨l,u,_,h₁,h₂,h₃⟩ :=
    h 0 (π/2) M le_rfl (by positivity) (by linarith [Real.pi_pos]) hh
  change |l 0 - 2/π * intervalIntegral (fun t : ℝ => (Real.sin t)^2) 0 (π/2)
    MeasureTheory.volume| ≤ C/(M:ℝ) at h₁
  change |u 0 - 2/π * intervalIntegral (fun t : ℝ => (Real.sin t)^2) 0 (π/2)
    MeasureTheory.volume| ≤ C/(M:ℝ) at h₂
  rw [half_mass] at h₁ h₂
  have ht : C/(M:ℝ) ≤ 1/16 := (div_le_iff₀ (by linarith : 0 < (M:ℝ))).mpr (by linarith)
  refine ⟨M,l,u,?_,?_,?_⟩
  · linarith [(abs_le.mp h₁).1]
  · linarith [(abs_le.mp h₂).2]
  intro t ht hu
  by_cases hp : t ≤ π/2 <;> simpa [ht,hp,character] using h₃ t ht hu

theorem fixed_modes_suffice (hf : floorSource) (hc : centerSource)
    (hv : vaalerSource) (hm : fixedModeAP) : residualRate ∧ residualGoal := by
  obtain ⟨M,l,u,hh⟩ := straddle_exists hv
  obtain ⟨F,hF,ht⟩ := straddle_tests hh hm
  have hr := transfer_minorants hf hc hF ht
  exact ⟨hr,exact_missed_and_rate hr⟩
#print axioms G018Fiber.sign_angle
#print axioms G018Fiber.char_bound
#print axioms G018Fiber.mode_tame
#print axioms G018Fiber.half_mass
#print axioms G018Fiber.part_tame
#print axioms G018Fiber.marked_indicator
#print axioms G018Fiber.straddle_exists
#print axioms G018Fiber.straddle_tests
#print axioms G018Fiber.fixed_modes_suffice

end
end G018Fiber
