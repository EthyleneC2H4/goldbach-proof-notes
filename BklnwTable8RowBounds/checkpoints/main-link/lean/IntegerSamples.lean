import Slope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A natural number certificate for the sample points. Each test uses
the binary length of a least common multiple, with outward rounding.
This equivalence of data is intended for soundness, not as an efficient
choice of numerical algorithm.
Original proof and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Grid
open Chebyshev
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def height (n : ℕ) := Nat.log 2 (Nat.lcmUpto n)

def bitTest (n : ℕ) : Prop :=
  999999998000000*(n+1) ≤ 693147180559945*height n ∧
  693147180559946*(height n+1) ≤ 1000000002000000*n

def site (i j : ℕ) :=
  (480000000^2 * 1017^i * (10^9+17*j)) / (1000^i * 10^9)

def NaturalCheck : Prop :=
  (∀ i : Fin 224, ∀ j : Fin 1000000,bitTest (site i j)) ∧ bitTest (site 224 0)

lemma log_interval :
    0.693147180559945 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147180559946 := by
  have h := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 17
  have g := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 17
  norm_num [Finset.sum_range_succ] at h g
  constructor <;> linarith only [h,g]

lemma log_height (n : ℕ) :
    (height n:ℝ)*0.693147180559945 ≤ psi n ∧
      psi n ≤ ((height n:ℝ)+1)*0.693147180559946 := by
  have h₀ := Nat.lcmUpto_pos n
  have ha : (2:ℝ)^(height n) ≤ n.lcmUpto := by
    exact_mod_cast Nat.pow_log_le_self 2 h₀.ne'
  have hb : (n.lcmUpto:ℝ) < 2^(height n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.lcmUpto
  have h₁ := Real.log_le_log (by positivity) ha
  have h₂ := Real.log_le_log (by positivity) hb.le
  rw [Real.log_pow] at h₁ h₂
  rw [psi_eq_log_lcmUpto]
  push_cast at h₂
  exact ⟨(mul_le_mul_of_nonneg_left log_interval.1 (by positivity)).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_left log_interval.2 (by positivity))⟩

lemma bit_works {x : ℝ} (hx : 0 ≤ x) (h : bitTest ⌊x⌋₊) : Good x := by
  let n := ⌊x⌋₊
  have h₁ : 999999998000000*((n:ℝ)+1) ≤ 693147180559945*(height n:ℝ) := by
    exact_mod_cast h.1
  have h₂ : 693147180559946*((height n:ℝ)+1) ≤ 1000000002000000*(n:ℝ) := by
    exact_mod_cast h.2
  have hl : (n:ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  unfold Good
  change |psi n - x| ≤ _
  exact abs_le.mpr (by constructor <;>
    linarith only [hl,hu,h₁,h₂,(log_height n).1,(log_height n).2])

lemma site_eq (i j : ℕ) : ⌊point i j⌋₊ = site i j := by
  rw [site,← Nat.floor_div_eq_div (K:=ℝ)]
  congr 1
  unfold point center
  push_cast
  rw [div_pow]
  field_simp
  ring

theorem natural_suffices (h : NaturalCheck) : Certificate := by
  apply all_from_samples
  · intro i hi j hj
    apply bit_works (point_pos i j).le
    rw [site_eq]
    exact h.1 ⟨i,hi⟩ ⟨j,hj⟩
  rw [← left_end]
  apply bit_works (point_pos _ _).le
  rw [site_eq]
  exact h.2

lemma subunit_bit {x : ℝ} (hx : 480000000^2 ≤ x)
    (h : |x - psi x| ≤ 0.94*Real.sqrt x) : bitTest ⌊x⌋₊ := by
  have hp : 0 < x := by linarith
  let n := ⌊x⌋₊
  have hl : (n:ℝ) ≤ x := Nat.floor_le hp.le
  have hu : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hy := Real.sq_sqrt hp.le
  have h0 : 480000000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
  have hz : 0.94*Real.sqrt x ≤ 0.00000000196*x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h0) (Real.sqrt_nonneg x),hy,h0]
  have hv : |x - psi n| ≤ 0.00000000196*x := by
    have he : psi x = psi n := psi_eq_psi_coe_floor x
    rw [← he];exact h.trans hz
  obtain ⟨h₁,h₂⟩ := log_height n
  obtain ⟨ha,hb⟩ := abs_le.mp hv
  have hc : 999999998000000*((n:ℝ)+1) ≤ 693147180559945*(height n:ℝ) := by
    linarith only [hx,hl,h₂,hb]
  have hd : 693147180559946*((height n:ℝ)+1) ≤ 1000000002000000*(n:ℝ) := by
    linarith only [hx,hu,h₁,ha]
  change bitTest n
  exact ⟨by exact_mod_cast hc,by exact_mod_cast hd⟩

theorem bit_of_subunit (h : ∀ x : ℝ, 480000000^2 ≤ x → x ≤ 10240000000000000000 →
    |x - psi x| ≤ 0.94*Real.sqrt x) : NaturalCheck := by
  have hp (i j : ℕ) (hi : i < 224) (hj : j ≤ 1000000) : bitTest (site i j) := by
    obtain ⟨hl,hu⟩ := bounded i j hi hj
    rw [← site_eq]
    exact subunit_bit hl (h _ hl hu)
  refine ⟨fun i j => hp _ _ i.isLt j.isLt.le,?_⟩
  have he : point 224 0 = point 223 1000000 := (left_end 224).trans (right_end 223).symm
  rw [← site_eq,he,site_eq]
  exact hp 223 _ (by decide) le_rfl

#print axioms G018Grid.log_interval
#print axioms G018Grid.log_height
#print axioms G018Grid.site_eq
#print axioms G018Grid.bit_works
#print axioms G018Grid.natural_suffices
#print axioms G018Grid.bit_of_subunit
end
end G018Grid
