import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Factorization

/-!
A finite proof of the sharp constant in Theorem 13 of J. B. Rosser
and L. Schoenfeld, Approximate formulas for some functions of prime
numbers, Illinois J. Math. 6 (1962), and an application to the Pan
prime-power correction proposed in goldbach-proofs #15328.

We combine the Costa Pereira inequality in Mathlib with exact LCM
computations on 41 short intervals and a persistent logarithmic saving
from 1024 onwards. Every finite check uses kernel reduction.
Written with OpenAI GPT-6 and Codex.
-/
namespace G018Sharp
open Chebyshev Finset
open scoped BigOperators
noncomputable section
variable {a b n k p : ℕ} {x : ℝ}
open Nat (lcmUpto lcmUpto_dvd_lcmUpto lcmUpto_pos lcmUpto_ne_zero factorization_lcmUpto)

def L : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (L n) (n+1)

lemma L_eq (n : ℕ) : L n = lcmUpto n := by
  induction n with
  | zero => simp [L,lcmUpto]
  | succ n ih =>
    rw [L,ih]
    apply Nat.dvd_antisymm
    · refine Nat.lcm_dvd (lcmUpto_dvd_lcmUpto (by omega)) ?_
      exact Finset.dvd_lcm (f:=id) (s:=Icc 1 (n+1)) (show n+1 ∈ Icc 1 (n+1) from mem_Icc.mpr ⟨by omega,le_rfl⟩)
    · refine Finset.lcm_dvd ?_
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
      rcases lt_or_eq_of_le hi₂ with ht|rfl
      · exact Nat.dvd_trans (Finset.dvd_lcm (f:=id) (s:=Icc 1 n) (mem_Icc.mpr ⟨hi₁,by omega⟩))
          (Nat.dvd_lcm_left _ _)
      · exact Nat.dvd_lcm_right _ _

lemma L_pos (n : ℕ) : 0 < L n := by rw [L_eq]; exact lcmUpto_pos _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma prime_balance (ha : 0 < a) (h : b ≤ a) :
    lcmUpto (a+b) ∣ lcmUpto a * (a+b).choose b := by
  have hl := lcmUpto_ne_zero a
  have hj := Nat.choose_ne_zero (show b ≤ a+b by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) (mul_ne_zero hl hj)]
  intro p hp
  rw [Nat.factorization_mul hl hj,Finsupp.add_apply,
    factorization_lcmUpto _ hp,factorization_lcmUpto _ hp]
  by_cases hw : p.log (a+b) ≤ p.log a
  · omega
  have ht : a+b ≤ a*p := by
    exact (show a+b ≤ a*2 by omega).trans (Nat.mul_le_mul_left _ hp.two_le)
  have hh := Nat.log_mono_right (b:=p) ht
  rw [Nat.log_mul_base hp.one_lt ha.ne'] at hh
  have hi : 0 < ((a+b).choose b).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have hpow : a < p^(p.log (a+b)) :=
      lt_of_not_ge (fun hu => hw (Nat.le_log_of_pow_le hp.one_lt hu))
    apply card_pos.mpr
    refine ⟨p.log (a+b),mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt (h.trans_lt hpow),Nat.mod_eq_of_lt hpow,add_comm b a]
    exact Nat.pow_log_le_self p (by omega)
  omega

lemma balanced_choose (h : b ≤ a) (h' : a ≤ b+1) :
    (a+b).choose b ≤ 4^b := by
  rcases (show a=b ∨ a=b+1 by omega) with rfl|rfl
  · refine (Nat.choose_le_two_pow _ _).trans_eq ?_
    rw [← two_mul, pow_mul];rfl
  · rw [show b+1+b = 2*b+1 by omega,← Nat.sum_range_choose_halfway]
    exact single_le_sum (f:=fun i => (2*b+1).choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))

lemma next_half {a b : ℕ} (ha : 0 < a) (h : b ≤ a) (h' : a ≤ b+1) :
    L (a+b) ≤ L a * 4^b := by
  rw [L_eq,L_eq]
  exact (Nat.le_of_dvd (mul_pos (lcmUpto_pos _) (Nat.choose_pos (by omega)))
    (prime_balance ha h)).trans (Nat.mul_le_mul_left _ (balanced_choose h h'))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma universal (n : ℕ) : L n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 1
    · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide
    let a := (n+1)/2
    let b := n/2
    have eq : n=a+b := by unfold a b;omega
    have hh := next_half (show 0<a by omega) (show b≤a by unfold b a;omega)
      (show a≤b+1 by unfold b a;omega)
    have he := ih a (by unfold a;omega)
    rw [eq,pow_add]
    exact hh.trans (Nat.mul_le_mul_right _ he)

def Span (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → P n

lemma span_join {P : ℕ → Prop} {a b c : ℕ}
    (u : Span P a b) (v : Span P (b+1) c) : Span P a c := by
  intro n hn ht
  by_cases h : n ≤ b
  · exact u n hn h
  · exact v n (by omega) ht

def Slack (n : ℕ) : Prop := L n * 2^512 ≤ 4^n
lemma long_cell (a b : ℕ) (h : L b * 2^512 ≤ 4^a) : Span Slack a b := by
  intro n hlo hhi
  have hm : L n ≤ L b := by
    rw [L_eq,L_eq]
    exact Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hhi)
  exact ((Nat.mul_le_mul_right _ hm).trans h).trans
    (Nat.pow_le_pow_right (by decide) hlo)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem long_start : Span Slack 1024 2047 :=
(span_join (span_join (span_join (long_cell 1024 1060 (by decide +kernel))
      (long_cell 1061 1108 (by decide +kernel)))
      (span_join (long_cell 1109 1186 (by decide +kernel))
      (long_cell 1187 1290 (by decide +kernel))))
      (span_join (span_join (long_cell 1291 1446 (by decide +kernel))
      (long_cell 1447 1636 (by decide +kernel)))
      (span_join (long_cell 1637 1912 (by decide +kernel))
      (long_cell 1913 2047 (by decide +kernel)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem slack_all (n : ℕ) (hn : 1024 ≤ n) : Slack n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 2047
    · exact long_start n hn h
    let a := (n+1)/2
    let b := n/2
    have eq : n=a+b := by unfold a b;omega
    have hh := next_half (show 0<a by unfold a;omega) (show b≤a by unfold b a;omega)
      (show a≤b+1 by unfold b a;omega)
    have he : L a*2^512 ≤ 4^a := ih a (by unfold a;omega) (by unfold a;omega)
    unfold Slack
    rw [eq,pow_add]
    exact (Nat.mul_le_mul_right _ hh).trans (by rw [mul_right_comm];exact Nat.mul_le_mul_right _ he)

lemma psi_expl (hx : 0 ≤ x) : psi x ≤ 2*x*Real.log 2 := by
  rw [psi_eq_psi_coe_floor,psi_eq_log_lcmUpto,← L_eq]
  have h := Real.log_le_log (show (0:ℝ) < L ⌊x⌋₊ by exact_mod_cast L_pos _)
    (Nat.cast_le (α:=ℝ) |>.mpr (universal ⌊x⌋₊))
  rw [Nat.cast_pow, Nat.cast_ofNat, show (4:ℝ) = 2^2 by norm_num,
    Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_right (Nat.floor_le hx)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem psi_slack (hx : 1024 ≤ x) : psi x ≤ (2*x-512)*Real.log 2 := by
  have he : 1024 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num;exact hx)
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (show L ⌊x⌋₊ * 2^512 ≤ 4^⌊x⌋₊ from slack_all _ he)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  have hp : (0:ℝ) < L ⌊x⌋₊ := by exact_mod_cast L_pos _
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_pow,
    show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hh
  push_cast at hh
  rw [psi_eq_psi_coe_floor,psi_eq_log_lcmUpto,← L_eq]
  linarith only [hh,mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ x))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

def peak : ℕ := 586637251200
def best : ℝ := Real.log (peak:ℝ) / 19

lemma peak_pos : 0 < peak := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma best_lb : (257/125:ℝ) * Real.log 2 ≤ best := by
  have h : 2^(257*19) ≤ peak^125 := by decide +kernel
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h'
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_pow] at he
  norm_num [best] at he ⊢
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma best_ub : best < (1.4262:ℝ) := by
  have h : peak^32 ≤ 2^1251 := by decide +kernel
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h'
  have := peak_pos
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_pow] at he
  norm_num [best] at he ⊢
  linarith only [he,Real.log_two_lt_d9]


lemma root_bound {d k : ℕ} (hd : 0 < d) (hx : 0 ≤ x)
    (h : x < ((k:ℝ)+1)^d) :
    psi (x ^ (d:ℝ)⁻¹) ≤ Real.log (L k : ℝ) := by
  have hu : x ^ (d:ℝ)⁻¹ < (k:ℝ)+1 :=
    (Real.rpow_inv_lt_iff_of_pos hx (by positivity) (by positivity)).mpr
      (by rw [Real.rpow_natCast];exact h)
  have hk : ⌊x ^ (d:ℝ)⁻¹⌋₊ ≤ k := Nat.le_of_lt_succ
    ((Nat.floor_lt (by positivity)).mpr (by push_cast;exact hu))
  rw [psi_eq_psi_coe_floor,L_eq,← psi_eq_log_lcmUpto]
  exact psi_mono (Nat.cast_le.mpr hk)

def Guard (j : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ⌊Real.sqrt x⌋₊ = j →
    psi x - theta x ≤ best * Real.sqrt x

def test (a t b c : ℕ) : Bool :=
  decide ((t+1)^2 ≤ (b+1)^3 ∧ (t+1)^2 ≤ (c+1)^5 ∧
    (L t * L b * L c)^19 ≤ peak^a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma small_cell (a t b c : ℕ) (h : test a t b c = true) : Span Guard a t := by
  rw [test,decide_eq_true_eq] at h
  obtain ⟨hb,hc,hs⟩ := h
  intro j hlo hhi x hx he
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
  refine (psi_sub_theta_le_psi_add_psi_add_psi x).trans (hroot.trans ?_)
  rw [best]
  linarith only [hg,mul_le_mul_of_nonneg_right hlow hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem small_start : Span Guard 1 1023 :=
(span_join (span_join (span_join (span_join (span_join (small_cell 1 2 2 1 (by decide +kernel))
      (small_cell 3 4 2 1 (by decide +kernel)))
      (span_join (small_cell 5 6 3 2 (by decide +kernel))
      (small_cell 7 8 4 2 (by decide +kernel))))
      (span_join (span_join (small_cell 9 10 4 2 (by decide +kernel))
      (small_cell 11 12 5 2 (by decide +kernel)))
      (span_join (small_cell 13 14 6 2 (by decide +kernel))
      (small_cell 15 16 6 3 (by decide +kernel)))))
      (span_join (span_join (span_join (small_cell 17 18 7 3 (by decide +kernel))
      (small_cell 19 21 7 3 (by decide +kernel)))
      (span_join (small_cell 22 24 8 3 (by decide +kernel))
      (small_cell 25 28 9 3 (by decide +kernel))))
      (span_join (span_join (small_cell 29 30 9 3 (by decide +kernel))
      (small_cell 31 35 10 4 (by decide +kernel)))
      (span_join (small_cell 36 40 11 4 (by decide +kernel))
      (small_cell 41 45 12 4 (by decide +kernel))))))
      (span_join (span_join (span_join (span_join (small_cell 46 52 14 4 (by decide +kernel))
      (small_cell 53 60 15 5 (by decide +kernel)))
      (span_join (small_cell 61 70 17 5 (by decide +kernel))
      (small_cell 71 81 18 5 (by decide +kernel))))
      (span_join (span_join (small_cell 82 96 21 6 (by decide +kernel))
      (small_cell 97 109 22 6 (by decide +kernel)))
      (span_join (small_cell 110 128 25 6 (by decide +kernel))
      (small_cell 129 155 28 7 (by decide +kernel)))))
      (span_join (span_join (span_join (small_cell 156 180 31 7 (by decide +kernel))
      (small_cell 181 224 36 8 (by decide +kernel)))
      (span_join (small_cell 225 270 41 9 (by decide +kernel))
      (small_cell 271 336 48 10 (by decide +kernel))))
      (span_join (span_join (small_cell 337 420 56 11 (by decide +kernel))
      (small_cell 421 528 65 12 (by decide +kernel)))
      (span_join (small_cell 529 660 75 13 (by decide +kernel))
      (span_join (small_cell 661 840 89 14 (by decide +kernel))
      (small_cell 841 1023 101 15 (by decide +kernel))))))))

lemma tangent {y u v : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : u^3=y) (h₂ : v^5=y) :
    (2*y-512) + 2*u^2 + 2*v^2 ≤ 257/125*y := by
  have h₃ : 75*u^2 ≤ 2*y + 15625 := by
    linarith only [h₁,mul_nonneg (sq_nonneg (u-25)) (show 0 ≤ 2*u+25 by positivity)]
  have h₄ : 1715*v^2 ≤ 2*y + 3*7^5 := by
    linarith only [h₂,mul_nonneg (sq_nonneg (v-7))
      (show 0 ≤ 2*v^3+28*v^2+294*v+1029 by positivity)]
  linarith only [hy,h₃,h₄]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma large_range (hx : 0 ≤ x) (ht : 1024 ≤ Real.sqrt x) :
    psi x - theta x ≤ best*Real.sqrt x := by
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
  refine hh.trans ?_
  refine (add_le_add (add_le_add (psi_slack ht) (psi_expl (sq_nonneg u)))
    (psi_expl (sq_nonneg v))).trans ?_
  have hk := mul_le_mul_of_nonneg_right (tangent (Real.sqrt_nonneg x) hu hv h₁ h₂)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [hk,mul_le_mul_of_nonneg_right best_lb (Real.sqrt_nonneg x)]

theorem psi_sub_theta (hx : 0 ≤ x) :
    psi x - theta x ≤ best * Real.sqrt x := by
  by_cases h : x < 1
  · rw [psi_eq_zero_of_lt_two (by linarith),theta_eq_zero_of_le_one h.le,sub_zero]
    exact mul_nonneg ((mul_nonneg (by norm_num) (Real.log_nonneg
      (by norm_num : (1:ℝ) ≤ 2))).trans best_lb) (Real.sqrt_nonneg _)
  by_cases ht : 1024 ≤ Real.sqrt x
  · exact large_range hx ht
  have h1 : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (le_of_not_gt h)
  have hj : ⌊Real.sqrt x⌋₊ < 1024 :=
    (Nat.floor_lt (Real.sqrt_nonneg x)).mpr (by norm_num;linarith)
  exact small_start _ (Nat.le_floor (by rw [Nat.cast_one];exact h1)) (by omega) x hx rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma ratio_361 : lcmUpto 361 = peak * primorial 361 := by
  rw [← L_eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem attained : psi 361 - theta 361 = best*Real.sqrt 361 := by
  have hp : 0 < (peak:ℝ) := by exact_mod_cast peak_pos
  have hq : 0 < (primorial 361:ℝ) := by
    exact_mod_cast (by decide +kernel : 0 < primorial 361)
  have hs : Real.sqrt 361 = 19 := by
    rw [show (361:ℝ)=19^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [theta_eq_log_primorial,show ⌊(361:ℝ)⌋₊=361 by norm_num,hs,
    show psi 361=Real.log (lcmUpto 361 : ℝ) by simpa using psi_eq_log_lcmUpto 361,
    ratio_361,Nat.cast_mul,Real.log_mul hp.ne' hq.ne',best]
  ring

theorem optimal :
    (∀ x : ℝ, 0 < x → (psi x-theta x)/Real.sqrt x ≤ best) ∧
    (psi 361-theta 361)/Real.sqrt 361 = best ∧ best < 1.4262 := by
  refine ⟨fun x hx => (div_le_iff₀ (by positivity)).mpr (psi_sub_theta hx.le),?_,best_ub⟩
  rw [attained,mul_div_cancel_right₀ _ (by positivity)]

theorem chebyshev_bound (hx : 0 < x) :
    psi x - theta x < 1.4262 * Real.sqrt x :=
  (psi_sub_theta hx.le).trans_lt (mul_lt_mul_of_pos_right best_ub (by positivity))

def wt (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k:ℝ) else 0

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime vonMangoldt_le_log)

def defect (k : ℕ) := vonMangoldt k - wt k
def loss (n : ℕ) :=
  (∑ p ∈ range (n+1), vonMangoldt p * vonMangoldt (n-p)) -
  ∑ p ∈ range (n+1), wt p * wt (n-p)

lemma wt_mem (k : ℕ) : 0 ≤ wt k ∧ wt k ≤ vonMangoldt k := by
  by_cases h : k.Prime
  · rw [wt,ite_eq_left h,vonMangoldt_apply_prime h]
    exact ⟨Real.log_natCast_nonneg _,le_rfl⟩
  · rw [wt,ite_eq_right h]
    exact ⟨le_rfl,vonMangoldt_nonneg⟩

lemma defect_sum (n : ℕ) :
    ∑ i ∈ range (n+1), defect i = psi n - theta n := by
  have he : range (n+1) = insert 0 (Ioc 0 n) := by
    ext j
    rw [mem_range,mem_insert,mem_Ioc]
    omega
  rw [he,sum_insert (by simp),psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  have hz : defect 0 = 0 := by simp [defect,wt]
  rw [hz,zero_add]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Nat.Prime i
  · simp [defect,wt,h,vonMangoldt_apply_prime h]
  · simp [defect,wt,h]

lemma pointwise_log (h : k ≤ n) : vonMangoldt k ≤ Real.log n := by
  by_cases h0 : k=0
  · subst k
    simpa using Real.log_natCast_nonneg n
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr h))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem loss_bound (n : ℕ) :
    0 ≤ loss n ∧ loss n ≤ 2*best*Real.sqrt n*Real.log n := by
  have hlog := Real.log_natCast_nonneg n
  constructor
  · apply sub_nonneg.mpr
    exact sum_le_sum (fun i _ => mul_le_mul (wt_mem i).2 (wt_mem (n-i)).2
      (wt_mem _).1 vonMangoldt_nonneg)
  have h : loss n ≤ ∑ i ∈ range (n+1), (defect i + defect (n-i))*Real.log n := by
    rw [loss,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    have h₁ := mul_le_mul_of_nonneg_left (pointwise_log (Nat.sub_le n i))
      (sub_nonneg.mpr (wt_mem i).2)
    have h₂ := mul_le_mul_of_nonneg_right ((wt_mem i).2.trans (pointwise_log hu))
      (sub_nonneg.mpr (wt_mem (n-i)).2)
    unfold defect
    linarith only [h₁,h₂]
  have ht : ∑ i ∈ range (n+1), defect (n-i) = ∑ i ∈ range (n+1), defect i := by
    simpa using sum_range_reflect defect (n+1)
  rw [← sum_mul,sum_add_distrib,ht,defect_sum,← two_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (psi_sub_theta (Nat.cast_nonneg n)) (by norm_num)) hlog)

theorem one_log (n : ℕ) :
    0 ≤ loss n ∧ loss n ≤ 2.8524 * Real.sqrt n * Real.log n := by
  have h := loss_bound n
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [best_ub]) (Real.sqrt_nonneg _))
    (Real.log_natCast_nonneg _))⟩

end
end G018Sharp

/- The statement in the Pan correction proposal (PR 15328).
   The stronger estimate above is uniform also at 0 and 1. -/
theorem Conjectures.Goldbach.FrontierPanPrimePowerCorrectionOneLog :
    (∀ N : ℕ, 2 ≤ N →
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let D : ℝ := (∑ p ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (N - p)) -
    ∑ p ∈ Finset.range (N + 1), w p * w (N - p)
  0 ≤ D ∧ D ≤ 12 * Real.sqrt N * Real.log N) := by
  intro n _
  have h := G018Sharp.one_log n
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (Real.log_natCast_nonneg _))⟩
