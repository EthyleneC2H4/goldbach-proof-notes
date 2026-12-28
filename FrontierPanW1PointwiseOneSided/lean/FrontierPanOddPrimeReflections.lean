import Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity.Goldbach.SingleNPan
/-!
Uniform bounds for the odd-argument Pan sum in proposal 15333.
This includes a self-contained copy of our logarithmic prime-power bound.
We use the published divisor-swap lemmas of SingleNPan.lean, by the Goldbach
Frontier authors (Apache 2.0, revision 4c2cd0c1ac63 in goldbach-proofs).
The source of the divisor envelope is cited with its proof below.
OpenAI GPT-6 and Codex assisted with the mathematics and formalization.
-/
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
namespace G018PanBound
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
end G018PanBound


namespace G018PanOdd
open Goldbach.SingleN G018PanBound Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical
noncomputable section
variable {d j k m n p t N K D : ℕ} {x B δ α ε : ℝ}

def lambdaDiv (j : ℕ) := (ArithmeticFunction.moebius j:ℝ) * Real.log j


lemma lambdaDiv_bound (hd : d ≤ N) : |lambdaDiv d| ≤ Real.log N := by
  have hm : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast (show |ArithmeticFunction.moebius d| ≤ 1 from ArithmeticFunction.abs_moebius_le_one)
  rw [lambdaDiv,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  refine (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hm).trans ?_
  by_cases h : d=0
  · simpa [h] using Real.log_natCast_nonneg N
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hd)

lemma logarithm (hN : 2 ≤ N) : 1/2 ≤ Real.log N := by
  linarith only [Real.log_two_gt_d9,Real.log_le_log
    (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hN : (2:ℝ) ≤ N)]

lemma power_grows {a H : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, H ≤ (n:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop H)

lemma log_grows (H : ℝ) : ∀ᶠ n : ℕ in atTop, H ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop H)

def longPart (K m : ℕ) :=
  ∑ j ∈ m.divisors.filter (fun j => (K+1)*j ≤ m), lambdaDiv j

def pool (N K : ℕ) :=
  ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N-1)/k),
    if Odd (k*j) then lambdaDiv j * vonMangoldt (N-k*j) else 0

def primes (N : ℕ) :=
  ∑ p ∈ Ico 2 N, if Nat.Prime p ∧ Nat.Prime (N-p)
    then vonMangoldt p * vonMangoldt (N-p) else 0

def inside (N p : ℕ) := Odd (N-p) ∧ ¬IsPrimePow (N-p) ∧ p.Prime ∧ p.Coprime N
def reflected (K N p : ℕ) := if inside N p then longPart K (N-p) * Real.log p else 0
def summed (K N : ℕ) := ∑ p ∈ (Icc 0 N).filter (inside N), longPart K (N-p)*Real.log p

def packet (K m p : ℕ) :=
  if Odd m then (-vonMangoldt m - longPart K m) * vonMangoldt p else 0

lemma divisors_short (K m : ℕ) :
    ∑ j ∈ m.divisors, (if m/j ≤ K then lambdaDiv j else 0) =
      -vonMangoldt m - longPart K m := by
  rw [vonMangoldt_eq_neg_sum,neg_neg,eq_sub_iff_add_eq]
  let S := m.divisors
  have hs : S.filter (fun j => (K+1)*j ≤ m) = S.filter (fun j => ¬ m/j ≤ K) := by
    ext j
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro hj
    have hp := Nat.pos_of_mem_divisors hj
    rw [not_le,← Nat.le_div_iff_mul_le hp]
    rfl
  rw [← sum_filter,longPart]
  change (∑ j ∈ S.filter (fun j => m/j ≤ K), lambdaDiv j) +
    ∑ j ∈ S.filter (fun j => (K+1)*j ≤ m), lambdaDiv j = ∑ j ∈ S, lambdaDiv j
  rw [hs,sum_filter_add_sum_filter_not]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma evaluate_pool (N K : ℕ) :
    pool N K = ∑ m ∈ Icc 1 (N-1), packet K m (N-m) := by
  let G (d k : ℕ) := if k ≤ K then
    (if Odd (k*d) then lambdaDiv d * vonMangoldt (N-k*d) else 0) else 0
  have h₀ : pool N K = ∑ k ∈ Icc 1 (N-1), ∑ d ∈ Icc 1 ((N-1)/k), G d k := by
    let f (k : ℕ) := ∑ d ∈ Icc 1 ((N-1)/k), if Odd (k*d)
      then lambdaDiv d * vonMangoldt (N-k*d) else 0
    have he : ∑ k ∈ Icc 1 (N-1), ∑ d ∈ Icc 1 ((N-1)/k), G d k =
        ∑ k ∈ (Icc 1 (N-1)).filter (fun k => k ≤ K), f k := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ K <;> simp [G,f,hk]
    rw [he]
    symm
    refine sum_subset ?_ ?_
    · intro k hk
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,h₂⟩
    · intro k hk hbad
      have hn : N-1 < k := lt_of_not_ge (fun h =>
        hbad (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩,(mem_Icc.mp hk).2⟩))
      simp [f,Nat.div_eq_of_lt hn]
  rw [h₀,← sum_hyperbola_swap _ G,← sum_divisors_swap]
  refine sum_congr rfl fun m _ => ?_
  have he (d : ℕ) (hd : d ∈ m.divisors) : m/d*d=m :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  by_cases ho : Odd m
  · rw [packet,ite_eq_left ho,← divisors_short,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    unfold G
    rw [he d hd,ite_eq_left ho,ite_mul,zero_mul]
  · rw [packet,ite_eq_right ho]
    refine sum_eq_zero fun d hd => ?_
    unfold G
    rw [he d hd,ite_eq_right ho,ite_self]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma pool_reflect (N K : ℕ) : pool N K = ∑ p ∈ range (N+1), packet K (N-p) p := by
  have hs : Icc 1 (N-1) ⊆ range (N+1) :=
    fun i hi => mem_range.mpr (by have := mem_Icc.mp hi;omega)
  have he : ∑ m ∈ Icc 1 (N-1), packet K m (N-m) =
      ∑ m ∈ range (N+1), packet K m (N-m) := by
    refine sum_subset hs ?_
    intro m hm hh
    rw [mem_range] at hm
    rw [mem_Icc] at hh
    rcases (show m=0 ∨ m=N by omega) with rfl|rfl <;> simp [packet]
  rw [evaluate_pool,he,← sum_range_reflect (fun m => packet K m (N-m))]
  refine sum_congr rfl fun p hp => ?_
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hp))]

lemma primes_formula (N : ℕ) :
    primes N = ∑ p ∈ range (N+1), wt p * wt (N-p) := by
  have he (p : ℕ) : (if p.Prime ∧ Nat.Prime (N-p) then
      vonMangoldt p * vonMangoldt (N-p) else 0) = wt p * wt (N-p) := by
    by_cases h : Nat.Prime p <;> by_cases k : Nat.Prime (N-p) <;>
      simp [wt,h,k,ArithmeticFunction.vonMangoldt_apply_prime]
  simp_rw [primes,he]
  refine sum_subset (fun i hi => mem_range.mpr (by have := mem_Ico.mp hi;omega)) ?_
  intro i hi hn
  rw [mem_range] at hi
  rw [mem_Ico] at hn
  by_cases hp : i.Prime
  · have hf := hp.two_le
    have hu : i=N := by omega
    simp [hu,wt]
  · simp [wt,hp]

lemma reflected_formula (K N : ℕ) : summed K N = ∑ p ∈ range (N+1), reflected K N p := by
  rw [summed,sum_filter]
  have h : Icc 0 N = range (N+1) := by ext i;rw [mem_Icc,mem_range];omega
  rw [h]
  rfl

lemma prime_empty (h : 1 ≤ K) (hp : m.Prime) : longPart K m = 0 := by
  unfold longPart
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨hm,hl⟩ := mem_filter.mp hj
  rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mem_divisors hm) with h'|rfl
  · simp [h',lambdaDiv]
  · have hv := Nat.mul_le_mul_right j (by omega : 2 ≤ K+1)
    have hh := hp.pos
    omega

lemma defect_nn (N : ℕ) : 0 ≤ defect N := sub_nonneg.mpr (wt_mem _).2
def toll (N p : ℕ) := if p ∈ N.divisors then vonMangoldt p else 0
lemma toll_nn (N p : ℕ) : 0 ≤ toll N p := by
  unfold toll
  split <;> simp only [vonMangoldt_nonneg,le_refl]

lemma toll_sum (N : ℕ) : ∑ p ∈ range (N+1), toll N p ≤ Real.log N := by
  unfold toll
  rw [← sum_filter,← ArithmeticFunction.vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ => vonMangoldt_nonneg)

lemma price_lower (h : IsPrimePow m) (hp : ¬Nat.Prime m) :
    1 ≤ 2 * defect m := by
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  rw [defect,wt,ite_eq_right hp,sub_zero,ArithmeticFunction.vonMangoldt_apply_pow
    (by omega : k ≠ 0),ArithmeticFunction.vonMangoldt_apply_prime hp']
  linarith only [logarithm hp'.two_le]

def price (N p : ℕ) :=
  defect p + toll N p + 2*Real.log N*defect (N-p)

lemma price_nn (N p : ℕ) : 0 ≤ price N p := by
  have a := defect_nn p
  have b := toll_nn N p
  have c := defect_nn (N-p)
  have h := Real.log_natCast_nonneg N
  unfold price
  positivity

lemma lost_prime (hn : 6 ≤ N) (hp : p ≤ N) (ho : Odd (N-p))
    (hm : ¬ Nat.Prime (N-p)) (hf : ¬ inside N p) :
    vonMangoldt p ≤ price N p := by
  have h1 := defect_nn p
  have h2 := toll_nn N p
  have hL := Real.log_natCast_nonneg N
  have h3 : 0 ≤ 2 * Real.log N * defect (N-p) :=
    mul_nonneg (by positivity) (defect_nn _)
  unfold price
  by_cases hh : p.Prime
  · by_cases hc : p.Coprime N
    · have hr : IsPrimePow (N-p) := not_not.mp (fun h => hf ⟨ho,h,hh,hc⟩)
      have hb := mul_le_mul_of_nonneg_left (price_lower hr hm) hL
      linarith only [hb,h1,h2,pointwise_log hp]
    · have hdiv : p ∣ N := not_not.mp (fun hd => hc (hh.coprime_iff_not_dvd.mpr hd))
      rw [toll,ite_eq_left (Nat.mem_divisors.mpr ⟨hdiv,by omega⟩)]
      linarith only [h1,h3]
  · have he : defect p = vonMangoldt p := by simp [defect,wt,hh]
    linarith only [he,h2,h3]

lemma opposite (hn : 6 ≤ N) (he : Even N) (ho : ¬ Odd (N-p)) :
    wt p * wt (N-p) = 0 := by
  by_cases hp : Nat.Prime (N-p)
  · have ht := hp.eq_two_or_odd.resolve_right (mt Nat.odd_iff.mpr ho)
    have hv : ¬p.Prime := by
      intro h
      have he' := h.eq_two_or_odd
      rw [even_iff_two_dvd] at he
      omega
    simp [wt,hv]
  · simp [wt,hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma point (hn : 6 ≤ N) (he : Even N) (hp : p ≤ N) (hK : 1 ≤ K)
    (hb : 0 ≤ B) (hh : |longPart K (N-p)| ≤ B) :
    |packet K (N-p) p + wt p*wt (N-p) + reflected K N p| ≤
      vonMangoldt p*vonMangoldt (N-p) - wt p*wt (N-p) + B*price N p := by
  have h0 : 0 ≤ vonMangoldt p*vonMangoldt (N-p) - wt p * wt (N-p) :=
    sub_nonneg.mpr (mul_le_mul (wt_mem _).2 (wt_mem _).2 (wt_mem _).1 vonMangoldt_nonneg)
  have h₁ := mul_nonneg hb (price_nn N p)
  by_cases ho : Odd (N-p)
  · rw [packet,ite_eq_left ho]
    have haux : |reflected K N p - longPart K (N-p) * vonMangoldt p| ≤ B*price N p := by
      by_cases hin : inside N p
      · rw [reflected, ite_eq_left hin,ArithmeticFunction.vonMangoldt_apply_prime hin.2.2.1,
          sub_self,abs_zero]
        exact h₁
      rw [reflected,ite_eq_right hin,zero_sub,abs_neg]
      by_cases hm : Nat.Prime (N-p)
      · rw [prime_empty hK hm,zero_mul,abs_zero]
        exact h₁
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul hh (lost_prime hn hp ho hm hin) vonMangoldt_nonneg hb
    rw [abs_le] at haux ⊢
    constructor <;> linarith only [h0,haux]
  · have hin : ¬ inside N p := fun h => ho h.1
    rw [packet,ite_eq_right ho,reflected,ite_eq_right hin,zero_add,add_zero,
      opposite hn he ho,abs_zero]
    rw [opposite hn he ho] at h0
    exact add_nonneg h0 h₁

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma measured (hN : 6 ≤ N) (he : Even N) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hL : 1 ≤ Real.log N)
    (hb : ∀ m ≤ N, |longPart K m| ≤ B) :
    |pool N K + primes N + summed K N| ≤ 10 * Real.sqrt N * B * Real.log N := by
  have hp : (1:ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1≤N by omega))
  have hlog := Real.log_natCast_nonneg N
  have hbase : 0 ≤ B := by linarith
  have ht : |pool N K + primes N + summed K N| ≤
      G018PanBound.loss N + B * (∑ p ∈ range (N+1), price N p) := by
    rw [pool_reflect,primes_formula,reflected_formula,← sum_add_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [G018PanBound.loss,← sum_sub_distrib, mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun p h => point hN he (Nat.le_of_lt_succ (mem_range.mp h)) hK hbase
      (hb _ (Nat.sub_le _ _)))
  have hf : ∑ p ∈ range (N+1), defect (N-p) = ∑ p ∈ range (N+1), defect p := by
    simpa using sum_range_reflect defect (N+1)
  have hm : ∑ p ∈ range (N+1), defect p ≤ 2 * Real.sqrt N := by
    rw [defect_sum]
    exact (psi_sub_theta (Nat.cast_nonneg N)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [best_ub]) (Real.sqrt_nonneg _))
  have hn : ∑ p ∈ range (N+1), price N p ≤ 7 * Real.sqrt N * Real.log N := by
    unfold price
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,hf]
    have h₁ := mul_le_mul_of_nonneg_left hm hlog
    have h₂ := mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg (N:ℝ))
    have h₃ := mul_le_mul_of_nonneg_right hp hlog
    linarith only [hm,toll_sum N,h₁,h₂,h₃]
  have hx : G018PanBound.loss N ≤ 3*Real.sqrt N*B*Real.log N := by
    refine (G018PanBound.one_log _).2.trans ?_
    have h₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (N:ℝ))) hlog
    linarith only [h₀, mul_nonneg (Real.sqrt_nonneg (N:ℝ)) hlog]
  exact ht.trans ((add_le_add hx (mul_le_mul_of_nonneg_left hn hbase)).trans (le_of_eq (by ring)))

lemma long_bound (hm : m ≤ N) :
    |longPart K m| ≤ (m.divisors.card:ℝ) * Real.log N := by
  rw [longPart]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ m.divisors.filter (fun j => (K+1)*j ≤ m), Real.log N := by
      refine sum_le_sum fun d hd => ?_
      have hv := Nat.mem_divisors.mp (mem_filter.mp hd).1
      exact lambdaDiv_bound ((Nat.le_of_dvd (Nat.pos_of_ne_zero hv.2) hv.1).trans hm)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (Real.log_natCast_nonneg _)


/- Divisor envelope from DyadicMixedB4DivisorGrowth.divisorPower in
   B13BilateralVaughanReduction.lean, in goldbach-proofs d5e808a6b95e.
   The same Apache-2.0 source is noted below. -/
/- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem thin_divisor_power (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)


lemma divisor_max (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, (m.divisors.card:ℝ) ≤ (N:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk₀ : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : (2:ℝ) ≤ ε*k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hk).le
  obtain ⟨C,hC,hD⟩ := thin_divisor_power k (by exact_mod_cast hk₀)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN m hm
  have hx : C ≤ (N:ℝ) := hN
  have hR : 0 < (N:ℝ)^ε := Real.rpow_pos_of_pos (by linarith) _
  rcases eq_or_ne m 0 with rfl|hne
  · simpa using hR.le
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt (by exact_mod_cast hk₀ : 0 < k)) hR.le
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  calc
    _ ≤ C*m := hD m (Nat.pos_of_ne_zero hne)
    _ ≤ (N:ℝ) * N := mul_le_mul hx (Nat.cast_le.mpr hm) (by positivity) (by positivity)
    _ = (N:ℝ)^(2:ℝ) := by norm_num [sq]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hC.trans hx) hk1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem estimate (hα : 1/2 < α) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ K : ℕ, 1 ≤ K →
      |pool N K + primes N + summed K N| ≤ ε*(N:ℝ)^α := by
  let δ : ℝ := (α-1/2)/4
  have hd : 0 < δ := by unfold δ;linarith
  have ht : ∀ᶠ N : ℕ in atTop, Real.log N ≤ (N:ℝ)^δ := by
    have h := (isLittleO_log_rpow_rpow_atTop 1 hd).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
    simpa only [Real.rpow_one,Real.norm_eq_abs,one_mul,abs_of_nonneg
      (Real.log_natCast_nonneg _),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hN
  filter_upwards [eventually_ge_atTop 6,log_grows 1,ht,divisor_max hd,
    power_grows (H:=10/ε) hd] with N hN hL hl hv hB he K hK
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hpow : 1 ≤ (N:ℝ)^δ := hL.trans hl
  have hlog := Real.log_natCast_nonneg N
  have hb : 10 ≤ ε*(N:ℝ)^δ := by
    rw [div_le_iff₀ hε] at hB
    rwa [mul_comm]
  have hterm (m : ℕ) (hm : m ≤ N) : |longPart K m| ≤ (N:ℝ)^δ * Real.log N :=
    (long_bound hm).trans (mul_le_mul_of_nonneg_right (hv m hm) hlog)
  refine (measured hN he hK (one_le_mul_of_one_le_of_one_le hpow hL) hL hterm).trans ?_
  calc
    _ ≤ (ε*(N:ℝ)^δ)*Real.sqrt N*((N:ℝ)^δ * (N:ℝ)^δ)*(N:ℝ)^δ := by gcongr
    _ = ε*((N:ℝ)^(1/2:ℝ)*((N:ℝ)^δ)^4) := by rw [Real.sqrt_eq_rpow];ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      congr 2
      unfold δ
      push_cast
      ring

end
end G018PanOdd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem Conjectures.Goldbach.FrontierPanOddPrimeReflections :
    (∀ α : ℝ, 1 / 2 < α → ∀ η : ℝ, 0 < η →
    ∃ N₀ : ℕ, 6 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ K : ℕ, 1 ≤ K →
      let F := fun m : ℕ => ∑ d ∈ m.divisors with (K + 1) * d ≤ m,
        (ArithmeticFunction.moebius d : ℝ) * Real.log d
      let O := ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
        if Odd (k * j) then (ArithmeticFunction.moebius j : ℝ) * Real.log j *
          ArithmeticFunction.vonMangoldt (N - k * j) else 0
      let P := ∑ p ∈ Finset.Ico 2 N, if p.Prime ∧ (N - p).Prime then
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (N - p) else 0
      let C := ∑ x ∈ (Finset.Icc 0 N).filter (fun x => Odd (N - x) ∧
        ¬ IsPrimePow (N - x) ∧ x.Prime ∧ x.Coprime N), F (N - x) * Real.log x
      |O + P + C| ≤ η * (N : ℝ) ^ α) := by
  intro α hα η hη
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (G018PanOdd.estimate hα hη)
  refine ⟨max N 6,le_max_right _ _,?_⟩
  intro n hn he K hK F O P C
  have hh := hN n ((le_max_left _ _).trans hn) he K hK
  have hc : C = G018PanOdd.summed K n := by
    unfold C G018PanOdd.summed
    apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_filter,G018PanOdd.inside]
    · exact fun _ _ => rfl
  rw [hc]
  exact hh
