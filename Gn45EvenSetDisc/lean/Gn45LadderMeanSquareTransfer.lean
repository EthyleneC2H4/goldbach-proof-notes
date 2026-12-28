import Mathlib

/- Uniform mean square transfer for the GN45 colored ladder problem.
The statement and the earlier proposed cubic and singular-product tasks
are due to coldbean-s (PR 15423 in CGandGameEngineLearner/goldbach-proofs).
We include independent proofs of both estimates and our single-log
prime-power correction. The summation of the new failures over halves
adapts GrhGoldbachExceptionDensity.lean, lines 2922-3054, from that repository,
revision c894b6d00cc7340f8403eb184fb236e62ccf7934 (Apache-2.0).
By summing squared errors over all shifts before bounding them we avoid
any loss in the exponent, including a logarithmic multiplicity loss.
Written with OpenAI GPT-6 and Codex. -/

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
namespace G018TransferSharp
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
end G018TransferSharp

/-!
Cubic lower bound for the weighted ladder. The recurrence and the target
are those proposed by coldbean-s in goldbach-proofs PR 15423. This proof
uses a twelfth power potential. Its exponents differ in the first and
last pairs of steps to control boundary losses. The constant 2139/10000
improves the proposed 27/128. Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018TransferCubic
open Finset
variable {a j k p s : ℕ} {H Z : ℕ → ℕ}

lemma price (x y r t : ℕ) :
    (r+t)^(r+t) * (x^r*y^t) ≤ r^r*t^t*(x+y)^(r+t) := by
  by_cases hr : r=0
  · subst r
    simp only [zero_add,pow_zero,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  by_cases ht : t=0
  · subst t
    simp only [add_zero,pow_zero,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have h₂ : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  let c : ℝ := r+t
  have h₃ : 0 < c := by dsimp [c];positivity
  have hh := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : 0 ≤ (r:ℝ)/c) (by positivity : 0 ≤ (t:ℝ)/c)
    (by positivity : 0 ≤ (x:ℝ)/r) (by positivity : 0 ≤ (y:ℝ)/t)
    (by rw [← add_div];exact div_self h₃.ne')
  rw [show (r:ℝ)/c*(x/r)+t/c*(y/t)=((x:ℝ)+y)/c by field_simp] at hh
  have hl := pow_le_pow_left₀ (by positivity) hh (r+t)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (r:ℝ)/c * ↑(r+t) = r by push_cast; exact div_mul_cancel₀ _ h₃.ne',
    show (t:ℝ)/c * ↑(r+t) = t by push_cast; exact div_mul_cancel₀ _ h₃.ne',
    Real.rpow_natCast,Real.rpow_natCast,div_pow,div_pow,div_pow,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at hl
  rw [mul_comm _ (c ^ (r+t)),mul_comm _ ((r:ℝ)^r*t^t)] at hl
  dsimp [c] at hl
  exact_mod_cast hl

def u (a : ℕ) (H Z : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => Z (2*(i+1)) + H (i+1)*u a H Z i

def recRule (a : ℕ) (H Z : ℕ → ℕ) :=
  Z 0 = 1 ∧ Z 1 = a ∧ ∀ i, Z (i+2) = a * Z (i+1) + H ((i+2)/2) * Z i

lemma odd (h : recRule a H Z) (j : ℕ) : Z (2*j+1) = a * u a H Z j := by
  induction j with
  | zero => simpa [u] using h.2.1
  | succ j ih =>
    have ht := h.2.2 (2*j+1)
    rw [show 2*j+1+2=2*(j+1)+1 by omega,show (2*(j+1)+1)/2=j+1 by omega,
      show 2*j+1+1=2*(j+1) by omega,ih] at ht
    rw [ht,u];ring

lemma step (h : recRule a H Z) (j : ℕ) :
    Z (2*(j+1)) = a^2*u a H Z j + H (j+1)*Z (2*j) := by
  rw [show 2*(j+1)=2*j+2 by ring,h.2.2,show (2*j+2)/2=j+1 by omega,odd h j]
  ring

def potential (a : ℕ) (H Z : ℕ → ℕ) (j p : ℕ) :=
  Z (2*j)^p * (u a H Z j)^(12-p)
def mass (a : ℕ) (H : ℕ → ℕ) (j : ℕ) :=
  65536^j * a^(8*j) * (∏ i ∈ Icc 1 j, H i)^8

def bound (a : ℕ) (H Z : ℕ → ℕ) (j p m d : ℕ) :=
  m * mass a H j ≤ d * potential a H Z j p

lemma base (h : recRule a H Z) (p : ℕ) : bound a H Z 0 p 1 1 := by
  simp [bound,mass,potential,h.1,u]

lemma move {m d b c : ℕ} (h : bound a H Z j p m d)
    (h₁ : b*65536*(a^8*H (j+1)^8)*potential a H Z j p ≤ c*potential a H Z (j+1) s) :
    bound a H Z (j+1) s (b*m) (c*d) := by
  have hn : mass a H (j+1)=65536*(a^8*H (j+1)^8)*mass a H j := by
    unfold mass
    rw [prod_Icc_succ_top (by omega),pow_succ,mul_add 8 j 1,pow_add,mul_pow];ring
  unfold bound
  rw [hn]
  calc
    _ = (b*65536*(a^8*H (j+1)^8)) * (m*mass a H j) := by ring
    _ ≤ (b*65536*(a^8*H (j+1)^8)) * (d*potential a H Z j p) := Nat.mul_le_mul_left _ h
    _ = d * (b*65536*(a^8*H (j+1)^8)*potential a H Z j p) := by ring
    _ ≤ d * (c*potential a H Z (j+1) s) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

lemma jump5_4 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 4 (14348907*m) (9765625*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 5 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 67500000000 by decide)
  calc
    _ = (9765625 * (12-4)^(12-4) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (9765625 * 4^4 * 5^5 * (Z (2*(j+1)))^4) *
        ((5+3)^(5+3) * ((Z (2*(j+1)))^5*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump4_4 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 4 m d) :
    bound a H Z (j+1) 4 (1*m) (1*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 4
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 4
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4294967296 by decide)
  calc
    _ = (1 * (12-4)^(12-4) * (H (j+1)*u a H Z j)^4) *
        ((4+4)^(4+4) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (1 * 4^4 * 4^4 * (Z (2*(j+1)))^4) *
        ((4+4)^(4+4) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump4_5 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 4 m d) :
    bound a H Z (j+1) 5 (823543*m) (1769472*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 4
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 3 4
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 452984832 by decide)
  calc
    _ = (1769472 * (12-5)^(12-5) * (H (j+1)*u a H Z j)^4) *
        ((4+4)^(4+4) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (1769472 * 4^4 * 4^4 * (Z (2*(j+1)))^5) *
        ((3+4)^(3+4) * ((Z (2*(j+1)))^3*(H (j+1)*u a H Z j)^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump5_5 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 5 (11816941917501*m) (13421772800000*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5529600000 by decide)
  calc
    _ = (13421772800000 * (12-5)^(12-5) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (13421772800000 * 4^4 * 5^5 * (Z (2*(j+1)))^5) *
        ((4+3)^(4+3) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump5_6 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 6 (387420489*m) (819200000*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 3 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 583200000 by decide)
  calc
    _ = (819200000 * (12-6)^(12-6) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (819200000 * 4^4 * 5^5 * (Z (2*(j+1)))^6) *
        ((3+3)^(3+3) * ((Z (2*(j+1)))^3*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump6_6 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 6 m d) :
    bound a H Z (j+1) 6 (9765625*m) (16777216*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 6
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 2
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12230590464 by decide)
  calc
    _ = (16777216 * (12-6)^(12-6) * (H (j+1)*u a H Z j)^2) *
        ((4+6)^(4+6) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (16777216 * 4^4 * 6^6 * (Z (2*(j+1)))^6) *
        ((4+2)^(4+2) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump6_8 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 6 m d) :
    bound a H Z (j+1) 8 (9765625*m) (47775744*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 6
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 2 2
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 191102976 by decide)
  calc
    _ = (47775744 * (12-8)^(12-8) * (H (j+1)*u a H Z j)^2) *
        ((4+6)^(4+6) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (47775744 * 4^4 * 6^6 * (Z (2*(j+1)))^8) *
        ((2+2)^(2+2) * ((Z (2*(j+1)))^2*(H (j+1)*u a H Z j)^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump8_12 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 8 m d) :
    bound a H Z (j+1) 12 (531441*m) (16777216*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 8
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 0 0
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4294967296 by decide)
  calc
    _ = (16777216 * (12-12)^(12-12) * (H (j+1)*u a H Z j)^0) *
        ((4+8)^(4+8) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^8)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (16777216 * 4^4 * 8^8 * (Z (2*(j+1)))^12) *
        ((0+0)^(0+0) * ((Z (2*(j+1)))^0*(H (j+1)*u a H Z j)^0)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma middle (h : recRule a H Z) (j : ℕ) :
    bound a H Z (j+1) 4 14348907 9765625 := by
  induction j with
  | zero => exact jump5_4 h (base h 5)
  | succ i ih => simpa only [one_mul] using jump4_4 h ih

theorem lift {m d : ℕ} (hb : bound a H Z k 12 m d)
    (hd : 0 < d) (hn : 2139^4*d ≤ 10000^4*m) :
    2139 * 16^k * a^(2*k) * (∏ j ∈ Icc 1 k, H j)^2 ≤ 10000 * Z (2*k)^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ hd
  have he : d * Z (2*k)^12 = d * potential a H Z k 12 := by simp [potential]
  calc
    _ = 2139^4*d*mass a H k := by
      unfold mass
      simp only [mul_pow,← pow_mul]
      rw [mul_comm k 4,show 65536=16^4 by decide,pow_mul 16 4 k]
      ring
    _ ≤ _ := Nat.mul_le_mul_right (mass a H k) hn
    _ = 10000^4*(m*mass a H k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (10000^4) hb
    _ = _ := by rw [← he];ring

theorem strengthened (h : recRule a H Z) {k : ℕ} (hk : 1 ≤ k) :
    2139 * 16^k * a^(2*k) * (∏ j ∈ Icc 1 k, H j)^2 ≤ 10000 * Z (2*k)^3 := by
  match k with
  | 0 => omega
  | 1 => exact lift (jump8_12 h (base h 8)) (by decide) (by decide +kernel)
  | 2 => exact lift (jump8_12 h (jump6_8 h (base h 6))) (by decide) (by decide +kernel)
  | 3 => exact lift (jump8_12 h (jump6_8 h (jump6_6 h (base h 6)))) (by decide) (by decide +kernel)
  | 4 => exact lift (jump8_12 h (jump6_8 h (jump5_6 h (jump5_5 h (base h 5)))))
               (by decide) (by decide +kernel)
  | n+5 => exact lift (jump8_12 h (jump6_8 h (jump5_6 h (jump4_5 h (middle h n)))))
               (by decide) (by decide +kernel)
end G018TransferCubic

/-!
Window product in the colored ladder problem. Statement proposed in
goldbach-proofs PR 15423 by coldbean-s. The argument counts distinct
prime divisors by residue class, charges the remaining terms to the
length in bits and telescopes the sum of an inverse square majorant.
Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018TransferWindow
open Finset
noncomputable section
variable {p n N j k b m : ℕ}

def small := (Icc 5 192).filter Nat.Prime
def large (N : ℕ) := (Icc 193 N).filter Nat.Prime
def D (m : ℕ) := m.primeFactors.filter fun p => 5 ≤ p
def v (p : ℕ) := 1 / ((p:ℝ)-2)
def S (m : ℕ) := ∏ p ∈ D m, (1+v p)
def L (m : ℕ) := ∑ p ∈ D m, v p
def hits (b k p : ℕ) := (range (2*k+1)).filter fun i => p ∣ b+6*i

lemma v_pos (hp : 5 ≤ p) : 0 < v p := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  exact one_div_pos.mpr (by linarith)

lemma cnt (b k : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    (hits b k p).card ≤ 2*k/p+1 := by
  suffices (hits b k p).card ≤ (range (2*k/p+1)).card by rwa [card_range] at this
  have hc : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hh := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  apply card_le_card_of_injOn (fun i => i/p)
  · intro i hi
    simp only [Finset.mem_coe,hits,mem_filter,mem_range] at hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hi.1)))
  · intro i hi j hj he
    change i/p=j/p at he
    simp only [Finset.mem_coe,hits,mem_filter,mem_range] at hi hj
    have heq : b+6*i ≡ b+6*j [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hi.2).trans (Nat.modEq_zero_iff_dvd.mpr hj.2).symm
    have hx := (heq.add_left_cancel' b).cancel_left_of_coprime hc
    change i % p = j % p at hx
    rw [← Nat.mod_add_div i p,← Nat.mod_add_div j p,he,hx]

lemma cnt_real (b k : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    ((hits b k p).card:ℝ) ≤ 2*k/p+1 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (cnt b k hp hl)
  push_cast at h
  refine h.trans (add_le_add_left ?_ _)
  rw [le_div_iff₀ (by positivity : 0 < (p:ℝ))]
  exact_mod_cast Nat.div_mul_le_self (2*k) p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma small_table :
    (∑ p ∈ small, (2/(p:ℝ)+1/17)*v p) ≤ 34/100 := by
  have e : small = {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191} := by decide +kernel
  rw [e]
  norm_num [v, Finset.sum_insert]

lemma small_price (hk : 17 ≤ k) (b : ℕ) :
    (∑ p ∈ small, ((hits b k p).card:ℝ)*v p) ≤ k*(34/100:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left small_table (Nat.cast_nonneg k))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hl := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hh := cnt_real b k (mem_filter.mp hp).2 hl
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hh.trans ?_) (v_pos hl).le
  have h : (17:ℝ) ≤ k := by exact_mod_cast hk
  rw [mul_add,← mul_div_assoc,mul_comm (k:ℝ) 2]
  linarith only [h]

lemma L_nonneg (m : ℕ) : 0 ≤ L m := by
  apply sum_nonneg
  intro p hp
  exact (v_pos (mem_filter.mp hp).2).le

lemma point_price (hk : 17 ≤ k) (b : ℕ) (hp : p ∈ large N) :
    ((hits b k p).card:ℝ)*v p ≤
      6*k*(v p)^2 + ((hits b k p).card:ℝ)/(16*k) := by
  have hl := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hr : (193:ℝ) ≤ p := by exact_mod_cast hl
  have kr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have h : 1/(p:ℝ) ≤ v p := one_div_le_one_div_of_le
    (by linarith : (0:ℝ) < p-2) (by linarith)
  have hv := v_pos (show 5 ≤ p by omega)
  by_cases hc : (hits b k p).card = 0
  · rw [hc,Nat.cast_zero,zero_mul,zero_div,add_zero];positivity
  have hc' : (1:ℝ) ≤ (hits b k p).card := Nat.one_le_cast.mpr (by omega)
  have ht := cnt_real b k (mem_filter.mp hp).2 (by omega)
  have hh : ((hits b k p).card:ℝ) ≤ 2*k*v p+1 := by
    rw [div_eq_mul_one_div (2 * (k:ℝ))] at ht
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _)
  have he : v p ≤ 4*k*(v p)^2 + ((hits b k p).card:ℝ)/(16*k) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [hc',sq_nonneg (8*k*v p-1)]
  linarith only [mul_le_mul_of_nonneg_right hh hv.le,he]

lemma tail_cost (N : ℕ) :
    ∑ p ∈ large N, (v p)^2 ≤ 1/190 := by
  let f (i : ℕ) := 1 / ((i:ℝ)+190)
  have hf (i : ℕ) : 0 ≤ f i - f (i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast;linarith
  have hg : ∑ p ∈ large N, (v p)^2 ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
    refine sum_le_sum_of_injOn (fun p => p-193) ?_ ?_ ?_ ?_
    · intro p hp q hq he
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
      dsimp at he;omega
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp (mem_filter.mp hp).1
      rw [mem_range];omega
    · intro p hp
      have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hr : (193:ℝ) ≤ p := by exact_mod_cast hp'
      have h₁ : (0:ℝ) < p-3 := by linarith
      have h₂ : (0:ℝ) < p-2 := by linarith
      dsimp [v,f]
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hp',Nat.cast_ofNat,
        show (p:ℝ)-193+190=p-3 by ring,show (p:ℝ)-193+1+190=p-2 by ring]
      field_simp
      linarith
    · exact fun i _ _ => hf i
  rw [sum_range_sub'] at hg
  exact hg.trans ((sub_le_self _ (by unfold f;positivity)).trans (by norm_num [f]))

lemma at_one (hm : 0 < m) (h : m ≤ 2^(k+1)) (N : ℕ) :
    7 * ((large N).filter (fun p => p ∣ m)).card ≤ k+1 := by
  let T := (large N).filter fun p => p ∣ m
  have hs : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hm.ne'⟩
  have hd := (prod_dvd_prod_of_subset T m.primeFactors (fun i => i) hs).trans
    (Nat.prod_primeFactors_dvd m)
  have hpow : 2^(7*T.card) ≤ 2^(k+1) := by
    rw [pow_mul]
    refine (pow_card_le_prod T (fun p => p) (2^7) ?_).trans ((Nat.le_of_dvd hm hd).trans h)
    intro p hp
    exact le_trans (by decide : 2^7 ≤ 193) (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

lemma at_all (hk : 17 ≤ k) (hb : 0 < b) (hb' : b + 12*k ≤ 2^(k+1)) (N : ℕ) :
    ∑ p ∈ large N, ((hits b k p).card:ℝ) ≤ (k:ℝ)^2*(8/25) := by
  have h : 7 * ∑ p ∈ large N, (hits b k p).card ≤ (2*k+1)*(k+1) := by
    simp only [hits,Finset.card_filter]
    rw [sum_comm,mul_sum]
    apply le_trans (b:=∑ _i ∈ range (2*k+1), (k+1))
    · apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rw [← card_filter]
      exact at_one (by omega : 0 < b+6*i) (le_trans (by omega) hb') N
    · simp
  have hr : 7 * (∑ p ∈ large N, ((hits b k p).card:ℝ)) ≤
      (2*(k:ℝ)+1)*((k:ℝ)+1) := by exact_mod_cast h
  have hk' : (17:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [hr,hk',sq_nonneg ((k:ℝ)-17)]

lemma large_price (hk : 17 ≤ k) (hb : 0 < b) (hb' : b + 12*k ≤ 2^(k+1)) (N : ℕ) :
    (∑ p ∈ large N, ((hits b k p).card:ℝ)*v p) ≤ k*(52/1000:ℝ) := by
  have kr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  refine (sum_le_sum (s:=large N) fun p hp => point_price hk b hp).trans ?_
  rw [sum_add_distrib,← mul_sum,← Finset.sum_div]
  refine (add_le_add (mul_le_mul_of_nonneg_left (tail_cost N) (by positivity : 0 ≤ 6*(k:ℝ)))
    (div_le_div_of_nonneg_right (at_all hk hb hb' N) (by positivity))).trans ?_
  field_simp
  linarith

lemma price_on_interval (m N : ℕ) (hm : 0 < m) (hN : m ≤ N) (_hl : 192 ≤ N) :
    L m = (∑ p ∈ small, if p ∣ m then v p else 0) +
      ∑ p ∈ large N, if p ∣ m then v p else 0 := by
  have eq : D m = (small ∪ large N).filter (fun p => p ∣ m) := by
    ext p
    simp only [D,small,large,mem_union,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hd,_⟩,hh⟩
      have ha := (Nat.le_of_dvd hm hd).trans hN
      refine ⟨?_,hd⟩
      rcases le_or_gt p 192 with h|h
      · exact Or.inl ⟨⟨hh,h⟩,hp⟩
      exact Or.inr ⟨⟨h,ha⟩,hp⟩
    · rintro ⟨(⟨hh,hp⟩|⟨hh,hp⟩),hd⟩ <;> exact ⟨⟨hp,hd,hm.ne'⟩,by omega⟩
  have hh : Disjoint small (large N) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hv := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hv' := (mem_Icc.mp (mem_filter.mp hp').1).1
    omega
  rw [L,eq,sum_filter,sum_union hh]

lemma price_swap (b k : ℕ) (s : Finset ℕ) :
    (∑ i ∈ range (2*k+1), ∑ p ∈ s, if p ∣ b+6*i then v p else 0) =
      ∑ p ∈ s, ((hits b k p).card:ℝ) * v p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

lemma interval_bound (hk : 17 ≤ k) (hb : 0 < b) (hb' : b+12*k ≤ 2^(k+1)) :
    (∑ i ∈ range (2*k+1), L (b+6*i)) ≤ k*(392/1000:ℝ) := by
  let N := 2^(k+1)
  have hn : 192 ≤ N :=
    le_trans (by decide : 192 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := small_price hk b
  have hl := large_price hk hb hb' N
  calc
    _ = ∑ i ∈ range (2*k+1),
        ((∑ p ∈ small, if p ∣ b+6*i then v p else 0) +
          ∑ p ∈ large N, if p ∣ b+6*i then v p else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      exact price_on_interval _ N (by omega) (le_trans (by omega) hb') hn
    _ ≤ _ := by rw [sum_add_distrib,price_swap,price_swap];linarith only [hs,hl]

lemma sides (h : 6*k ≤ n) :
    ∑ i ∈ range (2*k+1), L (n-6*k+6*i) =
      (∑ j ∈ Icc 1 k, (L (n+6*j)+L (n-6*j))) + L n := by
  have he : Icc 1 k = Ico 1 (k+1) := by ext j;simp
  rw [he,sum_add_distrib,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,Nat.add_sub_cancel,
    show 2*k+1=k+(k+1) by omega,sum_range_add,sum_range_succ' (n:=k)]
  have heq : (∑ i ∈ range k, L (n-6*k+6*i)) =
      ∑ i ∈ range k, L (n-6*(1+i)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    omega
  have heq' : (∑ i ∈ range k, L (n-6*k+6*(k+(i+1)))) =
      ∑ i ∈ range k, L (n+6*(1+i)) := by
    apply sum_congr rfl
    intro i _
    congr 1
    omega
  rw [heq,heq',show n-6*k+6*(k+0)=n by omega]
  ring

lemma bit_window {n : ℕ} (hn : 65536 ≤ n) :
    let k := Nat.log 2 n + 1
    17 ≤ k ∧ 6*k < n ∧ n+6*k ≤ 2^(k+1) := by
  have ht : 16 ≤ Nat.log 2 n := by
    exact le_trans (by decide : 16 ≤ Nat.log 2 65536) (Nat.log_mono_right hn)
  have hc (t : ℕ) (h : 16 ≤ t) : 6*(t+1) < 2^t := by
    induction t,h using Nat.le_induction with
    | base => decide
    | succ t h ih => rw [pow_succ];omega
  have hl := (hc _ ht).trans_le (Nat.pow_log_le_self 2 (by omega : n≠0))
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  dsimp
  rw [pow_succ 2 (Nat.log 2 n+1)]
  omega

lemma S_pos (m : ℕ) : 0 < S m := by
  apply prod_pos
  intro p hp
  exact add_pos zero_lt_one (v_pos (mem_filter.mp hp).2)

lemma S_bound (m : ℕ) : S m ≤ Real.exp (L m) := by
  rw [L,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    exact (add_pos zero_lt_one (v_pos (mem_filter.mp hp).2)).le
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem window (hk : 17 ≤ k) (hn : 6*k < n) (hu : n+6*k ≤ 2^(k+1)) :
    (∏ j ∈ Icc 1 k, S (n+6*j)*S (n-6*j)) ≤ (3/2:ℝ)^k := by
  have hl := interval_bound hk (show 0 < n-6*k by omega) (by omega)
  rw [sides hn.le] at hl
  have hb : (392/1000:ℝ) ≤ Real.log (3/2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith only [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have ha : (∑ j ∈ Icc 1 k, (L (n+6*j)+L (n-6*j))) ≤ k*Real.log (3/2) :=
    (le_trans (le_add_of_nonneg_right (L_nonneg n)) hl).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k))
  have hw := Real.exp_le_exp.mpr ha
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3/2),Real.exp_sum] at hw
  apply le_trans _ hw
  apply prod_le_prod₀
  · intro i _
    exact (mul_pos (S_pos _) (S_pos _)).le
  intro i _
  rw [Real.exp_add]
  exact mul_le_mul (S_bound _) (S_bound _) (S_pos _).le (Real.exp_pos _).le

end
end G018TransferWindow

namespace G018Transfer
open Finset G018TransferCubic
variable {n k K m a : ℕ} {H Z : ℕ → ℕ}

def P (n : ℕ) := (Ico 3 n).filter Nat.Prime
def pool (n m : ℕ) := (P n).filter fun p => m-p ∈ P n
def R (n m : ℕ) := (pool n m).card
def A (n : ℕ) := R n n
def width (n : ℕ) := Nat.log 2 n + 1
def twins (n j : ℕ) := R n (n+6*j) * R n (n-6*j)
def prodH (n : ℕ) := ∏ j ∈ Icc 1 (width n), twins n j
def good (n : ℕ) :=
  ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = A n →
    (∀ i : ℕ, Z (i+2) = A n * Z (i+1) + twins n ((i+2)/2) * Z i) →
    2^(width n) * prodH n < Z (2*width n)

lemma rep_le (n m : ℕ) : R n m ≤ A m := by
  unfold A R
  apply card_le_card
  intro p hp
  simp only [pool,P,mem_filter,mem_Ico] at hp ⊢
  exact ⟨⟨⟨by omega,by omega⟩,hp.1.2⟩,⟨by omega,by omega⟩,hp.2.2⟩

lemma A_le (n : ℕ) : A n ≤ n := by
  have h := (card_filter_le (P n) (fun p => n-p ∈ P n)).trans
    (card_filter_le (Ico 3 n) Nat.Prime)
  rw [Nat.card_Ico] at h
  exact h.trans (Nat.sub_le _ _)

lemma nonzero (h : recRule a H Z) (ha : 0 < a) (i : ℕ) : 0 < Z i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rw [h.1];decide
    | 1 => rwa [h.2.1]
    | j+2 => rw [h.2.2];exact Nat.add_pos_left (Nat.mul_pos ha (ih _ (by omega))) _

lemma obstruction (ha : 0 < A n) (hf : ¬ good n) :
    2139 * 2^(width n) * A n^(2*width n) ≤ 10000 * prodH n := by
  unfold good at hf
  push Not at hf
  obtain ⟨Z,hz,hu,hr,hb⟩ := hf
  have he : recRule (A n) (twins n) Z := ⟨hz,hu,hr⟩
  have hp : 0 < prodH n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hb
    exact (nonzero he ha _).not_ge hb
  have ht := (strengthened he (k:=width n) (by unfold width;omega)).trans
    (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hb 3))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^width n)^3 * (prodH n)^2 by positivity)
  unfold prodH at *
  rw [show (16:ℕ)=2^4 by decide] at ht
  simp only [mul_pow,← pow_mul] at ht
  simp only [← pow_mul]
  convert ht using 1 <;> ring

lemma weaker (ha : 0 < A n) (hk : 3 ≤ width n) (hf : ¬ good n) :
    2^(width n-3)*A n^(2*width n) < prodH n := by
  have h := obstruction ha hf
  have hp : 0 < 2^(width n-3)*A n^(2*width n) := by positivity
  rw [show (2:ℕ)^width n = 2^3*2^(width n-3) by rw [← pow_add,Nat.add_sub_of_le hk]] at h
  simp only [mul_assoc] at h
  omega

lemma bit_min (hn : 65536 ≤ n) : 17 ≤ width n := by
  have hi : 16 ≤ Nat.log 2 n := le_trans (by decide : 16 ≤ Nat.log 2 65536)
    (Nat.log_mono_right hn)
  unfold width;omega


open Filter
open scoped Classical Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
noncomputable section
variable {s : ℕ → ℝ} {X i j m : ℕ} {a : ℝ}

def conv (m : ℕ) := ∑ p ∈ Ico 1 m, vonMangoldt p * vonMangoldt (m-p)
def err (s : ℕ → ℝ) (m : ℕ) := conv m - (m:ℝ)*s m
def L (n : ℕ) := Real.log (n:ℝ)^2
def cut (n : ℕ) := (n:ℝ)^(99/100:ℝ)

lemma conv_range (m : ℕ) : conv m =
    ∑ p ∈ range (m+1), vonMangoldt p * vonMangoldt (m-p) := by
  apply sum_subset
  · intro p hp
    rw [mem_range]
    have hh := mem_Ico.mp hp
    omega
  intro p hp h
  rw [mem_range] at hp
  rw [mem_Ico] at h
  rcases (show p = 0 ∨ p=m by omega) with rfl|rfl <;> simp

lemma notTwo {i j : ℕ} (hn : 6 ≤ n) (he : Even n) (hi : i.Prime) (hj : j.Prime)
    (ha : i+j=n) : 3 ≤ i ∧ i<n := by
  rw [Nat.even_iff] at he
  have h₁ := hi.two_le
  have h₂ := hj.two_le
  have hh := hj.eq_two_or_odd
  omega

lemma center (hn : 6 ≤ n) (he : Even n) :
    conv n ≤ A n*L n + 2.8524*Real.sqrt n*Real.log n := by
  have hc := (G018TransferSharp.one_log n).2
  rw [G018TransferSharp.loss,← conv_range] at hc
  refine (sub_le_iff_le_add'.mp hc).trans ?_
  apply add_le_add_left
  let f (p : ℕ) := G018TransferSharp.wt p * G018TransferSharp.wt (n-p)
  have hz : (∑ p ∈ range (n+1), f p) = ∑ p ∈ pool n n, f p := by
    symm
    apply sum_subset
    · intro p hp
      simp only [pool,P,mem_filter,mem_Ico] at hp
      exact mem_range.mpr (by omega)
    intro p hp hu
    rw [mem_range] at hp
    dsimp [f,G018TransferSharp.wt]
    split_ifs with h₁ h₂ <;> try simp only [mul_zero,zero_mul]
    exfalso
    apply hu
    simp only [pool,P,mem_filter,mem_Ico]
    exact ⟨⟨notTwo hn he h₁ h₂ (by omega),h₁⟩,notTwo hn he h₂ h₁ (by omega),h₂⟩
  rw [hz]
  calc
    _ ≤ ∑ _p ∈ pool n n, L n := by
      apply sum_le_sum
      intro p hp
      simp only [pool,P,mem_filter,mem_Ico] at hp
      rw [L,sq]
      dsimp only [f,G018TransferSharp.wt]
      rw [ite_eq_left hp.1.2,ite_eq_left hp.2.2]
      exact mul_le_mul (Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast (show p ≤ n by omega)))
        (Real.log_le_log (by exact_mod_cast (show 0 < n-p by omega))
        (by exact_mod_cast (show n-p ≤ n by omega)))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul];rfl

def smallLoss (n p : ℕ) := if p ∈ Icc 1 ⌊cut n⌋₊ then L n else 0

lemma loss_nn (n p : ℕ) : 0 ≤ smallLoss n p := by
  unfold smallLoss L;split <;> positivity

lemma small_side (n m : ℕ) :
    ∑ p ∈ range (m+1), smallLoss n p ≤ cut n * L n := by
  unfold smallLoss
  rw [← sum_filter]
  have hl : 0 ≤ L n := sq_nonneg _
  have h : (range (m+1)).filter (fun p => p ∈ Icc 1 ⌊cut n⌋₊) ⊆ Icc 1 ⌊cut n⌋₊ :=
    fun _ h => (mem_filter.mp h).2
  refine le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hl)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold cut;positivity)) hl

lemma small_point {p : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : (m-p).Prime) :
    (99/100:ℝ)^2 * L n ≤ vonMangoldt p * vonMangoldt (m-p) +
      smallLoss n p + smallLoss n (m-p) := by
  have hpos := mul_nonneg (vonMangoldt_nonneg (n:=p)) (vonMangoldt_nonneg (n:=m-p))
  have ht : (99/100:ℝ)^2 * L n ≤ L n := mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  by_cases h₁ : p ∈ Icc 1 ⌊cut n⌋₊
  · rw [smallLoss,ite_eq_left h₁]
    linarith only [ht,hpos,loss_nn n (m-p)]
  by_cases h₂ : m-p ∈ Icc 1 ⌊cut n⌋₊
  · rw [show smallLoss n (m-p)=L n by rw [smallLoss,ite_eq_left h₂]]
    linarith only [ht,hpos,loss_nn n p]
  have hlog (q : ℕ) (h : q.Prime) (hg : q ∉ Icc 1 ⌊cut n⌋₊) :
      99/100 * Real.log n ≤ Real.log q := by
    have ht : cut n < q := lt_of_not_ge (fun hh => hg
      (mem_Icc.mpr ⟨h.pos,Nat.le_floor hh⟩))
    have hv := Real.log_le_log (show 0 < cut n by unfold cut;positivity) ht.le
    rw [cut,Real.log_rpow (by positivity)] at hv
    exact hv
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp,ArithmeticFunction.vonMangoldt_apply_prime hq,
    L,← mul_pow,sq]
  exact le_trans (mul_le_mul (hlog p hp h₁) (hlog _ hq h₂)
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (Real.log_natCast_nonneg _))
      ((le_add_of_nonneg_right (loss_nn n p)).trans (le_add_of_nonneg_right (loss_nn n (m-p))))

lemma side_sum (hn : 0 < n) (m : ℕ) :
    R n m * ((99/100:ℝ)^2 * L n) ≤ conv m + 2*cut n*L n := by
  let f (p : ℕ) := vonMangoldt p * vonMangoldt (m-p) +
      smallLoss n p + smallLoss n (m-p)
  have hs : pool n m ⊆ range (m+1) := by
    intro p hp
    simp only [pool,P,mem_filter,mem_Ico] at hp
    rw [mem_range];omega
  have ha : (∑ p ∈ range (m+1), smallLoss n (m-p)) = ∑ p ∈ range (m+1), smallLoss n p := by
    simpa using Finset.sum_range_reflect (smallLoss n) (m+1)
  calc
    _ = ∑ _p ∈ pool n m, (99/100:ℝ)^2 * L n := by rw [sum_const,nsmul_eq_mul];rfl
    _ ≤ ∑ p ∈ pool n m, f p := by
      apply sum_le_sum
      intro p hp
      simp only [pool,P,mem_filter,mem_Ico] at hp
      exact small_point hn hp.1.2 hp.2.2
    _ ≤ ∑ p ∈ range (m+1), f p := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro p _ _
      exact add_nonneg (add_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
        (loss_nn _ _)) (loss_nn _ _)
    _ ≤ _ := by
      dsimp only [f]
      rw [sum_add_distrib,sum_add_distrib,ha,← conv_range]
      linarith only [small_side n m]

def Frame (n : ℕ) :=
  65536 ≤ n ∧ 6*width n < n ∧ n+6*width n ≤ 2^(width n+1) ∧
  1200*width n ≤ n ∧ 2*cut n*L n ≤ (n:ℝ)/1000 ∧
  2.8524*Real.sqrt n*Real.log n ≤ (n:ℝ)/1000

lemma tiny_log (t : ℝ) (ht : 0 < t) (u : ℝ) (hu : 0 < u) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.log n^k ≤ u*(n:ℝ)^t := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) ht).bound hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have h' : |Real.log n^(k:ℝ)| ≤ u*|(n:ℝ)^t| := hn
  rw [Real.rpow_natCast, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h'
  exact h'

lemma eventually_frame : ∀ᶠ n : ℕ in atTop, Frame n := by
  filter_upwards [eventually_ge_atTop 65536,tiny_log 1 (by norm_num) (1/5000) (by norm_num) 1,
    tiny_log (1/100) (by norm_num) (1/2000) (by norm_num) 2,
    tiny_log (1/2) (by norm_num) (1/3000) (by norm_num) 1] with n hn hw h₁ h₂
  obtain ⟨_,h₃,h₄⟩ := G018TransferWindow.bit_window hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (65536:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hn,h₃,h₄,?_,?_,?_⟩
  · rw [pow_one,Real.rpow_one] at hw
    have hs : ((2:ℝ)^(Nat.log 2 n)) ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
    have hu := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at hu
    have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
    unfold width
    suffices (1200:ℝ)*((Nat.log 2 n:ℝ)+1) ≤ (n:ℝ) by exact_mod_cast this
    linarith only [hu,hl,hN,hw]
  · have hs := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n:ℝ)^(99/100:ℝ) by positivity)
    rw [← mul_assoc,mul_right_comm,← Real.rpow_add hp,show (99/100:ℝ)+1/100=1 by norm_num,Real.rpow_one] at hs
    unfold cut L
    linarith only [hs]
  · rw [pow_one,← Real.sqrt_eq_rpow] at h₂
    have hs := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg n)
    rw [← mul_assoc,mul_right_comm,Real.mul_self_sqrt hp.le] at hs
    linarith only [hs,hp]

def Form (s : ℕ → ℝ) :=
  1/2 ≤ s 2 ∧ ∀ m : ℕ, 0 < m → Even m →
    s m = s 2 * (if 3 ∣ m then 2 else 1) * G018TransferWindow.S m
def scale (s : ℕ → ℝ) (n : ℕ) :=
  s 2 * (if 3 ∣ n then 2 else 1) * (n:ℝ)
def budget (s : ℕ → ℝ) (n m : ℕ) := 21/20 * scale s n + 2*|err s m|

lemma scale_low (h : Form s) (n : ℕ) : (n:ℝ)/2 ≤ scale s n := by
  have hs := h.1
  unfold scale
  split <;> nlinarith only [Nat.cast_nonneg (α:=ℝ) n,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

lemma S_one (m : ℕ) : 1 ≤ G018TransferWindow.S m := by
  apply one_le_prod₀
  intro p hp
  exact le_add_of_nonneg_right (G018TransferWindow.v_pos (mem_filter.mp hp).2).le

lemma center_price (h : Form s) (hf : Frame n) (he : Even n) :
    scale s n ≤ A n*L n + (n:ℝ)/1000 + |err s n| := by
  have hp : 0 < n := by have := hf.1;omega
  have hx := center (show 6 ≤ n by have := hf.1;omega) he
  have hs := (show 0 ≤ (n:ℝ)/2 by positivity).trans (scale_low h n)
  have hu := le_mul_of_one_le_right hs (S_one n)
  have ht : err s n = conv n - scale s n * G018TransferWindow.S n := by
    rw [err,h.2 n hp he,scale];ring
  have hz := neg_le_abs (err s n)
  nth_rw 1 [ht] at hz
  linarith only [hz,hu,hx,hf.2.2.2.2.2]

lemma side_price (h : Form s) (hf : Frame n) (hm : 0 < m) (he : Even m)
    (h₃ : 3 ∣ m ↔ 3 ∣ n) (ht : m ≤ n+6*width n) :
    R n m * L n ≤ G018TransferWindow.S m * budget s n m := by
  obtain ⟨hn,_,_,hw,hl,_⟩ := hf
  have hn' : 0 < n := by omega
  have hsu : (m:ℝ) ≤ 201/200 * (n:ℝ) := by
    have hh : 200*(m:ℝ) ≤ 201*(n:ℝ) := by exact_mod_cast (show 200*m ≤ 201*n by omega)
    linarith
  have hs : 0 ≤ s 2 := (by norm_num : (0:ℝ) ≤ 1/2).trans h.1
  have hp : 0 ≤ s 2 * (if 3 ∣ n then 2 else 1) * G018TransferWindow.S m := by
    have := G018TransferWindow.S_pos m
    split <;> positivity
  have hh : conv m ≤ 201/200 * scale s n * G018TransferWindow.S m + |err s m| := by
    have hh₁ := le_abs_self (err s m)
    nth_rw 1 [err] at hh₁
    rw [h.2 m hm he,if_congr h₃ rfl rfl] at hh₁
    unfold scale
    linarith only [hh₁,mul_le_mul_of_nonneg_right hsu hp]
  have hb : (n:ℝ)/2 ≤ scale s n*G018TransferWindow.S m := (scale_low h n).trans
    (le_mul_of_one_le_right ((show (0:ℝ)≤n/2 by positivity).trans (scale_low h n)) (S_one m))
  have hc := le_mul_of_one_le_right (abs_nonneg (err s m)) (S_one m)
  unfold budget
  linarith only [side_sum hn' m,hh,hb,hl,hc,abs_nonneg (err s m),Nat.cast_nonneg (α:=ℝ) n]

lemma pair_price (h : Form s) (hf : Frame n) (he : Even n)
    (hj : j ∈ Icc 1 (width n)) :
    (twins n j:ℝ)*L n^2 ≤ G018TransferWindow.S (n+6*j)*G018TransferWindow.S (n-6*j) *
      ((budget s n (n+6*j)+budget s n (n-6*j))/2)^2 := by
  have hj' := (mem_Icc.mp hj).2
  have hn := hf.2.1
  rw [Nat.even_iff] at he
  have hi := side_price (m:=n+6*j) h hf (by omega)
    (by rw [Nat.even_iff];omega) (by omega) (by omega)
  have ho := side_price (m:=n-6*j) h hf (by omega)
    (by rw [Nat.even_iff];omega) (by omega) (by omega)
  have hL : 0 ≤ L n := sq_nonneg _
  have hp := mul_le_mul hi ho (by positivity) ((show (0:ℝ)≤R n (n+6*j)*L n by positivity).trans hi)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (G018TransferWindow.S (n+6*j)),← sq] at hp
  rw [twins,Nat.cast_mul]
  exact hp.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [sq_nonneg (budget s n (n+6*j)-budget s n (n-6*j))])
    (mul_nonneg (G018TransferWindow.S_pos _).le (G018TransferWindow.S_pos _).le))

def average (s : ℕ → ℝ) (n j : ℕ) :=
  (budget s n (n+6*j)+budget s n (n-6*j))/2
def edgeSq (s : ℕ → ℝ) (n j : ℕ) := err s (n+6*j)^2 + err s (n-6*j)^2
def charge (s : ℕ → ℝ) (n : ℕ) :=
  width n * err s n^2 + ∑ j ∈ Icc 1 (width n), edgeSq s n j

lemma charge_nn (s : ℕ → ℝ) (n : ℕ) : 0 ≤ charge s n := by
  unfold charge edgeSq
  positivity

lemma average_nn (h : Form s) (n j : ℕ) : 0 ≤ average s n j := by
  have hs := (show 0 ≤ (n:ℝ)/2 by positivity).trans (scale_low h n)
  unfold average budget;positivity

lemma price_to_mean (h : Form s) (hf : Frame n) (he : Even n) :
    prodH n*(L n^2)^width n ≤ (3/2:ℝ)^width n *
      (∏ j ∈ Icc 1 (width n), average s n j)^2 := by
  have hk := bit_min hf.1
  have hw := G018TransferWindow.window hk hf.2.1 hf.2.2.1
  have ht := prod_le_prod₀ (s:=Icc 1 (width n))
    (fun i _ => (by positivity : 0 ≤ (twins n i:ℝ)*L n^2)) (fun _ hj => pair_price h hf he hj)
  rw [prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_sub_cancel,prod_mul_distrib,prod_pow] at ht
  rw [prodH,Nat.cast_prod]
  exact ht.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

lemma geometric {k : ℕ} (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) (hk : 0 < k)
    {c : ℝ} (hh : (∑ i ∈ Icc 1 k, f i) ≤ k*c) :
    (∏ i ∈ Icc 1 k, f i) ≤ c^k := by
  have ha := Real.geom_mean_le_arith_mean (Icc 1 k) (fun _ => 1) f
    (fun _ _ => by norm_num) (by simp [hk]) (fun i _ => h i)
  simp only [sum_const,nsmul_eq_mul,Real.rpow_one,Nat.card_Icc,Nat.add_sub_cancel,
    mul_one,one_mul] at ha
  have hb := ha.trans ((div_le_iff₀' (by positivity : 0<(k:ℝ))).mpr hh)
  have h₀ : 0 ≤ ∏ i ∈ Icc 1 k, f i := prod_nonneg (fun i _ => h i)
  have ht := pow_le_pow_left₀ (by positivity) hb k
  rwa [Real.rpow_inv_natCast_pow h₀ hk.ne'] at ht

lemma charge_small (h : Form s) (hf : Frame n) (he : Even n)
    (ht : charge s n < width n*(n:ℝ)^2/100000) :
    0 < A n ∧ (∑ i ∈ Icc 1 (width n), average s n i) ≤
      width n*(109/100*((A n:ℝ)*L n)) := by
  have hk := bit_min hf.1
  have hp : (0:ℝ) < width n := Nat.cast_pos.mpr (by omega)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by have := hf.1;omega)
  have hi : 0 ≤ ∑ j ∈ Icc 1 (width n), edgeSq s n j := by unfold edgeSq;positivity
  unfold charge at ht
  have h₁ : (err s n)^2 < (n:ℝ)^2/100000 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ht,hi]
  have ha : |err s n| ≤ (n:ℝ)/250 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs];linarith only [h₁,sq_pos_of_pos hn]
  have hc := center_price h hf he
  have hs := scale_low h n
  have hb : 21/20*scale s n + (n:ℝ)/100 ≤ 109/100*((A n:ℝ)*L n) := by
    linarith only [hc,hs,ha,hn]
  refine ⟨?_,?_⟩
  · by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_mul] at hb
    linarith only [hb,hs,hn]
  have hu : (∑ j ∈ Icc 1 (width n), average s n j)*(n:ℝ) ≤
      ∑ j ∈ Icc 1 (width n), ((21/20*scale s n + (n:ℝ)/500)*n + 250*edgeSq s n j) := by
    rw [sum_mul]
    refine sum_le_sum ?_
    intro j _
    have key (z : ℝ) : |z| * n ≤ (n:ℝ)^2/1000 + 250*z^2 := by
      have := sq_nonneg ((n:ℝ)-500*|z|)
      rw [sub_sq,mul_pow,sq_abs] at this
      linarith
    unfold average budget edgeSq
    linarith only [key (err s (n+6*j)),key (err s (n-6*j))]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_sum] at hu
  apply le_of_mul_le_mul_right _ hn
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) hn.le
  have h₄ := mul_nonneg hp.le (sq_nonneg (err s n))
  linarith only [hu,ht,h₃,h₄,mul_pos hp (sq_pos_of_pos hn)]

lemma ratio9 {k : ℕ} (hk : 17 ≤ k) : 10000*(9/5:ℝ)^k < 2139*2^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (9/5:ℝ),pow_succ (2:ℝ)]
    linarith only [ih,show (0:ℝ) < 2^k by positivity]

theorem energy_lower (h : Form s) (hf : Frame n) (he : Even n) (hb : ¬ good n) :
    width n*(n:ℝ)^2 ≤ 100000 * charge s n := by
  have hk := bit_min hf.1
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1<n by have := hf.1;omega)
  have hl : 0 < L n := sq_pos_of_pos (Real.log_pos hn)
  by_contra! hbad
  obtain ⟨ha,hc⟩ := charge_small h hf he (by linarith only [hbad])
  have hm := geometric _ (average_nn h n) (by omega : 0 < width n) hc
  have h₀ : 0 ≤ ∏ j ∈ Icc 1 (width n), average s n j :=
    prod_nonneg (fun j _ => average_nn h n j)
  have heq := (price_to_mean h hf he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) (by positivity))
  have hc' : (prodH n:ℝ) ≤ (9/5:ℝ)^width n*(A n:ℝ)^(2*width n) := by
    apply le_of_mul_le_mul_right _ (show 0 < (L n^2)^width n by positivity)
    refine heq.trans ?_
    rw [← pow_mul,mul_comm (width n) 2,pow_mul _ 2 (width n),pow_mul _ 2 (width n),
      ← mul_pow,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [sq_nonneg ((A n:ℝ)*L n)]
  have hp : 2139*2^width n*(A n:ℝ)^(2*width n) ≤ 10000*prodH n := by
    exact_mod_cast obstruction ha hb
  have ht := mul_lt_mul_of_pos_right (ratio9 hk)
    (show 0 < (A n:ℝ)^(2*width n) by positivity)
  linarith only [hc',hp,ht]

def bad (n : ℕ) := 65536 ≤ n ∧ Even n ∧ ¬good n
def failures (X : ℕ) := (range (X+1)).filter bad
def fresh (X : ℕ) := failures X \ failures (X/2)
def wide (X : ℕ) := Ioc (X/3) (4*(X/3))
def sqSum (s : ℕ → ℝ) (X : ℕ) := ∑ m ∈ wide X, err s m^2

lemma where_fresh (h : n ∈ fresh X) : X/2 < n ∧ n ≤ X ∧ bad n := by
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hr,hb⟩ := mem_filter.mp hi
  refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp hr),hb⟩
  by_contra! ht
  exact ho (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),hb⟩)

lemma compare_w (h : n ∈ fresh X) : width n ≤ width X ∧ width X ≤ 2*width n := by
  obtain ⟨hl,hu,hb⟩ := where_fresh h
  have hp := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have hh : 2^(Nat.log 2 X) < 2^(Nat.log 2 n + 1 + 1) := by
    rw [pow_succ 2 (Nat.log 2 n+1)]
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have hv := Nat.log_mono_right (b:=2) hu
  unfold width;omega

lemma freq (h : n ∈ fresh X) (hf : Frame n) (hj : j ≤ width X) :
    n ∈ wide X ∧ n+6*j ∈ wide X ∧ n-6*j ∈ wide X ∧ 6*j ≤ n := by
  have hw := (compare_w h).2
  have ht := hf.2.2.2.1
  have hl := hf.1
  obtain ⟨hl',hu,_⟩ := where_fresh h
  simp only [wide,mem_Ioc]
  omega

lemma shift_sum (s : ℕ → ℝ) (hf : ∀ n ∈ fresh X, Frame n) (hj : j ≤ width X) :
    ∑ n ∈ fresh X, edgeSq s n j ≤ 2*sqSum s X := by
  simp only [edgeSq,sqSum,sum_add_distrib,two_mul]
  apply add_le_add
  · refine sum_le_sum_of_injOn (fun n => n+6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i hi n hn he
      exact Nat.add_right_cancel he
    intro x hx
    obtain ⟨n,h,rfl⟩ := mem_image.mp hx
    exact (freq h (hf n h) hj).2.1
  · refine sum_le_sum_of_injOn (fun n => n-6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i hi n hn he
      have h₁ := (freq hi (hf i hi) hj).2.2.2
      have h₂ := (freq hn (hf n hn) hj).2.2.2
      dsimp at he;omega
    intro x hx
    obtain ⟨n,h,rfl⟩ := mem_image.mp hx
    exact (freq h (hf n h) hj).2.2.1

lemma charge_sum (s : ℕ → ℝ) (hf : ∀ n ∈ fresh X, Frame n) :
    ∑ n ∈ fresh X, charge s n ≤ 3*width X * sqSum s X := by
  have h₀ : ∑ n ∈ fresh X, err s n^2 ≤ sqSum s X := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun n hn => (freq hn (hf n hn) (Nat.zero_le _)).1
    · exact fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ n ∈ fresh X, ((width X:ℝ)*err s n^2 + ∑ j ∈ Icc 1 (width X), edgeSq s n j) := by
      apply sum_le_sum
      intro n hn
      have hw := (compare_w hn).1
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl _) hw)
          (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_comm (s:=fresh X)]
      have ht := sum_le_sum (s:=Icc 1 (width X)) (fun j hj => shift_sum s hf (mem_Icc.mp hj).2)
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ht
      linarith only [ht,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (width X))]

def mean (s : ℕ → ℝ) (a B : ℝ) :=
  ∀ x : ℕ, 2 ≤ x → ∑ m ∈ Ioc x (2*x), err s m^2 ≤ B*(x:ℝ)^(2+a)

lemma sqSum_le {B : ℝ} (hb : 0 < B) (ha : 0 < a) (hm : mean s a B) (hX : 6 ≤ X) :
    sqSum s X ≤ 2*B*(X:ℝ)^(2+a) := by
  let z := X/3
  have h (y : ℕ) (h₁ : 2 ≤ y) (h₂ : y ≤ X) :
      ∑ m ∈ Ioc y (2*y), err s m^2 ≤ B*(X:ℝ)^(2+a) :=
    (hm y h₁).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr h₂) (by positivity)) hb.le)
  have hz : z = X/3 := rfl
  have he : wide X = Ioc z (2*z) ∪ Ioc (2*z) (2*(2*z)) := by
    ext i;simp only [wide,mem_union,mem_Ioc];omega
  have hd : Disjoint (Ioc z (2*z)) (Ioc (2*z) (2*(2*z))) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2)
  rw [sqSum,he,sum_union hd,mul_assoc,two_mul (B * (X:ℝ)^(2+a))]
  exact add_le_add (h z (by omega) (by omega)) (h (2*z) (by omega) (by omega))

lemma fresh_bound {B : ℝ} (h : Form s) (hb : 0 < B) (ha : 0 < a) (hm : mean s a B)
    (hf : ∀ n ∈ fresh X, Frame n) (hX : 6 ≤ X) :
    ((fresh X).card:ℝ) ≤ 4800000 * B * (X:ℝ)^a := by
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 < (width X:ℝ) := Nat.cast_pos.mpr (by unfold width;omega)
  have h₁ : ((fresh X).card:ℝ) * ((width X:ℝ) * X^2) ≤
      800000 * ∑ n ∈ fresh X, charge s n := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hl,_,_,he,hb⟩ := where_fresh hn
    have hl' : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
    have hh : (width X:ℝ) ≤ 2*width n := by exact_mod_cast (compare_w hn).2
    have ht := mul_le_mul hh (pow_le_pow_left₀ hp.le hl' 2) (by positivity) (by positivity)
    linarith only [ht,energy_lower h (hf n hn) he hb]
  have h₂ := (charge_sum s hf).trans (mul_le_mul_of_nonneg_left
    (sqSum_le hb ha hm hX) (by positivity))
  rw [Real.rpow_add hp,Real.rpow_two] at h₂
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (width X:ℝ)*(X:ℝ)^2 by positivity)
  linarith only [h₁,h₂]
/-- A power estimate on fresh exceptions in each half-interval gives the same
power for the cumulative count, including the finitely many small inputs. -/
theorem join_failures {α K : ℝ} (hα : 0 < α) (N : ℕ)
    (fresh : ∀ X : ℕ, N ≤ X → ((failures X \ failures (X/2)).card : ℝ) ≤ K*(X:ℝ)^α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((failures X).card : ℝ) ≤ C*(X:ℝ)^α := by
  let B := max 2 N
  let q : ℝ := (1/2:ℝ)^α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let C := max (B+1:ℝ) (K/(1-q))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (B+1:ℝ)) (le_max_left ..)
  have hbudget : C*q+K ≤ C := by
    have hb := (div_le_iff₀ (sub_pos.mpr hq)).mp (show K/(1-q) ≤ C from le_max_right ..)
    linarith
  refine ⟨C,hC,fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hX
    have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hXp := Real.one_le_rpow hXr hα.le
    by_cases hB : B ≤ X
    · have hB' : max 2 N ≤ X := hB
      have hhalf : 1 ≤ X/2 := by omega
      have hsmall := ih (X/2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf
      have hratio : ((X/2 : ℕ):ℝ)^α ≤ q*(X:ℝ)^α := by
        dsimp [q]; rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg X)]
        apply Real.rpow_le_rpow (by positivity) _ hα.le
        have hh : X/2*2 ≤ X := Nat.div_mul_le_self ..
        have hh' : ((X/2:ℕ):ℝ)*2 ≤ X := by exact_mod_cast hh
        linarith
      have hfresh := fresh X (by omega)
      have hsub : failures (X/2) ⊆ failures X := by
        intro n hn
        obtain ⟨hr,he⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),he⟩
      have hcard := card_sdiff_add_card_eq_card hsub
      have hh : ((failures X).card : ℝ) =
          ((failures X \ failures (X/2)).card : ℝ) + ((failures (X/2)).card : ℝ) := by
        exact_mod_cast hcard.symm
      calc
        _ = _ := hh
        _ ≤ K*(X:ℝ)^α+C*(q*(X:ℝ)^α) := add_le_add hfresh (hsmall.trans (mul_le_mul_of_nonneg_left hratio hC.le))
        _ = (C*q+K)*(X:ℝ)^α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hcard := card_le_card (filter_subset bad (range (X+1)))
      simp only [card_range] at hcard
      calc
        _ ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast hcard
        _ ≤ (B+1:ℝ) := by push_cast; exact_mod_cast (by omega : X+1 ≤ B+1)
        _ ≤ C := le_max_left ..
        _ ≤ _ := le_mul_of_one_le_right hC.le hXp


theorem estimate (h : Form s) (ha : 0 < a) (hh : ∃ B : ℝ, 0 < B ∧ mean s a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((failures X).card:ℝ) ≤ C*(X:ℝ)^a := by
  obtain ⟨B,hb,hm⟩ := hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_frame
  apply join_failures (K:=4800000*B) ha (2*N+6)
  intro X hX
  apply fresh_bound h hb ha hm _ (by omega)
  intro n hn
  have h₁ := (where_fresh hn).1
  exact hN n (by omega)

end
end G018Transfer

theorem Conjectures.Goldbach.Gn45LadderMeanSquareTransfer :
    (by
  classical
  exact
    ∀ (s : ℕ → ℝ) (a : ℝ), 0 < a → 1/2 ≤ s 2 →
      (∀ m : ℕ, 0 < m → Even m → s m = s 2 * (if 3 ∣ m then 2 else 1) *
        ∏ p ∈ m.primeFactors.filter (fun p => 5 ≤ p), (1 + 1 / ((p:ℝ)-2))) →
      (∃ B : ℝ, 0 < B ∧ ∀ x : ℕ, 2 ≤ x →
        ∑ m ∈ Finset.Ioc x (2*x),
          ((∑ i ∈ Finset.Ico 1 m, ArithmeticFunction.vonMangoldt i *
            ArithmeticFunction.vonMangoldt (m-i)) - (m:ℝ)*s m)^2 ≤ B * (x:ℝ)^(2+a)) →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.range (X+1)).filter (fun n => 65536 ≤ n ∧ Even n ∧ ¬ (
          let P := (Finset.Ico 3 n).filter Nat.Prime
          let k := Nat.log 2 n + 1
          let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
          let H := fun j : ℕ => R (n+6*j) * R (n-6*j)
          ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = R n →
            (∀ i : ℕ, Z (i+2) = R n * Z (i+1) + H ((i+2)/2) * Z i) →
            2^k * (∏ j ∈ Finset.Icc 1 k, H j) < Z (2*k)))).card : ℝ) ≤ C * (X:ℝ)^a) := by
  classical
  intro s a ha hs hf hh
  obtain ⟨C,hC,h⟩ := G018Transfer.estimate (s:=s) ⟨hs,hf⟩ ha hh
  refine ⟨C,hC,?_⟩
  intro X hx
  convert h X hx using 1
  congr 2
  ext n
  rw [G018Transfer.failures,Finset.mem_filter,Finset.mem_filter,G018Transfer.bad]
  rfl
