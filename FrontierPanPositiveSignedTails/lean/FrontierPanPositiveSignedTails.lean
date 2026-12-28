import Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity.Goldbach.SingleNPan
/-!
Positive-parameter equivalence for Pan W1. Use the formulas in the
Goldbach Frontier authors' SingleNPan.lean, Apache 2.0, available at
CGandGameEngineLearner/goldbach-proofs, revision 4c2cd0c1ac63.
The proof uses the exact divisor change of variables from that module.
We keep the non-coprime terms, prove the signed tail identity by finite
summation by parts, and exclude nonpositive exponents using two elementary
harmonic sums. No zero hypothesis is required.
Proof developed by OpenAI GPT-6 with Codex.
-/

namespace G018Pan
open Goldbach.SingleN Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical
noncomputable section
variable {d j k m n p t N K D : ℕ} {x δ α ε : ℝ}

def mu (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def cost (d : ℕ) := mu d * Real.log d
def lev (N K : ℕ) := (N-1)/(K+1)
def endpt (N K d : ℕ) := N-d*(K+1)
def ap (N K d : ℕ) := ∑ m ∈ (Icc 1 (endpt N K d)).filter (fun m => m ≡ N [MOD d]), vonMangoldt m
def expected (N K d : ℕ) := (endpt N K d : ℝ)/d.totient
def refMain (K N : ℕ) :=
  -(∑ d ∈ Icc 1 (N - 1), if N.Coprime d then cost d*expected N K d else 0)
def unclean (N K : ℕ) := ∑ d ∈ Icc 1 (N - 1), if N.Coprime d then 0 else cost d*ap N K d
def one (N K d : ℕ) := if N.Coprime d then mu d * (ap N K d - expected N K d) else 0
def partialTail (N K t : ℕ) := ∑ d ∈ (Icc 1 (lev N K)).filter (fun d => t<d), one N K d
def weight (t : ℕ) := Real.log (t+1:ℕ) - Real.log t
def combined (N K : ℕ) := rN N + unclean N K + ∑ t ∈ range (lev N K), weight t * partialTail N K t
def cut (δ : ℝ) (N : ℕ) := ⌊(N:ℝ)^(1/2+δ)⌋₊
def target (N : ℕ) (δ : ℝ) := (N:ℝ)^(1-δ) * Real.log N ^ 4
def good (N : ℕ) (δ : ℝ) :=
  panT (cut δ N) N ≤ refMain (cut δ N) N - target N δ

set_option maxHeartbeats 3000000 in
lemma cost_bound (hd : d ≤ N) : |cost d| ≤ Real.log N := by
  have hm : |mu d| ≤ 1 := by
    unfold mu
    exact_mod_cast (show |ArithmeticFunction.moebius d| ≤ 1 from ArithmeticFunction.abs_moebius_le_one)
  rw [cost,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  refine (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hm).trans ?_
  by_cases h : d=0
  · simpa [h] using Real.log_natCast_nonneg N
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hd)

set_option maxHeartbeats 3000000 in
lemma empty_ap (hl : lev N K < d) : endpt N K d = 0 := by
  rw [lev,Nat.div_lt_iff_lt_mul (by omega : 0<K+1)] at hl
  unfold endpt
  omega

set_option maxHeartbeats 3000000 in
lemma outside (hl : lev N K < d) : one N K d = 0 := by
  simp [one,expected,ap,empty_ap hl]

set_option maxHeartbeats 3000000 in
lemma collect (N K : ℕ) :
    ∑ t ∈ range (lev N K), weight t * partialTail N K t =
      ∑ d ∈ Icc 1 (N-1), Real.log d * one N K d := by
  unfold partialTail
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have he : ∑ d ∈ Icc 1 (lev N K), Real.log d * one N K d =
      ∑ d ∈ Icc 1 (N-1), Real.log d * one N K d := by
    refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self (N-1) (K+1))) ?_
    intro i hi hn
    have ht : lev N K < i := lt_of_not_ge fun he => hn (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,he⟩)
    rw [outside ht,mul_zero]
  rw [← he]
  refine sum_congr rfl fun d hd => ?_
  have hr : (range (lev N K)).filter (fun t => t<d) = range d := by
    ext t
    have hb := (mem_Icc.mp hd).2
    rw [mem_filter,mem_range,mem_range]
    omega
  have hw : ∑ t ∈ range d, weight t = Real.log d := by
    simpa only [weight,Nat.cast_zero,Real.log_zero,sub_zero] using
      (sum_range_sub (fun n : ℕ => Real.log n) d)
  rw [← sum_filter,hr,← sum_mul,hw]

set_option maxHeartbeats 3000000 in
theorem identity (N K : ℕ) :
    combined N K = refMain K N - panT K N := by
  rw [combined,collect,rN_eq_panS_sub_panT,panS_eq_progression]
  change -(∑ d ∈ Icc 1 (N-1), cost d * ap N K d) - panT K N +
    unclean N K + (∑ d ∈ Icc 1 (N-1), Real.log d * one N K d) = _
  have h : (∑ d ∈ Icc 1 (N-1), cost d*ap N K d) =
      -refMain K N + unclean N K + ∑ d ∈ Icc 1 (N-1), Real.log d * one N K d := by
    rw [refMain,neg_neg,unclean,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold one cost
    split <;> ring
  rw [h]
  ring

set_option maxHeartbeats 3000000 in
lemma mangoldt_cap (h : k ≤ n) : vonMangoldt k ≤ Real.log n := by
  by_cases h0 : k=0
  · subst k
    simpa using Real.log_natCast_nonneg n
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr h))

def har (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹

set_option maxHeartbeats 3000000 in
lemma har_nonneg (N : ℕ) : 0 ≤ har N := sum_nonneg (fun _ _ => by positivity)
set_option maxHeartbeats 3000000 in
lemma har_mono (h : m ≤ n) : har m ≤ har n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => by positivity)

set_option maxHeartbeats 3000000 in
lemma har_top (N : ℕ) : har N ≤ 1+Real.log N := by
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  exact hh

set_option maxHeartbeats 3000000 in
lemma tau_phi (d : ℕ) (hd : 0 < d) : d ≤ d.divisors.card*d.totient := by
  have hφ := Nat.totient_pos.mpr hd
  calc
    _ = ∑ i ∈ d.divisors, Nat.totient i := (Nat.sum_totient d).symm
    _ ≤ ∑ _i ∈ d.divisors, d.totient := sum_le_sum fun i hi =>
      Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
    _ = _ := by rw [sum_const,smul_eq_mul]

set_option maxHeartbeats 3000000 in
lemma phi_sum (n : ℕ) : ∑ d ∈ Icc 1 n, (d.totient:ℝ)⁻¹ ≤ har n ^ 2 := by
  have hu : ∑ d ∈ Icc 1 n, (d.totient:ℝ)⁻¹ ≤
      ∑ d ∈ Icc 1 n, ∑ b ∈ d.divisors, (b:ℝ)⁻¹ * ((d/b:ℕ):ℝ)⁻¹ := by
    refine sum_le_sum fun d h => ?_
    have hd : 0 < d := (mem_Icc.mp h).1
    have hp := Nat.totient_pos.mpr hd
    have hc : ∑ b ∈ d.divisors, (b:ℝ)⁻¹ * ((d/b:ℕ):ℝ)⁻¹ =
        ∑ _b ∈ d.divisors, (d:ℝ)⁻¹ := by
      refine sum_congr rfl fun b hb => ?_
      rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
    rw [hc,sum_const,nsmul_eq_mul,← one_div,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast tau_phi d hd
  refine hu.trans ?_
  rw [sum_divisors_swap n (fun b k => (b:ℝ)⁻¹ * (k:ℝ)⁻¹),sq,har,sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (har_mono (Nat.div_le_self _ _)) (by positivity)

set_option maxHeartbeats 3000000 in
lemma ref_price (K N : ℕ) :
    |refMain K N| ≤ Real.log N * N * har N ^ 2 := by
  have hL := Real.log_natCast_nonneg N
  rw [refMain,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Icc 1 (N-1), Real.log N * N * (j.totient:ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      by_cases h : N.Coprime j
      · rw [ite_eq_left h,abs_mul,expected,abs_of_nonneg (by positivity : 0 ≤ (endpt N K j:ℝ)/j.totient),div_eq_mul_inv,← mul_assoc]
        have H := cost_bound ((mem_Icc.mp hj).2.trans (Nat.sub_le _ _))
        have he : (endpt N K j:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul H he (by positivity) hL) (by positivity)
      · rw [ite_eq_right h,abs_zero];positivity
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (phi_sum _).trans (pow_le_pow_left₀ (har_nonneg _) (har_mono (Nat.sub_le _ _)) _)

set_option maxHeartbeats 3000000 in
lemma pan_price (hK : K ≤ N) :
    |panT K N| ≤ Real.log N ^ 2 * N * har N := by
  have hL := Real.log_natCast_nonneg N
  unfold panT
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 1 K, Real.log N ^ 2 * N * (k:ℝ)⁻¹ := by
      refine sum_le_sum fun k hk => (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Icc 1 ((N-1)/k), Real.log N ^ 2 := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg,sq]
          have hd := (mem_Icc.mp hj).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
          exact mul_le_mul (cost_bound hd) (mangoldt_cap (Nat.sub_le _ _))
            vonMangoldt_nonneg hL
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm,mul_assoc,← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (Nat.cast_div_le.trans
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (har_mono hK) (by positivity)

set_option maxHeartbeats 3000000 in
lemma cut_le (hN : 1 ≤ N) (hu : δ ≤ 1/2) : cut δ N ≤ N := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N) (show 1/2+δ ≤ 1 by linarith)
  rw [Real.rpow_one] at h
  exact Nat.floor_le_of_le h

set_option maxHeartbeats 3000000 in
lemma cut_properties (hN : 2 ≤ N) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    1 ≤ cut δ N ∧ cut δ N ≤ N ∧ lev N (cut δ N)^2 < N := by
  have h1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have h₀ : 1 ≤ cut δ N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow h1 (by linarith))
  refine ⟨h₀,cut_le (by omega) hu,?_⟩
  have hlt : Real.sqrt N < (cut δ N:ℝ)+1 := by
    rw [Real.sqrt_eq_rpow]
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1
      (show 1/2 ≤ 1/2+δ by linarith)) (Nat.lt_floor_add_one _)
  have hh : N < (cut δ N+1)^2 := by
    have h := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  have hb : lev N (cut δ N)*(cut δ N+1) < N :=
    (Nat.div_mul_le_self _ _).trans_lt (by omega)
  by_cases hc : lev N (cut δ N) ≤ cut δ N+1
  · rw [sq]
    exact (Nat.mul_le_mul_left _ hc).trans_lt hb
  have hd' := Nat.mul_le_mul_right (cut δ N+1) (le_of_not_ge hc)
  rw [sq] at hh
  omega

set_option maxHeartbeats 3000000 in
lemma impossible (hN : 2 ≤ N) (hL : 7 ≤ Real.log N) (hd : δ ≤ 0) :
    ¬ good N δ := by
  intro h
  unfold good at h
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hl : 0 < Real.log N := by linarith
  have hh : har N ≤ 2*Real.log N := (har_top N).trans (by linarith)
  have h₁ := (abs_le.mp (ref_price (cut δ N) N)).2
  have h₂ := (abs_le.mp (pan_price (cut_le (by omega : 1 ≤ N)
    (by linarith : δ ≤ 1/2)))).1
  have h₃ : (N:ℝ) ≤ (N:ℝ)^(1-δ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (by omega) : (1:ℝ) ≤ N) (show 1 ≤ 1-δ by linarith))
  have h₄ : Real.log N * N * har N^2 ≤ Real.log N * N * (2*Real.log N)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (har_nonneg _) hh _) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ Real.log N ^ 2 * N)
  have h₆ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ Real.log N ^ 4)
  have h₇ := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (N:ℝ)*Real.log N^3)
  unfold target at h
  linarith only [h,h₁,h₂,h₄,h₅,h₆,h₇,show 0 < (N:ℝ)*Real.log N^3 by positivity]

def W : Prop := ∃ δ : ℝ, δ ≤ 1/2 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
  ∀ N ≥ N₀, Even N → good N δ

def Positive : Prop := ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
  ∀ᶠ N : ℕ in atTop, Even N → good N δ

set_option maxHeartbeats 3000000 in
theorem positive : W ↔ Positive := by
  constructor
  · rintro ⟨δ,hu,Y,hY,h⟩
    have hd : 0 < δ := by
      by_contra! hd
      let N := 2*(Y+⌈Real.exp 7⌉₊)
      have h₀ : Y ≤ N := by unfold N; omega
      have h₁ : 7 ≤ Real.log N := by
        rw [← Real.log_exp 7]
        exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans
          (Nat.cast_le.mpr (by unfold N;omega)))
      exact impossible (hY.trans h₀) h₁ hd (h N h₀ (even_two_mul _))
    exact ⟨δ,hd,hu,eventually_atTop.mpr ⟨Y,h⟩⟩
  · rintro ⟨δ,_,hu,he⟩
    obtain ⟨Y,hY⟩ := eventually_atTop.mp he
    exact ⟨δ,hu,max Y 2,le_max_right _ _, fun N hN => hY N ((le_max_left _ _).trans hN)⟩

def signed : Prop := ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
  ∀ᶠ N : ℕ in atTop, Even N →
    1 ≤ cut δ N ∧ cut δ N ≤ N ∧ lev N (cut δ N)^2 < N ∧
    target N δ ≤ combined N (cut δ N)

set_option maxHeartbeats 3000000 in
theorem signed_iff : W ↔ signed := by
  rw [positive]
  constructor
  · rintro ⟨δ,hd,hu,he⟩
    refine ⟨δ,hd,hu,?_⟩
    filter_upwards [he,eventually_ge_atTop 2] with N hN h₂ hEven
    have hv := cut_properties h₂ hd hu
    refine ⟨hv.1,hv.2.1,hv.2.2,?_⟩
    rw [identity]
    have hx := hN hEven
    unfold good at hx
    linarith
  · rintro ⟨δ,hd,hu,he⟩
    refine ⟨δ,hd,hu,?_⟩
    filter_upwards [he] with N hN hEven
    have hh := (hN hEven).2.2.2
    rw [identity] at hh
    unfold good
    linarith

end
end G018Pan

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.FrontierPanPositiveSignedTails :
  ((by
  classical
  exact
    ∃ δ : ℝ, δ ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
        let M : ℝ :=
          -(∑ d ∈ Finset.Icc 1 (N - 1),
            if Nat.Coprime N d then
              (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
                (((N - d * (K + 1) : ℕ) : ℝ) / (Nat.totient d : ℝ))
            else 0)
        let T : ℝ :=
          ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
            (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) *
              ArithmeticFunction.vonMangoldt (N - k * j)
        T ≤ M - (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ 4) ↔
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ᶠ N : ℕ in Filter.atTop, Even N →
        let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
        let D := (N - 1) / (K + 1)
        let Y := fun d : ℕ => N - d * (K + 1)
        let A := fun d : ℕ => ∑ n ∈ (Finset.Icc 1 (Y d)).filter (fun n => n ≡ N [MOD d]),
          ArithmeticFunction.vonMangoldt n
        let R := ∑ m ∈ Finset.Icc 1 (N - 1), ArithmeticFunction.vonMangoldt m *
          ArithmeticFunction.vonMangoldt (N - m)
        let B := ∑ d ∈ Finset.Icc 1 (N - 1), if N.Coprime d then 0 else
          (ArithmeticFunction.moebius d : ℝ) * Real.log d * A d
        let H := fun t : ℕ => ∑ d ∈ (Finset.Icc 1 D).filter (fun d => t < d),
          if N.Coprime d then (ArithmeticFunction.moebius d : ℝ) *
            (A d - (Y d : ℝ) / d.totient) else 0
        1 ≤ K ∧ K ≤ N ∧ D ^ 2 < N ∧
          (N : ℝ) ^ (1 - δ) * Real.log N ^ 4 ≤ R + B +
            ∑ t ∈ Finset.range D, (Real.log (t + 1 : ℕ) - Real.log t) * H t) :=
  G018Pan.signed_iff

