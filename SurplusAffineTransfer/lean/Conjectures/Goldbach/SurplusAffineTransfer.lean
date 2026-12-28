import Mathlib
import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeft
import Conjectures.Goldbach.SurplusAffineIdentity.LocalMixedLeftLocalMarkedMove
import Conjectures.Goldbach.SurplusAffinePrimeBv
import Conjectures.Goldbach.SurplusAffineMarkedMean
import Conjectures.Goldbach.SurplusAffineTrim
import Conjectures.Goldbach.SurplusAffineRealPair
import Conjectures.Goldbach.SurplusAffineSplit
import Conjectures.Goldbach.SurplusAffineIdentity.LocalMixedRight
import Conjectures.Goldbach.SurplusAffineZeroMode
import Conjectures.Goldbach.SurplusAffineDiscrepancy
import Conjectures.Goldbach.SurplusAffineTail

private theorem left_chain {a b c d e η : ℝ}
    (h1 : |a-b| ≤ η/4) (h2 : |c-b| ≤ η/4)
    (h3 : |c-d| ≤ η/4) (h4 : |d-e| ≤ η/4) : |a-e| ≤ η := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem left_move (N : ℕ) (X : Finset ℕ) {M : ℝ} (hM : 0 ≤ M)
    (P F G : ℕ → ℝ) (hp : ∀ x, 0 ≤ P x) {r : ℝ}
    (h : (∑ x ∈ X, P x * |F (N-x) - G (N-x)|) / M ≤ r) :
    |(∑ x ∈ X, P x * F (N-x)) / M - (∑ x ∈ X, P x * G (N-x)) / M| ≤ r := by
  rw [← sub_div, abs_div, abs_of_nonneg hM, ← Finset.sum_sub_distrib]
  refine le_trans (div_le_div_of_nonneg_right ?_ hM) h
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum fun x _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hp x)]

private theorem left_mass (N : ℕ) :
    0 ≤ 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) *
       (∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)) * N / (Real.log N)^2 := by
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg _ (Nat.cast_nonneg _)
  refine mul_nonneg (mul_nonneg (by norm_num) (tprod_nonneg fun p => ?_)) ?_
  · split
    · rename_i hp
      have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      exact sub_nonneg.mpr ((div_le_iff₀ (by nlinarith : 0 < ((p:ℝ)-1)^2)).mpr (by nlinarith))
    · norm_num
  · apply Finset.prod_nonneg
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)

private theorem provedMixedLeft : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (T U) (S Z C) - (1-b)| ≤ η) := by
  classical
  intro δ hδ hd η hη
  have h : 0 < η/4 := by positivity
  obtain ⟨e₀,he₀,ha⟩ := Conjectures.Goldbach.SurplusAffineIdentity.LocalMixedLeftLocalMarkedMove δ hδ hd _ h
  refine ⟨e₀,he₀,?_⟩
  intro ε hε he hes
  obtain ⟨n₁,h₁⟩ := Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeft δ hδ hd ε hε he _ h
  obtain ⟨n₂,h₂⟩ := ha ε hε he hes
  obtain ⟨n₃,h₃⟩ := Conjectures.Goldbach.SurplusAffinePrimeBv δ hδ hd _ h
  obtain ⟨n₄,h₄⟩ := Conjectures.Goldbach.SurplusAffineMarkedMean δ hδ hd _ h
  refine ⟨n₁+n₂+n₃+n₄+2,?_⟩
  intro N hN ev L c Z b σ M lo X br μ A h' C U t S T
  let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
  let P := fun n : ℕ => if n.Prime then (1:ℝ) else 0
  have hy : Y ≤ (N:ℝ)^((501:ℝ)/1000) := by
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hr : Real.exp (-3 * (Real.log L)^4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Real.log L)^2)])
    refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  exact left_chain (h₁ N (by omega) ev)
    (left_move N X (left_mass N) P (S Y C) (S Z C) (fun x => by unfold P;split <;> norm_num)
      (h₂ N (by omega) ev))
    (h₃ N (by omega) ev C (Or.inr rfl)) (h₄ N (by omega) ev Y le_rfl hy)

-- Combine six error terms after the exact bilinear split.
private theorem affine_errors {d p j t a b f r c m η : ℝ}
    (ht : |d - (p - j)| ≤ η/6) (hp : |t - p| ≤ η/6)
    (hs : t = a + b - f + r) (hl : |a - c| ≤ η/6)
    (hr : |b - c| ≤ η/6) (hz : |m - c| ≤ η/6) (hf : |f - m| ≤ η/6) :
    |d - (c + r - j)| ≤ η := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem provedIdentity : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let J : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ A n = ∅ then 1 else 0
    let D := -∑ p ∈ (Finset.Icc (2:ℕ) (N-2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3), (-1:ℝ)^(Ω (N-p))
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    |D/M - (1-b + R - br P J)| ≤ η) := by
  classical
  intro δ hδ hd η hη
  have h : 0 < η/6 := by positivity
  obtain ⟨el, hl, left⟩ := provedMixedLeft δ hδ hd _ h
  obtain ⟨er, hr, right⟩ := Conjectures.Goldbach.SurplusAffineIdentity.LocalMixedRight δ hδ hd _ h
  refine ⟨min el er, lt_min hl hr, ?_⟩
  intro ε hε he hex
  obtain ⟨n₁, h₁⟩ := Conjectures.Goldbach.SurplusAffineTrim δ hδ hd _ h
  obtain ⟨n₂, h₂⟩ := Conjectures.Goldbach.SurplusAffineRealPair δ hδ hd ε hε he _ h
  obtain ⟨n₃, h₃⟩ := left ε hε he (lt_min_iff.mp hex).1
  obtain ⟨n₄, h₄⟩ := right ε hε he (lt_min_iff.mp hex).2
  obtain ⟨n₅, h₅⟩ := Conjectures.Goldbach.SurplusAffineZeroMode δ hδ hd ε hε he _ h
  obtain ⟨n₆, h₆⟩ := Conjectures.Goldbach.SurplusAffineDiscrepancy δ hδ hd ε hε he _ h
  refine ⟨n₁+n₂+n₃+n₄+n₅+n₆, ?_⟩
  intro N hN ev
  exact affine_errors (h₁ N (by omega) ev) (h₂ N (by omega) ev)
    (Conjectures.Goldbach.SurplusAffineSplit δ hδ hd ε hε he N) (h₃ N (by omega) ev) (h₄ N (by omega) ev)
    (h₅ N (by omega) ev) (h₆ N (by omega) ev)

private theorem tail_step {s b d j r η : ℝ} (ht : j ≤ η / 2)
    (hi : |d - (1 - b + r - j)| ≤ η / 2) (hb : b ≤ s) :
    1 - s + r - η ≤ d := by
  linarith [(abs_le.mp hi).1]

theorem Conjectures.Goldbach.SurplusAffineTransfer : (by
  classical
  exact
    ∀ η : ℝ, 0 < η → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/20 → δ < d₀ →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let D := -∑ p ∈ (Finset.Icc (2:ℕ) (N-2)).filter (fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3), (-1:ℝ)^(Ω (N-p))
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    1 - Real.log 2 + R - η ≤ D/M) := by
  classical
  intro η hη
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨d₀, hd₀, ht⟩ := Conjectures.Goldbach.SurplusAffineTail (η / 2) hhalf
  refine ⟨d₀, hd₀, ?_⟩
  intro δ hδ hδ' hsmall
  obtain ⟨N₁, hJ⟩ := ht δ hδ hδ' hsmall
  obtain ⟨e₀, he₀, he⟩ := provedIdentity δ hδ hδ' (η / 2) hhalf
  refine ⟨e₀, he₀, ?_⟩
  intro ε hε hε' heps
  obtain ⟨N₂, hI⟩ := he ε hε hε' heps
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hEven
  have hb : Real.log (2 * (1/2-δ) / (1-(1/2-δ))) ≤ Real.log 2 := by
    have hc : 0 < 1/2-δ := by linarith
    have hv : 0 < 1-(1/2-δ) := by linarith
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hv).mpr (by linarith))
  exact tail_step (hJ N (max_le_iff.mp hN).1 hEven) (hI N (max_le_iff.mp hN).2 hEven) hb
