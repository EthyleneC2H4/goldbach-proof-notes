import LiS2Benchmark

/-!
Arithmetic progression form of the first-divisor sum.
Each modular restriction is imposed on the actual prime input.
-/
noncomputable section
namespace LiS2
open Finset
open scoped Classical

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

def goodAP (N q p : ℕ) : Prop :=
  p ≡ N [MOD q] ∧ ∀ r ∈ allowed N q, ¬ p ≡ N [MOD r]

def hit (N q : ℕ) := (primes N).filter (goodAP N q)

def piAP (N m : ℕ) : ℝ := ((primes N).filter (fun p => p ≡ N [MOD m])).card

lemma within {p N : ℕ} (hp : p ∈ primes N) : p ≤ N :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

theorem firstAt_card (N q : ℕ) : (firstAt N q).card = (hit N q).card := by
  have hm : firstAt N q = (hit N q).image (fun p => N-p) := by
    ext a
    rw [mem_image]
    constructor
    · intro h
      obtain ⟨hs,hd⟩ := mem_filter.mp h
      obtain ⟨hi,hf⟩ := mem_filter.mp hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have hle := within (N := N) hp
      refine ⟨p,mem_filter.mpr ⟨hp,(Nat.modEq_iff_dvd' hle).mpr hd,?_⟩,rfl⟩
      intro r hr he
      exact hf r hr ((Nat.modEq_iff_dvd' hle).mp he)
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨hp,hq,hf⟩ := mem_filter.mp hp
      have hle := within hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,?_⟩,
        (Nat.modEq_iff_dvd' hle).mp hq⟩
      exact fun r hr he => hf r hr ((Nat.modEq_iff_dvd' hle).mpr he)
  rw [hm,card_image_iff]
  intro p hp r hr he
  have hp' := within (mem_filter.mp (show p ∈ hit N q from hp)).1
  have hr' := within (mem_filter.mp (show r ∈ hit N q from hr)).1
  dsimp at he
  omega

-- Weights may have either sign. The support is required to be coprime to q.
def Majorizes (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ d ∈ D, Nat.Coprime q d) ∧
  ∀ p ∈ primes N, q ∣ (N-p) →
    (if ∀ r ∈ allowed N q, ¬ r ∣ (N-p) then (1:ℝ) else 0) ≤
      ∑ d ∈ D, if d ∣ (N-p) then w d else 0

lemma ap_sum (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (hc : ∀ d ∈ D, Nat.Coprime q d) :
    (∑ d ∈ D, w d * piAP N (q*d)) =
      ∑ p ∈ primes N, ∑ d ∈ D, if q ∣ N-p ∧ d ∣ N-p then w d else 0 := by
  rw [sum_comm (s := primes N)]
  refine sum_congr rfl fun d hd => ?_
  rw [piAP,← sum_boole,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have he : p ≡ N [MOD q*d] ↔ q ∣ N-p ∧ d ∣ N-p := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (hc _ hd),Nat.modEq_iff_dvd' (within hp),
      Nat.modEq_iff_dvd' (within hp)]
  by_cases ht : q ∣ N-p ∧ d ∣ N-p
  · rw [ite_eq_left (he.mpr ht),ite_eq_left ht,mul_one]
  · rw [ite_eq_right (mt he.mp ht),ite_eq_right ht,mul_zero]

theorem upper_AP {N q : ℕ} {D : Finset ℕ} {w : ℕ → ℝ} (h : Majorizes N q D w) :
    ((firstAt N q).card:ℝ) ≤ ∑ d ∈ D, w d * piAP N (q*d) := by
  rw [firstAt_card,hit,← sum_boole,ap_sum _ _ _ _ h.1]
  refine sum_le_sum fun p hp => ?_
  have hh : goodAP N q p ↔ q ∣ (N-p) ∧ ∀ r ∈ allowed N q, ¬ r ∣ (N-p) := by
    simp only [goodAP,Nat.modEq_iff_dvd' (within hp)]
  by_cases hq : q ∣ N-p
  · simp only [hq,true_and] at hh ⊢
    simp only [hh]
    exact h.2 p hp hq
  · rw [ite_eq_right (fun h' => hq (hh.mp h').1)]
    simp [hq]

-- A q in the outer band consumes part of the distribution exponent.
theorem total_modulus {N q d : ℕ} {u t : ℝ} (hN : 0 < N)
    (hq : (q:ℝ) ≤ (N:ℝ)^u) (hd : (d:ℝ) ≤ (N:ℝ)^(t-u)) :
    ((q*d:ℕ):ℝ) ≤ (N:ℝ)^t := by
  rw [Nat.cast_mul]
  have h := mul_le_mul hq hd (by positivity) (by positivity)
  rwa [← Real.rpow_add (by positivity : (0:ℝ) < N),add_sub_cancel] at h

-- Main term in the real prime-counting normalization. No asymptotic PNT is used.
def principal (N m : ℕ) : ℝ := ((primes N).card:ℝ) / (m.totient:ℝ)

def mainMass (N : ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ band N (start N) (stop N), ∑ d ∈ D q, w q d * principal N (q*d)

def remainder (N : ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ band N (start N) (stop N), ∑ d ∈ D q,
    w q d * (piAP N (q*d) - principal N (q*d))

def Valid (N : ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ q ∈ band N (start N) (stop N), Majorizes N q (D q) (w q) ∧
    ∀ d ∈ D q, 0 < d ∧ Nat.Coprime d N

theorem loss_bound {N : ℕ} {D : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hv : Valid N D w) :
    (loss N (start N) (stop N) : ℝ) ≤ mainMass N D w + remainder N D w := by
  rw [loss,Nat.cast_sum,mainMass,remainder,← sum_add_distrib]
  refine sum_le_sum fun q hq => (upper_AP (hv q hq).1).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun d _ => le_of_eq (by ring)

-- For a direct sieve it suffices to exhibit weights with a small signed
-- remainder. No absolute value, no separate error for each residue is needed.
def Estimates : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, Even N →
    ∃ (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      Valid N D w ∧ mainMass N D w ≤ (budget + ε) * theta N ∧
      remainder N D w ≤ ε * theta N

theorem suffices_AP (e : Estimates) : BandEstimate := by
  intro δ hδ
  obtain ⟨M,hM⟩ := e (δ/2) (half_pos hδ)
  refine ⟨M,fun N hn he => ?_⟩
  obtain ⟨D,w,hv,hm,hr⟩ := hM N hn he
  exact (loss_bound hv).trans ((add_le_add hm hr).trans (le_of_eq (by ring)))

theorem from_AP (hw : WangInput) (he : Estimates) : Frozen :=
  transfer hw (suffices_AP he)

end LiS2
end

-- Cost test for a fixed-level upper profile in the Buchstab band.
-- With d = 14/25, the coordinate is s = d/t - 1, where q has size N^t.
-- We integrate a normalized profile U(s), so the cost is (1/d) times
-- the integral. Only the displayed pointwise comparisons are used.
noncomputable section
namespace LiS2
open Real MeasureTheory

def dMax : ℝ := 14/25
def leftS : ℝ := dMax * (309/50) - 1
def midS : ℝ := dMax * 8 - 1
def rightS : ℝ := dMax * (100/9) - 1

lemma profile_floor :
    119/20 * dMax < 4 * log (midS/leftS) + (rightS-midS) * (28/25) := by
  have h := (enclosure (x := midS/leftS)
    (by norm_num [leftS,midS,dMax]) (by norm_num [leftS,midS,dMax]) 10).1
  norm_num [leftS,midS,rightS,dMax,Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem cost_test (U : ℝ → ℝ)
    (hc : ContinuousOn U (Set.Icc leftS rightS))
    (h₁ : ∀ s ∈ Set.Icc leftS midS, 4/s ≤ U s)
    (h₂ : ∀ s ∈ Set.Icc midS rightS, 28/25 ≤ U s) :
    budget < 119/20 ∧ 119/20 < (∫ s in leftS..rightS, U s) / dMax := by
  have h0 : 0 < leftS := by norm_num [leftS,dMax]
  have h1 : leftS ≤ midS := by norm_num [leftS,midS,dMax]
  have h2 : midS ≤ rightS := by norm_num [rightS,midS,dMax]
  have ha : IntervalIntegrable U volume leftS midS :=
    ContinuousOn.intervalIntegrable_of_Icc h1 (hc.mono (Set.Icc_subset_Icc le_rfl h2))
  have hb : IntervalIntegrable U volume midS rightS :=
    ContinuousOn.intervalIntegrable_of_Icc h2 (hc.mono (Set.Icc_subset_Icc h1 le_rfl))
  have hk : IntervalIntegrable (fun s : ℝ => 4/s) volume leftS midS :=
    ContinuousOn.intervalIntegrable_of_Icc h1
      (continuousOn_const.div continuousOn_id (fun s hs => (h0.trans_le hs.1).ne'))
  have hf := intervalIntegral.integral_mono_on h1 hk ha h₁
  have hs := intervalIntegral.integral_mono_on h2 intervalIntegrable_const hb h₂
  have he : (∫ s in leftS..midS, 4/s) = 4 * log (midS/leftS) := by
    simp_rw [show ∀ s : ℝ, 4/s = 4*(1/s) by intro; ring]
    rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos h0 (h0.trans_le h1)]
  rw [he] at hf
  rw [intervalIntegral.integral_const,smul_eq_mul] at hs
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb,
    lt_div_iff₀ (by norm_num [dMax] : 0 < dMax)]
  exact ⟨by norm_num [budget],profile_floor.trans_le (add_le_add hf hs)⟩

end LiS2
end

noncomputable section
namespace LiS2
open Real Finset

private def corrected (n : ℕ) : ℝ := (harmonic n:ℝ) - log n - 1/(2*((n:ℝ)+1))

private lemma corrected_step {n : ℕ} (hn : 0 < n) : corrected (n+1) ≤ corrected n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hx : (1:ℝ)/(2*n+1) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have hl := sum_range_le_log_div (by positivity) hx 1
  have he : (1 + (1:ℝ)/(2*n+1)) / (1 - 1/(2*n+1)) = (n+1:ℝ) / n := by
    have hd := sub_pos.mpr hx
    field_simp
    ring
  rw [he,Real.log_div (by positivity) (by positivity)] at hl
  norm_num at hl
  have hu : 1 / ((n:ℝ)+1) + 1 / (2*((n:ℝ)+1)) - 1/(2*((n:ℝ)+1+1)) ≤
      2*(1/(2*(n:ℝ)+1)) := by
    field_simp
    linarith
  unfold corrected
  rw [harmonic_succ]
  push_cast
  simp only [one_div] at hl hu ⊢
  linarith only [hl,hu]

lemma gamma_factor : (28:ℝ)/25 ≤ 2 * exp (-eulerMascheroniConstant) := by
  have hn (n : ℕ) (h : 16 ≤ n) : corrected n ≤ corrected 16 := by
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (corrected_step (by omega : 0 < n)).trans ih
  have h := hn 2000 (by decide)
  have hg := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2000
  rw [eulerMascheroniSeq',ite_eq_right (by decide : (2000:ℕ) ≠ 0)] at hg
  have h16 : corrected 16 = (2436559:ℝ)/720720 - 4*log 2 - 1/34 := by
    unfold corrected
    norm_num
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
  rw [h16,corrected] at h
  have hlog := (enclosure (x := 25/14) (by norm_num) (by norm_num) 5).1
  norm_num [sum_range_succ] at hlog
  have hu : eulerMascheroniConstant < log (25/14) := by
    push_cast at h hg
    linarith only [hlog,h,hg,log_two_gt_d9]
  have hv := Real.exp_lt_exp.mpr hu
  rw [Real.exp_log (by norm_num)] at hv
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

theorem profile_cost (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Icc leftS rightS))
    (h₁ : ∀ s ∈ Set.Icc leftS midS, 2 * exp eulerMascheroniConstant / s ≤ F s)
    (h₂ : ∀ s ∈ Set.Icc midS rightS, 1 ≤ F s) :
    budget < (∫ s in leftS..rightS, 2 * exp (-eulerMascheroniConstant) * F s) / dMax := by
  have hp : 0 ≤ 2 * exp (-eulerMascheroniConstant) := by positivity
  have hl (s : ℝ) (hs : s ∈ Set.Icc leftS midS) :
      4 / s ≤ 2 * exp (-eulerMascheroniConstant) * F s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁ s hs) hp)
    rw [exp_neg,← mul_div_assoc]
    have he : 2 * (exp eulerMascheroniConstant)⁻¹ * (2 * exp eulerMascheroniConstant) = 4 := by
      field_simp
      norm_num
    exact he ▸ le_rfl
  have hr (s : ℝ) (hs : s ∈ Set.Icc midS rightS) :
      28 / 25 ≤ 2 * exp (-eulerMascheroniConstant) * F s :=
    gamma_factor.trans (le_mul_of_one_le_right hp (h₂ s hs))
  have h := cost_test _ (continuousOn_const.mul hc) hl hr
  exact h.1.trans h.2

end LiS2
end
