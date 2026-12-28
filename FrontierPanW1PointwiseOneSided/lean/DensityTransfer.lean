import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.EmberEdisonNumberTheory.FrontierPanDivisorIdentity.Goldbach.SingleNPan

/-!
A fixed positive multiple of n, rather than zero, as a threshold
for the Mangoldt convolution. The exceptional set can be used for
all positive Pan cut parameters bounded away from zero.

Adapted from CGandGameEngineLearner/goldbach-proofs (Apache-2.0)
GrhGoldbachExceptionDensity.lean, commit c894b6d00cc7340f8403eb184fb236e62ccf7934,
finite mean-square transfer (lines 2922-3054) and count_from_arc_estimates
(lines 6479-6551). The Fourier estimates are imported without modification.
This transfer uses a new predicate; it does not infer any quantitative
lower bound from the previous theorem about a zero representation count.
Assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Density
open Finset Filter ArithmeticFunction
open GoldbachDensityTransfer (mangoldtConvolution)
open Goldbach.SingleN (rN)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def low (r : ℝ) (n : ℕ) := n % 2 = 0 ∧ rN n ≤ r*n
def smallSet (r : ℝ) (X : ℕ) := (range (X+1)).filter (low r)

lemma match_sum (n : ℕ) : rN n = mangoldtConvolution n := by
  unfold rN mangoldtConvolution
  apply sum_subset
  · intro i hi
    rw [mem_range]
    have hv := mem_Icc.mp hi
    omega
  · intro i hi he
    rw [mem_range] at hi
    rw [mem_Icc] at he
    rcases (show i=0 ∨ i=n by omega) with rfl|rfl <;> simp

variable (r : ℝ)

private theorem fresh_exceptions_bound {X : ℕ} {α A c : ℝ} {D : ℕ → ℝ}
    (hX : 0 < X) (hc : 0 < c)
    (hgap : ∀ n ∈ smallSet r X \ smallSet r (X/2), c * X ≤ D n)
    (hmean : ∑ n ∈ range (X+1), (D n)^2 ≤ A*(X:ℝ)^(2+α)) :
    ((smallSet r X \ smallSet r (X/2)).card : ℝ) ≤ (A/c^2)*(X:ℝ)^α := by
  let S := smallSet r X \ smallSet r (X/2)
  have hXs : 0 < (X:ℝ) := by exact_mod_cast hX
  have hsub : S ⊆ range (X+1) := fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have ht : (S.card : ℝ)*(c*X)^2 ≤ ∑ n ∈ range (X+1), (D n)^2 := calc
    _ = ∑ _n ∈ S, (c*X)^2 := by simp
    _ ≤ ∑ n ∈ S, (D n)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hgap n hn) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg _
  have hh := ht.trans hmean
  rw [Real.rpow_add hXs,Real.rpow_two] at hh
  change (S.card:ℝ) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hXs)
  calc
    _ = (S.card:ℝ)*(c*X)^2 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

/-- A power estimate on fresh exceptions in each half-interval gives the same
power for the cumulative count, including the finitely many small inputs. -/
theorem join_half_intervals {α K : ℝ} (hα : 0 < α) (N : ℕ)
    (fresh : ∀ X : ℕ, N ≤ X → ((smallSet r X \ smallSet r (X/2)).card : ℝ) ≤ K*(X:ℝ)^α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((smallSet r X).card : ℝ) ≤ C*(X:ℝ)^α := by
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
      have hsub : smallSet r (X/2) ⊆ smallSet r X := by
        intro n hn
        obtain ⟨hr,he⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),he⟩
      have hcard := card_sdiff_add_card_eq_card hsub
      have hh : ((smallSet r X).card : ℝ) =
          ((smallSet r X \ smallSet r (X/2)).card : ℝ) + ((smallSet r (X/2)).card : ℝ) := by
        exact_mod_cast hcard.symm
      calc
        _ = _ := hh
        _ ≤ K*(X:ℝ)^α+C*(q*(X:ℝ)^α) := add_le_add hfresh (hsmall.trans (mul_le_mul_of_nonneg_left hratio hC.le))
        _ = (C*q+K)*(X:ℝ)^α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hcard := card_le_card (filter_subset (low r) (range (X+1)))
      simp only [card_range] at hcard
      calc
        _ ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast hcard
        _ ≤ (B+1:ℝ) := by push_cast; exact_mod_cast (by omega : X+1 ≤ B+1)
        _ ≤ C := le_max_left ..
        _ ≤ _ := le_mul_of_one_le_right hC.le hXp

private theorem near_info {n X : ℕ} (h : n ∈ smallSet r X \ smallSet r (X/2)) :
    X/2 < n ∧ n ≤ X ∧ low r n := by
  obtain ⟨hmem,hnout⟩ := mem_sdiff.mp h
  obtain ⟨hr,he⟩ := mem_filter.mp hmem
  refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp hr),he⟩
  by_contra! hlt
  exact hnout (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),he⟩)

theorem transfer {α c A : ℝ} (hα : 0 < α)
    (hc : 0 < c) (V : ℕ → ℕ → ℂ) (N : ℕ)
    (hmain : ∀ X : ℕ, N ≤ X → ∀ n, X/2 < n → n ≤ X → n % 2 = 0 → c*X ≤ ‖V X n‖)
    (hmean : ∀ X : ℕ, N ≤ X →
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X) * mangoldtConvolution n : ℝ) : ℂ) - V X n‖^2
        ≤ A*(X:ℝ)^(2+α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((smallSet (c/2) X).card : ℝ) ≤ C*(X:ℝ)^α := by
  let N₁ := 1
  apply join_half_intervals (c/2) (K := A/(c/2)^2) hα (2*(max N N₁+2))
  intro X hX
  apply fresh_exceptions_bound (c/2) (by omega) (by positivity) _ (hmean X (by omega))
  intro n hn
  obtain ⟨hh,hnx,he⟩ := near_info (c/2) hn
  have hp : mangoldtConvolution n ≤ c/2*n := by rw [← match_sum];exact he.2
  have hpos : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hwt : Real.exp (-(n:ℝ)/X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) X.cast_nonneg)
  let z := ((Real.exp (-(n:ℝ)/X) * mangoldtConvolution n : ℝ) : ℂ)
  have hz : ‖z‖ ≤ c/2*X := by
    dsimp only [z]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
    exact (mul_le_of_le_one_left hpos hwt).trans (hp.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnx) (by positivity)))
  have hdiff := norm_sub_norm_le (V X n) z
  rw [norm_sub_rev] at hdiff
  have hM := hmain X (by omega) n hh hnx he.1
  change c/2*X ≤ ‖z-V X n‖
  linarith


open AddCircle GoldbachDensityCircle GoldbachDensity MeasureTheory
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def Scarce (r : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
  ((smallSet r X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε)

theorem density (hgrh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ r : ℝ, 0 < r ∧ Scarce r := by
  classical
  obtain ⟨c,hc,P₀,Hlower⟩ := majorArcCoefficient_lower
  refine ⟨c/2,by positivity,?_⟩
  intro ε he
  have hη : 0 < ε/3 := by positivity
  have hloc := rational_arc_error hgrh hη
  have henergy := combined_arc_energy hη
  obtain ⟨L,hL,Hloc⟩ := hloc
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := henergy
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  have hx {X : ℕ} (h : N≤X) : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  have H (X : ℕ) (hN : N≤X) : ∃ Q : ℕ,
      (∀ n : ℕ, X/2<n → n≤X → n % 2 = 0 → c*X≤‖m X Q n‖) ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
    have h256 : (256:ℝ)≤X := (le_max_left ..).trans (hx hN)
    have h1 : (1:ℝ)≤X := by linarith
    have hp : 0<(X:ℝ) := by linarith
    obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
      Hcut X ((le_max_right ..).trans (hx hN))
    have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    refine ⟨Q,?_,?_⟩
    · intro n hh hn heven
      have hh' : X≤2*n := by omega
      have hreal : (X:ℝ)≤2*n := by exact_mod_cast hh'
      change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)‖
      rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
      exact Hlower _ _ _ hPQ hp (by linarith) (Nat.cast_le.mpr hn)
        (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr heven)
    · let S := (X:ℝ)^(3/4+ε/3)
      have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
        hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
        (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
        (A:=L*S)
        (fun i hi b hb => by
          obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
          exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
        (fun i hi b _ hminor => by
          obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
          exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
      have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
        (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
      have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
        (Filter.Eventually.of_forall hsup)
      have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
          ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
      simp only [hco] at hcoeff
      apply hcoeff.trans
      calc
        _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
          (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
        _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
  let Q (X : ℕ) := if h : N≤X then (H X h).choose else 0
  have HQ (X : ℕ) (h : N≤X) : Q X = (H X h).choose := by simp [Q,h]
  exact transfer (by positivity) hc (fun X n => m X (Q X) n) N
    (fun X h => by rw [HQ X h]; exact (H X h).choose_spec.1)
    (fun X h => by rw [HQ X h]; exact (H X h).choose_spec.2)


end
end G018Density

#print axioms G018Density.match_sum
#print axioms G018Density.join_half_intervals
#print axioms G018Density.transfer
#print axioms G018Density.density
