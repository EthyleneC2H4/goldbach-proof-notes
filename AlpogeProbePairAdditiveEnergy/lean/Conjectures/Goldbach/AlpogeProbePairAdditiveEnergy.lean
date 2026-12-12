import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Uniform

noncomputable section
namespace PairSieve
open Finset Real Filter
open scoped Topology BigOperators

variable {s t P : PF} {m n p D z : ℕ} {B : ℕ → PF}
variable {N : ℕ}

def energy (N : ℕ) : ℝ :=
  ∑ t ∈ range (2*N+1), ((fibers N t).card : ℝ)^2

-- The shifts can coalesce for just three values of the sum. The trivial
-- bound on those fibers is lower order after summing over all t.
lemma energy_finite (hn : 2 ≤ N) (hl : 8 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : 2 ≤ z) (hsize : z^64 ≤ N) (hzL : log N ≤ 256 * log z)
    (hlog : (log N)^8 ≤ N)
    (hsmall : 6 * (log N)^7 ≤ N)
    (hbig : 6 * C^2 * (log (log N))^16 ≤ log N) :
    energy N * (log N)^7 ≤ (N:ℝ)^3 := by
  let L := log (N:ℝ)
  let R := C * N * (log L)^8
  let E : PF := {0,N,2*N}
  let A := range (2*N+1)
  let X := ((N:ℝ)*L^4)^2
  have hL : 0 < L := by unfold L;linarith
  have hX : 0 ≤ X := sq_nonneg _
  have hE : E.card ≤ 3 := by
    have hx := card_insert_le 0 ({N,2*N} : PF)
    have hy := card_insert_le N ({2*N} : PF)
    rw [card_singleton] at hy
    exact hx.trans (Nat.succ_le_succ hy)
  have hcard : (A.card : ℝ) ≤ 3*N := by
    dsimp [A]
    rw [card_range]
    exact_mod_cast (by omega : 2*N+1 ≤ 3*N)
  let c := fun t => ((fibers N t).card : ℝ)
  have hpt (t) (ht : t ∈ A) :
      (c t * L^4)^2 ≤ R^2 + (if t ∈ E then X else 0) := by
    have hcp : 0 ≤ c t * L^4 := by unfold c; positivity
    split
    · have hc : c t ≤ N := by
        have hh := card_le_card (fiber_subset N t)
        rw [card_range] at hh
        unfold c; exact_mod_cast hh
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ hcp (mul_le_mul_of_nonneg_right hc (by positivity)) 2)
    · rename_i he
      simp only [E,mem_insert,mem_singleton,not_or] at he
      rw [add_zero]
      exact pow_le_pow_left₀ hcp (uniform hn hl hll hz hsize hzL hlog (Nat.le_of_lt_succ
        (mem_range.mp ht)) he.1 he.2.1 he.2.2) _
  have htot : energy N * L^8 ≤ 3*N*R^2 + 3*X := by
    calc
      _ = ∑ t ∈ A, (c t * L^4)^2 := by
        unfold energy
        rw [Finset.sum_mul]
        exact sum_congr rfl fun t _ => by unfold c; ring
      _ ≤ ∑ t ∈ A, (R^2 + (if t ∈ E then X else 0)) := sum_le_sum hpt
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
        have hle : (A.filter (· ∈ E)).card ≤ 3 :=
          (card_le_card (show A.filter (· ∈ E) ⊆ E from fun _ h => (mem_filter.mp h).2)).trans hE
        exact add_le_add (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hX)
  have h₁ : 6*N*R^2 ≤ (N:ℝ)^3 * L := by
    change 6*C^2*(log L)^16 ≤ L at hbig
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hbig (show 0 ≤ (N:ℝ)^3 by positivity)]
  have h₂ : 6*X ≤ (N:ℝ)^3 * L := by
    change 6*L^7 ≤ N at hsmall
    unfold X
    linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (N:ℝ)^2 * L by positivity)]
  apply le_of_mul_le_mul_right _ hL
  change energy N * L^7 * L ≤ _
  linarith only [htot,h₁,h₂]

lemma level (hn : 2 ≤ N) (hl : 256 ≤ log N) :
    ∃ z : ℕ, 2 ≤ z ∧ z^64 ≤ N ∧ log N ≤ 256 * log z := by
  let x := exp (log N / 128)
  let z := ⌊x⌋₊
  have hx : 0 < x := Real.exp_pos _
  have hx2 : 2 ≤ x := by
    have he := Real.add_one_le_exp (log N /128)
    dsimp [x];linarith
  have hz : 2 ≤ z := Nat.le_floor (by simpa using hx2)
  have hr : (z:ℝ) ≤ x := Nat.floor_le hx.le
  have hxlog : log x = log N / 128 := Real.log_exp _
  have hzp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlz : 0 ≤ log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  refine ⟨z,hz,?_,?_⟩
  · have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h0 := Real.log_le_log hzp hr
    have hxz : (z:ℝ)^64 ≤ N := by
      apply (Real.log_le_log_iff (by positivity) hn0).mp
      rw [log_pow]
      norm_num
      linarith
    exact_mod_cast hxz
  · have hzt : 2 ≤ (z : ℝ) := by exact_mod_cast hz
    have hxf : x < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq := Real.log_le_log hx (by nlinarith : x ≤ (z:ℝ)^2)
    rw [log_pow] at hq
    norm_num at hq
    linarith

lemma pow_small (k : ℕ) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * (log x)^k ≤ x := by
  have h : Tendsto (fun x : ℝ => a * ((log x)^k/x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).const_mul a
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (0:ℝ)] with x hx hx0
  change a * (log x ^ k / x) < 1 at hx
  rw [← mul_div_assoc,div_lt_iff₀ hx0,one_mul] at hx
  exact hx.le

theorem estimate : ∀ᶠ N : ℕ in atTop, energy N * (log N)^7 ≤ (N:ℝ)^3 := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hLL := Real.tendsto_log_atTop.comp hL
  filter_upwards [eventually_ge_atTop 2, hL.eventually (eventually_ge_atTop 256),
    hLL.eventually (eventually_ge_atTop 1),hN.eventually (pow_small 8 1),
    hN.eventually (pow_small 7 6),hL.eventually (pow_small 16 (6*C^2))]
    with N hn hl hll hlog hsmall hbig
  change (256:ℝ) ≤ log N at hl
  obtain ⟨z,hz,hsize,hzL⟩ := level hn hl
  exact energy_finite hn (by linarith) hll hz hsize hzL (by simpa using hlog) hsmall hbig

end PairSieve
end

theorem Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let E := ∑ t ∈ Finset.range (2*N+1), (((S.filter fun x => x ≤ t ∧ t-x ∈ S).card:ℝ)^2)
    E*L^7 ≤ (N:ℝ)^3) := by
  classical
  obtain ⟨N₀,h⟩ := Filter.eventually_atTop.mp PairSieve.estimate
  exact ⟨N₀,fun N hN _ => h N hN⟩
