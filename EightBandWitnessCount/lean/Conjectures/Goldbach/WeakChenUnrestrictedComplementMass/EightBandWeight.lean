import Mathlib

open Finset
open scoped BigOperators

namespace ChenComplementResearch.EightBand

private def singleDebit : Fin 8 → ℤ := ![5, 6, 6, 5, 5, 4, 3, 0]

/-- Symmetric table for the unordered pairs of positions, including equal bands. -/
private def pairCredit : Fin 8 → Fin 8 → ℤ :=
  ![![2, 3, 3, 2, 2, 1, 0, 0], ![3, 2, 2, 1, 1, 0, 0, 0],
    ![3, 2, 2, 1, 0, 0, 0, 0], ![2, 1, 1, 0, 0, 0, 0, 0],
    ![2, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]

private theorem single_nonneg : ∀ i, 0 ≤ singleDebit i := by decide

private theorem credit_le_debits : ∀ i j, pairCredit i j ≤ singleDebit i + singleDebit j := by
  decide

private def pairSum : List (Fin 8) → ℤ
  | [] => 0
  | i :: tail => (tail.map (pairCredit i)).sum + pairSum tail

private def score (bands : List (Fin 8)) : ℤ :=
  (if 0 ∈ bands then 8 else 10) - (bands.map singleDebit).sum + pairSum bands

private theorem small_score (bands : List (Fin 8)) (h : bands.length ≤ 2) : score bands ≤ 10 := by
  have hbase : (if 0 ∈ bands then (8 : ℤ) else 10) ≤ 10 := by split <;> decide
  unfold score
  suffices hpair : pairSum bands ≤ (bands.map singleDebit).sum by linarith
  match bands with
  | [] => decide
  | [i] => simpa [pairSum] using single_nonneg i
  | [i, j] => simpa [pairSum] using credit_le_debits i j
  | _ :: _ :: _ :: xs => simp at h

private noncomputable def logRatio (N q : ℕ) : ℝ := Real.log q / Real.log N

/-- Right endpoints of the eight bands are excluded; the last band ends at one. -/
private noncomputable def band (x : ℝ) : Fin 8 :=
  if x < 152 / 1000 then 0 else if x < 176 / 1000 then 1 else
  if x < 196 / 1000 then 2 else if x < 212 / 1000 then 3 else
  if x < 218 / 1000 then 4 else if x < 234 / 1000 then 5 else
  if x < 292 / 1000 then 6 else 7

/-- The initial eight-band weight of Guo, Li, Luo, Shen and Yan, on actual prime factors. -/
noncomputable def weight (N n : ℕ) : ℝ := by
  classical
  exact if 1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors,
      90 / 1000 ≤ logRatio N q ∧ logRatio N q < 1 then
    (score (n.primeFactorsList.map (fun q => band (logRatio N q))) : ℝ) / 10 else 0

private theorem weight_le_one_of_short (N n : ℕ) (h : n.primeFactorsList.length ≤ 2) :
    weight N n ≤ 1 := by
  classical
  unfold weight
  split
  · have hs := small_score (n.primeFactorsList.map (fun q => band (logRatio N q))) (by simpa using h)
    have hr : (score (n.primeFactorsList.map (fun q => band (logRatio N q))) : ℝ) ≤ 10 :=
      by exact_mod_cast hs
    linarith
  · norm_num

private theorem short_representation {n : ℕ} (hn : 1 < n) (h : n.primeFactorsList.length ≤ 2) :
    ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ n = r * q := by
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  match hl : n.primeFactorsList with
  | [] => rw [hl, List.prod_nil] at hprod; omega
  | [q] =>
    have hq := Nat.prime_of_mem_primeFactorsList (n := n) (p := q) (by simp [hl])
    exact ⟨1, q, Or.inl rfl, hq, hq.one_le, by simpa [hl] using hprod.symm⟩
  | [q, r] =>
    have hq := Nat.prime_of_mem_primeFactorsList (n := n) (p := q) (by simp [hl])
    have hr := Nat.prime_of_mem_primeFactorsList (n := n) (p := r) (by simp [hl])
    have hp : n = q * r := by simpa [hl] using hprod.symm
    rcases le_total q r with hqr | hrq
    · exact ⟨q, r, Or.inr hq, hr, hqr, hp⟩
    · exact ⟨r, q, Or.inr hr, hq, hrq, hp.trans (Nat.mul_comm q r)⟩
  | _ :: _ :: _ :: xs => simp [hl] at h

/-- The prime witnesses counted in the frozen statement. Each source prime occurs once. -/
noncomputable def witnesses (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N + 1)).filter fun p => p.Prime ∧
    ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q

def primesThrough (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

/-- The initial eight-band lower sieve on the frozen witness set. The second sum charges
the positive weight on complements with at least three prime factors counted with multiplicity. -/
theorem initial_weight_sum_le_witnesses (N : ℕ) :
    (∑ p ∈ primesThrough N, weight N (N - p)) -
      (∑ p ∈ (primesThrough N).filter (fun p => 3 ≤ (N - p).primeFactorsList.length),
        max (weight N (N - p)) 0) ≤ ((witnesses N).card : ℝ) := by
  classical
  have hin : witnesses N ⊆ primesThrough N := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hcard : ((witnesses N).card : ℝ) =
      ∑ p ∈ primesThrough N, if p ∈ witnesses N then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have he : (primesThrough N).filter (fun p => p ∈ witnesses N) = witnesses N := by
      ext p; simp only [mem_filter, and_iff_right_of_imp (fun h => hin h)]
    simp [he]
  rw [hcard, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := mem_filter.mp hp
  have hple : p ≤ N := by have := mem_range.mp hpr.1; omega
  by_cases hmany : 3 ≤ (N - p).primeFactorsList.length
  · rw [ite_eq_left hmany]
    have hle := le_max_left (weight N (N - p)) 0
    split <;> linarith
  · rw [ite_eq_right hmany, sub_zero]
    have hsmall : (N - p).primeFactorsList.length ≤ 2 := by omega
    by_cases hn : 1 < N - p
    · obtain ⟨r, q, hr, hq, hrq, he⟩ := short_representation hn hsmall
      have hmem : p ∈ witnesses N := mem_filter.mpr ⟨hpr.1, hpr.2, r, q, hr, hq, hrq, by omega⟩
      rw [ite_eq_left hmem]
      exact weight_le_one_of_short N (N - p) hsmall
    · have hz : weight N (N - p) = 0 := by simp [weight, hn]
      rw [hz]; split <;> norm_num

/-- Slack in the published initial two estimates and their joint finite allowance. -/
theorem initial_budget_margin : (0.06346193 : ℚ) <
    197261013821460450637420350942137 / 38906249999999930000000000000000 -
    3.03380067 - 0.0001 - 1233 / 625 := by norm_num

/-- Arithmetic of the initial model with zero feedback and two ordinary rough roots.
The fraction is the directed ordinary-grid output. The two comparisons use different
switched-sieve prices for the same density upper bound. -/
theorem ordinary_budget_margins :
    let root : ℚ := 121892906426153274675228120058867 / 24316406249999956250000000000000
    (0.0060839 : ℚ) < root - 3.03380067 - 0.0001 - 1233 / 625 ∧
    (0.0004454 : ℚ) < root - (6.77428 / 6.761713) * 3.03380067 - 0.0001 - 1233 / 625 := by
  norm_num

end ChenComplementResearch.EightBand
