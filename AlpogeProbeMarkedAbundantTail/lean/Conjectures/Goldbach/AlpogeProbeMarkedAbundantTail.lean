import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace MarkedSquareTail
open Finset

-- Keep the telescope integral, including both floor errors.
lemma oneStep (N d : ℕ) (hd : 2 ≤ d) : N / d^2 + N / d ≤ N / (d-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d-1)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  have hm : d-1+1=d := by omega
  have h1 : N / d^2 * (d-1) * d ≤ N := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (show (d-1)*d ≤ d^2 by
      rw [pow_two];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans
      (Nat.div_mul_le_self N _)
  have h2 : N / d * (d-1) * d ≤ N*(d-1) := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [add_mul,add_mul]
  exact (Nat.add_le_add h1 h2).trans (by rw [add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,hm])

lemma tailSum (N D m : ℕ) (hD : 2 ≤ D) :
    (∑ k ∈ range m, N / (D+k)^2) + N / (D+m-1) ≤ N / (D-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_assoc,show D+m.succ-1 = D+m by omega]
    exact (Nat.add_le_add_left (oneStep N (D+m) (by omega)) _).trans ih

def multiples (N d : ℕ) : Finset ℕ :=
  (range (N / d^2)).image (fun r => d^2 * (r+1))

lemma mem_multiples {N d x : ℕ} (hx : 0 < x) (hN : x ≤ N) (hd : d^2 ∣ x) :
    x ∈ multiples N d := by
  obtain ⟨r,hr⟩ := hd
  subst x
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have hh : 0 < d^2 := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have he : r ≤ N / d^2 := (Nat.le_div_iff_mul_le hh).mpr (by rwa [mul_comm])
  exact mem_image.mpr ⟨r-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hp]⟩

end MarkedSquareTail
open MarkedSquareTail

theorem Conjectures.Goldbach.AlpogeProbeMarkedAbundantTail : (by
  classical
  exact
    ∀ N D : ℕ, 2 ≤ N → 2 ≤ D →
      ((Finset.Icc 1 (N-1)).filter fun x => ∃ d : ℕ, D ≤ d ∧ (d^2 ∣ x ∨ d^2 ∣ N-x)).card * (D-1) ≤ 2*N) := by
  classical
  intro N D hN hD
  let S := (Finset.range N).biUnion (fun k => multiples N (D+k))
  have hc : S.card ≤ N / (D-1) := by
    apply le_trans Finset.card_biUnion_le
    have hsum := tailSum N D N hD
    apply le_trans _ (le_trans (Nat.le_add_right _ _) hsum)
    exact Finset.sum_le_sum fun k _ =>
      Finset.card_image_le.trans (by rw [Finset.card_range])
  have hin (x : ℕ) (hx : 0 < x) (he : x ≤ N) (d : ℕ) (hd : D ≤ d) (h : d^2 ∣ x) : x ∈ S := by
    have hd2 := Nat.le_of_dvd hx h
    have hdd : d ≤ d^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right d (by omega)
    refine Finset.mem_biUnion.mpr ⟨d-D, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le hd]
    exact mem_multiples hx he h
  have hsub : ((Finset.Icc 1 (N-1)).filter fun x =>
        ∃ d : ℕ, D ≤ d ∧ (d^2 ∣ x ∨ d^2 ∣ N-x)) ⊆ S ∪ S.image (fun x => N-x) := by
    intro x hx
    obtain ⟨hI,d,hd,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
    rcases h with h | h
    · exact Finset.mem_union_left _ (hin x h1 (by omega) d hd h)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨N-x,hin (N-x) (by omega) (by omega) d hd h,by omega⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' := hcard.trans (Nat.add_le_add hc (Finset.card_image_le.trans hc))
  have hf := Nat.mul_le_mul_right (D-1) h'
  rw [add_mul] at hf
  rw [two_mul N]
  exact hf.trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
