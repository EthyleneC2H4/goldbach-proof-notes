import Gn45LadderPrimeCount

/- The successful centers have an explicit lower bound at every scale.
We use Mathlib's elementary Chebyshev bound and the integral strip estimate.
The threshold and intended consequence are discussed in PR 15423. -/
namespace G018Count
open Finset
open scoped Classical
variable {X : ℕ}

lemma cleanup {t : ℕ} (h : 32 ≤ t) :
    175*(524289+96*(t+1)^2)*(t+1) ≤ 2^t := by
  induction t,h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    have h₂ : 32*t ≤ t^2 := by nlinarith
    have h₃ : 32*t^2 ≤ t^3 := by nlinarith [Nat.mul_le_mul_right (t^2) ht]
    nlinarith only [h₂,h₃,ht,ih]

lemma cost_core (hx : 2^32 ≤ X) :
    (524289+96*(width X:ℝ)^2)*Real.log X ≤ (X:ℝ)/250 := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hx
  have hp : 0 < X := lt_of_lt_of_le (by decide : 0 < 2^32) hx
  have hc := (cleanup hh).trans (Nat.pow_log_le_self 2 hp.ne')
  have hs : (175:ℝ)*(524289+96*(width X:ℝ)^2)*(width X:ℝ) ≤ X := by
    unfold width;exact_mod_cast hc
  have hu : Real.log X ≤ (width X:ℝ)*(7/10) := by
    have hl : (X:ℝ) ≤ 2^width X := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le
    have he := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_two_lt_d9]) (by positivity))
  linarith only [hs,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 524289+96*(width X:ℝ)^2)]

lemma width_cost (X : ℕ) :
    Nat.primeCounting (X/2-1) ≤
      8*(paid X).card + 524289 + 96*(width X)^2 := by
  let Y := 2*(X/2)
  have hY : Y ≤ X := Nat.mul_div_le X 2
  have hw : width Y ≤ width X := Nat.add_le_add_right (Nat.log_mono_right hY) 1
  have hi : paid Y ⊆ paid X := by
    intro i h
    obtain ⟨hh,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hh).trans_le hY),hc⟩
  have h : (range (X/2-1+1)).filter Nat.Prime ⊆ insert 2 (lefts Y) := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    rw [mem_range] at hr
    have ht := hp.two_le
    have hy : Y/2=X/2 := by unfold Y;omega
    simp only [mem_insert,lefts,mem_filter,mem_Ico]
    by_cases he : p=2
    · exact Or.inl he
    exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have ht := (card_le_card h).trans (card_insert_le 2 (lefts Y))
  have hp := global_count Y (even_two_mul _)
  have hr := card_le_card hi
  have hz := Nat.pow_le_pow_left hw 2
  refine ht.trans ?_
  omega

theorem success_lower (hx : 2^32 ≤ X) :
    (107:ℝ)*X/(2500*Real.log X) ≤ (paid X).card := by
  let y := X/2-1
  have hu : 4294967296 ≤ X := hx
  have hl : 4 ≤ y := by unfold y;omega
  have hx' : (4294967296:ℝ) ≤ X := by exact_mod_cast hu
  have hy : (X:ℝ) ≤ 2*y+3 := by exact_mod_cast (show X ≤ 2*y+3 by unfold y;omega)
  have hh : (1:ℝ) < y := by exact_mod_cast (show 1<y by omega)
  have hlx := Real.log_pos (by linarith : (1:ℝ) < X)
  have hly := Real.log_pos hh
  have hc : (Nat.primeCounting y : ℝ) ≤
      8*(paid X).card + 524289 + 96*(width X:ℝ)^2 := by exact_mod_cast width_cost X
  have hb := (div_le_iff₀ hly).mp (Chebyshev.pi_ge_of_four_le hl)
  have ha : (y:ℝ) ≤ X := by exact_mod_cast (show y≤X by unfold y;omega)
  have ht := hb.trans (mul_le_mul hc (Real.log_le_log (by linarith) ha) hly.le (by positivity))
  have hs := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ)<y by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith only [ht,hs,cost_core hx,hy,hx']

end G018Count
#print axioms G018Count.cost_core
#print axioms G018Count.width_cost
#print axioms G018Count.success_lower
