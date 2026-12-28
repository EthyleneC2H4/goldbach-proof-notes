import FiberProduct

/-!
A lower constant of 962/3125 suffices over the sharper local model.
The fee per exceptional modulus is at least n/50000.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

namespace Five
variable {F : Bool → ℕ → ℝ}

/-- The lower bound is one-sided. A signed approximant may be negative. -/
def floorTest (F : Bool → ℕ → ℝ) :=
  ∀ s p, 962/3125 * plain p + F s p ≤ color s p

def noise (F : Bool → ℕ → ℝ) (s : Bool) (n q k : ℕ) :=
  962/3125*(avg plain n q k - model q k) + avg (F s) n q k

lemma floor_avg (hf : floorTest F) (s : Bool) (n q k : ℕ) :
    962/3125 * model q k + noise F s n q k ≤ avg (color s) n q k := by
  have hs := sum_le_sum (s:=cell n q (k%q)) (fun p _ => hf s p)
  rw [sum_add_distrib,← mul_sum] at hs
  have ht := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (cell n q (k%q)).card)
  rw [add_div,mul_div_assoc] at ht
  change 962/3125 * avg plain n q k + avg (F s) n q k ≤ avg (color s) n q k at ht
  unfold noise
  linarith

lemma noise_norm (F : Bool → ℕ → ℝ) (s : Bool) (n : ℕ) (hq : 0 < q) :
    normSq n (noise F s n q) ≤ 2 * budget F n q := by
  have hu : centering n q + energy (F s) n q ≤ budget F n q := by
    unfold budget
    cases s <;> linarith [energy_nonneg (F true) n q,energy_nonneg (F false) n q]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  rw [← centered_sq n hq,← avg_sq (F s) n hq]
  unfold normSq
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have hh (a b : ℝ) : (962/3125*a+b)^2 ≤ 2*(a^2+b^2) := by
    nlinarith [sq_nonneg (962/3125*a-b),sq_nonneg a]
  exact hh _ _

lemma lower_product {X Y U V a b T : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 < T)
    (ha : 962/3125*U + a ≤ X) (hb : 962/3125*V + b ≤ Y) :
    (962/3125)^2 * (U*V) ≤ X*Y + T*(a^2+b^2) + 1/(4*T)*(U^2+V^2) := by
  have hl : (962/3125)^2 * (U*V) ≤ X*Y + U*|b| + V*|a| := by
    have h₁ := neg_le_abs a
    have h₂ := neg_le_abs b
    rcases le_total (962/3125*U) X with h|h
    · have h₀ := mul_le_mul_of_nonneg_right h hY
      have hh : 962/3125*V ≤ Y+|b| := by linarith
      have hi := mul_le_mul_of_nonneg_left hh hu
      linarith only [h₀,hi,mul_nonneg hv (abs_nonneg a),mul_nonneg hu (abs_nonneg b)]
    have hx : 962/3125*U ≤ X+|a| := by linarith
    have hy : 962/3125*V ≤ Y+|b| := by linarith
    have h₀ := mul_le_mul_of_nonneg_right hx hv
    have h₃ := mul_le_mul_of_nonneg_left hy hX
    have h₄ := mul_le_mul_of_nonneg_right h (abs_nonneg b)
    linarith only [h₀,h₃,h₄,mul_nonneg hv (abs_nonneg a),mul_nonneg hu (abs_nonneg b)]
  have hj (p q : ℝ) : q*|p| ≤ T*p^2 + 1/(4*T)*q^2 := by
    field_simp
    nlinarith [sq_nonneg (2*T*|p|-q),congrArg (fun r : ℝ => 4*T^2*r) (sq_abs p)]
  linarith only [hl,hj b U,hj a V]

theorem projected_floor (hf : floorTest F) (n : ℕ) (hq : 0 < q) (s t : Bool) (ht : 0 < b) :
    (962/3125)^2 * reflected n (model q) (model q) ≤ projected n q (color s) (color t) +
      4*b*budget F n q + 1/(2*b)*baseline n q := by
  let a := avg (color s) n q
  let a' := avg (color t) n q
  have he (k) : (962/3125)^2 * (model q k * model q (n-k)) ≤ a k*a' (n-k) +
      b*(noise F s n q k ^ 2 + noise F t n q (n-k)^2) +
      1/(4*b)*(model q k ^2 + model q (n-k)^2) :=
    lower_product (color_avg_nn ..) (color_avg_nn ..) (model_nn ..) (model_nn ..) ht
      (floor_avg hf ..) (floor_avg hf ..)
  have hg := sum_le_sum (s:=range (n+1)) (fun k _ => he k)
  simp only [sum_add_distrib,← mul_sum] at hg
  rw [flip_sq n (noise F t n q),flip_sq n (model q)] at hg
  refine hg.trans ?_
  change projected n q (color s) (color t) +
    b*(normSq n (noise F s n q)+normSq n (noise F t n q)) +
    1/(4*b)*(normSq n (model q)+normSq n (model q)) ≤ _
  rw [model_sq n hq]
  apply add_le_add
  · apply add_le_add le_rfl
    have hc := mul_le_mul_of_nonneg_left
      (add_le_add (noise_norm F s n hq) (noise_norm F t n hq)) ht.le
    linarith only [hc]
  field_simp
  exact le_of_eq (by ring)

theorem failure_fee (hf : floorTest F) (hu : fineFloor) (hn : 64 ≤ n)
    (he : Even n) (ht : 0 < b) (hh : q ∈ bad n) :
    (n:ℝ)/50000 ≤ 4*b*budget F n q + 1/(2*b)*baseline n q := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hh
  obtain ⟨hq,hv⟩ := ratio_small hn ha
  have hp := sharper_model hu he hq hv
  have hs : ∃ s t, projected n q (color s) (color t) ≤ (n:ℝ)/16 := by
    by_contra! hw
    exact hc (fun s t => ⟨hw s t,fun h => sign_residual h hq s t⟩)
  obtain ⟨s,t,hg⟩ := hs
  have hm := projected_floor hf n hq s t ht
  linarith only [hp,hm,hg,Nat.cast_nonneg (α:=ℝ) n]

theorem sum_fee (hf : floorTest F) (hu : fineFloor) (hn : 64 ≤ n)
    (he : Even n) (ht : 0 < b) :
    ((bad n).card:ℝ)*(n/50000:ℝ) ≤
      4*b*(∑ q ∈ Ioc (block n) (2*block n),budget F n q) + 1/(2*b)*(16*n*block n) := by
  have hx := sum_le_sum (s:=bad n) (fun q hq => failure_fee hf hu hn he ht hq)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hx
  have hs : bad n ⊆ Ioc (block n) (2*block n) := filter_subset ..
  refine hx.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => budget_nonneg ..)
  apply le_trans _ (baseline_average (by omega : 4 ≤ n))
  exact sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem small_fee (hf : floorTest F) (hu : fineFloor) (hn : 64 ≤ n)
    (he : Even n) (hl : 0 < Real.log n)
    (hg : ∑ q ∈ Ioc (block n) (2*block n), budget F n q ≤ C*n*block n/Real.log n^4) :
    ((bad n).card:ℝ)*Real.log n^2 ≤ (200000*C+400000)*(block n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb := pow_pos hl 2
  have hc := (sum_fee hf hu hn he hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 4*Real.log n^2)) le_rfl)
  apply le_of_mul_le_mul_right _ hp
  have ht := mul_le_mul_of_nonneg_right hc hb.le
  have h₁ : (4*Real.log n ^ 2*(C*n*block n/Real.log n^4) +
      1/(2*Real.log n^2)*(16*n*block n))*Real.log n^2 =
      4*C*n*block n+8*n*block n := by field_simp;ring
  rw [h₁] at ht
  linarith only [ht]
theorem transfer_minorants (hu : fineFloor) (hs : unsignedRate)
    (hf : floorTest F) (ht : ∀ s, tame (F s)) : residualRate := by
  obtain ⟨K,hK,N,hN⟩ := hs
  obtain ⟨C,hC,T,hT⟩ := (ht true).rate
  obtain ⟨D,hD,U,hU⟩ := (ht false).rate
  obtain ⟨Y,hY⟩ := log_after 1
  refine ⟨200000*(K+C+D)+400000,by positivity,max 64 (max N (max T (max U Y))),?_⟩
  intro n hn he
  have hl := hY n (by omega)
  have hx : ∑ q ∈ Ioc (block n) (2*block n), centering n q ≤
      K*n*block n / Real.log n ^ 4 := by
    refine (hN n (by omega)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ hl.le (by decide))
  refine small_fee hf hu (by omega) he (by linarith) ?_
  unfold budget
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add hx (hT n (by omega))) (hU n (by omega))).trans (le_of_eq (by ring))

#print axioms floor_avg
#print axioms lower_product
#print axioms projected_floor
#print axioms failure_fee
#print axioms small_fee
#print axioms transfer_minorants
end Five

end
end G018Fiber
