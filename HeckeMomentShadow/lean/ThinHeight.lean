import Mathlib

/-!
An elementary polynomial bound for the exact finite-product coefficient
appearing in the Hecke problem. Uses the pentagonal number theorem for
formal power series and the convolution identity, both from Mathlib.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}

open PowerSeries Filter

def delta (n : ℕ) : ℤ := ((Polynomial.X : Polynomial ℤ) *
    (∏ j ∈ Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n

def node (p : ℕ) := (delta p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))

def baseSeries (n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ range n, ((1:PowerSeries ℤ) - PowerSeries.X ^ (j+1))

lemma stable (hn : j ≤ n) {s : Finset ℕ} (h : range n ⊆ s) :
    coeff j (∏ i ∈ s, ((1:PowerSeries ℤ) - PowerSeries.X ^ (i+1))) =
    coeff j (baseSeries n) := by
  have ht (V : Finset ℕ) (hv : ∀ i ∈ V, n ≤ i) :
      coeff j (baseSeries n * ∏ i ∈ V, ((1:PowerSeries ℤ) - PowerSeries.X ^ (i+1))) =
      coeff j (baseSeries n) := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert i V hi ih =>
      have hh : ¬ i+1 ≤ j := by have := hv i (mem_insert_self ..);omega
      rw [prod_insert hi,mul_comm _ (∏ i ∈ V, _),← mul_assoc,mul_sub,mul_one,
        map_sub,coeff_mul_X_pow']
      simp only [hh,↓reduceIte,sub_zero]
      exact ih (fun k hk => hv k (mem_insert_of_mem hk))
  rw [← prod_sdiff h,mul_comm]
  exact ht _ fun i hi => Nat.le_of_not_gt (fun he => (mem_sdiff.mp hi).2 (mem_range.mpr he))

lemma base_bound (hn : j ≤ n) : |coeff j (baseSeries n)| ≤ 1 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ j)
  rw [← stable hn (show range n ⊆ s ∪ range n from subset_union_right),
    hs _ (show s ⊆ s ∪ range n from subset_union_left)]
  by_cases hj : j ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := hj
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or (Int.negOnePow k) with h|h <;> simp [h]
  rw [coeff_pentagonalSeries_eq_zero ℤ hj];norm_num

lemma base_power_bound (hn : j < n) (k : ℕ) :
    |coeff j ((baseSeries n)^k)| ≤ (n:ℤ)^k := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,coeff_one,pow_zero]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ,coeff_mul,pow_succ]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _x ∈ Finset.HasAntidiagonal.antidiagonal j, (n:ℤ)^k)
    · apply sum_le_sum
      intro a ha
      obtain ⟨u,v⟩ := a
      have he : u+v=j := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul (ih (j:=u) (by omega)) (base_bound (j:=v) (n:=n) (by omega))
          (abs_nonneg _) (by positivity)
    rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)

lemma as_product (n : ℕ) :
    Polynomial.coeToPowerSeries.ringHom
      (∏ j ∈ Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24) = (baseSeries n)^24 := by
  rw [map_prod,baseSeries,← prod_pow]
  symm
  refine prod_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi;have := mem_range.mp hi;exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj;have := mem_Icc.mp hj;exact mem_range.mpr (by omega)
  · intro i hi;omega
  · intro j hj;have := mem_Icc.mp hj;omega
  intro i hi
  simp only [map_pow,map_sub,map_one,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

lemma delta_bound (hn : 0 < n) : |delta n| ≤ (n:ℤ)^24 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [delta,Polynomial.coeff_X_mul,← Polynomial.coeff_coe]
  have he := as_product (k+1)
  rw [Polynomial.coeToPowerSeries.ringHom_apply] at he
  rw [he]
  exact base_power_bound (by omega) _

lemma node_bound (hn : 0 < p) : |node p| ≤ (p:ℝ)^24 := by
  have hv : (1:ℝ) ≤ p := by exact_mod_cast hn
  have hh := Real.one_le_rpow hv (show (0:ℝ) ≤ 11/2 by norm_num)
  rw [node,abs_div,abs_of_pos (show (0:ℝ) < 2*(p:ℝ)^(11/2:ℝ) by linarith)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans (by exact_mod_cast delta_bound hn)

lemma node_square {p : ℕ} (hp : 0 < p) :
    4*(p:ℝ)^11 * (node p)^2 = (delta p : ℝ)^2 := by
  have h : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show (11/2:ℝ) * ((2:ℕ):ℝ) = ((11:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [node,div_pow,mul_pow,h]
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  field_simp
  ring

lemma square_gap (hp : 0 < p) (hq : 0 < q) (hne : node p ^ 2 ≠ node q ^ 2) :
    1 ≤ 4*(p:ℝ)^11 * (q:ℝ)^11 * |node p + node q| * |node p-node q| := by
  let D : ℤ := (delta p)^2 * (q:ℤ)^11 - (delta q)^2 * (p:ℤ)^11
  have he : (D:ℝ) = (4*(p:ℝ)^11 * (q:ℝ)^11) * ((node p)^2 - (node q)^2) := by
    unfold D
    push_cast
    rw [← node_square hp,← node_square hq]
    ring
  have hv : D ≠ 0 := by
    have hh : (D:ℝ) ≠ 0 := by rw [he];exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
    exact fun h => hh (by rw [h,Int.cast_zero])
  have hh : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  rw [he,sq_sub_sq,abs_mul,abs_of_pos (by positivity),abs_mul,← mul_assoc] at hh
  exact hh

lemma opposite_gap (hp : 0 < p) (he : node p = -node q) (hne : node p ≠ node q) :
    1 ≤ 4*(p:ℝ)^11 * |node p| * |node p-node q| := by
  have h₀ : delta p ≠ 0 := by
    intro h
    have ht : node p = 0 := by simp [node,h]
    exact hne (by linarith)
  have hu : (1:ℝ) ≤ |(delta p:ℝ)| := by exact_mod_cast Int.one_le_abs h₀
  have hl : 1 ≤ (delta p:ℝ)^2 := by nlinarith [sq_abs (delta p:ℝ)]
  calc
    _ ≤ 2*(delta p:ℝ)^2 := by linarith
    _ = _ := by
      rw [show node p-node q=2*node p by linarith,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        ← node_square hp]
      nlinarith only [congrArg (fun r : ℝ => 8*(p:ℝ)^11*r) (sq_abs (node p))]

lemma bounded_gap {Y : ℝ} (hY : 2 ≤ Y) (hp : 0 < p) (hq : 0 < q)
    (hu : (p:ℝ) ≤ Y) (hv : (q:ℝ) ≤ Y) :
    Y^49 * |node p-node q| ≤ Y^74 ∧
    (node p ≠ node q → 1 ≤ Y^49 * |node p-node q|) := by
  have hy : 1 ≤ Y := by linarith
  have hy' : 0 < Y := by linarith
  have hp' := (node_bound hp).trans (pow_le_pow_left₀ (by positivity) hu 24)
  have hq' := (node_bound hq).trans (pow_le_pow_left₀ (by positivity) hv 24)
  have hl := add_le_add hp' hq'
  constructor
  · calc
      _ ≤ Y^49 * (2*Y^24) := mul_le_mul_of_nonneg_left
        ((abs_sub ..).trans (by linarith)) (by positivity)
      _ ≤ Y^49 * (Y*Y^24) := by gcongr
      _ = _ := by ring
  intro hne
  rcases eq_or_ne ((node p)^2) ((node q)^2) with he|he
  · have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
    apply (opposite_gap hp he' hne).trans
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h₄ : 4 ≤ Y^2 := by nlinarith
    calc
      _ ≤ Y^2*Y^11*Y^24 := by gcongr
      _ = Y^37 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy (by decide)
  have h₈ : 8 ≤ Y^3 := by
    have hvv := pow_le_pow_left₀ (by norm_num) hY 3
    norm_num at hvv
    exact hvv
  apply (square_gap hp hq he).trans
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have ht : |node p + node q| ≤ 2*Y^24 := (abs_add_le ..).trans (by linarith)
  calc
    _ ≤ 4*Y^11*Y^11*(2*Y^24) := by gcongr
    _ = 8*(Y^46) := by ring
    _ ≤ Y^3*Y^46 := by gcongr
    _ = _ := by ring

#print axioms G018Thin.stable
#print axioms G018Thin.base_bound
#print axioms G018Thin.delta_bound
#print axioms G018Thin.node_bound
#print axioms G018Thin.square_gap
#print axioms G018Thin.bounded_gap

end
end G018Thin
