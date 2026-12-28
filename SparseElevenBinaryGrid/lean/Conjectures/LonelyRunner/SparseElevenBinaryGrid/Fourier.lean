import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof developed with OpenAI Codex, following lXiaoSel1's setup and hints.
-- The closed arc approximation is furnished by quietsmile's auxiliary proof.

-- The cubic Fourier loss is the sum of a two-sided decreasing majorant.
-- The first twenty positive frequencies use the exact fifth-angle identities.
noncomputable section
namespace SparseGrid
open Finset
open scoped BigOperators Classical ComplexConjugate

def cap (k : ℕ) : ℝ := |Real.sin (Real.pi*k/10)|

lemma first : cap 1 ≤ 3091/10000 ∧ cap 2 ≤ 5878/10000 ∧
    cap 3 ≤ 8091/10000 ∧ cap 4 ≤ 9511/10000 ∧ cap 5 ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have ht := Real.sqrt_nonneg (5:ℝ)
  have hlo : 223606/100000 < Real.sqrt 5 := by nlinarith only [hs,ht]
  have hhi : Real.sqrt 5 < 223607/100000 := by nlinarith only [hs,ht]
  have he := Real.cos_pi_div_five
  have he₁ := Real.cos_two_mul (Real.pi/10)
  rw [show 2*(Real.pi/10)=Real.pi/5 by ring] at he₁
  have hs₁ := Real.sin_sq_add_cos_sq (Real.pi/10)
  have hs₂ := Real.sin_sq_add_cos_sq (Real.pi/5)
  refine ⟨?_,?_,?_,?_,Real.abs_sin_le_one _⟩
  · unfold cap
    rw [Nat.cast_one,mul_one]
    nlinarith only [sq_abs (Real.sin (Real.pi/10)),hs₁,he₁,he,hlo]
  · unfold cap
    rw [show Real.pi*((2:ℕ):ℝ)/10 = Real.pi/5 by push_cast;ring]
    nlinarith only [sq_abs (Real.sin (Real.pi/5)),hs₂,he,hlo]
  · unfold cap
    rw [show Real.pi*((3:ℕ):ℝ)/10 = Real.pi/2-Real.pi/5 by push_cast;ring,
        Real.sin_pi_div_two_sub,he,abs_of_nonneg (by positivity)]
    linarith only [hhi]
  · unfold cap
    rw [show Real.pi*((4:ℕ):ℝ)/10 = Real.pi/2-Real.pi/10 by push_cast;ring,
        Real.sin_pi_div_two_sub]
    nlinarith only [sq_abs (Real.cos (Real.pi/10)),he₁,he,hhi]

lemma cap_ref (k j : ℕ) (h : k+j = 10) : cap k = cap j := by
  have h' : (k:ℝ) + j = 10 := by exact_mod_cast h
  unfold cap
  rw [show Real.pi*k/10 = Real.pi - Real.pi*j/10 by
    linarith only [congrArg (fun z : ℝ => Real.pi*z) h'], Real.sin_pi_sub]

lemma cap_rep (k : ℕ) : cap (k+10) = cap k := by
  unfold cap
  rw [show Real.pi*((k+10:ℕ):ℝ)/10 = Real.pi*k/10 + Real.pi by push_cast;ring,
    Real.sin_add_pi,abs_neg]

def tail (n : ℕ) : ℝ :=
  if n < 20 then
    (([337217,241962,160080,96805,53445,27641,14793,9812,8532,8401,8401,8329,
        7949,7171,6159,5203,4525,4177,4064,4050] : List ℕ)[n]?.getD 0 : ℝ) / 100000000
  else 81 / (5000 * (n:ℝ)^2)

set_option maxHeartbeats 1300000 in
lemma finite_cost (k : ℕ) (hk : k < 20) :
    (cap (k+1)/(Real.pi*(k+1:ℕ)))^3 ≤ tail k - tail (k+1) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := first
  have h0 : cap 0 ≤ 0 := by simp [cap]
  have h6 : cap 6 ≤ 9511/10000 := by rw [cap_ref 6 4 (by decide)]; exact h4
  have h7 : cap 7 ≤ 8091/10000 := by rw [cap_ref 7 3 (by decide)]; exact h3
  have h8 : cap 8 ≤ 5878/10000 := by rw [cap_ref 8 2 (by decide)]; exact h2
  have h9 : cap 9 ≤ 3091/10000 := by rw [cap_ref 9 1 (by decide)]; exact h1
  have haux {d : ℕ} (hd : 0 < d) {r u : ℝ} (h : cap d ≤ u)
      (h' : (u / ((31415 / 10000:ℝ)*d))^3 ≤ r) :
      (cap d/(Real.pi*d))^3 ≤ r := by
    have hp : 31415 / 10000 ≤ Real.pi := by linarith only [Real.pi_gt_d4]
    have hu : 0 ≤ u := le_trans (abs_nonneg _) h
    apply le_trans _ h'
    apply pow_le_pow_left₀ (by unfold cap;positivity)
    exact div_le_div₀ hu h (by positivity) (mul_le_mul_of_nonneg_right hp (by positivity))
  interval_cases k
  · exact haux (by decide) h1 (by norm_num [tail])
  · exact haux (by decide) h2 (by norm_num [tail])
  · exact haux (by decide) h3 (by norm_num [tail])
  · exact haux (by decide) h4 (by norm_num [tail])
  · exact haux (by decide) h5 (by norm_num [tail])
  · exact haux (by decide) h6 (by norm_num [tail])
  · exact haux (by decide) h7 (by norm_num [tail])
  · exact haux (by decide) h8 (by norm_num [tail])
  · exact haux (by decide) h9 (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 0).le.trans h0) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 1).le.trans h1) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 2).le.trans h2) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 3).le.trans h3) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 4).le.trans h4) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 5).le.trans h5) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 6).le.trans h6) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 7).le.trans h7) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 8).le.trans h8) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 9).le.trans h9) (by norm_num [tail])
  · exact haux (by decide) ((cap_rep 10).le.trans ((cap_rep 0).le.trans h0)) (by norm_num [tail])
lemma cost (k : ℕ) :
    (cap (k+1)/(Real.pi*(k+1:ℕ)))^3 ≤ tail k - tail (k+1) := by
  by_cases h : k < 20
  · exact finite_cost k h
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpi : 31415 / 10000 ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have hl : cap (k+1)/(Real.pi*(k+1:ℕ)) ≤ 1/((31415/10000:ℝ)*(k+1:ℕ)) :=
    div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by positivity)
      (mul_le_mul_of_nonneg_right hpi (by positivity))
  refine (pow_le_pow_left₀ (by unfold cap;positivity) hl 3).trans ?_
  rw [tail,tail,ite_eq_right h,ite_eq_right (by omega : ¬ k+1<20)]
  push_cast
  field_simp
  nlinarith [sq_nonneg (k:ℝ)]

def band (H : ℕ) := Finset.Icc (-(H:ℤ)) (H:ℤ)

def smallCoeff (c : ℤ → ℂ) : Prop :=
  c 0 = 1/10 ∧ ∀ k : ℤ, k ≠ 0 →
    ‖c k‖ ≤ |Real.sin (Real.pi*(k:ℝ)*(1/10))| / (Real.pi*k.natAbs)

lemma coeff_pos_neg {c : ℤ → ℂ} (hc : smallCoeff c) (k : ℕ)
    (j : ℤ) (hj : j.natAbs = k+1) : ‖c j‖^3 ≤ tail k - tail (k+1) := by
  apply le_trans _ (cost k)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (hc.2 j (by omega)).trans ?_
  rw [hj]
  unfold cap
  rcases Int.natAbs_eq_iff.mp hj with h|h
  · rw [h,Int.cast_natCast]
    ring_nf; exact le_rfl
  · rw [h,Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul,Real.sin_neg,abs_neg]
    ring_nf; exact le_rfl

lemma cube_limit {c : ℤ → ℂ} (hc : smallCoeff c) :
    ∑ j ∈ band 189, ‖c j‖^3 ≤ (31/4000:ℝ) := by
  have h (n : ℕ) : ∑ j ∈ band n, ‖c j‖^3 ≤ 1/1000 + 2*(tail 0 - tail n) := by
    induction n with
    | zero => norm_num [band,hc.1,norm_div]
    | succ k ih =>
      have he : band (k+1) = insert (-((k+1:ℕ):ℤ)) (insert ((k+1:ℕ):ℤ) (band k)) := by
        ext j
        simp only [band,mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp only [mem_insert,band,mem_Icc];omega),
        sum_insert (by simp only [band,mem_Icc];omega)]
      have h₁ := coeff_pos_neg hc k (k+1:ℕ) (by omega)
      have h₂ := coeff_pos_neg hc k (-((k+1:ℕ):ℤ)) (by omega)
      linarith only [ih,h₁,h₂]
  exact (h 189).trans (by norm_num [tail])

def Sandwich : Prop := (by
  classical
  exact
    (∀ (n K : ℕ), 1 ≤ K → K < n → ∀ (a : ℝ),
      let L : ℝ := (K : ℝ) / (n : ℝ)
      let I : ℝ → ℝ := fun x => if Int.fract (x - a) ≤ L then 1 else 0
      let P : (ℤ → ℂ) → ℝ → ℝ := fun c x =>
        (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re
      ∃ (v q : ℤ → ℂ),
        v 0 = (K : ℂ) / (n : ℂ) ∧ q 0 = 1 / (n : ℂ) ∧
        (∀ k : ℤ, v (-k) = star (v k) ∧ q (-k) = star (q k)) ∧
        (∀ k : ℤ, n ≤ k.natAbs → v k = 0 ∧ q k = 0) ∧
        (∀ k : ℤ, k ≠ 0 →
          ‖v k‖ ≤ |Real.sin (Real.pi * (k : ℝ) * L)| /
            (Real.pi * (k.natAbs : ℝ)) ∧ ‖q k‖ ≤ 1 / (n : ℝ)) ∧
        (∀ x : ℝ, 0 ≤ P v x ∧ P v x ≤ 1 ∧ |I x - P v x| ≤ P q x)) ∧
    (∀ (m : ℕ) (i : Fin m) (J : Finset (Fin m)) (I V Q : Fin m → ℝ),
      i ∉ J →
      (∀ j, (I j = 0 ∨ I j = 1) ∧ 0 ≤ V j ∧ V j ≤ 1 ∧ |I j - V j| ≤ Q j) →
      (∑ j ∈ J, (V i * V j - Q i * V j - Q j * V i)) -
        (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i * V j * V k) ≤
        (if I i = 1 ∧ (∃ j ∈ J, I j = 1) then 1 else 0)))

-- Adapted under Apache-2.0 from jq-qin, ThreeSupportRelationRanks.lean
-- (c5c3b6939ad0bc2eaae6f2fe94405e885ef5eb80), including its attribution
-- to qubyyang (b3ecfb09e). We work with arbitrary cyclic order here.
abbrev I := Fin 11
variable {p : ℕ} [NeZero p]
abbrev V (p : ℕ) := I → ZMod p

def arcBad (x : ℝ) : Prop :=
  Int.fract x ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ Int.fract x

def badInd (x : ℝ) : ℝ := if arcBad x then 1 else 0

theorem badInd_binary (x : ℝ) : badInd x = 0 ∨ badInd x = 1 := by
  by_cases hx : arcBad x <;> simp [badInd, hx]
def ePhase (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem mode_eq_phase {p : ℕ} [NeZero p] (w l : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k : ZMod p) * w * l) =
      ePhase ((k : ℝ) * (((l*w).val : ℝ)/(p : ℝ))) := by
  have hm : ((k : ZMod p) * w * l) = ((k * ((l*w).val : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ac_rfl
  rw [hm, ZMod.stdAddChar_coe, ePhase]
  congr 1
  push_cast
  ring

def poly (H : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ band H, c k * ePhase ((k : ℝ)*x)).re

lemma polyReal {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k)) (x : ℝ) :
    (poly H c x : ℂ) = ∑ k ∈ band H, c k * ePhase ((k : ℝ)*x) := by
  let f : ℤ → ℂ := fun k => c k * ePhase ((k : ℝ)*x)
  have hsymm : conj (∑ k ∈ band H, f k) = ∑ k ∈ band H, f k := by
    rw [map_sum]
    refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
    · simp [band]; omega
    · simp [band]; omega
    · simp
    · simp
    · intro k _
      simp only [f, hc, ePhase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.star_def, map_ofNat]
      push_cast
      congr 2; ring
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  change (((∑ k ∈ band H, f k).re : ℝ) : ℂ) = ∑ k ∈ band H, f k
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith

def Wave (H : ℕ) (v : ZMod p) (f : ZMod p → ℝ) (m : ℝ) : Prop :=
  ∃ c : ℤ → ℂ, c 0 = (m : ℂ) ∧ ∀ l, (f l : ℂ) =
    ∑ k ∈ band H, c k * ZMod.stdAddChar ((k : ZMod p)*v*l)

lemma wave_poly {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k))
    {m : ℝ} (hm : c 0 = (m : ℂ)) (v : ZMod p) (z : ℝ) :
    Wave H v (fun l => poly H c (z + ((l*v).val : ℝ)/(p : ℝ))) m := by
  refine ⟨fun k => c k * ePhase ((k : ℝ)*z), by simp [ePhase,hm], fun l => ?_⟩
  rw [polyReal hc]
  refine sum_congr rfl fun k _ => ?_
  rw [mode_eq_phase, mul_assoc]
  unfold ePhase
  rw [← Complex.exp_add]
  push_cast
  congr 2; ring

lemma char_total (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)


lemma freq_cancel {α : Type} (T : Finset α) (a₀ : α) (h₀ : a₀ ∈ T)
    (t : α → ZMod p) (c : α → ℂ) (hz : t a₀ = 0)
    (ht : ∀ a ∈ T, t a = 0 → a = a₀) :
    (∑ l : ZMod p, ∑ a ∈ T, c a * ZMod.stdAddChar (t a * l)) = c a₀ * p := by
  rw [sum_comm, sum_eq_single_of_mem a₀ h₀]
  · rw [← mul_sum, char_total, ite_eq_left hz]
  · intro a ha hne
    rw [← mul_sum, char_total, ite_eq_right (mt (ht a ha) hne), mul_zero]

lemma inBand {H : ℕ} {a : ℤ} (ha : a ∈ band H) : a.natAbs ≤ H := by
  have := mem_Icc.mp ha
  omega


def Sep (u v : ZMod p) := ∀ a b : ℤ, a.natAbs ≤ 378 → b.natAbs ≤ 378 →
  (a : ZMod p)*u + (b : ZMod p)*v = 0 → a=0 ∧ b=0

omit [NeZero p] in
lemma Sep.symm {u v : ZMod p} (h : Sep u v) : Sep v u :=
  fun a b ha hb he => (h b a hb ha ((add_comm ..).trans he)).symm

lemma pairAvg {H : ℕ} (hH : H = 189) {u : V p} {i j : I} (hs : Sep (u i) (u j))
    {f g : ZMod p → ℝ} {m n : ℝ}
    (hf : Wave H (u i) f m) (hg : Wave H (u j) g n) :
    ∑ l, f l * g l = m * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u i + (a.2 : ZMod p)*u j
  let w := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t w (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := hs a b ((inBand h₁).trans (by omega)) ((inBand h₂).trans (by omega)) he
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, show c 0 * d 0 = w (0,0) from rfl, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl

def X (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  z i + ((l*u i).val : ℝ)/(p : ℝ)

def B (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ := badInd (X u z i l)

lemma arcI (x : ℝ) :
    badInd x = if Int.fract (x - (-1/20)) ≤ 1/10 then 1 else 0 := by
  have h : Int.fract (x - (-1/20)) = Int.fract (Int.fract x + 1/20) := by
    rw [neg_div, sub_neg_eq_add, Int.fract_fract_add]
  rw [h]
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  by_cases hx : 19/20 ≤ Int.fract x
  · have he : Int.fract (Int.fract x + 1/20) = Int.fract x + 1/20 - 1 := by
      rw [Int.fract, show ⌊Int.fract x + 1/20⌋ = 1 by
        apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith, Int.cast_one]
    simp only [badInd, arcBad, he, hx, or_true, ↓reduceIte, show Int.fract x + 1/20 - 1 ≤ 1/10 by linarith]
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    have he : Int.fract x + 1/20 ≤ 1/10 ↔ Int.fract x ≤ 1/20 := by constructor <;> intro <;> linarith
    simp only [badInd,arcBad,hx,he,or_false]

def Strong (H : ℕ) (u : ZMod p) (f : ZMod p → ℝ) : Prop :=
  ∃ c : ℤ → ℂ, smallCoeff c ∧ ∀ l, (f l : ℂ) =
    ∑ k ∈ band H, c k * ZMod.stdAddChar ((k : ZMod p)*u*l)

lemma strong_poly {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k))
    (hu : smallCoeff c) (v : ZMod p) (z : ℝ) :
    Strong H v (fun l => poly H c (z + ((l*v).val : ℝ)/(p : ℝ))) := by
  refine ⟨fun k => c k * ePhase ((k : ℝ)*z), ⟨by simp [ePhase,hu.1],?_⟩,fun l => ?_⟩
  · intro k hk
    have he : ‖ePhase ((k:ℝ)*z)‖ = 1 := by
      unfold ePhase
      rw [show 2*(Real.pi:ℂ)*Complex.I*(((k:ℝ)*z:ℝ):ℂ) =
        ((2*Real.pi*(k*z):ℝ):ℂ)*Complex.I by push_cast;ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, he,mul_one]
    exact hu.2 k hk
  · rw [polyReal hc]
    refine sum_congr rfl fun k _ => ?_
    rw [mode_eq_phase, mul_assoc]
    unfold ePhase
    rw [← Complex.exp_add]
    push_cast
    congr 2; ring

lemma strong_wave {H : ℕ} {u : ZMod p} {f : ZMod p → ℝ} (hf : Strong H u f) :
    Wave H u f (1/10) := by
  obtain ⟨c,hc,he⟩ := hf
  exact ⟨c,by rw [hc.1];norm_num,he⟩

lemma patches (supplied : Sandwich) (u : V p) (z : I → ℝ) (H : ℕ) (hh : H = 189) :
    ∃ v q : I → ZMod p → ℝ,
      (∀ i, Strong H (u i) (v i)) ∧
      (∀ i, Wave H (u i) (q i) (1/190)) ∧
      ∀ l i, (B u z i l = 0 ∨ B u z i l = 1) ∧
        0 ≤ v i l ∧ v i l ≤ 1 ∧ |B u z i l - v i l| ≤ q i l := by
  obtain ⟨a,b,ha,hb,hc,_,hsize,h⟩ := supplied.1 (H+1) 19 (by decide) (by omega) (-1/20)
  have hn : ((19:ℕ):ℝ) / ((H+1:ℕ) : ℝ) = 1/10 := by rw [hh];norm_num
  refine ⟨fun i l => poly H a (X u z i l), fun i l => poly H b (X u z i l),
    fun i => strong_poly (fun k => (hc k).1) ?_ (u i) (z i),
    fun i => wave_poly (fun k => (hc k).2) ?_ (u i) (z i), fun l i => ?_⟩
  · refine ⟨by rw [ha,hh];norm_num, fun k hk => ?_⟩
    have hs := (hsize k hk).1
    rw [hn] at hs
    exact hs
  · rw [hb,hh];norm_num
  · refine ⟨badInd_binary _, ?_⟩
    have hs := h (X u z i l)
    dsimp only [B,poly,band,ePhase]
    rw [arcI]
    rw [hn, show 1 - ((H+1:ℕ) : ℤ) = -(H:ℤ) by omega,
      show ((H+1:ℕ) : ℤ) - 1 = (H:ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs

abbrev Tri := ℤ × ℤ × ℤ
def box (H : ℕ) := band H ×ˢ band H ×ˢ band H
def mode (u v w : ZMod p) (a : Tri) : ZMod p :=
  (a.1 : ZMod p)*u + (a.2.1 : ZMod p)*v + (a.2.2 : ZMod p)*w
def resonant (H : ℕ) (u v w : ZMod p) :=
  (box H).filter (fun a => mode u v w a = 0)

lemma diffBound {H : ℕ} (hH : H = 189) {a b : ℤ} (ha : a ∈ band H) (hb : b ∈ band H) :
    (a-b).natAbs ≤ 378 := by
  have := inBand ha
  have := inBand hb
  omega

-- Equality of any one frequency forces equality of the other two.
omit [NeZero p] in
lemma projections {H : ℕ} (hH : H = 189) {u v w : ZMod p}
    (huv : Sep u v) (huw : Sep u w) (hvw : Sep v w) :
    let R := resonant H u v w
    Set.InjOn (fun a : Tri => a.1) (↑R) ∧
      Set.InjOn (fun a : Tri => a.2.1) (↑R) ∧
      Set.InjOn (fun a : Tri => a.2.2) (↑R) := by
  intro R
  have h (a b : Tri) (ha : a ∈ R) (hb : b ∈ R) :
      (a.1 = b.1 ∨ a.2.1 = b.2.1 ∨ a.2.2 = b.2.2) → a = b := by
    obtain ⟨x,y,z⟩ := a
    obtain ⟨x',y',z'⟩ := b
    replace ha := mem_filter.mp ha
    replace hb := mem_filter.mp hb
    simp only [box,mem_product,mode] at ha hb
    obtain ⟨⟨h1,h2,h3⟩,he⟩ := ha
    obtain ⟨⟨h1',h2',h3'⟩,he'⟩ := hb
    intro h0
    rcases h0 with hx|hy|hz
    · have ht := hvw _ _ (diffBound hH h2 h2') (diffBound hH h3 h3') (by
        push_cast
        change x = x' at hx
        rw [hx] at he
        linear_combination he - he')
      simp only [Prod.mk.injEq] at *
      exact ⟨hx,sub_eq_zero.mp ht.1,sub_eq_zero.mp ht.2⟩
    · have ht := huw _ _ (diffBound hH h1 h1') (diffBound hH h3 h3') (by
        push_cast
        change y = y' at hy
        rw [hy] at he
        linear_combination he - he')
      exact Prod.ext (sub_eq_zero.mp ht.1) (Prod.ext hy (sub_eq_zero.mp ht.2))
    · have ht := huv _ _ (diffBound hH h1 h1') (diffBound hH h2 h2') (by
        push_cast
        change z = z' at hz
        rw [hz] at he
        linear_combination he - he')
      exact Prod.ext (sub_eq_zero.mp ht.1) (Prod.ext (sub_eq_zero.mp ht.2) hz)
  exact ⟨fun a ha b hb he => h a b ha hb (Or.inl he),
    fun a ha b hb he => h a b ha hb (Or.inr (Or.inl he)),
    fun a ha b hb he => h a b ha hb (Or.inr (Or.inr he))⟩

lemma on_axis {H : ℕ} (hH : H = 189) {R : Finset Tri} {c : ℤ → ℂ} (hc : smallCoeff c)
    (t : Tri → ℤ) (hi : Set.InjOn t ↑R) (ht : ∀ a ∈ R, t a ∈ band H) :
    ∑ a ∈ R, ‖c (t a)‖ ^ 3 ≤ 31/4000 := by
  have h : ∑ j ∈ band H, ‖c j‖ ^ 3 ≤ 31/4000 := hH.symm ▸ cube_limit hc
  apply le_trans _ h
  apply sum_le_sum_of_injOn (g := fun j => ‖c j‖ ^ 3) t hi (image_subset_iff.mpr ht) (fun _ _ => le_rfl)
  intros
  positivity

lemma cube_mean (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ≤ x^3 + y^3 + z^3 := by
  have h : 0 ≤ (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by positivity
  linarith only [h]

omit [NeZero p] in
lemma resonant_bound {H : ℕ} (hH : H = 189) {u v w : ZMod p}
    (huv : Sep u v) (huw : Sep u w) (hvw : Sep v w)
    {c d e : ℤ → ℂ} (hc : smallCoeff c) (hd : smallCoeff d) (he : smallCoeff e) :
    ‖∑ a ∈ resonant H u v w, c a.1 * d a.2.1 * e a.2.2‖ ≤ 31/4000 := by
  let R := resonant H u v w
  have hbox (a : Tri) (ha : a ∈ R) :
      a.1 ∈ band H ∧ a.2.1 ∈ band H ∧ a.2.2 ∈ band H := by
    have hb : a ∈ box H := (mem_filter.mp ha).1
    simpa only [box,mem_product] using hb
  obtain ⟨h₁,h₂,h₃⟩ := projections hH huv huw hvw
  have h₄ := on_axis hH hc _ h₁ (fun a ha => (hbox a ha).1)
  have h₅ := on_axis hH hd _ h₂ (fun a ha => (hbox a ha).2.1)
  have h₆ := on_axis hH he _ h₃ (fun a ha => (hbox a ha).2.2)
  refine (norm_sum_le _ _).trans ?_
  have h : 3 * ∑ a ∈ R, ‖c a.1 * d a.2.1 * e a.2.2‖ ≤
      ∑ a ∈ R, (‖c a.1‖^3 + ‖d a.2.1‖^3 + ‖e a.2.2‖^3) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [norm_mul,norm_mul]
    exact cube_mean _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [sum_add_distrib,sum_add_distrib] at h
  linarith only [h,h₄,h₅,h₆]

lemma tripleAvg {H : ℕ} (hH : H = 189) {u v w : ZMod p}
    (huv : Sep u v) (huw : Sep u w) (hvw : Sep v w)
    {f g t : ZMod p → ℝ} (hf : Strong H u f) (hg : Strong H v g) (ht : Strong H w t) :
    ∑ l, f l * g l * t l ≤ 31/4000 * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  obtain ⟨e,he,ht⟩ := ht
  let A := fun a : Tri => c a.1 * d a.2.1 * e a.2.2
  have h : ((∑ l, f l * g l * t l : ℝ) : ℂ) =
      (∑ a ∈ resonant H u v w, A a) * (p : ℂ) := by
    trans ∑ l : ZMod p, ∑ a ∈ box H, A a * ZMod.stdAddChar (mode u v w a * l)
    · push_cast
      refine sum_congr rfl fun l _ => ?_
      rw [hf,hg,ht,box,sum_product,sum_mul,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_product,mul_sum _ _ (c j * _),sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [A,mode,add_mul,AddChar.map_add_eq_mul]
      ac_rfl
    · rw [sum_comm,resonant,sum_filter,sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum,char_total]
      split_ifs <;> simp
  have h' := congrArg norm h
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_natCast] at h'
  exact (le_abs_self _).trans (h'.le.trans
    (mul_le_mul_of_nonneg_right (resonant_bound hH huv huw hvw hc hd he) (by positivity)))

def Wide (x : ℝ) := Int.fract x ≤ 50001/1000000 ∨ 949999/1000000 ≤ Int.fract x

def W (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  if Wide (X u z i l) then 1 else 0

def cover (u : V p) (z : I → ℝ) (A : Finset I) (l : ZMod p) : ℝ :=
  if ∃ j ∈ A, Wide (X u z j l) then 1 else 0

def overlap (u : V p) (z : I → ℝ) (i : I) (J : Finset I) (l : ZMod p) : ℝ :=
  if B u z i l = 1 ∧ (∃ j ∈ J, B u z j l = 1) then 1 else 0

def saved (u : V p) (z : I → ℝ) (A : Finset I) : ℝ :=
  (∑ i ∈ A, ∑ l, W u z i l) - ∑ l, cover u z A l

lemma insert_saved (u : V p) (z : I → ℝ) {A J : Finset I} {i : I}
    (hi : i ∉ A) (hJ : J ⊆ A) :
    saved u z A + (∑ l, overlap u z i J l) ≤ saved u z (insert i A) := by
  have hb (j : I) (l : ZMod p) (h : B u z j l = 1) : Wide (X u z j l) := by
    have h : arcBad (X u z j l) := by
      by_contra hn
      simp [B,badInd,hn] at h
    unfold Wide
    rcases h with h|h
    · left; linarith
    · right; linarith
  have h : (∑ l, cover u z (insert i A) l) + ∑ l, overlap u z i J l ≤
      (∑ l, W u z i l) + ∑ l, cover u z A l := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    simp only [cover,overlap,W,exists_mem_insert]
    by_cases he : B u z i l = 1 ∧ (∃ j ∈ J, B u z j l = 1)
    · obtain ⟨j,hj,hl⟩ := he.2
      have hg : ∃ j ∈ A, Wide (X u z j l) := ⟨j,hJ hj,hb j l hl⟩
      simp [he,hg,hb i l he.1]
    · rw [ite_eq_right he]
      by_cases hw : Wide (X u z i l) <;>
        by_cases ha : ∃ j ∈ A, Wide (X u z j l) <;> norm_num [hw,ha]
  unfold saved
  rw [sum_insert hi]
  linarith only [h]

def oneRate : ℝ := (1/10)*(1/10) - 2*((1/190)*(1/10))
def twoRate : ℝ := 2*oneRate - 31/4000

lemma rates (supplied : Sandwich) (u : V p) (z : I → ℝ) :
    (∀ i j, Sep (u i) (u j) → i ≠ j → oneRate * p ≤ ∑ l, overlap u z i {j} l) ∧
    ∀ i j k, Sep (u i) (u j) → Sep (u i) (u k) → Sep (u j) (u k) →
      i ≠ j → i ≠ k → j ≠ k → twoRate * p ≤ ∑ l, overlap u z i {j,k} l := by
  obtain ⟨H,hH⟩ : ∃ H : ℕ, H = 189 := ⟨189,rfl⟩
  obtain ⟨v,q,hv,hq,hc⟩ := patches supplied u z H hH
  let t := fun i j l => v i l * v j l - q i l * v j l - q j l * v i l
  have ht (i j : I) (hs : Sep (u i) (u j)) : ∑ l, t i j l = oneRate * p := by
    simp only [t,sum_sub_distrib]
    rw [pairAvg hH hs (strong_wave (hv i)) (strong_wave (hv j)),
      pairAvg hH hs (hq i) (strong_wave (hv j)),pairAvg hH hs.symm (hq j) (strong_wave (hv i))]
    unfold oneRate
    ring
  have aux (i : I) (J : Finset I) (hi : i ∉ J) (l : ZMod p) :=
    supplied.2 11 i J (fun j => B u z j l) (fun j => v j l) (fun j => q j l) hi (hc l)
  constructor
  · intro i j hs hn
    rw [← ht i j hs]
    refine sum_le_sum fun l _ => ?_
    simpa [overlap,t,sum_filter] using aux i {j} (by simp [hn]) l
  · intro i j k hij hik hjk h₁ h₂ h₃
    have ht' := tripleAvg hH hij hik hjk (hv i) (hv j) (hv k)
    have hp : (∑ l, (t i j l + t i k l - v i l * v j l * v k l)) ≤ ∑ l, overlap u z i {j,k} l := by
      refine sum_le_sum fun l _ => ?_
      have h := aux i {j,k} (by simp [h₁,h₂]) l
      unfold t
      rcases lt_or_gt_of_ne h₃ with hlt|hgt
      · simpa only [overlap,sum_filter,sum_insert (show j ∉ ({k} : Finset I) by simp [h₃]),
          sum_singleton,lt_irrefl,hlt,not_lt.mpr hlt.le,↓reduceIte,add_zero,zero_add] using h
      · rw [show v i l * v j l * v k l = v i l * v k l * v j l by ring]
        simpa only [overlap,sum_filter,sum_insert (show j ∉ ({k} : Finset I) by simp [h₃]),
          sum_singleton,lt_irrefl,hgt,not_lt.mpr hgt.le,↓reduceIte,add_zero,zero_add] using h
    rw [sum_sub_distrib,sum_add_distrib,ht i j hij,ht i k hik] at hp
    unfold twoRate
    linarith only [hp,ht']

lemma saving (supplied : Sandwich) (u : V p) (z : I → ℝ) (color : I → Fin 3)
    (hs : Function.Surjective color) (hd : ∀ i j, color i ≠ color j → Sep (u i) (u j)) :
    401/4000 * p ≤ saved u z univ := by
  obtain ⟨a,ha⟩ := hs 0
  obtain ⟨b,hb⟩ := hs 1
  obtain ⟨c,hc⟩ := hs 2
  have ab : color a ≠ color b := by rw [ha,hb]; decide
  have ac : color a ≠ color c := by rw [ha,hc]; decide
  have bc : color b ≠ color c := by rw [hb,hc]; decide
  have ne {i j : I} (h : color i ≠ color j) : i ≠ j := fun he => h (congrArg color he)
  let T : Finset I := {c,b,a}
  have nT : T.card = 3 := by simp [T,ne ab.symm,ne ac.symm,ne bc.symm]
  obtain ⟨h₁,h₂⟩ := rates supplied u z
  have ha' : saved u z {a} = 0 := by simp [saved,cover,W]
  have hT : (oneRate + twoRate) * p ≤ saved u z T := by
    have hab := insert_saved u z (A := {a}) (J := {a}) (i := b) (by simp [ne ab.symm]) (by rfl)
    have hbc := insert_saved u z (A := {b,a}) (J := {b,a}) (i := c)
      (by simp [ne ac.symm,ne bc.symm]) (by rfl)
    unfold T
    linarith only [ha',hab,hbc,h₁ b a (hd b a ab.symm) (ne ab.symm),
      h₂ c b a (hd c b bc.symm) (hd c a ac.symm) (hd b a ab.symm)
        (ne bc.symm) (ne ac.symm) (ne ab.symm)]
  have step (A : Finset I) (hA : T ⊆ A) (i : I) (hi : i ∉ A) :
      saved u z A + twoRate * p ≤ saved u z (insert i A) := by
    have aux (j k : I) (hj : j ∈ T) (hk : k ∈ T)
        (hx : color i ≠ color j) (hy : color i ≠ color k) (hz : color j ≠ color k) :
        saved u z A + twoRate * p ≤ saved u z (insert i A) := by
      have hsub : ({j,k} : Finset I) ⊆ A := by simp [insert_subset_iff,hA hj,hA hk]
      exact le_trans (add_le_add le_rfl
        (h₂ i j k (hd i j hx) (hd i k hy) (hd j k hz) (ne hx) (ne hy) (ne hz)))
        (insert_saved u z hi hsub)
    by_cases x : color i = color a
    · exact aux b c (by simp [T]) (by simp [T]) (x ▸ ab) (x ▸ ac) bc
    by_cases y : color i = color b
    · exact aux a c (by simp [T]) (by simp [T]) x (y ▸ bc) ac
    exact aux a b (by simp [T]) (by simp [T]) x y ab
  have many (S : Finset I) (hS : Disjoint S T) :
      (oneRate + ((S.card:ℝ)+1) * twoRate) * p ≤ saved u z (S ∪ T) := by
    induction S using Finset.induction_on with
    | empty => simpa using hT
    | @insert i S hi ih =>
      obtain ⟨hit,hs'⟩ := disjoint_insert_left.mp hS
      have h := step (S ∪ T) subset_union_right i (by simp [hi,hit])
      rw [insert_union,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [h,ih hs']
  have h := many (univ \ T) (by rw [Finset.disjoint_left]; exact fun _ h => (mem_sdiff.mp h).2)
  rw [sdiff_union_of_subset (subset_univ T),card_sdiff_of_subset (subset_univ T),
    nT,card_univ,Fintype.card_fin] at h
  norm_num [oneRate,twoRate] at h ⊢
  exact h

lemma wide_count (supplied : Sandwich) (u : V p) (z : I → ℝ) (color : I → Fin 3)
    (hs : Function.Surjective color) (hd : ∀ i j, color i ≠ color j → Sep (u i) (u j))
    (hw : ∀ i, ∑ l, W u z i l ≤ (10001 / 100000) * p) :
    (p:ℝ) < 10000 * ∑ l : ZMod p, (1 - cover u z univ l) := by
  have h := saving supplied u z color hs hd
  unfold saved at h
  have ht := sum_le_sum (s := univ) (fun i _ => hw i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  push_cast at *
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  linarith only [hp,h,ht]

end SparseGrid
end
