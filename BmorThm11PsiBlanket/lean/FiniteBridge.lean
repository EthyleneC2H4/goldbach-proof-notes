import CombinedEstimate

/-!
Turn exact lower and upper bounds for each integer segment into
statements on all real points. Numerical inputs are explicit arguments.
OpenAI GPT-6 and Codex.
-/
namespace G018Ratio
open Finset G018AP G018Strong G018Uniform
noncomputable section
theorem wheel_projection {q D i j : ℕ} (hd : q / q.gcd 30 ∣ D)
    (hij : i % D = j % D) (r : ℕ) :
    (30*i+r) % q = (30*j+r) % q := by
  have hk : q ∣ 30*D := by
    have hh := mul_dvd_mul (Nat.gcd_dvd_right q 30) hd
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left q 30)] at hh
  have hz : 30*i ≡ 30*j [MOD 30*D] := by
    rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,hij]
  exact (hz.of_dvd hk).add_right r

theorem wheel_residues {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    p % 30 ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ) := by
  have hc : p.Coprime 30 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have ht := Nat.le_of_dvd (by decide : 0 < 30) hd
    interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp | exact (by decide : ¬ _ ∣ 30) hd
  have h' : (p % 30).Coprime 30 := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec 30 p];exact hc.symm.gcd_eq_one
  have all : ∀ i : Fin 30, i.val.Coprime 30 →
      i.val ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ) := by decide
  exact all ⟨p % 30,Nat.mod_lt _ (by decide)⟩ h'

lemma four_bit_sums {ι : Type*} (s : Finset ι) (hs : s.card ≤ 15)
    (f g : ι → ℕ) (hf : ∀ i ∈ s, f i ≤ 1) (hg : ∀ i ∈ s, g i ≤ 1) :
    let z := ∑ i ∈ s, (f i + 16*g i)
    z < 256 ∧ z % 16 = ∑ i ∈ s, f i ∧ z / 16 = ∑ i ∈ s, g i := by
  intro z
  have hf' : (∑ i ∈ s, f i) ≤ 15 :=
    (sum_le_sum hf).trans (by simpa using hs)
  have hg' : (∑ i ∈ s, g i) ≤ 15 :=
    (sum_le_sum hg).trans (by simpa using hs)
  have he : z = (∑ i ∈ s, f i) + 16*(∑ i ∈ s, g i) := by
    simp only [z,sum_add_distrib,Finset.mul_sum]
  omega

def Covered (q a A U : ℕ) : Prop := ∀ x : ℝ, (A:ℝ) ≤ x → x ≤ U →
  |mass q a ⌊x⌋₊ - x/q.totient| ≤ 0.677*(x/(840*Real.log x))

-- The code checks exactly these three integer inequalities, before scaling.
structure Test (q S A B lo hi L D : ℕ) : Prop where
  upper : q.totient*hi ≤ D + S*A
  lower : S*B ≤ D + q.totient*lo
  strict : D*840*L*1000 ≤ 677*A*q.totient*S*S

lemma window {q a S A B lo hi L D : ℕ}
    (hq : 0 < q) (hs : 0 < S) (ha : 1 < A)
    (hl : (lo:ℝ) ≤ S*mass q a A) (hu : (S:ℝ)*mass q a B ≤ hi)
    (hlog : (S:ℝ)*Real.log B ≤ L) (ht : Test q S A B lo hi L D) :
    Covered q a A B := by
  intro x h1 h2
  have hx : 1 < x := lt_of_lt_of_le (by exact_mod_cast ha) h1
  have hxpos : 0 < x := by linarith
  have hp : 0 < (S:ℝ) := by exact_mod_cast hs
  have hm : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hxlog := Real.log_pos hx
  have hge : A ≤ ⌊x⌋₊ := Nat.le_floor h1
  have hle : ⌊x⌋₊ ≤ B := by exact_mod_cast (Nat.floor_le hxpos.le).trans h2
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (mass_mono q a hge) hp.le)
  have hu' := (mul_le_mul_of_nonneg_left (mass_mono q a hle) hp.le).trans hu
  have hh : (q.totient:ℝ)*hi ≤ D + (S:ℝ)*A := by exact_mod_cast ht.upper
  have hh' : (S:ℝ)*B ≤ D + (q.totient:ℝ)*lo := by exact_mod_cast ht.lower
  have hbound : |mass q a ⌊x⌋₊ - x/q.totient| ≤ (D:ℝ)/(S*q.totient) := by
    rw [abs_le]
    have hmul : x/(q.totient:ℝ)*(S*q.totient) = x*S := by field_simp
    constructor
    · rw [← neg_div,div_le_iff₀ (by positivity),sub_mul,hmul]
      linarith only [mul_le_mul_of_nonneg_left hl' hm.le,mul_le_mul_of_nonneg_left h2 hp.le,hh']
    · rw [le_div_iff₀ (by positivity),sub_mul,hmul]
      linarith only [mul_le_mul_of_nonneg_left hu' hm.le,mul_le_mul_of_nonneg_left h1 hp.le,hh]

  apply le_trans hbound
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh'' : (D:ℝ)*840*L*1000 ≤ 677*(A:ℝ)*q.totient*S*S := by exact_mod_cast ht.strict
  have hm' : (S:ℝ)*Real.log x ≤ L :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hxpos h2) hp.le).trans hlog
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh'',mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ D*840 by positivity),
    mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (q.totient:ℝ)*S*S by positivity)]
-- A segment transports the lower and upper integer bounds for the mass.
structure Encloses (q a S n lo hi : ℕ) : Prop where
  low : (lo:ℝ) ≤ S*mass q a n
  high : (S:ℝ)*mass q a n ≤ hi

theorem transport {q a S A B lo hi w v e f : ℕ}
    (hA : 0 < A) (hab : A ≤ B) (hp : Encloses q a S A lo hi)
    (hw : (w:ℝ) ≤ S*Real.log A) (hv : (S:ℝ)*Real.log B ≤ v)
    (he : (e:ℝ) ≤ S*extra q a A B) (hf : (S:ℝ)*extra q a A B ≤ f) :
    let k := (ordinary q a A B).card
    Encloses q a S B (lo+k*w+e) (hi+k*v+f) := by
  intro k
  classical
  have h0 : ∀ p ∈ ordinary q a A B, (w:ℝ) ≤ S*Real.log p ∧ (S:ℝ)*Real.log p ≤ v := by
    intro p hs
    have ht : p ∈ Ioc A B := (mem_filter.mp (mem_filter.mp hs).1).1
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
    have hp' : 0 < p := by omega
    exact ⟨hw.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast h₁.le)) (Nat.cast_nonneg _)),
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast h₂))
        (Nat.cast_nonneg _)).trans hv⟩
  have h1 := sum_le_sum (s := ordinary q a A B) (fun p hp => (h0 p hp).1)
  have h2 := sum_le_sum (s := ordinary q a A B) (fun p hp => (h0 p hp).2)
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum] at h1 h2
  constructor <;> dsimp only [k] <;> rw [weighted_step q a hab] <;> push_cast <;>
    linarith only [h1,h2,hp.low,hp.high,he,hf]

inductive Steps (q a S : ℕ) : ℕ → ℕ → Prop
  | one {A B lo hi L D : ℕ}
      (start : 1 < A)
      (low : (lo:ℝ) ≤ S*mass q a A) (high : (S:ℝ)*mass q a B ≤ hi)
      (lg : (S:ℝ)*Real.log B ≤ L) (check : Test q S A B lo hi L D) : Steps q a S A B
  | glue {A B C : ℕ} (left : Steps q a S A B) (right : Steps q a S B C) : Steps q a S A C

theorem steps_sound {q a S A B : ℕ} (hq : 0 < q) (hs : 0 < S)
    (h : Steps q a S A B) : Covered q a A B := by
  induction h with
  | one h l u g t => exact window hq hs h l u g t
  | @glue A B C _ _ h₁ h₂ =>
    intro x lo hi
    rcases le_total x (B:ℝ) with h|h
    · exact h₁ x lo h
    · exact h₂ x h hi

def FiniteBounds : Prop :=
  ∀ q ∈ Finset.Icc 106 10000, ∀ a ∈ (Finset.range q).filter (fun r => r.Coprime q),
    Steps q a (2^20) (10^9) (17*10^11)


def AllBounds : Prop :=
  Blocks 1300000000 1.22 ∧ Blocks (10^13) (1322875/1000000) ∧ FiniteBounds

lemma residue {a q : ℕ} (ha : a.Coprime q) (hq : 0 < q) :
    a%q ∈ (range q).filter (fun r => r.Coprime q) :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)⟩

theorem finite_data (h : AllBounds) : G018Strong.FiniteInputs := by
  constructor
  · intro q a x hq hu ha hl hr
    have hv := h.1 q (mem_Icc.mpr ⟨hq,hu⟩) _ (residue ha (by omega)) x
      (by norm_num;linarith) (by norm_num;linarith)
    rwa [representative] at hv
  · intro q a x hq hu ha hl hr
    have hv := h.2.1 q (mem_Icc.mpr ⟨hq,hu⟩) _ (residue ha (by omega)) x
      (by norm_num;linarith) (by norm_num;linarith)
    rw [representative] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  · intro q a x hq hu ha hl hr
    have hp : 0 < q := by omega
    have hv := steps_sound hp (by positivity)
      (h.2.2 q (mem_Icc.mpr ⟨hq,hu⟩) _ (residue ha hp)) x
      (by norm_num;linarith) (by norm_num;linarith)
    rwa [representative] at hv

theorem within_three (main : G018Tail65.Nonvanishing)
    (million : ReducedCheck (10^6) (Real.sqrt 7/2)) (h : AllBounds) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
    Strong ∧ ShortTarget ∧ Whole := by
  have hs := joined main (finite_data h)
  exact ⟨extended_sharp (by decide) million h.2.1,hs,implies_both hs⟩

end
end G018Ratio
#print axioms G018Ratio.within_three
#print axioms G018Ratio.steps_sound
#print axioms G018Ratio.finite_data
