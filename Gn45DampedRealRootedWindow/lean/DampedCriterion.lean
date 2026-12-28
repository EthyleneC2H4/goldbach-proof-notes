import Mathlib

/-!
A sufficient condition for all the zeros of a quadratically damped
polynomial to be real, negative and distinct, for the GN45 problem.
The signs are proved at a geometric sequence of negative arguments.
No prior root classification is used. OpenAI GPT-6 and Codex.
-/
namespace G018Damped
open Finset
noncomputable section
set_option maxHeartbeats 3000000
variable {d j i : ℕ} {u : ℝ} {a : ℕ → ℝ}

def T (i : ℕ) := i*(i-1)/2
def base (d : ℕ) (u : ℝ) (j i : ℕ) := (u^2)^(T d-T i)*((u^2)^j/u)^i
def poly (a : ℕ → ℝ) (d : ℕ) (k x : ℝ) := ∑ i ∈ range (d+1), a i*k^(T d-T i)*x^i
def test (u : ℝ) (j : ℕ) := -((u^2)^j/u)

lemma T_succ (i : ℕ) : T (i+1) = T i + i := by
  rw [T,T,Nat.add_sub_cancel]
  have he : (i+1)*i = i*(i-1)+2*i := by cases i <;> simp;ring
  rw [he,add_comm,Nat.add_div_of_dvd_right (dvd_mul_right 2 i)]
  omega

lemma T_mono : Monotone T := monotone_nat_of_le_succ (fun i => by rw [T_succ];omega)

lemma base_pos (hu : 0 < u) (d j i : ℕ) : 0 < base d u j i := by
  unfold base;positivity

lemma step (hu : 0 < u) (h : i < d) (j : ℕ) :
    base d u j i * (u^2)^j = base d u j (i+1)*u*(u^2)^i := by
  have he : T (i+1) ≤ T d := T_mono h
  have hv : T d - T i = T d - T (i+1) + i := by rw [T_succ] at he ⊢;omega
  unfold base
  rw [hv,pow_add,pow_succ _ i]
  field_simp

lemma prev_bound (hu : 4 ≤ u) (hj : j ≤ d) (hi : i < j) :
    u*base d u j i ≤ base d u j (i+1) := by
  have hp : 0 < u := by linarith
  have he := step hp (hi.trans_le hj) j
  have hb := pow_le_pow_right₀ (show 1 ≤ u^2 by nlinarith) (show i+1 ≤ j from hi)
  apply le_of_mul_le_mul_right _ (show 0 < u*(u^2)^i by positivity)
  have ha := mul_le_mul_of_nonneg_left hb (base_pos hp d j i).le
  rw [pow_succ _ i] at ha
  linarith only [he,ha]

lemma next_bound (hu : 4 ≤ u) (hi : i ≤ d) (hj : j < i) :
    u*base d u j i ≤ base d u j (i-1) := by
  have hp : 0 < u := by linarith
  have he := step hp (show i-1 < d by omega) j
  rw [Nat.sub_add_cancel (by omega)] at he
  have hb := pow_le_pow_right₀ (show 1 ≤ u^2 by nlinarith) (show j ≤ i-1 by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (u^2)^j by positivity)
  have ha := mul_le_mul_of_nonneg_left hb (mul_pos (base_pos hp d j i) hp).le
  linarith only [he,ha]

lemma tails (hu : 4 ≤ u) (hj : j ≤ d) :
    u * (∑ i ∈ (range (d+1)).erase j, base d u j i) ≤ 4 * base d u j j := by
  let S := (range (d+1)).erase j
  let b := base d u j
  have hp : 0 < u := by linarith
  have hb (i : ℕ) : 0 ≤ b i := (base_pos hp d j i).le
  have h₁ : ∑ i ∈ S.filter (fun i => i<j), u*b i ≤ ∑ i ∈ range (d+1), b i := by
    apply sum_le_sum_of_injOn (fun i => i+1)
    · intro a ha c hc he;dsimp at he;omega
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hh := (mem_filter.mp hi).2
      rw [mem_range];omega
    · intro i hi;exact prev_bound hu hj (mem_filter.mp hi).2
    exact fun i _ _ => hb i
  have hi {i : ℕ} (h : i ∈ S.filter (fun i => ¬i<j)) : j < i ∧ i ≤ d := by
    simp only [S,mem_filter,mem_erase,mem_range] at h
    omega
  have h₂ : ∑ i ∈ S.filter (fun i => ¬i<j), u*b i ≤ ∑ i ∈ range (d+1), b i := by
    apply sum_le_sum_of_injOn (fun i => i-1)
    · intro x hx y hy he
      have := hi hx
      have := hi hy
      dsimp at he;omega
    · intro y hy
      obtain ⟨i,hq,rfl⟩ := mem_image.mp hy
      have := hi hq
      rw [mem_range];omega
    · intro i h;exact next_bound hu (hi h).2 (hi h).1
    exact fun i _ _ => hb i
  have h₃ := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not,← mul_sum,← add_sum_erase _ b (mem_range.mpr
    (show j < d+1 by omega))] at h₃
  have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ ∑ i ∈ S, b i from sum_nonneg (fun i _ => hb i))
  change u * ∑ i ∈ S,b i ≤ 4 * b j
  change u * ∑ i ∈ S,b i ≤ b j + ∑ i ∈ S,b i + (b j + ∑ i ∈ S,b i) at h₃
  linarith only [hv,h₃]

def regular (d : ℕ) (u : ℝ) (a : ℕ → ℝ) :=
  4 ≤ u ∧ (∀ i ≤ d, 0 < a i) ∧ ∀ i ≤ d, ∀ j ≤ d, 5*a i ≤ u*a j

theorem sign (h : regular d u a) (hj : j ≤ d) :
    0 < (-1:ℝ)^j * poly a d (u^2) (test u j) := by
  have hp : 0 < u := by linarith only [h.1]
  let f (i : ℕ) := (-1:ℝ)^j * (a i*(u^2)^(T d-T i)*test u j^i)
  let s := (range (d+1)).erase j
  have hj' := mem_range.mpr (show j<d+1 by omega)
  have hterm (i : ℕ) : f i = (-1:ℝ)^j*(-1:ℝ)^i * a i * base d u j i := by
    dsimp only [f,test,base];rw [neg_eq_neg_one_mul ((u^2)^j/u),mul_pow];ring
  have hd : f j = a j * base d u j j := by
    rw [hterm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  have ht : 5*(∑ i ∈ s, |f i|) ≤ (u*a j)*∑ i ∈ s, base d u j i := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hl := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
    rw [hterm,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_pow,
      one_mul,one_mul,abs_of_pos (h.2.1 i hl),abs_of_pos (base_pos hp d j i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.2.2 i hl j hj) (base_pos hp d j i).le
  have hu : 0 < a j*base d u j j := mul_pos (h.2.1 j hj) (base_pos hp d j j)
  have hs := mul_le_mul_of_nonneg_left (tails h.1 hj) (h.2.1 j hj).le
  have ha := neg_le_abs (∑ i ∈ s, f i)
  have hb := abs_sum_le_sum_abs f s
  rw [poly,mul_sum]
  change 0 < ∑ i ∈ range (d+1), f i
  rw [← add_sum_erase _ f hj',hd]
  unfold s at *
  linarith only [ht,hu,hs,ha,hb]

lemma descending (hu : 4 ≤ u) : StrictAnti (test u) := by
  intro i j h
  have hp : 0 < u := by linarith
  unfold test
  exact neg_lt_neg ((div_lt_div_iff_of_pos_right hp).mpr
    (pow_lt_pow_right₀ (show 1 < u^2 by nlinarith) h))

lemma exists_between (h : regular d u a) (hj : j < d) :
    ∃ y ∈ Set.Ioo (test u (j+1)) (test u j), poly a d (u^2) y = 0 := by
  have hf : Continuous (poly a d (u^2)) := by unfold poly;fun_prop
  have hu := (descending h.1 (show j < j+1 by omega)).le
  have h₁ := sign h hj.le
  have h₂ := sign h (show j+1 ≤ d from hj)
  rw [pow_succ] at h₂
  rcases Nat.even_or_odd j with he|he
  · rw [he.neg_one_pow] at h₁ h₂
    exact intermediate_value_Ioo hu hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by linarith,by linarith⟩)
  · rw [he.neg_one_pow] at h₁ h₂
    exact intermediate_value_Ioo' hu hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by linarith,by linarith⟩)

theorem roots (h : regular d u a) :
    0 < poly a d (u^2) 1 ∧
    ∃ z : Fin d → ℝ, Function.Injective z ∧ ∀ i, z i < 0 ∧ poly a d (u^2) (z i) = 0 := by
  have hp : 0 < u := by linarith only [h.1]
  have hh (i : Fin d) := exists_between h i.isLt
  choose z hz hz' using hh
  refine ⟨?_,z,?_,?_⟩
  · apply sum_pos
    · intro i hi
      have := h.2.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
      positivity
    exact ⟨0,mem_range.mpr (by omega)⟩
  · have hs : StrictAnti z := by
      intro i j he
      have h₁ := (hz j).2
      have h₂ := (hz i).1
      have ho := (descending h.1).antitone (show i.val+1 ≤ j.val from he)
      exact h₁.trans_le ho |>.trans h₂
    exact hs.injective
  · intro i
    have hz₀ : test u i < 0 := by unfold test;exact neg_neg_of_pos (by positivity)
    exact ⟨(hz i).2.trans hz₀,hz' i⟩
end
end G018Damped
#print axioms G018Damped.tails
#print axioms G018Damped.sign
#print axioms G018Damped.exists_between
#print axioms G018Damped.roots
