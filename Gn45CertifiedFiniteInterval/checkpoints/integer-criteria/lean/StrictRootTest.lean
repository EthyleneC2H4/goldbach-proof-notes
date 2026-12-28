import Mathlib

/-!
A direct polynomial proof of the strict coefficient test for real roots.
See D. C. Kurtz, A Sufficient Condition for All the Roots of a Polynomial
To Be Real, Amer. Math. Monthly 99 (1992), 259–263,
https://doi.org/10.1080/00029890.1992.11995845 .
We use alternating sums on both sides of a chosen index. The induction
and the Lean formalization were developed with OpenAI GPT-6 and Codex.
-/
namespace G018Kurtz
open Finset
noncomputable section
set_option maxHeartbeats 2400000
variable {c b : ℕ → ℝ} {d i j : ℕ}

def alt (c : ℕ → ℝ) (i m : ℕ) := ∑ r ∈ range m, (-1:ℝ)^r*c (i+r)

lemma right_alt {m : ℕ} (hn : ∀ j < m, 0 ≤ c (i+j))
    (hd : ∀ j, j+1 < m → c (i+(j+1)) ≤ c (i+j)) :
    0 ≤ alt c i m ∧ (0 < m → alt c i m ≤ c i) := by
  induction m generalizing i with
  | zero => simp [alt]
  | succ m ih =>
    have he : alt c i (m+1) = c i - alt c (i+1) m := by
      rw [alt,sum_range_succ',alt,sub_eq_add_neg,← sum_neg_distrib]
      simp only [pow_succ,one_mul,pow_zero,Nat.add_zero,mul_neg,neg_mul,mul_one]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show i+(j+1)=i+1+j by omega]
    have h₁ : 0 ≤ c i := by simpa using hn 0 (by omega)
    have ht := ih (i:=i+1)
      (fun j hj => by rw [show i+1+j=i+(j+1) by omega];exact hn _ (by omega))
      (fun j hj => by rw [show i+1+(j+1)=i+((j+1)+1) by omega,
        show i+1+j=i+(j+1) by omega];exact hd _ (by omega))
    rw [he]
    refine ⟨sub_nonneg.mpr ?_,fun _ => sub_le_self _ ht.1⟩
    rcases Nat.eq_zero_or_pos m with hz|hz
    · simp [hz,alt,h₁]
    · exact (ht.2 hz).trans (by simpa using hd 0 (by omega))

def left (c : ℕ → ℝ) (j : ℕ) := (-1:ℝ)^j * ∑ i ∈ range (j+1), (-1:ℝ)^i*c i

lemma left_alt (hn : ∀ i ≤ j, 0 < c i)
    (hh : ∀ i < j, 2*c i ≤ c (i+1)) : c j/2 ≤ left c j ∧ left c j ≤ c j := by
  induction j with
  | zero =>
    have hh := hn 0 le_rfl
    simp [left];linarith
  | succ j ih =>
    have ht := ih (fun _ hi => hn _ (by omega)) (fun _ hi => hh _ (by omega))
    have he : left c (j+1) = c (j+1)-left c j := by
      rw [left,sum_range_succ,left,mul_add,← mul_assoc ((-1:ℝ)^(j+1)),← mul_pow]
      simp only [neg_one_mul,neg_neg,one_pow,one_mul,pow_succ]
      ring
    rw [he]
    constructor <;> linarith only [ht.1,ht.2,hh j (by omega),hn j (by omega)]

theorem middle (hj : j ≤ d) (hn : ∀ i ≤ d, 0 < c i)
    (hl : ∀ i < j, 2*c i ≤ c (i+1)) (hr : ∀ i, j ≤ i → i < d → 2*c (i+1) < c i) :
    0 < (-1:ℝ)^j * ∑ i ∈ range (d+1), (-1:ℝ)^i * c i := by
  have he : (-1:ℝ)^j * (∑ i ∈ range (d+1), (-1:ℝ)^i * c i) =
      left c j - alt c (j+1) (d-j) := by
    rw [show d+1=j+1+(d-j) by omega,sum_range_add,mul_add,left,alt,
      sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add,pow_succ]
    have hq : ((-1:ℝ)^j)*(-1)^j=1 := by rw [← mul_pow];simp
    linear_combination -( (-1:ℝ)^i*c (j+1+i)) * hq
  have ht := (left_alt (j:=j) (fun i h => hn _ (h.trans hj)) hl).1
  rw [he]
  apply sub_pos.mpr
  rcases hj.eq_or_lt with he|he
  · rw [he,Nat.sub_self]
    simp only [alt,range_zero,sum_empty]
    subst d
    linarith only [ht,hn j le_rfl]
  have hu := right_alt (c:=c) (i:=j+1) (m:=d-j)
    (fun i hi => (hn _ (by omega)).le)
    (fun i hi => by
      have hv := hr (j+1+i) (by omega) (by omega)
      rw [← add_assoc]
      linarith only [hv,hn (j+1+i+1) (by omega)])
  linarith only [ht,hu.2 (by omega),hr j le_rfl he]

def shape (b : ℕ → ℝ) (d : ℕ) :=
  (∀ i ≤ d, 0 < b i) ∧ ∀ i, i+2 ≤ d → 4*b i*b (i+2) < b (i+1)^2

def point (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 2*b i/b (i+1)

def val (b : ℕ → ℝ) (d : ℕ) (x : ℝ) := ∑ i ∈ range (d+1), b i*x^i

lemma point_nonneg (h : shape b d) (hi : i ≤ d) : 0 ≤ point b i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    rw [point]
    exact div_nonneg (mul_nonneg (by norm_num) (h.1 i (by omega)).le) (h.1 _ hi).le

lemma point_move (h : shape b d) (hi : i < d) : 4*point b i < point b (i+1) := by
  cases i with
  | zero =>
    rw [point,point, mul_zero]
    exact div_pos (mul_pos (by norm_num) (h.1 _ (by omega))) (h.1 _ (by omega))
  | succ i =>
    rw [point,point,← mul_div_assoc,div_lt_div_iff₀
      (h.1 _ (by omega)) (h.1 _ (by omega))]
    linarith only [h.2 i (by omega)]

lemma point_rise (h : shape b d) (hi : i < d) : point b i < point b (i+1) := by
  linarith only [point_move h hi,point_nonneg h hi.le]

lemma point_le (h : shape b d) (h₁ : i ≤ j) (h₂ : j ≤ d) : point b i ≤ point b j := by
  induction j,h₁ using Nat.le_induction with
  | base => rfl
  | succ j h₀ ih => exact (ih (by omega)).trans (point_rise h h₂).le

lemma positive (h : shape b d) (hj : j ≤ d) :
    0 < (-1:ℝ)^j * val b d (-point b j) := by
  by_cases h₀ : j = 0
  · subst j
    have hv : val b d (-(point b 0)) = b 0 := by
      rw [val,point,neg_zero,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp
      · intro i _ hi;simp [zero_pow hi]
    rw [hv,pow_zero,one_mul];exact h.1 _ (by omega)
  let x := point b j
  have hx : 0 < x := (show (0:ℝ) < point b 1 from point_rise h (by omega : 0<d)).trans_le
    (point_le h (by omega) hj)
  let c (i : ℕ) := b i * x^i
  have he : val b d (-point b j) = ∑ i ∈ range (d+1), (-1:ℝ)^i*c i := by
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul (point b j),mul_pow]
    dsimp [c,x]
    ring
  rw [he]
  apply middle hj
  · intro i hi;exact mul_pos (h.1 i hi) (pow_pos hx i)
  · intro i hi
    have ht : 2*b i ≤ x*b (i+1) := (div_le_iff₀ (h.1 _ (by omega))).mp
      (point_le h (show i+1≤j by omega) hj)
    dsimp [c]
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ht (pow_pos hx i).le]
  · intro i hi hi'
    have ht : 4*x < 2*b i/b (i+1) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (point_le h hi hi'.le) (by norm_num : (0:ℝ) ≤ 4)) (point_move h hi')
    rw [lt_div_iff₀ (h.1 _ (by omega))] at ht
    dsimp [c]
    rw [pow_succ]
    linarith only [mul_lt_mul_of_pos_right ht (pow_pos hx i)]

lemma cross (h : shape b d) (hj : j < d) :
    ∃ y ∈ Set.Ioo (-point b (j+1)) (-point b j), val b d y = 0 := by
  have hf : Continuous (val b d) := by unfold val;fun_prop
  have hu := (neg_lt_neg (point_rise h hj)).le
  have h₁ := positive h hj.le
  have h₂ := positive h (show j+1≤d from hj)
  rw [pow_succ] at h₂
  rcases Nat.even_or_odd j with he|he
  · rw [he.neg_one_pow] at h₁ h₂
    exact intermediate_value_Ioo hu hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by linarith,by linarith⟩)
  rw [he.neg_one_pow] at h₁ h₂
  exact intermediate_value_Ioo' hu hf.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by linarith,by linarith⟩)

theorem roots (h : shape b d) :
    0 < val b d 1 ∧
    ∃ z : Fin d → ℝ, Function.Injective z ∧ ∀ i, z i < 0 ∧ val b d (z i) = 0 := by
  have hh (i : Fin d) := cross h i.isLt
  choose z hz hz' using hh
  refine ⟨?_,z,?_,?_⟩
  · apply sum_pos
    · intro i hi
      have := h.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
      positivity
    exact ⟨0,mem_range.mpr (by omega)⟩
  · have hs : StrictAnti z := by
      intro i j he
      have h₁ := (hz j).2
      have h₂ := (hz i).1
      have ho := neg_le_neg (point_le h (show i.val+1 ≤ j.val from he) j.isLt.le)
      exact (h₁.trans_le ho).trans h₂
    exact hs.injective
  · intro i
    exact ⟨(hz i).2.trans_le (neg_nonpos.mpr (point_nonneg h i.isLt.le)),hz' i⟩

end
end G018Kurtz
#print axioms G018Kurtz.middle
#print axioms G018Kurtz.positive
#print axioms G018Kurtz.roots
