import FiberExact

/-!
Expansion of the genuine normalized block variance, with the diagonal
kept separate and all positive displacements treated together.
Original argument and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

def energy (w : ℕ → ℝ) (n q : ℕ) :=
  ∑ r ∈ range q, (∑ i ∈ cell n q r,w i)^2/((cell n q r).card:ℝ)

def matrixEntry (w : ℕ → ℝ) (n q k j : ℕ) :=
  if j % q = k % q then w k * w j / ((cell n q (k % q)).card:ℝ) else 0

def diagonal (w : ℕ → ℝ) (n q : ℕ) :=
  ∑ k ∈ range (n+1), w k ^ 2 * invSize n k q

lemma symmetric (w : ℕ → ℝ) (n q i j : ℕ) : matrixEntry w n q i j = matrixEntry w n q j i := by
  unfold matrixEntry
  by_cases h : i % q = j % q
  · simp [h,mul_comm]
  simp [h,Ne.symm h]

lemma matrix_sum (w : ℕ → ℝ) (n : ℕ) (hq : 0 < q) :
    energy w n q =
      ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), matrixEntry w n q k j := by
  let f := fun k => ∑ j ∈ range (n+1), matrixEntry w n q k j
  have hm (i) (_hi : i ∈ range (n+1)) : i % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  change energy w n q = ∑ k ∈ range (n+1), f k
  rw [← sum_fiberwise_of_maps_to hm f]
  unfold energy
  refine sum_congr rfl (fun r _ => ?_)
  rw [sq,sum_mul,sum_div]
  refine sum_congr rfl (fun k hk => ?_)
  have he := (mem_filter.mp hk).2
  unfold f matrixEntry
  rw [he,mul_sum,sum_div]
  unfold cell
  rw [sum_filter]
  
lemma sum_triangle (S : Finset ℕ) (F : ℕ → ℕ → ℝ) (hs : ∀ i j, F i j = F j i) :
    ∑ i ∈ S, ∑ j ∈ S, F i j =
      ∑ i ∈ S, F i i + 2 * ∑ i ∈ S, ∑ j ∈ S, if i < j then F i j else 0 := by
  have he (i j) : F i j =
    (if j = i then F i j else 0) + (if i < j then F i j else 0) + (if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.not_gt,Ne.symm h.ne]
    · simp
    simp [h,h.not_gt,h.ne,hs i j]
  let A := fun i j => if i<j then F i j else 0
  have hh (i) (hi : i ∈ S) :
      ∑ j ∈ S, F i j = F i i + (∑ j ∈ S, A i j) + ∑ j ∈ S, A j i := by
    rw [sum_congr rfl (fun j _ => he i j),sum_add_distrib,sum_add_distrib,sum_ite_eq']
    simp [A,hi]
  rw [sum_congr rfl hh,sum_add_distrib,sum_add_distrib]
  have hg : (∑ i ∈ S, ∑ j ∈ S,A j i) = ∑ j ∈ S, ∑ i ∈ S,A j i := sum_comm
  rw [hg]
  unfold A
  ring

lemma partner_sum (w : ℕ → ℝ) (k : ℕ) (hq : 0 < q) (hh : n/q ≤ H) :
    ∑ j ∈ range (n+1), (if k<j then matrixEntry w n q k j else 0) =
      ∑ h ∈ Icc 1 H, if k+h*q ≤ n then
        w k*w (k+h*q)/((cell n q (k%q)).card:ℝ) else 0 := by
  unfold matrixEntry
  rw [← sum_filter,← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun h _ => k+h*q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hm
    obtain ⟨ht,hu⟩ := mem_filter.mp hm
    obtain ⟨hh₁,_⟩ := mem_Icc.mp ht
    have hx : 0 < h*q := Nat.mul_pos hh₁ hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
      Nat.add_mul_mod_self_right ..⟩
  · intro i _ j _ hu
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hu)
  intro j hj
  obtain ⟨ht,hs⟩ := mem_filter.mp hj
  obtain ⟨hn,hlt⟩ := mem_filter.mp ht
  have hv := mem_range.mp hn
  have hh' : k ≡ j [MOD q] := hs.symm
  obtain ⟨h,he⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hh'
  rw [mul_comm] at he
  have h₁ : 1 ≤ h := by
    by_contra! hn
    obtain rfl : h = 0 := by omega
    simp at he
    omega
  have h₂ : h ≤ H := le_trans ((Nat.le_div_iff_mul_le hq).mpr (by omega : h*q ≤ n)) hh
  exact ⟨h,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,by omega⟩,by omega⟩

theorem expand_energy (w : ℕ → ℝ) (hq : 0 < q) (hh : n/q ≤ H) :
    energy w n q = diagonal w n q + 2*∑ h ∈ Icc 1 H, shifted w n q h := by
  rw [matrix_sum w n hq,sum_triangle _ _ (symmetric w n q)]
  congr 1
  · apply sum_congr rfl
    intro k _
    simp [matrixEntry,invSize,sq,div_eq_mul_inv]
  congr 1
  unfold shifted
  simp_rw [sum_filter]
  rw [sum_comm (s:=Icc 1 H)]
  exact sum_congr rfl fun k _ => partner_sum w k hq hh

lemma square_bound (hw : logWeight w) (hk : k ≤ n) :
    w k ^ 2 ≤ |w k| * Real.log n := by
  rw [← sq_abs,sq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [hw]
  split
  · exact Real.log_le_log (by exact_mod_cast (show k.Prime from ‹_›).pos)
      (by exact_mod_cast hk)
  exact Real.log_natCast_nonneg _

lemma diag_bound (hw : logWeight w) (hn : 0 < n) (hq : 0 < q) (hu : q ≤ 2*Q) :
    diagonal w n q ≤ 12*Q*Real.log n := by
  have he (k) (hk : k ∈ range (n+1)) :
      w k^2 * invSize n k q ≤ |w k| * (Real.log n * (4*Q/n)) := by
    have hl := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← mul_assoc]
    exact mul_le_mul (square_bound hw hl) (invSize_bound hn hl hq hu)
      (by unfold invSize;positivity) (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n))
  apply (sum_le_sum he).trans
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (hw.mass n)
    (mul_nonneg (Real.log_natCast_nonneg _) (by positivity))).trans ?_
  have hh : 0 < (n:ℝ) := by positivity
  field_simp
  exact le_of_eq (by ring)

lemma logTop (hn : 2 ≤ n) : Real.log n ≤ 2*(Nat.log 2 n:ℝ) := by
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have ht : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by exact_mod_cast hh
  have h := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (show 0 < n by omega)) ht
  rw [Real.log_pow] at h
  have hl : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  push_cast at h
  nlinarith

lemma logBudget (hn : 2 ≤ n) :
    (block n : ℝ) * Real.log n ^ 5 ≤ 32 * (n:ℝ) := by
  have hu : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  have hx : (block n : ℝ) * (Nat.log 2 n:ℝ)^8 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (Nat.log 2 n^8)
  calc
    _ ≤ (block n:ℝ) * (2*(Nat.log 2 n:ℝ))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (logTop hn) _) (by positivity)
    _ = 32 * ((block n:ℝ)*(Nat.log 2 n:ℝ)^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 5 ≤ 8))
        (Nat.cast_nonneg (block n))).trans hx) (by norm_num)

lemma diag_all (hw : logWeight w) (hn : 2 ≤ n) :
    ∑ q ∈ Ioc (block n) (2*block n), diagonal w n q ≤
      384*(n:ℝ)*block n / Real.log n ^ 4 := by
  have hh : 0 < n := by omega
  have hv (q) (hq : q ∈ Ioc (block n) (2*block n)) :
      diagonal w n q ≤ 12*(block n:ℝ)*Real.log n :=
    diag_bound hw hh ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1) (mem_Ioc.mp hq).2
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*block n - block n = block n by omega]
  have hp := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 12 * ((block n:ℝ) * Real.log n^5) * block n := by ring
    _ ≤ 12 * (32*(n:ℝ)) * block n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logBudget hn) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem budget_variance (hw : logWeight w) (hn : 2 ≤ n) (hc : pfxBudget w n C) :
    ∑ q ∈ Ioc (block n) (2*block n), energy w n q ≤
      (384+96*C)*(n:ℝ)*block n / Real.log n ^ 4 := by
  have he (q) (hq : q ∈ Ioc (block n) (2*block n)) := expand_energy w
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1)
    (quotient_cap (logH hn) (mem_Ioc.mp hq).1).le
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum]
  have hg := budget_band hw hn hc (S:=Icc 1 (Nat.log 2 n^8)) Subset.rfl
  have ht := (le_abs_self _).trans hg
  unfold pairSum at ht
  exact (add_le_add (diag_all hw hn) (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2))).trans (le_of_eq (by ring))

/-- Frozen small-modulus signed prefixes. -/
def smallInput : Prop := (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let J := Finset.Icc 1 ((Nat.log 2 N)^8)
      ∃ B : ℕ → ℝ,
        (∀ h ∈ J, 0 ≤ B h) ∧
        (∀ h ∈ J, ∀ a < h, Nat.Coprime a h → ∀ y ≤ N,
          |∑ p ∈ (Finset.Icc 1 y).filter (fun p => p % h = a), w p| ≤ B h) ∧
        (∑ h ∈ J, B h) ≤ C*(N : ℝ)/(Real.log N)^4)

/-- Frozen long displacements. -/
def longGoal : Prop := (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Ioc (L^5) (n/q),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^4)

/-- Frozen signed average variance. -/
def varianceGoal : Prop := (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4)

lemma budget_of_input (h : smallInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ n ≥ N, pfxBudget marked n C := by
  obtain ⟨C,hC,N,hN,hh⟩ := h
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn
  obtain ⟨B,h₁,h₂,h₃⟩ := hh n hn
  exact ⟨B,⟨h₁,h₂⟩,h₃⟩

theorem long_of_small (h : smallInput) : longGoal := by
  obtain ⟨C,hC,N,hN,hh⟩ := budget_of_input h
  refine ⟨48*C,by positivity,N,hN,?_⟩
  intro n hn _
  exact budget_tail marked_log (by omega : 2 ≤ n) (hh n hn) (Nat.log 2 n ^ 5)

theorem variance_of_small (h : smallInput) : varianceGoal := by
  obtain ⟨C,hC,N,hN,hh⟩ := budget_of_input h
  refine ⟨384+96*C,by positivity,N,hN,?_⟩
  intro n hn _
  exact budget_variance marked_log (by omega : 2 ≤ n) (hh n hn)

/-- Direct implication between the unchanged expressions. -/
theorem double_transfer (h : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let J := Finset.Icc 1 ((Nat.log 2 N)^8)
      ∃ B : ℕ → ℝ,
        (∀ h ∈ J, 0 ≤ B h) ∧
        (∀ h ∈ J, ∀ a < h, Nat.Coprime a h → ∀ y ≤ N,
          |∑ p ∈ (Finset.Icc 1 y).filter (fun p => p % h = a), w p| ≤ B h) ∧
        (∑ h ∈ J, B h) ≤ C*(N : ℝ)/(Real.log N)^4)) :
    (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Ioc (L^5) (n/q),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^4) ∧ (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4) :=
  ⟨long_of_small h,variance_of_small h⟩

#print axioms G018Fiber.matrix_sum
#print axioms G018Fiber.sum_triangle
#print axioms G018Fiber.partner_sum
#print axioms G018Fiber.expand_energy
#print axioms G018Fiber.diag_all
#print axioms G018Fiber.budget_variance
#print axioms G018Fiber.budget_of_input
#print axioms G018Fiber.long_of_small
#print axioms G018Fiber.variance_of_small
#print axioms G018Fiber.double_transfer

end
end G018Fiber
