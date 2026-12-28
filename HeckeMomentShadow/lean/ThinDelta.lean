import ThinLoss
import ThinHeight

/-!
Unconditional quantitative statements for the exact finite-product
Ramanujan coefficients. All targets in the dyadic interval are counted.
No assumption on their parity, no analytic input on the distribution of
primes, and no hypothesis on the signs or angles of the coefficients.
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

def bits (X : ℕ) := Nat.log 2 (2*X)+1
def deg (n : ℕ) := 2 * ⌊(Real.log n)^(1/8:ℝ)⌋₊
def tier (X : ℕ) := ⌊((bits X:ℕ):ℝ)^(1/8:ℝ)⌋₊

lemma bits_pos (X : ℕ) : 0 < bits X := by unfold bits;omega
lemma bits_size (X : ℕ) : ((2*X:ℕ):ℝ) ≤ 2 ^ bits X := by
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*X)).le

lemma mesh_delta (X : ℕ) :
    mesh node (((2:ℝ)^bits X)^49) (74*bits X) (sites X) := by
  set Y := (2:ℝ)^bits X
  have hu : 2 ≤ Y := by
    unfold Y
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (bits_pos X)
  have hv (p) (hp : p ∈ sites X) : 0 < p ∧ (p:ℝ) ≤ Y := by
    obtain ⟨hh,_⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp hh
    exact ⟨by omega,(Nat.cast_le.mpr hb).trans (bits_size X)⟩
  refine ⟨by positivity,?_⟩
  intro p hp q hq
  rw [Nat.mul_comm 74,pow_mul]
  exact bounded_gap hu (hv p hp).1 (hv q hq).1 (hv p hp).2 (hv q hq).2

theorem uniform_degree (X D : ℕ) :
    (lost node X (D+1)).card ≤ 1280000000000000*bits X*(D+1)^6 := by
  apply (loss (Nat.succ_pos D) (mesh_delta X)).trans
  have ht := bits_pos X
  exact Nat.mul_le_mul_right _ (by omega)

lemma tier_pos (X : ℕ) : 0 < tier X := by
  have hz : (1:ℝ) ≤ bits X := by exact_mod_cast bits_pos X
  exact Nat.floor_pos.mpr (Real.one_le_rpow hz (by norm_num))

lemma tier_power (X : ℕ) : tier X^8 ≤ bits X := by
  have hv := Nat.floor_le (show (0:ℝ) ≤ (bits X:ℝ)^(1/8:ℝ) by positivity)
  have hu := pow_le_pow_left₀ (by positivity) hv 8
  rw [← Real.rpow_mul_natCast (by positivity),show (1/8:ℝ)*((8:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at hu
  unfold tier
  exact_mod_cast hu

lemma deg_le (hn : n ≤ 2*X) : deg n ≤ 2 * tier X := by
  have hv : Real.log n ≤ bits X := by
    rcases Nat.eq_zero_or_pos n with rfl|h'
    · simp
    have hc : (n:ℝ) ≤ 2^bits X := (Nat.cast_le.mpr hn).trans (bits_size X)
    have ht := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at ht
    have hs := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  exact Nat.mul_le_mul_left 2 (Nat.floor_mono (Real.rpow_le_rpow
    (Real.log_natCast_nonneg n) hv (by norm_num)))

lemma exactMoments.mono (h : exactMoments x n r) (hk : k ≤ r) : exactMoments x n k := by
  obtain ⟨a,ha,hb,hc,hd⟩ := h
  exact ⟨a,ha,hb,hc,fun s j hj => hd s j (by omega)⟩

def exceptional (X : ℕ) :=
  (Icc X (2*X)).filter (fun n => ¬exactMoments node n (deg n+1))

lemma exceptional_card (X : ℕ) : (exceptional X).card ≤
    1280000000000000 * bits X * (3*tier X)^6 := by
  have hsub : exceptional X ⊆ lost node X (2*tier X + 1) := by
    intro n hn
    obtain ⟨hg,hn⟩ := mem_filter.mp hn
    have ht := deg_le (mem_Icc.mp hg).2
    exact mem_filter.mpr ⟨hg,fun h => hn (h.mono (by omega))⟩
  have ht := tier_pos X
  exact (card_le_card hsub).trans ((uniform_degree X _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem growing_degree (X : ℕ) :
    (exceptional X).card^4 ≤ (10^18)^4 * bits X^7 := by
  calc
    _ ≤ (1280000000000000 * bits X * (3*tier X)^6)^4 :=
      Nat.pow_le_pow_left (exceptional_card X) _
    _ = (1280000000000000*3^6)^4 * bits X^4 * (tier X^8)^3 := by ring
    _ ≤ (10^18)^4 * bits X^4 * (bits X)^3 := by
      have ht := tier_power X
      gcongr
      norm_num
    _ = _ := by ring
#print axioms G018Thin.mesh_delta
#print axioms G018Thin.uniform_degree
#print axioms G018Thin.deg_le
#print axioms G018Thin.exceptional_card
#print axioms G018Thin.growing_degree


/-- The exact inner predicate from the frozen TH-8002 challenge. -/
def atN (n : ℕ) : Prop :=
by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
    let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
      (∀ p ∈ P, h p * h (n-p) = 0) ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
        let F := P.filter (fun p => p%30 = a.val)
        (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k

theorem for_original (n : ℕ) (h : exactMoments node n (deg n + 1)) : atN n := by
  obtain ⟨a,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨a,fun p => ⟨(h₁ p).1,(h₁ p).2.trans (by norm_num)⟩,h₂,fun p _ => h₃ p,?_⟩
  intro b j hj
  exact h₄ b j (Nat.lt_succ_iff.mpr hj)

/-- All integers are counted, including odd ones. -/
theorem original_exceptions (X : ℕ) :
    ((Icc X (2*X)).filter (fun n => ¬atN n)).card^4 ≤
      (10^18)^4 * (Nat.log 2 (2*X)+1)^7 := by
  have he : (Icc X (2*X)).filter (fun n => ¬atN n) ⊆ exceptional X := by
    intro n hn
    obtain ⟨hi,hv⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,fun h => hv (for_original n h)⟩
  exact (Nat.pow_le_pow_left (card_le_card he) _).trans (growing_degree X)

/-- The only outstanding step here is to rule out the sparse failures. -/
theorem original_if_no_late_failures
    (h : ∃ B : ℕ, ∀ X ≥ B, ∀ n ∈ exceptional X, Even n → atN n) :
  by
    classical
    exact
      let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
        (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
      let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
      ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
        let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
        let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
        ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
          (∀ p ∈ P, h p * h (n-p) = 0) ∧
          ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
            let F := P.filter (fun p => p%30 = a.val)
            (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k
    := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro n hn he
  change atN n
  by_cases h : exactMoments node n (deg n+1)
  · exact for_original n h
  exact hB n hn n (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,h⟩) he

#print axioms G018Thin.for_original
#print axioms G018Thin.original_exceptions
#print axioms G018Thin.original_if_no_late_failures

end
end G018Thin
