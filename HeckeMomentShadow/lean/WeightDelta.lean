import ThinDelta
import WeightRounded

/-!
Improved exception count for the precise TH-8002 moment conditions.
The quantitative bound is uniform in both the dyadic scale and the
degree. No assumption on the distribution of the coefficients is used.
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

variable {a : ℕ → ℕ → ℝ}

lemma risk_total (hh : ∀ i ≤ X, (∑ p ∈ S, a i p) ≤ 240*r)
    (hn : ∀ i ≤ X, ∀ p ∈ S, 0 ≤ a i p)
    (hc : loadSum S a X ≤ 240*(topCount W L r:ℝ)) :
    (∑ i ∈ range (X+1), risk S a r X i) ≤
      (1+48000000*(r:ℝ)^2) * (240*topCount W L r) := by
  unfold risk
  rw [sum_add_distrib,← mul_sum]
  have h₁ := diag_total X X (hn 0 (by omega))
  have h₂ := corr_total X hh hn
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
    (by positivity : (0:ℝ) ≤ 100000*r))).trans ?_
  calc
    _ = (1+48000000*(r:ℝ)^2) * loadSum S a X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

lemma excluded_count (hh : ∀ i ≤ X, (∑ p ∈ S, a i p) ≤ 240*r)
    (hn : ∀ i ≤ X, ∀ p ∈ S, 0 ≤ a i p)
    (hc : loadSum S a X ≤ 240*(topCount W L r:ℝ))
    (hu : ∀ n ∈ U, ∃ i ≤ X, n = X+i ∧ 1/52 < risk S a r X i) :
    (U.card:ℝ) ≤ 52 * (1+48000000*(r:ℝ)^2) * (240*topCount W L r) := by
  let T := (range (X+1)).filter (fun i => 1/52 < risk S a r X i)
  have hi : U ⊆ T.image (fun i => X+i) := by
    intro n hg
    obtain ⟨i,hj,rfl,hj1⟩ := hu n hg
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hj1⟩,rfl⟩
  have ht : (U.card:ℝ) ≤ T.card := by exact_mod_cast (card_le_card hi).trans card_image_le
  have he : (∑ i ∈ T, (1/52:ℝ)) ≤ ∑ i ∈ range (X+1), risk S a r X i := by
    refine (sum_le_sum (s:=T) (fun i hi => (show 1/52 < risk S a r X i from
      (mem_filter.mp hi).2).le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun i hi _ => risk_nn S r X (hn i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  rw [sum_const,nsmul_eq_mul] at he
  have hg := he.trans (risk_total hh hn hc)
  linarith

lemma coefficient (hr : 0 < r) (hl : 0 < L) :
    52 * (1+48000000*(r:ℝ)^2) * (240*topCount (74*L) L r) ≤
      47000000000000 * (L:ℝ) * (r:ℝ)^4 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h₁ : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  have h₂ : (L:ℝ)*r ≤ (L:ℝ)*r^2 := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₃ : (r:ℝ) ≤ (L:ℝ)*r := le_mul_of_one_le_left (by positivity) hl'
  have h₄ : (topCount (74*L) L r:ℝ) ≤ 77 * (L:ℝ)*r^2 := by
    unfold topCount
    push_cast
    linarith
  calc
    _ ≤ 52 * (48000001*(r:ℝ)^2) * (240*(77*(L:ℝ)*r^2)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num))
        (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by positivity) (by positivity)
    _ = 46126080960960 * (L:ℝ) * (r:ℝ)^4 := by ring
    _ ≤ _ := by gcongr;norm_num
#print axioms G018Thin.excluded_count
#print axioms G018Thin.coefficient

lemma risk_suffices (hs : mesh x c W (sites X)) (hr : 0 < r) (hi : i ≤ X)
    (he : risk (sites X) (mu x c r X) r X i ≤ 1/52) :
    exactMoments x (X+i) r := by
  have hd : Module.finrank ℝ (Vec r) ≤ 30*r := by simp [Vec]
  apply matched.exact
  apply low_risk (P:=central (X+i)) (a:=mu x c r X) hr hd (central_sub hi)
    (fun p hp => by have := central_le hp;omega)
    (fun p _ => mu_nn ..) _ he
  exact ⟨fun _ _ => mu_nn ..,fun y _ hp => mu_control hs hi hp y⟩

theorem loss_fourth (hs : mesh x c (74*bits X) (sites X)) (hr : 0 < r) :
    (lost x X r).card ≤ 47000000000000 * bits X * r^4 := by
  have hX : (sites X).card ≤ 2^bits X := by
    unfold sites
    refine le_trans (card_le_card (filter_subset ..)) ?_
    rw [Nat.card_Icc]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*X)
    unfold bits
    omega
  have hu (n) (hn : n ∈ lost x X r) :
      ∃ i ≤ X, n = X+i ∧ 1/52 < risk (sites X) (mu x c r X) r X i := by
    obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    obtain ⟨i,hi,rfl⟩ : ∃ i ≤ X, n = X+i := ⟨n-X,by omega,by omega⟩
    exact ⟨i,hi,rfl,lt_of_not_ge fun hg => hf (risk_suffices hs hr hi hg)⟩
  have he := excluded_count (a:=mu x c r X) (fun i _ => mu_sum x c r X i (sites X))
    (fun i _ p _ => mu_nn ..) (mu_load hs hX r) hu
  exact_mod_cast he.trans (coefficient hr (bits_pos X))

theorem uniform_fourth (X D : ℕ) :
    (lost node X (D+1)).card ≤ 47000000000000 * bits X * (D+1)^4 :=
  loss_fourth (mesh_delta X) (by omega)

theorem growing_three_halves (X : ℕ) :
    (exceptional X).card^2 ≤ 4000000000000000^2 * bits X^3 := by
  have hsub : exceptional X ⊆ lost node X (2*tier X + 1) := by
    intro n hn
    obtain ⟨hg,hh⟩ := mem_filter.mp hn
    have ht := deg_le (mem_Icc.mp hg).2
    exact mem_filter.mpr ⟨hg,fun h => hh (h.mono (by omega))⟩
  have ht := tier_pos X
  have hh : (exceptional X).card ≤ 47000000000000 * bits X * (3*tier X)^4 :=
    (card_le_card hsub).trans ((uniform_fourth X _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  calc
    _ ≤ (47000000000000 * bits X * (3*tier X)^4)^2 := Nat.pow_le_pow_left hh _
    _ = (47000000000000*3^4)^2 * bits X^2 * tier X^8 := by ring
    _ ≤ 4000000000000000^2 * bits X^2 * bits X := by
      have hg := tier_power X
      gcongr
      norm_num
    _ = _ := by ring

theorem original_three_halves (X : ℕ) :
    ((Icc X (2*X)).filter (fun n => ¬atN n)).card^2 ≤
      4000000000000000^2 * (Nat.log 2 (2*X)+1)^3 := by
  have he : (Icc X (2*X)).filter (fun n => ¬atN n) ⊆ exceptional X := by
    intro n hn
    obtain ⟨hi,hv⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,fun h => hv (for_original n h)⟩
  exact (Nat.pow_le_pow_left (card_le_card he) _).trans (growing_three_halves X)

#print axioms G018Thin.risk_suffices
#print axioms G018Thin.loss_fourth
#print axioms G018Thin.uniform_fourth
#print axioms G018Thin.growing_three_halves
#print axioms G018Thin.original_three_halves

end
end G018Thin
