import GoldbachEuler
import PanRare
import Gn45LadderMeanSquareTransfer

/-!
One explicit set for the possible failures of the colored ladder and
the Pan criterion. This proof combines the dyadic mean square estimate
with the unreduced error budget in the ladder proof, before restricting
to actual failures. It retains the Dirichlet GRH assumption.
OpenAI GPT-6 with Codex.
-/
namespace G018Joint
open Finset Filter G018Mean G018Transfer
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {X n j : ℕ} {a ε σ : ℝ}

def danger (n : ℕ) := 65536 ≤ n ∧ Even n ∧
  (¬Frame n ∨ width n*(n:ℝ)^2 ≤ 100000 * charge singular n)

def marked (X : ℕ) := (range (X+1)).filter danger
def strip (X : ℕ) := marked X \ marked (X/2)

lemma normal : Form singular :=
  ⟨by linarith only [bracket.1],fun _ hn he => G018Mean.ratio hn he⟩

lemma contains (hn : 65536 ≤ n) (he : Even n) (hb : ¬ good n) : danger n := by
  refine ⟨hn,he,or_iff_not_imp_left.mpr ?_⟩
  intro hw
  exact energy_lower normal (not_not.mp hw) he hb

lemma locate (h : n ∈ strip X) : X/2 < n ∧ n ≤ X ∧ danger n := by
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hr,hb⟩ := mem_filter.mp hi
  refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp hr),hb⟩
  by_contra! ht
  exact ho (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),hb⟩)

lemma compare_w (h : n ∈ strip X) : width n ≤ width X ∧ width X ≤ 2*width n := by
  obtain ⟨hl,hu,hb⟩ := locate h
  have hp := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have hh : 2^(Nat.log 2 X) < 2^(Nat.log 2 n + 1 + 1) := by
    rw [pow_succ 2 (Nat.log 2 n+1)]
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have hv := Nat.log_mono_right (b:=2) hu
  unfold width;omega

lemma freq (h : n ∈ strip X) (hf : Frame n) (hj : j ≤ width X) :
    n ∈ wide X ∧ n+6*j ∈ wide X ∧ n-6*j ∈ wide X ∧ 6*j ≤ n := by
  have hw := (compare_w h).2
  have ht := hf.2.2.2.1
  have hl := hf.1
  obtain ⟨hl',hu,_⟩ := locate h
  simp only [wide,mem_Ioc]
  omega

lemma shift_sum (s : ℕ → ℝ) (hf : ∀ n ∈ strip X, Frame n) (hj : j ≤ width X) :
    ∑ n ∈ strip X, edgeSq s n j ≤ 2*sqSum s X := by
  simp only [edgeSq,sqSum,sum_add_distrib,two_mul]
  apply add_le_add
  · refine sum_le_sum_of_injOn (fun n => n+6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i hi n hn he
      exact Nat.add_right_cancel he
    intro x hx
    obtain ⟨n,h,rfl⟩ := mem_image.mp hx
    exact (freq h (hf n h) hj).2.1
  · refine sum_le_sum_of_injOn (fun n => n-6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i hi n hn he
      have h₁ := (freq hi (hf i hi) hj).2.2.2
      have h₂ := (freq hn (hf n hn) hj).2.2.2
      dsimp at he;omega
    intro x hx
    obtain ⟨n,h,rfl⟩ := mem_image.mp hx
    exact (freq h (hf n h) hj).2.2.1

lemma charge_sum (s : ℕ → ℝ) (hf : ∀ n ∈ strip X, Frame n) :
    ∑ n ∈ strip X, charge s n ≤ 3*width X * sqSum s X := by
  have h₀ : ∑ n ∈ strip X, G018Transfer.err s n^2 ≤ sqSum s X := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun n hn => (freq hn (hf n hn) (Nat.zero_le _)).1
    · exact fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ n ∈ strip X, ((width X:ℝ)*G018Transfer.err s n^2 + ∑ j ∈ Icc 1 (width X), edgeSq s n j) := by
      apply sum_le_sum
      intro n hn
      have hw := (compare_w hn).1
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl _) hw)
          (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_comm (s:=strip X)]
      have ht := sum_le_sum (s:=Icc 1 (width X)) (fun j hj => shift_sum s hf (mem_Icc.mp hj).2)
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ht
      linarith only [ht,mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (width X))]

lemma strip_bound {B : ℝ} (hb : 0 < B) (ha : 0 < a) (hm : mean singular a B)
    (hf : ∀ n ∈ strip X, Frame n) (hX : 6 ≤ X) :
    ((strip X).card:ℝ) ≤ 4800000 * B * (X:ℝ)^a := by
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 < (width X:ℝ) := Nat.cast_pos.mpr (by unfold width;omega)
  have h₁ : ((strip X).card:ℝ) * ((width X:ℝ) * X^2) ≤
      800000 * ∑ n ∈ strip X, charge singular n := by
    rw [← nsmul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hl,_,_,he,hb⟩ := locate hn
    have hl' : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
    have hh : (width X:ℝ) ≤ 2*width n := by exact_mod_cast (compare_w hn).2
    have ht := mul_le_mul hh (pow_le_pow_left₀ hp.le hl' 2) (by positivity) (by positivity)
    linarith only [ht,hb.resolve_left (not_not.mpr (hf n hn))]
  have h₂ := (charge_sum singular hf).trans (mul_le_mul_of_nonneg_left
    (sqSum_le hb ha hm hX) (by positivity))
  rw [Real.rpow_add hp,Real.rpow_two] at h₂
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (width X:ℝ)*(X:ℝ)^2 by positivity)
  linarith only [h₁,h₂]

/-- A power estimate on fresh exceptions in each half-interval gives the same
power for the cumulative count, including the finitely many small inputs. -/
theorem join_marked {α K : ℝ} (hα : 0 < α) (N : ℕ)
    (fresh : ∀ X : ℕ, N ≤ X → ((marked X \ marked (X/2)).card : ℝ) ≤ K*(X:ℝ)^α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((marked X).card : ℝ) ≤ C*(X:ℝ)^α := by
  let B := max 2 N
  let q : ℝ := (1/2:ℝ)^α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let C := max (B+1:ℝ) (K/(1-q))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (B+1:ℝ)) (le_max_left ..)
  have hbudget : C*q+K ≤ C := by
    have hb := (div_le_iff₀ (sub_pos.mpr hq)).mp (show K/(1-q) ≤ C from le_max_right ..)
    linarith
  refine ⟨C,hC,fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hX
    have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hXp := Real.one_le_rpow hXr hα.le
    by_cases hB : B ≤ X
    · have hB' : max 2 N ≤ X := hB
      have hhalf : 1 ≤ X/2 := by omega
      have hsmall := ih (X/2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf
      have hratio : ((X/2 : ℕ):ℝ)^α ≤ q*(X:ℝ)^α := by
        dsimp [q]; rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg X)]
        apply Real.rpow_le_rpow (by positivity) _ hα.le
        have hh : X/2*2 ≤ X := Nat.div_mul_le_self ..
        have hh' : ((X/2:ℕ):ℝ)*2 ≤ X := by exact_mod_cast hh
        linarith
      have hfresh := fresh X (by omega)
      have hsub : marked (X/2) ⊆ marked X := by
        intro n hn
        obtain ⟨hr,he⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),he⟩
      have hcard := card_sdiff_add_card_eq_card hsub
      have hh : ((marked X).card : ℝ) =
          ((marked X \ marked (X/2)).card : ℝ) + ((marked (X/2)).card : ℝ) := by
        exact_mod_cast hcard.symm
      calc
        _ = _ := hh
        _ ≤ K*(X:ℝ)^α+C*(q*(X:ℝ)^α) := add_le_add hfresh (hsmall.trans (mul_le_mul_of_nonneg_left hratio hC.le))
        _ = (C*q+K)*(X:ℝ)^α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hcard := card_le_card (filter_subset danger (range (X+1)))
      simp only [card_range] at hcard
      calc
        _ ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast hcard
        _ ≤ (B+1:ℝ) := by push_cast; exact_mod_cast (by omega : X+1 ≤ B+1)
        _ ≤ C := le_max_left ..
        _ ≤ _ := le_mul_of_one_le_right hC.le hXp




theorem cardinal (h : G018Pan.Line) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((marked X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε) := by
  obtain ⟨ha,_,_,B,hB,hm⟩ := G018Mean.dyadic_input h he
  have hb : mean singular (1/2+ε) B := by
    intro x hx
    specialize hm x hx
    simpa only [ G018Transfer.err, conv] using hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_frame
  apply join_marked (K:=4800000*B) ha (2*N+6)
  intro X hX
  apply strip_bound hB ha hb _ (by omega)
  intro n hn
  have h₁ := (locate hn).1
  exact hN n (by omega)

lemma scale_explicit (n : ℕ) : 1.320035*n ≤ scale singular n := by
  unfold scale
  have h := bracket.1
  split <;> exact mul_le_mul_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)

lemma safe {n : ℕ} (hn : 65536 ≤ n) (he : Even n) (hs : ¬danger n) :
    good n ∧ 1.315*(n:ℝ) ≤ (A n:ℝ)*L n ∧ 1.316*(n:ℝ) ≤ Goldbach.SingleN.rN n := by
  refine ⟨Classical.byContradiction fun hh => hs (contains hn he hh),?_⟩
  have hq : ∀ t : Prop, (¬Frame n ∨ width n*(n:ℝ)^2 ≤ 100000 * charge singular n) → t := by
    intro t h
    exact False.elim (hs ⟨hn,he,h⟩)
  have hf : Frame n := by by_contra hv; exact hq _ (Or.inl hv)
  have hd : charge singular n < width n*(n:ℝ)^2/100000 := by
    by_contra! hu
    exact hq _ (Or.inr (by linarith only [hu]))
  have hw : 0 < (width n:ℝ) := Nat.cast_pos.mpr (by unfold width;omega)
  have hi : 0 ≤ ∑ j ∈ Icc 1 (width n), edgeSq singular n j := by unfold edgeSq; positivity
  unfold charge at hd
  have ht : (G018Transfer.err singular n)^2 < (n:ℝ)^2/100000 := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [hd,hi]
  have ha : |G018Transfer.err singular n| ≤ (n:ℝ)/250 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs];linarith only [ht,sq_nonneg (n:ℝ)]
  have lo := scale_explicit n
  have nn := Nat.cast_nonneg (α:=ℝ) n
  constructor
  · linarith only [center_price normal hf he,ha,lo,nn]
  have hm := le_mul_of_one_le_right ((show (0:ℝ) ≤ 1.320035*n by positivity).trans lo) (S_one n)
  have eq : Goldbach.SingleN.rN n = conv n := by
    rw [conv,range_eq];rfl
  have hz := (neg_le_abs (G018Transfer.err singular n)).trans ha
  rw [G018Transfer.err,normal.2 n (by omega) he] at hz
  rw [eq]
  unfold scale at hm lo
  linarith only [hm,hz,lo,nn]

theorem uniform (h : G018Pan.Line) (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, Even n → ¬danger n →
      good n ∧ 1.315*(n:ℝ) ≤ (A n:ℝ)*L n ∧
      ∀ δ : ℝ, σ ≤ δ →
        2 * G018Pan.target n δ ≤ G018Pan.refMain (G018Pan.cut δ n) n -
          Goldbach.SingleN.panT (G018Pan.cut δ n) n := by
  filter_upwards [eventually_ge_atTop 65536,G018Near.simultaneous (G018Pan.pan_control h)
    (by norm_num : (0:ℝ) < 1.316) hσ] with n hn ht he hs
  obtain ⟨ha,hb,hc⟩ := safe hn he hs
  exact ⟨ha,hb,ht hc⟩

theorem ladder_iff :
  (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
      let H := fun j : ℕ => R (n+6*j) * R (n-6*j)
      ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = R n →
        (∀ i : ℕ, Z (i+2) = R n * Z (i+1) + H ((i+2)/2) * Z i) →
        2^k * (∏ j ∈ Finset.Icc 1 k, H j) < Z (2*k)) ↔ ∀ n : ℕ, danger n → good n := by
  constructor
  · intro h n hd
    exact h n hd.1 hd.2.1
  · intro h n hn he
    change good n
    by_cases hd : danger n
    · exact h n hd
    exact (safe hn he hd).1

theorem pan_iff (h : G018Pan.Line) :
    G018Pan.W ↔ ∀ᶠ n : ℕ in atTop, danger n →
      Real.sqrt n*Real.log n^4 ≤ Goldbach.SingleN.rN n := by
  rw [G018Pan.half_iff (G018Pan.pan_control h)]
  constructor
  · intro hw
    filter_upwards [hw] with n hn hd using hn hd.2.1
  intro hr
  filter_upwards [hr,uniform h (by norm_num : (0:ℝ)<1/2)]
    with n hn hu he
  by_cases hd : danger n
  · exact hn hd
  have ht := (hu he hd).2.2 (1/2) le_rfl
  rw [G018Pan.half_cut,G018Pan.half_pair,G018Pan.half_target] at ht
  linarith only [ht,mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (by positivity : 0 ≤ Real.log n^4)]

end
end G018Joint
#print axioms G018Joint.normal
#print axioms G018Joint.cardinal
#print axioms G018Joint.safe
#print axioms G018Joint.uniform
#print axioms G018Joint.ladder_iff
#print axioms G018Joint.pan_iff
