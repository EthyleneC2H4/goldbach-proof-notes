import OneCluster
import StrictRootTest

/- Integer sufficient tests at each individual center. All quantities are
finite counts or natural numbers. No zero hypothesis is assumed for their
sufficiency. OpenAI GPT-6 with Codex. -/
namespace G018Test
open G018Transfer G018RealRoots G018Damped Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {n i k d : ℕ} {f : ℕ → ℕ}

def tight (k d : ℕ) (f : ℕ → ℕ) :=
  (∀ i ≤ d, 0 < f i) ∧ ∀ i, i+2 ≤ d → 4*f i*f (i+2) < k*f (i+1)^2

def testAt (n : ℕ) : Prop :=
  0 < A n ∧
  (P n).card^2 * width n ≤ n^2 ∧
  4*(P n).card^3 * width n < 18*n^2*A n ∧
  n ≤ width n^2*A n ∧
  10000*prodH n < 2139*2^width n*A n^(2*width n) ∧
  tight (width n) (2*width n) (fun i => R n (sample n i))

lemma convert_shape (hk : 0 < k) (ht : tight k d f) :
    G018Kurtz.shape (fun i => (f i:ℝ)*(k:ℝ)^(T d-T i)) d := by
  constructor
  · intro i hi
    have := ht.1 i hi
    positivity
  intro i hi
  have hp := T_mono hi
  have he : T d-T i + (T d-T (i+2)) + 1 = (T d-T (i+1))*2 := by
    rw [show i+2 = (i+1)+1 by rfl,T_succ,T_succ] at hp ⊢
    omega
  have hc : 4*(f i:ℝ)*f (i+2) < (k:ℝ)*(f (i+1):ℝ)^2 := by exact_mod_cast ht.2 i hi
  rw [mul_pow,← pow_mul,← he,pow_succ (k:ℝ),pow_add (k:ℝ)]
  have hl := mul_lt_mul_of_pos_right hc (show 0 < (k:ℝ)^(T d-T i)*(k:ℝ)^(T d-T (i+2)) by positivity)
  linarith only [hl]

lemma real_part (h : testAt n) : realTest n := by
  have hk : 0 < width n := by unfold width;omega
  have hr := G018Kurtz.roots (convert_shape hk h.2.2.2.2.2)
  exact hr

lemma disc_part (hn : 0 < n) (h : testAt n) : G018Disc.OK n := by
  intro z hz
  obtain ⟨ha,h₁,h₂,_⟩ := h
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hl : ((P n).card:ℝ)^2*width n ≤ (n:ℝ)^2 := by exact_mod_cast h₁
  have hu : 4*((P n).card:ℝ)^3*width n < 18*(n:ℝ)^2*A n := by exact_mod_cast h₂
  have hs : ((P n).card:ℝ)^2*‖z‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
    linarith only [hl,mul_le_mul_of_nonneg_left hz (sq_nonneg ((P n).card:ℝ))]
  have h₀ : ‖G018Disc.F n 0‖ = (A n:ℝ)/2 := by
    rw [G018Disc.at_zero hn,G018Disc.coeff_zero,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  rw [h₀]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (n:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right (G018Disc.disc_tail hn hs) (sq_nonneg (n:ℝ))
  have h₄ := mul_le_mul_of_nonneg_left hz (show 0≤ ((P n).card:ℝ)^3 by positivity)
  linarith only [h₃,h₄,hu]

theorem sufficient (hn : 0 < n) (h : testAt n) :
    good n ∧ G018Disc.OK n ∧ realTest n := by
  refine ⟨?_,disc_part hn h,real_part h⟩
  by_contra hf
  exact h.2.2.2.2.1.not_ge (obstruction h.1 hf)

lemma count_floor (hn : 65536 ≤ n) (he : Even n) (hd : ¬G018Joint.danger n) :
    n ≤ width n^2*A n := by
  have h := (G018Joint.safe hn he hd).2.1
  have hl : Real.log n ≤ width n := by
    have hv : (n:ℝ) ≤ 2^width n := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    have ht := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)) hv
    rw [Real.log_pow] at ht
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2)
    (Nat.cast_nonneg (α:=ℝ) (A n))
  unfold L at h
  suffices (n:ℝ) ≤ (width n:ℝ)^2*A n by exact_mod_cast this
  linarith only [hp,h,Nat.cast_nonneg (α:=ℝ) n]

lemma disc_ok (hn : 65536 ≤ n) (he : Even n) (hd : ¬G018Joint.danger n) :
    (P n).card^2 * width n ≤ n^2 ∧ 4*(P n).card^3*width n < 18*n^2*A n := by
  have hf : Frame n := by
    by_contra hv
    exact hd ⟨hn,he,Or.inl hv⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hr : 0 ≤ G018Disc.radius n := by unfold G018Disc.radius;positivity
  have h : (n:ℝ)^2*‖(G018Disc.radius n:ℂ)‖ ≤ width n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (n:ℝ)^2≠0))
  obtain ⟨h₁,h₂⟩ := G018Disc.norm_price hf h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,G018Disc.radius,← mul_div_assoc,
    div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),one_mul] at h₁
  refine ⟨by exact_mod_cast h₁,?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,G018Disc.radius,← mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)] at h₂
  have ha := (G018Joint.safe hn he hd).2.1
  have hL : 0 < L n := sq_pos_of_pos (Real.log_pos
    (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n))
  suffices (4:ℝ)*(P n).card^3*width n < (18:ℝ)*n^2*A n by exact_mod_cast this
  apply lt_of_mul_lt_mul_right _ hL.le
  have ht := mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℝ))
  unfold L at *
  linarith only [ht,h₂,pow_pos hn' 3]

lemma ladder_test (hn : 65536 ≤ n) (he : Even n) (hd : ¬G018Joint.danger n) :
    0 < A n ∧ 10000*prodH n < 2139*2^width n*A n^(2*width n) := by
  have h := G018Joint.normal
  have hf : Frame n := by
    by_contra hv
    exact hd ⟨hn,he,Or.inl hv⟩
  have hbad : charge G018Mean.singular n < width n*(n:ℝ)^2/100000 := by
    by_contra! ht
    exact hd ⟨hn,he,Or.inr (by linarith only [ht])⟩
  let s := G018Mean.singular
  have hk := bit_min hf.1
  have ht : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hl : 0 < L n := sq_pos_of_pos (Real.log_pos ht)
  obtain ⟨ha,hc⟩ := charge_small h hf he hbad
  have hm := geometric _ (average_nn h n) (by omega : 0 < width n) hc
  have h₀ : 0 ≤ ∏ j ∈ Icc 1 (width n), average s n j :=
    prod_nonneg (fun j _ => average_nn h n j)
  have heq := (price_to_mean h hf he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) (by positivity))
  have hc' : (prodH n:ℝ) ≤ (9/5:ℝ)^width n*(A n:ℝ)^(2*width n) := by
    apply le_of_mul_le_mul_right _ (show 0 < (L n^2)^width n by positivity)
    refine heq.trans ?_
    rw [← pow_mul,mul_comm (width n) 2,pow_mul _ 2 (width n),pow_mul _ 2 (width n),
      ← mul_pow,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [sq_nonneg ((A n:ℝ)*L n)]
  have hu := mul_lt_mul_of_pos_right (ratio9 hk)
    (show 0 < (A n:ℝ)^(2*width n) by positivity)
  refine ⟨ha,?_⟩
  suffices 10000*(prodH n:ℝ) < 2139*2^width n*(A n:ℝ)^(2*width n) by exact_mod_cast this
  linarith only [hc',hu]

lemma tight_of_regular (_hk : 0 < k)
    (h : G018Damped.regular d (Real.sqrt k) (fun i => (f i:ℝ))) :
    tight k d f := by
  refine ⟨fun i hi => Nat.cast_pos.mp (h.2.1 i hi),?_⟩
  intro i hi
  have hx := h.2.2 i (by omega) (i+1) (by omega)
  have hy := h.2.2 (i+2) hi (i+1) (by omega)
  have hh := mul_le_mul hx hy (by positivity) (by positivity)
  rw [← sq, mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)] at hh
  have ht := mul_pos (h.2.1 i (by omega)) (h.2.1 (i+2) hi)
  suffices 4*(f i:ℝ)*f (i+2) < (k:ℝ)*(f (i+1):ℝ)^2 by exact_mod_cast this
  linarith only [hh,ht]

theorem generic (hn : 65536 ≤ n) (he : Even n) (hs : ¬fringe n) : testAt n := by
  have hd : ¬G018Joint.danger n := fun h => hs (covers h)
  have hw : goodWindow n := Classical.byContradiction (fun h => hs ⟨hn,he,h⟩)
  obtain ⟨ha,hl⟩ := ladder_test hn he hd
  obtain ⟨h₁,h₂⟩ := disc_ok hn he hd
  exact ⟨ha,h₁,h₂,count_floor hn he hd,hl,tight_of_regular
    (by unfold width;omega) (G018RealRoots.regular hw he)⟩

def outlier (n : ℕ) := 65536 ≤ n ∧ Even n ∧ ¬testAt n
def exceptional (X : ℕ) := (range (X+1)).filter outlier

theorem exceptional_count (h : G018Pan.Line) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptional X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hX⟩ := G018RealRoots.bound h he
  refine ⟨C,hC,?_⟩
  intro X hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hX X hx)
  intro n hn
  obtain ⟨hr,hl,he,hb⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hr,Classical.byContradiction fun hs => hb (generic hl he hs)⟩

theorem finite_reduction {X : ℕ} (h : ∀ n ∈ exceptional X,
    good n ∧ G018Disc.OK n ∧ realTest n) :
    ∀ n : ℕ, 65536 ≤ n → n ≤ X → Even n → good n ∧ G018Disc.OK n ∧ realTest n := by
  intro n hn hu he
  by_cases ht : testAt n
  · exact sufficient (by omega) ht
  exact h n (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),hn,he,ht⟩)

lemma width_le (hn : 65536 ≤ n) : (width n:ℝ) ≤ 2*Real.log n := by
  have hp : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hk := bit_min hn
  have hL : (16:ℝ) ≤ Nat.log 2 n := by
    unfold width at hk;exact_mod_cast (show 16 ≤ Nat.log 2 n by omega)
  unfold width
  push_cast
  linarith only [hl,hL,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

theorem off_pan :
    ∀ᶠ n : ℕ in atTop, testAt n →
      Real.sqrt n*Real.log n^4 ≤ Goldbach.SingleN.rN n := by
  filter_upwards [eventually_ge_atTop 65536,
    G018Transfer.tiny_log (1/2) (by norm_num) (1/4) (by norm_num) 6] with n hn ht hp
  have hi : (n:ℝ) ≤ (width n:ℝ)^2*A n := by exact_mod_cast hp.2.2.2.1
  have hl := Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (width n)) (width_le hn) 2
  rw [← Real.sqrt_eq_rpow] at ht
  have hh := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg n)
  rw [← mul_assoc,mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg n)] at hh
  apply le_trans _ (G018Disc.mangoldt_lower n)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log n ^ 2)
  linarith only [hi,hh,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (A n))]

theorem eventual_test_to_pan (hc : ∀ᶠ n : ℕ in atTop, Even n → testAt n) :
    G018Pan.W := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and off_pan)
  refine ⟨1/2,le_rfl,max N 2,le_max_right ..,?_⟩
  intro n hn he
  obtain ⟨h₁,h₂⟩ := hN n ((le_max_left ..).trans hn)
  exact (G018Pan.fixed_half n).mpr (h₂ (h₁ he))

theorem pan_reduction (h : G018Pan.Line) :
    G018Pan.W ↔ ∀ᶠ n : ℕ in atTop, outlier n →
      Real.sqrt n*Real.log n^4 ≤ Goldbach.SingleN.rN n := by
  rw [G018Pan.half_iff (G018Pan.pan_control h)]
  constructor
  · intro hw
    filter_upwards [hw] with n hn ht using hn ht.2.1
  intro hx
  filter_upwards [eventually_ge_atTop 65536,hx,off_pan] with n hn ht hu he
  by_cases hk : testAt n
  · exact hu hk
  exact ht ⟨hn,he,hk⟩

end
end G018Test
#print axioms G018Test.convert_shape
#print axioms G018Test.real_part
#print axioms G018Test.disc_part
#print axioms G018Test.sufficient
#print axioms G018Test.generic
#print axioms G018Test.exceptional_count
#print axioms G018Test.finite_reduction
#print axioms G018Test.off_pan
#print axioms G018Test.eventual_test_to_pan
#print axioms G018Test.pan_reduction
