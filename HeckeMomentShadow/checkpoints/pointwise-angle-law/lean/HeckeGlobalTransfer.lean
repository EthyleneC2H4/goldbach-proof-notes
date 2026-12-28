import HeckeShadowCorrection

/-! Uniform interval upper bounds for the untwisted Sato--Tate distribution
suffice. The theorem used on paper is J. Thorner, Effective forms of the
Sato--Tate conjecture, Thm 1.1, (1.3), arXiv:2002.10450. The input kept
explicit below is the upper half, in the coordinate x = cos θ.
Its use is over all primes, with no restriction to a progression. -/
namespace G018Shadow
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C : ℝ} {n t : ℕ}

def interval (n : ℕ) (l u : ℝ) :=
  (range (n+1)).filter fun p => p.Prime ∧ l ≤ node p ∧ node p ≤ u

def GlobalST : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ l u : ℝ, l ≤ u →
    ((interval n l u).card:ℝ) ≤ n.primeCounting *
      ((u-l)+C*Real.log (12*Real.log n)/Real.sqrt (Real.log n))

lemma pi_upper :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting:ℝ) * Real.log n ≤ 4*n := by
  have hh := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually hh] with n hn he
  have hp : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hl := Real.log_pos hp
  have hs : |Real.log n^(1:ℝ)| ≤ 1*|(n:ℝ)^(1/2:ℝ)| := he
  rw [Real.rpow_one,one_mul,← Real.sqrt_eq_rpow,abs_of_pos hl,abs_of_nonneg
    (Real.sqrt_nonneg (n:ℝ))] at hs
  have ht := Chebyshev.pi_le_log4_mul_div hp
  rw [Nat.floor_natCast,Real.log_sqrt (Nat.cast_nonneg n)] at ht
  have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.log n / 2 by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at hv
  have hl4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hu := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hu
  linarith only [hv,hu,mul_le_mul_of_nonneg_right hl4 (Nat.cast_nonneg (α:=ℝ) n)]

lemma error_small (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, 4*(2+C*Real.log (12*Real.log n)) ≤ height n := by
  have hu : Tendsto (fun n : ℕ => Real.sqrt (height n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp height_top)
  filter_upwards [height_top.eventually_ge_atTop 16,hu.eventually_ge_atTop (120*C+8)]
    with n hn hq
  let t := height n
  have hp : (16:ℝ) ≤ t := by exact_mod_cast hn
  have ht : 0 < (t:ℝ) := by linarith
  have h1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by linarith)
  have h0 := (height_bounds n).1
  have hx : 0 < Real.log n := lt_of_lt_of_le (by positivity : 0 < (t:ℝ)^8) h0
  have hh : 12*Real.log n ≤ 12*(2*t:ℝ)^8 := by
    have he : Real.log n < ((t:ℝ)+1)^8 := (height_bounds n).2
    exact mul_le_mul_of_nonneg_left (he.le.trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by norm_num)
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (show (12:ℝ)≠0 by norm_num) (show ((2:ℝ)*t)^8≠0 by positivity),
    Real.log_pow,Real.log_mul (by norm_num) ht.ne',Nat.cast_ofNat] at hl
  have hv := Real.log_le_rpow_div ht.le (show (0:ℝ)<1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hv
  have hz : Real.log 12 ≤ 3 := by
    rw [show (12:ℝ)=3*2^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_three_lt_d9,Real.log_two_lt_d9]
  have hy : Real.log (12*Real.log n) ≤ 30*Real.sqrt t := by
    linarith only [h1,hl,hv,hz,Real.log_two_lt_d9]
  have hw := mul_le_mul_of_nonneg_right (show 120*C+8 ≤ Real.sqrt t from hq)
    (Real.sqrt_nonneg (t:ℝ))
  rw [Real.mul_self_sqrt ht.le] at hw
  change _ ≤ (t:ℝ)
  linarith only [hw,h1,mul_le_mul_of_nonneg_left hy hC.le]

theorem crowd_of_st (h : GlobalST) :
    ∀ᶠ n : ℕ in atTop, crowd n := by
  obtain ⟨C,hC,hst⟩ := h
  filter_upwards [height_top.eventually_ge_atTop 2,error_small hC,pi_upper,hst] with n hn ht hp hu
  intro z
  let t := height n
  have hr : (2:ℝ) ≤ t := by exact_mod_cast hn
  have hpos : 0 < (t:ℝ) := by linarith
  have hd : 0 < sep t := by unfold sep;positivity
  let S := (range (n+1)).filter fun p => Nat.Prime p ∧ |node p-z| < sep t
  have hi : S ⊆ interval n (z-sep t) (z+sep t) := by
    intro p ha
    obtain ⟨hm,hq,hz⟩ := mem_filter.mp ha
    rw [abs_lt] at hz
    exact mem_filter.mpr ⟨hm,hq,by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hi)
  have hx := hv.trans (hu _ _ (by linarith))
  have hl : (t:ℝ)^8 ≤ Real.log n := (height_bounds n).1
  have h₁ : (t:ℝ)^4 ≤ Real.sqrt (Real.log n) := Real.le_sqrt_of_sq_le
    (by rw [← pow_mul];exact hl)
  have h₂ : (1:ℝ) ≤ Real.log n := (one_le_pow₀ (show 1≤(t:ℝ) by linarith) (n:=8)).trans hl
  have h₃ : 0 ≤ C*Real.log (12*Real.log n) :=
    mul_nonneg hC.le (Real.log_nonneg (by linarith))
  have hx' : (S.card:ℝ) ≤ n.primeCounting *
      ((2+C*Real.log (12*Real.log n))/(t:ℝ)^4) := by
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [add_div]
    have he : z+sep t-(z-sep t) = 2/(t:ℝ)^4 := by unfold sep;ring
    rw [he]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left h₃ (by positivity) h₁)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hx'
  have hg := mul_le_mul_of_nonneg_left (show 4*(2+C*Real.log (12*Real.log n)) ≤ (t:ℝ) from ht)
    (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting n))
  have hg' : 4*S.card*(t:ℝ)^4 ≤ n.primeCounting*(t:ℝ) := by linarith only [hx',hg]
  have hw : (n.primeCounting:ℝ)*(t:ℝ)^8 ≤ 4*n :=
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans hp
  suffices (S.card:ℝ)*(t:ℝ)^11 ≤ n by exact_mod_cast this
  linarith only [hw,mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ (t:ℝ)^7)]

theorem from_st (H : SmallAP) (hd : Deligne) (h : GlobalST) :
    ∀ᶠ n : ℕ in atTop, Even n →
      matched node (fun p => Real.log p) n (rank (height n)) (central n) (5/2) :=
  sparse_global H hd (crowd_of_st h)

end
end G018Shadow

#print axioms G018Shadow.pi_upper
#print axioms G018Shadow.error_small
#print axioms G018Shadow.crowd_of_st
#print axioms G018Shadow.from_st

theorem G018Shadow.from_three_inputs (H : G018Shadow.SmallAP) (hd : G018Shadow.Deligne)
    (h : G018Shadow.GlobalST) :
    (by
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
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) :=
  G018Shadow.shadow_of_global H hd (G018Shadow.crowd_of_st h)

#print axioms G018Shadow.from_three_inputs
