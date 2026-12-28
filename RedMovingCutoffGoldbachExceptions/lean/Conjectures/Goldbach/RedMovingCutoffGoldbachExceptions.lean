import Mathlib
import Conjectures.Goldbach.MinorArcMovingPrefixCoefficientEnergy

/-
SPDX-License-Identifier: Apache-2.0
Fourier extraction and finite sum expansion adapted from
hiddenstarinfourseaons, FiniteCircleComplementPrimePowerError (d2bf92bb0).
The measurable arcs and moving energy input are from quietsmile,
MinorArcMovingPrefixCoefficientEnergy (c4fefb95a).
-/
open Finset Filter MeasureTheory ArithmeticFunction

namespace MovingExceptional
noncomputable section

def unitI := Set.Icc (0 : ℝ) 1
def E (u : ℝ) : ℂ := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
def F (W : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ W, (vonMangoldt p : ℂ) * E ((p:ℝ)*t)

theorem Econt : Continuous E := by unfold E; fun_prop
theorem Fcont (W : Finset ℕ) : Continuous (F W) := by
  unfold F
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (Econt.comp (by fun_prop))

theorem Eadd (t u : ℝ) : E t * E u = E (t+u) := by
  unfold E
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, add_mul]
theorem orth (z : ℤ) :
    (∫ t in unitI, E ((z:ℝ)*t)) = if z = 0 then 1 else 0 := by
  unfold unitI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hz : z = 0
  · simp [hz, E]
  let c := (z:ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk : (z:ℂ) ≠ 0 := by exact_mod_cast hz
    unfold c
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have e (t : ℝ) : E ((z:ℝ)*t) = Complex.exp (c * t) := by
    unfold E c
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_exp_mul_complex hc, ite_eq_right hz]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem extract (W : Finset ℕ) (l k : ℕ) :
    (∫ t in unitI, F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)) =
      ∑ p ∈ W, if p+l = k then (vonMangoldt p:ℂ) else 0 := by
  simp only [F, sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    let z : ℤ := (p:ℤ) + l - k
    have eq (t : ℝ) :
        (vonMangoldt p:ℂ) * E ((p:ℝ)*t) * E ((l:ℝ)*t) * E (-(k:ℝ)*t) =
        (vonMangoldt p:ℂ) * E ((z:ℝ)*t) := by
      rw [mul_assoc (vonMangoldt p:ℂ), Eadd, mul_assoc, Eadd]
      unfold z
      push_cast
      ring_nf
    simp_rw [eq]
    rw [integral_const_mul, orth]
    simp only [show z = 0 ↔ p+l = k by unfold z; omega]
    split <;> simp
  · intro p _
    unfold unitI E
    apply Continuous.integrableOn_Icc
    fun_prop

theorem twist (W : Finset ℕ) (l k : ℕ) :
    Continuous (fun t => F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)) :=
  ((Fcont W).mul (Econt.comp (by fun_prop))).mul (Econt.comp (by fun_prop))

def arcs (X : ℕ) := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
  0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
  |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}

lemma arcs_measurable (X : ℕ) : MeasurableSet (arcs X) := by
  unfold arcs
  rw [Set.ofPred_and]
  apply measurableSet_Icc.inter
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun q => ?_
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | exact MeasurableSet.const _
  exact measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / q|)
    (g := fun _ : ℝ => 1/(q:ℝ)^2) (by fun_prop) measurable_const


def W (t : ℕ) := Icc 1 t
def smooth (t : ℕ) := (W t).filter Nat.Prime
def high (t : ℕ) := (W t).filter (fun j => ¬ j.Prime)

lemma coeff (A : Finset ℕ) (l n : ℕ) :
    (∫ x in unitI, F A x * E ((l:ℝ)*x) * E (-(n:ℝ)*x)) =
      if n-l ∈ A ∧ l ≤ n then (vonMangoldt (n-l):ℂ) else 0 := by
  rw [extract]
  by_cases h : n-l ∈ A
  · rw [sum_eq_single_of_mem (n-l) h]
    · simp only [h,true_and,show n-l+l=n ↔ l≤n by omega]
    · exact fun i _ hi => ite_eq_right (by omega)
  · rw [sum_eq_zero, ite_eq_right (by tauto)]
    intro i hi
    exact ite_eq_right (by intro he;apply h; rwa [show n-l=i by omega])

lemma expand (A B : Finset ℕ) (n : ℕ) :
    (∫ x in unitI, F A x * F B x * E (-(n:ℝ)*x)) =
      ∑ l ∈ B, (vonMangoldt l:ℂ) *
        (if n-l ∈ A ∧ l ≤ n then (vonMangoldt (n-l):ℂ) else 0) := by
  have eq (x : ℝ) : F A x * F B x * E (-(n:ℝ)*x) =
      ∑ l ∈ B, (vonMangoldt l:ℂ) * (F A x * E ((l:ℝ)*x) * E (-(n:ℝ)*x)) := by
    unfold F
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [eq]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun l _ => by rw [integral_const_mul, coeff]
  · exact fun l _ => (continuous_const.mul (twist A l n)).integrableOn_Icc

lemma mass {X t : ℕ} (hX : 1 ≤ X) (ht : t ≤ X) :
    (∑ l ∈ high t, vonMangoldt l) ≤ 2 * Real.sqrt X * Real.log X := by
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=X) (by exact_mod_cast hX))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) (fun _ _ _ => vonMangoldt_nonneg)
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact mem_Ioc.mpr ⟨h1,h2.trans ht⟩

lemma high_piece {X t : ℕ} (hX : 1 ≤ X) (ht : t ≤ X)
    {A : Finset ℕ} (hA : A ⊆ W t) (n : ℕ) :
    ‖∫ x in unitI, F A x * F (high t) x * E (-(n:ℝ)*x)‖ ≤
       2 * Real.sqrt X * Real.log X * Real.log X := by
  have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  rw [expand]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ high t, vonMangoldt l * Real.log X := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      split
      · rename_i hh
        obtain ⟨h1,h2⟩ := mem_Icc.mp (hA hh.1)
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < n-l from h1))
          (by exact_mod_cast h2.trans ht))
      · simpa using hl
    _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (mass hX ht) hl

-- The prime-prime term has zero Fourier coefficient at a missed target.
lemma whole {X t n : ℕ} (hX : 1 ≤ X) (ht : t ≤ X)
    (hn : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) :
    ‖∫ x in unitI, (F (W t) x)^2 * E (-(n:ℝ)*x)‖ ≤
      4 * Real.sqrt X * (Real.log X)^2 := by
  have zero : (∫ x in unitI, F (smooth t) x * F (smooth t) x * E (-(n:ℝ)*x)) = 0 := by
    rw [expand]
    apply sum_eq_zero
    intro l hl
    rw [ite_eq_right, mul_zero]
    rintro ⟨hmem,hln⟩
    exact hn ⟨n-l,l,(mem_filter.mp hmem).2,(mem_filter.mp hl).2,Nat.sub_add_cancel hln⟩
  have decomp (x : ℝ) : (F (W t) x)^2 * E (-(n:ℝ)*x) =
      F (W t) x * F (high t) x * E (-(n:ℝ)*x) +
      F (smooth t) x * F (high t) x * E (-(n:ℝ)*x) +
      F (smooth t) x * F (smooth t) x * E (-(n:ℝ)*x) := by
    have eq : F (W t) x = F (smooth t) x + F (high t) x := by
      unfold F smooth high
      rw [sum_filter_add_sum_filter_not]
    rw [eq]
    ring
  have integr (A B : Finset ℕ) :
      IntegrableOn (fun x => F A x * F B x * E (-(n:ℝ)*x)) unitI :=
    (((Fcont A).mul (Fcont B)).mul (Econt.comp (by fun_prop))).integrableOn_Icc
  simp_rw [decomp]
  rw [integral_add (f := fun x => F (W t) x * F (high t) x * E (-(n:ℝ)*x) + F (smooth t) x * F (high t) x * E (-(n:ℝ)*x)) ((integr _ _).add (integr _ _)) (integr _ _),
    integral_add (integr _ _) (integr _ _), zero, add_zero]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (high_piece hX ht (A:=W t) (Subset.refl _) n)
    (high_piece hX ht (A:=smooth t) (filter_subset _ _) n)).trans ?_
  exact le_of_eq (by ring)

lemma small {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt X * (Real.log X)^2 ≤ γ * X / 2 := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (2:ℕ) (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : 0 < γ / 8)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlim] with X h
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  calc
    _ ≤ 4 * Real.sqrt X * (γ / 8 * Real.sqrt X) := by gcongr
    _ = γ * X / 2 := by
      rw [show 4 * Real.sqrt X * (γ / 8 * Real.sqrt X) =
        γ * (Real.sqrt X)^2 / 2 by ring, Real.sq_sqrt (by positivity)]

lemma transfer {X t n : ℕ} {γ : ℝ} (hX : 1 ≤ X) (ht : t ≤ X)
    (hsmall : 4 * Real.sqrt X * (Real.log X)^2 ≤ γ * X / 2)
    (hn : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)
    (hc : γ * X ≤ (∫ x in unitI \ arcs X, (F (W t) x)^2 * E (-(n:ℝ)*x)).re) :
    γ * X / 2 ≤ ‖∫ x in arcs X, (F (W t) x)^2 * E (-(n:ℝ)*x)‖ := by
  let f := fun x : ℝ => (F (W t) x)^2 * E (-(n:ℝ)*x)
  have hi : IntegrableOn f unitI :=
    (((Fcont _).pow 2).mul (Econt.comp (by fun_prop))).integrableOn_Icc
  have ha : arcs X ⊆ unitI := fun _ h => h.1
  rw [setIntegral_sdiff (arcs_measurable X) hi ha, Complex.sub_re] at hc
  have h1 := (Complex.re_le_norm _).trans ((whole hX ht hn).trans hsmall)
  have h2 := Complex.re_le_norm (-(∫ x in arcs X, f x))
  rw [Complex.neg_re, norm_neg] at h2
  change γ * X / 2 ≤ ‖∫ x in arcs X, f x‖
  change γ * X ≤ (∫ x in unitI, f x).re - (∫ x in arcs X, f x).re at hc
  change (∫ x in unitI, f x).re ≤ γ * X / 2 at h1
  linarith only [hc,h1,h2]

end
end MovingExceptional

open MovingExceptional in
theorem Conjectures.Goldbach.RedMovingCutoffGoldbachExceptions : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let S := fun (t : ℕ) (x : ℝ) => ∑ j ∈ Finset.Icc 1 t,
      (ArithmeticFunction.vonMangoldt j : ℂ)*e (j*x)
    ∃ K : ℝ, 0 < K ∧ ∀ γ : ℝ, 0 < γ → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let U := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
        0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
        |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}

      let V := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ x ∉ U}
      let B := (Finset.Icc 1 X).filter fun n =>
        X ≤ 2*n ∧ Even n ∧
        (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧
        ∃ t ∈ Finset.Icc 1 X, X ≤ 2*t ∧
          γ*X ≤ (∫ x in V, (S t x)^2 * e (-(n:ℝ)*x)).re
      (B.card:ℝ)*γ^2 ≤ K*(X:ℝ)^(3/5:ℝ)*Real.log X^12) := by
  have energy := Conjectures.Goldbach.MinorArcMovingPrefixCoefficientEnergy
  classical
  intro e S
  obtain ⟨C,hC,X₁,hbound⟩ := energy
  refine ⟨4*C, by positivity, ?_⟩
  intro γ hg
  obtain ⟨X₂,hsmall⟩ := eventually_atTop.mp (small hg)
  refine ⟨max 1 (max X₁ X₂), ?_⟩
  intro X hx U V B
  obtain ⟨hX,hx'⟩ := max_le_iff.mp hx
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx'
  -- Each exceptional frequency may choose a separate cutoff.
  have unpack {s : Finset ℕ} {pred : ℕ → Prop} {dec : DecidablePred pred}
      {n : ℕ} (hmem : n ∈ @Finset.filter ℕ pred dec s) : n ∈ s ∧ pred n := by
    let _ := dec
    exact Finset.mem_filter.mp hmem
  have chooseT (n : ℕ) (hn : n ∈ B) :
      ∃ t : ℕ, X ≤ 2*t ∧ t ≤ X ∧
        γ * X / 2 ≤ ‖∫ x in U, (S t x)^2 * e (-(n:ℝ)*x)‖ := by
    obtain ⟨_, _, _, hmiss, t, ht, ht', he⟩ := unpack hn
    obtain ⟨_, htX⟩ := mem_Icc.mp ht
    exact ⟨t,ht',htX,transfer hX htX (hsmall X h2) hmiss he⟩
  choose! t ht using chooseT
  let ι : ℕ → ℤ := fun n => n
  have hinj : Function.Injective ι := Int.ofNat_injective
  have valid : ∀ z ∈ B.image ι, X ≤ 2*t z.toNat ∧ t z.toNat ≤ X := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact ⟨(ht n hn).1, (ht n hn).2.1⟩
  have h := hbound X h1 (B.image ι) (fun z => t z.toNat) valid
  rw [sum_image hinj.injOn] at h
  have est : (B.card : ℝ) * (γ * X / 2)^2 ≤ C * (X:ℝ)^(13/5:ℝ) * Real.log X^12 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) h
    intro n hn
    have hcast : ((ι n:ℤ):ℝ) = (n:ℝ) := by simp [ι]
    rw [hcast]
    exact pow_le_pow_left₀ (by positivity) (ht n hn).2.2 _
  have hpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hX)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (X:ℝ)^2 by positivity)
  have hp : (X:ℝ)^(13/5:ℝ) = (X:ℝ)^(3/5:ℝ) * (X:ℝ)^2 := by
    rw [show (13/5:ℝ) = 3/5 + (2:ℕ) by norm_num, Real.rpow_add hpos, Real.rpow_natCast]
  rw [hp] at est
  linarith only [est]
