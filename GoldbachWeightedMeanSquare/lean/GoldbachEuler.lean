import GoldbachMean
import EulerCert

/-!
Normalization of the Goldbach singular product and sharp rational
bounds by direct evaluation through 4096 and a telescoping estimate.
The mean square application uses the Dirichlet GRH parameter only
through GoldbachMean. New formalization by OpenAI GPT-6 with Codex.
-/
namespace G018Mean
open Finset Filter GoldbachDensity Goldbach.SingleN
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {P Q n X : ℕ} {ε : ℝ}

/-! Pass to the singular series normalization in the GN45 colored-ladder problem.
OpenAI GPT-6 with Codex. -/
def localRatio (p : ℕ) := 1+1/((p:ℝ)-2)
def shape (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), localRatio p

lemma factor_local {p : ℕ} (hp : p.Prime) (he : Even n) :
    1+localTerm n p = (1+localTerm 2 p) *
      (if p ∣ n ∧ 2 < p then localRatio p else 1) := by
  by_cases h₂ : p = 2
  · subst p
    simp [localTerm,even_iff_two_dvd.mp he]
  have h₂' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
  have hn : ¬ p ∣ 2 := fun h => (not_le.mpr h₂') (Nat.le_of_dvd (by decide) h)
  by_cases hd : p ∣ n
  · have hr : (2:ℝ) < p := by exact_mod_cast h₂'
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    simp only [localTerm,ite_eq_right hn,hd,h₂',and_self,ite_true,localRatio]
    field_simp
    ring
  · simp [localTerm,hd,hn]

theorem ratio_finite (hn : 0 < n) (he : Even n) (hle : n ≤ P) :
    finiteS n P = finiteS 2 P *
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), localRatio p := by
  have hi : (primesThrough P).filter (fun p => p ∣ n ∧ 2 < p) =
      n.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [primesThrough,mem_filter,mem_range,Nat.mem_primeFactors]
    have hps : p ∣ n → p < P+1 := fun hd => Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hle)
    have hn' := hn.ne'
    tauto
  unfold finiteS
  rw [← hi,Finset.prod_filter,← prod_mul_distrib]
  exact prod_congr rfl fun _ hp => factor_local (mem_filter.mp hp).2 he

theorem ratio_limit (hn : 0 < n) (he : Even n) :
    singular n = singular 2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), localRatio p := by
  refine tendsto_nhds_unique_of_eventuallyEq (euler_limit hn)
    ((euler_limit (by decide : 0 < 2)).mul_const _) ?_
  filter_upwards [eventually_ge_atTop n] with P h using ratio_finite hn he h

theorem ratio (hn : 0 < n) (he : Even n) :
    singular n = singular 2 * (if 3 ∣ n then 2 else 1) * shape n := by
  have h₄ : ¬Nat.Prime 4 := by decide
  rw [ratio_limit hn he,mul_assoc]
  congr 1
  have hm : n.primeFactors.filter (fun p => 2 < p) \ {3} =
      n.primeFactors.filter (fun p => 5 ≤ p) := by
    ext p
    simp only [Finset.mem_sdiff,mem_filter,mem_singleton,Nat.mem_primeFactors]
    have hne : p.Prime → p ≠ 4 := by rintro hp rfl;contradiction
    constructor
    · intro h
      exact ⟨h.1.1,by have := hne h.1.1.1;omega⟩
    · intro h
      exact ⟨⟨h.1,by omega⟩,by omega⟩
  by_cases h : 3 ∣ n
  · rw [prod_eq_mul_prod_sdiff_singleton 3 _ (by
      intro hu
      exact False.elim (hu (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨by decide,h,hn.ne'⟩,by decide⟩))),hm,ite_eq_left h]
    norm_num [shape,localRatio]
  · have hx : 3 ∉ n.primeFactors.filter (fun p => 2 < p) := fun ha =>
      h (Nat.mem_primeFactors.mp (mem_filter.mp ha).1).2.1
    have eq : n.primeFactors.filter (fun p => 2 < p) =
        n.primeFactors.filter (fun p => 5 ≤ p) := by
      rw [← hm];ext p
      simp only [Finset.mem_sdiff,mem_singleton]
      exact ⟨fun ha => ⟨ha,by rintro rfl;contradiction⟩,fun ha => ha.1⟩
    rw [eq,ite_eq_right h,one_mul]
    rfl

lemma primeTo4096_iff {p : ℕ} (hp : p ≤ 4096) : primeTo4096 p = true ↔ p.Prime := by
  unfold primeTo4096
  split_ifs with h
  · simp
  rw [decide_eq_true_eq,show fac64 = Nat.factorial 64 by decide +kernel]
  constructor
  · intro hg
    by_contra hn
    have hm := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have hl : p.minFac ≤ 64 := by
      by_contra! hh
      nlinarith
    have hp' := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp'.pos hl)
    exact hp'.not_dvd_one (hg ▸ hd)
  intro hpr
  exact Nat.coprime_iff_gcd_eq_one.mp (hpr.coprime_iff_not_dvd.mpr
    (fun d => h (hpr.dvd_factorial.mp d)))

lemma term_frac (p : ℕ) (h : p ≤ 4096) :
    0 < (fracPt p).2 ∧
    (if p.Prime then 1+localTerm 2 p else 1) * (fracPt p).2 = ((fracPt p).1:ℝ) := by
  by_cases h₂ : p=2
  · subst p;norm_num [fracPt,localTerm]
  by_cases hp : p.Prime
  · have hh : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
    have hn : ¬p ∣ 2 := fun h => (not_le.mpr hh) (Nat.le_of_dvd (by decide) h)
    have hl : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
    have hx : (2:ℝ) < p := by exact_mod_cast hh
    have hx' : (p:ℝ)-1 ≠ 0 := by linarith
    simp only [fracPt,ite_eq_right h₂,primeTo4096_iff h,ite_eq_left hp,localTerm,ite_eq_right hn]
    refine ⟨hl,?_⟩
    rw [Nat.cast_sub hl,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    field_simp
    ring
  · simp [hp,fracPt,h₂,primeTo4096_iff h]

lemma finite_succ (n t : ℕ) : finiteS n (t+1) =
    finiteS n t * (if (t+1).Prime then 1+localTerm n (t+1) else 1) := by
  unfold finiteS primesThrough
  simp only [prod_filter,prod_range_succ]

lemma tree_eq (t b : ℕ) (h : b+2^t ≤ 4096) :
    0 < (tree b t).2 ∧
    finiteS 2 (b+2^t) * (tree b t).2 = finiteS 2 b * (tree b t).1 := by
  induction t generalizing b with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨hp,he⟩ := term_frac (b+1) h
    rw [tree,pow_zero,finite_succ,mul_assoc,he]
    exact ⟨hp,rfl⟩
  | succ t ih =>
    rw [pow_succ] at h
    obtain ⟨h₁,e₁⟩ := ih b (by omega)
    obtain ⟨h₂,e₂⟩ := ih (b+2^t) (by omega)
    rw [tree]
    dsimp only
    refine ⟨Nat.mul_pos h₁ h₂,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,pow_succ,show b+2^t*2=b+2^t+2^t by omega,
      mul_comm ((tree b t).2:ℝ),← mul_assoc,e₂,mul_right_comm,e₁,mul_assoc]

lemma frac_eq : 0 < pair.2 ∧ finiteS 2 4096 * pair.2 = (pair.1:ℝ) := by
  have h := tree_eq 12 0 (by decide)
  have h₀ : finiteS 2 0 = 1 := by norm_num [finiteS,primesThrough,prod_filter]
  rw [h₀,one_mul] at h
  exact h

lemma cert_real :
    1.320035 * (4096:ℝ)/(4096-1) ≤ finiteS 2 4096 ∧
    finiteS 2 4096 ≤ 1.320359 := by
  obtain ⟨hl,hu⟩ := cert
  let p := pair
  have hl' : 1320035 * (p.2:ℝ) * 4096 < 1000000 * (p.1:ℝ) * 4095 := by exact_mod_cast hl
  have hu' : 1000000 * (p.1:ℝ) < 1320359 * (p.2:ℝ) := by exact_mod_cast hu
  have hp : 0 < (p.2:ℝ) := Nat.cast_pos.mpr frac_eq.1
  have ht : finiteS 2 4096 * (p.2:ℝ) = p.1 := frac_eq.2
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith

lemma factor_bounds (h : 4096 ≤ P) :
    1-1/(P:ℝ)^2 ≤ (if (P+1).Prime then 1+localTerm 2 (P+1) else 1) ∧
    (if (P+1).Prime then 1+localTerm 2 (P+1) else 1) ≤ 1 := by
  have hd : ¬(P+1) ∣ 2 := fun hn => (not_le.mpr (by omega)) (Nat.le_of_dvd (by decide) hn)
  have hi : 0 ≤ 1/(P:ℝ)^2 := by positivity
  split
  · rw [localTerm,ite_eq_right hd,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_div]
    constructor <;> linarith
  constructor <;> linarith

theorem product_bracket (h : 4096 ≤ P) :
    1.320035 * (P:ℝ)/(P-1:ℝ) ≤ finiteS 2 P ∧ finiteS 2 P ≤ 1.320359 := by
  induction P,h using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using cert_real
  | succ p hp ih =>
    have hr : 4096 ≤ (p:ℝ) := by exact_mod_cast hp
    have hd : (0:ℝ) < p-1 := by linarith
    have hp' : (0:ℝ) < p := by linarith
    have hl : 0 ≤ 1.320035 * (p:ℝ)/(p-1:ℝ) := by positivity
    have hn : 0 ≤ 1-1/(p:ℝ)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [finite_succ]
    constructor
    · refine le_trans ?_ (mul_le_mul ih.1 (factor_bounds hp).1 hn (hl.trans ih.1))
      push_cast
      rw [add_sub_cancel_right]
      apply le_of_eq
      field_simp
      ring
    exact (mul_le_of_le_one_right (hl.trans ih.1) (factor_bounds hp).2).trans ih.2

theorem bracket : 1.320035 ≤ singular 2 ∧ singular 2 ≤ 1.320359 := by
  constructor
  · apply ge_of_tendsto (euler_limit (by decide : 0 < 2))
    filter_upwards [eventually_ge_atTop 4096] with P hp
    refine le_trans ?_ (product_bracket hp).1
    have hr : 4096 ≤ (P:ℝ) := by exact_mod_cast hp
    apply (le_div_iff₀ (by linarith : 0 < (P:ℝ)-1)).mpr
    linarith
  apply le_of_tendsto (euler_limit (by decide : 0 < 2))
  filter_upwards [eventually_ge_atTop 4096] with P hp using (product_bracket hp).2

lemma range_eq (m : ℕ) : Ico 1 m = Icc 1 (m-1) := by
  ext i
  simp only [mem_Ico,mem_Icc]
  omega

def auxiliary (s : ℕ → ℝ) (a : ℝ) :=
  0 < a ∧ 1/2 ≤ s 2 ∧
    (∀ m : ℕ, 0 < m → Even m → s m = s 2 * (if 3 ∣ m then 2 else 1) *
      ∏ p ∈ m.primeFactors.filter (fun p => 5 ≤ p), (1 + 1 / ((p:ℝ)-2))) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ x : ℕ, 2 ≤ x →
      ∑ m ∈ Finset.Ioc x (2*x),
        ((∑ i ∈ Finset.Ico 1 m, ArithmeticFunction.vonMangoldt i *
          ArithmeticFunction.vonMangoldt (m-i)) - (m:ℝ)*s m)^2 ≤ B * (x:ℝ)^(2+a))

theorem dyadic_input (hgrh : G018Pan.Line) (he : 0 < ε) :
    auxiliary singular (1/2+ε) := by
  refine ⟨by positivity,by linarith only [bracket.1],fun _ h₁ h₂ => ratio h₁ h₂,?_⟩
  obtain ⟨C,hC,h⟩ := mean_bound hgrh he
  refine ⟨C*2^(5/2+ε),by positivity,?_⟩
  intro x hx
  have hv := h (2*x) (by omega)
  have hh : ∑ m ∈ Ioc x (2*x), err m^2 ≤ ∑ m ∈ Icc 1 (2*x), err m^2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega,(mem_Ioc.mp hi).2⟩
    · exact fun _ _ _ => sq_nonneg _
  have ht := hh.trans hv
  rw [show (2+(1/2+ε):ℝ)=5/2+ε by ring, mul_assoc, ← Real.mul_rpow (by norm_num)
    (by positivity)]
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  convert ht using 1
  apply sum_congr rfl
  intro m hm
  rw [range_eq,err,rN,mainTerm,mul_comm (singular m)]

end
end G018Mean
#print axioms G018Mean.ratio_finite
#print axioms G018Mean.ratio_limit
#print axioms G018Mean.ratio
#print axioms G018Mean.primeTo4096_iff
#print axioms G018Mean.term_frac
#print axioms G018Mean.tree_eq
#print axioms G018Mean.frac_eq
#print axioms G018Mean.cert_real
#print axioms G018Mean.bracket
#print axioms G018Mean.dyadic_input
