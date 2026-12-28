import HeckeGlobalTransfer

/-! The remaining analytic input in angle coordinates, in the normalization
of Theorem 1.1 (1.3) of Jesse Thorner, arXiv:2002.10450.
The discriminant form has weight 12, trivial character, level 1. No
equidistribution in arithmetic progressions is used in this implication.
OpenAI GPT-6 via Codex. -/
namespace G018Shadow
open Filter Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def stMass (a b : ℝ) := (2/Real.pi) * ∫ x in a..b, (Real.sin x)^2
def angleSet (n : ℕ) (a b : ℝ) := (range (n+1)).filter (fun p =>
  Nat.Prime p ∧ a ≤ Real.arccos (node p) ∧ Real.arccos (node p) ≤ b)

def AngleLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
    |((angleSet n a b).card:ℝ) - stMass a b * n.primeCounting| ≤
      C*n.primeCounting*Real.log (12*Real.log n)/Real.sqrt (Real.log n)

lemma short_mass {l u : ℝ} (hl : -1 ≤ l) (hu : u ≤ 1) (h : l ≤ u) :
    stMass (Real.arccos u) (Real.arccos l) ≤ u-l := by
  have ht := Real.arccos_le_arccos h
  have hs : (∫ y in Real.arccos u..Real.arccos l, Real.sin y ^ 2) ≤
      ∫ y in Real.arccos u..Real.arccos l, Real.sin y := by
    apply intervalIntegral.integral_mono_on ht
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
      (Real.continuous_sin.intervalIntegrable _ _)
    intro x hx
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi ((Real.arccos_nonneg _).trans hx.1)
      (hx.2.trans (Real.arccos_le_pi _))
    rw [sq]
    exact mul_le_of_le_one_right hn (Real.sin_le_one _)
  rw [integral_sin,Real.cos_arccos (hl.trans h) hu,Real.cos_arccos hl (h.trans hu)] at hs
  have hp : 2/Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2/Real.pi by positivity)).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr h) hp)

theorem global_of_angles (hd : Deligne) (h : AngleLaw) : GlobalST := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 3,h] with n hn he
  intro l u hlu
  let a := max (-1) l
  let b := min 1 u
  have hl : l ≤ a := le_max_right _ _
  have hu : b ≤ u := min_le_right _ _
  have hh : interval n l u ⊆ angleSet n (Real.arccos b) (Real.arccos a) := by
    intro p hp
    obtain ⟨hi,hp,hlp,hpu⟩ := mem_filter.mp hp
    have hx := abs_le.mp (node_le hd hp)
    exact mem_filter.mpr ⟨hi,hp,Real.arccos_le_arccos (le_min hx.2 hpu),
      Real.arccos_le_arccos (max_le hx.1 hlp)⟩
  by_cases hab : a ≤ b
  · have hv := he _ _ (Real.arccos_nonneg b) (Real.arccos_le_arccos hab) (Real.arccos_le_pi a)
    have hw := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hh)
    have ht := (short_mass (le_max_left ..) (min_le_left ..) hab).trans
      (sub_le_sub hu hl)
    change stMass (Real.arccos b) (Real.arccos a) ≤ u-l at ht
    refine hw.trans ((sub_le_iff_le_add'.mp (abs_le.mp hv).2).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n.primeCounting))
      le_rfl).trans ?_
    apply le_of_eq
    ring
  · have hx : interval n l u = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨p,hp⟩
      obtain ⟨_,hp,hlp,hpu⟩ := mem_filter.mp hp
      have hv := abs_le.mp (node_le hd hp)
      exact hab ((max_le hv.1 hlp).trans (le_min hv.2 hpu))
    rw [hx,card_empty,Nat.cast_zero]
    have hr : (3:ℝ)≤n := by exact_mod_cast hn
    have hl₁ : 1 ≤ Real.log n :=
      (show 1 ≤ Real.log 3 by linarith only [Real.log_three_gt_d9]).trans
        (Real.log_le_log (by norm_num) hr)
    have hg := Real.log_nonneg (show 1 ≤ 12*Real.log n by linarith)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sub_nonneg.mpr hlu)
      (div_nonneg (mul_nonneg hC.le hg) (Real.sqrt_nonneg _)))

end
end G018Shadow
#print axioms G018Shadow.short_mass
#print axioms G018Shadow.global_of_angles

/- Two proof parameters are verbatim copies of the statement types of the
verified BMOR and Deligne results. Their SHA-256 hashes were compared with
the official import index. The third, analytic input stays explicit. -/
theorem G018Shadow.to_task
  (hB : (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x))
  (hD : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (p : ℕ), Nat.Prime p →
  (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11))
  (hS : G018Shadow.AngleLaw) :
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
  G018Shadow.from_three_inputs hB hD (G018Shadow.global_of_angles hD hS)

#print axioms G018Shadow.to_task
