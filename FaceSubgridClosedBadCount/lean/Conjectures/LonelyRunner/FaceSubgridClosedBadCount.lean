import Mathlib

open Finset

private noncomputable def lrGrid (d : ℕ) (a : ℝ) (j : Fin d) : ℝ :=
  Int.fract (a + (j.val : ℝ) / (d : ℝ))

private lemma lr_unique {d : ℕ} (i j : Fin d)
    (h : (d : ℤ) ∣ (i.val : ℤ) - j.val) : i = j := by
  apply Fin.ext
  by_contra hn
  have hpos : 0 < ((i.val : ℤ) - j.val).natAbs := by omega
  have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp h)
  omega

private lemma lr_grid_inj {d : ℕ} (hd : 0 < d) (a : ℝ) :
    Function.Injective (lrGrid d a) := by
  intro i j hij
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hij
  apply lr_unique
  refine ⟨z, ?_⟩
  have h : (i.val : ℝ) - j.val = (d : ℝ) * z := by
    field_simp at hz
    linarith
  exact_mod_cast h

-- A signed numerator is reduced using Euclidean division, also for negative speeds.
private def lrResidue {d : ℕ} (hd : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x % (d : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < (d : ℤ) by exact_mod_cast hd)
    omega⟩

private lemma lr_residue_dvd {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (d : ℤ) ∣ x - ((lrResidue hd x).val : ℤ) := by
  refine ⟨x / (d : ℤ), ?_⟩
  dsimp [lrResidue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (d : ℤ) ≠ 0))]
  linarith only [Int.emod_add_mul_ediv x (d : ℤ)]

private lemma lr_permute {d : ℕ} (hd : 0 < d) (u : ℤ) (hu : IsCoprime (d : ℤ) u) :
    Function.Bijective (fun j : Fin d => lrResidue hd (u * (j.val : ℤ))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i j hij
  have hi := lr_residue_dvd hd (u * (i.val : ℤ))
  have hj := lr_residue_dvd hd (u * (j.val : ℤ))
  dsimp only at hij
  rw [hij] at hi
  apply lr_unique
  apply hu.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hi hj

-- Write the full time index as d times a block number plus its residue.
private lemma lr_count {h c d : ℕ} (hd : 0 < d) (hcd : h = c * d)
    (a : ℝ) (u : ℤ) (hu : IsCoprime (d : ℤ) u)
    (W : ℝ → Prop) [DecidablePred W] :
    (univ.filter (fun k : Fin h =>
        W (Int.fract (a + (u : ℝ) * k.val / (d : ℝ))))).card =
      c * (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
  subst h
  let e : Fin d ≃ Fin d := Equiv.ofBijective _ (lr_permute hd u hu)
  have step (i : Fin c) (j : Fin d) :
      Int.fract (a + (u : ℝ) * (finProdFinEquiv (i, j)).val / (d : ℝ)) =
        lrGrid d a (e j) := by
    have hz : (d : ℤ) ∣ u * (j.val : ℤ) - ((e j).val : ℤ) := lr_residue_dvd hd _
    obtain ⟨n, hn⟩ := hz
    have hreal : (u : ℝ) * j.val - (e j).val = (d : ℝ) * n := by exact_mod_cast hn
    apply Int.fract_eq_fract.mpr
    refine ⟨n + u * i.val, ?_⟩
    rw [finProdFinEquiv_apply_val]
    push_cast
    field_simp
    linarith only [hreal]
  rw [Finset.card_filter, ← Equiv.sum_comp (finProdFinEquiv (m := c) (n := d)),
    Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin c, (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_filter]
      apply Fintype.sum_equiv e
      intro j
      rw [step]
    _ = _ := by simp

-- Lift the closed arc across zero to one interval of length d/10 on the integer line.
private lemma lr_arc {d : ℕ} (hd : 0 < d) (a : ℝ) :
    (univ.filter (fun j : Fin d =>
      lrGrid d a j ≤ 1 / 20 ∨ 19 / 20 ≤ lrGrid d a j)).card ≤ d / 10 + 1 := by
  let x : Fin d → ℝ := fun j => a + (j.val : ℝ) / (d : ℝ)
  let z : Fin d → ℤ := fun j =>
    if Int.fract (x j) ≤ 1 / 20 then ⌊x j⌋ else ⌊x j⌋ + 1
  let J : Fin d → ℤ := fun j => (j.val : ℤ) - (d : ℤ) * z j
  let lo : ℝ := (-1 / 20 - a) * (d : ℝ)
  let hi : ℝ := (1 / 20 - a) * (d : ℝ)
  have bound : (Finset.Icc ⌈lo⌉ ⌊hi⌋).card ≤ d / 10 + 1 := by
    have hreal : 10 * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
      have heq : 10 * (hi - lo) = (d : ℝ) := by dsimp [hi, lo]; ring
      linarith only [Int.floor_le hi, Int.le_ceil lo, heq]
    have hz : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by exact_mod_cast hreal
    rw [Int.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn J ?_ ?_) bound
  · intro j hj
    have hj' : Int.fract (x j) ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract (x j) :=
      (Finset.mem_filter.mp hj).2
    have hcent : -1 / 20 ≤ x j - (z j : ℝ) ∧ x j - (z j : ℝ) ≤ 1 / 20 := by
      dsimp only [z]
      split
      · rename_i h
        change -1 / 20 ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ 1 / 20
        exact ⟨le_trans (by norm_num) (Int.fract_nonneg _), h⟩
      · rename_i h
        have h1 := hj'.resolve_left h
        have h2 := Int.fract_lt_one (x j)
        unfold Int.fract at h1 h2
        push_cast
        constructor <;> linarith only [h1, h2]
    have hx : (x j - (z j : ℝ)) * d = a * d + (J j : ℝ) := by
      dsimp [x, J]
      push_cast
      field_simp
      ring
    have hp : 0 ≤ (d : ℝ) := by positivity
    apply Finset.mem_Icc.mpr
    refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · dsimp [lo]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.1 hp]
    · dsimp [hi]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.2 hp]
  · intro i _ j _ he
    apply lr_unique
    exact ⟨z i - z j, by dsimp only [J] at he; rw [mul_sub]; linarith only [he]⟩


theorem Conjectures.LonelyRunner.FaceSubgridClosedBadCount : (by
  classical
  exact ∀ (g L : ℕ) (v : ℤ) (a : ℝ), 0 < g → 0 < L → L ∣ g →
    let h := g / L
    let d := g / Nat.gcd g ((L : ℤ) * v).natAbs
    let phase : Fin h → ℝ := fun k =>
      Int.fract (a + (L : ℝ) * (v : ℝ) * (k.val : ℝ) / (g : ℝ))
    let bad := Finset.univ.filter (fun k : Fin h =>
      phase k ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ phase k)
    0 < d ∧ d ∣ h ∧
    (∀ y : ℝ, (Finset.univ.filter (fun k : Fin h => phase k = y)).card =
      if ∃ j : Fin d, Int.fract (a + (j.val : ℝ) / (d : ℝ)) = y
      then h / d else 0) ∧
    bad.card ≤ (h / d) * (d / 10 + 1) ∧
    (bad.card : ℝ) / (h : ℝ) ≤ (1 : ℝ) / 10 + 1 / (d : ℝ)) := by
  classical
  intro g L v a hg hL hdiv h d phase bad
  let c := Nat.gcd h v.natAbs
  let u := v / (c : ℤ)
  have hgL : g = L * h := (Nat.mul_div_cancel' hdiv).symm
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hg hdiv) hL
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hh
  have hcv : (c : ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hch : c ∣ h := Nat.gcd_dvd_left _ _
  have hred : d = h / c := by
    change g / Nat.gcd g ((L : ℤ) * v).natAbs = h / Nat.gcd h v.natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast, hgL, Nat.gcd_mul_left,
      Nat.mul_div_mul_left _ _ hL]
  have hd : 0 < d := hred.symm ▸ Nat.div_pos (Nat.le_of_dvd hh hch) hc
  have hcd : h = c * d := by rw [hred, Nat.mul_div_cancel' hch]
  have hdh : d ∣ h := ⟨c, by rw [mul_comm, ← hcd]⟩
  have hquot : h / d = c := by rw [hcd, Nat.mul_div_cancel _ hd]
  have hu : IsCoprime (d : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hred]
    dsimp only [u]
    rw [Int.natAbs_ediv_of_dvd hcv, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hc
  have hr (k : Fin h) : (L : ℝ) * (v : ℝ) * k.val / (g : ℝ) =
      (u : ℝ) * k.val / (d : ℝ) := by
    have hv : (v : ℝ) = (u : ℝ) * c := by
      exact_mod_cast (Int.ediv_mul_cancel hcv).symm
    have he : (g : ℝ) = (L : ℝ) * (c * (d : ℝ)) := by
      exact_mod_cast (hgL.trans (congrArg (L * ·) hcd))
    rw [hv, he]
    field_simp
  have counts (W : ℝ → Prop) [DecidablePred W] :
      (univ.filter (fun k : Fin h => W (phase k))).card =
        c * (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
    simp only [phase, hr]
    exact lr_count hd hcd a u hu W
  have hb : bad.card ≤ c * (d / 10 + 1) := by
    unfold bad
    rw [counts (fun y => y ≤ 1 / 20 ∨ 19 / 20 ≤ y)]
    exact Nat.mul_le_mul_left _ (lr_arc hd a)
  refine ⟨hd, hdh, ?_, hquot.symm ▸ hb, ?_⟩
  · intro y
    rw [counts (fun x => x = y), hquot]
    split
    · rename_i hmem
      obtain ⟨j, hj⟩ := hmem
      change lrGrid d a j = y at hj
      have heq : (univ.filter (fun i : Fin d => lrGrid d a i = y)) = {j} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hj]
        exact (lr_grid_inj hd a).eq_iff
      rw [heq, card_singleton, mul_one]
    · rename_i hmem
      have heq : (univ.filter (fun i : Fin d => lrGrid d a i = y)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hmem ⟨i, (mem_filter.mp hi).2⟩
      rw [heq, card_empty, mul_zero]
  · have hdb : ((d / 10 : ℕ) : ℝ) * 10 ≤ (d : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self d 10
    have hreal : (bad.card : ℝ) ≤ (c : ℝ) * (((d / 10 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hb
    have hval : (h : ℝ) = (c : ℝ) * d := by exact_mod_cast hcd
    apply (div_le_iff₀ (by positivity : 0 < (h : ℝ))).mpr
    rw [hval]
    refine hreal.trans ?_
    calc
      _ ≤ (c : ℝ) * ((d : ℝ) / 10 + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by field_simp
