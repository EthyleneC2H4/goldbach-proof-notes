import LiS2Low

-- SPDX-License-Identifier: Apache-2.0
-- The finite Rosser certificates below are adapted from LogTruSoul, goldbach-proofs,
-- Dyadic2kLitRiNarrowStripSieve/RI/RosserPointwise.lean, commit 0cfc678b73a212188ea876468ee4f516c7df9793.
-- We isolate the names and use the gcd version to allow a zero complement.
/-! The pointwise Rosser combinatorics are adapted from the Goldbach workbench's
`Conjectures.Cuts.Task99e80d58f6e0903252cdff36`. -/

namespace LiS2.Rosser
noncomputable section

open Finset
open scoped Classical

private def IsLowerMoebiusOn (P : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (∑ d ∈ n.divisors, f d) ≤ if n = 1 then 1 else 0

private def IsUpperMoebiusOn (P : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, f d

def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors

noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

private theorem sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_left hins, ite_eq_left heven, ite_eq_right hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [ite_eq_right hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_right heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [ite_eq_right hbase, ite_eq_right hins]
      norm_num

private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)

theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))

theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn

def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors

noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))

private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']

private theorem upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by
  -- Specialize the Euler-factor identity to unit density: only the boundary remains.
  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num

private theorem sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem abs_upperRosserWeight_le_one (P D d : ℕ) :
    |upperRosserWeight P D d| ≤ 1 := by
  unfold upperRosserWeight
  split
  · split <;> norm_num
  · norm_num

def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)

theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)

theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn

def mainRosser (P : Finset ℕ) (D : ℕ) (t : Bool) (d : ℕ) : ℝ :=
  if t then upperRosserWeight (∏ p ∈ P, p) D d else lowerRosserWeight (∏ p ∈ P, p) D d


end
end LiS2.Rosser

noncomputable section
namespace LiS2
open Finset Rosser
open scoped Classical

def core (N : ℕ) (z : ℝ) := ∏ p ∈ allowed N z, p
def mods (N : ℕ) (z : ℝ) (D : ℕ) :=
  (core N z).divisors.filter (fun d => d < D)
def rho (N : ℕ) (z : ℝ) (D : ℕ) (upper : Bool) :=
  mainRosser (allowed N z) D upper

lemma core_pos (N : ℕ) (z : ℝ) : 0 < core N z :=
  prod_pos fun _ h => (ok.mp h).2.1.pos

lemma core_factors (N : ℕ) (z : ℝ) : (core N z).primeFactors = allowed N z :=
  Nat.primeFactors_prod fun _ hp => (ok.mp hp).2.1

lemma core_coprime (N : ℕ) (z : ℝ) : (core N z).Coprime N :=
  Nat.coprime_prod_left_iff.mpr fun _ h => (ok.mp h).2.2.2

lemma coprime_small {q : ℕ} (hq : q.Prime) {N : ℕ} {z : ℝ} (hz : z ≤ q) :
    q.Coprime (core N z) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hlt := (ok.mp hp).1.trans_le hz
  exact (Nat.coprime_primes hq (ok.mp hp).2.1).mpr
    (by exact (show p < q by exact_mod_cast hlt).ne')

lemma rho_small (N : ℕ) (z : ℝ) (D : ℕ) (b : Bool) (d : ℕ) :
    |rho N z D b d| ≤ 1 := by
  cases b
  · simp only [rho,mainRosser,Bool.false_eq_true,↓reduceIte,lowerRosserWeight]
    split_ifs <;> norm_num
  · exact abs_upperRosserWeight_le_one _ _ _

lemma rho_off {N D d : ℕ} {z : ℝ} {b : Bool} (hd : D ≤ d) :
    rho N z D b d = 0 := by
  cases b <;> simp [rho,mainRosser,upperRosserWeight,lowerRosserWeight,not_lt.mpr hd]

-- The divisors here belong to the fixed squarefree product, not to the
-- complement. Thus m = 0 and repeated prime powers need no special convention.
lemma gcd_sum (N : ℕ) (z : ℝ) (D : ℕ) (b : Bool) (m : ℕ) :
    (∑ d ∈ mods N z D, if d ∣ m then rho N z D b d else 0) =
      ∑ d ∈ (m.gcd (core N z)).divisors, rho N z D b d := by
  rw [← sum_filter]
  apply sum_subset
  · intro d hd
    obtain ⟨hh,hm⟩ := mem_filter.mp hd
    obtain ⟨hd,_⟩ := mem_filter.mp hh
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hm (Nat.mem_divisors.mp hd).1,
      Nat.gcd_ne_zero_right (core_pos N z).ne'⟩
  · intro d hd hout
    have hg := (Nat.mem_divisors.mp hd).1
    apply rho_off
    by_contra! hlt
    exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hg.trans (Nat.gcd_dvd_right _ _),(core_pos N z).ne'⟩,hlt⟩,
      hg.trans (Nat.gcd_dvd_left _ _)⟩)

def clean (N : ℕ) (z : ℝ) (m : ℕ) : ℝ :=
  if ∀ p ∈ allowed N z, ¬ p ∣ m then 1 else 0

theorem rosser_bounds (N : ℕ) (z : ℝ) (D : ℕ) (hD : 1 < D) (hz : z ≤ D) (m : ℕ) :
    (∑ d ∈ mods N z D, if d ∣ m then rho N z D false d else 0) ≤ clean N z m ∧
      clean N z m ≤ ∑ d ∈ mods N z D, if d ∣ m then rho N z D true d else 0 := by
  have hp := (core_pos N z).ne'
  have hsq := Nat.squarefree_prod_primeFactors (core N z)
  rw [core_factors] at hsq
  have hlt (p : ℕ) (h : p ∈ (core N z).primeFactors) : p < D := by
    rw [core_factors] at h
    exact_mod_cast (ok.mp h).1.trans_le hz
  have he : m.gcd (core N z) = 1 ↔ ∀ p ∈ allowed N z, ¬ p ∣ m := by
    constructor
    · intro h p ha hd
      have hd' : p ∣ core N z := dvd_prod_of_mem _ ha
      exact (ok.mp ha).2.1.not_dvd_one (h ▸ Nat.dvd_gcd hd hd')
    · intro h
      exact Nat.coprime_of_dvd fun p hp' hd hd' =>
        h p (by rw [← core_factors]; exact Nat.mem_primeFactors.mpr ⟨hp',hd',hp⟩) hd
  rw [gcd_sum,gcd_sum,clean]
  have hi : (if ∀ p ∈ allowed N z, ¬p ∣ m then (1:ℝ) else 0) =
      if m.gcd (core N z) = 1 then 1 else 0 := by
    by_cases h : m.gcd (core N z) = 1
    · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt he.mpr h)]
  rw [hi]
  exact ⟨lowerRosserWeight_divisor_sum (lowerRosserWeight_certificate hsq hp hlt)
      (Nat.gcd_dvd_right _ _),
    upperRosserWeight_divisor_sum (upperRosserWeight_certificate hsq hp hD hlt)
      (Nat.gcd_dvd_right _ _)⟩

lemma mod_info {N D d : ℕ} {z : ℝ} (hd : d ∈ mods N z D) :
    0 < d ∧ d < D ∧ d ∣ core N z ∧ Nat.Coprime d N := by
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  have hg := (Nat.mem_divisors.mp hd).1
  exact ⟨Nat.pos_of_mem_divisors hd,hl,hg,
    Nat.Coprime.of_dvd_left hg (core_coprime N z)⟩

theorem concrete_valid (N : ℕ) (L : ℕ → ℕ)
    (hL : ∀ q ∈ band N (start N) (stop N), q ≤ L q) :
    Valid N (fun q => mods N q (L q)) (fun q => rho N q (L q) true) := by
  intro q hq
  have hp := (ok.mp (mem_filter.mp hq).1).2.1
  have h := hL q hq
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d hd
    exact Nat.Coprime.of_dvd_right (mod_info hd).2.2.1 (coprime_small hp le_rfl)
  · intro p _ _
    exact (rosser_bounds N q (L q) (hp.two_le.trans h) (by exact_mod_cast h) (N-p)).2
  · intro d hd
    exact ⟨(mod_info hd).1,(mod_info hd).2.2.2⟩

theorem concrete_low (σ δ : ℝ) (hσ : 0 ≤ σ) (hlt : σ < 1/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ L : ℕ → ℕ,
      (∀ q ∈ band N (start N) (stop N), q ≤ L q) →
      |sectionSum N (fun q => mods N q (L q)) (fun q => rho N q (L q) true)
        (fun m => (m:ℝ) ≤ (N:ℝ)^σ)| ≤ δ * theta N := by
  filter_upwards [low_part σ δ hσ hlt hδ] with N h
  intro L hL
  exact h _ _ (concrete_valid N L hL) (fun _ _ _ _ => rho_small ..)

def row (N k : ℕ) (z : ℝ) : ℝ :=
  ((sifted N z).filter (fun m => k ∣ m)).card

lemma row_sum (N k : ℕ) (z : ℝ) :
    row N k z = ∑ p ∈ primes N, if k ∣ N-p then clean N z (N-p) else 0 := by
  have hi : Set.InjOn (fun p => N-p) ↑(primes N) := by
    intro p hp r hr he
    have hp' := within hp
    have hr' := within hr
    dsimp at he
    omega
  rw [row,← sum_boole]
  unfold sifted input
  rw [sum_filter]
  rw [show (range (N+1)).filter Nat.Prime = primes N from rfl,sum_image hi]
  refine sum_congr rfl fun p _ => ?_
  unfold clean
  split_ifs <;> rfl

def apRow (N k : ℕ) (z : ℝ) (D : ℕ) (b : Bool) : ℝ :=
  ∑ d ∈ mods N z D, rho N z D b d * piAP N (k*d)

theorem row_bounds (N k : ℕ) (z : ℝ) (D : ℕ) (hD : 1 < D) (hz : z ≤ D)
    (hc : k.Coprime (core N z)) :
    apRow N k z D false ≤ row N k z ∧ row N k z ≤ apRow N k z D true := by
  have hc' : ∀ d ∈ mods N z D, k.Coprime d :=
    fun d hd => Nat.Coprime.of_dvd_right (mod_info hd).2.2.1 hc
  rw [apRow,apRow,ap_sum _ _ _ _ hc',ap_sum _ _ _ _ hc',row_sum]
  constructor
  · refine sum_le_sum fun p _ => ?_
    by_cases h : k ∣ N-p
    · simp only [h,true_and,↓reduceIte]
      exact (rosser_bounds N z D hD hz (N-p)).1
    · simp [h]
  · refine sum_le_sum fun p _ => ?_
    by_cases h : k ∣ N-p
    · simp only [h,true_and,↓reduceIte]
      exact (rosser_bounds N z D hD hz (N-p)).2
    · simp [h]

end LiS2
end
