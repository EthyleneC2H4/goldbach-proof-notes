import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

open scoped BigOperators
open Finset Filter MeasureTheory BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect

namespace ChenComplementResearch.SecondSingle

/- The finite identities and upper main-term estimate are localized from
   SieveDirectAux.lean at 2c172d81a03e6fc07e02dcbba9d862afb69d0e5b. The signed pre-sieve remainder
   remains in the upper bound through the main-term comparison. -/

private lemma prod_primes_dvd_iff_sd {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (n : ℕ) :
    (∏ p ∈ R, p) ∣ n ↔ ∀ p ∈ R, p ∣ n := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right _ _) h
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ p) h) q hqs
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self p s))
        ((ih hs).mpr fun q hq => h q (mem_insert_of_mem hq))

private lemma gProd_eq_self_of_prime_sd (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : gProd g p = g p := by
  unfold gProd; rw [hp.primeFactors, prod_singleton]

private lemma gProd_mul_union_sd {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (g : ℕ → ℝ) {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ P') :
    gProd g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, gProd g q) * (∏ p ∈ T, gProd g p) := by
  have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (union_subset_union hS hT hp)
  unfold gProd
  rw [primeFactors_prod_of_prime_sd hST_pr,
    prod_union (disjoint_of_subset_left hS (disjoint_of_subset_right hT hdisj))]
  congr 1
  · exact prod_congr rfl fun q hq => by rw [(hprime q (mem_union_left P' (hS hq))).primeFactors, prod_singleton]
  · exact prod_congr rfl fun p hp => by rw [(hprime p (mem_union_right Q (hT hp))).primeFactors, prod_singleton]

private lemma sieveV_gProd_eq_sd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    sieveV (gProd g) P = eulerProd g P :=
  prod_congr rfl fun p hp => by rw [gProd_eq_self_of_prime_sd g (hP p hp)]

private lemma allLevelsMertensCond_gProd_sd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} {K : ℝ} (h : AllLevelsMertensCond g P K) : AllLevelsMertensCond (gProd g) P K := by
  intro w z₁ hw hwz
  have hVeq : ∀ x : ℝ, sieveV (gProd g) (P.filter (fun p : ℕ => (p : ℝ) < x)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < x)) := fun x =>
    prod_congr rfl fun p hp => by rw [gProd_eq_self_of_prime_sd g (hP p (filter_subset _ P hp))]
  simpa [hVeq] using h hw hwz

private lemma presieve_indicator_eq_sd (Q : Finset ℕ) (n : ℕ) :
    (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n then 1 else 0) := by
  have hprod : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∏ q ∈ Q, (1 + -(if q ∣ n then (1 : ℝ) else 0)) := by
    split_ifs with hQ
    · symm; exact prod_eq_one fun q hq => by simp [hQ q hq]
    · push Not at hQ; rcases hQ with ⟨q, hqQ, hqn⟩; symm; exact prod_eq_zero hqQ (by simp [hqn])
  rw [hprod, prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_neg]
  split_ifs with hS
  · rw [prod_eq_one fun q hq => by simp [hS q hq], mul_one]
  · rw [mul_zero]; push Not at hS; rcases hS with ⟨q, hqS, hqn⟩; rw [prod_eq_zero hqS (by simp [hqn]), mul_zero]

private lemma presieve_count_split_sd (I Q P' : Finset ℕ) (a : ℕ → ℝ) :
    sieveCount I a (Q ∪ P') =
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        (if P'.filter (fun p => p ∣ n) = ∅ then (1 : ℝ) else 0)) := by
  unfold sieveCount; rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hiff : (∀ p ∈ Q ∪ P', ¬ p ∣ n) ↔ (∀ q ∈ Q, ¬ q ∣ n) ∧ P'.filter (fun p => p ∣ n) = ∅ := by
    simp [eq_empty_iff_forall_notMem, mem_filter, mem_union, or_imp, forall_and]
  by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n <;> by_cases hP : P'.filter (fun p => p ∣ n) = ∅
  · have hQP : ∀ p ∈ Q ∪ P', ¬ p ∣ n := hiff.mpr ⟨hQ, hP⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hQP h), ite_eq_left_iff.mpr (fun h => absurd hQ h),
      ite_eq_left_iff.mpr (fun h => absurd hP h)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hP (hiff.mp h).2
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_left_iff.mpr (fun h => absurd hQ h),
      ite_eq_right_iff.mpr (fun h => absurd h hP)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_right_iff.mpr (fun h => absurd h hQ),
      ite_eq_left_iff.mpr (fun h => absurd hP h)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_right_iff.mpr (fun h => absurd h hQ),
      ite_eq_right_iff.mpr (fun h => absurd h hP)]; ring

private lemma presieve_rosser_iwaniec_split_X (I Q P' : Finset ℕ) (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) (X : ℝ) (W : Finset ℕ → Prop) [DecidablePred W]
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) :
    ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      sieveV (gProd g) Q *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gProd g p) * X +
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
          (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X) := by
  have h1 : ∀ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0 := by
    intro n _
    rw [presieve_indicator_eq_sd Q n, sum_mul, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hsplit_T : ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card =
        ∑ T ∈ P'.powerset.filter W, if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.card else 0 := by
      rw [← sum_subset (filter_subset_filter W (powerset_mono.mpr (filter_subset (fun p => p ∣ n) P')))]
      · refine sum_congr rfl fun T hT => ?_
        have hT' : ∀ p ∈ T, p ∣ n := fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).2
        rw [ite_eq_left_iff.mpr (fun h => absurd hT' h)]
      · intro T hT hnT
        split_ifs with hTdvd
        · exfalso; apply hnT; rw [mem_filter, mem_powerset] at hT ⊢
          exact ⟨fun p hp => mem_filter.mpr ⟨hT.1 hp, hTdvd p hp⟩, hT.2⟩
        · rfl
    rw [hsplit_T, mul_sum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have hiff : (∀ p ∈ S ∪ T, p ∣ n) ↔ (∀ q ∈ S, q ∣ n) ∧ (∀ p ∈ T, p ∣ n) := by
      simp [mem_union, or_imp, forall_and]
    by_cases hS : ∀ q ∈ S, q ∣ n <;> by_cases hT : ∀ p ∈ T, p ∣ n
    · have hST : ∀ p ∈ S ∪ T, p ∣ n := hiff.mpr ⟨hS, hT⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hS h), ite_eq_left_iff.mpr (fun h => absurd hT h),
        ite_eq_left_iff.mpr (fun h => absurd hST h)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hT (hiff.mp h).2
      rw [ite_eq_left_iff.mpr (fun h => absurd hS h), ite_eq_right_iff.mpr (fun h => absurd h hT),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hS), ite_eq_left_iff.mpr (fun h => absurd hT h),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hS), ite_eq_right_iff.mpr (fun h => absurd h hT),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∑ S ∈ Q.powerset, ∑ n ∈ I, ∑ T ∈ P'.powerset.filter W,
        (if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
        (gProd g (∏ p ∈ S ∪ T, p) * X +
          (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X)) := by
    refine sum_congr rfl fun S hS => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp =>
      hprime p (union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp)
    have hdvd : ∀ n : ℕ, (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n := fun n =>
      (prod_primes_dvd_iff_sd hST_pr n).symm
    have hsum_eq : (∑ n ∈ I, if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveDivMass I a (∏ p ∈ S ∪ T, p) := by
      unfold sieveDivMass; rw [sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => by simp only [hdvd n]; split_ifs <;> ring
    rw [hsum_eq]; ring
  rw [h2]
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  have hmain : ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * (gProd g (∏ p ∈ S ∪ T, p) * X) =
      (∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, gProd g q) *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gProd g p) * X := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [gProd_mul_union_sd hdisj hprime g (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1)]; ring
  rw [hmain, sieveV_eq_sum_powerset]

theorem upper_explicit_with_X_signed {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {X z D ε : ℝ}
    (hX : 0 ≤ X) (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n) (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q) (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1) (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          X * eulerProd g (Q ∪ P') +
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (DPlus D),
        (-1 : ℝ) ^ (S.card + T.card) *
          (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X) := by
  intro s
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hprime p (mem_union_right Q hp)
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq => hprime q (mem_union_left P' hq)
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (hP'_pr p hp).one_le
  have hP'_bd : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp => ⟨(hP'_pr p hp).two_le, hP'_lt p hp⟩
  have hg_prod : ∀ p ∈ P', 0 ≤ gProd g p ∧ gProd g p ≤ 1 := fun p hp => by
    rw [gProd_eq_self_of_prime_sd g (hP'_pr p hp)]; exact hg p hp
  have hs_ge1 : 1 ≤ s := (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hDz)
  have hpw : sieveCount I a (Q ∪ P') ≤
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DPlus D), (-1 : ℝ) ^ T.card) := by
    rw [presieve_count_split_sd]
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (ha n hn)
    by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hQ h), one_mul, one_mul]
      exact rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ n)) D
        (fun p hp => hP'_pos p (filter_subset _ P' hp)) (by linarith)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hQ), zero_mul, zero_mul]
  have hsplit := presieve_rosser_iwaniec_split_X I Q P' hdisj a g X (DPlus D) hprime
  rw [ri_main_term_upper_eq (gProd g) D P' hP'_pos] at hsplit
  have hT_Icc : ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k - 1) D P' =
      ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' :=
    sum_bij (fun k _ => k - 1) (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun k hk => ⟨k + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
      (fun k hk => by rw [mem_Icc] at hk; congr 1; omega)
  have hT_ub : ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' ≤
      sieveV (gProd g) P' *
        ((∑' k : ℕ, fHat (2 * k + 1) s) + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) := by
    have h1 : ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' ≤
        sieveV (gProd g) P' * (∑ k ∈ range P'.card, fHat (2 * k + 1) s +
          ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun k _ => T_sum_le_fHat_add_E_bjs (by omega) hz (by simp [hDz])
        hP'_bd hg_prod (by linarith) (allLevelsMertensCond_gProd_sd hP'_pr hCond)
    have hf_sum := (fHat_odd_summable hs_ge1).sum_le_tsum (range P'.card) (fun _ _ => fHat_nonneg _ _)
    have hE_sum : ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have hτ := (tauBJS_odd_summable hε0 hε validDecaySeq_const).sum_le_tsum (range P'.card)
        (fun _ _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _)
      calc ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s
          ≤ ∑ k ∈ range P'.card, ε * tauBJS constDecaySeq ε (2 * k + 1) * Real.exp 2 * h_bjs s :=
            sum_le_sum fun _ _ => E_bjs_le_tauBJS hε0 hε validDecaySeq_const _ s (by omega) hs_ge1
        _ = ε * (∑ k ∈ range P'.card, tauBJS constDecaySeq ε (2 * k + 1)) * Real.exp 2 * h_bjs s := by
            rw [← sum_mul, ← sum_mul, ← mul_sum]
        _ ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ hε0.le) (Real.exp_pos 2).le) (h_bjs_nonneg s)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (sieveV_nonneg fun p hp => (hg_prod p hp).2))
  have hF_eq : 1 + ∑' k : ℕ, fHat (2 * k + 1) s = buchstabF cBuchstab s := by
    rw [(External.buchstabSeriesPremise_proved.1 s hs_ge1).tsum_eq]; ring
  have hbr : sieveV (gProd g) P' + ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k - 1) D P' ≤
      eulerProd g P' * (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) := by
    rw [hT_Icc, ← hF_eq, ← sieveV_gProd_eq_sd hP'_pr g]; linarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hQ_V) hX
  rw [eulerProd_union_disjoint g Q P' hdisj]
  rw [sieveV_gProd_eq_sd hQ_pr g] at hsplit
  simp only [pow_add]
  linarith only [hpw, hsplit, hmul]

/-- The signed remainder for the pre-sieve and the Rosser--Iwaniec support. -/
noncomputable def signedRiRemX (I : Finset ℕ) (a g : ℕ → ℝ) (X : ℝ)
    (Q P' : Finset ℕ) (W : Finset ℕ → Prop) [DecidablePred W] : ℝ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ (S.card + T.card) *
    (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X)

theorem abs_signedRiRemX_le_riRemX (I : Finset ℕ) (a g : ℕ → ℝ) (X : ℝ)
    (Q P' : Finset ℕ) (W : Finset ℕ → Prop) [DecidablePred W] :
    |signedRiRemX I a g X Q P' W| ≤ riRemX I a (gProd g) X Q P' W := by
  unfold signedRiRemX riRemX
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => by simp [abs_mul, abs_pow]))

theorem signedRiRemX_le_riRemX (I : Finset ℕ) (a g : ℕ → ℝ) (X : ℝ)
    (Q P' : Finset ℕ) (W : Finset ℕ → Prop) [DecidablePred W] :
    signedRiRemX I a g X Q P' W ≤ riRemX I a (gProd g) X Q P' W :=
  (le_abs_self _).trans (abs_signedRiRemX_le_riRemX I a g X Q P' W)

private theorem powerset_one_prime (p : ℕ) :
    ({p} : Finset ℕ).powerset = {∅, {p}} := by
  ext S
  simp only [mem_powerset, mem_insert, mem_singleton, subset_singleton_iff]

theorem signedRiRemX_empty (I : Finset ℕ) (a g : ℕ → ℝ) (X D : ℝ) :
    signedRiRemX I a g X ∅ ∅ (DPlus D) = sieveDivMass I a 1 - gProd g 1 * X := by
  simp [signedRiRemX, filter_singleton, DPlus_empty]

theorem signedRiRemX_singleton_presieve (I : Finset ℕ) (a g : ℕ → ℝ)
    (X D : ℝ) (p : ℕ) :
    signedRiRemX I a g X {p} ∅ (DPlus D) =
      (sieveDivMass I a 1 - gProd g 1 * X) - (sieveDivMass I a p - gProd g p * X) := by
  rw [signedRiRemX, powerset_one_prime]
  simp [filter_singleton, DPlus_empty, sub_eq_add_neg]

theorem dPlus_singleton_iff_cube (D : ℝ) (p : ℕ) :
    DPlus D {p} ↔ (p : ℝ) ^ 3 < D := by
  simp [DPlus, descPrimes_singleton, riCond]

theorem signedRiRemX_singleton_dPlus (I : Finset ℕ) (a g : ℕ → ℝ)
    (X D : ℝ) (p : ℕ) :
    signedRiRemX I a g X ∅ {p} (DPlus D) =
      (sieveDivMass I a 1 - gProd g 1 * X) -
        (if (p : ℝ) ^ 3 < D then sieveDivMass I a p - gProd g p * X else 0) := by
  classical
  rw [signedRiRemX, powerset_one_prime]
  by_cases hp : (p : ℝ) ^ 3 < D
  · have hD := (dPlus_singleton_iff_cube D p).2 hp
    simp [filter_insert, filter_singleton, DPlus_empty, hp, hD, sub_eq_add_neg]
  · have hD : ¬ DPlus D {p} := fun h => hp ((dPlus_singleton_iff_cube D p).1 h)
    simp [filter_insert, filter_singleton, DPlus_empty, hp, hD]

end ChenComplementResearch.SecondSingle
