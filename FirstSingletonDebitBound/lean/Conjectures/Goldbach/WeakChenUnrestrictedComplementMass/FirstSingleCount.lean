import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.FirstSingleSieveError
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.FirstSingleQuadrature
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.FirstMarkedBand

open Finset Filter BuchstabSwitching ChenCore
open scoped BigOperators Topology

namespace ChenComplementResearch.FirstSingle

/-- The first singleton upper sieve, summed over marks coprime to the target. -/
noncomputable def siftedRow (N : ℕ) : ℝ :=
  (1/2) * ∑ r ∈ marks N, sieveCount (markedSet N r) (fun _ => 1) (sifting N)

private theorem local_density {N p : ℕ} (hp : p ∈ sifting N) : 0 ≤ chenG p ∧ chenG p ≤ 1 := by
  have h2 := (sifting_spec hp).2.1
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2
  simp only [chenG, h2, ite_true]
  exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private theorem euler_nonneg {N : ℕ} {S : Finset ℕ} (hS : S ⊆ sifting N) : 0 ≤ eulerProd chenG S :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (local_density (hS hp)).2

private theorem log_level {N r : ℕ} (hN : 1 < N) (hr : r ∈ marks N) :
    Real.log (level N r) / Real.log (cutoff N) =
      (totalLevel - Real.log (r : ℝ) / Real.log (N : ℝ)) / leftEdge := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos := zero_lt_one.trans hNR
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (mark_spec hr).1.pos
  unfold level cutoff
  rw [Real.log_div (Real.rpow_pos_of_pos hpos _).ne' hrpos.ne', Real.log_rpow hpos, Real.log_rpow hpos]
  field_simp [(Real.log_pos hNR).ne', show leftEdge ≠ 0 by norm_num [leftEdge]]

theorem siftedRow_eventually_le (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    siftedRow N ≤ (1 + δ) * arithmeticMain N + δ * ChenCore.mainScale N 1 := by
  classical
  let m := buchstabF cBuchstab (totalLevel/leftEdge)
  have hm : 0 < m := buchstabF_pos cBuchstab_pos (by norm_num [totalLevel,leftEdge])
  let ε : ℝ := min (1/74) (δ*m / (SieveDirect.bjsLyapBound+1))
  have hden : 0 < SieveDirect.bjsLyapBound + 1 := by linarith [SieveDirect.bjsLyapBound_nonneg]
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hδ hm) hden)
  have hε74 : ε ≤ 1/74 := min_le_left _ _
  have heK : ε * SieveDirect.bjsLyapBound ≤ δ*m := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1/74) (δ*m/(SieveDirect.bjsLyapBound+1)))
    change ε*(SieveDirect.bjsLyapBound+1) ≤ δ*m at h
    linarith
  obtain ⟨u, _, hM⟩ := ChenMertens.chen_allLevelsMertensCond hε
  filter_upwards [eventually_ge_atTop (4 : ℕ), sieveError_eventually_le u δ hδ] with N hN herr
  have hn : 1 < N := by omega
  have hnR : (1 : ℝ) < N := by exact_mod_cast hn
  have ha : 0 < leftEdge := by norm_num [leftEdge]
  have hZ : 1 < cutoff N := Real.one_lt_rpow hnR ha
  let V := eulerProd chenG (sifting N)
  have hV : 0 ≤ V := euler_nonneg (N := N) (Subset.rfl)
  let rowMain := fun r : ℕ => upperFactor (Real.log (r : ℝ) / Real.log (N : ℝ)) * (li2 N / r.totient) * V
  let rem := fun r : ℕ => SieveDirect.riRemX (markedSet N r) (fun _ => 1) (gProd chenG)
      (li2 N / r.totient) (small N u) (large N u) (DPlus (level N r))
  have hrow (r : ℕ) (hr : r ∈ marks N) : sieveCount (markedSet N r) (fun _ => 1) (sifting N) ≤
      (1 + δ) * rowMain r + rem r := by
    let t := Real.log (r : ℝ) / Real.log (N : ℝ)
    let s := (totalLevel - t) / leftEdge
    have ht := ChenMertens.log_div_log_mem_Ico_of_mem_primeBin (by omega : 2 ≤ N) (mem_filter.mp hr).1
    have htl : leftEdge ≤ t := ht.1
    have htr : t < rightEdge := ht.2
    have hs : 0 < s := div_pos (sub_pos.mpr (htr.trans (by norm_num [rightEdge,totalLevel]))) ha
    have hslo : m ≤ upperFactor t :=
      (buchstabF_antitoneOn cBuchstab_pos) hs (by norm_num [totalLevel,leftEdge] : (0:ℝ) < totalLevel/leftEdge)
        (div_le_div_of_nonneg_right (by linarith only [htl, ha] : totalLevel - t ≤ totalLevel) ha.le)
    have hX : (0:ℝ) ≤ li2 N / r.totient := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
    have hub := SieveDirect.upper_explicit_with_X (I := markedSet N r) (X := li2 N / r.totient)
      (split_sifting N u).1 (fun _ => 1) chenG hX hZ (cutoff_le_level hn hr) hε hε74
      (fun _ _ => zero_le_one) (fun p hp => (sifting_spec ((split_sifting N u).2 ▸ hp)).1)
      (euler_nonneg (N := N) (filter_subset _ _))
      (fun p hp => (sifting_spec (mem_filter.mp hp).1).2.2.2)
      (fun p hp => local_density (mem_filter.mp hp).1) (hM N 1 (cutoff N))
    dsimp only at hub
    rw [(split_sifting N u).2, log_level hn hr] at hub
    have hk : ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s ≤ δ * upperFactor t := by
      calc
        _ ≤ (ε * SieveDirect.bjsLyapBound) * (Real.exp 2 * h_bjs s) := by
          rw [mul_assoc (ε * C1_bjs constDecaySeq ε)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (SieveDirect.C1_bjs_le_lyapBound hε hε74) hε.le)
            (mul_nonneg (Real.exp_pos _).le (h_bjs_nonneg _))
        _ ≤ ε * SieveDirect.bjsLyapBound := mul_le_of_le_one_right (mul_nonneg hε.le SieveDirect.bjsLyapBound_nonneg)
          (SieveDirect.exp_two_mul_h_bjs_le_one hs.le)
        _ ≤ _ := heK.trans (mul_le_mul_of_nonneg_left hslo hδ.le)
    have hcoef : buchstabF cBuchstab s + ε*C1_bjs constDecaySeq ε*Real.exp 2*h_bjs s ≤ (1+δ)*upperFactor t := by
      change upperFactor t + _ ≤ _; linarith only [hk]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hX) hV
    refine hub.trans (add_le_add ?_ (le_refl (rem r)))
    simpa only [rowMain, mul_assoc] using hh
  have hsum := sum_le_sum hrow
  have hid : (1/2 : ℝ) * (∑ r ∈ marks N, rowMain r) = arithmeticMain N := by
    have hid₀ : (∑ r ∈ marks N, rowMain r) = (li2 N * V) * primeAverage N := by
      unfold primeAverage; rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      have hpr := (mark_spec hr).1
      dsimp only [rowMain]
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
      ring
    change _ = (1/2 : ℝ) * li2 N * V * primeAverage N
    rw [hid₀]; ring
  have hnon : 0 ≤ sieveError N u := by
    unfold sieveError SieveDirect.riRemX
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  rw [sum_add_distrib, ← mul_sum] at hsum
  have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1/2)
  change (1/2 : ℝ) * _ ≤ (1/2 : ℝ) * ((1+δ) * (∑ r ∈ marks N, rowMain r) + sieveError N u) at h
  calc
    _ ≤ (1/2 : ℝ) * ((1+δ) * (∑ r ∈ marks N, rowMain r) + sieveError N u) := h
    _ = (1+δ) * arithmeticMain N + (1/2 : ℝ) * sieveError N u := by rw [← hid]; ring
    _ ≤ _ := add_le_add (le_refl _) (by linarith only [herr, hnon])

/-- An admissible prime source for a specified first-band mark. -/
noncomputable def markedSources (N r : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 N).filter Nat.Prime).filter fun p => 1 < N-p ∧ Squarefree (N-p) ∧
    (∀ s ∈ (N-p).primeFactors, cutoff N ≤ (s : ℝ)) ∧ r ∣ N-p

/-- The debit `5 n₀ / 10` in the initial weight: each squarefree rough complement
occurs once for each of its prime factors in the first band. -/
noncomputable def firstSingletonDebit (N : ℕ) : ℝ :=
  (1/2) * ∑ r ∈ ChenMertens.primeBin N leftEdge rightEdge, ((markedSources N r).card : ℝ)

/-- The same debit in the paper's original order: for each prime source, count the
prime factors of its rough squarefree complement that lie in the first band. -/
theorem firstSingletonDebit_eq_sum_by_prime (N : ℕ) : firstSingletonDebit N =
    ∑ p ∈ (Icc 1 N).filter Nat.Prime,
      if 1 < N-p ∧ Squarefree (N-p) ∧ (∀ s ∈ (N-p).primeFactors, cutoff N ≤ (s : ℝ)) then
        (1/2 : ℝ) * ((ChenMertens.primeBin N leftEdge rightEdge).filter (fun r => r ∣ N-p)).card
      else 0 := by
  classical
  let G := fun p : ℕ => 1 < N-p ∧ Squarefree (N-p) ∧ ∀ s ∈ (N-p).primeFactors, cutoff N ≤ (s : ℝ)
  have hc (r : ℕ) : ((markedSources N r).card : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, if G p ∧ r ∣ N-p then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]; simp [markedSources, G, and_assoc]
  unfold firstSingletonDebit
  simp_rw [hc]; rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro p _
  change _ = if G p then _ else _
  by_cases hg : G p
  · simp only [hg, true_and, ite_true, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · simp [hg]

private theorem source_card_le_sieve (N r : ℕ) : ((markedSources N r).card : ℝ) ≤
    sieveCount (markedSet N r) (fun _ => 1) (sifting N) := by
  classical
  have hsub : (markedSources N r).image (fun p => N-p) ⊆
      (markedSet N r).filter (fun n => ∀ s ∈ sifting N, ¬ s ∣ n) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hpS,hpos,_,hrough,hmark⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨p, mem_filter.mpr ⟨hpS,hmark⟩, rfl⟩, ?_⟩
    intro s hs hd
    obtain ⟨hpr, _, _, hlt⟩ := sifting_spec hs
    exact (not_lt_of_ge (hrough s (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩))) hlt
  have hinj : Set.InjOn (fun p => N-p) (markedSources N r : Set ℕ) := by
    intro p hp q hq he
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have h₂ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
    change N-p = N-q at he; omega
  rw [sieveCount_const_one]
  exact_mod_cast (by simpa [card_image_of_injOn hinj] using card_le_card hsub)

theorem firstSingletonDebit_le_sifted {N : ℕ} (hN : 1 < N) :
    firstSingletonDebit N ≤ siftedRow N + 11/2 := by
  classical
  let B := ChenMertens.primeBin N leftEdge rightEdge
  let E := B.filter (fun r => r ∣ N)
  let count := fun r : ℕ => ((markedSources N r).card : ℝ)
  have hE : E ⊆ firstMarks N N := by
    intro r hr
    obtain ⟨hrB, hdiv⟩ := mem_filter.mp hr
    have hpr := (ChenMertens.mem_primeBin_iff.mp hrB).1
    have hlog := ChenMertens.log_div_log_mem_Ico_of_mem_primeBin hN hrB
    exact (mem_firstMarks_iff hN).mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hdiv,by omega⟩,hlog⟩
  have hm := firstMarks_budget hN (le_refl (N^1000))
  have hcard : E.card ≤ 11 := by have h := card_le_card hE; omega
  have hex (r : ℕ) (hr : r ∈ E) : count r ≤ 1 := by
    obtain ⟨hrB,hrN⟩ := mem_filter.mp hr
    have hrp := (ChenMertens.mem_primeBin_iff.mp hrB).1
    have hsub : markedSources N r ⊆ {r} := by
      intro p hp
      obtain ⟨hpS,_,_,_,hd⟩ := mem_filter.mp hp
      obtain ⟨hpI,hpP⟩ := mem_filter.mp hpS
      have hpN := (mem_Icc.mp hpI).2
      have hsum : r ∣ (N-p)+p := by rwa [Nat.sub_add_cancel hpN]
      have hrpd : r ∣ p := (Nat.dvd_add_right hd).mp hsum
      exact mem_singleton.mpr (((Nat.dvd_prime hpP).mp hrpd).resolve_left hrp.ne_one).symm
    have hle := card_le_card hsub
    simpa [count] using (show ((markedSources N r).card : ℝ) ≤ ({r} : Finset ℕ).card by exact_mod_cast hle)
  have hsumE : (∑ r ∈ E, count r) ≤ 11 := by
    refine (sum_le_sum hex).trans ?_
    simpa using (show (E.card : ℝ) ≤ 11 by exact_mod_cast hcard)
  have hsplit : (∑ r ∈ B, count r) = (∑ r ∈ marks N, count r) + ∑ r ∈ E, count r := by
    simpa [B,E,marks,ChenMertens.primeBinCoprime] using
      (Finset.sum_filter_add_sum_filter_not B (fun r => ¬r ∣ N) count).symm
  have hrest := sum_le_sum (s := marks N) (fun r _ => source_card_le_sieve N r)
  change (1/2 : ℝ) * (∑ r ∈ B, count r) ≤ (1/2) * (∑ r ∈ marks N, sieveCount (markedSet N r) (fun _ => 1) (sifting N)) + 11/2
  rw [hsplit]; dsimp only [count] at hsumE ⊢; linarith

/-- A quantitative bound for the actual negative singleton in the eight-band sieve,
including marks dividing `N`. -/
theorem firstSingletonDebit_eventually_lt : ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
    firstSingletonDebit N < (3.3174 : ℝ) * ChenCore.mainScale N 1 := by
  obtain ⟨T, _, hmain⟩ := arithmeticMain_eventually_lt
  obtain ⟨U, hrow⟩ := eventually_atTop.mp (siftedRow_eventually_le (1/1000000) (by norm_num))
  obtain ⟨V, _, hpow⟩ := SieveDirect.exists_nat_log_pow_le_rpow (c := 1/11000000)
    (α := 1) (by norm_num) (by norm_num) 2
  refine ⟨max 4 (max T (max U V)), le_max_left _ _, ?_⟩
  intro N hN hE
  have h4 := (le_max_left 4 (max T (max U V))).trans hN
  have htail := (le_max_right 4 (max T (max U V))).trans hN
  have hUV := (le_max_right T (max U V)).trans htail
  have hmainN := hmain N ((le_max_left T _).trans htail) hE
  have hrowN := hrow N ((le_max_left U V).trans hUV)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogbound := hpow N ((le_max_right U V).trans hUV)
  rw [Real.rpow_one] at hlogbound
  have hscale := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) (by decide)
  simp only [Nat.cast_one,one_mul] at hscale
  have hconst : (5500000 : ℝ) ≤ ChenCore.mainScale N 1 := by
    apply le_trans _ hscale
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    linarith only [hlogbound]
  have hcompare := firstSingletonDebit_le_sifted (by omega : 1 < N)
  linarith

/-- Identification of the normalization with the complete product in the frozen statement. -/
theorem mainScale_one_frozen (N : ℕ) : ChenCore.mainScale N 1 =
    (∏' l : Nat.Primes, if 2 < l.1 then 1-1/((l.1 : ℝ)-1)^2 else 1) *
      ((N.primeFactors.filter (fun l => 2 < l)).prod (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) *
      (N : ℝ) / (Real.log (N : ℝ))^2 := by
  simp only [ChenCore.mainScale, ChenCore.singularFactor, ChenCore.twinConst, Nat.mul_one,
    Nat.totient_one, Nat.cast_one, one_mul]

/-- Residual coefficient after charging the proven physical singleton price. -/
theorem physical_first_single_budget : (0.00145 : ℚ) <
    809790012396141370876980552311629 / 97265624999999825000000000000000 -
      3.3174 - 3.03380067 - 0.0001 - 1233 / 625 := by norm_num

end ChenComplementResearch.FirstSingle
