import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.FirstSingleMain
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.PresieveRemainder

open Finset Filter BuchstabSwitching ChenCore
open scoped BigOperators Topology

namespace ChenComplementResearch.FirstSingle

noncomputable def marks (N : ℕ) : Finset ℕ := ChenMertens.primeBinCoprime N 1 leftEdge rightEdge
noncomputable def cutoff (N : ℕ) : ℝ := (N : ℝ) ^ leftEdge
noncomputable def sifting (N : ℕ) : Finset ℕ := siftPrimes N 1 (cutoff N)
noncomputable def small (N : ℕ) (u : ℝ) : Finset ℕ := (sifting N).filter fun p => (p : ℝ) < u
noncomputable def large (N : ℕ) (u : ℝ) : Finset ℕ := (sifting N).filter fun p => u ≤ (p : ℝ)
noncomputable def level (N r : ℕ) : ℝ := (N : ℝ) ^ totalLevel / r

/-- Actual complements of source primes divisible by the mark. -/
def markedSet (N r : ℕ) : Finset ℕ :=
  (((Icc 1 N).filter Nat.Prime).filter (fun p => r ∣ N - p)).image (fun p => N - p)

theorem mark_spec {N r : ℕ} (hr : r ∈ marks N) :
    r.Prime ∧ cutoff N ≤ r ∧ (r : ℝ) < (N : ℝ) ^ rightEdge ∧ ¬ r ∣ N := by
  obtain ⟨hbin, hnd⟩ := mem_filter.mp hr
  obtain ⟨hp, hlo, hhi⟩ := ChenMertens.mem_primeBin_iff.mp hbin
  exact ⟨hp, hlo, hhi, by simpa using hnd⟩

theorem sifting_spec {N p : ℕ} (hp : p ∈ sifting N) :
    p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ (p : ℝ) < cutoff N := by
  obtain ⟨hce, hpr, h2, hnd⟩ := mem_filter.mp hp
  exact ⟨hpr, h2, by simpa using hnd, Nat.lt_ceil.mp (mem_range.mp hce)⟩

theorem split_sifting (N : ℕ) (u : ℝ) :
    Disjoint (small N u) (large N u) ∧ small N u ∪ large N u = sifting N := by
  constructor
  · exact disjoint_left.mpr fun _ a b => (not_lt.mpr (mem_filter.mp b).2) (mem_filter.mp a).2
  · ext p; simp only [small, large, mem_union, mem_filter]; by_cases (p : ℝ) < u <;> grind

theorem cutoff_le_level {N r : ℕ} (hN : 1 < N) (hr : r ∈ marks N) : cutoff N ≤ level N r := by
  obtain ⟨hpr, _, hhi, _⟩ := mark_spec hr
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  apply (le_div_iff₀ (by exact_mod_cast hpr.pos : (0 : ℝ) < r)).mpr
  calc
    _ ≤ (N : ℝ)^leftEdge * (N : ℝ)^rightEdge := mul_le_mul_of_nonneg_left hhi.le (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [leftEdge,rightEdge,totalLevel])

private theorem marked_divMass (N r d : ℕ) (hcop : r.Coprime d) :
    sieveDivMass (markedSet N r) (fun _ => 1) d = (primeAPCount N (r*d) (Nat.mod N (r*d)) : ℝ) := by
  rw [sieveDivMass_const_one, markedSet, filter_image]
  rw [card_image_of_injOn (by
    intro p hp q hq he
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2
    have h₂ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).2
    change N - p = N - q at he
    omega)]
  unfold primeAPCount
  rw [Nat.floor_natCast]
  congr 2
  ext p
  simp only [mem_filter]
  by_cases h : p ∈ Icc 1 N
  · have he : r * d ∣ N - p ↔ Nat.mod p (r*d) = Nat.mod N (r*d) := (Nat.modEq_iff_dvd' (mem_Icc.mp h).2).symm
    have hh : r ∣ N - p ∧ d ∣ N - p ↔ r*d ∣ N-p := ⟨fun a => hcop.mul_dvd_of_dvd_of_dvd a.1 a.2,
      fun a => ⟨(dvd_mul_right r d).trans a, (dvd_mul_left d r).trans a⟩⟩
    simp only [h, true_and, ← he, ← hh, and_assoc]
  · simp [h]

private theorem residual_term {N r : ℕ} (hr : r ∈ marks N) (A : Finset ℕ) (hA : A ⊆ sifting N) :
    let d := ∏ p ∈ A, p
    |sieveDivMass (markedSet N r) (fun _ => 1) d - gProd chenG d * (li2 N / r.totient)| ≤
      maxPrimeAPError N (r*d) := by
  intro d
  obtain ⟨hrp, hrlo, _, hrN⟩ := mark_spec hr
  have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => (sifting_spec (hA hp)).1
  have hd0 : 0 < d := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hrd : r.Coprime d := Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hrp (hpr p hp)).mpr
    (fun eq => by have hu := (sifting_spec (hA hp)).2.2.2; rw [← eq] at hu; exact (not_lt.mpr hrlo) hu))
  have hcopN : (r*d).Coprime N := (hrp.coprime_iff_not_dvd.mpr hrN).mul_left
    (Nat.Coprime.prod_left (fun p hp => (hpr p hp).coprime_iff_not_dvd.mpr (sifting_spec (hA hp)).2.2.1))
  have hs : Squarefree d := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hn; exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hn)
    · exact fun p hp => (hpr p hp).squarefree
  have hden : gProd chenG d = 1 / (d.totient : ℝ) := by
    rw [← squarefree_density hs]; unfold gProd
    apply prod_congr rfl
    intro p hp
    have hpA : p ∈ A := by rwa [show d.primeFactors = A from SieveDirect.primeFactors_prod_of_prime_sd hpr] at hp
    simp [chenG, (sifting_spec (hA hpA)).2.1]
  have hq0 := Nat.mul_pos hrp.pos hd0
  have hres : (Nat.mod N (r*d)).Coprime (r*d) := by
    change (N % (r*d)).gcd (r*d) = 1
    rw [← Nat.gcd_rec (r*d) N, Nat.gcd_comm]
    exact hcopN.symm
  rw [marked_divMass N r d hrd, hden, show 1 / (d.totient : ℝ) * (li2 N / r.totient) = li2 N / (r*d).totient by
    rw [Nat.totient_mul hrd, Nat.cast_mul]; ring]
  exact PrimeBV.abs_primeAPCount_sub_li2_le_max (by positivity) le_rfl (Nat.mod_lt N hq0) hres

private def primesProduct (r : ℕ) (P : Finset ℕ × Finset ℕ) : ℕ := r * ∏ p ∈ P.1 ∪ P.2, p

private theorem split_product_inj {Q U : Finset ℕ} {r : ℕ} (hr : 0 < r) (hd : Disjoint Q U)
    (hp : ∀ p ∈ Q ∪ U, p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (primesProduct r) ((Q.powerset ×ˢ (U.powerset.filter W)) : Finset _) := by
  rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
  obtain ⟨ha,hb⟩ := mem_product.mp h₁
  obtain ⟨hc,hc'⟩ := mem_product.mp h₂
  have hA := mem_powerset.mp ha
  have hB := mem_powerset.mp (mem_filter.mp hb).1
  have hC := mem_powerset.mp hc
  have hD := mem_powerset.mp (mem_filter.mp hc').1
  have union_eq : a ∪ b = c ∪ d := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd (fun p h => hp p (union_subset_union hA hB h)),
      ← SieveDirect.primeFactors_prod_of_prime_sd (fun p h => hp p (union_subset_union hC hD h))]
    exact congrArg Nat.primeFactors (Nat.eq_of_mul_eq_mul_left hr he)
  have dis := Finset.disjoint_left.mp hd
  apply Prod.ext
  · ext p; have huv := Finset.ext_iff.mp union_eq p; simp only [mem_union] at huv
    by_cases hQ : p ∈ Q <;> by_cases hU : p ∈ U <;> grind
  · ext p; have huv := Finset.ext_iff.mp union_eq p; simp only [mem_union] at huv
    by_cases hQ : p ∈ Q <;> by_cases hU : p ∈ U <;> grind

/-- The explicit positive error in the upper linear sieve for a single marked family. -/
noncomputable def sieveError (N : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ marks N, SieveDirect.riRemX (markedSet N r) (fun _ => 1) (gProd chenG)
    (li2 N / r.totient) (small N u) (large N u) (DPlus (level N r))

private theorem support_bound {N r : ℕ} {u : ℝ} (hN : 1 < N) (hr : r ∈ marks N)
    {S T : Finset ℕ} (hs : S ⊆ small N u) (ht : T ⊆ large N u) (hw : DPlus (level N r) T) :
    ((primesProduct r (S,T) : ℕ) : ℝ) ≤ SieveDirect.prodSmallPrimes u * (N : ℝ)^totalLevel := by
  have hrp := (mark_spec hr).1
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlevel := (Real.one_lt_rpow hN1 (by norm_num [leftEdge] : 0 < leftEdge)).trans_le (cutoff_le_level hN hr)
  have hSQ : S ⊆ SieveDirect.smallPrimeSet u := by
    intro p hp
    obtain ⟨hP,hpu⟩ := mem_filter.mp (hs hp)
    have hh := sifting_spec hP
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpu), hh.1, hh.2.1⟩
  have hsle : (∏ p ∈ S, (p : ℝ)) ≤ SieveDirect.prodSmallPrimes u :=
    prod_le_prod_of_subset_of_one_le₀ hSQ (fun p hp => Nat.cast_nonneg _) (fun p hp _ => by
      exact_mod_cast (mem_filter.mp hp).2.1.one_le)
  have htlt := DPlus_prod_lt _ T hlevel hw
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrp.pos
  unfold primesProduct
  rw [Finset.prod_union ((split_sifting N u).1.mono hs ht)]
  push_cast
  calc
    _ ≤ (r : ℝ) * (SieveDirect.prodSmallPrimes u * level N r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsle htlt.le (by positivity) (SieveDirect.prodSmallPrimes_pos u).le) hrR.le
    _ = _ := by unfold level; field_simp [hrR.ne']

private theorem sieveError_le {N M : ℕ} (u : ℝ)
    (hM : ∀ r ∈ marks N, ∀ S ⊆ small N u, ∀ T ⊆ large N u, DPlus (level N r) T →
      primesProduct r (S,T) ≤ M) : sieveError N u ≤
      ∑ q ∈ Icc 1 M, (q.divisors.card : ℝ) * maxPrimeAPError N q := by
  classical
  let H := fun q : ℕ => maxPrimeAPError N q
  have oneMark (r : ℕ) (hr : r ∈ marks N) :
      SieveDirect.riRemX (markedSet N r) (fun _ => 1) (gProd chenG) (li2 N / r.totient)
          (small N u) (large N u) (DPlus (level N r)) ≤
        ∑ q ∈ (Icc 1 M).filter (fun q => r ∣ q), H q := by
    let Q := small N u
    let U := large N u
    let W := DPlus (level N r)
    let pairs := Q.powerset ×ˢ U.powerset.filter W
    have hprime : ∀ p ∈ Q ∪ U, Nat.Prime p := fun p hp => (sifting_spec ((split_sifting N u).2 ▸ hp)).1
    have heach {a : Finset ℕ × Finset ℕ} (ha : a ∈ pairs) :
        a.1 ⊆ Q ∧ a.2 ⊆ U ∧ W a.2 := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp ha
      exact ⟨mem_powerset.mp h₁, mem_powerset.mp (mem_filter.mp h₂).1, (mem_filter.mp h₂).2⟩
    have inj := split_product_inj (mark_spec hr).1.pos (split_sifting N u).1 hprime W
    unfold SieveDirect.riRemX
    rw [← sum_product']
    calc
      _ ≤ ∑ a ∈ pairs, H (primesProduct r a) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨h₁,h₂,_⟩ := heach ha
        exact residual_term hr _ (fun _ hx => (split_sifting N u).2 ▸ union_subset_union h₁ h₂ hx)
      _ = ∑ q ∈ pairs.image (primesProduct r), H q := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => PrimeBV.maxPrimeAPError_nonneg _ _)
        apply image_subset_iff.mpr
        intro a ha
        obtain ⟨h₁,h₂,hw⟩ := heach ha
        have hpos : 0 < primesProduct r a := Nat.mul_pos (mark_spec hr).1.pos
          (prod_pos (fun p hp => (hprime p (union_subset_union h₁ h₂ hp)).pos))
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hM r hr a.1 h₁ a.2 h₂ hw⟩, dvd_mul_right _ _⟩
  refine (sum_le_sum oneMark).trans ?_
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (PrimeBV.maxPrimeAPError_nonneg _ _)
  exact_mod_cast card_le_card (show (marks N).filter (fun r => r ∣ q) ⊆ q.divisors from fun r hr =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, (show 0 < q from (mem_Icc.mp hq).1).ne'⟩)

/-- The actual Rosser upper remainder for the entire first singleton is negligible.
The preliminary sifting threshold is fixed, and the total distribution level is below one half. -/
theorem sieveError_eventually_le (u η : ℝ) (hη : 0 < η) : ∀ᶠ N : ℕ in atTop,
    sieveError N u ≤ η * ChenCore.mainScale N 1 := by
  let σ : ℝ := 999 / 2000
  obtain ⟨C,hC,hbv⟩ := PrimeBV.max_prime_bv_weighted σ (by norm_num [σ]) 1 3 (by norm_num)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hK := ((tendsto_rpow_atTop (by norm_num [σ,totalLevel] : 0 < σ-totalLevel)).comp hcast).eventually_ge_atTop
    (SieveDirect.prodSmallPrimes u)
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (2*C/η)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hK, hcast.eventually hbv, hlog] with N hN hK hBV hL
  have hn1 : 1 < N := by omega
  have hnR : (1 : ℝ) < N := by exact_mod_cast hn1
  have hn0 := zero_lt_one.trans hnR
  have hlog0 := Real.log_pos hnR
  have hM := sieveError_le (N := N) (M := ⌊(N : ℝ)^σ⌋₊) u (by
    intro r hr S hs T ht hw
    apply Nat.le_floor
    refine (support_bound hn1 hr hs ht hw).trans ?_
    calc
      _ ≤ (N : ℝ) ^ (σ-totalLevel) * (N : ℝ)^totalLevel := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0, sub_add_cancel])
  have hb : sieveError N u ≤ C * (N : ℝ) / (Real.log N) ^ 3 := by
    refine hM.trans ?_
    simpa [Real.rpow_neg hlog0.le, div_eq_mul_inv] using hBV
  have hscale := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) (by decide)
  simp only [Nat.cast_one, one_mul] at hscale
  have hcoef : 2*C ≤ η * Real.log N := by simpa [mul_comm] using (div_le_iff₀ hη).mp hL
  calc
    _ ≤ C * (N : ℝ) / (Real.log N)^3 := hb
    _ = (2*C / Real.log N) * ((1/2 : ℝ) * N / (Real.log N)^2) := by field_simp
    _ ≤ η * ((1/2 : ℝ) * N / (Real.log N)^2) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog0).mpr hcoef) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale hη.le

end ChenComplementResearch.FirstSingle
