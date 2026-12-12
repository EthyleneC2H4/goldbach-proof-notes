import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV

open Finset Filter
open scoped BigOperators Topology

namespace ChenComplementResearch

/-- Actual source primes in the unmarked shifted-prime sieve. -/
def sourcePrimes (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ¬ p ∣ N

/-- The divisor mass of the shifted sequence, indexed by its source prime. -/
def divisorPrimes (N d : ℕ) : Finset ℕ :=
  (sourcePrimes N).filter fun p => d ∣ N - p

private def allPrimes (N : ℕ) : Finset ℕ := (Icc 1 N).filter Nat.Prime

private def progressionPrimes (N d : ℕ) : Finset ℕ :=
  (allPrimes N).filter fun p => Nat.mod p d = Nat.mod N d

private theorem source_eq_sdiff {N : ℕ} (hN : 0 < N) :
    sourcePrimes N = allPrimes N \ N.divisors := by
  apply Finset.ext
  intro p
  constructor
  · intro h
    obtain ⟨hr, hp, hnd⟩ := mem_filter.mp h
    have hlt := mem_range.mp hr
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hlt.le⟩, hp⟩,
      fun hm => hnd (Nat.mem_divisors.mp hm).1⟩
  · intro h
    obtain ⟨hall, hn⟩ := mem_sdiff.mp h
    obtain ⟨hi, hp⟩ := mem_filter.mp hall
    have hnd : ¬ p ∣ N := fun hd => hn (Nat.mem_divisors.mpr ⟨hd, hN.ne'⟩)
    have hlt := lt_of_le_of_ne (mem_Icc.mp hi).2 (fun he => hnd (by simp [he]))
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hp, hnd⟩

private theorem divisor_eq_sdiff {N : ℕ} (hN : 0 < N) (d : ℕ) :
    divisorPrimes N d = progressionPrimes N d \ N.divisors := by
  apply Finset.ext
  intro p
  simp only [divisorPrimes, source_eq_sdiff hN, progressionPrimes, mem_filter]
  by_cases hp : p ∈ allPrimes N
  · have hpN : p ≤ N := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hmod : d ∣ N - p ↔ Nat.mod p d = Nat.mod N d := (Nat.modEq_iff_dvd' hpN).symm
    simp [hp, hmod, and_comm]
  · simp [hp]

private theorem progression_card (N d : ℕ) :
    (progressionPrimes N d).card = ChenCore.primeAPCount (N : ℝ) d (Nat.mod N d) := by
  unfold ChenCore.primeAPCount progressionPrimes allPrimes
  rw [Nat.floor_natCast]
  congr 1
  ext p
  simp only [mem_filter]
  tauto

private theorem removed_divisors_bound (S : Finset ℕ) (N : ℕ) :
    |(((S \ N.divisors).card : ℕ) : ℝ) - S.card| ≤ (N.divisors.card : ℝ) := by
  have hs : (((S \ N.divisors).card : ℕ) : ℝ) + (S ∩ N.divisors).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S N.divisors
  have hi : ((S ∩ N.divisors).card : ℝ) ≤ N.divisors.card := by
    exact_mod_cast (card_le_card (inter_subset_right : S ∩ N.divisors ⊆ N.divisors))
  rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ (S ∩ N.divisors).card by positivity])]
  linarith

set_option maxHeartbeats 800000 in
private theorem pointwise_bound {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    (hcop : N.Coprime d) :
    |((divisorPrimes N d).card : ℝ) - (sourcePrimes N).card / (d.totient : ℝ)| ≤
      ChenCore.maxPrimeAPError (N : ℝ) d + 2 * N.divisors.card +
        |((allPrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)| * (1 / (d.totient : ℝ)) := by
  have hphi : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hpos : (0 : ℝ) < d.totient := lt_of_lt_of_le zero_lt_one hphi
  have hres : (Nat.mod N d).Coprime d := by
    change (N % d).gcd d = 1
    change N.gcd d = 1 at hcop
    rwa [← Nat.gcd_rec d N, Nat.gcd_comm]
  have hap := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ))
    (x := (N : ℝ)) (by positivity) le_rfl (Nat.mod_lt N hd) hres
  have hs := removed_divisors_bound (progressionPrimes N d) N
  rw [← divisor_eq_sdiff hN, progression_card] at hs
  have hm := removed_divisors_bound (allPrimes N) N
  rw [← source_eq_sdiff hN] at hm
  let e := |((allPrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)|
  have hmass : |((sourcePrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)| ≤ N.divisors.card + e :=
    (abs_sub_le ((sourcePrimes N).card : ℝ) ((allPrimes N).card : ℝ) (ChenCore.li2 (N : ℝ))).trans
      (add_le_add hm (le_refl e))
  have h1 := (abs_sub_le ((divisorPrimes N d).card : ℝ)
    (ChenCore.primeAPCount (N : ℝ) d (Nat.mod N d) : ℝ)
    (ChenCore.li2 (N : ℝ) / d.totient)).trans (add_le_add hs hap)
  have h2 : |ChenCore.li2 (N : ℝ) / (d.totient : ℝ) -
      (sourcePrimes N).card / (d.totient : ℝ)| ≤ N.divisors.card + e / d.totient := by
    rw [← sub_div, abs_div, abs_of_pos hpos, abs_sub_comm]
    refine (div_le_div_of_nonneg_right hmass hpos.le).trans ?_
    rw [add_div]
    exact add_le_add (div_le_self (by positivity : (0 : ℝ) ≤ N.divisors.card) hphi) (le_refl _)
  have ht := (abs_sub_le ((divisorPrimes N d).card : ℝ)
    (ChenCore.li2 (N : ℝ) / d.totient) ((sourcePrimes N).card / (d.totient : ℝ))).trans
      (add_le_add h1 h2)
  dsimp only [e] at ht
  linarith only [ht, show |((allPrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)| *
    (1 / (d.totient : ℝ)) = |((allPrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)| /
    (d.totient : ℝ) by ring]

/-- A sub-half range of the actual, naturally centered, shifted-prime sieve remainder.
The same constants work for every subset of admissible moduli and every bounded weight. -/
theorem subhalf_shifted_prime_remainder (σ A : ℝ) (hσ₀ : 0 < σ) (hσ : σ < 1 / 2)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        S ⊆ (Icc 1 ⌊(N : ℝ) ^ σ⌋₊).filter (fun d : ℕ => N.Coprime d) →
        (∀ d ∈ S, |w d| ≤ 1) →
        (∑ d ∈ S, |w d| * |((divisorPrimes N d).card : ℝ) -
          (sourcePrimes N).card / (d.totient : ℝ)|) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  classical
  obtain ⟨C₁, hC₁, hbv⟩ := PrimeBV.max_prime_bv_weighted σ hσ 0 A hA
  obtain ⟨C₂, hC₂, hpnt⟩ := PrimeBV.pnt_li2_error (A + 1) (by linarith)
  obtain ⟨C₃, hC₃, htau⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 1
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlogpow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hNatural := tendsto_natCast_atTop_atTop (R := ℝ)
  let C := C₁ + 2 * C₃ + 2 * Real.exp 1 * C₂
  have hev : ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      S ⊆ (Icc 1 ⌊(N : ℝ) ^ σ⌋₊).filter (fun d : ℕ => N.Coprime d) →
      (∀ d ∈ S, |w d| ≤ 1) →
      (∑ d ∈ S, |w d| * |((divisorPrimes N d).card : ℝ) -
        (sourcePrimes N).card / (d.totient : ℝ)|) ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hNatural.eventually hbv,
      hNatural.eventually hpnt, hNatural.eventually hlogpow, hlog] with N hN hBV hPNT hLP hL
    intro S w hS hw
    let D := ⌊(N : ℝ) ^ σ⌋₊
    let L := Real.log (N : ℝ)
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNR
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    have hDle : (D : ℝ) ≤ (N : ℝ) ^ σ := Nat.floor_le (Real.rpow_nonneg hNpos.le σ)
    have hD1 : 1 ≤ D := Nat.le_floor (Real.one_le_rpow hNR hσ₀.le)
    have hDsmall := hDle.trans (Real.rpow_le_rpow_of_exponent_le hNR hσ.le)
    have hDN : (D : ℝ) ≤ N := by
      simpa using hDle.trans (Real.rpow_le_rpow_of_exponent_le hNR (show σ ≤ 1 by linarith))
    have hSD : S ⊆ Icc 1 D := fun d hd => (mem_filter.mp (hS hd)).1
    have hCard : (S.card : ℝ) ≤ D := by
      exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card hSD : S.card ≤ D)
    let e := |((allPrimes N).card : ℝ) - ChenCore.li2 (N : ℝ)|
    have he : e ≤ C₂ * (N : ℝ) * L ^ (-(A+1)) := by
      simpa [e, L, allPrimes] using hPNT
    have hInv : (∑ d ∈ S, 1 / (d.totient : ℝ)) ≤ 2 * Real.exp 1 * L := by
      refine (sum_le_sum_of_subset_of_nonneg hSD (fun d _ _ => by positivity)).trans
        ((ExceptionalModuli.sum_inv_totient_le D hD1).trans ?_)
      have hlogD := Real.log_le_log (by exact_mod_cast (show 0 < D by omega)) hDN
      dsimp [L] at *
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (D : ℝ) ≤
        2 * Real.log (N : ℝ) by linarith) (Real.exp_pos 1).le]
    have herrBV : (∑ d ∈ S, ChenCore.maxPrimeAPError (N : ℝ) d) ≤ C₁ * (N : ℝ) * L ^ (-A) := by
      apply (sum_le_sum_of_subset_of_nonneg hSD (fun d _ _ => PrimeBV.maxPrimeAPError_nonneg _ _)).trans
      simpa [D, L] using hBV
    have hTau : (N.divisors.card : ℝ) ≤ C₃ * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using htau N (by omega)
    have hPow : (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ) * L ^ A ≤ N := by
      calc
        _ ≤ (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ) * (N : ℝ) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left hLP (by positivity)
        _ = _ := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    have hScaled : (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ) ≤
        (N : ℝ) * L ^ (-A) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).mpr hPow
    have hCount : (S.card : ℝ) * (2 * (N.divisors.card : ℝ)) ≤
        (2 * C₃) * ((N : ℝ) * L ^ (-A)) := by
      calc
        _ ≤ (N : ℝ) ^ (1/2 : ℝ) * (2 * (C₃ * (N : ℝ) ^ (1/4 : ℝ))) :=
          mul_le_mul (hCard.trans hDsmall) (by linarith only [hTau])
            (by positivity) (by positivity)
        _ = (2 * C₃) * ((N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hScaled (by positivity)
    have hMass : e * (∑ d ∈ S, 1 / (d.totient : ℝ)) ≤
        (2 * Real.exp 1 * C₂) * ((N : ℝ) * L ^ (-A)) := by
      calc
        _ ≤ (C₂ * (N : ℝ) * L ^ (-(A+1))) * (2 * Real.exp 1 * L) :=
          mul_le_mul he hInv (sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ = _ := by
          have hCombine : L ^ (-(A+1)) * L = L ^ (-A) := by
            conv_lhs => rhs; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 1; ring
          linear_combination (C₂ * (N : ℝ) * (2 * Real.exp 1)) * hCombine
    calc
      _ ≤ ∑ d ∈ S, (ChenCore.maxPrimeAPError (N : ℝ) d + 2 * (N.divisors.card : ℝ) +
          e * (1 / (d.totient : ℝ))) := by
        apply sum_le_sum
        intro d hd
        have hD := mem_filter.mp (hS hd)
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw d hd)).trans
          (pointwise_bound (by omega) (mem_Icc.mp hD.1).1 hD.2)
      _ = (∑ d ∈ S, ChenCore.maxPrimeAPError (N : ℝ) d) + S.card * (2 * (N.divisors.card : ℝ)) +
          e * (∑ d ∈ S, 1 / (d.totient : ℝ)) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ _ := by dsimp [C]; linarith only [herrBV,hCount,hMass]
  obtain ⟨N₀,h⟩ := eventually_atTop.mp hev
  exact ⟨C, by dsimp [C]; positivity, max 3 N₀, le_max_left _ _, fun N hN =>
    h N ((le_max_right _ _).trans hN)⟩

end ChenComplementResearch
