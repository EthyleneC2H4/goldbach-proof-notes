import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.RoughSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownArtin

abbrev FactorTriple := ℕ × (ℕ × ℕ)

def tripleProduct (t : FactorTriple) : ℕ := t.1 * (t.2.1 * t.2.2)

def tripleShift (t : FactorTriple) : ℕ := 4 * tripleProduct t + 1

noncomputable def orderedFactorTriples (α : ℝ) (X : ℕ) : Finset FactorTriple := by
  classical
  let factors := (Finset.Icc 2 X).filter (fun q : ℕ => q.Prime ∧ (X : ℝ) ^ α < (q : ℝ))
  exact (factors ×ˢ (factors ×ˢ factors)).filter fun t => tripleShift t ≤ X

noncomputable def siftedFactorTriples (α : ℝ) (X : ℕ) : Finset FactorTriple := by
  classical
  exact (orderedFactorTriples α X).filter fun t =>
    Nat.mod (tripleShift t) 240 = 53 ∧
      ∀ l : ℕ, l.Prime → l ≤ Nat.sqrt X → ¬ l ∣ 240 → ¬ l ∣ tripleShift t

noncomputable def repeatedFactorPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (tripleFactorPrimes α X).filter fun p => ¬ ((p - 1) / 4).primeFactorsList.Nodup

noncomputable def largeDistinctFactorPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (tripleFactorPrimes α X).filter fun p =>
    ((p - 1) / 4).primeFactorsList.Nodup ∧ Nat.sqrt X < p

private theorem primeFactorsList_three {m : ℕ} (h : m.primeFactorsList.length = 3) :
    ∃ a b c : ℕ, m.primeFactorsList = [a, b, c] := by
  generalize he : m.primeFactorsList = l at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, rfl⟩
  · simp at h

theorem sorted_factorization_of_mem_tripleFactorPrimes {α : ℝ} {X p : ℕ}
    (hp : p ∈ tripleFactorPrimes α X) :
    ∃ a b c : ℕ, ((p - 1) / 4).primeFactorsList = [a, b, c] ∧
      a ≤ b ∧ b ≤ c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      (X : ℝ) ^ α < (a : ℝ) ∧ (X : ℝ) ^ α < (b : ℝ) ∧ (X : ℝ) ^ α < (c : ℝ) ∧
      tripleShift (a, b, c) = p := by
  classical
  obtain ⟨hR, hLen⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpX, hpP, hpMod, hRough⟩ := Finset.mem_filter.mp hR
  let m := (p - 1) / 4
  have hp53 := progression_le hpMod
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨a, b, c, hlist⟩ := primeFactorsList_three hLen
  have hsorted : List.Pairwise (· ≤ ·) [a, b, c] := by
    rw [← hlist]
    exact (Nat.primeFactorsList_sorted m).pairwise
  have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
  have hbc : b ≤ c :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
  have ha : a ∈ m.primeFactorsList := by rw [hlist]; simp
  have hb : b ∈ m.primeFactorsList := by rw [hlist]; simp
  have hc : c ∈ m.primeFactorsList := by rw [hlist]; simp
  have hpa := Nat.prime_of_mem_primeFactorsList ha
  have hpb := Nat.prime_of_mem_primeFactorsList hb
  have hpc := Nat.prime_of_mem_primeFactorsList hc
  have hprod := Nat.prod_primeFactorsList hm0
  rw [hlist] at hprod
  have hm : a * (b * c) = m := by simpa using hprod
  refine ⟨a, b, c, hlist, hab, hbc, hpa, hpb, hpc,
    hRough a hpa (Nat.dvd_of_mem_primeFactorsList ha),
    hRough b hpb (Nat.dvd_of_mem_primeFactorsList hb),
    hRough c hpc (Nat.dvd_of_mem_primeFactorsList hc), ?_⟩
  change 4 * (a * (b * c)) + 1 = p
  have hf := (quotient_progression hpMod).1
  change p - 1 = 4 * m at hf
  omega

private def sixPermutations (a b c : ℕ) : Finset FactorTriple :=
  {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}

private theorem sixPermutations_card {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sixPermutations a b c).card = 6 := by
  simp [sixPermutations, Finset.card_insert_of_notMem, hab, hac, hbc,
    hab.symm, hac.symm, hbc.symm]

private theorem factor_in_interval {X p a b c : ℕ}
    (h : tripleShift (a, b, c) = p) (hpX : p ≤ X)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) : a ∈ Finset.Icc 2 X := by
  have hm : tripleProduct (a, b, c) ≤ X := by
    unfold tripleShift at h
    omega
  have hdiv : a ∣ tripleProduct (a, b, c) := ⟨b * c, rfl⟩
  have hpos : 0 < tripleProduct (a, b, c) := Nat.mul_pos ha.pos (Nat.mul_pos hb.pos hc.pos)
  exact Finset.mem_Icc.mpr ⟨ha.two_le, (Nat.le_of_dvd hpos hdiv).trans hm⟩

private theorem perm_fiber_subset {α : ℝ} {X p a b c : ℕ}
    (hp : p.Prime) (hpX : p ≤ X) (hmod : Nat.mod p 240 = 53) (hpbig : Nat.sqrt X < p)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hla : (X : ℝ) ^ α < (a : ℝ)) (hlb : (X : ℝ) ^ α < (b : ℝ))
    (hlc : (X : ℝ) ^ α < (c : ℝ))
    (hprod : tripleShift (a, b, c) = p) :
    sixPermutations a b c ⊆ (siftedFactorTriples α X).filter (fun t => tripleShift t = p) := by
  classical
  let F := (Finset.Icc 2 X).filter (fun q : ℕ => q.Prime ∧ (X : ℝ) ^ α < (q : ℝ))
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨factor_in_interval hprod hpX ha hb hc, ha, hla⟩
  have hbF : b ∈ F := by
    have hpba : tripleShift (b, a, c) = p := by simpa [tripleShift, tripleProduct, mul_left_comm] using hprod
    exact Finset.mem_filter.mpr ⟨factor_in_interval hpba hpX hb ha hc, hb, hlb⟩
  have hcF : c ∈ F := by
    have hpca : tripleShift (c, a, b) = p := by
      simpa [tripleShift, tripleProduct, mul_comm, mul_assoc, mul_left_comm] using hprod
    exact Finset.mem_filter.mpr ⟨factor_in_interval hpca hpX hc ha hb, hc, hlc⟩
  intro t ht
  have hcases : t = (a, b, c) ∨ t = (a, c, b) ∨ t = (b, a, c) ∨
      t = (b, c, a) ∨ t = (c, a, b) ∨ t = (c, b, a) := by simpa [sixPermutations] using ht
  have htF : t ∈ F ×ˢ (F ×ˢ F) := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [haF, hbF, hcF]
  have heq : tripleShift t = p := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [tripleShift, tripleProduct, mul_comm, mul_assoc, mul_left_comm] using hprod
  have htpool : t ∈ orderedFactorTriples α X := Finset.mem_filter.mpr ⟨htF, heq ▸ hpX⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨htpool, ?_⟩, heq⟩
  rw [heq]
  refine ⟨hmod, fun l hl hlX _ hd => ?_⟩
  exact (hlX.trans_lt hpbig).ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd)

theorem six_mul_largeDistinct_le_sifted (α : ℝ) (X : ℕ) :
    6 * (largeDistinctFactorPrimes α X).card ≤ (siftedFactorTriples α X).card := by
  classical
  let T := largeDistinctFactorPrimes α X
  let S := siftedFactorTriples α X
  have hcard (p : ℕ) (hp : p ∈ T) : 6 ≤ (S.filter (fun t => tripleShift t = p)).card := by
    obtain ⟨hpT, hnodup, hgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR, _⟩ := Finset.mem_filter.mp hpT
    obtain ⟨hpI, hpP, hpMod, _⟩ := Finset.mem_filter.mp hpR
    obtain ⟨a, b, c, hList, _, _, ha, hb, hc, hLa, hLb, hLc, hProd⟩ :=
      sorted_factorization_of_mem_tripleFactorPrimes hpT
    rw [hList] at hnodup
    have hNe : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      simpa [List.nodup_cons, and_assoc] using hnodup
    rw [← sixPermutations_card hNe.1 hNe.2.1 hNe.2.2]
    exact Finset.card_le_card (perm_fiber_subset hpP (Finset.mem_Icc.mp hpI).2 hpMod hgt
      ha hb hc hLa hLb hLc hProd)
  calc
    6 * T.card = ∑ _p ∈ T, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ T, (S.filter (fun t => tripleShift t = p)).card :=
      Finset.sum_le_sum (fun _p hp => hcard _ hp)
    _ = (S.filter (fun t => tripleShift t ∈ T)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ S.card := Finset.card_filter_le _ _

private theorem repeated_power_pair {α : ℝ} {X p : ℕ} (hp : p ∈ repeatedFactorPrimes α X) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ (X : ℝ) ^ α < (q : ℝ) ∧ (X : ℝ) ^ α < (r : ℝ) ∧
      p = 4 * (q ^ 2 * r) + 1 := by
  classical
  obtain ⟨hpT, hRep⟩ := Finset.mem_filter.mp hp
  obtain ⟨a, b, c, hList, _, _, ha, hb, hc, hLa, hLb, hLc, hProd⟩ :=
    sorted_factorization_of_mem_tripleFactorPrimes hpT
  have hne : a = b ∨ a = c ∨ b = c := by
    by_contra! h
    exact hRep (by rw [hList]; simp [List.nodup_cons, h.1, h.2.1, h.2.2])
  change 4 * (a * (b * c)) + 1 = p at hProd
  rcases hne with rfl | rfl | rfl
  · exact ⟨a, c, ha, hc, hLa, hLc, by rw [← hProd]; ring⟩
  · exact ⟨a, b, ha, hb, hLa, hLb, by rw [← hProd]; ring⟩
  · exact ⟨b, a, hb, ha, hLb, hLa, by rw [← hProd]; ring⟩

theorem repeatedFactorPrimes_card_le {α : ℝ} {X : ℕ} (hX : 0 < X) :
    (repeatedFactorPrimes α X).card ≤ ⌈(X : ℝ) ^ (1 - 2 * α)⌉₊ ^ 2 := by
  classical
  let n : ℕ := ⌈(X : ℝ) ^ (1 - 2 * α)⌉₊
  let B := Finset.range n ×ˢ Finset.range n
  let F : ℕ × ℕ → ℕ := fun t => 4 * (t.1 ^ 2 * t.2) + 1
  have hsub : repeatedFactorPrimes α X ⊆ B.image F := by
    intro p hP
    obtain ⟨q, r, hq, hr, hql, hrl, hprod⟩ := repeated_power_pair hP
    have hpT := (Finset.mem_filter.mp hP).1
    have hpR := (Finset.mem_filter.mp hpT).1
    have hpX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpR).1).2
    have hmX : q ^ 2 * r ≤ X := by omega
    have hXR : (0 : ℝ) < X := by exact_mod_cast hX
    let z : ℝ := (X : ℝ) ^ α
    have hz : 0 < z := Real.rpow_pos_of_pos hXR _
    have hz2 : (X : ℝ) ^ (2 * α) = z ^ 2 := by
      rw [mul_comm, Real.rpow_mul hXR.le]
      exact Real.rpow_natCast _ 2
    have hlim : (X : ℝ) ^ (1 - 2 * α) = (X : ℝ) / z ^ 2 := by
      rw [Real.rpow_sub hXR, Real.rpow_one, hz2]
    have hmXR : (q : ℝ) ^ 2 * (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr.pos
    have hqZ : z < (q : ℝ) := hql
    have hrZ : z < (r : ℝ) := hrl
    have hqmul : (q : ℝ) * z ^ 2 < (q : ℝ) ^ 2 * (r : ℝ) := by
      rw [pow_two, pow_two, mul_assoc]
      exact mul_lt_mul_of_pos_left (mul_lt_mul'' hqZ hrZ hz.le hz.le) hqR
    have hrmul : (r : ℝ) * z ^ 2 < (q : ℝ) ^ 2 * (r : ℝ) := by
      rw [mul_comm (r : ℝ), pow_two, pow_two]
      exact mul_lt_mul_of_pos_right (mul_lt_mul'' hqZ hqZ hz.le hz.le) hrR
    have hqLt : q < n := (Nat.lt_ceil).mpr (hlim ▸ ((lt_div_iff₀ (sq_pos_of_pos hz)).mpr (hqmul.trans_le hmXR)))
    have hrLt : r < n := (Nat.lt_ceil).mpr (hlim ▸ ((lt_div_iff₀ (sq_pos_of_pos hz)).mpr (hrmul.trans_le hmXR)))
    exact Finset.mem_image.mpr ⟨(q, r), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hqLt, Finset.mem_range.mpr hrLt⟩, hprod.symm⟩
  calc
    (repeatedFactorPrimes α X).card ≤ (B.image F).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = n ^ 2 := by simp [B, pow_two]

theorem tripleFactorPrimes_card_le_sifted {α : ℝ} {X : ℕ} (hX : 0 < X) :
    ((tripleFactorPrimes α X).card : ℝ) ≤ ((siftedFactorTriples α X).card : ℝ) / 6 +
      (⌈(X : ℝ) ^ (1 - 2 * α)⌉₊ : ℝ) ^ 2 + (Nat.sqrt X : ℝ) := by
  classical
  let A := largeDistinctFactorPrimes α X
  let R := repeatedFactorPrimes α X
  let E := Finset.Icc 1 (Nat.sqrt X)
  have hsub : tripleFactorPrimes α X ⊆ (A ∪ R) ∪ E := by
    intro p hp
    by_cases hn : ((p - 1) / 4).primeFactorsList.Nodup
    · by_cases hs : Nat.sqrt X < p
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hn, hs⟩))
      · have hpR := (Finset.mem_filter.mp hp).1
        have hpX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpR).1).1
        exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hn⟩))
  have hcard : (tripleFactorPrimes α X).card ≤ A.card + R.card + E.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le (A ∪ R) E).trans
      (Nat.add_le_add_right (Finset.card_union_le A R) E.card))
  have hA : (A.card : ℝ) ≤ ((siftedFactorTriples α X).card : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6), mul_comm]
    exact_mod_cast six_mul_largeDistinct_le_sifted α X
  have hR : (R.card : ℝ) ≤ (⌈(X : ℝ) ^ (1 - 2 * α)⌉₊ : ℝ) ^ 2 := by
    exact_mod_cast repeatedFactorPrimes_card_le (α := α) hX
  have hE : (E.card : ℝ) ≤ Nat.sqrt X := by
    exact_mod_cast (show E.card ≤ Nat.sqrt X by simp [E, Nat.card_Icc])
  exact (show ((tripleFactorPrimes α X).card : ℝ) ≤ (A.card : ℝ) + R.card + E.card by
    exact_mod_cast hcard).trans (add_le_add (add_le_add hA hR) hE)

end Conjectures.Goldbach.HeathBrownArtin
