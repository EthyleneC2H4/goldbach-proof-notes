import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- The following window lemma is adapted from qubyyang's
-- SmoothTriplesShortLagWindow.lean (goldbach-proofs ca154c3eb).
-- We localize its name before applying it separately in each class.

open scoped BigOperators

private theorem residueWindowBase : (by
  classical
  exact
    ∀ (H K : ℕ) (b : ℕ → ℝ), 0 < H → 0 < K →
    let A := fun h : ℕ => ∑ q ∈ Finset.Icc 1 (H-h), b q * b (q+h)
    (K : ℝ)^2 * (∑ q ∈ Finset.Icc 1 H, b q)^2 ≤
      ((H : ℝ) + K - 1) * ((K : ℝ) * A 0 +
        2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h)) := by
  classical
  intro H K b hH hK
  dsimp only
  let S := Finset.Icc 1 H
  let T := Finset.Icc 1 (H + K - 1)
  let w (t q : ℕ) : ℝ := if q ≤ t ∧ t < q + K then b q else 0
  let W (t : ℕ) : ℝ := ∑ q ∈ S, w t q
  let F (q r : ℕ) : ℝ := ∑ t ∈ T, w t q * w t r
  let A (h : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 (H-h), b q * b (q+h)
  change (K : ℝ)^2 * (∑ q ∈ S, b q)^2 ≤
    ((H : ℝ) + K - 1) * ((K : ℝ) * A 0 +
      2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h)

  -- Count the window endpoints in any half-open interval inside the support.
  have hCount (a c : ℕ) (ha : 1 ≤ a) (hc : c ≤ H + K) (v : ℝ) :
      (∑ t ∈ T, if a ≤ t ∧ t < c then v else 0) = ((c-a : ℕ) : ℝ) * v := by
    rw [← Finset.sum_filter]
    have hfilter : T.filter (fun t => a ≤ t ∧ t < c) = Finset.Ico a c := by
      ext t
      simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hfilter, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

  have hTotal : (∑ t ∈ T, W t) = (K : ℝ) * ∑ q ∈ S, b q := by
    unfold W
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_Icc.mp hq
    simpa only [w, Nat.add_sub_cancel_left] using
      hCount q (q + K) hq'.1 (by omega) (b q)

  -- If q ≤ r, both row entries occur exactly for endpoints in [r, q+K).
  have hOverlap (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) (hqr : q ≤ r) :
      F q r = ((q + K - r : ℕ) : ℝ) * (b q * b r) := by
    have hq' := Finset.mem_Icc.mp hq
    have hr' := Finset.mem_Icc.mp hr
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
      (hCount r (q + K) hr'.1 (by omega) (b q * b r))
    by_cases ht : r ≤ t ∧ t < q + K
    · have h₁ : q ≤ t ∧ t < q + K := by omega
      have h₂ : r ≤ t ∧ t < r + K := by omega
      simp [w, ht, h₁, h₂]
    · simp only [w, ite_eq_right ht]
      by_cases h₁ : q ≤ t ∧ t < q + K
      · have h₂ : ¬ (r ≤ t ∧ t < r + K) := by omega
        rw [ite_eq_left h₁, ite_eq_right h₂, mul_zero]
      · rw [ite_eq_right h₁, zero_mul]

  let D (q r : ℕ) : ℝ := if q = r then (K : ℝ) * (b q * b r) else 0
  let U (q r : ℕ) : ℝ :=
    if q < r ∧ r < q + K then ((K : ℝ) - (r-q : ℕ)) * (b q * b r) else 0
  have hUpper (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) (hlt : q < r) :
      F q r = U q r := by
    rw [hOverlap q r hq hr hlt.le]
    by_cases hshort : r < q + K
    · have hsub : q + K - r = K - (r-q) := by omega
      unfold U
      rw [ite_eq_left ⟨hlt, hshort⟩, hsub, Nat.cast_sub (by omega : r-q ≤ K)]
    · have hzero : q + K - r = 0 := by omega
      simp [U, hshort, hzero]
  have hSymm (q r : ℕ) : F q r = F r q := by
    exact Finset.sum_congr rfl fun t _ => mul_comm (w t q) (w t r)
  have hSplit (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) :
      F q r = D q r + U q r + U r q := by
    rcases lt_trichotomy q r with hlt | heq | hgt
    · rw [hUpper q r hq hr hlt]
      simp [D, U, hlt.ne, not_lt_of_ge hlt.le]
    · subst r
      rw [hOverlap q q hq hq le_rfl]
      simp [D, U]
    · rw [hSymm, hUpper r q hr hq hgt]
      simp [D, U, hgt.ne.symm, not_lt_of_ge hgt.le]

  have hDiag : (∑ q ∈ S, ∑ r ∈ S, D q r) = (K : ℝ) * A 0 := by
    simp only [D, Finset.sum_ite_eq, Finset.mul_sum, A, Nat.sub_zero, Nat.add_zero]
    exact Finset.sum_congr rfl fun q hq => ite_eq_left hq

  -- Reindex the strictly upper triangle by the positive lag r-q.
  have hReindex (q : ℕ) :
      (∑ r ∈ S, U q r) =
        ∑ h ∈ (Finset.Ico 1 K).filter (fun h => q + h ≤ H),
          ((K : ℝ) - h) * (b q * b (q+h)) := by
    unfold U
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun r _ => r-q) (fun h _ => q+h) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢
      omega
    · intro h hh
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter] at hr
      omega
    · intro h _
      omega
    · intro r hr
      simp only [Finset.mem_filter] at hr
      have heq : q + (r-q) = r := by omega
      rw [heq]

  have hOff : (∑ q ∈ S, ∑ r ∈ S, U q r) =
      ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h := by
    simp_rw [hReindex]
    rw [Finset.sum_comm' (t' := Finset.Ico 1 K) (s' := fun h => Finset.Icc 1 (H-h))]
    · simp only [A, Finset.mul_sum]
    · intro q h
      simp only [S, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
      omega

  have hEnergy : (∑ t ∈ T, W t ^ 2) =
      (K : ℝ) * A 0 + 2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h := by
    calc
      (∑ t ∈ T, W t ^ 2) = ∑ t ∈ T, ∑ q ∈ S, ∑ r ∈ S, w t q * w t r := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold W
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => Finset.mul_sum ..
      _ = ∑ q ∈ S, ∑ r ∈ S, F q r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q ∈ S, ∑ r ∈ S, (D q r + U q r + U r q) := by
        exact Finset.sum_congr rfl fun q hq =>
          Finset.sum_congr rfl fun r hr => hSplit q r hq hr
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun q r => U r q), hDiag, hOff]
        rw [two_mul, add_assoc]

  have hCard : (T.card : ℝ) = (H : ℝ) + K - 1 := by
    have hnat : T.card = H + K - 1 := by simp [T]
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ H + K), Nat.cast_add, Nat.cast_one]
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) W
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCauchy
  rw [hTotal, mul_pow, hCard, hEnergy] at hCauchy
  exact hCauchy

-- The sliding window estimate is due to the accepted SmoothTriplesShortLagWindow.
-- We count positive lags in a joint space of residue classes and positions.
-- Developed with OpenAI Codex.
noncomputable section
namespace ModEnergy
open Finset
open scoped Classical

def sid (S : Finset ℕ) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
  b-a = d-c → a = c ∧ b = d
def dif (S : Finset ℕ) := ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2-p.1
def row (B : Finset ℕ) (q r : ℕ) := B.filter fun x => x % q = r
def v (B : Finset ℕ) (a q r j : ℕ) : ℝ := if a+j ∈ row B q r then 1 else 0
def corr (B : Finset ℕ) (a L q r d : ℕ) :=
  ∑ j ∈ Icc 1 (L-d), v B a q r j * v B a q r (j+d)

lemma total {B : Finset ℕ} {a L : ℕ} (hb : B ⊆ Ioc a (a+L)) (q r : ℕ) :
    ∑ j ∈ Icc 1 L, v B a q r j = ((row B q r).card:ℝ) := by
  unfold v
  rw [sum_boole]
  have hc : ((Icc 1 L).filter (fun j => a+j ∈ row B q r)).card = (row B q r).card := by
    refine card_bij (fun j _ => a+j) (fun _ hj => (mem_filter.mp hj).2) ?_ ?_
    · intro i _ j _ he
      omega
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (hb (mem_filter.mp hx).1)
      have he : a+(x-a) = x := by omega
      exact ⟨x-a,mem_filter.mpr ⟨mem_Icc.mpr (by omega),he.symm ▸ hx⟩,he⟩
  rw [hc]

lemma zero_corr {B : Finset ℕ} {a L q : ℕ} (hb : B ⊆ Ioc a (a+L)) (hq : 0 < q) :
    ∑ r ∈ range q, corr B a L q r 0 = (B.card:ℝ) := by
  have he (r : ℕ) : corr B a L q r 0 = ((row B q r).card:ℝ) := by
    rw [← total hb q r,corr,Nat.sub_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [add_zero]
    unfold v
    split <;> simp
  simp_rw [he]
  have h := sum_fiberwise_of_maps_to (s := B) (t := range q) (g := fun x => x % q)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hq)) (fun _ => (1:ℝ))
  simpa only [row,sum_const,nsmul_eq_mul,mul_one] using h

lemma positive_corr {B : Finset ℕ} (hs : sid B) (a L q d : ℕ) (hd : 0 < d) :
    ∑ r ∈ range q, corr B a L q r d ≤ if q ∣ d ∧ d ∈ dif B then (1:ℝ) else 0 := by
  let F := ((range q) ×ˢ Icc 1 (L-d)).filter fun z =>
    a+z.2 ∈ row B q z.1 ∧ a+(z.2+d) ∈ row B q z.1
  have he : (∑ r ∈ range q, corr B a L q r d) = (F.card:ℝ) := by
    unfold F
    rw [← sum_boole,sum_product]
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
    dsimp only [v]
    split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
  rw [he]
  have mem (z : ℕ × ℕ) (hz : z ∈ F) :
      a+z.2 ∈ B ∧ a+(z.2+d) ∈ B ∧ (a+z.2) % q = z.1 ∧ (a+(z.2+d)) % q = z.1 := by
    obtain ⟨h,k⟩ := (mem_filter.mp hz).2
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp k).1,(mem_filter.mp h).2,(mem_filter.mp k).2⟩
  by_cases hn : F.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨ha,hb,hr,hr'⟩ := mem z hz
    have hm : a+z.2 ≡ a+(z.2+d) [MOD q] := hr.trans hr'.symm
    have hq := (Nat.modEq_iff_dvd' (by omega : a+z.2 ≤ a+(z.2+d))).mp hm
    rw [show a+(z.2+d)-(a+z.2)=d by omega] at hq
    have hD : d ∈ dif B := mem_image.mpr ⟨(a+z.2,a+(z.2+d)),
      mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by dsimp;omega⟩,by dsimp;omega⟩
    rw [ite_eq_left ⟨hq,hD⟩]
    have hc : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h1,h2,h3,_⟩ := mem x hx
      obtain ⟨h4,h5,h6,_⟩ := mem y hy
      have h := (hs _ h1 _ h2 _ h4 _ h5 (by omega) (by omega) (by omega)).1
      exact Prod.ext (h3.symm.trans ((congrArg (fun t => t % q) h).trans h6)) (by omega)
    exact_mod_cast hc
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    split <;> norm_num

def cost (B : Finset ℕ) (q d : ℕ) := if q ∣ d ∧ d ∈ dif B then (q:ℝ) else 0

lemma block {B : Finset ℕ} {a L H q Q : ℕ} (hs : sid B) (hb : B ⊆ Ioc a (a+L))
    (hl : 0 < L) (hh : 0 < H) (hq : 0 < q) (hQ : q ≤ Q) :
    (q:ℝ) * (H:ℝ)^2 * (∑ r ∈ range q, ((row B q r).card:ℝ)^2) / ((L:ℝ)+H-1) ≤
    (Q:ℝ)*H*B.card + 2 * ∑ d ∈ Ico 1 H, ((H:ℝ)-d)*cost B q d := by
  have hp : (0:ℝ) < L+ (H:ℝ) - 1 := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hl
    have : (1:ℝ) ≤ H := by exact_mod_cast hh
    linarith
  have h (r : ℕ) : (H:ℝ)^2 * ((row B q r).card:ℝ)^2 ≤
      ((L:ℝ)+H-1) * ((H:ℝ) * corr B a L q r 0 +
        2 * ∑ d ∈ Ico 1 H, ((H:ℝ)-d) * corr B a L q r d) := by
    rw [← total hb q r]
    exact residueWindowBase L H (v B a q r) hl hh
  have t := sum_le_sum (s := range q) (fun r _ => h r)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,zero_corr hb hq,← mul_sum,sum_comm] at t
  simp_rw [← mul_sum] at t
  have u : (∑ d ∈ Ico 1 H, ((H:ℝ)-d) * ∑ r ∈ range q, corr B a L q r d) * q ≤
      ∑ d ∈ Ico 1 H, ((H:ℝ)-d) * cost B q d := by
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd,hlt⟩ := mem_Ico.mp hd
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hlt.le))
    have hx := mul_le_mul_of_nonneg_right (positive_corr hs a L q d hd) (by positivity : (0:ℝ) ≤ q)
    simpa only [cost,ite_mul,one_mul,zero_mul] using hx
  have e : (q:ℝ)*H*B.card ≤ (Q:ℝ)*H*B.card := by gcongr
  rw [div_le_iff₀ hp]
  apply le_trans (b := (q:ℝ) * (((L:ℝ)+H-1) * ((H:ℝ)*B.card +
    2 * ∑ d ∈ Ico 1 H, ((H:ℝ)-d) * ∑ r ∈ range q, corr B a L q r d)))
  · rw [mul_assoc (q:ℝ)]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right e hp.le,mul_le_mul_of_nonneg_right u hp.le]

lemma price {n Q : ℕ} (B : Fin n → Finset ℕ) (q : Fin n → ℕ)
    (hQ : ∀ i, q i ≤ Q) (d : ℕ) :
    (∑ i, cost (B i) (q i) d) ≤
    (((univ.filter (fun i => q i ∣ d)).sup q:ℕ):ℝ) +
      Q * ((univ.filter (fun i => q i ∣ d ∧ d ∈ dif (B i))).card.choose 2 : ℝ) := by
  let S := univ.filter (fun i => q i ∣ d ∧ d ∈ dif (B i))
  let M := (univ.filter (fun i => q i ∣ d)).sup q
  unfold cost
  rw [← sum_filter]
  change (∑ i ∈ S, (q i:ℝ)) ≤ (M:ℝ) + Q * (S.card.choose 2:ℝ)
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hx : (q i:ℝ) ≤ M := by
      exact_mod_cast (le_sup (f := q) (show i ∈ univ.filter (fun j => q j ∣ d) from
        mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2.1⟩))
    have hc : (S.erase i).card ≤ S.card.choose 2 := by
      rw [card_erase_of_mem hi]
      cases S.card with
      | zero => simp
      | succ m => rw [Nat.choose_succ_succ m 1,Nat.choose_one_right];omega
    have ht := sum_le_card_nsmul (S.erase i) (fun j => (q j:ℝ)) (Q:ℝ) (fun j _ => by exact_mod_cast hQ j)
    rw [nsmul_eq_mul] at ht
    rw [← sum_erase_add _ _ hi]
    linarith only [ht,hx,mul_le_mul_of_nonneg_left (show ((S.erase i).card:ℝ) ≤ (S.card.choose 2:ℝ)
      by exact_mod_cast hc) (by positivity : (0:ℝ) ≤ Q)]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

end ModEnergy
end
open ModEnergy Finset

theorem Conjectures.Erdos.SidonAdaptiveModuliResidueEnergy : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∀ (n H Q : ℕ) (B : Fin n → Finset ℕ) (a L q : Fin n → ℕ),
    0 < H → (∀ i, 0 < L i ∧ 0 < q i ∧ q i ≤ Q) →
    (∀ i, sid (B i) ∧ B i ⊆ Finset.Ioc (a i) (a i + L i)) →
    let R := fun d : ℕ => (Finset.univ.filter (fun i => q i ∣ d ∧ d ∈ D (B i))).card
    let M := fun d : ℕ => (Finset.univ.filter (fun i => q i ∣ d)).sup q
    let u := fun i r => ((B i).filter (fun x => x % q i = r)).card
    (∑ i, (q i : ℝ) * (H : ℝ)^2 * (∑ r ∈ Finset.range (q i), (u i r : ℝ)^2) /
        ((L i : ℝ) + H - 1)) ≤
      (Q : ℝ) * H * (∑ i, ((B i).card : ℝ)) +
      2 * ∑ d ∈ Finset.Ico 1 H, ((H : ℝ) - d) *
        ((M d : ℝ) + Q * (Nat.choose (R d) 2 : ℝ))) := by
  classical
  intro sid₀ D n H Q B a L q hh h b R M u
  have hx := sum_le_sum (s := univ) (fun i _ => block (b i).1 (b i).2 (h i).1 hh (h i).2.1 (h i).2.2)
  refine hx.trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (price B q (fun i => (h i).2.2) d)
    (sub_nonneg.mpr (by exact_mod_cast (mem_Ico.mp hd).2.le))
