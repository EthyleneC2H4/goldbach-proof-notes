import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.Polynomial.Coeff

/-!
Exact arithmetic of variable residue-class lengths.
The length is measured about the base point, so its reciprocal is
monotone in the modulus even as the residue changes.
Original argument and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

def cell (n q r : ℕ) := (range (n+1)).filter (fun k => k % q = r)

def invSize (n k q : ℕ) := 1 / ((cell n q (k % q)).card:ℝ)

lemma cell_ne (hk : k ≤ n) (q : ℕ) : 0 < (cell n q (k % q)).card :=
  card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩⟩

lemma cell_size (hk : k ≤ n) (hq : 0 < q) :
    (cell n q (k % q)).card = k/q + (n-k)/q + 1 := by
  symm
  conv_lhs => rw [← card_range (k/q + (n-k)/q + 1)]
  let z := fun i => k % q + i*q
  have he : k % q + k/q * q = k := by rw [mul_comm, Nat.mod_add_div]
  refine card_bij (fun i _ => z i) ?_ ?_ ?_
  · intro i hi
    have ht := Nat.mul_le_mul_right q (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [add_mul] at ht
    have hh := Nat.div_mul_le_self (n-k) q
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold z;omega),?_⟩
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_mod ..)
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h)
  intro x hx
  obtain ⟨hv,hr⟩ := mem_filter.mp hx
  have hv' := mem_range.mp hv
  have hxe : z (x/q) = x := by
    unfold z
    rw [← hr,mul_comm,Nat.mod_add_div]
  refine ⟨x/q,mem_range.mpr ?_,hxe⟩
  have hz := (Nat.div_lt_iff_lt_mul hq).mp (show (n-k)/q < (n-k)/q+1 by omega)
  by_contra! hu
  have hh := Nat.mul_le_mul_right q hu
  rw [add_assoc,add_mul] at hh
  unfold z at hxe
  omega

lemma invSize_mono (hk : k ≤ n) (hp : 0 < p) (hle : p ≤ q) :
    invSize n k p ≤ invSize n k q := by
  unfold invSize
  refine one_div_le_one_div_of_le (by exact_mod_cast cell_ne hk q) ?_
  apply Nat.cast_le.mpr
  rw [cell_size hk hp,cell_size hk (hp.trans_le hle)]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.div_le_div_left hle hp) (Nat.div_le_div_left hle hp)) _

lemma invSize_bound (hn : 0 < n) (hk : k ≤ n) (hq : 0 < q) (ht : q ≤ 2*Q) :
    invSize n k q ≤ 4 * (Q:ℝ) / n := by
  have hu := (Nat.div_lt_iff_lt_mul hq).mp (show k/q < k/q+1 by omega)
  have hv := (Nat.div_lt_iff_lt_mul hq).mp (show (n-k)/q < (n-k)/q+1 by omega)
  have hs : n ≤ 4*Q*(cell n q (k % q)).card := by
    rw [cell_size hk hq]
    apply le_trans (b:=(k/q+1 + ((n-k)/q+1))*q) (by rw [add_mul];omega)
    have hj (i j : ℕ) : i+1+(j+1) ≤ 2*(i+j+1) := by omega
    calc
      _ ≤ (2*(k/q+(n-k)/q+1))*(2*Q) := Nat.mul_le_mul (hj _ _) ht
      _ = _ := by ring
  unfold invSize
  rw [div_le_div_iff₀ (by exact_mod_cast cell_ne hk q) (by positivity),one_mul]
  exact_mod_cast hs

def prefixes (w : ℕ → ℝ) (n h : ℕ) (b : ℝ) :=
  ∀ a < h, Nat.Coprime a h → ∀ y ≤ n,
    |∑ p ∈ (Icc 1 y).filter (fun p => p % h = a), w p| ≤ b

lemma along (w : ℕ → ℝ) (_hk : 0 < k) (hh : 0 < h) (u : ℕ) :
    ∑ i ∈ range (u+1), w (k+h*i) =
      ∑ p ∈ (Icc k (k+h*u)).filter (fun p => p % h = k % h), w p := by
  refine sum_bij (fun i _ => k+h*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hu := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_left h hu) k⟩,
      Nat.add_mul_mod_self_left ..⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he)
  intro p hp
  obtain ⟨ht,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp ht
  have hs : k ≡ p [MOD h] := he.symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ha).mp hs
  have hu : j ≤ u := Nat.le_of_mul_le_mul_left (by omega : h*j ≤ h*u) hh
  exact ⟨j,mem_range.mpr (by omega),by omega⟩

lemma along_bound (hp : prefixes w n h b) (hk : 0 < k) (hh : 0 < h)
    (hc : k.Coprime h) (hu : k+h*u ≤ n) :
    |∑ i ∈ range (u+1), w (k+h*i)| ≤ 2*b := by
  have hg := hp (k%h) (Nat.mod_lt k hh) (by simpa using hc)
  have he : Icc 1 (k+h*u) = Icc 1 (k-1) ∪ Icc k (k+h*u) := by
    ext p
    simp only [mem_union,mem_Icc]
    omega
  have hd : Disjoint ((Icc 1 (k-1)).filter (fun p => p % h = k % h))
      ((Icc k (k+h*u)).filter (fun p => p % h = k % h)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    have hh₁ := mem_Icc.mp (mem_filter.mp h₁).1
    have hh₂ := mem_Icc.mp (mem_filter.mp h₂).1
    omega
  have h₁ := abs_le.mp (hg (k+h*u) hu)
  have h₂ := abs_le.mp (hg (k-1) (by omega))
  rw [he,filter_union,sum_union hd] at h₁
  rw [along w hk hh,abs_le]
  constructor <;> linarith

lemma abel_interval (hl : l < u)
    (hf : ∀ i, l < i → i ≤ u → 0 ≤ f i)
    (hm : ∀ i, l < i → i < u → f i ≤ f (i+1))
    (hg : ∀ i, l ≤ i → i ≤ u → |∑ j ∈ range (i+1), g j| ≤ b) :
    |∑ i ∈ Ioc l u, f i * g i| ≤ 2*b*f u := by
  let A := fun i => ∑ j ∈ range (i+1), g j
  have h₀ := sum_Ioc_by_parts f g hl
  simp only [smul_eq_mul] at h₀
  have ht : Ioc l (u-1) = Ico (l+1) u := by
    ext i; simp only [mem_Ioc,mem_Ico];omega
  rw [ht] at h₀
  change (∑ i ∈ Ioc l u, f i * g i) = f u*A u - f (l+1)*A l -
    ∑ i ∈ Ico (l+1) u, (f (i+1)-f i) * A i at h₀
  have h₁ : |f u*A u| ≤ f u*b := by
    rw [abs_mul,abs_of_nonneg (hf u hl le_rfl)]
    exact mul_le_mul_of_nonneg_left (hg u hl.le le_rfl) (hf u hl le_rfl)
  have h₂ : |f (l+1)*A l| ≤ f (l+1)*b := by
    rw [abs_mul,abs_of_nonneg (hf (l+1) (by omega) hl)]
    exact mul_le_mul_of_nonneg_left (hg l le_rfl hl.le) (hf _ (by omega) hl)
  have h₃ : |∑ i ∈ Ico (l+1) u, (f (i+1)-f i) * A i| ≤ (f u-f (l+1))*b := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [← sum_Ico_sub f hl,sum_mul]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hh := sub_nonneg.mpr (hm i (by omega) h₂)
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hg i (by omega) h₂.le) hh
  rw [h₀]
  apply (abs_sub ..).trans
  refine (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) h₃).trans ?_
  exact le_of_eq (by ring)

def primeSupport (w : ℕ → ℝ) := ∀ k, ¬k.Prime → w k = 0

lemma not_unit (hh : 0 < h) (hs : primeSupport w) (hk : k.Prime) (hd : ¬k.Coprime h) (hq : 0 < q) :
    w (k+h*q) = 0 := by
  have hv : k ∣ h := by_contra fun hh => hd (hk.coprime_iff_not_dvd.mpr hh)
  apply hs
  intro hn
  have hlt : k < k+h*q := by have := Nat.mul_pos hh hq;omega
  have hv' : k ∣ k+h*q := dvd_add (dvd_refl k) (dvd_mul_of_dvd_left hv q)
  exact Nat.prime_def_lt'.mp hn |>.2 k hk.two_le hlt hv'

lemma horizontal (hn : 0 < n) (hk : k ≤ n) (hh : 0 < h)
    (hb : 0 ≤ b) (hs : primeSupport w) (hp : prefixes w n h b) (Q : ℕ) :
    |∑ q ∈ Ioc Q (2*Q), if k+h*q ≤ n then
      w k*w (k+h*q) / ((cell n q (k % q)).card:ℝ) else 0| ≤
      |w k| * (16*b*Q/n) := by
  have h₀ : 0 ≤ |w k| * (16*b*Q/n) := by positivity
  by_cases hk' : k.Prime
  · by_cases hc : k.Coprime h
    · let u := min (2*Q) ((n-k)/h)
      have hu : u ≤ 2*Q := min_le_left .. 
      have hc' (i) (hi : i ≤ u) : k+h*i ≤ n := by
        have hm := (Nat.le_div_iff_mul_le hh).mp (hi.trans (min_le_right ..))
        rw [mul_comm] at hm
        omega
      have hd : (Ioc Q (2*Q)).filter (fun q => k+h*q ≤ n) = Ioc Q u := by
        ext q
        simp only [mem_filter,mem_Ioc]
        constructor
        · rintro ⟨⟨hx,hy⟩,hz⟩
          exact ⟨hx,le_min hy ((Nat.le_div_iff_mul_le hh).mpr (by rw [mul_comm];omega))⟩
        rintro ⟨hx,hy⟩
        exact ⟨⟨hx,hy.trans hu⟩,hc' _ hy⟩
      rw [← sum_filter,hd]
      rcases le_or_gt u Q with hm|hm
      · rw [Ioc_eq_empty_of_le hm,sum_empty,abs_zero];exact h₀
      let f := invSize n k
      let g := fun q => w (k+h*q)
      have hsum : |∑ q ∈ Ioc Q u, f q * g q| ≤ 2*(2*b)*f u :=
        abel_interval hm (fun i _ _ => by unfold f invSize;positivity)
          (fun i hi _ => invSize_mono hk (by omega) (by omega))
          (fun i _ hi => along_bound hp hk'.pos hh hc (hc' i hi))
      have he (q) : w k*w (k+h*q) / ((cell n q (k%q)).card:ℝ) =
          w k * (f q * g q) := by unfold f g invSize;ring
      simp_rw [he]
      rw [← mul_sum,abs_mul]
      refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (invSize_bound hn hk (by omega : 0 < u) hu)
        (by positivity : (0:ℝ) ≤ 2*(2*b))).trans (by right;ring)
    rw [sum_eq_zero (fun q hq => by
      have hq' := (mem_Ioc.mp hq).1
      simp [not_unit hh hs hk' hc (by omega : 0 < q)]),abs_zero]
    exact h₀
  rw [sum_eq_zero (fun q _ => by simp [hs k hk']),abs_zero]
  exact h₀

def shifted (w : ℕ → ℝ) (n q h : ℕ) :=
  ∑ k ∈ (range (n+1)).filter (fun k => k+h*q ≤ n),
    w k*w (k+h*q) / ((cell n q (k % q)).card:ℝ)

def pairSum (w : ℕ → ℝ) (n Q : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ Ioc Q (2*Q), ∑ h ∈ S, shifted w n q h

theorem weighted_band (hn : 0 < n) (hs : primeSupport w) (Q : ℕ)
    (hh : ∀ h ∈ S, 0 < h) (hb : ∀ h ∈ S, 0 ≤ B h)
    (hp : ∀ h ∈ S, prefixes w n h (B h)) :
    |pairSum w n Q S| ≤ (∑ k ∈ range (n+1), |w k|) * (16*(∑ h ∈ S, B h)*Q/n) := by
  unfold pairSum shifted
  simp_rw [sum_filter]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum,sum_mul (s:=S),sum_div,mul_sum]
  apply sum_le_sum
  intro h ht
  rw [sum_comm,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro k hk
  exact horizontal hn (Nat.lt_succ_iff.mp (mem_range.mp hk))
    (hh h ht) (hb h ht) hs (hp h ht) Q

def pfxData (w : ℕ → ℝ) (n H : ℕ) (B : ℕ → ℝ) :=
  (∀ h ∈ Icc 1 H, 0 ≤ B h) ∧ ∀ h ∈ Icc 1 H, prefixes w n h (B h)

def logWeight (w : ℕ → ℝ) :=
  ∀ k, |w k| = if k.Prime then Real.log k else 0

lemma logWeight.support (hw : logWeight w) : primeSupport w := by
  intro k hk
  exact abs_eq_zero.mp (by simpa [hk] using hw k)

lemma logWeight.mass (hw : logWeight w) (n : ℕ) :
    ∑ k ∈ range (n+1), |w k| ≤ 3*(n:ℝ) := by
  have ht : ∑ k ∈ range (n+1), |w k| = Chebyshev.theta n := by
    rw [sum_congr rfl (fun k _ => hw k),← sum_filter,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
    rw [show Icc 0 n = range (n+1) by ext k;simp]
  rw [ht]
  refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  linarith

lemma restricted_band (hw : logWeight w) (hn : 0 < n) (hd : pfxData w n H B)
    (Q : ℕ) (hs : S ⊆ Icc 1 H) :
    |pairSum w n Q S| ≤ 48*(Q:ℝ)*(∑ h ∈ Icc 1 H, B h) := by
  have hb : 0 ≤ ∑ h ∈ S, B h := sum_nonneg (fun h hh => hd.1 h (hs hh))
  have hx : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ _ := weighted_band hn hw.support Q (fun i hi => (mem_Icc.mp (hs hi)).1)
      (fun i hi => hd.1 i (hs hi)) (fun i hi => hd.2 i (hs hi))
    _ ≤ 3*(n:ℝ) * (16*(∑ h ∈ S,B h)*Q/n) := mul_le_mul_of_nonneg_right (hw.mass n) (by positivity)
    _ = 48*(Q:ℝ)*(∑ h ∈ S, B h) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hd.1 i hi)) (by positivity)

lemma quotient_cap (hH : 0 < H) (hq : n/H < q) : n/q < H := by
  have hq' : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  rw [Nat.div_lt_iff_lt_mul hH,mul_comm] at hq
  exact (Nat.div_lt_iff_lt_mul hq').mpr hq

lemma shifted_empty (w : ℕ → ℝ) (hq : 0 < q) (hi : n/q < i) : shifted w n q i = 0 := by
  have ht := (Nat.div_lt_iff_lt_mul hq).mp hi
  unfold shifted
  exact sum_eq_zero (fun k hk => by have := (mem_filter.mp hk).2;omega)

lemma extend_h (w : ℕ → ℝ) (l : ℕ) (hH : 0 < H) (hq : n/H < q) :
    ∑ i ∈ Ioc l (n/q), shifted w n q i = ∑ i ∈ Ioc l H, shifted w n q i := by
  have hq' : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  apply sum_subset
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨hl,hu.trans (quotient_cap hH hq).le⟩
  intro i hi hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact shifted_empty w hq' (lt_of_not_ge fun ht => hn (mem_Ioc.mpr ⟨hl,ht⟩))

def pfxBudget (w : ℕ → ℝ) (n : ℕ) (C : ℝ) :=
  ∃ B, pfxData w n (Nat.log 2 n ^ 8) B ∧
    (∑ h ∈ Icc 1 (Nat.log 2 n ^ 8), B h) ≤ C*n / Real.log n ^ 4

def block (n : ℕ) := n/(Nat.log 2 n)^8

lemma logH (hn : 2 ≤ n) : 0 < Nat.log 2 n ^ 8 :=
  pow_pos (Nat.log_pos (by decide) hn) _

lemma budget_band (hw : logWeight w) (hn : 2 ≤ n) (hd : pfxBudget w n C)
    (hs : S ⊆ Icc 1 (Nat.log 2 n^8)) :
    |pairSum w n (block n) S| ≤ 48*C*n*block n / Real.log n ^ 4 := by
  obtain ⟨B,hb,hp⟩ := hd
  refine (restricted_band hw (by omega : 0 < n) hb (block n) hs).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 48*block n)).trans ?_
  exact le_of_eq (by ring)

theorem budget_tail (hw : logWeight w) (hn : 2 ≤ n) (hd : pfxBudget w n C) (l : ℕ) :
    |∑ q ∈ Ioc (block n) (2*block n), ∑ h ∈ Ioc l (n/q), shifted w n q h| ≤
      48*C*n*block n / Real.log n ^ 4 := by
  have he (q) (hq : q ∈ Ioc (block n) (2*block n)) :=
    extend_h w l (logH hn) (show n/(Nat.log 2 n)^8 < q from (mem_Ioc.mp hq).1)
  rw [sum_congr rfl he]
  exact budget_band hw hn hd (S:=Ioc l (Nat.log 2 n^8))
    (fun h hh => mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le l).trans_lt (mem_Ioc.mp hh).1),
      (mem_Ioc.mp hh).2⟩)

def tau (n : ℕ) : ℤ := ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n

def marked (p : ℕ) : ℝ := if p.Prime then
  (if 0 ≤ tau p then Real.log p else -Real.log p) else 0

lemma marked_log : logWeight marked := by
  intro p
  unfold marked
  split
  · split <;> simp [abs_of_nonneg (Real.log_natCast_nonneg p)]
  simp

#print axioms G018Fiber.cell_size
#print axioms G018Fiber.invSize_mono
#print axioms G018Fiber.along_bound
#print axioms G018Fiber.abel_interval
#print axioms G018Fiber.horizontal
#print axioms G018Fiber.weighted_band
#print axioms G018Fiber.restricted_band
#print axioms G018Fiber.budget_tail
#print axioms G018Fiber.marked_log

end
end G018Fiber
