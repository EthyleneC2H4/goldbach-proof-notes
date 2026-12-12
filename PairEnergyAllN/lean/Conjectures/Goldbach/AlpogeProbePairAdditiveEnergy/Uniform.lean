import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Core

noncomputable section
namespace PairSieve
open Finset Real Filter
open scoped Topology BigOperators

variable {s t P : PF} {m n p D z : ℕ} {B : ℕ → PF}
-- Remove small primes and the divisors of the discriminant of the four shifts.
def useful (N A z : ℕ) := (Pr z).filter fun p => ⌊log N⌋₊ < p ∧ ¬ p ∣ A
def loss : ℝ := 34^2 * exp 40

lemma ratio_rate (hp : 8 ≤ p) : (ratio p)^4 ≤ 1 + rate p := by
  have h : (8:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h4 : 0 < (p:ℝ)-4 := by linarith
  have he : (ratio p)⁻¹ = 1 + -((p:ℝ)⁻¹) := by
    unfold ratio
    rw [inv_div]
    field_simp
    ring
  have hf : (1 + rate p)⁻¹ = 1 + (4:ℕ) * (-((p:ℝ)⁻¹)) := by
    unfold rate
    have hh : 1+4/((p:ℝ)-4) = p / ((p:ℝ)-4) := by field_simp;ring
    rw [hh,inv_div]
    push_cast
    field_simp
    ring
  have hn : (-2:ℝ) ≤ - (p:ℝ)⁻¹ := by
    have hle := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ p by linarith)
    linarith
  have hq : 0 < ratio p := div_pos hp0 h1
  have hr := rate_pos hp
  apply (inv_le_inv₀ (by positivity) (by positivity)).mp
  rw [hf,← inv_pow,he]
  exact one_add_mul_le_pow hn 4

lemma cost_large {N A : ℕ} (hl : 8 ≤ log N) (ha : 0 < A) (hb : A ≤ N^10)
    (hP : primes P) (hp : ∀ p ∈ P, ⌊log N⌋₊ < p ∧ p ∣ A) :
    ∏ p ∈ P, ratio p ≤ exp 40 := by
  have hsub : P ⊆ A.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hP p h,(hp p h).2,ha.ne'⟩
  have hM : modulus P ≤ A := Nat.le_of_dvd ha
    ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd A))
  have hc : (P.card:ℝ) ≤ 20 * log N := by
    have hh : (P.card:ℝ) * (1/2) ≤ log (modulus P : ℝ) := by
      rw [prodLog hP]
      calc
        _ = ∑ _p ∈ P, (1/2:ℝ) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          apply sum_le_sum
          intro p h
          exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
            (Real.log_le_log (by norm_num) (p_at_least (hP _ h)))
    have hlog := Real.log_le_log (by exact_mod_cast hP.pos : 0 < (modulus P:ℝ))
      (show (modulus P:ℝ) ≤ (N:ℝ)^10 by exact_mod_cast hM.trans hb)
    rw [log_pow] at hlog
    norm_num at hlog
    linarith only [hh,hlog]
  have hpos : 0 < log N := by linarith
  calc
    _ ≤ ∏ _p ∈ P, exp (2 / log N) := by
      refine prod_le_prod₀ (fun p h => (ratio_pos (hP _ h)).le) ?_
      intro p h
      have hp2 := p_at_least (hP p h)
      have hlt : log N < (p:ℝ) := (Nat.floor_lt (show 0 ≤ log N by linarith)).mp (hp p h).1
      apply le_trans _ (Real.add_one_le_exp _)
      unfold ratio
      rw [div_le_iff₀ (by linarith : 0 < (p:ℝ) - 1)]
      field_simp
      linarith
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hpos]
      linarith only [hc]

lemma rate_product {N A : ℕ} (hl : 8 ≤ log N) (hll : 1 ≤ log (log N))
    (ha : 0 < A) (hb : A ≤ N^10) (hz : 2 ≤ z) :
    log z ≤ (loss * (log (log N))^2) * ∏ p ∈ useful N A z, ratio p := by
  let K := ⌊log N⌋₊
  let X := (Pr z).filter fun p => p ≤ K
  let Y := (Pr z).filter fun p => K < p
  let B := Y.filter fun p => p ∣ A
  have hK : 8 ≤ K := Nat.le_floor (by norm_num; exact hl)
  have h1 : ∏ p ∈ X, ratio p ≤ 34^2 * (log (log N))^2 := by
    have hsub : X ⊆ Pr K := by
      intro p h
      exact inPr.mpr ⟨(inPr.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have hm := Real.log_le_log (by exact_mod_cast (show 0 < K by omega) : 0 < (K:ℝ))
      (show (K:ℝ) ≤ log N from Nat.floor_le (by linarith))
    apply (euler_upper (by omega : 2 ≤ K) hsub).trans
    rw [← mul_pow]
    have hk : 0 ≤ log K := log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hm,hll]) _
  have hpY : primes Y := fun p h => (inPr.mp (mem_filter.mp h).1).1
  have h2 : ∏ p ∈ B, ratio p ≤ exp 40 :=
    cost_large hl ha hb (hpY.mono (filter_subset ..))
      (fun p h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have h3 : (∏ p ∈ X, ratio p) * (∏ p ∈ Y, ratio p) = ∏ p ∈ Pr z, ratio p := by
    simpa only [X,Y,not_le] using prod_filter_mul_prod_filter_not (Pr z) (· ≤ K) ratio
  have h4 : (∏ p ∈ B, ratio p) * (∏ p ∈ useful N A z, ratio p) = ∏ p ∈ Y, ratio p := by
    simpa only [B,Y,filter_filter,useful,K] using prod_filter_mul_prod_filter_not Y (fun p => p ∣ A) ratio
  have h5 : primes (useful N A z) := fun _ h => (inPr.mp (mem_filter.mp h).1).1
  apply (euler_lower hz).trans
  rw [← h3,← h4,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p h => (ratio_pos (h5 p h)).le)
  have hb0 : 0 ≤ ∏ p ∈ B, ratio p :=
    prod_nonneg fun p h => (ratio_pos (hpY p (mem_filter.mp h).1)).le
  unfold loss
  exact (mul_le_mul h1 h2 hb0 (by positivity)).trans (by right;ring)

lemma big_mass {N A : ℕ} (hl : 8 ≤ log N) (hll : 1 ≤ log (log N))
    (ha : 0 < A) (hb : A ≤ N^10) (hz : 2 ≤ z) :
    (log z)^4 ≤ (loss * (log (log N))^2)^4 * (2 * mass (useful N A z) rate (z^16)) := by
  let P := useful N A z
  have hs : P ⊆ Pr z := filter_subset ..
  have hp (p) (h : p ∈ P) : 8 ≤ p :=
    le_trans (Nat.le_floor (show ((8:ℕ):ℝ) ≤ log N by simpa)) (mem_filter.mp h).2.1.le
  have hm := half_mass hz hs (w:=rate) (fun p h => (rate_pos (hp p h)).le) (by
    intro p h
    have h8 : (8:ℝ) ≤ p := by exact_mod_cast hp p h
    have h4 : 0 < (p:ℝ)-4 := by linarith
    have h0 : 0 < (p:ℝ) := by linarith
    have hrate : 0 < rate p := rate_pos (hp p h)
    apply le_of_eq
    rw [div_eq_div_iff (by positivity) h0.ne']
    unfold rate
    field_simp
    ring)
  have hbig := rate_product hl hll ha hb hz
  have hpos : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  apply (pow_le_pow_left₀ hpos hbig 4).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ hm
  rw [← Finset.prod_pow]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun p h => ratio_rate (hp p h))

-- Outside the three exceptional sums the four shifts are distinct.
def disc (N t : ℕ) := N * t * ((t:ℤ) - N).natAbs * (2*N-t)
def remZ (p : ℕ) (x : ℤ) := (x % p).toNat
def forbidden (N t p : ℕ) : PF :=
  {remZ p 0, remZ p N, remZ p t, remZ p ((t:ℤ)-N)}

lemma rem_small (hp : 0 < p) (x : ℤ) : remZ p x ∈ range p := by
  have h := Int.emod_lt_of_pos x (show 0 < (p:ℤ) by omega)
  rw [mem_range]
  unfold remZ
  omega

lemma rem_dvd (hp : 0 < p) {x y : ℤ} (he : remZ p x = remZ p y) :
    (p:ℤ) ∣ y - x := by
  have hx := Int.emod_nonneg x (by omega : (p:ℤ) ≠ 0)
  have hy := Int.emod_nonneg y (by omega : (p:ℤ) ≠ 0)
  apply Int.modEq_iff_dvd.mp
  change x % (p:ℤ) = y % (p:ℤ)
  unfold remZ at he
  omega

lemma rem_nat (p x : ℕ) : remZ p x = x % p := by
  unfold remZ
  rw [← Int.natCast_emod,Int.toNat_natCast]

lemma rem_ne (hp : 0 < p) {x y : ℤ} (h : ¬ p ∣ (y-x).natAbs) :
    remZ p x ≠ remZ p y :=
  fun he => h (Int.natCast_dvd.mp (rem_dvd hp he))

variable {N t : ℕ}

lemma disc_pos (hn : 2 ≤ N) (ht : t ≤ 2*N)
    (h0 : t ≠ 0) (h1 : t ≠ N) (h2 : t ≠ 2*N) : 0 < disc N t := by
  have h : 0 < ((t:ℤ)-N).natAbs := by omega
  have ht' : 0 < 2*N-t := by omega
  unfold disc
  positivity

lemma disc_bound (hn : 2 ≤ N) (ht : t ≤ 2*N) : disc N t ≤ N^10 := by
  have h : ((t:ℤ)-N).natAbs ≤ N := by omega
  have hl : 2*N ≤ N^2 := by nlinarith
  calc
    _ ≤ N * N^2 * N * N^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left N (ht.trans hl)) h)
        ((Nat.sub_le ..).trans hl)
    _ = N^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma four (hp : 0 < p) (ht : t ≤ 2*N) (hn : ¬ p ∣ disc N t) :
    (forbidden N t p).card = 4 := by
  have hN : ¬ p ∣ N := fun h => hn
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hT : ¬ p ∣ t := fun h => hn
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hM : ¬ p ∣ ((t:ℤ)-N).natAbs := fun h => hn
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hD : ¬ p ∣ 2*N-t := fun h => hn (dvd_mul_of_dvd_right h _)
  have h01 : remZ p 0 ≠ remZ p N := rem_ne hp (by simpa)
  have h02 : remZ p 0 ≠ remZ p t := rem_ne hp (by simpa)
  have h03 : remZ p 0 ≠ remZ p ((t:ℤ)-N) := rem_ne hp (by simpa)
  have h12 : remZ p N ≠ remZ p t := rem_ne hp hM
  have h13 : remZ p N ≠ remZ p ((t:ℤ)-N) := rem_ne hp (by
    rw [show (t:ℤ)-N-N = -((2*N-t : ℕ) : ℤ) by omega,Int.natAbs_neg,Int.natAbs_natCast]
    exact hD)
  have h23 : remZ p t ≠ remZ p ((t:ℤ)-N) := rem_ne hp (by
    rw [show (t:ℤ)-N-t = -(N:ℤ) by ring,Int.natAbs_neg,Int.natAbs_natCast]
    exact hN)
  unfold forbidden
  rw [card_insert_of_notMem (by simp [h01,h02,h03]),
    card_insert_of_notMem (by simp [h12,h13]),
    card_insert_of_notMem (by simp [h23]),card_singleton]

lemma sieve_data (hl : 8 ≤ log N) (ht : t ≤ 2*N) (z : ℕ) :
    Usable (useful N (disc N t) z) (forbidden N t) := by
  have hpr : primes (useful N (disc N t) z) :=
    fun _ h => (inPr.mp (mem_filter.mp h).1).1
  refine ⟨hpr,?_,?_,?_⟩
  · intro p h
    exact le_trans (Nat.le_floor (show ((8:ℕ):ℝ) ≤ log N by simpa)) (mem_filter.mp h).2.1.le
  · intro p h
    have hl' := rem_small (hpr p h).pos
    exact insert_subset (hl' _) (insert_subset (hl' _)
      (insert_subset (hl' _) (singleton_subset_iff.mpr (hl' _))))
  · exact fun p h => four (hpr p h).pos ht (mem_filter.mp h).2.2

def pool (N : ℕ) : PF := (Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
def fibers (N t : ℕ) : PF := (pool N).filter fun x => x ≤ t ∧ t-x ∈ pool N
def clean (N t z : ℕ) :=
  (fibers N t).filter fun x => z < x ∧ z < N-x ∧ z < t-x ∧ z < N-(t-x)

lemma fiber_data {x : ℕ} (h : x ∈ fibers N t) :
    1 ≤ x ∧ x < N ∧ x ≤ t ∧ t-x < N ∧ x.Prime ∧ (N-x).Prime ∧
    (t-x).Prime ∧ (N-(t-x)).Prime := by
  obtain ⟨hx,hxt,hy⟩ := mem_filter.mp h
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨hj,h3,h4⟩ := mem_filter.mp hy
  rw [mem_Icc] at hi hj
  exact ⟨hi.1,by omega,hxt,by omega,h1,h2,h3,h4⟩

lemma fiber_subset (N t : ℕ) : fibers N t ⊆ range N :=
  fun _ h => mem_range.mpr (fiber_data h).2.1

lemma clean_rem {x : ℕ} (hx : x ∈ clean N t z) (p) (hp : p ∈ useful N (disc N t) z) :
    x % p ∉ forbidden N t p := by
  obtain ⟨hf,h1,h2,h3,h4⟩ := mem_filter.mp hx
  obtain ⟨_,hN,ht,hy,ha,hb,hc,hd⟩ := fiber_data hf
  obtain ⟨hpr,hpz⟩ := inPr.mp (mem_filter.mp hp).1
  have avoid {a : ℕ} (h : Nat.Prime a) (hz : z < a) : ¬ p ∣ a :=
    fun he => (ne_of_lt (hpz.trans_lt hz)) ((Nat.prime_dvd_prime_iff_eq hpr h).mp he)
  rw [← rem_nat,forbidden]
  simp only [mem_insert,mem_singleton]
  rintro (he|he|he|he)
  · exact avoid ha h1 (by simpa using Int.natCast_dvd.mp (rem_dvd hpr.pos he))
  · have h := Int.natCast_dvd.mp (rem_dvd hpr.pos he)
    rw [show ((N:ℤ)-x).natAbs = N-x by omega] at h
    exact avoid hb h2 h
  · have h := Int.natCast_dvd.mp (rem_dvd hpr.pos he)
    rw [show ((t:ℤ)-x).natAbs = t-x by omega] at h
    exact avoid hc h3 h
  · have h := Int.natCast_dvd.mp (rem_dvd hpr.pos he)
    rw [show ((t:ℤ)-N-x).natAbs = N-(t-x) by omega] at h
    exact avoid hd h4 h

-- Discard at most z arguments for each of the four possible small primes.
lemma fiber_card (N t z : ℕ) :
    (fibers N t).card ≤ (clean N t z).card + 4*z := by
  let X := Icc 1 z
  let B₁ := X.image (fun p => N-p)
  let B₂ := X.image (fun p => t-p)
  let B₃ := X.image (fun p => t-(N-p))
  have hs : fibers N t ⊆ clean N t z ∪ (X ∪ B₁ ∪ B₂ ∪ B₃) := by
    intro x hx
    obtain ⟨h,hxN,hxt,hy,_⟩ := fiber_data hx
    have hy' : 0 < t-x := (fiber_data hx).2.2.2.2.2.2.1.pos
    by_cases h₁ : z < x
    · by_cases h₂ : z < N-x
      · by_cases h₃ : z < t-x
        · by_cases h₄ : z < N-(t-x)
          · exact mem_union_left _ (mem_filter.mpr ⟨hx,h₁,h₂,h₃,h₄⟩)
          · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
              ⟨N-(t-x),mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
            ⟨t-x,mem_Icc.mpr ⟨hy',by omega⟩,by omega⟩)))
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨N-x,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Icc.mpr ⟨h,by omega⟩))))
  have hX : X.card = z := by simp [X]
  have ha : B₁.card ≤ X.card := card_image_le
  have hb : B₂.card ≤ X.card := card_image_le
  have hc : B₃.card ≤ X.card := card_image_le
  apply (card_le_card hs).trans
  have h₁ := card_union_le X B₁
  have h₂ := card_union_le (X ∪ B₁) B₂
  have h₃ := card_union_le (X ∪ B₁ ∪ B₂) B₃
  exact (card_union_le _ _).trans (Nat.add_le_add_left (by omega) _)

lemma fiber_estimate (hn : 2 ≤ N) (hl : 8 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : 2 ≤ z) (hsize : z^64 ≤ N) (ht : t ≤ 2*N)
    (h0 : t ≠ 0) (h1 : t ≠ N) (h2 : t ≠ 2*N) :
    ((clean N t z).card : ℝ) * (log z)^4 ≤ 4*N * (loss * (log (log N))^2)^4 := by
  have h := sieve_data hl ht z
  have hx : clean N t z ⊆ range N := (filter_subset ..).trans (fiber_subset N t)
  have hD : (z^16)^4 ≤ N := by rw [← pow_mul]; exact hsize
  have hD1 : 1 ≤ z^16 := Nat.one_le_pow _ _ (by omega)
  have hb := finite_sieve h hD hx (fun _ hx => clean_rem hx) (one_le_mass h hD1)
  have hc := big_mass hl hll (disc_pos hn ht h0 h1 h2) (disc_bound hn ht) hz
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (loss * (log (log N))^2)^4 by positivity)]

def C : ℝ := 4 * 256^4 * loss^4 + 4

lemma uniform (hn : 2 ≤ N) (hl : 8 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : 2 ≤ z) (hsize : z^64 ≤ N) (hzL : log N ≤ 256 * log z)
    (hlog : (log N)^8 ≤ N) (ht : t ≤ 2*N) (h0 : t ≠ 0) (h1 : t ≠ N) (h2 : t ≠ 2*N) :
    ((fibers N t).card : ℝ) * (log N)^4 ≤ C * N * (log (log N))^8 := by
  have he := fiber_estimate hn hl hll hz hsize ht h0 h1 h2
  have hpos : 0 ≤ log N := by linarith
  have hsize' : z^2 ≤ N := (Nat.pow_le_pow_right (by omega : 0 < z) (show 2 ≤ 64 by decide)).trans hsize
  have hz2 : (z:ℝ)^2 ≤ N := by exact_mod_cast hsize'
  have htail : (z:ℝ)*(log N)^4 ≤ N := by
    nlinarith only [sq_nonneg ((z : ℝ) - (log N)^4),hz2,hlog]
  have htail' : (z:ℝ)*(log N)^4 ≤ N * (log (log N))^8 :=
    htail.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hll))
  have hc : ((fibers N t).card : ℝ) ≤ (clean N t z).card + 4 * (z:ℝ) := by
    exact_mod_cast fiber_card N t z
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ (log N)^4 by positivity)
  have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hzL 4)
    (Nat.cast_nonneg (α:=ℝ) (clean N t z).card)
  unfold C
  linarith only [he,htail',hx,ht']


end PairSieve
end
