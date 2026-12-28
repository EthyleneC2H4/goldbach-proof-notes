import Mathlib
/- Prime count lower bound in the colored ladder problem, proposed by
   coldbean-s in PR 15423. We use our independent cubic inequality
   and sum the resulting neighbor inequality by bit length. -/

/-!
Cubic lower bound for the weighted ladder. The recurrence and the target
are those proposed by coldbean-s in goldbach-proofs PR 15423. This proof
uses a twelfth power potential. Its exponents differ in the first and
last pairs of steps to control boundary losses. The constant 2139/10000
improves the proposed 27/128. Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018CountCubic
open Finset
variable {a j k p s : ℕ} {H Z : ℕ → ℕ}

lemma price (x y r t : ℕ) :
    (r+t)^(r+t) * (x^r*y^t) ≤ r^r*t^t*(x+y)^(r+t) := by
  by_cases hr : r=0
  · subst r
    simp only [zero_add,pow_zero,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  by_cases ht : t=0
  · subst t
    simp only [add_zero,pow_zero,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have h₂ : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  let c : ℝ := r+t
  have h₃ : 0 < c := by dsimp [c];positivity
  have hh := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : 0 ≤ (r:ℝ)/c) (by positivity : 0 ≤ (t:ℝ)/c)
    (by positivity : 0 ≤ (x:ℝ)/r) (by positivity : 0 ≤ (y:ℝ)/t)
    (by rw [← add_div];exact div_self h₃.ne')
  rw [show (r:ℝ)/c*(x/r)+t/c*(y/t)=((x:ℝ)+y)/c by field_simp] at hh
  have hl := pow_le_pow_left₀ (by positivity) hh (r+t)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (r:ℝ)/c * ↑(r+t) = r by push_cast; exact div_mul_cancel₀ _ h₃.ne',
    show (t:ℝ)/c * ↑(r+t) = t by push_cast; exact div_mul_cancel₀ _ h₃.ne',
    Real.rpow_natCast,Real.rpow_natCast,div_pow,div_pow,div_pow,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at hl
  rw [mul_comm _ (c ^ (r+t)),mul_comm _ ((r:ℝ)^r*t^t)] at hl
  dsimp [c] at hl
  exact_mod_cast hl

def u (a : ℕ) (H Z : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => Z (2*(i+1)) + H (i+1)*u a H Z i

def recRule (a : ℕ) (H Z : ℕ → ℕ) :=
  Z 0 = 1 ∧ Z 1 = a ∧ ∀ i, Z (i+2) = a * Z (i+1) + H ((i+2)/2) * Z i

lemma odd (h : recRule a H Z) (j : ℕ) : Z (2*j+1) = a * u a H Z j := by
  induction j with
  | zero => simpa [u] using h.2.1
  | succ j ih =>
    have ht := h.2.2 (2*j+1)
    rw [show 2*j+1+2=2*(j+1)+1 by omega,show (2*(j+1)+1)/2=j+1 by omega,
      show 2*j+1+1=2*(j+1) by omega,ih] at ht
    rw [ht,u];ring

lemma step (h : recRule a H Z) (j : ℕ) :
    Z (2*(j+1)) = a^2*u a H Z j + H (j+1)*Z (2*j) := by
  rw [show 2*(j+1)=2*j+2 by ring,h.2.2,show (2*j+2)/2=j+1 by omega,odd h j]
  ring

def potential (a : ℕ) (H Z : ℕ → ℕ) (j p : ℕ) :=
  Z (2*j)^p * (u a H Z j)^(12-p)
def mass (a : ℕ) (H : ℕ → ℕ) (j : ℕ) :=
  65536^j * a^(8*j) * (∏ i ∈ Icc 1 j, H i)^8

def bound (a : ℕ) (H Z : ℕ → ℕ) (j p m d : ℕ) :=
  m * mass a H j ≤ d * potential a H Z j p

lemma base (h : recRule a H Z) (p : ℕ) : bound a H Z 0 p 1 1 := by
  simp [bound,mass,potential,h.1,u]

lemma move {m d b c : ℕ} (h : bound a H Z j p m d)
    (h₁ : b*65536*(a^8*H (j+1)^8)*potential a H Z j p ≤ c*potential a H Z (j+1) s) :
    bound a H Z (j+1) s (b*m) (c*d) := by
  have hn : mass a H (j+1)=65536*(a^8*H (j+1)^8)*mass a H j := by
    unfold mass
    rw [prod_Icc_succ_top (by omega),pow_succ,mul_add 8 j 1,pow_add,mul_pow];ring
  unfold bound
  rw [hn]
  calc
    _ = (b*65536*(a^8*H (j+1)^8)) * (m*mass a H j) := by ring
    _ ≤ (b*65536*(a^8*H (j+1)^8)) * (d*potential a H Z j p) := Nat.mul_le_mul_left _ h
    _ = d * (b*65536*(a^8*H (j+1)^8)*potential a H Z j p) := by ring
    _ ≤ d * (c*potential a H Z (j+1) s) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

lemma jump5_4 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 4 (14348907*m) (9765625*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 5 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 67500000000 by decide)
  calc
    _ = (9765625 * (12-4)^(12-4) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (9765625 * 4^4 * 5^5 * (Z (2*(j+1)))^4) *
        ((5+3)^(5+3) * ((Z (2*(j+1)))^5*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump4_4 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 4 m d) :
    bound a H Z (j+1) 4 (1*m) (1*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 4
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 4
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4294967296 by decide)
  calc
    _ = (1 * (12-4)^(12-4) * (H (j+1)*u a H Z j)^4) *
        ((4+4)^(4+4) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (1 * 4^4 * 4^4 * (Z (2*(j+1)))^4) *
        ((4+4)^(4+4) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump4_5 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 4 m d) :
    bound a H Z (j+1) 5 (823543*m) (1769472*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 4
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 3 4
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 452984832 by decide)
  calc
    _ = (1769472 * (12-5)^(12-5) * (H (j+1)*u a H Z j)^4) *
        ((4+4)^(4+4) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (1769472 * 4^4 * 4^4 * (Z (2*(j+1)))^5) *
        ((3+4)^(3+4) * ((Z (2*(j+1)))^3*(H (j+1)*u a H Z j)^4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump5_5 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 5 (11816941917501*m) (13421772800000*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5529600000 by decide)
  calc
    _ = (13421772800000 * (12-5)^(12-5) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (13421772800000 * 4^4 * 5^5 * (Z (2*(j+1)))^5) *
        ((4+3)^(4+3) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump5_6 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 5 m d) :
    bound a H Z (j+1) 6 (387420489*m) (819200000*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 5
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 3 3
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 583200000 by decide)
  calc
    _ = (819200000 * (12-6)^(12-6) * (H (j+1)*u a H Z j)^3) *
        ((4+5)^(4+5) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (819200000 * 4^4 * 5^5 * (Z (2*(j+1)))^6) *
        ((3+3)^(3+3) * ((Z (2*(j+1)))^3*(H (j+1)*u a H Z j)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump6_6 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 6 m d) :
    bound a H Z (j+1) 6 (9765625*m) (16777216*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 6
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 4 2
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12230590464 by decide)
  calc
    _ = (16777216 * (12-6)^(12-6) * (H (j+1)*u a H Z j)^2) *
        ((4+6)^(4+6) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (16777216 * 4^4 * 6^6 * (Z (2*(j+1)))^6) *
        ((4+2)^(4+2) * ((Z (2*(j+1)))^4*(H (j+1)*u a H Z j)^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump6_8 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 6 m d) :
    bound a H Z (j+1) 8 (9765625*m) (47775744*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 6
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 2 2
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 191102976 by decide)
  calc
    _ = (47775744 * (12-8)^(12-8) * (H (j+1)*u a H Z j)^2) *
        ((4+6)^(4+6) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (47775744 * 4^4 * 6^6 * (Z (2*(j+1)))^8) *
        ((2+2)^(2+2) * ((Z (2*(j+1)))^2*(H (j+1)*u a H Z j)^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma jump8_12 {m d : ℕ} (h : recRule a H Z) (h₀ : bound a H Z j 8 m d) :
    bound a H Z (j+1) 12 (531441*m) (16777216*d) := by
  have h₁ := price (a^2*u a H Z j) (H (j+1)*Z (2*j)) 4 8
  have h₂ := price (Z (2*(j+1))) (H (j+1)*u a H Z j) 0 0
  rw [← step h j] at h₁
  rw [← u.eq_2] at h₂
  apply move h₀
  unfold potential
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4294967296 by decide)
  calc
    _ = (16777216 * (12-12)^(12-12) * (H (j+1)*u a H Z j)^0) *
        ((4+8)^(4+8) * ((a^2*u a H Z j)^4*(H (j+1)*Z (2*j))^8)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = (16777216 * 4^4 * 8^8 * (Z (2*(j+1)))^12) *
        ((0+0)^(0+0) * ((Z (2*(j+1)))^0*(H (j+1)*u a H Z j)^0)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma middle (h : recRule a H Z) (j : ℕ) :
    bound a H Z (j+1) 4 14348907 9765625 := by
  induction j with
  | zero => exact jump5_4 h (base h 5)
  | succ i ih => simpa only [one_mul] using jump4_4 h ih

theorem lift {m d : ℕ} (hb : bound a H Z k 12 m d)
    (hd : 0 < d) (hn : 2139^4*d ≤ 10000^4*m) :
    2139 * 16^k * a^(2*k) * (∏ j ∈ Icc 1 k, H j)^2 ≤ 10000 * Z (2*k)^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ hd
  have he : d * Z (2*k)^12 = d * potential a H Z k 12 := by simp [potential]
  calc
    _ = 2139^4*d*mass a H k := by
      unfold mass
      simp only [mul_pow,← pow_mul]
      rw [mul_comm k 4,show 65536=16^4 by decide,pow_mul 16 4 k]
      ring
    _ ≤ _ := Nat.mul_le_mul_right (mass a H k) hn
    _ = 10000^4*(m*mass a H k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (10000^4) hb
    _ = _ := by rw [← he];ring

theorem strengthened (h : recRule a H Z) {k : ℕ} (hk : 1 ≤ k) :
    2139 * 16^k * a^(2*k) * (∏ j ∈ Icc 1 k, H j)^2 ≤ 10000 * Z (2*k)^3 := by
  match k with
  | 0 => omega
  | 1 => exact lift (jump8_12 h (base h 8)) (by decide) (by decide +kernel)
  | 2 => exact lift (jump8_12 h (jump6_8 h (base h 6))) (by decide) (by decide +kernel)
  | 3 => exact lift (jump8_12 h (jump6_8 h (jump6_6 h (base h 6)))) (by decide) (by decide +kernel)
  | 4 => exact lift (jump8_12 h (jump6_8 h (jump5_6 h (jump5_5 h (base h 5)))))
               (by decide) (by decide +kernel)
  | n+5 => exact lift (jump8_12 h (jump6_8 h (jump5_6 h (jump4_5 h (middle h n)))))
               (by decide) (by decide +kernel)
end G018CountCubic

namespace G018Count
open Finset G018CountCubic
variable {n k K m a : ℕ} {H Z : ℕ → ℕ}

def P (n : ℕ) := (Ico 3 n).filter Nat.Prime
def pool (n m : ℕ) := (P n).filter fun p => m-p ∈ P n
def R (n m : ℕ) := (pool n m).card
def A (n : ℕ) := R n n
def width (n : ℕ) := Nat.log 2 n + 1
def twins (n j : ℕ) := R n (n+6*j) * R n (n-6*j)
def prodH (n : ℕ) := ∏ j ∈ Icc 1 (width n), twins n j
def good (n : ℕ) :=
  ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = A n →
    (∀ i : ℕ, Z (i+2) = A n * Z (i+1) + twins n ((i+2)/2) * Z i) →
    2^(width n) * prodH n < Z (2*width n)

lemma rep_le (n m : ℕ) : R n m ≤ A m := by
  unfold A R
  apply card_le_card
  intro p hp
  simp only [pool,P,mem_filter,mem_Ico] at hp ⊢
  exact ⟨⟨⟨by omega,by omega⟩,hp.1.2⟩,⟨by omega,by omega⟩,hp.2.2⟩

lemma A_le (n : ℕ) : A n ≤ n := by
  have h := (card_filter_le (P n) (fun p => n-p ∈ P n)).trans
    (card_filter_le (Ico 3 n) Nat.Prime)
  rw [Nat.card_Ico] at h
  exact h.trans (Nat.sub_le _ _)

lemma nonzero (h : recRule a H Z) (ha : 0 < a) (i : ℕ) : 0 < Z i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rw [h.1];decide
    | 1 => rwa [h.2.1]
    | j+2 => rw [h.2.2];exact Nat.add_pos_left (Nat.mul_pos ha (ih _ (by omega))) _

lemma obstruction (ha : 0 < A n) (hf : ¬ good n) :
    2139 * 2^(width n) * A n^(2*width n) ≤ 10000 * prodH n := by
  unfold good at hf
  push Not at hf
  obtain ⟨Z,hz,hu,hr,hb⟩ := hf
  have he : recRule (A n) (twins n) Z := ⟨hz,hu,hr⟩
  have hp : 0 < prodH n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hb
    exact (nonzero he ha _).not_ge hb
  have ht := (strengthened he (k:=width n) (by unfold width;omega)).trans
    (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hb 3))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^width n)^3 * (prodH n)^2 by positivity)
  unfold prodH at *
  rw [show (16:ℕ)=2^4 by decide] at ht
  simp only [mul_pow,← pow_mul] at ht
  simp only [← pow_mul]
  convert ht using 1 <;> ring

lemma weaker (ha : 0 < A n) (hk : 3 ≤ width n) (hf : ¬ good n) :
    2^(width n-3)*A n^(2*width n) < prodH n := by
  have h := obstruction ha hf
  have hp : 0 < 2^(width n-3)*A n^(2*width n) := by positivity
  rw [show (2:ℕ)^width n = 2^3*2^(width n-3) by rw [← pow_add,Nat.add_sub_of_le hk]] at h
  simp only [mul_assoc] at h
  omega

lemma bit_min (hn : 65536 ≤ n) : 17 ≤ width n := by
  have hi : 16 ≤ Nat.log 2 n := le_trans (by decide : 16 ≤ Nat.log 2 65536)
    (Nat.log_mono_right hn)
  unfold width;omega


def Rsum (n j : ℕ) := A (n+6*j) + A (n-6*j)

lemma amgm (f : ℕ → ℕ) (hk : 0 < k) :
    (∏ j ∈ Icc 1 k, f j)*k^k ≤ (∑ j ∈ Icc 1 k, f j)^k := by
  have h := Real.geom_mean_le_arith_mean (Icc 1 k) (fun _ => 1) (fun j => (f j:ℝ))
    (fun _ _ => by norm_num) (by simp [hk]) (fun _ _ => Nat.cast_nonneg _)
  simp only [sum_const,nsmul_eq_mul,Real.rpow_one,Nat.card_Icc,Nat.add_sub_cancel,
    mul_one,one_mul] at h
  have hs := pow_le_pow_left₀ (by positivity) h k
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne',div_pow,le_div_iff₀ (by positivity)] at hs
  exact_mod_cast hs

lemma pair_amgm (n j : ℕ) : 4*twins n j ≤ Rsum n j^2 := by
  have h := Nat.mul_le_mul (rep_le n (n+6*j)) (rep_le n (n-6*j))
  rw [twins,Rsum]
  have hs := sq_nonneg ((A (n+6*j):ℤ)-A (n-6*j))
  zify at *
  nlinarith

lemma prod_amgm (n k : ℕ) (hk : 0 < k) :
    4^k * (∏ j ∈ Icc 1 k, twins n j) * k^(2*k) ≤
      (∑ j ∈ Icc 1 k, Rsum n j)^(2*k) := by
  have h := Finset.prod_le_prod (s:=Icc 1 k) (fun j _ => pair_amgm n j)
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.card_Icc,Nat.add_sub_cancel] at h
  have hu := Nat.pow_le_pow_left (amgm (Rsum n) hk) 2
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2] at hu
  exact (Nat.mul_le_mul_right _ h).trans hu

lemma ratio_cost (hk : 17 ≤ k) :
    10000*8^k ≤ 2139*9^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 8,pow_succ 9];linarith [Nat.zero_le (9^k)]

lemma repulsion (h : 65536 ≤ n) (hf : ¬good n) :
    8 * width n * A n ≤ 3 * ∑ j ∈ Icc 1 (width n), Rsum n j := by
  by_cases ha : A n=0
  · simp [ha]
  have hk := bit_min h
  have ht := obstruction (Nat.pos_of_ne_zero ha) hf
  have hh : 8^width n * 2^width n * A n^(2*width n) ≤ 9^width n * prodH n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10000)
    calc
      _ = (10000*8^width n)*(2^width n*A n^(2*width n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ratio_cost hk)
      _ = 9^width n*(2139*2^width n*A n^(2*width n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have hb := prod_amgm n (width n) (by omega)
  apply (Nat.pow_le_pow_iff_left (by omega : 2*width n≠0)).mp
  calc
    _ = (8^width n*2^width n*A n^(2*width n))*(4^width n*(width n)^(2*width n)) := by
      simp only [mul_pow, pow_mul 8 2]
      have : 8^width n*2^width n*4^width n=(8^2)^width n := by
        rw [← mul_pow,← mul_pow];rfl
      rw [← this];ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh
    _ = 9^width n*(4^width n*prodH n*width n^(2*width n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [mul_pow,pow_mul 3 2];rfl

def centers (X : ℕ) := (range X).filter Even
def lefts (X : ℕ) := (Ico 3 (X/2)).filter Nat.Prime

lemma enough_pairs (X : ℕ) :
    (lefts X).card^2 ≤ ∑ n ∈ centers X, A n := by
  let f : ℕ × ℕ → ℕ := fun pq => pq.1+pq.2
  let s := lefts X ×ˢ lefts X
  have mem {p : ℕ} (hp : p ∈ lefts X) : 3 ≤ p ∧ p < X/2 ∧ p.Prime ∧ p % 2 = 1 := by
    obtain ⟨hi,hh⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact ⟨h₁,h₂,hh,(hh.eq_two_or_odd).resolve_left (by omega)⟩
  have h₁ : ∀ x ∈ s, f x ∈ centers X := by
    intro x hx
    have hp := mem (mem_product.mp hx).1
    have hq := mem (mem_product.mp hx).2
    simp only [f,centers,mem_filter,mem_range,Nat.even_iff]
    omega
  calc
    _ = ∑ _x ∈ s, (1:ℕ) := by simp [s,sq]
    _ = ∑ n ∈ centers X, ∑ _x ∈ s.filter (fun x => f x=n), (1:ℕ) :=
      (sum_fiberwise_of_maps_to h₁ _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro n _
      simp only [sum_const,smul_eq_mul,mul_one,A,R]
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        have hp := mem (mem_product.mp hx).1
        have hq := mem (mem_product.mp hx).2
        change x.1 + x.2 = n at he
        have ht : n-x.1=x.2 := by omega
        simp only [Finset.mem_coe,pool,P,mem_filter,mem_Ico,ht]
        exact ⟨⟨⟨hp.1,by omega⟩,hp.2.2.1⟩,⟨hq.1,by omega⟩,hq.2.2.1⟩
      · intro x hx y hy he
        have hx' : x.1+x.2=n := (mem_filter.mp hx).2
        have hy' : y.1+y.2=n := (mem_filter.mp hy).2
        exact Prod.ext he (by omega)

lemma cap {X : ℕ} (hX : Even X) (hn : n ∈ centers X) :
    A n ≤ 2*(lefts X).card := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  rw [mem_range] at hn
  rw [Nat.even_iff] at hX he
  have hlt : n+2 ≤ X := by omega
  let s := (pool n n).filter (fun p => p < X/2)
  let t := (pool n n).filter (fun p => ¬p < X/2)
  have hs : s ⊆ lefts X := by
    intro p hp
    simp only [s,pool,P,lefts,mem_filter,mem_Ico] at hp ⊢
    exact ⟨⟨hp.1.1.1.1,hp.2⟩,hp.1.1.2⟩
  have ht : t.card ≤ (lefts X).card := by
    apply card_le_card_of_injOn (fun p => n-p)
    · intro p hp
      simp only [Finset.mem_coe,t,pool,P,lefts,mem_filter,mem_Ico] at hp ⊢
      exact ⟨⟨by omega,by omega⟩,hp.1.2.2⟩
    · intro p hp q hq h
      simp only [Finset.mem_coe,t,pool,P,mem_filter,mem_Ico] at hp hq
      dsimp at h
      omega
  have hst : s.card + t.card = A n := card_filter_add_card_filter_not (fun p => p < X/2)
  have := card_le_card hs
  omega

open scoped Classical

def strip (X k : ℕ) := (centers X).filter (fun n => width n = k)
def edges (X k : ℕ) := Ico (2^(k-1)) (2^(k-1)+6*k) ∪
    Ico (min X (2^k) - 6*k) (min X (2^k))

noncomputable def paid (X : ℕ) := (range X).filter (fun n => 65536 ≤ n ∧ Even n ∧ good n)
noncomputable def reserve (X : ℕ) := paid X ∪ range 65536 ∪
    (Icc 1 (width X)).biUnion (edges X)
noncomputable def interior (X k : ℕ) := (strip X k) \ reserve X

variable {X j : ℕ}

lemma reserve_size (X : ℕ) :
    (reserve X).card ≤ (paid X).card + 65536 + 12*(width X)^2 := by
  have he (i : ℕ) : (edges X i).card ≤ 12*i := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Ico,Nat.card_Ico];omega
  have hv : ((Icc 1 (width X)).biUnion (edges X)).card ≤ 12*(width X)^2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Icc 1 (width X), 12*width X := by
        apply sum_le_sum
        intro i hi
        exact (he i).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hi).2)
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];ring
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ hv
  simpa using card_union_le (paid X) (range 65536)

lemma width_mem (hn : n ∈ centers X) : width n ∈ Icc 1 (width X) := by
  rw [mem_Icc,width,width]
  have hh := mem_range.mp (mem_filter.mp hn).1
  exact ⟨by omega,Nat.add_le_add_right (Nat.log_mono_right hh.le) 1⟩

lemma window_range (hk : 17 ≤ k) {y : ℕ} (hl : 2^(k-1) ≤ y)
    (hu : y < min X (2^k)) (he : Even y) : y ∈ strip X k := by
  obtain ⟨hX,hy⟩ := lt_min_iff.mp hu
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hl
  have ht : k-1 ≤ Nat.log 2 y := by
    have hv := Nat.log_mono_right (b:=2) hl
    rwa [Nat.log_pow (by decide)] at hv
  have hd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ hp.ne').trans_lt hy)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hX,he⟩,by unfold width;omega⟩

lemma scope (hn : n ∈ interior X k) :
    65536 ≤ n ∧ ¬good n ∧ width n=k ∧ 6*k ≤ n ∧
    ∀ j ∈ Icc 1 k, n+6*j ∈ strip X k ∧ n-6*j ∈ strip X k := by
  obtain ⟨hs,hout⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hc,heq⟩ := mem_filter.mp hs
  obtain ⟨hr,he⟩ := mem_filter.mp hc
  have hlim := mem_range.mp hr
  have hmin : 65536 ≤ n := by
    by_contra! hh
    exact hout (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_range.mpr hh)))))
  have hf : ¬good n := fun h => hout (mem_union.mpr (Or.inl (mem_union.mpr
    (Or.inl (mem_filter.mpr ⟨hr,hmin,he,h⟩)))))
  have hh : n ∉ edges X k := fun h => hout (mem_union.mpr (Or.inr
    (mem_biUnion.mpr ⟨k,heq ▸ width_mem hc,h⟩)))
  have hk := bit_min hmin
  have hl : 2^(k-1) ≤ n := by
    rw [← heq,width,Nat.add_sub_cancel];exact Nat.pow_log_le_self 2 (by omega)
  have hu : n < min X (2^k) := lt_min hlim (by rw [← heq];exact Nat.lt_pow_succ_log_self (by decide) n)
  simp only [edges,mem_union,mem_Ico] at hh
  have h₀ : 2^(k-1)+6*k ≤ n := le_of_not_gt (fun a => hh (Or.inl ⟨hl,a⟩))
  have h₁ : n < min X (2^k)-6*k := lt_of_not_ge (fun a => hh (Or.inr ⟨a,hu⟩))
  have h₂ : n+6*k < min X (2^k) := by omega
  refine ⟨hmin,hf,heq,(Nat.le_add_left _ _).trans h₀,?_⟩
  intro j hj
  have ht := (mem_Icc.mp hj).2
  rw [Nat.even_iff] at he
  constructor <;> apply window_range (by omega) (by omega) (by omega) <;> rw [Nat.even_iff] <;> omega

lemma neighbors (hj : j ∈ Icc 1 k) (X : ℕ) :
    ∑ n ∈ interior X k, Rsum n j ≤ 2*∑ n ∈ strip X k, A n := by
  simp only [Rsum,sum_add_distrib,two_mul]
  apply Nat.add_le_add
  · refine sum_le_sum_of_injOn (fun n => n+6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    · intro i hi n hn he
      exact Nat.add_right_cancel he
    · intro x hx
      obtain ⟨n,h,rfl⟩ := mem_image.mp hx
      exact ((scope h).2.2.2.2 j hj).1
  · refine sum_le_sum_of_injOn (fun n => n-6*j) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    · intro i hi n hn he
      have h₁ := (scope hi).2.2.2.1
      have h₂ := (scope hn).2.2.2.1
      have h₃ := (mem_Icc.mp hj).2
      dsimp at he;omega
    · intro x hx
      obtain ⟨n,h,rfl⟩ := mem_image.mp hx
      exact ((scope h).2.2.2.2 j hj).2

lemma strip_ineq (hk : 0 < k) (X : ℕ) :
    4 * (∑ n ∈ interior X k, A n) ≤ 3 * (∑ n ∈ strip X k, A n) := by
  have he : (8*k)*(∑ n ∈ interior X k,A n) ≤
      3*∑ n ∈ interior X k, ∑ j ∈ Icc 1 k, Rsum n j := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := scope hi
    rw [← h₃];exact repulsion h₁ h₂
  rw [sum_comm] at he
  have ht := he.trans (Nat.mul_le_mul_left 3 (sum_le_sum (s:=Icc 1 k)
    (fun _ h => neighbors h X)))
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
  linarith only [ht]

lemma sliced (X : ℕ) :
    4*(∑ n ∈ centers X \ reserve X, A n) ≤ 3*∑ n ∈ centers X, A n := by
  have h := sum_le_sum (s:=Icc 1 (width X)) (fun k hk => strip_ineq
    (show 0 < k from (mem_Icc.mp hk).1) X)
  rw [← mul_sum,← mul_sum] at h
  rw [← sum_fiberwise_of_maps_to (g:=width) (t:=Icc 1 (width X))
    (fun _ hn => width_mem (Finset.mem_sdiff.mp hn).1) A,
    ← sum_fiberwise_of_maps_to (g:=width) (t:=Icc 1 (width X)) (fun _ hn => width_mem hn) A]
  have eq (k : ℕ) : ((centers X \ reserve X).filter fun n => width n=k) = interior X k := by
    ext n
    simp only [interior,strip,Finset.mem_sdiff,mem_filter]
    tauto
  simp only [eq]
  exact h

theorem global_count (X : ℕ) (he : Even X) :
    (lefts X).card ≤ 8*((paid X).card + 65536 + 12*(width X)^2) := by
  have hs : (∑ n ∈ (centers X ∩ reserve X), A n) ≤
      ((paid X).card + 65536 + 12*(width X)^2)*(2*(lefts X).card) := by
    apply le_trans (b:=∑ _n ∈ (centers X ∩ reserve X), 2*(lefts X).card)
    · exact sum_le_sum (fun _ hn => cap he (mem_inter.mp hn).1)
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact (card_le_card inter_subset_right).trans (reserve_size X)
  have hu : (∑ n ∈ centers X \ reserve X, A n) +
      (∑ n ∈ centers X ∩ reserve X, A n) = ∑ n ∈ centers X, A n := by
    rw [← sum_union (by
      apply Finset.disjoint_left.mpr
      exact fun _ hn hn' => (Finset.mem_sdiff.mp hn).2 (mem_inter.mp hn').2)]
    congr 1
    ext i
    simp only [mem_union,Finset.mem_sdiff,mem_inter]
    tauto
  by_cases h₀ : (lefts X).card = 0
  · rw [h₀];omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
  linarith only [hs,hu,sliced X,enough_pairs X]

end G018Count

theorem Conjectures.Goldbach.Gn45LadderPrimeCount :
    (by
  classical
  exact
    ∀ X : ℕ, Even X →
      ((Finset.Ico 3 (X/2)).filter Nat.Prime).card ≤
      8 * (((Finset.range X).filter (fun n => 65536 ≤ n ∧ Even n ∧ (
        let P := (Finset.Ico 3 n).filter Nat.Prime
        let k := Nat.log 2 n + 1
        let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
        let H := fun j : ℕ => R (n+6*j) * R (n-6*j)
        ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = R n →
          (∀ i : ℕ, Z (i+2) = R n * Z (i+1) + H ((i+2)/2) * Z i) →
          2^k * (∏ j ∈ Finset.Icc 1 k, H j) < Z (2*k)))).card +
        65536 + 12 * (Nat.log 2 X + 1)^2)) := by
  intro X h
  exact G018Count.global_count X h
