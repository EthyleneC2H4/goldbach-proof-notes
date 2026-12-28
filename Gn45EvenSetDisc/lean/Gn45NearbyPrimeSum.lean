import Mathlib
/- Nearby prime sum for GN45, proposed by coldbean-s in PR 15423.
   The proof below improves the squared distance coefficient from 90 to 36.
   It reuses our independent cubic inequality for the same recurrence. -/

/-!
Cubic lower bound for the weighted ladder. The recurrence and the target
are those proposed by coldbean-s in goldbach-proofs PR 15423. This proof
uses a twelfth power potential. Its exponents differ in the first and
last pairs of steps to control boundary losses. The constant 2139/10000
improves the proposed 27/128. Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018NearbyCubic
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
end G018NearbyCubic

namespace G018Nearby
open Finset G018NearbyCubic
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

def dist (u m : ℕ) := u-m+(m-u)
def radius (m : ℕ) := Nat.log 2 m + 2
def power (K : ℕ) := 36*K^2
def w (m n : ℕ) := A n ^ power (radius m) * 2^(m^2 - dist n m^2)
def domain (m : ℕ) := (Icc (m/2) (2*m)).filter fun n => n % 6 = m % 6

lemma pow_size (hm : 131072 ≤ m) :
    19 ≤ radius m ∧ 24*(radius m)^2 ≤ m ∧ 2*m < 2^(radius m) := by
  have hi : 17 ≤ Nat.log 2 m := le_trans (by decide : 17 ≤ Nat.log 2 131072)
    (Nat.log_mono_right hm)
  have hl (t : ℕ) (ht : 17 ≤ t) : 24*(t+2)^2 ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t h ih =>
      rw [pow_succ 2 t]
      nlinarith only [ih,h,Nat.zero_le ((t-17)^2),show 17*t ≤ t^2 by nlinarith]
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  exact ⟨by unfold radius;omega,(hl _ hi).trans (Nat.pow_log_le_self 2 (by omega : m ≠ 0)),
    by unfold radius;rw [pow_succ 2 (Nat.log 2 m+1)];omega⟩

lemma dist_le (hn : n ∈ domain m) : dist n m ≤ m := by
  have hi := mem_Icc.mp (mem_filter.mp hn).1
  unfold dist
  omega

lemma best (hm : 131072 ≤ m) (ha : 0 < A m) :
    ∃ n ∈ domain m, 0 < A n ∧ dist n m^2 < 36*(radius m)^3 ∧
      ∀ u ∈ domain m, w m u ≤ w m n := by
  have hm' : m ∈ domain m := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  obtain ⟨n,hn,h⟩ := exists_max_image (domain m) (w m) ⟨m,hm'⟩
  have ht := h _ hm'
  have hi : 2^(m^2) ≤ w m n := by
    apply le_trans _ ht
    rw [w,show dist m m = 0 by simp [dist]]
    simp only [zero_pow (by decide : 2 ≠ 0),Nat.sub_zero]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hk,_,hup⟩ := pow_size hm
  have hpow : power (radius m) ≠ 0 := by unfold power;positivity
  refine ⟨n,hn,?_,?_,h⟩
  · by_contra! hz
    rw [w,Nat.eq_zero_of_le_zero hz,zero_pow hpow,zero_mul] at hi
    exact (by positivity : 0 < 2^(m^2)).not_ge hi
  have hb := (A_le n).trans_lt ((mem_Icc.mp (mem_filter.mp hn).1).2.trans_lt hup)
  have hc := hi.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hb hpow)
    (show 0 < 2^(m^2-dist n m^2) by positivity))
  rw [← pow_mul,← pow_add,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hc
  have hd := Nat.pow_le_pow_left (dist_le hn) 2
  rw [show radius m*power (radius m)=36*(radius m)^3 by unfold power;ring] at hc
  omega

lemma bit_min (hn : 65536 ≤ n) : 17 ≤ width n := by
  have hi : 16 ≤ Nat.log 2 n := le_trans (by decide : 16 ≤ Nat.log 2 65536)
    (Nat.log_mono_right hn)
  unfold width;omega

lemma near (hm : 131072 ≤ m) (hn : n ∈ domain m)
    (h : dist n m^2 < 36*(radius m)^3) :
    65536 ≤ n ∧ width n ≤ radius m ∧
    ∀ j ∈ Icc 1 (width n), n+6*j ∈ domain m ∧ n-6*j ∈ domain m ∧ 6*j ≤ n := by
  obtain ⟨hk,hs,hu⟩ := pow_size hm
  have hh := mem_Icc.mp (mem_filter.mp hn).1
  have hr := (mem_filter.mp hn).2
  have hn' : 65536 ≤ n := by omega
  have hw : width n ≤ radius m := by
    have hi := Nat.pow_log_le_self 2 (by omega : n≠0)
    have hj := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hi.trans_lt (hh.2.trans_lt hu))
    unfold width;omega
  refine ⟨hn',hw,?_⟩
  intro j hj
  have hj' := mem_Icc.mp hj
  have hd : dist n m ≤ 6 * (radius m)^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ _ := h.le
      _ ≤ _ := by
        rw [mul_pow,← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : radius m ≤ radius m^2 := by nlinarith
  unfold dist at hd
  simp only [domain,mem_filter,mem_Icc]
  omega

lemma squares {u : ℕ} (h : u ≤ n) :
    (dist (n+u) m)^2 + (dist (n-u) m)^2 = 2*(dist n m)^2+2*u^2 := by
  have he (a b : ℕ) : (dist a b)^2 + 2*a*b = a^2+b^2 := by
    rcases le_total a b with hl|hl
    · have hd : dist a b + a = b := by unfold dist;omega
      nlinarith [congrArg (fun t:ℕ => t^2) hd]
    · have hd : dist a b + b = a := by unfold dist;omega
      nlinarith [congrArg (fun t:ℕ => t^2) hd]
  have hn : n-u+u=n := Nat.sub_add_cancel h
  have e := he (n+u) m
  have f := he (n-u) m
  have g := he n m
  generalize n-u=v at hn f ⊢
  subst n
  nlinarith only [e,f,g]

lemma component {j : ℕ} (h : ∀ u ∈ domain m, w m u ≤ w m n)
    (hn : n ∈ domain m) (hj : n+6*j ∈ domain m ∧ n-6*j ∈ domain m ∧ 6*j ≤ n) :
    (twins n j)^power (radius m) ≤
      (A n^power (radius m))^2 * 2^(72*j^2) := by
  have hl := Nat.mul_le_mul (h _ hj.1) (h _ hj.2.1)
  simp only [w] at hl
  rw [mul_mul_mul_comm,← pow_add,← sq, mul_pow,← pow_mul 2 _ 2, mul_comm (m^2-dist n m^2) 2] at hl
  have hd₁ := Nat.pow_le_pow_left (dist_le hj.1) 2
  have hd₂ := Nat.pow_le_pow_left (dist_le hj.2.1) 2
  have hd₃ := Nat.pow_le_pow_left (dist_le hn) 2
  have hd := squares (m:=m) hj.2.2
  have hsq : 2*(6*j)^2 = 72*j^2 := by ring
  let r := (m^2-dist (n+6*j) m^2)+(m^2-dist (n-6*j) m^2)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  rw [twins,mul_pow,mul_assoc _ (2^(72*j^2)),← pow_add]
  simp only [r]
  rw [show 72*j^2+(m^2-dist (n+6*j) m^2+(m^2-dist (n-6*j) m^2)) =
      2*(m^2-dist n m^2) by omega]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (rep_le _ _) _) (Nat.pow_le_pow_left (rep_le _ _) _))) hl

lemma sum_sq (k : ℕ) :
    (∑ j ∈ Icc 1 k, 72*j^2) = 12*k*(k+1)*(2*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih];ring

lemma budget (hk : 17 ≤ k) (h : k ≤ K) :
    (∑ j ∈ Icc 1 k, 72*j^2) ≤ (k-3)*power K := by
  rw [sum_sq,power]
  have hh : (k+1)*(2*k+1) ≤ 3*(k-3)*k := by
    have he : k-3+3=k := by omega
    generalize k-3=z at he ⊢
    subst k
    nlinarith
  calc
    _ = 12*k*((k+1)*(2*k+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (12*k) hh
    _ = (k-3)*(36*k^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem gain (hm : 131072 ≤ m) (hn : n ∈ domain m) (ha : 0 < A n)
    (hd : dist n m^2 < 36*(radius m)^3)
    (hw : ∀ u ∈ domain m, w m u ≤ w m n) : good n := by
  obtain ⟨h₁,h₂,h₃⟩ := near hm hn hd
  have hk := bit_min h₁
  have hq := budget hk h₂
  have hu : prodH n ^ power (radius m) ≤
      (2^(width n-3)*A n^(2*width n)) ^ power (radius m) := by
    let t := power (radius m)
    have ht : prodH n ^ t ≤ ∏ j ∈ Icc 1 (width n), ((A n^t)^2*2^(72*j^2)) := by
      rw [prodH,← prod_pow]
      exact prod_le_prod fun j h => component hw hn (h₃ j h)
    rw [Finset.prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,Nat.card_Icc,
      Nat.add_sub_cancel] at ht
    apply ht.trans
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    rw [show t*(2*width n)=2*width n*power (radius m) by dsimp [t];ring,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)
  by_contra hf
  have ht := (pow_size hm).1
  exact hu.not_gt (Nat.pow_lt_pow_left (weaker ha (by omega) hf)
    (by unfold power;positivity))

theorem nearby (hm : 131072 ≤ m) (he : Even m) (ha : 0 < A m) :
    ∃ n : ℕ, 65536 ≤ n ∧ Even n ∧ n % 6 = m % 6 ∧ dist n m^2 < 36*(radius m)^3 ∧ good n := by
  obtain ⟨n,hn,h₀,hd,hw⟩ := best hm ha
  have ht := (mem_filter.mp hn).2
  refine ⟨n,(near hm hn hd).1,?_,ht,hd,gain hm hn h₀ hd hw⟩
  rw [Nat.even_iff] at he ⊢
  omega

end G018Nearby

theorem Conjectures.Goldbach.Gn45NearbyPrimeSum :
    (∀ m : ℕ, 131072 ≤ m → Even m →
      (let P := (Finset.Ico 3 m).filter Nat.Prime
       0 < (P.filter (fun p => m-p ∈ P)).card) →
    ∃ n : ℕ, 65536 ≤ n ∧ Even n ∧ n % 6 = m % 6 ∧
      ((n - m) + (m - n))^2 < 90 * (Nat.log 2 m + 2)^3 ∧
      (let P := (Finset.Ico 3 n).filter Nat.Prime
       let k := Nat.log 2 n + 1
       let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
       let H := fun j : ℕ => R (n+6*j) * R (n-6*j)
       ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = R n →
         (∀ i : ℕ, Z (i+2) = R n * Z (i+1) + H ((i+2)/2) * Z i) →
         2^k * (∏ j ∈ Finset.Icc 1 k, H j) < Z (2*k))) := by
  intro m hm he ha
  obtain ⟨n,hn,h₂,h₃,h₄,h₅⟩ := G018Nearby.nearby hm he ha
  refine ⟨n,hn,h₂,h₃,?_,h₅⟩
  unfold G018Nearby.dist G018Nearby.radius at h₄
  omega
