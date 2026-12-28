import Mathlib

/-!
Cubic lower bound for the weighted ladder. The recurrence and the target
are those proposed by coldbean-s in goldbach-proofs PR 15423. This proof
uses a twelfth power potential. Its exponents differ in the first and
last pairs of steps to control boundary losses. The constant 2139/10000
improves the proposed 27/128. Proof developed with OpenAI GPT-6 and Codex.
-/
namespace G018Ladder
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
end G018Ladder

theorem Conjectures.Goldbach.Gn45LadderCubicBound :
    (∀ (a : ℕ) (H Z : ℕ → ℕ), Z 0 = 1 → Z 1 = a → (∀ i : ℕ, Z (i+2) = a * Z (i+1) + H ((i+2)/2) * Z i) → ∀ k : ℕ, 1 ≤ k → 27 * 16^k * a^(2*k) * (∏ j ∈ Finset.Icc 1 k, H j)^2 ≤ 128 * Z (2*k)^3) := by
  intro a H Z hz hu h k hk
  have hh := G018Ladder.strengthened (a:=a) (H:=H) (Z:=Z) ⟨hz,hu,h⟩ hk
  simp only [mul_assoc] at hh ⊢
  omega
