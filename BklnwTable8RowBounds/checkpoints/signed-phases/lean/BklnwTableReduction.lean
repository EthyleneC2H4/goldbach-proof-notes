import Conjectures.Goldbach.RhSchoenfeldPsi
/-! Fixed-parameter estimates for Table 8.
Intervals are closed and real. Weighted zero and one-sided inequalities
are those in the verified Sutherland implementation of SchoenfeldRH.
OpenAI GPT-6 and Codex. -/
namespace G018Bkl
noncomputable section

open SchoenfeldRH

def Relative (x e : ℝ) := |Chebyshev.psi x - x| < e*x

lemma zone_price (hRH : RiemannHypothesis) {m B C L : ℝ} (hm : 51 ≤ m)
    (hl : m-1/2 ≤ B) (hu : B ≤ m+1/2)
    (hL : Real.log ((m+1/2)/Real.pi) ≤ L)
    (hC : m * (L^2/(2*3.1415)+9/20) ≤ (m-1/2)*C) :
    m*zeroSumW B ≤ C := by
  have hm0 : 0 < m := by linarith
  have hp : 50 ≤ B := by linarith
  have hB : 0 < B := by linarith
  have hv : 0 ≤ Real.log (B/Real.pi) := Real.log_nonneg
    ((one_le_div Real.pi_pos).mpr (by linarith [Real.pi_lt_d4]))
  have hw : Real.log (B/Real.pi) ≤ L :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu Real.pi_pos.le)).trans hL
  have hz : B*zeroSumW B ≤ L^2/(2*3.1415)+9/20 :=
    (zeroSumW_le_of_RH' hRH B hp).trans (add_le_add (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ hv hw _) (by norm_num) (by linarith [Real.pi_gt_d4])) le_rfl)
  have hq := (mul_le_mul_of_nonneg_right hl (zeroSumW_nonneg B)).trans hz
  apply le_of_mul_le_mul_left _ (show 0 < m - 1/2 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hq hm0.le,hC]

lemma fixed_integer (hRH : RiemannHypothesis) (n : Nat) (hn : 2 ≤ n)
    (m L C : ℝ) (hm : 51 ≤ m) (hne : ∀ j : Nat, m ≠ 2*j)
    (hL : Real.log ((m+1/2)/Real.pi) ≤ L)
    (hC : m * (L^2/(2*3.1415)+9/20) ≤ (m-1/2)*C)
    (h0 : 0 ≤ C) :
    |Chebyshev.psi n - (n:ℝ)| ≤ (n:ℝ)/(m-1)+(Real.sqrt n+1)*C+3 := by
  have hi := psi_sub_le_of_RH hRH n hn m (by linarith)
  have lo := sub_psi_le_of_RH hRH n hn m (by linarith) hne
  have h₁ := zone_price hRH hm (B:=m-1/2) le_rfl (by linarith) hL hC
  have h₂ := zone_price hRH hm (B:=m+1/2) (by linarith) le_rfl hL hC
  have inv : (n:ℝ)/(m+1) ≤ (n:ℝ)/(m-1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · linarith only [lo,inv,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Real.sqrt n + 1)]
  · linarith only [hi,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (n:ℝ)),h0]

lemma fixed_real (hRH : RiemannHypothesis) (m L C Y ε : ℝ) (hm : 51 ≤ m)
    (hne : ∀ j : Nat, m ≠ 2*j) (hY : 2 ≤ Y) (h0 : 0 ≤ C)
    (hL : Real.log ((m+1/2)/Real.pi) ≤ L)
    (hC : m * (L^2/(2*3.1415)+9/20) ≤ (m-1/2)*C)
    (he : 1/(m-1) + C/Y + (C+4)/Y^2 < ε) :
    ∀ x : ℝ, Y^2 ≤ x → Relative x ε := by
  intro x hx
  have h₂ : 2 ≤ x := by nlinarith
  have hx' : 0 < x := by linarith
  have hf := Nat.floor_le hx'.le
  have hb := fixed_integer hRH ⌊x⌋₊ (Nat.le_floor (by norm_num;linarith)) m L C hm hne hL hC h0
  have hp : 0 < Y := by linarith
  have h₁ : Real.sqrt x ≤ x/Y := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hx)
      (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx'.le)
  have h₃ : 1 ≤ x/Y^2 := (one_le_div (by positivity)).mpr hx
  have hm' : (⌊x⌋₊:ℝ)/(m-1) ≤ x/(m-1) := div_le_div_of_nonneg_right hf (by linarith)
  have hi := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hf).trans h₁) h0
  have hj := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ C+4)
  have ht : (x/(m-1) + C*(x/Y) + x/Y^2*(C+4)) < ε*x := by
    calc
      _ = (1/(m-1)+C/Y+(C+4)/Y^2)*x := by ring
      _ < _ := mul_lt_mul_of_pos_right he hx'
  rw [Relative,Chebyshev.psi_eq_psi_coe_floor,abs_lt]
  constructor <;> linarith only [ht,hf,Nat.lt_floor_add_one x,(abs_le.mp hb).1,
    (abs_le.mp hb).2,hm',hi,hj]

lemma odd_param (m : ℕ) (hm : Odd m) : ∀ j : Nat, (m:ℝ) ≠ 2*j := by
  intro j h
  have : m = 2*j := by exact_mod_cast h
  rw [Nat.odd_iff] at hm
  omega

lemma log_2e8 :
    Real.log (((628299999:ℝ)+1/2)/Real.pi) ≤ 19.114 := by
  have h : ((628299999:ℝ)+1/2)/Real.pi ≤ 2*10^8 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_ten_eq]
  norm_num
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

lemma log_3e8 :
    Real.log (((942449999:ℝ)+1/2)/Real.pi) ≤ 19.5193 := by
  have h : ((942449999:ℝ)+1/2)/Real.pi ≤ 3*10^8 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_ten_eq]
  norm_num
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9,Real.log_three_lt_d9]

lemma log_3e9 :
    Real.log (((9424499999:ℝ)+1/2)/Real.pi) ≤ 21.822 := by
  have h : ((9424499999:ℝ)+1/2)/Real.pi ≤ 3*10^9 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_ten_eq]
  norm_num
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9,Real.log_three_lt_d9]

def mark40 : ℝ := 3303000000^2
def mark45 : ℝ := 6206000000^2
def mark50 : ℝ := 75210000000^2

theorem cut40 (hRH : RiemannHypothesis) :
    ∀ x ≥ mark40, Relative x (193378/10^13) := by
  refine fixed_real hRH 628299999 19.114 58.60 3303000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_2e8 (by norm_num) (by norm_num)
  exact_mod_cast odd_param 628299999 (by decide)

theorem cut45 (hRH : RiemannHypothesis) :
    ∀ x ≥ mark45, Relative x (109073/10^13) := by
  refine fixed_real hRH 942449999 19.5193 61.091 6206000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e8 (by norm_num) (by norm_num)
  exact_mod_cast odd_param 942449999 (by decide)

theorem cut50 (hRH : RiemannHypothesis) :
    ∀ x ≥ mark50, Relative x (111990/10^14) := by
  refine fixed_real hRH 9424499999 21.822 76.242 75210000000 _ (by norm_num)
    ?_ (by norm_num) (by norm_num) log_3e9 (by norm_num) (by norm_num)
  exact_mod_cast odd_param 9424499999 (by decide)

lemma exp_nat (n : ℕ) : (2:ℝ)^n ≤ Real.exp (n:ℝ) := by
  rw [show (n:ℝ) = (n:ℝ)*1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

lemma threshold (hRH : RiemannHypothesis) (b ε : ℝ) (hb : 4 ≤ b) (he : 0 ≤ ε)
    (h1 : 30000 ≤ Real.exp b) (h2 : b^2 ≤ 24*ε*Real.exp (b/2))
    {x : ℝ} (hx : Real.exp b ≤ x) : Relative x ε := by
  have hx' := (Real.exp_pos b).trans_le hx
  have hl : b ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos b) hx
    rwa [Real.log_exp] at h
  let t := Real.log x-b
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have hlog : Real.log x ≤ b*Real.exp (t/4) := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/4)) (by linarith : 0 ≤ b)
    have hL : Real.log x = b+t := by unfold t;ring
    nlinarith only [hm,hL,mul_le_mul_of_nonneg_right hb ht]
  have hroot : Real.exp (b/2)*Real.exp (t/4)^2 = Real.sqrt x := by
    rw [sq,← Real.exp_add,← Real.exp_add,
      show b/2+(t/4+t/4) = Real.log (Real.sqrt x) by rw [Real.log_sqrt hx'.le];unfold t;ring,
      Real.exp_log (by positivity)]
  have hz : (Real.log x)^2 ≤ ε*(8*Real.pi)*Real.sqrt x := by
    calc
      _ ≤ (b*Real.exp (t/4))^2 := pow_le_pow_left₀ (by linarith) hlog _
      _ = b^2*Real.exp (t/4)^2 := mul_pow _ _ _
      _ ≤ (24*ε*Real.exp (b/2))*Real.exp (t/4)^2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 24*ε*Real.sqrt x := by rw [mul_assoc,hroot]
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (mul_nonneg he (Real.sqrt_nonneg x))]
  refine (schoenfeld_large_of_RH hRH x (h1.trans hx)).trans_le ?_
  rw [div_le_iff₀ (by positivity : 0 < 8*Real.pi)]
  have hh := mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg x)
  rw [mul_left_comm,Real.mul_self_sqrt hx'.le] at hh
  linarith only [hh]

lemma over100 (hRH : RiemannHypothesis) {x ε : ℝ}
    (he : 1/10^12 ≤ ε) (hx : Real.exp 100 ≤ x) : Relative x ε := by
  refine threshold hRH 100 ε (by norm_num) (by linarith) ?_ ?_ hx
  · exact (show (30000:ℝ) ≤ 2^100 by norm_num).trans (by simpa using exp_nat 100)
  · have h : (2:ℝ)^50 ≤ Real.exp (100/2) := by rw [show (100:ℝ)/2=50 by norm_num]; simpa using exp_nat 50
    exact le_trans (b:=24*(1/10^12)*2^50) (by norm_num)
      (mul_le_mul (by linarith only [he]) h (by positivity) (by linarith))

set_option maxRecDepth 32768 in
lemma over400 (hRH : RiemannHypothesis) {x ε : ℝ}
    (he : 1/10^55 ≤ ε) (hx : Real.exp 400 ≤ x) : Relative x ε := by
  refine threshold hRH 400 ε (by norm_num) (by linarith) ?_ ?_ hx
  · exact (show (30000:ℝ) ≤ 2^100 by norm_num).trans ((exp_nat 100).trans (Real.exp_le_exp.mpr (by norm_num)))
  · have h : (2:ℝ)^200 ≤ Real.exp (400/2) := by rw [show (400:ℝ)/2=200 by norm_num]; simpa using exp_nat 200
    exact le_trans (b:=24*(1/10^55)*2^200) (by norm_num)
      (mul_le_mul (by linarith only [he]) h (by positivity) (by linarith))

abbrev Row := ℕ × ℕ × ℕ × ℕ

def remainingRows : List Row := [
    (100, 200, 245299, 17),
    (200, 300, 218154, 17),
    (300, 400, 209022, 17),
    (400, 500, 203981, 17),
    (500, 600, 199986, 17),
    (600, 700, 198894, 17),
    (700, 800, 197643, 17),
    (800, 900, 196710, 17),
    (900, 1000, 195987, 17),
    (1000, 1500, 194751, 17),
    (1500, 2000, 193677, 17),
    (2000, 2500, 192279, 17),
    (2500, 3000, 906304, 18),
    (3000, 3500, 459972, 19),
    (3500, 4000, 248641, 20),
    (4000, 4500, 142633, 21),
    (4500, 5000, 868295, 23),
    (5000, 5500, 563030, 24),
    (5500, 6000, 391348, 25),
    (6000, 6500, 294288, 26),
    (6500, 7000, 238493, 27),
    (7000, 7500, 207655, 28),
    (7500, 8000, 196150, 29),
    (8000, 8500, 197611, 30),
    (8500, 9000, 212970, 31),
    (9000, 9500, 244532, 32),
    (9500, 10000, 297001, 33),
    (10000, 10500, 378493, 34),
    (10500, 11000, 510153, 35),
    (11000, 11500, 714264, 36),
    (11500, 12000, 104329, 36),
    (12000, 12500, 159755, 37),
    (12500, 13000, 253362, 38),
    (13000, 13500, 413554, 39),
    (13500, 14000, 721538, 40),
    (14000, 15000, 122655, 40),
    (15000, 16000, 410696, 42),
    (16000, 17000, 151402, 43),
    (17000, 18000, 620397, 45),
    (18000, 19000, 282833, 46),
    (19000, 20000, 136785, 47),
    (20000, 21000, 716209, 49),
    (21000, 22000, 411842, 50),
    (22000, 23000, 243916, 51),
    (23000, 24000, 156474, 52),
    (24000, 25000, 107022, 53),
    (25000, 26000, 757240, 55)]

def Rows := (40,45,193378,13)::(45,50,109073,13)::(50,100,111990,14)::remainingRows

def Target : Prop := (let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (40, 45, 193378, 13),
    (45, 50, 109073, 13),
    (50, 100, 111990, 14),
    (100, 200, 245299, 17),
    (200, 300, 218154, 17),
    (300, 400, 209022, 17),
    (400, 500, 203981, 17),
    (500, 600, 199986, 17),
    (600, 700, 198894, 17),
    (700, 800, 197643, 17),
    (800, 900, 196710, 17),
    (900, 1000, 195987, 17),
    (1000, 1500, 194751, 17),
    (1500, 2000, 193677, 17),
    (2000, 2500, 192279, 17),
    (2500, 3000, 906304, 18),
    (3000, 3500, 459972, 19),
    (3500, 4000, 248641, 20),
    (4000, 4500, 142633, 21),
    (4500, 5000, 868295, 23),
    (5000, 5500, 563030, 24),
    (5500, 6000, 391348, 25),
    (6000, 6500, 294288, 26),
    (6500, 7000, 238493, 27),
    (7000, 7500, 207655, 28),
    (7500, 8000, 196150, 29),
    (8000, 8500, 197611, 30),
    (8500, 9000, 212970, 31),
    (9000, 9500, 244532, 32),
    (9500, 10000, 297001, 33),
    (10000, 10500, 378493, 34),
    (10500, 11000, 510153, 35),
    (11000, 11500, 714264, 36),
    (11500, 12000, 104329, 36),
    (12000, 12500, 159755, 37),
    (12500, 13000, 253362, 38),
    (13000, 13500, 413554, 39),
    (13500, 14000, 721538, 40),
    (14000, 15000, 122655, 40),
    (15000, 16000, 410696, 42),
    (16000, 17000, 151402, 43),
    (17000, 18000, 620397, 45),
    (18000, 19000, 282833, 46),
    (19000, 20000, 136785, 47),
    (20000, 21000, 716209, 49),
    (21000, 22000, 411842, 50),
    (22000, 23000, 243916, 51),
    (23000, 24000, 156474, 52),
    (24000, 25000, 107022, 53),
    (25000, 26000, 757240, 55)]
  ∀ r ∈ rows, ∀ x : ℝ,
    Real.exp (r.1 : ℝ) ≤ x → x ≤ Real.exp (r.2.1 : ℝ) →
      |Chebyshev.psi x - x| < ((r.2.2.1 : ℝ) / 10 ^ r.2.2.2) * x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_test : ∀ r ∈ remainingRows,
    (100 ≤ r.1 ∧ 10^r.2.2.2 ≤ 10^12*r.2.2.1) ∨
    (400 ≤ r.1 ∧ 10^r.2.2.2 ≤ 10^55*r.2.2.1) := by decide +kernel

def satisfied (r : Row) := ∀ x : ℝ, Real.exp r.1 ≤ x → x ≤ Real.exp r.2.1 →
  Relative x (r.2.2.1/10^r.2.2.2)

theorem all_past100 (hRH : RiemannHypothesis) :
    ∀ r ∈ remainingRows, satisfied r := by
  intro r hr x hx _
  rcases row_test r hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · apply over100 hRH
    · rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
      exact_mod_cast h₂
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast h₁)).trans hx
  · apply over400 hRH
    · rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
      exact_mod_cast h₂
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast h₁)).trans hx

def FiniteBands : Prop :=
  (∀ x : ℝ, Real.exp 40 ≤ x → x < mark40 → Relative x (193378/10^13)) ∧
  (∀ x : ℝ, Real.exp 45 ≤ x → x < mark45 → Relative x (109073/10^13)) ∧
  (∀ x : ℝ, Real.exp 50 ≤ x → x < mark50 → Relative x (111990/10^14))

lemma below_exp {x : ℝ} {n : ℕ} (hx : x ≤ (27/10)^n) : x ≤ Real.exp (n:ℝ) := by
  rw [show (n:ℝ) = (n:ℝ)*1 by ring, Real.exp_nat_mul]
  exact hx.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _)

theorem restricted (h : Target) : FiniteBands := by
  change ∀ r ∈ Rows, satisfied r at h
  have ha : mark40 ≤ Real.exp 45 := by
    simpa using below_exp (x:=mark40) (n:=45) (by norm_num [mark40])
  have hb : mark45 ≤ Real.exp 50 := by
    simpa using below_exp (x:=mark45) (n:=50) (by norm_num [mark45])
  have hc : mark50 ≤ Real.exp 100 := by
    simpa using below_exp (x:=mark50) (n:=100) (by norm_num [mark50])
  refine ⟨?_,?_,?_⟩
  · intro x hl hu
    have hh := h (40,45,193378,13) (.head _)
    simp only [satisfied,Nat.cast_ofNat] at hh
    exact hh x hl (hu.le.trans ha)
  · intro x hl hu
    have hh := h (45,50,109073,13) (.tail _ (.head _))
    simp only [satisfied,Nat.cast_ofNat] at hh
    exact hh x hl (hu.le.trans hb)
  · intro x hl hu
    have hh := h (50,100,111990,14) (.tail _ (.tail _ (.head _)))
    simp only [satisfied,Nat.cast_ofNat] at hh
    exact hh x hl (hu.le.trans hc)

theorem complete (hRH : RiemannHypothesis) (h : FiniteBands) : Target := by
  change ∀ r ∈ Rows, satisfied r
  intro r hr
  rw [Rows,List.mem_cons,List.mem_cons,List.mem_cons] at hr
  rcases hr with rfl|rfl|rfl|hr
  · simp only [satisfied,Nat.cast_ofNat]
    intro x hl _
    rcases lt_or_ge x mark40 with hx|hx
    · exact h.1 x hl hx
    exact cut40 hRH x hx
  · simp only [satisfied,Nat.cast_ofNat]
    intro x hl _
    rcases lt_or_ge x mark45 with hx|hx
    · exact h.2.1 x hl hx
    exact cut45 hRH x hx
  · simp only [satisfied,Nat.cast_ofNat]
    intro x hl _
    rcases lt_or_ge x mark50 with hx|hx
    · exact h.2.2 x hl hx
    exact cut50 hRH x hx
  · exact all_past100 hRH r hr

theorem reduction (hRH : RiemannHypothesis) : Target ↔ FiniteBands :=
  ⟨restricted,complete hRH⟩

end
end G018Bkl
#print axioms G018Bkl.reduction
#print axioms G018Bkl.all_past100
#print axioms G018Bkl.cut40
#print axioms G018Bkl.cut45
#print axioms G018Bkl.cut50


namespace G018Bkl
noncomputable section

def Buthe : Prop := (let rows : List (ℕ × ℤ × ℤ) := [
    (10000000000, -77, 85),
    (20000000000, -75, 64),
    (40000000000, -73, 80),
    (80000000000, -80, 86),
    (160000000000, -88, 68),
    (320000000000, -88, 78),
    (640000000000, -66, 74),
    (1000000000000, -80, 81),
    (2000000000000, -79, 76),
    (4000000000000, -73, 73),
    (8000000000000, -80, 76),
    (16000000000000, -80, 68),
    (32000000000000, -67, 93),
    (64000000000000, -78, 77),
    (100000000000000, -79, 72),
    (200000000000000, -60, 76),
    (400000000000000, -65, 73),
    (800000000000000, -81, 88),
    (1600000000000000, -66, 86),
    (3200000000000000, -74, 86),
    (6400000000000000, -73, 66),
    (10000000000000000, -88, 74),
    (20000000000000000, -87, 70),
    (40000000000000000, -65, 73),
    (80000000000000000, -82, 77),
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)]
  ∀ r ∈ rows, ∀ t : ℝ, (r.1 : ℝ) ≤ t → t ≤ 2 * (r.1 : ℝ) →
    (r.2.1 : ℝ) / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ (r.2.2 : ℝ) / 100)

def EndPoint : ℝ := 10240000000000000000
def Residual : Prop :=
  (∀ x : ℝ, EndPoint < x → x < mark40 → Relative x (193378/10^13)) ∧
  (∀ x : ℝ, Real.exp 45 ≤ x → x < mark45 → Relative x (109073/10^13)) ∧
  (∀ x : ℝ, Real.exp 50 ≤ x → x < mark50 → Relative x (111990/10^14))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma last_six (h : Buthe) {x : ℝ} (hx : Real.exp 40 ≤ x) (hu : x ≤ EndPoint) :
    -1 ≤ (x-Chebyshev.psi x) / Real.sqrt x ∧ (x-Chebyshev.psi x)/Real.sqrt x ≤ 1 := by
  have hb : 160000000000000000 ≤ Real.exp 40 := by
    simpa using below_exp (x:=160000000000000000) (n:=40) (by norm_num)
  have h₀ := hb.trans hx
  unfold EndPoint at hu
  unfold Buthe at h
  dsimp only at h
  by_cases h0 : x ≤ 320000000000000000
  · have hl : (160000000000000000:ℝ) ≤ x := by linarith only [h₀]
    have hg := h (160000000000000000,-71,92) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h0)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]
  by_cases h1 : x ≤ 640000000000000000
  · have hl : (320000000000000000:ℝ) ≤ x := by linarith only [h0]
    have hg := h (320000000000000000,-78,71) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h1)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]
  by_cases h2 : x ≤ 1280000000000000000
  · have hl : (640000000000000000:ℝ) ≤ x := by linarith only [h1]
    have hg := h (640000000000000000,-94,82) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h2)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]
  by_cases h3 : x ≤ 2560000000000000000
  · have hl : (1280000000000000000:ℝ) ≤ x := by linarith only [h2]
    have hg := h (1280000000000000000,-94,75) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h3)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]
  by_cases h4 : x ≤ 5120000000000000000
  · have hl : (2560000000000000000:ℝ) ≤ x := by linarith only [h3]
    have hg := h (2560000000000000000,-82,86) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h4)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]
  by_cases h5 : x ≤ 10240000000000000000
  · have hl : (5120000000000000000:ℝ) ≤ x := by linarith only [h4]
    have hg := h (5120000000000000000,-83,94) (by decide +kernel) x (by norm_num; exact hl) (by norm_num; exact h5)
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]

  linarith

theorem initial_band (h : Buthe) {x : ℝ} (hx : Real.exp 40 ≤ x) (hu : x ≤ EndPoint) :
    Relative x (193378/10^13) := by
  have hs := last_six h hx hu
  have hb : 160000000000000000 ≤ Real.exp 40 := by
    simpa using below_exp (x:=160000000000000000) (n:=40) (by norm_num)
  have h₀ := hb.trans hx
  have h₁ : 400000000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < Real.sqrt x := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp] at hs
  have hsq := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hh : Real.sqrt x < 193378 / 10^13 * x := by
    nlinarith only [hsq,h₁,sq_nonneg (Real.sqrt x - 400000000)]
  rw [Relative,abs_lt]
  constructor <;> linarith only [hh,hs.1,hs.2]

theorem further (hRH : RiemannHypothesis) (h : Buthe) : Target ↔ Residual := by
  rw [reduction hRH]
  constructor
  · intro hF
    have hm : Real.exp 40 ≤ EndPoint := by
      have hu : Real.exp 1 < (11:ℝ)/4 := by linarith [Real.exp_one_lt_d9]
      rw [show (40:ℝ) = ↑(40:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hu.le _).trans (by norm_num [EndPoint])
    exact ⟨fun x hx hy => hF.1 x (hm.trans hx.le) hy,hF.2⟩
  · intro hR
    refine ⟨?_,hR.2⟩
    intro x hx hu
    rcases le_or_gt x EndPoint with h₀|h₀
    · exact initial_band h hx h₀
    exact hR.1 x h₀ hu

end
end G018Bkl
#print axioms G018Bkl.further
