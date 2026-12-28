import RampUniform
namespace G018Ramp
noncomputable section
open Finset

-- Short divisors in the central prime interval.
def cutoff (X : ℕ) := (X:ℝ)^(1/3:ℝ)
def center (X : ℕ) := (Icc ((X+2)/3) (2*X/3)).filter Nat.Prime
def ds (X : ℕ) := (Icc 1 ⌊cutoff X⌋₊).filter (fun d => d.Coprime X)
def left (X : ℕ) : ℝ := ((X:ℝ)-1)/3
def right (X : ℕ) : ℝ := 2*(X:ℝ)/3
def W (X d : ℕ) : ℝ := mu d * (Real.log X/3 - Real.log d)
def H (X n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d => d^3 ≤ X), W X d
def hit (X d : ℕ) := ∑ p ∈ (center X).filter (fun p => p ≡ X [MOD d]), Real.log p
def total (X : ℕ) := ∑ p ∈ center X, Real.log p * H X (X-p)
def mainPart (X : ℕ) := (right X-left X)*mainSum X (cutoff X)
def signedLoss (X : ℕ) :=
  ∑ d ∈ ds X, W X d * ((right X-left X)/d.totient - hit X d)

lemma cutoff_cube (X : ℕ) : (cutoff X)^3 = X := by
  rw [cutoff,one_div,show (3:ℝ)= (↑(3:ℕ):ℝ) by norm_num]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)

lemma small_iff (X d : ℕ) : d ≤ ⌊cutoff X⌋₊ ↔ d^3 ≤ X := by
  have h0 : 0 ≤ cutoff X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Nat.le_floor_iff h0,← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) h0 (by decide: (3:ℕ)≠0),
    cutoff_cube]
  norm_cast

lemma cut_lower {X : ℕ} (hx : 128 ≤ X) : 4 ≤ cutoff X := by
  have h := (small_iff X 4).mpr (by norm_num;omega)
  have hv : 0 ≤ cutoff X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact_mod_cast (Nat.le_floor_iff hv).mp h

lemma prime_large {X p d : ℕ} (hx : 128 ≤ X) (hp : p ∈ center X) (hd : d^3 ≤ X) :
    d < p := by
  have h := (mem_Icc.mp (mem_filter.mp hp).1).1
  have h0 : 42 < p := by omega
  by_contra! he
  have h₁ : 3*p < p^3 := by
    have ht : 3 < p^2 := by nlinarith
    exact (Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < p)).trans_eq (by ring)
  have h₂ := Nat.pow_le_pow_left he 3
  omega

lemma swap_event {X p : ℕ} (hx : 128 ≤ X) (hp : p ∈ center X) :
    (X-p).divisors.filter (fun d => d^3 ≤ X) =
    (ds X).filter (fun d => p ≡ X [MOD d]) := by
  have hq : p < X := by have := (mem_Icc.mp (mem_filter.mp hp).1).2;omega
  ext d
  simp only [mem_filter,ds,mem_Icc,small_iff]
  constructor
  · rintro ⟨h,hd⟩
    have hc := (Nat.modEq_iff_dvd' hq.le).mpr (Nat.mem_divisors.mp h).1
    have h₁ : p.Coprime d := (mem_filter.mp hp).2.coprime_iff_not_dvd.mpr
      (fun ht => (prime_large hx hp hd).not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors h) ht))
    have h₂ : X.Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one,← hc.gcd_eq];exact h₁
    exact ⟨⟨⟨Nat.pos_of_mem_divisors h,hd⟩,h₂.symm⟩,hc⟩
  · rintro ⟨⟨⟨_,hd⟩,_⟩,h⟩
    exact ⟨Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hq.le).mp h,by omega⟩,hd⟩

theorem switched {X : ℕ} (hx : 128 ≤ X) :
    total X = ∑ d ∈ ds X, W X d * hit X d := by
  calc
    _ = ∑ p ∈ center X, ∑ d ∈ ds X, if p ≡ X [MOD d] then W X d * Real.log p else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [H,swap_event hx hp, mul_comm, Finset.sum_mul, Finset.sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [hit,Finset.mul_sum,sum_filter]

lemma weight_log {X d : ℕ} (hx : 0 < X) (hd : 0 < d) :
    W X d = mu d * Real.log (cutoff X / d) := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [W,cutoff,Real.log_div (by positivity) hd'.ne',Real.log_rpow hx']
  ring

theorem main_expansion {X : ℕ} (hx : 128 ≤ X) :
    mainPart X = ∑ d ∈ ds X, W X d * ((right X-left X)/d.totient) := by
  unfold mainPart mainSum ds
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [weight_log (by omega) (mem_Icc.mp (mem_filter.mp hd).1).1]
  ring

theorem exact_balance {X : ℕ} (hx : 128 ≤ X) :
    total X = mainPart X - signedLoss X := by
  rw [switched hx,main_expansion hx,signedLoss]
  simp only [mul_sub,sum_sub_distrib]
  ring

lemma budget (all : ∀ {N : ℕ}, 0 < N → Even N → ∀ {x : ℝ}, 4 ≤ x →
    (127/125:ℝ) ≤ mainSum N x) {X : ℕ} (hx : 128 ≤ X) (he : Even X) :
    (X:ℝ)/3 + (2/375)*X ≤ mainPart X := by
  have hv := all (by omega : 0<X) he (cut_lower hx)
  unfold mainPart left right
  have h : (0:ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith only [hv,h,mul_nonneg h (sub_nonneg.mpr hv)]

lemma log_nonnegative {n : ℕ} {z : ℝ} (hz : (n:ℝ) ≤ z) {d : ℕ} (hd : d ∈ Icc 1 n) :
    0 ≤ Real.log (z/d) := by
  have ht : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  exact Real.log_nonneg ((one_le_div ht).mpr
    ((show (d:ℝ) ≤ n by exact_mod_cast (mem_Icc.mp hd).2).trans hz))

lemma log_increase (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz : (n:ℝ) ≤ z) :
    ∑ d ∈ Icc 1 n, Real.log (z/d) ≤
    ∑ d ∈ Icc 1 n, Real.log ((n:ℝ)/d) + (z-n) := by
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  have hz' := hh.trans_le hz
  have he : ∑ d ∈ Icc 1 n, Real.log (z/d) =
      (∑ d ∈ Icc 1 n, Real.log ((n:ℝ)/d)) + ∑ _d ∈ Icc 1 n, Real.log (z/n) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have ht : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [Real.log_div hz'.ne' ht.ne',Real.log_div hh.ne' ht.ne',Real.log_div hz'.ne' hh.ne']
    ring
  rw [he,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply add_le_add le_rfl
  calc
    _ ≤ (n:ℝ)*(z/n-1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hz' hh)) hh.le
    _ = _ := by field_simp

theorem logs_sum {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Icc 1 ⌊z⌋₊, Real.log (z/d)) ≤ z-1 := by
  have h : ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Icc 1 n, Real.log ((n:ℝ)/d)) ≤ n-1 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega),div_self (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0),
        Real.log_one,add_zero]
      have hi := log_increase n hn (↑(n+1:ℕ)) (by push_cast;linarith)
      linarith only [ih,hi]
  have hn : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  linarith only [h _ hn,log_increase _ hn _ (Nat.floor_le (by linarith : 0 ≤ z))]

theorem odds_sum {z : ℝ} (hz : 1 ≤ z) :
    2*(∑ d ∈ (Icc 1 ⌊z⌋₊).filter Odd, Real.log (z/d)) ≤ z-1 + Real.log z := by
  let R := Icc 1 ⌊z⌋₊
  let U := R.filter Odd
  let E := R.filter fun d => ¬Odd d
  let f := fun d : ℕ => Real.log (z/d)
  have hz' : 0 < z := by linarith
  have hn : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have h1 : 1 ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,odd_one⟩
  have hsub : (U.erase 1).image (fun d => d-1) ⊆ E := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hn1,hm⟩ := mem_erase.mp hd
    obtain ⟨ht,hodd⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rintro ⟨k,hk⟩;obtain ⟨m,hm⟩ := hodd;omega
  have hg : (∑ d ∈ U.erase 1, f d) ≤ ∑ d ∈ E, f d := by
    calc
      _ ≤ ∑ d ∈ U.erase 1, f (d-1) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hne,hd⟩ := mem_erase.mp hd
        have hl := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hp : 0 < d-1 := by omega
        unfold f
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left hz'.le (by positivity) (by exact_mod_cast Nat.sub_le d 1))
      _ = ∑ d ∈ (U.erase 1).image (fun d => d-1), f d := by
        symm
        apply sum_image
        intro a ha b hb he
        have h₁ := (mem_Icc.mp (mem_filter.mp (mem_erase.mp ha).2).1).1
        have h₂ := (mem_Icc.mp (mem_filter.mp (mem_erase.mp hb).2).1).1
        dsimp only at he
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ hd _ =>
        log_nonnegative (Nat.floor_le hz'.le) (mem_filter.mp hd).1
  have hpair : (∑ d ∈ U, f d) + (∑ d ∈ E, f d) ≤ z-1 := by
    dsimp only [U,E]
    rw [sum_filter_add_sum_filter_not]
    exact logs_sum hz
  have hh := add_sum_erase U f h1
  have hf : f 1 = Real.log z := by simp [f]
  change 2*(∑ d ∈ U, f d) ≤ _
  linarith only [hg,hpair,hh,hf]

lemma mass_log_cap {z : ℝ} (hz : 10000 ≤ z) : Real.log z ≤ 0.02*z := by
  have hp : 0 < z := by linarith
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hh
  have hu : 100 ≤ Real.sqrt z := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [Real.sq_sqrt hp.le]

theorem weights_bound {X : ℕ} (hx : 128 ≤ X) (he : Even X) (hz : 10000 ≤ cutoff X) :
    (∑ d ∈ ds X, |W X d|) ≤ 0.51*cutoff X := by
  have hh := cut_lower hx
  have h0 : 0 ≤ cutoff X := by linarith
  have hsub : ds X ⊆ (Icc 1 ⌊cutoff X⌋₊).filter Odd := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h₁,Nat.coprime_two_right.mp (h₂.of_dvd_right (even_iff_two_dvd.mp he))⟩
  calc
    _ ≤ ∑ d ∈ ds X, Real.log (cutoff X/d) := by
      apply sum_le_sum
      intro d hd
      have hl := (mem_filter.mp hd).1
      have h := log_nonnegative (Nat.floor_le h0) hl
      rw [weight_log (by omega) (mem_Icc.mp hl).1,abs_mul,abs_of_nonneg h]
      exact (mul_le_mul_of_nonneg_right (mu_le d) h).trans (by rw [one_mul])
    _ ≤ ∑ d ∈ (Icc 1 ⌊cutoff X⌋₊).filter Odd, Real.log (cutoff X/d) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ hd _ => log_nonnegative (Nat.floor_le h0) (mem_filter.mp hd).1
    _ ≤ _ := by linarith only [odds_sum (show 1 ≤ cutoff X by linarith),mass_log_cap hz]

def arith (d a : ℕ) (t : ℝ) := (Icc 1 ⌊t⌋₊).filter (fun p => p ≡ a [MOD d])
def pMass (d a : ℕ) (t : ℝ) :=
  ∑ p ∈ arith d a t, ArithmeticFunction.vonMangoldt p
def theta (d a : ℕ) (t : ℝ) :=
  ∑ p ∈ (arith d a t).filter Nat.Prime, Real.log p

def envelope (d : ℕ) (x : ℝ) :=
  Real.sqrt x * ((Real.log x)^2/(8*Real.pi) +
    Real.log d*Real.log x/(2*Real.pi)+3/4*Real.log x+1/2*Real.log d)

def APInput : Prop :=
  ∀ d a : ℕ, ∀ t : ℝ, 0 < d → Odd d → a.Coprime d → 100 ≤ t →
    |pMass d a t - t/d.totient| ≤ envelope d t

def PowerInput : Prop :=
  ∀ t : ℝ, 2 ≤ t →
  (∑ n ∈ Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
    (∑ n ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log n) ≤
    Real.log 4*Real.sqrt t + 2*t^(1/3:ℝ)*Real.log t

lemma dif_power (S : Finset ℕ) :
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) -
    (∑ n ∈ S.filter Nat.Prime, Real.log n) =
    ∑ n ∈ S.filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
  have ht : (∑ n ∈ S.filter Nat.Prime, Real.log n) =
      ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n :=
    sum_congr rfl fun n hn => (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2).symm
  rw [ht,← sum_filter_add_sum_filter_not S Nat.Prime]
  ring

theorem powers_removed (h : PowerInput) (d a : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ pMass d a t - theta d a t ∧ pMass d a t - theta d a t ≤
      Real.log 4*Real.sqrt t + 2*t^(1/3:ℝ)*Real.log t := by
  rw [pMass, theta, dif_power]
  constructor
  · exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hx := h t ht
  rw [dif_power] at hx
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hx
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma floor_left {X : ℕ} (hx : 1 ≤ X) : ⌊left X⌋₊ = (X-1)/3 := by
  have h : left X = ((↑(X-1:ℕ)):ℝ)/(↑(3:ℕ)) := by
    unfold left;rw [Nat.cast_sub hx];norm_num
  rw [h,Nat.floor_div_natCast,Nat.floor_natCast]

lemma floor_right (X : ℕ) : ⌊right X⌋₊ = 2*X/3 := by
  have h : right X = ((↑(2*X:ℕ)):ℝ)/(↑(3:ℕ)) := by
    unfold right;push_cast;rfl
  rw [h,Nat.floor_div_natCast,Nat.floor_natCast]

theorem theta_center {X : ℕ} (hx : 128 ≤ X) (d : ℕ) :
    hit X d = theta d X (right X) - theta d X (left X) := by
  have hl := floor_left (by omega : 1 ≤ X)
  have hr := floor_right X
  have hu : (arith d X (left X)).filter Nat.Prime ⊆ (arith d X (right X)).filter Nat.Prime := by
    intro p hp
    simp only [arith,mem_filter,mem_Icc,hl,hr] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,by have := hp.1.1.2;omega⟩,hp.1.2⟩,hp.2⟩
  have he : (center X).filter (fun p => p ≡ X [MOD d]) =
      (arith d X (right X)).filter Nat.Prime \ (arith d X (left X)).filter Nat.Prime := by
    ext p
    simp only [center,arith,mem_filter,mem_sdiff,mem_Icc,hl,hr]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,hpr⟩,hm⟩
      refine ⟨⟨⟨⟨by omega,hq⟩,hm⟩,hpr⟩,?_⟩
      intro h;have := h.1.1.2;omega
    · rintro ⟨⟨⟨⟨hp,hq⟩,hm⟩,hpr⟩,hno⟩
      have hh : ¬ p ≤ (X-1)/3 := fun H => hno ⟨⟨⟨hp,H⟩,hm⟩,hpr⟩
      exact ⟨⟨⟨by omega,hq⟩,hpr⟩,hm⟩
  rw [hit,theta,theta,he,eq_sub_iff_add_eq]
  exact sum_sdiff hu

def sixth (x : ℝ) := x ^ (1/6:ℝ)

lemma logTen : (2.30:ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.31 := by
  rw [Real.log_ten_eq]
  constructor
  · linarith only [Real.log_two_gt_d9,Real.log_five_gt_d9]
  · linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]

theorem large_logs {x : ℝ} (hx : 10^30 ≤ x) :
    69 ≤ Real.log x ∧ (Real.log x)^2 ≤ 0.049 * sixth x := by
  let b := (10:ℝ)^30
  have hb : 0 < b := by unfold b;norm_num
  have hp := hb.trans_le hx
  have h1 : 69 ≤ Real.log b ∧ Real.log b ≤ 70 := by
    unfold b
    rw [Real.log_pow]
    norm_num
    constructor <;> linarith only [logTen.1,logTen.2]
  have h2 : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  let t := (Real.log x-Real.log b)/12
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h2) (by norm_num)
  have he : Real.log x = Real.log b + 12*t := by dsimp [t];ring
  have h3 : Real.log x ≤ 70*Real.exp t := by
    linarith only [h1.2,he,ht,Real.add_one_le_exp t]
  have h4 : sixth b = 100000 := by
    unfold sixth
    rw [show b = (100000:ℝ)^6 by unfold b;norm_num,one_div,
      show (6:ℝ) = ↑(6:ℕ) by norm_num]
    exact Real.rpow_natCast_mul (by norm_num) 6 (↑(6:ℕ):ℝ)⁻¹ |>.symm.trans (by norm_num)
  have h5 : 100000*Real.exp (2*t) = sixth x := by
    rw [← h4, sixth,sixth, Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1
    dsimp [t];ring
  refine ⟨h1.1.trans h2,(pow_le_pow_left₀ (by linarith:0 ≤ Real.log x) h3 2).trans ?_⟩
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  linarith only [h5]

theorem normalized_order {X : ℕ} (hx : 10^30 ≤ X) :
    10000 ≤ cutoff X ∧ Real.sqrt X * (Real.log X)^2 * cutoff X ≤ 0.049*(X:ℝ) := by
  have hx' : (10:ℝ)^30 ≤ X := by exact_mod_cast hx
  have h0 : (0:ℝ)<X := by linarith
  have h1 : cutoff X*sixth X = Real.sqrt X := by
    rw [cutoff,sixth,← Real.rpow_add h0,Real.sqrt_eq_rpow]
    norm_num
  have hc : 10000 ≤ cutoff X := by
    have ht : 10000 ≤ ⌊cutoff X⌋₊ := (small_iff _ _).mpr (by omega)
    exact_mod_cast (Nat.le_floor_iff (show 0 ≤ cutoff X by unfold cutoff; positivity)).mp ht
  refine ⟨hc,?_⟩
  calc
    _ = Real.sqrt X * cutoff X * (Real.log X)^2 := by ring
    _ ≤ Real.sqrt X * cutoff X * (0.049*sixth X) :=
      mul_le_mul_of_nonneg_left (large_logs hx').2 (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    _ = 0.049*(Real.sqrt X*(cutoff X*sixth X)) := by ring
    _ = _ := by rw [h1,Real.mul_self_sqrt h0.le]

lemma expFactor {L u v : ℝ} (hl : 69 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ L)
    (hv' : v ≤ L/3) :
    u^2/(8*Real.pi)+v*u/(2*Real.pi)+3/4*u+1/2*v ≤ 0.115*L^2 := by
  have hL : 0 < L := by linarith
  have hm : u^2/(8*Real.pi) ≤ L^2/24 :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu hu' 2)
      (by norm_num) (by linarith only [Real.pi_gt_three])
  have hn : v*u/(2*Real.pi) ≤ (L/3)*L/6 :=
    div_le_div₀ (by positivity) (mul_le_mul hv' hu' hu (by positivity))
      (by norm_num) (by linarith only [Real.pi_gt_three])
  nlinarith only [hm,hn,hu',hv',hl,hL]

lemma envelope_le {d X : ℕ} {x : ℝ} (hX : 10^30 ≤ X) (hd : d ∈ ds X)
    (hl : 100 ≤ x) (hu : x ≤ X) :
    envelope d x ≤ Real.sqrt x*(0.115*(Real.log X)^2) := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hX' : (10:ℝ)^30 ≤ X := by exact_mod_cast hX
  have h0 : (0:ℝ)<X := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hd'' : (d:ℝ) ≤ cutoff X :=
    (Nat.le_floor_iff (show 0 ≤ cutoff X by unfold cutoff;positivity)).mp hd2
  have hh : Real.log (d:ℝ) ≤ Real.log X/3 := by
    have h := Real.log_le_log (by linarith : (0:ℝ)<d) hd''
    rw [cutoff,Real.log_rpow h0] at h
    linarith
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  exact expFactor (large_logs hX').1 (Real.log_nonneg (by linarith))
    (Real.log_le_log (by linarith) hu) hh

lemma powers_le {x X : ℝ} (hX : 10^30 ≤ X) (hl : 100 ≤ x) (hu : x ≤ X) :
    Real.log 4*Real.sqrt x+2*x^(1/3:ℝ)*Real.log x ≤ 0.03*Real.sqrt X*(Real.log X)^2 := by
  have h1 : 1 ≤ x := by linarith
  have hh := (large_logs hX).1
  have hp := Real.log_nonneg h1
  have hs : x^(1/3:ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/3:ℝ) ≤ 1/2)).trans
      (Real.rpow_le_rpow (by linarith) hu (by norm_num))
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have ha : Real.log x ≤ Real.log X := Real.log_le_log (by linarith) hu
  have hb : 2+2*Real.log X ≤ 0.03*(Real.log X)^2 := by nlinarith only [hh]
  calc
    _ ≤ 2*Real.sqrt X + 2*Real.sqrt X*Real.log X := add_le_add
      (mul_le_mul hlog (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) ha hp (by positivity))
    _ = (2 + 2*Real.log X)*Real.sqrt X := by ring
    _ ≤ (0.03*(Real.log X)^2)*Real.sqrt X := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem central_bound (hA : APInput) (hP : PowerInput)
    {X d : ℕ} (hx : 10^30 ≤ X) (he : Even X) (hd : d ∈ ds X) :
    |(right X-left X)/d.totient - hit X d| ≤
      0.20*Real.sqrt X*(Real.log X)^2 := by
  have hx' : (10:ℝ)^30 ≤ X := by exact_mod_cast hx
  have hv : (0:ℝ)<X := by linarith
  have hl : 100 ≤ left X := by unfold left;linarith
  have hr : 100 ≤ right X := by unfold right;linarith
  have hL : left X ≤ X := by unfold left;linarith
  have hR : right X ≤ X := by unfold right;linarith
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  have h₃ : 0 < d := (mem_Icc.mp h₁).1
  have hodd := Nat.coprime_two_right.mp (h₂.of_dvd_right (even_iff_two_dvd.mp he))
  have upper := abs_le.mp ((hA d X _ h₃ hodd h₂.symm hr).trans (envelope_le hx hd hr hR))
  have lower := abs_le.mp ((hA d X _ h₃ hodd h₂.symm hl).trans (envelope_le hx hd hl hL))
  have t₁ := powers_removed hP d X (show 2 ≤ right X by linarith)
  have t₂ := powers_removed hP d X (show 2 ≤ left X by linarith)
  have t₃ := t₁.2.trans (powers_le hx' hr hR)
  have t₄ := t₂.2.trans (powers_le hx' hl hL)
  have hleft : Real.sqrt (left X) ≤ 0.58*Real.sqrt X := by
    rw [Real.sqrt_le_left (by positivity)]
    unfold left
    nlinarith only [hv,Real.sq_sqrt hv.le]
  have hright : Real.sqrt (right X) ≤ 0.82*Real.sqrt X := by
    rw [Real.sqrt_le_left (by positivity)]
    unfold right
    nlinarith only [hv,Real.sq_sqrt hv.le]
  have ha := mul_le_mul_of_nonneg_right hleft (sq_nonneg (Real.log X))
  have hb := mul_le_mul_of_nonneg_right hright (sq_nonneg (Real.log X))
  have hq := mul_nonneg (Real.sqrt_nonneg (X:ℝ)) (sq_nonneg (Real.log X))
  rw [theta_center (by omega),sub_div,abs_le]
  constructor <;> linarith only [upper.1,upper.2,lower.1,lower.2,t₁.1,t₂.1,t₃,t₄,ha,hb,hq]

theorem total_loss (hA : APInput) (hP : PowerInput)
    {X : ℕ} (hx : 10^30 ≤ X) (he : Even X) :
    |signedLoss X| ≤ (0.004998:ℝ)*X := by
  let R := 0.20*Real.sqrt X*(Real.log X)^2
  have hr : 0 ≤ R := by unfold R; positivity
  have hp := normalized_order hx
  have hb := weights_bound (show 128 ≤ X by omega) he hp.1
  calc
    _ ≤ ∑ d ∈ ds X, |W X d * ((right X-left X)/d.totient - hit X d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ ds X, |W X d| * R := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (central_bound hA hP hx he hd) (abs_nonneg _)
    _ = (∑ d ∈ ds X, |W X d|)*R := by rw [Finset.sum_mul]
    _ ≤ 0.51*cutoff X*R := mul_le_mul_of_nonneg_right hb hr
    _ ≤ _ := by unfold R;linarith only [hp.2]

theorem ramp_tail (hA : APInput) (hP : PowerInput)
    (all : ∀ {N : ℕ}, 0 < N → Even N → ∀ {x : ℝ}, 4 ≤ x →
       (127/125:ℝ) ≤ mainSum N x)
    {X : ℕ} (hx : 10^30 ≤ X) (he : Even X) :
    (1/3:ℝ)*X + X/3000 < total X := by
  have h128 : 128 ≤ X := by omega
  have hl := budget all h128 he
  have hu := (abs_le.mp (total_loss hA hP hx he)).2
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [exact_balance h128]
  linarith only [hp,hu,hl]


def Frozen : Prop := (
  by
  classical
  exact ∀ X : ℕ, 128 ≤ X → Even X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    (1 / 3 : ℝ) * X ≤ ∑ p ∈ (Finset.Icc ((X + 2) / 3) (2 * X / 3)).filter Nat.Prime, Real.log p * H (X - p))
def FiniteFloor : Prop := ∀ X : ℕ, 128 ≤ X → X < 10^30 → Even X → (1/3:ℝ)*X ≤ total X

theorem main_lower {X : ℕ} (hx : 128 ≤ X) (he : Even X) :
    (X:ℝ)/3 + (2/375)*X ≤ mainPart X := budget all_scales hx he

theorem tail_from_inputs (hA : APInput) (hP : PowerInput)
    {X : ℕ} (hx : 10^30 ≤ X) (he : Even X) :
    (1/3:ℝ)*X + X/3000 < total X := ramp_tail hA hP all_scales hx he

theorem finite_equiv (hA : APInput) (hP : PowerInput) : Frozen ↔ FiniteFloor := by
  constructor
  · intro h X hx _ he
    exact h X hx he
  · intro h X hx he
    rcases lt_or_ge X (10^30) with ht|ht
    · exact h X hx ht he
    · have ht' := tail_from_inputs hA hP ht he
      exact le_trans (le_add_of_nonneg_right (by positivity)) ht'.le

end
end G018Ramp
#print axioms G018Ramp.exact_balance
#print axioms G018Ramp.main_lower
#print axioms G018Ramp.central_bound
#print axioms G018Ramp.total_loss
#print axioms G018Ramp.finite_equiv
