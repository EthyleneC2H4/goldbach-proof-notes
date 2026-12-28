import Conjectures.Goldbach.BmorPsiPerQSmall.InfiniteRange

/- Real interpolation and the four interfaces to verified results.
   OpenAI GPT-6 and Codex. -/
namespace G018Concat
open Finset G018AP
noncomputable section

def ViaSparse (q a n : Nat) :=
  ∑ i ∈ (Finset.range (n+1)).filter (fun i => i % q = a % q), ArithmeticFunction.vonMangoldt i

theorem via_eq (q a n : Nat) : ViaSparse q a n = mass q a n := by
  rw [ViaSparse,sum_filter]
  rfl

-- Four previously verified statements, reproduced here as the input types
-- to the analytic and finite-range linkage.
def Ten : Prop :=
  ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (100000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3

def OddPrime : Prop :=
  (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)

def OddComposite : Prop :=
  (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)

def Four : Prop :=
  (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)

def LargeOdd : Prop :=
  ∀ q a n : Nat, 53 ≤ q → q ≤ 105 → Odd q → a < q → a.Coprime q →
    100000000000 < n → n < 1000000000000 →
    |ViaSparse q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(1042*Real.log n)

def Finite : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → a.Coprime q →
    ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
      |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x
-- Lift from m to 2*m using the observation in the verified cut
-- Task2151d33a3e5e4c787ae85cb5. Here it suffices to count powers of two
-- through exponent 39. There is no assumption on logarithmic asymptotics.
open ArithmeticFunction

set_option maxHeartbeats 4500000 in
theorem loss_even {q a n : Nat} (hn : n ≤ 1000000000000)
    (hq : Nat.Coprime 2 q) (ha : a.Coprime (2*q)) :
    |mass (2*q) a n - mass q a n| ≤ 28 := by
  let f (m : Nat) := (range (n+1)).filter fun i => i % m = a % m
  have hsub : f (2*q) ⊆ f q := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(show i ≡ a [MOD 2*q] from he).of_dvd (dvd_mul_left q 2)⟩
  have he (m : Nat) : mass m a n = ∑ i ∈ f m, vonMangoldt i := by rw [mass];simp [f,sum_filter]
  have ha' : ¬ 2 ∣ a := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 q) ha).symm
  let S := f q \ f (2*q)
  let T := S.filter fun i => vonMangoldt i ≠ 0
  have ht : T ⊆ (Icc 1 39).image (fun i : Nat => 2^i) := by
    intro i hi
    obtain ⟨hs,hne⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    obtain ⟨hr,hm⟩ := mem_filter.mp h1
    have hi₂ : 2 ∣ i := by
      by_contra h
      have hd : i ≡ a [MOD 2] := by unfold Nat.ModEq;omega
      exact h2 (mem_filter.mpr ⟨hr,(Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨hd,hm⟩⟩)
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hne)
    have h2p := Nat.prime_two.dvd_of_dvd_pow hi₂
    have heq : 2 = p := (hp.eq_one_or_self_of_dvd _ h2p).resolve_left (by decide)
    subst p
    have hb : k < 40 := by
      rw [mem_range] at hr
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      exact (Nat.le_of_lt_succ hr).trans_lt (hn.trans_lt (by decide))
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,rfl⟩
  have hpos : 0 ≤ ∑ i ∈ S, vonMangoldt i := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_sub_comm,he,he,← sum_sdiff_eq_sub hsub,abs_of_nonneg hpos]
  have hne : (∑ i ∈ S, vonMangoldt i) = ∑ i ∈ T, vonMangoldt i := by
    rw [show T = S.filter (fun i => vonMangoldt i ≠ 0) from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : vonMangoldt i = 0 <;> simp [h]
  rw [hne]
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)).trans ?_
  calc
    _ = ∑ _i ∈ Icc 1 39, Real.log 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [vonMangoldt_apply_pow (by have hh := (mem_Icc.mp hi).1;omega),
        vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    _ ≤ 28 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      norm_num
      linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 4500000 in
lemma small_odd (hp : OddPrime) (hc : OddComposite)
    {q a n : Nat} (hl : 3 ≤ q) (hu : q ≤ 52) (ho : Odd q)
    (ha : a.Coprime q) (hn : 100000000000 < n) (hn' : n < 1000000000000) :
    |mass q a n - (n:ℝ)/q.totient| ≤ 4*Real.sqrt n := by
  have h : a % q < q := Nat.mod_lt _ (by omega)
  have h' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hh : |ViaSparse q (a % q) n - (n:ℝ)/q.totient| ≤ 4*Real.sqrt n := by
    by_cases hpr : q.Prime
    · exact hp q (a % q) n hl hu ho hpr h h' (by norm_num;omega) hn hn'.le
    · exact hc q (a % q) n hl hu ho hpr h h' (by norm_num;omega) hn hn'.le
  rwa [via_eq,G018AP.representative] at hh

set_option maxHeartbeats 4500000 in
theorem secondary (h0 : Ten) (hp : OddPrime) (hc : OddComposite) (h4 : Four) (ho : LargeOdd)
    {q a n : Nat} (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hn : 10000000000 ≤ n) (hn' : n < 1000000000000) :
    |mass q a n - (n:ℝ)/q.totient| ≤ 4*Real.sqrt n + Real.log n + 28 ∨
    (100000000000 < n ∧ |mass q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(1042*Real.log n)) := by
  have h : a % q < q := Nat.mod_lt _ (by omega)
  have h' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hone : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  by_cases h11 : n ≤ 100000000000
  · have hs := h0 q (a % q) n hl hu h h' hn hn'.le h11
    rw [← ViaSparse,via_eq,G018AP.representative] at hs
    exact Or.inl (by linarith)
  by_cases hodd : Odd q
  · by_cases h52 : q ≤ 52
    · exact Or.inl (by linarith [small_odd hp hc hl h52 hodd ha (not_le.mp h11) hn'])
    · have hm := ho q (a % q) n (by omega) hu hodd h h' (not_le.mp h11) hn'
      rw [via_eq,G018AP.representative] at hm
      exact Or.inr ⟨by omega,hm⟩
  have hev : Even q := by simpa only [Nat.not_odd_iff_even] using hodd
  by_cases hf : 4 ∣ q
  · have hs := h4 q (a % q) n hl hu hev hf h h' (by norm_num;omega) hn'.le
    rw [← ViaSparse,via_eq,G018AP.representative] at hs
    exact Or.inl (by linarith)
  let m := q/2
  have hem : q = 2*m := by rw [even_iff_two_dvd] at hev;unfold m;omega
  have hm : Odd m := by rw [Nat.odd_iff];unfold m;rw [even_iff_two_dvd] at hev;omega
  have hmo : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.odd_iff] at hm;omega)
  rw [hem] at ha ⊢
  have h₁ := loss_even hn'.le hmo ha
  have h₂ := small_odd hp hc (q:=m) (by omega) (by omega) hm
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) (not_le.mp h11) hn'
  rw [Nat.totient_mul hmo,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact Or.inl ((abs_sub_le _ (mass m a n) _).trans (by linarith))

set_option maxHeartbeats 4500000 in
lemma log_cap {x : ℝ} (hx : 10000000000 ≤ x) :
    Real.log x ≤ (23.03/100000)*Real.sqrt x := by
  have hp : 0 < x := by linarith
  have hs : 100000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have h₁ := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 100000 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt hp.le,
    show (100000:ℝ) = 10^5 by norm_num,Real.log_pow,Real.log_ten_eq] at h₁
  norm_num at h₁
  linarith only [h₁,hs,Real.log_two_lt_d9,Real.log_five_lt_d9]

set_option maxHeartbeats 4500000 in
lemma sqrt_budget {n : Nat} {x : ℝ} (hx : 10000000000 ≤ x)
    (hn : 10000000000 ≤ n) (h : (n:ℝ) ≤ x) :
    4*Real.sqrt n + Real.log n + 28 + 1 < 9600/10^7*x/Real.log x := by
  have hp : 0 < x := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 100000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have ht : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 4*Real.sqrt n + Real.log n+28+1 ≤ 4.001*Real.sqrt x := by
    linarith only [hs,Real.sqrt_le_sqrt h,Real.log_le_log hn' h,log_cap hx]
  rw [lt_div_iff₀ ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 ht.le) ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_cap hx) (by positivity))
  linarith only [Real.sq_sqrt hp.le,hp]

set_option maxHeartbeats 4500000 in
lemma dense_budget {n : Nat} {x : ℝ} (hx : x ≤ 1000000000000)
    (hn : 100000000000 < n) (hl : (n:ℝ) ≤ x) (hu : x < (n:ℝ)+1) :
    (n:ℝ)/(1042*Real.log n)+1 < 9600/10^7*x/Real.log x := by
  have hn' : (100000000000:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 1 ≤ Real.log (n:ℝ) := by
    linarith only [Real.log_three_gt_d9,
      Real.log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ) ≤ n)]
  have h0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hcap : Real.log x ≤ 28 := by
    linarith only [G018Tail65.logX0.2,Real.log_le_log (by linarith : 0 < x) hx]
  have hd : Real.log x ≤ 1.0001*Real.log n := by
    have hr := Real.log_le_sub_one_of_pos (show 0 < x/n by exact div_pos (by linarith) hp)
    rw [Real.log_div (by linarith) hp.ne'] at hr
    have he : x/n ≤ (1.0001:ℝ) := (div_le_iff₀ hp).mpr (by linarith only [hu,hn'])
    linarith only [he,hr,ht]
  rw [lt_div_iff₀ h0,add_mul,one_mul]
  have hn0 : 0 < Real.log n := by linarith
  have h' := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ n / (1042*Real.log n) by positivity)
  rw [show (n:ℝ)/(1042*Real.log n)*(1.0001*Real.log n) =
      1.0001/1042*n by field_simp] at h'
  linarith only [h',hcap,hl,hn']

lemma floor_loss (q : Nat) (a x : ℝ) (hq : 0 < q) (hx : 0 ≤ x) :
    |a-x/q.totient| ≤ |a-(⌊x⌋₊:ℝ)/q.totient|+1 := by
  apply (abs_sub_le _ _ _).trans
  apply add_le_add le_rfl
  have h₀ := Nat.totient_pos.mpr hq
  have hm : (1:ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from h₀)
  have he : |(q.totient:ℝ)| = (q.totient:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div,abs_div,he,
    div_le_iff₀ (by linarith : (0:ℝ)<q.totient),one_mul, abs_le]
  constructor <;> linarith only [Nat.floor_le hx,Nat.lt_floor_add_one x,hm]

set_option maxHeartbeats 4500000 in
theorem complete (hg : G018Tail65.Nonvanishing) (hF : Finite)
    (h0 : Ten) (hp : OddPrime) (hc : OddComposite) (h4 : Four) (ho : LargeOdd)
    (q a : ℕ) (x : ℝ) (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hx : 2*10^9 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x := by
  by_cases h1 : x ≤ 10000000000
  · exact hF q a hl hu ha x (by norm_num at hx;exact hx) h1
  by_cases h2 : 1000000000000 ≤ x
  · exact G018Tail65.from_trillion hg q a x hl hu ha h2
  have hx' := le_of_not_ge h1
  have hn : 10000000000 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num;exact hx')
  have hpos : 0 ≤ x := by linarith
  have hm : ⌊x⌋₊ < 1000000000000 := (Nat.floor_lt hpos).mpr (by norm_num;linarith)
  apply lt_of_le_of_lt (floor_loss q _ x (by omega) hpos)
  rcases secondary h0 hp hc h4 ho hl hu ha hn hm with h|⟨e,h⟩
  · exact (add_le_add h le_rfl).trans_lt (sqrt_budget hx' hn (Nat.floor_le hpos))
  · exact (add_le_add h le_rfl).trans_lt (dense_budget (le_of_not_ge h2) e
      (Nat.floor_le hpos) (Nat.lt_floor_add_one _))

end
end G018Concat

namespace G018Concat

theorem assembled (hg : G018Tail65.Nonvanishing) (hF : Finite)
    (h0 : Ten) (hp : OddPrime) (hc : OddComposite) (h4 : Four)
    (ho : LargeOdd) :
    (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x) :=
  fun q a x h3 h105 ha hx => (complete hg hF h0 hp hc h4 ho q a x h3 h105 ha hx).le

end G018Concat
