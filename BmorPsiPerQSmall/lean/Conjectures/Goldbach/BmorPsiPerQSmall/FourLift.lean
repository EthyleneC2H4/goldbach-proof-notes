import Conjectures.Goldbach.BmorPsiPerQSmall.HighBand

/-!
Finite interval for the six remaining odd primes. If q ≤ 26 is odd, the
odd integers in a class modulo q split into two reduced classes modulo 4q.
The discarded even contribution is handled by the powers of two.
For larger primes we leave 28 units of margin in each discrete grid bound.
The estimate on multiples of four comes from Taskc83fcd7a65be97e2bbaf87e7.
The argument for changing parity uses the idea of Task2151d33a3e5e4c787ae85cb5.
Proof assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Combine
noncomputable section
open G018Concat G018AP Finset
variable {q a m n : ℕ}

set_option maxHeartbeats 4000000 in
lemma split_even (n : ℕ) (ha : a < m) :
    mass m a n = mass (2*m) a n + mass (2*m) (a+m) n := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a < 2*m by omega),
    Nat.mod_eq_of_lt (show a+m < 2*m by omega)]
  let r := i % (2*m)
  have hr : r < 2*m := Nat.mod_lt _ (by omega)
  have ht : r % m = i % m := Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)
  by_cases lt : r < m
  · rw [Nat.mod_eq_of_lt lt] at ht
    rw [← ht, ite_eq_right (show i % (2*m) ≠ a+m from (by change r ≠ a+m; omega)),add_zero]
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ r),Nat.mod_eq_of_lt (by omega : r-m < m)] at ht
    rw [ite_eq_right (show i % (2*m) ≠ a from (by change r ≠ a; omega)),zero_add]
    have iff : (i % m = a) ↔ i % (2*m) = a+m := by
      change _ ↔ r = a+m
      omega
    by_cases h : i % m = a
    · rw [ite_eq_left h,ite_eq_left (iff.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt iff.mpr h)]

set_option maxHeartbeats 4000000 in
lemma coprime_residue (h : a.Coprime q) : (a % q).Coprime q :=
  Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mod_modEq a q).gcd_eq.trans h.gcd_eq_one)

set_option maxHeartbeats 4000000 in
lemma odd_lift (ha : a.Coprime q) (ho : Odd q) (hq : 3 ≤ q) :
    ∃ b : ℕ, b < 2*q ∧ b.Coprime (2*q) ∧ b % q = a % q := by
  let c := a % q
  have hc : c < q := Nat.mod_lt _ (by omega)
  let b := if 2 ∣ c then c+q else c
  have hb : b < 2*q ∧ ¬ 2 ∣ b := by
    rw [Nat.odd_iff] at ho
    unfold b
    split <;> omega
  have hm : b % q = a % q := by
    unfold b
    split
    · rw [Nat.add_mod_right,Nat.mod_eq_of_lt hc]
    · rw [Nat.mod_eq_of_lt hc]
  have hcq : b.Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((show b ≡ a [MOD q] from hm).gcd_eq.trans ha.gcd_eq_one)
  exact ⟨b,hb.1,(Nat.prime_two.coprime_iff_not_dvd.mpr hb.2).symm.mul_right hcq,hm⟩

set_option maxHeartbeats 4000000 in
lemma odd_rel (ho : Odd q) : Nat.Coprime 2 q :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at ho;omega)

set_option maxHeartbeats 4000000 in
lemma fourth (h4 : Four) (hq : 3 ≤ q) (hu : q ≤ 26) (ho : Odd q)
    (ha : a.Coprime q) (hn : 100000000000 < n) (ht : n < 1000000000000) :
    |mass q a n - (n:ℝ)/q.totient| ≤ 8*Real.sqrt n+2*Real.log n+28 := by
  obtain ⟨b,hb,hc,hba⟩ := odd_lift ha ho hq
  have hstep : |mass (2*q) b n - mass q a n| ≤ 28 := by
    have hl := loss_even ht.le (odd_rel ho) hc
    rw [← representative q b n,hba,representative] at hl
    exact hl
  have hsum : (b+2*q).Coprime (2*q) := Nat.coprime_iff_gcd_eq_one.mpr
    ((show b+2*q ≡ b [MOD 2*q] from Nat.add_mod_right _ _).gcd_eq.trans hc.gcd_eq_one)
  have ht2 : Nat.totient (2*(2*q)) = 2*q.totient := by
    rw [show 2*(2*q) = 4*q by omega,Nat.totient_mul
      (show Nat.Coprime 4 q from (odd_rel ho).mul_left (odd_rel ho))]
    rw [show Nat.totient 4 = 2 by decide]
  have cell (t : ℕ) (hl : t < 2*(2*q)) (hg : t.Coprime (2*q)) :
      |mass (2*(2*q)) t n - (n:ℝ)/(2*q.totient)| ≤ 4*Real.sqrt n+Real.log n := by
    have htwo := Nat.Coprime.of_dvd_right (dvd_mul_right 2 q) hg
    have hv := h4 (2*(2*q)) t n (by omega) (by omega) (by rw [even_iff_two_dvd];omega)
      (by omega) hl (htwo.mul_right hg) (by norm_num;omega) (by norm_num;omega)
    rw [← ViaSparse,via_eq,ht2,Nat.cast_mul,Nat.cast_ofNat] at hv
    exact hv
  have u := cell b (by omega) hc
  have v := cell (b+2*q) (by omega) hsum
  rw [split_even n hb] at hstep
  have hid : (n:ℝ)/q.totient = n/(2*(q.totient:ℝ)) + n/(2*(q.totient:ℝ)) := by
    rw [mul_comm (2:ℝ),← div_div]
    ring
  rw [abs_le] at hstep u v ⊢
  constructor <;> linarith only [hstep,u,v,hid]

def cost (n : ℕ) : ℝ := (n:ℝ)/(1042*Real.log n)

set_option maxHeartbeats 4000000 in
lemma fits (hn : 100000000000 < n) (ht : n < 1000000000000) :
    8*Real.sqrt n + 2*Real.log n + 56 ≤ cost n := by
  have h : (100000000000 : ℝ) < n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by linarith
  have hℓ : 0 < Real.log n := Real.log_pos (by linarith)
  have h₁ : Real.log n ≤ 28 := by
    have he : (n:ℝ) ≤ 1000000000000 := by exact_mod_cast ht.le
    linarith only [G018Tail65.logX0.2,Real.log_le_log hx he]
  have h₂ : 300000 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have h₃ : 300000 * Real.sqrt n ≤ (n:ℝ) := by
    have e := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg n)
    rw [← sq,Real.sq_sqrt hx.le] at e
    exact e
  rw [cost,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (show 1042 * Real.log n ≤ 1042*28 by linarith)
    (by positivity : (0:ℝ) ≤ 8*Real.sqrt n+2*Real.log n+56)).trans ?_
  linarith only [h₁,h₂,h₃]

def GridCell (q : ℕ) : Prop :=
  ∀ a n : ℕ, a < q → a.Coprime q → 100000000000 < n → n < 1000000000000 →
    |ViaSparse q a n - (n:ℝ)/q.totient| + 28 ≤ cost n

def Six : Prop :=
  ∀ q : ℕ, 26 < q → q ≤ 52 → q.Prime → GridCell q

set_option maxHeartbeats 4000000 in
lemma classify (u29 : GridCell 29) (u31 : GridCell 31) (u37 : GridCell 37)
    (u41 : GridCell 41) (u43 : GridCell 43) (u47 : GridCell 47) : Six := by
  intro q h1 h2 hp
  have tab : ∀ z : Fin 53, 26 < z.val → z.val.Prime →
      z.val=29 ∨ z.val=31 ∨ z.val=37 ∨ z.val=41 ∨ z.val=43 ∨ z.val=47 := by decide +kernel
  have hq : q=29 ∨ q=31 ∨ q=37 ∨ q=41 ∨ q=43 ∨ q=47 := tab ⟨q,by omega⟩ h1 hp
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 4000000 in
lemma odd_short (h4 : Four) (hc : OddComposite) (hs : Six)
    (h₁ : 3 ≤ q) (h₂ : q ≤ 52) (ho : Odd q)
    (ha : a.Coprime q) (hn : 100000000000 < n) (ht : n < 1000000000000) :
    |mass q a n - (n:ℝ)/q.totient| + 28 ≤ cost n := by
  have hv := fits hn ht
  by_cases h : q ≤ 26
  · linarith only [hv,fourth h4 h₁ h ho ha hn ht]
  have hr := Nat.mod_lt a (by omega : 0 < q)
  have hw := coprime_residue ha
  by_cases hp : q.Prime
  · have hq := hs q (by omega) h₂ hp (a % q) n hr hw hn ht
    rwa [via_eq,representative] at hq
  have hq := hc q (a % q) n h₁ h₂ ho hp hr hw (by norm_num;omega) hn ht.le
  rw [← ViaSparse,via_eq,representative] at hq
  linarith only [hv,hq,Real.log_natCast_nonneg n,Real.sqrt_nonneg (n:ℝ)]

set_option maxHeartbeats 4000000 in
lemma interior (h4 : Four) (hc : OddComposite) (hs : Six) (hl : LargeOdd)
    (h₁ : 3 ≤ q) (h₂ : q ≤ 105)
    (ha : a.Coprime q) (hn : 100000000000 < n) (ht : n < 1000000000000) :
    |mass q a n - (n:ℝ)/q.totient| ≤ cost n := by
  have hr := Nat.mod_lt a (by omega : 0 < q)
  have hw := coprime_residue ha
  by_cases ho : Odd q
  · by_cases h : q ≤ 52
    · linarith only [odd_short h4 hc hs h₁ h ho ha hn ht]
    have hv := hl q (a % q) n (by omega) h₂ ho hr hw hn ht
    rw [via_eq,representative] at hv
    exact hv
  have he : Even q := Nat.not_odd_iff_even.mp ho
  by_cases hf : 4 ∣ q
  · have hq := h4 q (a % q) n h₁ h₂ he hf hr hw (by norm_num;omega) ht.le
    rw [← ViaSparse,via_eq,representative] at hq
    linarith only [hq,fits hn ht,Real.log_natCast_nonneg n,Real.sqrt_nonneg (n:ℝ)]
  let m := q/2
  rw [even_iff_two_dvd] at he
  have em : q = 2*m := by unfold m;omega
  have hm : Odd m := by rw [Nat.odd_iff];unfold m;omega
  have hmo := odd_rel hm
  rw [em] at ha ⊢
  have hstep := loss_even ht.le hmo ha
  have hsmall := odd_short h4 hc hs (q:=m) (by omega) (by omega) hm
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) hn ht
  rw [Nat.totient_mul hmo,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact (abs_sub_le _ (mass m a n) _).trans (by linarith only [hstep,hsmall])

set_option maxHeartbeats 4000000 in
theorem strict (hg : G018Tail65.Nonvanishing) (hf : G018Concat.Finite)
    (ht : Ten) (hc : OddComposite) (h4 : Four) (hs : Six)
    (q a : ℕ) (x : ℝ) (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hx : 2*10^9 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x := by
  by_cases h1 : x ≤ 10000000000
  · exact hf q a hl hu ha x (by norm_num at hx;exact hx) h1
  by_cases h2 : 1000000000000 ≤ x
  · exact G018Tail65.from_trillion hg q a x hl hu ha h2
  have hx' := le_of_not_ge h1
  have hn : 10000000000 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num;exact hx')
  have hpos : 0 ≤ x := by linarith
  have hm : ⌊x⌋₊ < 1000000000000 := (Nat.floor_lt hpos).mpr (by norm_num;linarith)
  apply lt_of_le_of_lt (floor_loss q _ x (by omega) hpos)
  by_cases h : ⌊x⌋₊ ≤ 100000000000
  · have hq := ht q (a % q) ⌊x⌋₊ hl hu (Nat.mod_lt a (by omega))
      (coprime_residue ha) hn hm.le h
    rw [← ViaSparse,via_eq,representative] at hq
    apply lt_of_le_of_lt _ (sqrt_budget hx' hn (Nat.floor_le hpos))
    linarith only [hq]
  have hv := interior h4 hc hs upper_band hl hu ha (not_le.mp h) hm
  exact (add_le_add hv le_rfl).trans_lt (dense_budget (le_of_not_ge h2) (not_le.mp h)
    (Nat.floor_le hpos) (Nat.lt_floor_add_one _))

set_option maxHeartbeats 4000000 in
theorem full (hg : G018Tail65.Nonvanishing) (hf : G018Concat.Finite)
    (ht : Ten) (hc : OddComposite) (h4 : Four)
    (u29 : GridCell 29) (u31 : GridCell 31) (u37 : GridCell 37)
    (u41 : GridCell 41) (u43 : GridCell 43) (u47 : GridCell 47) :
  (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x) :=
  fun q a x hq hu ha hx =>
    (strict hg hf ht hc h4 (classify u29 u31 u37 u41 u43 u47) q a x hq hu ha hx).le

end
end G018Combine
