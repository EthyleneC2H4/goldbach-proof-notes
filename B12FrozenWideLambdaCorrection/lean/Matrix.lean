import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A discrete treatment of the first and second divisor windows.
All estimates in this file are stated for a finite frame.
The two analytic inputs are the character mean square from GRH
and the uniform exponential sum estimate for the Moebius function.
The choice of the windows and arc radii is due to Nightshade Bower
in the B12 roadmap, discussion 15081. The proof uses a mesh in the
second prime variable and two finite summations by parts.
Assisted by OpenAI GPT-6 and Codex.
-/

noncomputable section
namespace G018Arc
open Finset ArithmeticFunction
open scoped Classical
variable {q n a b r t d x y z N L X A Q : ℕ} {u v c h H R : ℝ}

/- A weighted count for a rectangular box of congruences. -/
def hits (q n a : ℕ) (s : Finset ℕ) := s.filter fun j => a*j ≡ n [MOD q]

theorem quotient_card {s : Finset ℕ} {k : ℕ} (_hk : 0 < k) (hs : ∀ j ∈ s, j ≤ L)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD k]) :
    s.card ≤ L/k+1 := by
  rw [← card_range (L/k+1)]
  apply card_le_card_of_injOn (fun i => i/k)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs _ hi)))
  · intro i hi j hj he
    have h : i/k = j/k := he
    have h' : i%k = j%k := hc i hi j hj
    rw [← Nat.div_add_mod i k,h,h',Nat.div_add_mod]

theorem hits_le {s : Finset ℕ} (hq : 0 < q) (hd : 0 < d) (hdq : d ∣ q) (hs : ∀ j ∈ s, j ≤ L)
    (n a : ℕ) :
    d * (hits d n a s).card ≤ (L+d)*q.gcd n := by
  rcases (hits d n a s).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have hax := (mem_filter.mp hx).2
  let g := d.gcd a
  let k := d/g
  have hgd : g ∣ d := Nat.gcd_dvd_left d a
  have hgn : g ∣ n := (hax.dvd_iff hgd).mp
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) x)
  have hdef : g*k = d := Nat.mul_div_cancel' hgd
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left a hd
  have hk : 0 < k := by
    by_contra! hw
    rw [Nat.eq_zero_of_le_zero hw,Nat.mul_zero] at hdef
    omega
  have hdiv : g ∣ q.gcd n := Nat.dvd_gcd (dvd_trans hgd hdq) hgn
  have hg' : g ≤ q.gcd n := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hq) hdiv
  have hcard : (hits d n a s).card ≤ L/k+1 := by
    refine quotient_card hk (fun j hj => hs j (mem_filter.mp hj).1) ?_
    intro i hi j hj
    have hm := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact hm.cancel_left_div_gcd hd
  have hkd : k ≤ d := (Nat.div_le_self _ _)
  calc
    _ ≤ d*(L/k+1) := Nat.mul_le_mul_left d hcard
    _ = (k*(L/k)+k)*g := by rw [← hdef];ring
    _ ≤ (L+d)*q.gcd n :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_div_le L k) hkd) hg'

def allowance (q n t : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if t ≡ n [MOD d] then (d:ℝ) else 0

theorem allowance_nonneg (q n t : ℕ) : 0 ≤ allowance q n t := by
  exact sum_nonneg (fun _ _ => by split <;> positivity)

theorem allowance_sum (hq : 0 < q) {s : Finset ℕ} (hs : ∀ j ∈ s, j ≤ L) (n a : ℕ) :
    ∑ j ∈ s, allowance q n (a*j) ≤ (q.divisors.card:ℝ) * ((L:ℝ)+q)*q.gcd n := by
  rw [mul_assoc]
  unfold allowance
  rw [sum_comm]
  calc
    _ ≤ ∑ _d ∈ q.divisors, ((L:ℝ)+q)*q.gcd n := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdq,_⟩ := Nat.mem_divisors.mp hd
      have hd' := Nat.pos_of_dvd_of_pos hdq hq
      have h := (hits_le hq hd' hdq hs n a).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_of_dvd hq hdq) L))
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
      unfold hits at h
      exact_mod_cast h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/- Freeze a varying argument by grouping it into short intervals. -/
theorem grouped_bound {s t k : Finset ℕ} {M : ℕ → ℕ → ℝ}
    {f : ℕ → ℕ → ℝ} {j : ℕ → ℕ} {U V C : ℝ}
    (hm : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ M a b)
    (hu : ∀ a ∈ s, ∑ b ∈ t, M a b ≤ U)
    (hv : ∀ b ∈ t, ∑ a ∈ s, M a b ≤ V)
    (hV : 0 ≤ V) (hj : ∀ a ∈ s, j a ∈ k)
    (hc : ∀ i ∈ k, ∑ b ∈ t, f i b ^ 2 ≤ C) :
    (∑ a ∈ s, ∑ b ∈ t, M a b * |f (j a) b|)^2 ≤
      ((s.card:ℝ)*U) * (V*((k.card:ℝ)*C)) := by
  have he : (∑ a ∈ s, ∑ b ∈ t, M a b * |f (j a) b|)^2 ≤
      (∑ a ∈ s, ∑ b ∈ t, M a b) *
        ∑ a ∈ s, ∑ b ∈ t, M a b * f (j a) b ^ 2 := by
    simp only [← Finset.sum_product']
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x hx
      exact hm _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
    · intro x hx
      exact mul_nonneg (hm _ (mem_product.mp hx).1 _ (mem_product.mp hx).2) (sq_nonneg _)
    · intro x _
      simp only [mul_pow,sq_abs]
      exact le_of_eq (by ring)
  have hh : (∑ a ∈ s, ∑ b ∈ t, M a b) ≤ (s.card:ℝ)*U := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hu
  have hz : 0 ≤ ∑ a ∈ s, ∑ b ∈ t, M a b :=
    sum_nonneg fun a ha => sum_nonneg (hm a ha)
  refine he.trans (mul_le_mul hh ?_ (sum_nonneg fun a ha =>
    sum_nonneg fun b hb => mul_nonneg (hm a ha b hb) (sq_nonneg _)) (hz.trans hh))
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ t, V * ∑ i ∈ k, f i b ^ 2 := by
      refine sum_le_sum fun b hb => ?_
      calc
        _ ≤ ∑ a ∈ s, M a b * ∑ i ∈ k, f i b ^ 2 := by
          refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hm a ha b hb)
          exact single_le_sum (f:=fun i => f i b ^ 2) (fun _ _ => sq_nonneg _) (hj a ha)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hv b hb) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ hV
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hc

theorem block_floor {s t : Finset ℕ} {D K : ℕ}
    {M f : ℕ → ℕ → ℝ} {Y : ℕ → ℕ} {U V B C : ℝ}
    (hD : 0 < D) (hk : ∀ a ∈ s, Y a ≤ X) (hk' : X/D ≤ K)
    (hm : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ M a b)
    (hu : ∀ a ∈ s, ∑ b ∈ t, M a b ≤ U)
    (hv : ∀ b ∈ t, ∑ a ∈ s, M a b ≤ V)
    (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hb : ∀ m ≤ X, ∀ u ≤ m, m < u+D → ∀ b ∈ t, |f m b| ≤ |f u b| + B)
    (hc : ∀ m ≤ X, ∑ b ∈ t, f m b ^ 2 ≤ C)
    (hr : 0 ≤ R) (hsize : ((s.card:ℝ)*U) * (V*((K+1:ℕ)*C)) ≤ R^2) :
    ∑ a ∈ s, ∑ b ∈ t, M a b * |f (Y a) b| ≤ R + (s.card:ℝ)*U*B := by
  let j (a : ℕ) := Y a / D
  have hj : ∀ a ∈ s, j a ∈ range (X/D+1) :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hk a ha)))
  have hg : (∑ a ∈ s, ∑ b ∈ t, M a b * |f (j a*D) b|) ≤ R := by
    have hw := grouped_bound (f:=fun i => f (i*D)) hm hu hv hV hj (C:=C) (by
      intro i hi
      exact hc _ ((Nat.le_div_iff_mul_le hD).mp (Nat.le_of_lt_succ (mem_range.mp hi))))
    have hm₀ : 0 ≤ (s.card:ℝ)*U := by
      have h₁ := sum_le_sum hu
      rw [sum_const,nsmul_eq_mul] at h₁
      exact le_trans (sum_nonneg fun a ha => sum_nonneg (hm a ha)) h₁
    have hC : 0 ≤ C := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hc 0 (by omega))
    rw [card_range] at hw
    apply le_of_sq_le_sq _ hr
    refine hw.trans (le_trans ?_ hsize)
    gcongr
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, M a b * (|f (j a * D) b| + B) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb' => mul_le_mul_of_nonneg_left
        (hb _ (hk a ha) _ (Nat.div_mul_le_self _ _) ?_ b hb') (hm a ha b hb')
      have hv' := Nat.div_add_mod (Y a) D
      rw [Nat.mul_comm] at hv'
      have hl := Nat.mod_lt (Y a) hD
      omega
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      refine add_le_add hg (mul_le_mul_of_nonneg_right ?_ hB)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hu
/- The definition at each cutoff is the original one, including both endpoints. -/
def E (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def A1 (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def Q2 (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def wide (n : ℕ) := 256 * Q2 n * (Nat.log 2 (n + 2)) ^ 2
def width (n q : ℕ) := (wide n : ℝ) / ((q:ℝ)*n)
def region (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q2 n ∧ a ≤ q ∧
  Nat.Coprime a q ∧ |t - (a:ℝ) / (q:ℝ)| ≤ width n q}
def poly (n : ℕ) (v : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range (n+1), (v k : ℂ) * E ((k:ℝ)*t)
def mob (d : ℕ) : ℝ := ((moebius d:ℤ):ℝ)
def w (n a : ℕ) := ∑ d ∈ a.divisors.filter (fun d => U n < d), mob d
def raw (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m/a), w n a * v (m/a)
def P (n lo hi : ℕ) := poly n (raw n lo hi vonMangoldt)
def left (n : ℕ) := P n (U n) (A1 n)
def right (n : ℕ) := P n (A1 n) (Q2 n)
def units (q : ℕ) := (range q).filter fun r => r.Coprime q
def phase (q r k : ℕ) := E ((k:ℝ)*((r:ℝ)/q))
def ram (q k : ℕ) := ∑ r ∈ units q, phase q r k
def dot (q r n : ℕ) := E (-(n:ℝ)*((r:ℝ)/q))
def kernel (q n m : ℕ) := ∑ r ∈ units q, phase q r m * dot q r n
def unitScale (q b : ℕ) : ℝ := if b.Coprime q then (q.totient:ℝ)⁻¹ else 0
def psi (q X b : ℕ) := ∑ i ∈ (range (X+1)).filter (fun i => i%q = b), vonMangoldt i
def gap (q X b : ℕ) := psi q X b - (X:ℝ) * unitScale q b
def mainC (n q : ℕ) : ℂ :=
  (q.totient:ℂ)⁻¹ * ∑ a ∈ Ioc (U n) (A1 n), ((w n a:ℂ) / a) * ram q a
def harmonic (n : ℕ) := ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹

structure Frame (n : ℕ) (R : ℝ) : Prop where
  big : 256 ≤ R
  size : (n:ℝ) = R^19200
  np : 2 ≤ n
  cut : (U n:ℝ) ≤ R^1200
  cutlow : R^1196 ≤ (U n:ℝ)
  a : (A1 n:ℝ) ≤ R^4800
  Q : (Q2 n:ℝ) ≤ R^6400
  Qn : Q2 n ≤ n
  aq : A1 n ≤ Q2 n
  up : 0 < U n
  arms : (wide n:ℝ) ≤ R^6404
  separated : 2 * wide n * Q2 n < n
  two : 1 ≤ Q2 n
  divs : ∀ k ≤ n, (k.divisors.card:ℝ) ≤ R
  tot : ∀ q ≤ n, 0 < q → (q:ℝ) ≤ R * q.totient
  harm : harmonic n ≤ R
  log : ∀ m ≤ n, vonMangoldt m ≤ R
  gap_sq : ∀ q ≤ Q2 n, 0 < q → ∀ X ≤ n, ∑ b ∈ range q, gap q X b ^ 2 ≤ R^12 * X
  mobius : ∀ y : ℕ, U n ≤ y → y ≤ n → ∀ α : ℝ,
    ‖∑ d ∈ Icc 1 y, (mob d:ℂ) * E ((d:ℝ)*α)‖ * R^296 ≤ (y:ℝ)

lemma Frame.pos (hc : Frame n R) : 0 < R := by linarith only [hc.big]
lemma Frame.one (hc : Frame n R) : 1 ≤ R := by linarith only [hc.big]

lemma rising (hr : 1 ≤ R) {a b : ℕ} (ha : a ≤ b) : R^a ≤ R^b :=
  pow_le_pow_right₀ hr ha

lemma widen (hc : Frame n R) {j : ℕ} (h : u ≤ R^j) (k : ℕ) (hk : j ≤ k) :
    u ≤ R^k := h.trans (rising hc.one hk)

lemma product_le {i j : ℕ} (hu : u ≤ R^i) (hv : v ≤ R^j) (hu' : 0 ≤ u) (hv' : 0 ≤ v) :
    u*v ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul hu hv hv' (hu'.trans hu)

lemma pair_le (hc : Frame n R) {i : ℕ} (hu : u ≤ R^i) (hv : v ≤ R^i) :
    u+v ≤ R^(i+1) := by
  have hr := hc.pos
  rw [pow_succ]
  have h₂ : 2 ≤ R := by linarith only [hc.big]
  exact (add_le_add hu hv).trans (by rw [← mul_two];exact mul_le_mul_of_nonneg_left h₂ (by positivity))

lemma quad (_hc : Frame n R) {i : ℕ} (h : u ≤ R^i) (hu : 0 ≤ u) :
    u^2 ≤ R^(2*i) := by
  rw [two_mul, sq]
  exact product_le h h hu hu

lemma short_card {D : ℕ} (hq : 0 < q) (_h : x ≤ y) (hl : y < x+D) (b : ℕ) :
    q * ((Ioc x y).filter fun i => i%q=b).card ≤ D+q := by
  let s := (Ioc x y).filter fun i => i%q=b
  have hx : ∀ i ∈ s, x < i ∧ i ≤ y := fun _ hi => mem_Ioc.mp (mem_filter.mp hi).1
  have hinj : Set.InjOn (fun i => i-x) (s : Set ℕ) := by
    intro i hi j hj he
    have hi' := hx i hi
    have hj' := hx j hj
    change i-x=j-x at he
    omega
  have hc : s.card ≤ D/q+1 := by
    rw [← card_image_of_injOn hinj]
    apply quotient_card hq
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hm := hx j hj
      omega
    · intro i hi j hj
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      exact Nat.ModEq.sub (hx m hm).1.le (hx v hv).1.le
        ((mem_filter.mp hm).2.trans (mem_filter.mp hv).2.symm : m ≡ v [MOD q]) (Nat.ModEq.refl x)
  refine (Nat.mul_le_mul_left q hc).trans ?_
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) q

theorem psi_diff (h : x ≤ y) (q b : ℕ) :
    psi q y b - psi q x b = ∑ j ∈ (Ioc x y).filter (fun i => i%q=b), vonMangoldt j := by
  have he : Ico (x+1) (y+1) = Ioc x y := by ext; simp
  rw [psi,psi,sum_filter,sum_filter,sum_filter,← he,sum_Ico_eq_sub _ (by omega)]

theorem psi_nonneg (q a b : ℕ) : 0 ≤ psi q a b :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

lemma unit_cost (hc : Frame n R) (hqn : q ≤ n) (hq : 0 < q) (b : ℕ) :
    0 ≤ unitScale q b ∧ (q:ℝ)*unitScale q b ≤ R := by
  have hq' := Nat.totient_pos.mpr hq
  have hp := hc.pos
  unfold unitScale
  split
  · refine ⟨by positivity,?_⟩
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hc.tot q hqn hq
  · rw [mul_zero]; exact ⟨le_rfl,hp.le⟩

lemma gap_move (hc : Frame n R) (hqn : q ≤ n) (hq : 0 < q) {D : ℕ} (h : x ≤ y)
    (hy : y ≤ n) (hl : y < x+D) (b : ℕ) :
    |gap q y b| ≤ |gap q x b| + (((D:ℝ)+q)*R)/(q:ℝ) := by
  have hr := hc.pos
  have hs : (q:ℝ)*(psi q y b-psi q x b) ≤ ((D:ℝ)+q)*R := by
    rw [psi_diff h]
    calc
      _ ≤ (q:ℝ) * ∑ _i ∈ (Ioc x y).filter (fun i => i%q=b), R := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
        intro i hi
        exact hc.log _ ((mem_Ioc.mp (mem_filter.mp hi).1).2.trans hy)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast short_card hq h hl b) hr.le
  have hp : 0 ≤ psi q y b - psi q x b := by
    rw [psi_diff h]
    exact sum_nonneg fun _ _ => vonMangoldt_nonneg
  have ht := unit_cost hc hqn hq b
  have hm : 0 ≤ ((y:ℝ)-x)*unitScale q b :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) ht.1
  have ht' : (q:ℝ)*(((y:ℝ)-x)*unitScale q b) ≤ ((D:ℝ)+q)*R := by
    rw [mul_left_comm]
    exact mul_le_mul (by
      have : (y:ℝ) ≤ (x:ℝ)+D := by exact_mod_cast hl.le
      linarith [Nat.cast_nonneg (α:=ℝ) q]) ht.2
      (mul_nonneg (Nat.cast_nonneg _) ht.1) (by positivity)
  have hv : |gap q y b-gap q x b| ≤ (((D:ℝ)+q)*R)/(q:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    have hg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hm
    have hp' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hp
    rw [← abs_mul,abs_le,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    unfold gap
    constructor <;> linarith
  linarith only [hv,abs_sub_abs_le_abs_sub (gap q y b) (gap q x b)]

lemma Fpos (hc : Frame n R) : 1 ≤ (n:ℝ) :=
  Nat.one_le_cast.mpr (le_trans (by decide) hc.np)

lemma plus_pow (hc : Frame n R) {i : ℕ} (hi : u ≤ R^i) : u+1 ≤ R^(i+1) :=
  pair_le hc hi (one_le_pow₀ hc.one)

def mesh (R : ℝ) := ⌈R^12000⌉₊

lemma mesh_pos (hc : Frame n R) : 0 < mesh R := by
  have := hc.pos
  exact Nat.ceil_pos.mpr (by positivity)

lemma ceil_upper (a : ℝ) (ha : 0 ≤ a) : (⌈a⌉₊:ℝ) ≤ a+1 :=
  (Nat.ceil_lt_add_one ha).le

lemma mesh_upper (hc : Frame n R) : (mesh R:ℝ) ≤ R^12001 := by
  have hr := hc.pos
  apply le_trans _ (plus_pow (u:=R^12000) (i:=12000) hc le_rfl)
  unfold mesh
  exact ceil_upper _ (pow_nonneg hr.le 12000)

lemma mesh_count (hc : Frame n R) (hX : (X:ℝ) ≤ R^14400) :
    ((X / mesh R + 1:ℕ):ℝ) ≤ R^2401 := by
  have hr := hc.pos
  have he : ((X / mesh R:ℕ):ℝ)*(mesh R:ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self _ _
  have he' : ((X / mesh R:ℕ):ℝ)*R^12000 ≤ R^2400*R^12000 := by
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil (R^12000)) (Nat.cast_nonneg _)).trans
      (he.trans hX)
  rw [Nat.cast_add,Nat.cast_one]
  exact plus_pow hc (le_of_mul_le_mul_right he' (by positivity))

lemma long_upper (hc : Frame n R) :
    ((n/(A1 n+1):ℕ):ℝ) ≤ R^14400 := by
  have hr := hc.pos
  have ha : R^4800 ≤ ((A1 n+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    have hh : (n:ℝ)^(1/4:ℝ) = R^4800 := by
      rw [hc.size,← Real.rpow_natCast_mul hr.le]
      norm_num
    rw [← hh]
    exact (Nat.lt_floor_add_one _).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^4800)
  rw [← pow_add]
  have hs : ((n/(A1 n+1):ℕ):ℝ)*((A1 n+1:ℕ):ℝ) ≤ (n:ℝ) :=
    by exact_mod_cast Nat.div_mul_le_self _ _
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (hs.trans hc.size.le)

lemma rows_range (n : ℕ) : (Ioc (A1 n) (Q2 n)).card ≤ Q2 n := by
  rw [Nat.card_Ioc]; omega

lemma sq_simple (hc : Frame n R) (hq : q ≤ Q2 n) (hq' : 0 < q)
    (hX : X ≤ n) (hX' : (X:ℝ) ≤ R^14400) {m : ℕ} (hm : m ≤ X) :
    ∑ b ∈ range q, gap q m b ^ 2 ≤ R^14412 := by
  have hr := hc.pos
  exact (hc.gap_sq q hq hq' m (hm.trans hX)).trans
    (product_le (i:=12) (j:=14400) le_rfl ((Nat.cast_le.mpr hm).trans hX') (by positivity) (by positivity))

lemma coarse_room (hc : Frame n R) (hq : q ≤ Q2 n) :
    ((mesh R:ℝ) + q) * R ≤ R^12003 := by
  have hh : (q:ℝ) ≤ R^12001 := widen hc ((Nat.cast_le.mpr hq).trans hc.Q) _ (by decide)
  rw [show R^12003 = R^12002*R from pow_succ _ _]
  exact mul_le_mul_of_nonneg_right (pair_le hc (mesh_upper hc) hh) hc.pos.le

lemma allowance_row (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n) (a : ℕ) :
    ∑ b ∈ range q, allowance q n (a*b) ≤ R^2 * q * q.gcd n := by
  have hr := hc.pos
  have hh := allowance_sum hq (s:=range q) (L:=q)
    (fun i hi => (mem_range.mp hi).le) n a
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hd := hc.divs q (hq'.trans hc.Qn)
  rw [← two_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq]
  exact mul_le_mul hd (by linarith only [hc.big]) (by norm_num) hr.le

lemma allowance_column (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n) (b : ℕ) :
    ∑ a ∈ Ioc (A1 n) (Q2 n), allowance q n (a*b) ≤ R^6402 * q.gcd n := by
  have hr := hc.pos
  have hh := allowance_sum hq (s:=Ioc (A1 n) (Q2 n)) (L:=Q2 n)
    (fun i hi => (mem_Ioc.mp hi).2) n b
  simp_rw [Nat.mul_comm b] at hh
  have hd := hc.divs q (hq'.trans hc.Qn)
  have ha : (Q2 n:ℝ)+q ≤ R^6401 := pair_le hc hc.Q ((Nat.cast_le.mpr hq').trans hc.Q)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [show R^6402 = R*R^6401 from pow_succ' _ _]
  exact mul_le_mul hd ha (by positivity) hr.le

lemma group_price {S : ℝ} (hc : Frame n R) (_hS : 0 ≤ S) (hS' : S ≤ R^6400)
    (hq : q ≤ Q2 n) (hX : (X:ℝ) ≤ R^14400) :
    S * (R^2 * q * q.gcd n) *
      (R^6402 * q.gcd n * (((X/mesh R + 1 : ℕ):ℝ)*R^14412))
      ≤ (R^18009 * q.gcd n)^2 := by
  have hr := hc.pos
  have hqR := (Nat.cast_le.mpr hq).trans hc.Q
  have hm := mesh_count hc hX
  calc
    _ ≤ R^6400 * (R^2 * R^6400 * q.gcd n) *
      (R^6402 * q.gcd n * (R^2401*R^14412)) := by gcongr
    _ = R^36017 * (q.gcd n:ℝ)^2 := by ring
    _ ≤ R^36018 * (q.gcd n:ℝ)^2 := mul_le_mul_of_nonneg_right (rising hc.one (by decide)) (sq_nonneg _)
    _ = _ := by ring

lemma short_price {S : ℝ} (hc : Frame n R) (_hS : 0 ≤ S) (hS' : S ≤ R^6400)
    (hq : 0 < q) (hq' : q ≤ Q2 n) :
    S*(R^2 * q * q.gcd n) * (((mesh R:ℝ)+q)*R/q) ≤ R^18405*q.gcd n := by
  have hr := hc.pos
  calc
    _ = S*R^2*(((mesh R:ℝ)+q)*R)*q.gcd n := by field_simp
    _ ≤ R^6400*R^2*R^12003*q.gcd n := by
      have hb := coarse_room hc hq'
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem matrix_bound (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n) (ht : t ≤ n) :
    (∑ a ∈ Ioc (A1 n) (Q2 n), ∑ b ∈ range q, allowance q n (a*b) * |gap q (t/a) b|)
      ≤ R^18406 * q.gcd n := by
  let X := n/(A1 n+1)
  let s := Ioc (A1 n) (Q2 n)
  have hr := hc.pos
  have h1 := hc.one
  have hX : X ≤ n := Nat.div_le_self n _
  have hX' : (X:ℝ) ≤ R^14400 := long_upper hc
  have hs : (s.card:ℝ) ≤ R^6400 := (Nat.cast_le.mpr (rows_range n)).trans hc.Q
  have hY : ∀ a ∈ s, t/a ≤ X := by
    intro a ha
    have ha' := (mem_Ioc.mp ha).1
    exact (Nat.div_le_div_right ht).trans (Nat.div_le_div_left ha' (by omega))
  have he := block_floor (s:=s) (t:=range q) (K:=X/mesh R)
    (M:=fun a b => allowance q n (a*b)) (f:=gap q) (Y:=fun a => t/a)
    (B:=((mesh R:ℝ)+q)*R/q) (mesh_pos hc) hY le_rfl
    (fun _ _ _ _ => allowance_nonneg _ _ _)
    (fun a _ => allowance_row hc hq hq' a)
    (fun b _ => allowance_column hc hq hq' b)
    (by positivity) (by positivity)
    (fun _ hm _ hx hu _ _ => gap_move hc (hq'.trans hc.Qn) hq hx (hm.trans hX) hu _)
    (fun _ hm => sq_simple hc hq' hq hX hX' hm)
    (R:=R^18009*q.gcd n) (by positivity) (group_price hc (Nat.cast_nonneg _) hs hq' hX')
  refine he.trans ((add_le_add le_rfl (short_price hc (Nat.cast_nonneg _) hs hq hq')).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (pair_le hc (rising h1 (by decide : 18009 ≤ 18405)) le_rfl)
    (Nat.cast_nonneg _)

/- Exact multiplicative reindexing of both short windows. -/
theorem split_sum (n lo hi t : ℕ) (v : ℕ → ℝ) (g : ℕ → ℂ) :
    ∑ m ∈ range (t+1), (raw n lo hi v m : ℂ)*g m =
    ∑ a ∈ Ioc lo hi, (w n a:ℂ)*∑ b ∈ Ioc (U n) (t/a), (v b:ℂ)*g (a*b) := by
  unfold raw
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,a⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors,mem_range,mem_Ioc] at *
    exact ⟨⟨h.2.2.1,h.2.2.2.1⟩, h.2.2.2.2, Nat.div_le_div_right (Nat.le_of_lt_succ h.1)⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors,mem_range,mem_Ioc] at *
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have ht := (Nat.le_div_iff_mul_le ha).mp h.2.2
    rw [Nat.mul_comm] at ht
    exact ⟨by omega,⟨dvd_mul_right _ _,(Nat.mul_pos ha hb).ne'⟩,h.1.1,h.1.2,
      (by rw [Nat.mul_div_cancel_left _ ha];exact h.2.1)⟩
  · rintro ⟨m,a⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1.1]
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_Ioc] at h
    have ha : 0 < a := by omega
    simp [Nat.mul_div_cancel_left _ ha]
  · rintro ⟨m,a⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors] at h
    simp only [Nat.mul_div_cancel' h.2.1.1,mul_assoc]

lemma E_add (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma E_zero : E 0 = 1 := by simp [E]
lemma E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma E_nat (k : ℕ) : E k = 1 := by
  unfold E
  rw [← Complex.exp_nat_mul_two_pi_mul_I k]
  push_cast
  congr 1
  ring

lemma E_conj (x : ℝ) : star (E x) = E (-x) := by
  open scoped ComplexConjugate in
    change conj (E x) = _
  unfold E
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma phase_mod (hq : 0 < q) (a b : ℕ) :
    phase q a b = E (((a*b)%q:ℕ) / (q:ℝ)) := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  have he : (b:ℝ)*((a:ℝ)/q) = (((a*b)%q:ℕ):ℝ)/q + ((a*b/q:ℕ):ℝ) := by
    field_simp
    have hv : (((a*b)%q:ℕ):ℝ) + q * (((a*b)/q:ℕ):ℝ) = (a:ℝ)*b := by
      exact_mod_cast Nat.mod_add_div (a*b) q
    linarith
  rw [phase,he,E_add,E_nat,mul_one]

lemma phase_congr (hq : 0 < q) {a b c d : ℕ} (h : a*b ≡ c*d [MOD q]) :
    phase q a b = phase q c d := by
  rw [phase_mod hq,phase_mod hq, show (a*b)%q=(c*d)%q from h]

lemma phase_reduce (hq : 0 < q) (a b : ℕ) : phase q a (b%q) = phase q a b :=
  phase_congr hq ((Nat.mod_modEq _ _).mul_left _)

lemma units_mul (hq : 0 < q) (ha : a.Coprime q) (f : ℕ → ℂ) :
    ∑ r ∈ units q, f ((a*r)%q) = ∑ r ∈ units q, f r := by
  let g (b : ℕ) := (a*b)%q
  have hi : Set.InjOn g (units q : Set ℕ) := by
    intro i hui j huj he
    have he' := Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one
      (show a*i ≡ a*j [MOD q] from he)
    exact he'.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hui).1)
      (mem_range.mp (mem_filter.mp huj).1)
  have hm : (units q).image g = units q := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro i hii
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hii
    have hv := ha.mul_left (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mod_modEq _ _).gcd_eq.trans hv.gcd_eq_one)⟩
  exact (sum_image (f:=f) hi).symm.trans (congrArg (fun s => ∑ i ∈ s, f i) hm)

lemma unit_count (q : ℕ) : (units q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply congrArg Finset.card
  ext i
  simp only [units,mem_filter]
  exact and_congr_right fun _ => Nat.coprime_comm

lemma sum_unit_phase (hq : 0 < q) (hr : r ∈ units q) (a : ℕ) :
    ∑ b ∈ units q, phase q r (a*b) = ram q a := by
  rw [ram,← units_mul hq (mem_filter.mp hr).2 (fun j => phase q j a)]
  refine sum_congr rfl fun b _ => phase_congr hq ?_
  exact (show r*(a*b) = (r*b)*a by ring) ▸ ((Nat.mod_modEq (r*b) q).symm.mul_right a)

def RamBound : Prop := ∀ q : ℕ, 0 < q → ∀ k : ℕ, ‖ram q k‖ ≤ (q.gcd k:ℝ)

lemma phase_dot (hq : 0 < q) (n r m : ℕ) :
    phase q r m * dot q r n = phase q r (m+(q-1)*n) := by
  have hv : (q:ℝ) ≠ 0 := by positivity
  have he : ((m+(q-1)*n:ℕ):ℝ) * ((r:ℝ)/q) =
      ((m:ℝ)*((r:ℝ)/q) + -(n:ℝ)*((r:ℝ)/q)) + ((n*r:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq,Nat.cast_one,Nat.cast_mul]
    field_simp
    ring
  rw [phase,phase,dot,← E_add,he,E_add _ (((n*r:ℕ):ℝ)),E_nat,mul_one]

lemma ram_kernel (hq : 0 < q) (n m : ℕ) :
    kernel q n m = ram q (m+(q-1)*n) := by
  simp only [kernel,ram,phase_dot hq]

lemma dot_sum (q n : ℕ) : ∑ r ∈ units q, dot q r n = star (ram q n) := by
  simp only [ram,star_sum,phase,E_conj,dot,neg_mul]

lemma dot_bound (hr : RamBound) (hq : 0 < q) (n : ℕ) :
    ‖∑ r ∈ units q, dot q r n‖ ≤ (q.gcd n:ℝ) := by
  rw [dot_sum,norm_star]
  exact hr q hq n

lemma kernel_bound (hr : RamBound) (hq : 0 < q) (n m : ℕ) :
    ‖kernel q n m‖ ≤ allowance q n m := by
  let d := q.gcd (m+(q-1)*n)
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hdm : d ∣ m+(q-1)*n := Nat.gcd_dvd_right _ _
  have hv : m ≡ n [MOD d] := by
    apply Nat.ModEq.add_right_cancel' ((q-1)*n)
    rw [show n+(q-1)*n = q*n by rw [Nat.sub_mul,Nat.one_mul]; have := Nat.mul_le_mul_right n hq; omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hdm).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdq n)).symm
  rw [ram_kernel hq]
  refine (hr _ hq _).trans ?_
  unfold allowance
  have he := single_le_sum (f:=fun i : ℕ => if m ≡ n [MOD i] then (i:ℝ) else 0)
    (s:=q.divisors) (fun i hi => by split <;> positivity)
    (Nat.mem_divisors.mpr ⟨hdq,hq.ne'⟩)
  rwa [ite_eq_left hv] at he

lemma phase_sum (_hq : 0 < q) (r a : ℕ) :
    (∑ b ∈ range q, (unitScale q b:ℂ) * phase q r (a*b)) =
    (q.totient:ℂ)⁻¹ * ∑ b ∈ units q, phase q r (a*b) := by
  rw [units,mul_sum,sum_filter]
  apply sum_congr rfl
  intro b _
  unfold unitScale
  split <;> simp

lemma kernel_mean (hq : 0 < q) (a n : ℕ) :
    ∑ b ∈ range q, (unitScale q b:ℂ) * kernel q n (a*b) =
    (q.totient:ℂ)⁻¹ * ram q a * ∑ r ∈ units q, dot q r n := by
  unfold kernel
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  simp only [← mul_assoc,← sum_mul]
  rw [phase_sum hq, sum_unit_phase hq hr]

def smallCut (n y : ℕ) := min (U n) y
def twisted (_q y : ℕ) (g : ℕ → ℂ) :=
  ∑ k ∈ range (y+1), (vonMangoldt k:ℂ) * g k
def slot (n a t : ℕ) (f : ℕ → ℂ) :=
  ∑ b ∈ Ioc (U n) (t/a), (vonMangoldt b:ℂ)*f (a*b)

lemma twist_eq (hq : 0 < q) (y : ℕ) (g : ℕ → ℂ)
    (hg : ∀ i, g (i%q) = g i) :
    twisted q y g = ∑ b ∈ range q, (psi q y b:ℂ)*g b := by
  unfold twisted
  have hm : ∀ i ∈ range (y+1), i%q ∈ range q :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  rw [← sum_fiberwise_of_maps_to (g:=fun i => i % q) hm]
  refine sum_congr rfl fun b hb => ?_
  rw [psi,Complex.ofReal_sum,Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [← (mem_filter.mp hi).2,hg]

lemma slot_eq (hq : 0 < q) (a n t : ℕ) (g : ℕ → ℂ)
    (hg : ∀ i, g (a*(i%q)) = g (a*i)) :
    slot n a t g = ∑ b ∈ range q,
      ((psi q (t/a) b:ℂ) - (psi q (smallCut n (t/a)) b:ℂ)) * g (a*b) := by
  have hl : smallCut n (t/a) ≤ t/a := min_le_right _ _
  have hI : Ico (smallCut n (t/a)+1) (t/a+1) = Ioc (U n) (t/a) := by
    ext i
    rw [mem_Ico,mem_Ioc,smallCut]
    omega
  have hv : slot n a t g =
      twisted q (t/a) (fun b => g (a*b)) -
        twisted q (smallCut n (t/a)) (fun b => g (a*b)) := by
    rw [twisted,twisted,← sum_Ico_eq_sub _ (Nat.succ_le_succ hl),hI]
    rfl
  rw [hv,twist_eq hq _ _ hg,twist_eq hq _ _ hg,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)

lemma slot_kernel (hq : 0 < q) (n t a : ℕ) :
    slot n a t (kernel q n) =
     ((t/a:ℕ):ℂ) * ((q.totient:ℂ)⁻¹ * ram q a * ∑ r ∈ units q, dot q r n) +
      ∑ b ∈ range q, ((gap q (t/a) b:ℂ) - (psi q (smallCut n (t/a)) b:ℂ)) * kernel q n (a*b) := by
  rw [slot_eq hq,← kernel_mean hq,Finset.mul_sum,← sum_add_distrib]
  · refine sum_congr rfl fun b _ => ?_
    rw [gap]
    push_cast
    ring
  · intro i
    unfold kernel
    exact sum_congr rfl fun r _ => congrArg (fun z => z * dot q r n)
      (phase_congr hq ((Nat.mod_modEq i q).mul_left a |>.mul_left r))

lemma psi_top (hc : Frame n R) (hy : y ≤ U n) (q b : ℕ) :
    psi q y b ≤ R^1202 := by
  have hr := hc.pos
  have hyn : y ≤ n := hy.trans (by
    unfold U
    exact Nat.floor_le_of_le (by
      exact (Real.rpow_le_rpow_of_exponent_le (Fpos hc)
          (by norm_num : (1:ℝ)/16 ≤ 1)).trans (Real.rpow_one _).le))
  unfold psi
  calc
    _ ≤ ∑ _i ∈ (range (y+1)).filter (fun i => i%q=b), R := by
      apply sum_le_sum
      intro i hi
      exact hc.log _ ((Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)).trans hyn)
    _ ≤ R^1201 * R := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hr.le
      have hv : ((y+1:ℕ):ℝ) ≤ R^1201 := by
        rw [Nat.cast_add,Nat.cast_one]
        exact plus_pow hc ((Nat.cast_le.mpr hy).trans hc.cut)
      exact (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))).trans hv
    _ = _ := (pow_succ _ _).symm

lemma w_small (hc : Frame n R) (ha : a ≤ n) : ‖(w n a:ℂ)‖ ≤ R := by
  rw [Complex.norm_real,Real.norm_eq_abs,w]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ a.divisors.filter (fun d => U n < d), (1:ℝ) :=
      sum_le_sum fun d _ => by
        unfold mob
        exact_mod_cast (show |moebius d| ≤ 1 from ArithmeticFunction.abs_moebius_le_one)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc.divs a ha)

lemma harmonic_subset (hc : Frame n R) {s : Finset ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) {d : ℕ} (_hd : 0 < d) :
    ∑ a ∈ s with d ∣ a, (d:ℝ)/a ≤ R := by
  let v := s.filter fun a => d ∣ a
  have ha (i : ℕ) (hi : i ∈ v) : 0 < i ∧ i ≤ n := hs _ (mem_filter.mp hi).1
  have hh (i : ℕ) (hi : i ∈ v) : d*(i/d) = i := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have hp (i : ℕ) (hi : i ∈ v) : 0 < i/d := by
    by_contra! h
    have he := hh i hi
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    exact (ha i hi).1.ne' he.symm
  have hi : Set.InjOn (fun i => i/d) (v:Set ℕ) := by
    intro i h₁ j h₂ he
    exact (hh i h₁).symm.trans ((congrArg (d * ·) he).trans (hh j h₂))
  have sub : v.image (fun i => i/d) ⊆ Icc 1 n := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    exact mem_Icc.mpr ⟨hp j hj,(Nat.div_le_self _ _).trans (ha _ hj).2⟩
  refine le_trans ?_ hc.harm
  unfold harmonic
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [sum_image hi]
  refine sum_le_sum (fun a ha' => ?_)
  have hna : 0 < a := (ha a ha').1
  have hna' := hp a ha'
  have e : (d:ℝ)*((a/d:ℕ):ℝ) = a := by exact_mod_cast hh a ha'
  exact le_of_eq (by field_simp; exact e)

lemma harmonic_gcd (hc : Frame n R) (hq : 0 < q) (hqn : q ≤ n)
    {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) :
    ∑ a ∈ s, (q.gcd a:ℝ) / a ≤ R^2 := by
  have hr := hc.pos
  calc
    _ ≤ ∑ a ∈ s, ∑ d ∈ q.divisors, if d ∣ a then (d:ℝ)/a else 0 := by
      refine sum_le_sum fun a _ => ?_
      have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q a,hq.ne'⟩
      have h := single_le_sum (f:=fun d : ℕ => if d ∣ a then (d:ℝ)/a else 0)
        (fun _ _ => by split <;> positivity) hmem
      rwa [ite_eq_left (Nat.gcd_dvd_right q a)] at h
    _ ≤ ∑ _d ∈ q.divisors, R := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter]
      exact harmonic_subset hc hs (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (hc.divs _ hqn) hr.le

lemma mainC_scaled (hc : Frame n R) (hram : RamBound)
    (hq : 0 < q) (hq' : q ≤ Q2 n) :
    (q:ℝ)*‖mainC n q‖ ≤ R^4 := by
  have hr := hc.pos
  have ht := Nat.totient_pos.mpr hq
  have hh (a : ℕ) (ha : a ∈ Ioc (U n) (A1 n)) : 0 < a ∧ a ≤ n := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact ⟨hc.up.trans hl,hu.trans (hc.aq.trans hc.Qn)⟩
  have h1 : (q:ℝ)*(q.totient:ℝ)⁻¹ ≤ R := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hc.tot q (hq'.trans hc.Qn) hq
  rw [mainC,norm_mul,norm_inv,Complex.norm_natCast,← mul_assoc]
  have h2 := harmonic_gcd hc hq (hq'.trans hc.Qn) hh
  refine (mul_le_mul h1 (norm_sum_le _ _) (norm_nonneg _) hr.le).trans ?_
  calc
    _ ≤ R * ∑ a ∈ Ioc (U n) (A1 n), R * ((q.gcd a:ℝ) / a) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul,norm_div,Complex.norm_natCast]
      have h3 := div_le_div_of_nonneg_right (w_small hc (hh a ha).2) (Nat.cast_nonneg (α:=ℝ) a)
      exact (mul_le_mul h3 (hram q hq a) (norm_nonneg _) (by positivity)).trans
        (le_of_eq (by ring))
    _ ≤ R*(R*R^2) := by
      rw [← mul_sum]
      gcongr
    _ = _ := by ring

def residueCost (n q t a : ℕ) :=
  ∑ b ∈ range q, allowance q n (a*b) * |gap q (t/a) b|

theorem short_prefix_norm (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (he : q ≤ Q2 n) (a t : ℕ) :
    ‖∑ b ∈ range q, ((gap q (t/a) b:ℂ) - (psi q (smallCut n (t/a)) b:ℂ)) * kernel q n (a*b)‖ ≤
      residueCost n q t a + R^1204*q*q.gcd n := by
  have hr := hc.pos
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ range q, (allowance q n (a*b) * |gap q (t/a) b| +
          allowance q n (a*b) * R^1202) := by
      refine sum_le_sum fun b _ => ?_
      rw [norm_mul,mul_comm,← mul_add]
      apply mul_le_mul (kernel_bound hb hq _ _) _ (norm_nonneg _) (allowance_nonneg _ _ _)
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (psi_nonneg _ _ _)]
      exact add_le_add le_rfl (psi_top hc (min_le_left _ _) q b)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (allowance_row hc hq he a)
        (pow_nonneg hr.le 1202)).trans ?_)
      exact le_of_eq (by ring)

lemma inv_tot (hc : Frame n R) (hq : 0 < q) (he : q ≤ n) :
    (q.totient:ℝ)⁻¹ ≤ R / q := by
  have ht := Nat.totient_pos.mpr hq
  rw [le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact hc.tot q he hq

lemma long_slot_main (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (he : q ≤ Q2 n) (ht : t ≤ n) (a : ℕ) :
    ‖((t/a:ℕ):ℂ) * ((q.totient:ℂ)⁻¹ * ram q a * ∑ r ∈ units q, dot q r n)‖ ≤
      ((n:ℝ)*R/q*q.gcd n) * ((q.gcd a:ℝ) / a) := by
  have hr := hc.pos
  simp only [norm_mul,norm_inv,Complex.norm_natCast]
  have hl : ((t/a:ℕ):ℝ) ≤ (n:ℝ)/a := by
    exact (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=a)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
  calc
    _ ≤ (n:ℝ)/a * (R/q*(q.gcd a:ℝ)*(q.gcd n:ℝ)) := by
      have ho := hb q hq a
      have hn := dot_bound hb hq n
      have hp := inv_tot hc hq (he.trans hc.Qn)
      gcongr
    _ = _ := by ring

def fixed (n q t : ℕ) :=
  ∑ m ∈ range (t+1), (raw n (A1 n) (Q2 n) vonMangoldt m:ℂ) * kernel q n m

theorem fixed_estimate (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (he : q ≤ Q2 n) (ht : t ≤ n) :
    ‖fixed n q t‖ ≤ (R^19204/q + R^18408) * q.gcd n := by
  have hr := hc.pos
  let s := Ioc (A1 n) (Q2 n)
  let C := ((n:ℝ)*R/q*q.gcd n)
  have hC : 0 ≤ C := by unfold C;positivity
  have hs (a : ℕ) (ha : a ∈ s) : 0 < a ∧ a ≤ n :=
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2.trans hc.Qn⟩
  have hqR := (Nat.cast_le.mpr he).trans hc.Q
  have hsR : (s.card:ℝ) ≤ R^6400 := (Nat.cast_le.mpr (rows_range n)).trans hc.Q
  have he' : (s.card:ℝ)*(R^1204*q*q.gcd n) ≤ R^18406*q.gcd n := by
    calc
      _ ≤ R^6400*(R^1204*R^6400*(q.gcd n:ℝ)) := by gcongr
      _ = R^14004*(q.gcd n:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (rising hc.one (by decide)) (by positivity)
  rw [fixed,split_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ s, R * (C*((q.gcd a:ℝ)/a) +
        (residueCost n q t a + R^1204*q*q.gcd n)) := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul]
      refine mul_le_mul (w_small hc (hs _ ha).2) ?_ (norm_nonneg _) hr.le
      change ‖slot n a t (kernel q n)‖ ≤ _
      rw [slot_kernel hq]
      exact (norm_add_le _ _).trans (add_le_add
        (long_slot_main hc hb hq he ht a) (short_prefix_norm hc hb hq he a t))
    _ ≤ R * (C * R^2 + (R^18406*q.gcd n + R^18406*q.gcd n)) := by
      rw [← mul_sum, sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      have hm : ∑ a ∈ s, residueCost n q t a ≤ R^18406 * q.gcd n :=
        matrix_bound hc hq he ht
      have hl := harmonic_gcd hc hq (he.trans hc.Qn) hs
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hl hC)
        (add_le_add hm he')) hr.le
    _ ≤ R * (C * R^2 + R^18407*q.gcd n) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pair_le (i:=18406) hc le_rfl le_rfl) (Nat.cast_nonneg _))) hr.le
    _ = _ := by unfold C; rw [hc.size]; ring

def muWave (α : ℝ) (d : ℕ) := (mob d:ℂ)*E ((d:ℝ)*α)

lemma mu_prefix (hc : Frame n R) (hl : U n ≤ x) (hu : x ≤ n) (α : ℝ) :
    ‖∑ d ∈ range (x+1), muWave α d‖ * R^296 ≤ (x:ℝ) := by
  have he : ∑ d ∈ range (x+1), muWave α d = ∑ d ∈ Icc 1 x, muWave α d := by
    symm
    apply sum_subset
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
    · intro d hd hd'
      have hd₀ : d = 0 := by rw [mem_range] at hd;rw [mem_Icc] at hd';omega
      simp [hd₀, muWave,mob]
  rw [he]
  exact hc.mobius _ hl hu _

lemma mu_upper_term (hc : Frame n R) (hl : U n ≤ x) (hu : x ≤ n)
    (h : x ≤ y) (α : ℝ) :
    ‖(y:ℂ)⁻¹ * ∑ d ∈ range (x+1), muWave α d‖ * R^296 ≤ 1 := by
  have hy : 0 < y := hc.up.trans_le (hl.trans h)
  rw [norm_mul,norm_inv,Complex.norm_natCast,mul_assoc,inv_mul_le_iff₀ (by positivity),mul_one]
  exact (mu_prefix hc hl hu α).trans (Nat.cast_le.mpr h)

lemma recip_drop {i : ℕ} (hi : 0 < i) :
    ‖((i+1:ℕ):ℂ)⁻¹ - (i:ℂ)⁻¹‖ * (i:ℝ) ≤ (i:ℝ)⁻¹ := by
  have he : ((i+1:ℕ):ℂ)⁻¹ - (i:ℂ)⁻¹ = -1 / (((i+1:ℕ):ℂ)*(i:ℂ)) := by
    have hi₁ : (i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    have hi₂ : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    push_cast
    field_simp
    ring
  rw [he,norm_div,norm_neg,norm_one,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have hs : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ i
  field_simp
  linarith

lemma mu_series (hc : Frame n R) (hy : y ≤ n) (α : ℝ) :
    ‖∑ i ∈ Ioc (U n) y, (i:ℂ)⁻¹ * muWave α i‖ * R^296 ≤ R^2 := by
  have hr := hc.pos
  rcases lt_or_ge (U n) y with hu|hu
  case inr =>
    rw [Ioc_eq_empty_of_le hu,sum_empty,norm_zero,zero_mul]
    exact sq_nonneg _
  have hh := Finset.sum_Ioc_by_parts (fun i => (i:ℂ)⁻¹) (muWave α) hu
  simp only [smul_eq_mul] at hh
  rw [hh]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity : 0 ≤ R^296)).trans ?_
  rw [add_mul]
  have hfirst : ‖(y:ℂ)⁻¹ * ∑ d ∈ range (y+1), muWave α d -
      ((U n+1:ℕ):ℂ)⁻¹ * ∑ d ∈ range (U n+1), muWave α d‖ * R^296 ≤ 1+1 := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity : 0 ≤ R^296)).trans ?_
    rw [add_mul]
    exact add_le_add (mu_upper_term hc hu.le hy le_rfl _)
      (mu_upper_term hc le_rfl (hu.le.trans hy) (Nat.le_succ _) _)
  refine (add_le_add hfirst ?_).trans (show 1+1+R ≤ R^2 by nlinarith only [hc.big])
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ R^296)).trans ?_
  rw [Finset.sum_mul]
  refine le_trans ?_ hc.harm
  unfold harmonic
  have hs : Ioc (U n) (y-1) ⊆ Icc 1 n := by
    intro j hj
    rw [mem_Ioc] at hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul,mul_assoc]
  rw [mem_Ioc] at hj
  exact (mul_le_mul_of_nonneg_left
    (mu_prefix hc hj.1.le (by omega) α) (norm_nonneg _)).trans (recip_drop (by omega))

lemma mob_box (n A : ℕ) (f : ℕ → ℂ) :
    ∑ a ∈ Ioc (U n) A, (w n a:ℂ) * f a =
      ∑ k ∈ Icc 1 A, ∑ d ∈ Ioc (U n) (A/k), (mob d:ℂ)*f (d*k) := by
  simp only [w, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.1/z.2,z.2⟩) (fun z _ => ⟨z.2*z.1,z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors,mem_Icc,mem_Ioc] at *
    have ht := Nat.mul_div_cancel' h.2.1.1
    have hp : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1.1) (by omega)
    exact ⟨⟨hp,(Nat.div_le_self m d).trans h.1.2⟩,h.2.2,(Nat.le_div_iff_mul_le hp).mpr (by omega)⟩
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors,mem_Icc,mem_Ioc] at *
    have hk : 0 < k := by omega
    have hd : 0 < d := by omega
    exact ⟨⟨h.2.1.trans_le (Nat.le_mul_of_pos_right d hk), (Nat.le_div_iff_mul_le hk).mp h.2.2⟩,
      ⟨dvd_mul_right _ _, (Nat.mul_pos hd hk).ne'⟩,h.2.1⟩
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1.1]
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma,mem_Ioc] at h
    have hd : 0 < d := by omega
    simp [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisors] at h
    simp only [Nat.mul_div_cancel' h.2.1.1]

lemma weight_wave (hc : Frame n R) (q b : ℕ) :
    ‖∑ a ∈ Ioc (U n) (A1 n), (w n a:ℂ) / a * phase q b a‖ * R^296 ≤ R^3 := by
  have hr := hc.pos
  have h₀ := hc.aq.trans hc.Qn
  have he : ∑ a ∈ Ioc (U n) (A1 n), (w n a:ℂ) / a * phase q b a =
     ∑ k ∈ Icc 1 (A1 n), (k:ℂ)⁻¹ * ∑ i ∈ Ioc (U n) (A1 n / k),
        (i:ℂ)⁻¹ * muWave (k*((b:ℝ)/q)) i := by
    simp only [div_eq_mul_inv,mul_assoc]
    rw [mob_box]
    refine sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [phase,muWave,Nat.cast_mul,Nat.cast_mul,mul_inv_rev]
    simp only [mul_assoc,div_eq_mul_inv]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ R^296)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ Icc 1 (A1 n), (k:ℝ)⁻¹ * R^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mu_series hc ((Nat.div_le_self _ _).trans h₀) _) (by positivity)
    _ ≤ harmonic n * R^2 := by
      rw [← sum_mul,harmonic]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h₀) (fun _ _ _ => by positivity)
    _ ≤ R^3 := (mul_le_mul_of_nonneg_right hc.harm (sq_nonneg _)).trans (le_of_eq (by ring))

lemma mainC_saving (hc : Frame n R) (hq : 0 < q) : ‖mainC n q‖ * R^293 ≤ 1 := by
  have hr := hc.pos
  have ht := Nat.totient_pos.mpr hq
  rw [mainC,norm_mul,norm_inv,Complex.norm_natCast,mul_assoc,
      inv_mul_le_iff₀ (by positivity),mul_one]
  simp only [ram, Finset.mul_sum]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ R^293)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _b ∈ units q, (1:ℝ) := by
      refine sum_le_sum fun b _ => ?_
      apply le_of_mul_le_mul_right _ (by positivity : 0 < R^3)
      rw [mul_assoc, ← pow_add, one_mul]
      exact weight_wave hc q b
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,unit_count]

/- The finite integral kernel and endpoint variation. -/
open MeasureTheory
open scoped Interval

def J (h x : ℝ) := ∫ t in (-h)..h, E (x*t)
def K (h : ℝ) (n m : ℕ) :=
  ∑ j ∈ range n, J h ((m:ℝ) + (j+1:ℝ) - n)
def sumsEx (n : ℕ) (β : ℝ) := ∑ j ∈ range n, E ((j+1:ℝ)*β)

lemma exp_shift (x : ℝ) : E (x+1) = E x := by
  have h : E 1 = 1 := by simpa using E_nat 1
  rw [E_add,h,mul_one]

lemma E_cont : Continuous E := by unfold E;fun_prop
lemma E_c (x t : ℝ) :
    E (x*t) = Complex.exp ((↑(2*Real.pi*x)*Complex.I)*(t:ℂ)) := by
  unfold E
  push_cast
  congr 1
  ring

lemma J_est (h : ℝ) (hx : u ≠ 0) : ‖J h u‖ ≤ |u|⁻¹ := by
  let c : ℂ := ((2*Real.pi*u:ℝ):ℂ)*Complex.I
  have hp := Real.pi_pos
  have hn : ‖c‖ = 2*Real.pi*|u| := by
    unfold c
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hc : c ≠ 0 := norm_pos_iff.mp (by rw [hn];positivity)
  have he : J h u = (E (u*h)-E (u*(-h))) / c := by
    unfold J
    simp only [E_c]
    exact integral_exp_mul_complex hc
  rw [he,norm_div,div_le_iff₀ (norm_pos_iff.mpr hc),hn]
  refine (norm_sub_le _ _).trans ?_
  rw [E_norm,E_norm,show |u|⁻¹*(2*Real.pi*|u|) = 2*Real.pi by
    rw [mul_left_comm,inv_mul_cancel₀ (abs_ne_zero.mpr hx),mul_one] ]
  linarith only [Real.two_le_pi]

lemma J_center (hh : 0 ≤ h) (hu : 2*h ≤ 1) : ‖J h 0‖ ≤ 1 := by
  simp only [J,zero_mul,E_zero,intervalIntegral.integral_const,norm_smul,
    Real.norm_eq_abs,norm_one,mul_one]
  rwa [abs_of_nonneg (by linarith),show h - -h = 2*h by ring]

lemma K_diff (h : ℝ) (n m : ℕ) :
    K h n (m+1) - K h n m =
      J h ((m:ℝ)+1) - J h ((m:ℝ)+1-n) := by
  let f (j : ℕ) := J h ((m:ℝ)+(j+1:ℝ)-n)
  have e : K h n (m+1) = ∑ j ∈ range n, f (j+1) := by
    refine sum_congr rfl (fun j _ => ?_)
    unfold f
    congr 1
    push_cast
    ring
  have hsum : (∑ j ∈ range n, f (j+1)) + f 0 = ∑ j ∈ range n, f j + f n := by
    rw [← sum_range_succ',← sum_range_succ]
  have es : f 0 = J h ((m:ℝ)+1-n) := by simp [f]
  have et : f n = J h ((m:ℝ)+1) := by unfold f; congr 1; ring
  rw [e,← es,← et]
  change _ - (∑ j ∈ range n, f j) = _
  exact sub_eq_sub_iff_add_eq_add.mpr (hsum.trans (add_comm _ _))

lemma harm_range (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+1)⁻¹ = harmonic n := by
  unfold harmonic
  refine sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj
    rw [mem_Icc] at hj
    exact mem_range.mpr (by omega)
  · intro j hj
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro j hj
    push_cast
    rfl

lemma J_upper (hh : 0 ≤ h) (hu : 2*h ≤ 1) (a : ℕ) :
    ‖J h (-(a:ℝ))‖ ≤ 2*((a:ℝ)+1)⁻¹ := by
  by_cases he : a=0
  · subst a
    simpa using ((J_center hh hu).trans (by norm_num : (1:ℝ) ≤ 2))
  have ha : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  have hv : (0:ℝ) < a := by positivity
  refine (J_est h (neg_ne_zero.mpr hv.ne')).trans ?_
  rw [abs_neg,abs_of_pos hv]
  field_simp
  linarith

lemma J_pos (h : ℝ) (a : ℕ) : ‖J h ((a:ℝ)+1)‖ ≤ ((a:ℝ)+1)⁻¹ := by
  simpa only [abs_of_pos (by positivity : (0:ℝ)< (a:ℝ)+1)]
    using J_est h (by positivity : (a:ℝ)+1 ≠ 0)

lemma K_end (h : ℝ) (n : ℕ) : ‖K h n n‖ ≤ harmonic n := by
  unfold K
  rw [← harm_range]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [add_sub_cancel_left]
  exact J_pos h i

lemma K_variation (hh : 0 ≤ h) (hu : 2*h ≤ 1) (n : ℕ) :
    ∑ m ∈ range n, ‖K h n (m+1)-K h n m‖ ≤ 3*harmonic n := by
  calc
    _ ≤ ∑ m ∈ range n, (((m:ℝ)+1)⁻¹ + 2 * (((n-1-m:ℕ):ℝ)+1)⁻¹) := by
      refine sum_le_sum fun m hm => ?_
      have hl := mem_range.mp hm
      rw [K_diff]
      refine (norm_sub_le _ _).trans (add_le_add (J_pos _ _) ?_)
      have he : (m:ℝ)+1-n = -((n-1-m:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
        ring
      rw [he]
      exact J_upper hh hu _
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum,
        sum_range_reflect (fun i => ((i:ℝ)+1)⁻¹) n,harm_range]
      ring

theorem weighted_kernel (hh : 0 ≤ h) (hu : 2*h ≤ 1)
    (f : ℕ → ℂ) (hF : ∀ t ≤ n, ‖∑ m ∈ range (t+1), f m‖ ≤ H)
    (hH : 0 ≤ H) :
    ‖∑ m ∈ range (n+1), K h n m * f m‖ ≤ 4*harmonic n*H := by
  have hid := sum_range_by_parts (K h n) f (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at hid
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have he := mul_le_mul (K_end h n) (hF _ le_rfl) (norm_nonneg _)
    ((norm_nonneg _).trans (K_end h n))
  have hd : ‖∑ m ∈ range n, (K h n (m+1)-K h n m) * ∑ j ∈ range (m+1), f j‖ ≤
      3*harmonic n*H := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ m ∈ range n, ‖K h n (m+1)-K h n m‖ * H := by
        refine sum_le_sum fun m hm => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hF m (mem_range.mp hm).le) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (K_variation hh hu n) hH
  exact (add_le_add he hd).trans (le_of_eq (by ring))

def center (q r : ℕ) (β : ℝ) := (r:ℝ)/q + β
def model (n q r : ℕ) (β : ℝ) :=
  (mainC n q * sumsEx n β) * right n (center q r β) * E (-(n:ℝ) * center q r β)
def vTwo (n : ℕ) := raw n (A1 n) (Q2 n) vonMangoldt
def along (n q : ℕ) (h : ℝ) :=
  ∑ r ∈ units q, ∫ β in (-h)..h, model n q r β

lemma model_expand (n q r : ℕ) (β : ℝ) :
    model n q r β =
    ∑ m ∈ range (n+1), mainC n q * ((vTwo n m:ℂ) * (phase q r m * dot q r n)) *
       ∑ j ∈ range n, E (((m:ℝ)+(j+1:ℝ)-n)*β) := by
  unfold model right P poly sumsEx vTwo
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum,Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have he : E (((j:ℝ)+1)*β) * E ((m:ℝ)*center q r β) * E (-(n:ℝ)*center q r β) =
      phase q r m * dot q r n * E (((m:ℝ)+(j+1:ℝ)-n)*β) := by
    rw [phase,dot,← E_add,← E_add,← E_add,← E_add]
    unfold center
    congr 1
    ring
  calc
    _ = mainC n q * (raw n (A1 n) (Q2 n) vonMangoldt m:ℂ) *
        (E (((j:ℝ)+1)*β) * E ((m:ℝ)*center q r β) * E (-(n:ℝ)*center q r β)) := by ring
    _ = _ := by rw [he];ring

lemma model_integral (n q r : ℕ) (h : ℝ) :
    (∫ β in (-h)..h, model n q r β) =
    ∑ m ∈ range (n+1), mainC n q * ((vTwo n m:ℂ) * (phase q r m * dot q r n)) * K h n m := by
  simp_rw [model_expand]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
    · rfl
    · intro j _
      exact (E_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro m _
    refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact continuous_finsetSum _ (fun i _ => E_cont.comp (continuous_const.mul continuous_id))

lemma model_sum (n q : ℕ) (h : ℝ) :
    along n q h = mainC n q *
      ∑ m ∈ range (n+1), K h n m * ((vTwo n m:ℂ)*kernel q n m) := by
  unfold along
  simp_rw [model_integral]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  simp only [kernel,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

lemma width_low (n q : ℕ) : 0 ≤ width n q := by unfold width;positivity
lemma width_one (hc : Frame n R) (hq : 0 < q) : 2*width n q ≤ 1 := by
  have hn := hc.np
  have hs : 2 * wide n ≤ q*n := calc
    _ ≤ 2 * wide n * Q2 n := Nat.le_mul_of_pos_right _ hc.two
    _ ≤ n := hc.separated.le
    _ ≤ _ := Nat.le_mul_of_pos_left _ hq
  rw [width,←mul_div_assoc,div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hs

lemma along_estimate (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (hu : q ≤ Q2 n) :
    ‖along n q (width n q)‖ ≤
      ‖mainC n q‖ * (4*harmonic n*((R^19204/q + R^18408)*q.gcd n)) := by
  rw [model_sum,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hr := hc.pos
  exact weighted_kernel (width_low _ _) (width_one hc hq) _
    (fun t ht => fixed_estimate hc hb hq hu ht) (by positivity)

lemma main_coeff_trade (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (hu : q ≤ Q2 n) :
    ‖mainC n q‖ * (R^19204 + (q:ℝ) * R^18408) ≤ R^18912 := by
  have hr := hc.pos
  rw [mul_add]
  refine pair_le (i:=18911) hc ?_ ?_
  · calc
      _ = (‖mainC n q‖ * R^293) * R^18911 := by rw [mul_assoc,← pow_add]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (mainC_saving hc hq)
  · rw [← mul_assoc,mul_comm ‖_‖]
    exact (mul_le_mul_of_nonneg_right (mainC_scaled hc hb hq hu)
      (pow_nonneg hr.le _)).trans (by rw [← pow_add];exact rising hc.one (by decide))

lemma main_cost (hc : Frame n R) (hb : RamBound)
    (hq : 0 < q) (hu : q ≤ Q2 n) :
    ‖along n q (width n q)‖ ≤ R^18914*((n.gcd q:ℝ)/q) := by
  have hr := hc.pos
  have hh : 0 ≤ harmonic n := sum_nonneg fun _ _ => by positivity
  have h4 : (4:ℝ)*harmonic n ≤ R^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [hc.big]) hc.harm hh hr.le
  refine (along_estimate hc hb hq hu).trans ?_
  rw [Nat.gcd_comm n q]
  calc
    _ = (4*harmonic n)*(‖mainC n q‖ * (R^19204 + (q:ℝ) * R^18408))*((q.gcd n:ℝ)/q) := by
      field_simp
    _ ≤ (R^2*R^18912)*((q.gcd n:ℝ)/q) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul h4 (main_coeff_trade hc hb hq hu)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← pow_add]

theorem all_models (hc : Frame n R) (hb : RamBound) :
    ‖∑ q ∈ Icc 1 (Q2 n), along n q (width n q)‖ ≤ R^18916 := by
  have hr := hc.pos
  have hn : 0 < n := by have := hc.np;omega
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 (Q2 n), R^18914*((n.gcd q:ℝ)/q) := by
      exact sum_le_sum fun q hq => main_cost hc hb (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := harmonic_gcd hc hn le_rfl (s:=Icc 1 (Q2 n))
        (fun a ha => ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans hc.Qn⟩)
      exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le 18914)).trans
        (by rw [← pow_add])
end G018Arc
end
