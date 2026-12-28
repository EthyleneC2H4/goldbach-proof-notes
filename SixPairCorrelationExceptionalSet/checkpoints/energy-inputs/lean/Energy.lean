import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Matrix
/-!
The rational error estimate and the integral on the actual arcs.
The two half-arcs at 0 and 1 are treated as a single arc modulo 1.
OpenAI GPT-6 with Codex.
-/

noncomputable section
namespace G018Arc
open Finset ArithmeticFunction
open scoped Classical
variable {q n a b r t d x y z N L X A Q : ℕ} {u v c h H R : ℝ}
open MeasureTheory
open scoped Interval

/- The exact additive Fourier transform on the finite residue ring. -/
lemma exp_period (hx : E u = 1) : ∃ k : ℤ, u = k := by
  rw [E,Complex.exp_eq_one_iff] at hx
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,Complex.ofReal_injective ?_⟩
  have hp := Real.pi_pos
  have hv : 2*(Real.pi:ℂ)*Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')) Complex.I_ne_zero
  apply mul_right_cancel₀ hv
  push_cast
  push_cast at hk
  exact (show (u:ℂ)*(2*Real.pi*Complex.I) = 2*Real.pi*(u:ℂ)*Complex.I by ring).trans hk

lemma phase_pair (q r a b : ℕ) : star (phase q r a) * phase q r b =
    E (((b:ℝ)-a)/q * r) := by
  rw [phase,phase,E_conj,← E_add]
  congr 1
  ring

lemma cyclic_sum (f : ℕ → ℂ) (q : ℕ) (w : ℂ)
    (step : ∀ r, f (r+1) = f r*w) (h : f q = f 0) (hw : w ≠ 1) :
    ∑ r ∈ range q, f r = 0 := by
  have hs : (∑ r ∈ range q, f (r+1)) + f 0 = (∑ r ∈ range q, f r) + f q := by
    rw [← sum_range_succ',← sum_range_succ]
  simp only [step,← sum_mul,h] at hs
  have hv := add_right_cancel hs
  exact (mul_eq_zero.mp (show (∑ r ∈ range q, f r)*(w-1) = 0 by
    rw [mul_sub,hv,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hw)

lemma phase_orthogonal (hq : 0 < q) (ha : a < q) (hb : b < q) :
    (∑ r ∈ range q, star (phase q r a) * phase q r b) =
      if a=b then (q:ℂ) else 0 := by
  simp_rw [phase_pair]
  by_cases he : a=b
  · subst b
    simp [E_zero]
  rw [ite_eq_right he]
  let x := ((b:ℝ)-a)/q
  apply cyclic_sum _ q (E x)
  · intro r
    simp only [x,Nat.cast_add,Nat.cast_one,mul_add,mul_one,E_add]
  · have ht : x * q = (b:ℝ) - a := div_mul_cancel₀ _ (by positivity)
    change E (x*q) = E (x*(↑(0:ℕ)))
    rw [ht,Nat.cast_zero,mul_zero,E_zero,sub_eq_add_neg,E_add,E_nat,← E_conj,E_nat,star_one,one_mul]
  · intro hw
    obtain ⟨j,hj⟩ := exp_period hw
    have hs : (b:ℤ)-a = (q:ℤ)*j := by
      have h' : (b:ℝ)-a = (j:ℝ)*q := (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mp hj
      rw [mul_comm] at h'
      exact_mod_cast h'
    exact he ((Nat.modEq_iff_dvd.mpr ⟨j,hs⟩).eq_of_lt_of_lt ha hb)

lemma square_sum {ι : Type} (s : Finset ι) (f g : ι → ℂ) :
    ((‖∑ i ∈ s, f i * g i‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (star (f i)*f j)*(star (g i)*g j) := by
  rw [Complex.ofReal_pow]
  have H (z : ℂ) : (‖z‖:ℂ)^2 = star z * z := (Complex.conj_mul' _).symm
  rw [H,star_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [star_mul,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma scalar_sq (x : ℂ) : star x*x = ((‖x‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' _

lemma finite_parseval (hq : 0 < q) (v : ℕ → ℂ) :
    ∑ r ∈ range q, ‖∑ b ∈ range q, v b * phase q r b‖^2 =
      (q:ℝ)*∑ b ∈ range q, ‖v b‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [square_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · rw [← Finset.mul_sum,phase_orthogonal hq (mem_range.mp hi) (mem_range.mp hi),
      ite_eq_left rfl,scalar_sq,mul_comm]
  · intro j hj he
    rw [← Finset.mul_sum,phase_orthogonal hq (mem_range.mp hi) (mem_range.mp hj),
        ite_eq_right (Ne.symm he),mul_zero]

lemma fibre_count (hq : 0 < q) (a x : ℕ) :
    ((units q).filter fun r => (a*r)%q=x).card ≤ 2*q.gcd a := by
  have hd := Nat.gcd_dvd_left q a
  have hp : 0 < q/q.gcd a := Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.gcd_pos_of_pos_left a hq)
  have hs := Nat.gcd_pos_of_pos_left a hq
  refine (quotient_card (L:=q) hp ?_ ?_).trans ?_
  · intro j hj
    exact (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1).le
  · intro i hi j hj
    exact Nat.ModEq.cancel_left_div_gcd hq
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm : a*i ≡ a*j [MOD q])

  · rw [Nat.div_div_self hd hq.ne'];omega

set_option maxHeartbeats 900000 in
lemma dilation_parseval (hq : 0 < q) (a : ℕ) (v : ℕ → ℝ) :
    ∑ r ∈ units q, ‖∑ b ∈ range q, (v b:ℂ) * phase q r (a*b)‖^2 ≤
      2*(q.gcd a:ℝ)*((q:ℝ)*∑ b ∈ range q, v b^2) := by
  let Z := fun r => ‖∑ b ∈ range q, (v b:ℂ) * phase q r b‖^2
  have hv : ∑ r ∈ range q, Z r = (q:ℝ)*∑ b ∈ range q, v b^2 := by
    simpa only [Z, Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      finite_parseval hq (fun b => (v b:ℂ))
  have hz (r : ℕ) :
      ‖∑ b ∈ range q, (v b:ℂ) * phase q r (a*b)‖^2 = Z ((a*r)%q) := by
    refine congrArg (fun x : ℂ => ‖x‖^2) (sum_congr rfl fun b _ => ?_)
    refine congrArg ((v b:ℂ)*·) (phase_congr hq ?_)
    rw [mul_left_comm,← mul_assoc]
    exact ((Nat.mod_modEq _ _).mul_right _).symm
  simp_rw [hz]
  rw [← hv]
  have hm : ∀ r ∈ units q, a*r%q ∈ range q :=
    fun r _ => mem_range.mpr (Nat.mod_lt _ hq)
  rw [← sum_fiberwise_of_maps_to (g:=fun r => a*r%q) hm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hn : 0 ≤ Z i := by unfold Z;positivity
  calc
    _ = ∑ _r ∈ (units q).filter (fun r => (a*r)%q=i), Z i :=
      sum_congr rfl fun r hr => congrArg Z (mem_filter.mp hr).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_count hq a i) hn

/- The partial sum at a single short factor. All floors and the lower cutoff
   are retained here. -/
def remainderAt (n t a q b : ℕ) :=
  gap q (t/a) b - psi q (smallCut n (t/a)) b +
    ((((t/a:ℕ):ℝ)-(t:ℝ)/a)*unitScale q b)
def deviation (n t a q r : ℕ) := slot n a t (phase q r) -
  ((t:ℂ)/a)*((q.totient:ℂ)⁻¹*ram q a)

lemma slot_remainder (hq : 0 < q) (hr : r ∈ units q) (n t a : ℕ) :
    deviation n t a q r =
    ∑ b ∈ range q, (remainderAt n t a q b:ℂ) * phase q r (a*b) := by
  have he : (q.totient:ℂ)⁻¹ * ram q a =
      ∑ b ∈ range q, (unitScale q b:ℂ) * phase q r (a*b) := by
    rw [phase_sum hq, sum_unit_phase hq hr]
  unfold deviation
  rw [slot_eq hq, he, Finset.mul_sum, ← sum_sub_distrib]
  · refine sum_congr rfl fun b _ => ?_
    unfold remainderAt gap
    push_cast
    ring
  · intro i
    exact phase_congr hq ((Nat.mod_modEq i q).mul_left a |>.mul_left r)

lemma round_le_one (ha : 0 < a) (t : ℕ) :
    |((t/a:ℕ):ℝ)-(t:ℝ)/a| ≤ 1 := by
  have hl : ((t/a:ℕ):ℝ) ≤ (t:ℝ)/a := Nat.cast_div_le
  have hv : (t:ℝ)/a ≤ ((t/a:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (t/a))).le
  rw [abs_le]
  constructor <;> linarith only [hl,hv]

lemma scale_le_one (hq : 0 < q) (b : ℕ) : |unitScale q b| ≤ 1 := by
  unfold unitScale
  have h₀ : (1:ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  split
  · rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ h₀
  · simp

lemma remainder_sq (hc : Frame n R) (hq : 0 < q) (ha : 0 < a) (t b : ℕ) :
    remainderAt n t a q b ^ 2 ≤ 2 * gap q (t/a) b ^ 2 + 8 * R^2404 := by
  let v := psi q (smallCut n (t/a)) b
  let e := (((t/a:ℕ):ℝ) - (t:ℝ)/a) * unitScale q b
  have hv : |v| ≤ R^1202 := by
    unfold v
    rw [abs_of_nonneg (psi_nonneg _ _ _)]
    exact psi_top hc (min_le_left _ _) q b
  have he : |e| ≤ 1 := by
    unfold e
    rw [abs_mul]
    simpa using mul_le_mul (round_le_one ha t) (scale_le_one hq b) (abs_nonneg _) zero_le_one
  have hm : |v-e| ≤ 2*R^1202 :=
    (abs_sub _ _).trans ((add_le_add hv (he.trans (show (1:ℝ) ≤ R^1202 from one_le_pow₀ hc.one))).trans
      (le_of_eq (by ring)))
  have hs : (v-e)^2 ≤ 4*R^2404 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at hh
    exact hh.trans (le_of_eq (by ring))
  have hid : remainderAt n t a q b = gap q (t/a) b - (v-e) := by
    unfold remainderAt v e
    ring
  rw [hid]
  linarith only [hs, sq_nonneg (gap q (t/a) b+(v-e))]

lemma residue_energy (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n)
    (ha : 0 < a) (ha' : a ≤ A1 n) (ht : t ≤ n) :
    (a:ℝ)*(∑ b ∈ range q, remainderAt n t a q b ^ 2) ≤ R^19214 := by
  have hr := hc.pos
  have hqR := (Nat.cast_le.mpr hq').trans hc.Q
  have haR := (Nat.cast_le.mpr ha').trans hc.a
  have hh : (a:ℝ)*((t/a:ℕ):ℝ) ≤ R^19200 :=
    (show (a:ℝ)*((t/a:ℕ):ℝ) ≤ n by exact_mod_cast (Nat.mul_div_le t a).trans ht).trans hc.size.le
  have hleft : (a:ℝ) * (2*(R^12 * ((t/a:ℕ):ℝ))) ≤ R^19213 := by
    calc
      _ = 2*R^12*((a:ℝ)*((t/a:ℕ):ℝ)) := by ring
      _ ≤ R*R^12*R^19200 := by
        have h2 : 2 ≤ R := by linarith only [hc.big]
        gcongr
      _ = _ := by ring
  have hright : (a:ℝ)*((q:ℝ)*(8*R^2404)) ≤ R^19213 := by
    have h8 : 8 ≤ R := by linarith only [hc.big]
    calc
      _ ≤ R^4800*(R^6400*(R*R^2404)) := by gcongr
      _ = R^13605 := by ring
      _ ≤ _ := rising hc.one (by decide)
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range q) (fun b _ => remainder_sq hc hq ha t b)) (Nat.cast_nonneg _)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range,mul_add]
  have hs := hc.gap_sq q hq' hq (t/a) ((Nat.div_le_self _ _).trans ht)
  exact pair_le (i:=19213) hc
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg a)) hleft) hright

def vOne (n : ℕ) := raw n (U n) (A1 n) vonMangoldt
def prefixError (n q r t : ℕ) :=
  (∑ m ∈ range (t+1), (vOne n m:ℂ)* phase q r m) - (t:ℂ) * mainC n q

lemma prefix_expansion (n q r t : ℕ) :
    prefixError n q r t =
      ∑ a ∈ Ioc (U n) (A1 n), (w n a:ℂ)*deviation n t a q r := by
  rw [prefixError,vOne,split_sum,mainC,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold deviation slot
  ring

theorem finite_cauchy {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ)*∑ i ∈ s, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)

lemma deviation_sq (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n)
    (ha : 0 < a) (ha' : a ≤ A1 n) (ht : t ≤ n) :
    ∑ r ∈ units q, ‖deviation n t a q r‖^2 ≤
      2*(q:ℝ)*R^19214*((q.gcd a:ℝ)/a) := by
  have he : (∑ r ∈ units q, ‖deviation n t a q r‖^2) =
      ∑ r ∈ units q, ‖∑ b ∈ range q, (remainderAt n t a q b:ℂ)*phase q r (a*b)‖^2 :=
    sum_congr rfl (fun i hi => by rw [slot_remainder hq hi])
  rw [he]
  refine (dilation_parseval hq _ _).trans ?_
  let V := ∑ b ∈ range q, remainderAt n t a q b ^ 2
  have hV : V ≤ R^19214/a := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact residue_energy hc hq hq' ha ha' ht
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg (α:=ℝ) q))
    (show 0 ≤ 2*(q.gcd a:ℝ) by positivity)).trans (le_of_eq (by ring))

lemma single_slot_sq (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n)
    (ha : a ∈ Ioc (U n) (A1 n)) (ht : t ≤ n) :
    ∑ r ∈ units q, ‖(w n a:ℂ)*deviation n t a q r‖^2 ≤
      (R^2 * (2*(q:ℝ)*R^19214)) *((q.gcd a:ℝ)/a) := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp ha
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (w_small hc (hh.trans (hc.aq.trans hc.Qn))) _)
    (deviation_sq hc hq hq' (hc.up.trans hl) hh ht)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem prefix_energy (hc : Frame n R) (hq : 0 < q) (hq' : q ≤ Q2 n)
    (ht : t ≤ n) :
    ∑ r ∈ units q, ‖prefixError n q r t‖^2 ≤ R^24019*q := by
  let s := Ioc (U n) (A1 n)
  have hr := hc.pos
  have hs : (s.card:ℝ) ≤ R^4800 := by
    have hh : s.card ≤ A1 n := by unfold s; rw [Nat.card_Ioc];omega
    exact (Nat.cast_le.mpr hh).trans hc.a
  have hh := harmonic_gcd hc hq (hq'.trans hc.Qn) (s:=s) (fun i hi =>
    ⟨hc.up.trans (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (hc.aq.trans hc.Qn)⟩)
  simp_rw [prefix_expansion]
  calc
    _ ≤ ∑ r ∈ units q, (s.card:ℝ) * ∑ a ∈ s, ‖(w n a:ℂ)*deviation n t a q r‖^2 :=
      sum_le_sum fun r _ => finite_cauchy s _
    _ ≤ R^4800 * ((R^2 * (2*(q:ℝ)*R^19214)) * R^2) := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul hs ?_ (by positivity) (by positivity)
      exact (sum_le_sum fun a ha => single_slot_sq hc hq hq' ha ht).trans
        (by rw [← mul_sum];exact mul_le_mul_of_nonneg_left hh (by positivity))
    _ ≤ R^4800 * ((R^2 * (R*(q:ℝ)*R^19214)) * R^2) := by
      have h₂ : 2 ≤ R := by linarith only [hc.big]
      gcongr
    _ = _ := by ring

/- Parseval on any interval of length one. -/
def trig (n : ℕ) (v : ℕ → ℂ) (t : ℝ) :=
  ∑ j ∈ range n, v j * E ((j:ℝ)*t)

lemma trig_cont (n : ℕ) (v : ℕ → ℂ) : Continuous (trig n v) := by
  unfold trig E
  fun_prop

lemma orth_continuous (u : ℝ) (a b : ℕ) :
    (∫ t in u..(u+1), star (E ((a:ℝ)*t)) * E ((b:ℝ)*t)) =
    if a=b then (1:ℂ) else 0 := by
  have he (t : ℝ) : star (E ((a:ℝ)*t)) * E ((b:ℝ)*t) = E (((b:ℝ)-a)*t) := by
    rw [E_conj,← E_add]
    congr 1
    ring
  simp_rw [he]
  by_cases h : a=b
  · subst b
    simp [E_zero,intervalIntegral.integral_const]
  rw [ite_eq_right h]
  let z := (b:ℝ)-a
  have hz : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  let c := ((2*Real.pi*z:ℝ):ℂ)*Complex.I
  have hc : c ≠ 0 := by
    have hp := Real.pi_pos
    unfold c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have ho : E z = 1 := by
    unfold z
    rw [sub_eq_add_neg,E_add,E_nat,← E_conj,E_nat,star_one,one_mul]
  have hh : E (z*(u+1)) = E (z*u) := by rw [mul_add,mul_one,E_add,ho,mul_one]
  calc
    _ = (E (z*(u+1))-E (z*u)) / c := by
      simp only [E_c]
      exact integral_exp_mul_complex hc
    _ = _ := by rw [hh,sub_self,zero_div]

lemma trig_parseval (n : ℕ) (v : ℕ → ℂ) (u : ℝ) :
    (∫ t in u..(u+1), ‖trig n v t‖^2) = ∑ j ∈ range n, ‖v j‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
  simp only [trig,square_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [sum_eq_single_of_mem i hi]
      · rw [intervalIntegral.integral_const_mul,orth_continuous,ite_eq_left rfl,mul_one,scalar_sq]
      · intro j hj hji
        rw [intervalIntegral.integral_const_mul,orth_continuous,ite_eq_right (Ne.symm hji),mul_zero]
    · intro j _
      apply Continuous.intervalIntegrable
      unfold E
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    unfold E
    fun_prop

lemma arc_parseval (n : ℕ) (v : ℕ → ℂ) (hh : 0 ≤ h) (hu : 2*h ≤ 1) :
    (∫ t in (-h)..h, ‖trig n v t‖^2) ≤ ∑ j ∈ range n, ‖v j‖^2 := by
  rw [← trig_parseval n v (-h)]
  refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => sq_nonneg _)) ?_
  exact ((trig_cont n v).norm.pow 2).intervalIntegrable _ _

lemma phase_distance (ht : |u| ≤ h) : ‖E u - 1‖ ≤ 16*h := by
  let z := ((2*Real.pi*u:ℝ):ℂ)*Complex.I
  have hp := Real.pi_pos
  have h₁ : ‖z‖ ≤ 8*h := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul (by linarith only [Real.pi_le_four]) ht (abs_nonneg _) (by norm_num)
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le hz).trans (by linarith only [h₁])
  · refine (norm_sub_le _ _).trans ?_
    rw [E_norm,norm_one]
    linarith only [h₁,hz]

def baseCoeff (n q r m : ℕ) :=
  (vOne n m:ℂ)*phase q r m - (if m=0 then 0 else mainC n q)
def arcErr (n q r : ℕ) (β : ℝ) :=
  left n (center q r β) - mainC n q * sumsEx n β

lemma base_prefix (n q r t : ℕ) :
    ∑ m ∈ range (t+1), baseCoeff n q r m = prefixError n q r t := by
  unfold baseCoeff prefixError
  rw [sum_sub_distrib]
  congr 1
  rw [sum_range_succ']
  simp

lemma base_wave (n q r : ℕ) (β : ℝ) :
    (∑ m ∈ range (n+1), E ((m:ℝ)*β)*baseCoeff n q r m) = arcErr n q r β := by
  simp only [baseCoeff,mul_sub,Finset.sum_sub_distrib]
  unfold arcErr left P poly
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    rw [phase,center,mul_add,E_add,vOne]
    ring
  · rw [sum_range_succ',sumsEx,Finset.mul_sum]
    simp only [Nat.cast_add,Nat.cast_one,Nat.succ_ne_zero,ite_false,ite_true,mul_zero,add_zero]
    refine sum_congr rfl fun _ _ => ?_
    ring

lemma finite_abel (n q r : ℕ) (β : ℝ) :
    arcErr n q r β = E ((n:ℝ)*β)*prefixError n q r n -
      (E β-1)*trig n (prefixError n q r) β := by
  have hh := sum_range_by_parts (fun m => E ((m:ℝ)*β)) (baseCoeff n q r) (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel,base_wave,base_prefix] at hh
  rw [hh]
  apply congrArg (fun z => E ((n:ℝ)*β)*prefixError n q r n - z)
  rw [trig,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,E_add]
  ring

lemma two_squares (a b : ℂ) : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by linarith only [sq_nonneg (‖a‖-‖b‖)])

lemma err_point (n q r : ℕ) (β : ℝ) (hβ : |β| ≤ h) :
    ‖arcErr n q r β‖^2 ≤
      2 * ‖prefixError n q r n‖^2 + 512 * h^2 * ‖trig n (prefixError n q r) β‖^2 := by
  rw [finite_abel]
  refine (two_squares _ _).trans ?_
  rw [norm_mul,E_norm,one_mul,norm_mul,mul_pow]
  apply add_le_add le_rfl
  have hw := pow_le_pow_left₀ (norm_nonneg _) (phase_distance hβ) 2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hw]

lemma error_cont (n q r : ℕ) : Continuous (arcErr n q r) := by
  simp_rw [show arcErr n q r = _ from funext (finite_abel n q r)]
  have hf := trig_cont n (prefixError n q r)
  exact ((E_cont.comp (continuous_const.mul continuous_id)).mul continuous_const).sub
    ((E_cont.sub continuous_const).mul hf)

lemma poly_cont (n : ℕ) (v : ℕ → ℝ) : Continuous (poly n v) :=
  trig_cont (n+1) (fun m => (v m:ℂ))

lemma err_integral (n q r : ℕ) (hh : 0 ≤ h) (hu : 2*h ≤ 1) :
    (∫ β in (-h)..h, ‖arcErr n q r β‖^2) ≤
      4*h * ‖prefixError n q r n‖^2 +
      512*h^2 * ∑ m ∈ range n, ‖prefixError n q r m‖^2 := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => 2 * ‖prefixError n q r n‖^2) volume (-h) h :=
    intervalIntegrable_const
  have h₂ : IntervalIntegrable (fun β => 512*h^2*‖trig n (prefixError n q r) β‖^2) volume (-h) h :=
    (continuous_const.mul ((trig_cont _ _).norm.pow 2)).intervalIntegrable _ _
  have he := ((error_cont n q r).norm.pow 2).intervalIntegrable (-h) h (μ:=volume)
  refine (intervalIntegral.integral_mono_on (by linarith : -h ≤ h) he (h₁.add h₂)
    (fun β hβ => err_point n q r β (abs_le.mpr hβ))).trans ?_
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const,
     smul_eq_mul,intervalIntegral.integral_const_mul]
  exact add_le_add (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (arc_parseval _ _ hh hu) (by positivity))

def arcNoise (n q : ℕ) :=
  ∑ r ∈ units q, ∫ β in (-width n q)..width n q, ‖arcErr n q r β‖^2

lemma arc_noise (hc : Frame n R) (hq : 0 < q) (hQ : q ≤ Q2 n) :
    arcNoise n q ≤
      (4*(wide n:ℝ)+512*(wide n:ℝ)^2*(q:ℝ)⁻¹)*R^4819 := by
  let h := width n q
  have h₁ := width_low n q
  have h₂ := width_one hc hq
  have hn : (n:ℝ) ≠ 0 := by have := hc.np;positivity
  have hr := hc.pos
  have hs : ∑ r ∈ units q, ∑ m ∈ range n, ‖prefixError n q r m‖^2 ≤
      (n:ℝ) * (R^24019*q) := by
    rw [sum_comm]
    have he := sum_le_sum (s:=range n) (fun m hm =>
      prefix_energy hc hq hQ (mem_range.mp hm).le)
    rwa [sum_const,nsmul_eq_mul,card_range] at he
  refine (sum_le_sum (s:=units q) (fun r _ => err_integral n q r h₁ h₂)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (prefix_energy hc hq hQ le_rfl)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h₁))
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 512*(width n q)^2))).trans ?_
  apply le_of_eq
  rw [show R^24019 = R^4819*(n:ℝ) by rw [hc.size,← pow_add] ]
  unfold width
  field_simp

lemma arm_budget (hc : Frame n R) :
    (Q2 n:ℝ)*(4*(wide n:ℝ)) + 512*(wide n:ℝ)^2 * harmonic (Q2 n) ≤ R^12812 := by
  have hr := hc.pos
  have h4 : (4:ℝ) ≤ R := by linarith only [hc.big]
  have h512 : (512:ℝ) ≤ R^2 := by nlinarith only [hc.big]
  have hh : harmonic (Q2 n) ≤ R := by
    refine le_trans ?_ hc.harm
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hc.Qn)
      (fun _ _ _ => by positivity)
  have hh₀ : 0 ≤ harmonic (Q2 n) := sum_nonneg fun _ _ => by positivity
  refine pair_le (i:=12811) hc ?_ ?_
  · calc
      _ ≤ R^6400*(R*R^6404) := by
        have hq := hc.Q
        have ha := hc.arms
        gcongr
      _ = R^12805 := by ring
      _ ≤ _ := rising hc.one (by decide)
  · calc
      _ ≤ R^2*(R^6404)^2 * R := by
        have ha := hc.arms
        gcongr
      _ = _ := by ring

theorem total_noise (hc : Frame n R) :
    ∑ q ∈ Icc 1 (Q2 n), arcNoise n q ≤ R^17631 := by
  have hr := hc.pos
  refine (sum_le_sum (s:=Icc 1 (Q2 n)) fun q hq =>
    arc_noise hc (mem_Icc.mp hq).1 (mem_Icc.mp hq).2).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Icc,show Q2 n + 1 - 1 = Q2 n by omega,← mul_sum]
  have hv := mul_le_mul_of_nonneg_right (arm_budget hc) (pow_nonneg hr.le 4819)
  unfold harmonic at hv
  rw [← pow_add] at hv
  exact hv

lemma vTwo_bound (hc : Frame n R) (x : ℕ) (hx : x ≤ n) :
    ‖(vTwo n x:ℂ)‖ ≤ R^3 := by
  have hr := hc.pos
  let S := x.divisors.filter (fun a => A1 n < a ∧ a ≤ Q2 n ∧ U n < x/a)
  have hs : (S.card:ℝ) ≤ R :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc.divs x hx)
  rw [vTwo,raw,Complex.ofReal_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ S, R^2 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp (mem_filter.mp ha).1
      have ha' := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hx
      rw [Complex.ofReal_mul,norm_mul,Complex.norm_real (vonMangoldt _),
        Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,sq]
      exact mul_le_mul (w_small hc ha') (hc.log _ ((Nat.div_le_self x _).trans hx))
        vonMangoldt_nonneg hr.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show R^3=R*R^2 by ring]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem right_energy (hc : Frame n R) : (∫ t in (0:ℝ)..1, ‖right n t‖^2) ≤ R^19207 := by
  let f (j : ℕ) := (vTwo n j:ℂ)
  have he : (∫ t in (0:ℝ)..1, ‖right n t‖^2) = ∑ j ∈ range (n+1), ‖f j‖^2 := by
    have hu := trig_parseval (n+1) f 0
    rw [zero_add] at hu
    exact hu
  have hr := hc.pos
  rw [he]
  calc
    _ ≤ ∑ _j ∈ range (n+1), (R^3)^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (vTwo_bound hc _ (Nat.le_of_lt_succ (mem_range.mp hi))) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,hc.size]
      have hs : R^19200+1 ≤ R^19201 := plus_pow (i:=19200) hc le_rfl
      exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans (le_of_eq (by ring))

/- Equality of the original clipped region with a disjoint family of
   complete arcs. The two endpoints are treated separately when q=1. -/
abbrev Label := Σ _ : ℕ, ℕ
def primitive (q : ℕ) := (Icc 0 q).filter fun a => a.Coprime q
def labels (n : ℕ) := (Icc 1 (Q2 n)).sigma primitive
def patch (n : ℕ) (p : Label) : Set ℝ :=
  Set.Icc ((p.2:ℝ)/p.1 - width n p.1) ((p.2:ℝ)/p.1 + width n p.1)

lemma label_iff {p : Label} :
    p ∈ labels n ↔ (1 ≤ p.1 ∧ p.1 ≤ Q2 n) ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  simp [labels,primitive]

lemma patch_iff {p : Label} :
    u ∈ patch n p ↔ |u - (p.2:ℝ)/p.1| ≤ width n p.1 := by
  rw [patch,Set.mem_Icc,abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

lemma region_iff : u ∈ region n ↔ ∃ p ∈ labels n, u ∈ patch n p := by
  constructor
  · rintro ⟨q,a,hq,he,ha,hc,hh⟩
    exact ⟨⟨q,a⟩,label_iff.mpr ⟨⟨hq,he⟩,ha,hc⟩,(patch_iff (p:=⟨q,a⟩) (n:=n) (u:=u)).mpr hh⟩
  · rintro ⟨⟨q,a⟩,hp,hh⟩
    obtain ⟨⟨hq,he⟩,ha,hc⟩ := label_iff.mp hp
    exact ⟨q,a,hq,he,ha,hc,(patch_iff (p:=⟨q,a⟩) (n:=n) (u:=u)).mp hh⟩

lemma width_separate (hc : Frame n R) (hq : 0 < q) (hd : 0 < d)
    (hu : q ≤ Q2 n) (hv : d ≤ Q2 n) :
    (width n q + width n d)*((q:ℝ)*d) < 1 := by
  have hn : 0 < n := by have := hc.np;omega
  have ht : (wide n:ℝ)*d+(wide n:ℝ)*q < n := by
    have h₁ := Nat.mul_le_mul_left (wide n) hu
    have h₂ := Nat.mul_le_mul_left (wide n) hv
    have hs := hc.separated
    rw [mul_assoc] at hs
    exact_mod_cast (show wide n*d+wide n*q < n by omega)
  unfold width
  field_simp
  linarith only [ht]

lemma patch_unique (hc : Frame n R) {p p' : Label} (hp : p ∈ labels n)
    (hp' : p' ∈ labels n) (h : u ∈ patch n p) (h' : u ∈ patch n p') : p=p' := by
  obtain ⟨q,a⟩ := p
  obtain ⟨d,b⟩ := p'
  rw [label_iff] at hp hp'
  rw [patch_iff] at h h'
  dsimp only at hp hp' h h'
  have hq : 0 < q := hp.1.1
  have hd : 0 < d := hp'.1.1
  have ha := hp.2.2
  have hb := hp'.2.2
  have hv : |(a:ℝ)/q - (b:ℝ)/d| ≤ width n q + width n d :=
    (abs_sub_le _ u _).trans (add_le_add ((abs_sub_comm _ _).trans_le h) h')
  have hm := (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ q*d)).trans_lt
    (width_separate hc hq hd hp.1.2 hp'.1.2)
  rw [← abs_of_nonneg (show 0 ≤ (q:ℝ)*d by positivity), ← abs_mul,
    show ((a:ℝ)/q - b/d)*(q*d) = a*d-b*q by field_simp,abs_lt] at hm
  have h₁ : (a:ℝ)*d < b*q+1 := by linarith only [hm.2]
  have h₂ : (b:ℝ)*q < a*d+1 := by linarith only [hm.1]
  have hmul : a*d = b*q := by
    have ht₁ : a*d < b*q+1 := by exact_mod_cast h₁
    have ht₂ : b*q < a*d+1 := by exact_mod_cast h₂
    omega
  have hqd : q ∣ d := ha.symm.dvd_of_dvd_mul_left (by rw [hmul];exact dvd_mul_left _ _)
  have hdq : d ∣ q := hb.symm.dvd_of_dvd_mul_left (by rw [← hmul];exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm hqd hdq
  obtain rfl := Nat.eq_of_mul_eq_mul_right hq hmul
  rfl

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
lemma patch_indicator (hc : Frame n R) (f : ℝ → Y) (u : ℝ) :
    (region n).indicator f u =
    ∑ p ∈ labels n, (patch n p).indicator f u := by
  by_cases he : u ∈ region n
  · obtain ⟨p,hp,hm⟩ := region_iff.mp he
    rw [sum_eq_single_of_mem p hp,Set.indicator_of_mem he, Set.indicator_of_mem hm]
    exact fun p' h' hn => Set.indicator_of_notMem (fun hh => hn (patch_unique hc h' hp hh hm)) _
  rw [Set.indicator_of_notMem he]
  exact (sum_eq_zero fun p hp => Set.indicator_of_notMem
    (fun hh => he (region_iff.mpr ⟨p,hp,hh⟩)) f).symm

def localInt (n q r : ℕ) (f : ℝ → Y) :=
  ∫ t in (max 0 ((r:ℝ)/q-width n q))..(min 1 ((r:ℝ)/q+width n q)), f t

omit [CompleteSpace Y] in
lemma local_integral (n q r : ℕ) (hr : r ≤ q) (hq : 0 < q) (f : ℝ → Y) :
    (∫ t in (0:ℝ)..1, (patch n ⟨q,r⟩).indicator f t) = localInt n q r f := by
  have h₁ := width_low n q
  have h₂ : (r:ℝ)/q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
  have h₃ : 0 ≤ (r:ℝ)/q := by positivity
  have he : max 0 ((r:ℝ)/q-width n q) ≤ min 1 ((r:ℝ)/q+width n q) := by
    refine max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
  rw [intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator (by unfold patch; exact measurableSet_Icc),
      patch,Set.Icc_inter_Icc,integral_Icc_eq_integral_Ioc,localInt,intervalIntegral.integral_of_le he]

lemma meas_patch (n : ℕ) (p : Label) : MeasurableSet (patch n p) :=
  measurableSet_Icc

omit [CompleteSpace Y] in
lemma sum_clipped (hc : Frame n R) {f : ℝ → Y} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, (region n).indicator f t) =
      ∑ q ∈ Icc 1 (Q2 n), ∑ r ∈ primitive q, localInt n q r f := by
  simp_rw [patch_indicator hc f]
  have hi (p : Label) : IntervalIntegrable ((patch n p).indicator f) volume (0:ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (meas_patch _ _)
  rw [intervalIntegral.integral_finsetSum (fun p _ => hi p),labels,sum_sigma]
  refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  exact local_integral _ _ _ (mem_Icc.mp (mem_filter.mp hr).1).2 (mem_Icc.mp hq).1 f

lemma width_frac (hc : Frame n R) (hq : 0 < q) :
    width n q ≤ (1:ℝ)/q := by
  have hs : wide n ≤ n := by
    have hh := Nat.le_mul_of_pos_right (2*wide n) hc.two
    have he := hc.separated
    omega
  have hn : 0 < n := by have := hc.np; omega
  unfold width
  field_simp
  exact_mod_cast hs

lemma primitive_eq (hq : 2 ≤ q) : primitive q = units q := by
  ext i
  simp only [primitive,units,mem_filter,mem_Icc,mem_range]
  constructor
  · intro hi
    have hn : i ≠ q := by
      rintro rfl
      have he := hi.2.gcd_eq_one
      rw [Nat.gcd_self] at he
      omega
    exact ⟨by omega,hi.2⟩
  · exact fun hi => ⟨⟨Nat.zero_le _,hi.1.le⟩,hi.2⟩

omit [CompleteSpace Y] in
lemma inner_integral (hc : Frame n R) (hq : 2 ≤ q) (hr : r ∈ units q)
    (f : ℝ → Y) :
    localInt n q r f = ∫ β in (-width n q)..width n q, f (center q r β) := by
  rw [units, mem_filter,mem_range] at hr
  have hp : 0 < q := by omega
  have h₁ : 1 ≤ r := by
    by_contra! hl
    obtain rfl : r=0 := by omega
    have hh := hr.2.gcd_eq_one
    rw [Nat.gcd_zero_left] at hh
    omega
  have h₂ : (1:ℝ)/q ≤ (r:ℝ)/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  have h₃ : (r:ℝ)/q + 1/q ≤ 1 := by
    rw [← add_div,div_le_one (by positivity)]
    exact_mod_cast (show r+1 ≤ q from hr.1)
  have hv := width_frac hc hp
  rw [localInt,max_eq_right (by linarith),min_eq_right (by linarith)]
  simp only [center,intervalIntegral.integral_comp_add_left,sub_eq_add_neg]

lemma height_half (hc : Frame n R) : width n 1 ≤ 1 := by
  have h := width_one hc (by decide : 0 < 1)
  linarith

omit [CompleteSpace Y] in
lemma edge_integrals (hc : Frame n R) {f : ℝ → Y} (hf : Continuous f)
    (hper : ∀ x : ℝ, f (1+x) = f x) :
    (∑ r ∈ primitive 1, localInt n 1 r f) =
      ∑ r ∈ units 1, ∫ β in (-width n 1)..width n 1, f (center 1 r β) := by
  let h := width n 1
  have hl : 0 ≤ h := width_low _ _
  have hu : h ≤ 1 := height_half hc
  have e0 : localInt n 1 0 f = ∫ t in (0:ℝ)..h, f t := by
    simp only [localInt,Nat.cast_zero,Nat.cast_one,zero_div,zero_sub,zero_add]
    rw [max_eq_left (neg_nonpos.mpr hl), min_eq_right hu]
  have e1 : localInt n 1 1 f = ∫ t in (-h)..(0:ℝ), f t := by
    have he := intervalIntegral.integral_comp_add_left (a:=-h) (b:=0) f 1
    simp only [hper, add_zero,← sub_eq_add_neg] at he
    rw [he]
    simp only [localInt,Nat.cast_one,div_one]
    rw [max_eq_right (sub_nonneg.mpr hu),min_eq_left (le_add_of_nonneg_right hl)]
  rw [show primitive 1 = {0,1} by decide, show units 1 = {0} by decide,
    sum_insert (by decide : (0:ℕ) ∉ ({1}:Finset ℕ)),sum_singleton,sum_singleton,e0,e1,add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp [center,h]

omit [CompleteSpace Y] in
lemma sum_arcs (hc : Frame n R) {f : ℝ → Y} (hf : Continuous f)
    (hper : ∀ x : ℝ, f (1+x) = f x) :
    (∫ t in (0:ℝ)..1, (region n).indicator f t) =
      ∑ q ∈ Icc 1 (Q2 n), ∑ r ∈ units q,
        ∫ β in (-width n q)..width n q, f (center q r β) := by
  rw [sum_clipped hc hf]
  refine sum_congr rfl fun q hq => ?_
  by_cases he : q = 1
  · subst q
    exact edge_integrals hc hf hper
  have hh : 2 ≤ q := by have := (mem_Icc.mp hq).1;omega
  rw [primitive_eq hh]
  exact sum_congr rfl fun r hr => inner_integral hc hh hr f

lemma meas_region (n : ℕ) : MeasurableSet (region n) := by
  have he : region n = ⋃ p ∈ labels n, patch n p := by
    ext t
    simp only [region_iff,Set.mem_iUnion,exists_prop]
  rw [he]
  exact (labels n).measurableSet_biUnion fun _ _ => meas_patch _ _

lemma per_poly (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : poly n v (1+t) = poly n v t := by
  unfold poly
  simp only [mul_add,mul_one,E_add,E_nat,one_mul]

def total (n : ℕ) (t : ℝ) : ℂ := left n t * right n t * E (-(n:ℝ)*t)
def original (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (region n).indicator (total n) t

def errorTerm (n q r : ℕ) (β : ℝ) :=
  arcErr n q r β * right n (center q r β) * E (-(n:ℝ) * center q r β)
def costArc (n q : ℕ) :=
  ∑ r ∈ units q, ∫ β in (-width n q)..width n q, errorTerm n q r β
def energyArc (n q : ℕ) :=
  ∑ r ∈ units q, ∫ β in (-width n q)..width n q, ‖right n (center q r β)‖^2

theorem right_cont (n : ℕ) : Continuous (right n) := poly_cont _ _
theorem left_cont (n : ℕ) : Continuous (left n) := poly_cont _ _

lemma total_cont (n : ℕ) : Continuous (total n) :=
  ((left_cont n).mul (right_cont n)).mul (E_cont.comp (continuous_const.mul continuous_id))

lemma total_per (n : ℕ) (x : ℝ) : total n (1+x) = total n x := by
  have hl : left n (1+x) = left n x := per_poly _ _ _
  have hr : right n (1+x) = right n x := per_poly _ _ _
  unfold total
  rw [hl,hr,mul_add,mul_one,E_add,← E_conj,E_nat,star_one,one_mul]

lemma error_continuous (n q r : ℕ) : Continuous (errorTerm n q r) := by
  have hc : Continuous (center q r) := continuous_const.add continuous_id
  exact ((error_cont n q r).mul ((right_cont n).comp hc)).mul (E_cont.comp (continuous_const.mul hc))

lemma signal_eq (n q r : ℕ) (β : ℝ) :
    total n (center q r β) = model n q r β + errorTerm n q r β := by
  unfold total model errorTerm arcErr
  ring

lemma model_cont (n q r : ℕ) : Continuous (model n q r) := by
  have he : model n q r = (fun β => total n (center q r β) - errorTerm n q r β) :=
    funext fun β => by rw [signal_eq,add_sub_cancel_right]
  rw [he]
  exact ((total_cont n).comp (continuous_const.add continuous_id)).sub (error_continuous _ _ _)

theorem split_arcs (hc : Frame n R) :
    original n = (∑ q ∈ Icc 1 (Q2 n), along n q (width n q)) +
      ∑ q ∈ Icc 1 (Q2 n), costArc n q := by
  rw [original,sum_arcs hc (total_cont n) (total_per n), ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [along,costArc,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [signal_eq]
  rw [intervalIntegral.integral_add ((model_cont _ _ _).intervalIntegrable _ _)
    ((error_continuous _ _ _).intervalIntegrable _ _)]

lemma energy_le (hc : Frame n R) :
    ∑ q ∈ Icc 1 (Q2 n), energyArc n q ≤ R^19207 := by
  let f (x : ℝ) := ‖right n x‖^2
  have hf : Continuous f := (right_cont _).norm.pow 2
  have he (x : ℝ) : f (1+x)=f x := by
    have hh : right n (1+x) = right n x := per_poly _ _ _
    simp only [f,hh]
  unfold energyArc
  rw [← sum_arcs hc hf he]
  refine le_trans ?_ (right_energy hc)
  have hi : IntervalIntegrable ((region n).indicator f) volume (0:ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (meas_region _)
  refine intervalIntegral.integral_mono_on zero_le_one hi (hf.intervalIntegrable _ _) (fun t _ => ?_)
  by_cases ht : t ∈ region n
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht];exact sq_nonneg _

lemma scaled_ineq {C x y : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ C*x^2 + C⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ hC
  rw [mul_add,← mul_assoc C C⁻¹,mul_inv_cancel₀ hC.ne']
  linarith only [sq_nonneg (C*x-y),mul_nonneg hC.le (mul_nonneg hx hy)]

lemma cost_integral (n q r : ℕ) (hh : 0 ≤ h) {C : ℝ} (hC : 0 < C) :
    ‖∫ β in (-h)..h, errorTerm n q r β‖ ≤
    C * (∫ β in (-h)..h, ‖arcErr n q r β‖^2) +
    C⁻¹ * (∫ β in (-h)..h, ‖right n (center q r β)‖^2) := by
  have hn : -h ≤ h := by linarith
  have ht := (right_cont n).comp (show Continuous (center q r) from continuous_const.add continuous_id)
  have h₁ : IntervalIntegrable (fun β => C*‖arcErr n q r β‖^2) volume (-h) h :=
    ((continuous_const (y:=C)).mul ((error_cont n q r).norm.pow 2)).intervalIntegrable
    (-h) h (μ:=volume)
  have h₂ : IntervalIntegrable (fun β => C⁻¹*‖right n (center q r β)‖^2) volume (-h) h :=
    ((continuous_const (y:=C⁻¹)).mul (ht.norm.pow 2)).intervalIntegrable
    (-h) h (μ:=volume)
  refine (intervalIntegral.norm_integral_le_integral_norm hn).trans ?_
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_mono_on hn ((error_continuous n q r).norm.intervalIntegrable _ _) (h₁.add h₂)
  intro β _
  simp only [errorTerm,norm_mul,E_norm,mul_one]
  exact scaled_ineq hC (norm_nonneg _) (norm_nonneg _)

lemma cost_le (n q : ℕ) {C : ℝ} (hC : 0 < C) :
    ‖costArc n q‖ ≤ C*arcNoise n q + C⁻¹*energyArc n q := by
  unfold costArc arcNoise energyArc
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun r _ => cost_integral n q r (width_low _ _) hC)

lemma weighted_cost (hc : Frame n R) {C : ℝ} (hC : 0 < C) :
    ‖∑ q ∈ Icc 1 (Q2 n), costArc n q‖ ≤ C*R^17631 + C⁻¹*R^19207 := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s:=Icc 1 (Q2 n)) (fun q _ => cost_le n q hC)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (total_noise hc) hC.le)
    (mul_le_mul_of_nonneg_left (energy_le hc) (by positivity))

set_option maxRecDepth 8192 in
lemma total_cost (hc : Frame n R) :
    ‖∑ q ∈ Icc 1 (Q2 n), costArc n q‖ ≤ R^18488 := by
  have hr := hc.pos
  have hC : 0 < R^720 := by positivity
  have hz := weighted_cost (C:=R^720) hc hC
  refine le_trans hz ?_
  refine pair_le (i:=18487) hc ?_ ?_
  · rw [← pow_add];exact rising hc.one (by decide)
  · rw [inv_mul_le_iff₀ hC,← pow_add]

theorem frame_result (hc : Frame n R) (hb : RamBound) : ‖original n‖ * R ≤ n := by
  rw [split_arcs hc,hc.size]
  have he := (norm_add_le _ _).trans (add_le_add (all_models hc hb) (total_cost hc))
  have hw : R^18916+R^18488 ≤ R^18917 := pair_le (i:=18916) hc le_rfl
    (rising hc.one (by decide))
  refine (mul_le_mul_of_nonneg_right (he.trans hw) hc.pos.le).trans ?_
  rw [← pow_succ]
  exact rising hc.one (by decide)
end G018Arc
end
