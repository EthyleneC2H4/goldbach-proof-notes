import Gauge
import Projection
namespace G018Weave
open G018Wheel Finset G018AP ArithmeticFunction
noncomputable section
variable {c : Cfg} {q a i j x y z u n U A t k h m : Nat}

/- Upper caps for odd powers beyond the linear term. -/
def lc : Nat → Nat :=
  Nat.rec 1 (fun i v => Nat.mul v (G018Packed.stepBase (i+1) v))
theorem lc_spec (n : Nat) : lc n = n.lcmUpto := by
  induction n with
  | zero => simp [Nat.lcmUpto,lc]
  | succ n ih =>
    change lc n * G018Packed.stepBase (n+1) (lc n) = _
    rw [ih,G018Packed.lcm_update]

def prodCuts (d : Nat → Nat) : Nat → Nat :=
  Nat.rec 1 (fun i v => Nat.mul v (lc (d i)))
theorem logCuts (d : Nat → Nat) (n : Nat) :
    0 < prodCuts d n ∧ Real.log (prodCuts d n) = ∑ i ∈ range n, Chebyshev.psi (d i) := by
  induction n with
  | zero => simp [prodCuts]
  | succ n ih =>
    have he : prodCuts d (n+1) = prodCuts d n * lc (d n) := rfl
    have h₁ := ih.1
    have h₂ := Nat.lcmUpto_pos (d n)
    rw [he,lc_spec,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ih.2,sum_range_succ,Chebyshev.psi_eq_log_lcmUpto]
    exact ⟨Nat.mul_pos h₁ h₂,rfl⟩

def oddIndex (d : Nat → Nat) := (range 16).sigma fun i => (Icc 0 (d i)).filter Nat.Prime

theorem odd_le_prod {T b e : Nat} (d : Nat → Nat)
    (hv : ∀ i < 16, T < (d i+1)^(2*i+3))
    (hm : prodCuts d 16 ≤ 2^e)
    (he : e*694 ≤ b*1000) (hn : n ≤ last) (ht : n ≤ T) :
    oddMass q a n ≤ (b:ℝ) := by
  have hs : ((rest q a n).filter fun i => vonMangoldt i ≠ 0) ⊆ (oddIndex d).image oddNumber := by
    intro i hi
    have hle : i ≤ n := (mem_Ioc.mp (mem_filter.mp
      (mem_sdiff.mp (mem_filter.mp hi).1).1).1).2
    obtain ⟨⟨r,p⟩,hr,rfl⟩ := mem_image.mp (rest_subset hn hi)
    obtain ⟨hl,hp⟩ := mem_sigma.mp hr
    have hl' : p ≤ d r := by
      by_contra! hx
      have hb := (hv r (mem_range.mp hl)).trans_le (Nat.pow_le_pow_left hx (2*r+3))
      exact (not_lt.mpr (hle.trans ht)) hb
    exact mem_image.mpr ⟨⟨r,p⟩,mem_sigma.mpr ⟨hl,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hl'⟩,(mem_filter.mp hp).2⟩⟩,rfl⟩
  have heq : oddMass q a n = ∑ i ∈ rest q a n with vonMangoldt i ≠ 0, vonMangoldt i := by
    rw [oddMass,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hz : vonMangoldt i = 0 <;> simp [hz]
  rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_image_le_of_nonneg (fun i _ => vonMangoldt_nonneg)).trans ?_
  rw [oddIndex,sum_sigma]
  calc
    _ = ∑ i ∈ range 16, Chebyshev.theta (d i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
      refine sum_congr rfl fun p hp => ?_
      exact (vonMangoldt_apply_pow (k:=2*i+3) (by omega)).trans
        (vonMangoldt_apply_prime (mem_filter.mp hp).2)
    _ ≤ ∑ i ∈ range 16, Chebyshev.psi (d i) := sum_le_sum fun i _ => Chebyshev.theta_le_psi _
    _ ≤ (b:ℝ) := by
      rw [← (logCuts d 16).2]
      have hp := (logCuts d 16).1
      have hl := Real.log_le_log (by positivity : (0:ℝ) < prodCuts d 16)
        (show (prodCuts d 16:ℝ) ≤ 2^e by exact_mod_cast hm)
      rw [Real.log_pow] at hl
      have h₁ : (e:ℝ)*694 ≤ (b:ℝ)*1000 := by exact_mod_cast he
      have h₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) e)
      linarith only [hl,h₁,h₂,Nat.cast_nonneg (α:=ℝ) e]

def cut1300000 (i : Nat) : Nat := [109, 16, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap1300000 (hn : n ≤ last) (hu : n ≤ 1300000) : oddMass q a n ≤ (170:Nat) :=
  odd_le_prod (e:=201) cut1300000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut2000000 (i : Nat) : Nat := [125, 18, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap2000000 (hn : n ≤ last) (hu : n ≤ 2000000) : oddMass q a n ≤ (210:Nat) :=
  odd_le_prod (e:=222) cut2000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut4000000 (i : Nat) : Nat := [158, 20, 8, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap4000000 (hn : n ≤ last) (hu : n ≤ 4000000) : oddMass q a n ≤ (255:Nat) :=
  odd_le_prod (e:=279) cut4000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut10000000 (i : Nat) : Nat := [215, 25, 10, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap10000000 (hn : n ≤ last) (hu : n ≤ 10000000) : oddMass q a n ≤ (370:Nat) :=
  odd_le_prod (e:=369) cut10000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut50000000 (i : Nat) : Nat := [368, 34, 12, 7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap50000000 (hn : n ≤ last) (hu : n ≤ 50000000) : oddMass q a n ≤ (600:Nat) :=
  odd_le_prod (e:=618) cut50000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut100000000 (i : Nat) : Nat := [464, 39, 13, 7, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap100000000 (hn : n ≤ last) (hu : n ≤ 100000000) : oddMass q a n ≤ (800:Nat) :=
  odd_le_prod (e:=776) cut100000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut1000000000 (i : Nat) : Nat := [1000, 63, 19, 10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap1000000000 (hn : n ≤ last) (hu : n ≤ 1000000000) : oddMass q a n ≤ (1500:Nat) :=
  odd_le_prod (e:=1587) cut1000000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

def cut2000000000 (i : Nat) : Nat := [1259, 72, 21, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1].getD i 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem cap2000000000 (hn : n ≤ last) (hu : n ≤ 2000000000) : oddMass q a n ≤ (2000:Nat) :=
  odd_le_prod (e:=1984) cut2000000000 (by decide +kernel) (by decide +kernel) (by decide) hn hu

theorem odd_control (hn : n ≤ last) (ht : n ≤ U) :
    oddMass q a n ≤ (oddCap U:ℝ) := by
  unfold oddCap
  split
  next h => exact cap1300000 hn (ht.trans h)
  split
  next h => exact cap2000000 hn (ht.trans h)
  split
  next h => exact cap4000000 hn (ht.trans h)
  split
  next h => exact cap10000000 hn (ht.trans h)
  split
  next h => exact cap50000000 hn (ht.trans h)
  split
  next h => exact cap100000000 hn (ht.trans h)
  split
  next h => exact cap1000000000 hn (ht.trans h)
  split
  next h => exact cap2000000000 hn (ht.trans h)
  push_cast
  exact (oddMass_bound hn).2

theorem base_range : Early := by
  intro q a hq hu ha x hx hy
  exact G018Packed.extra.1 q a hq hu ha x hx (hy.trans (by unfold first;norm_num))

theorem root_eq (n : Nat) : root n = n.sqrt := by
  rw [root,force_eq]
  generalize guess n 7 = v
  split
  next hv =>
    exact le_antisymm (Nat.le_sqrt'.mpr (by rw [pow_two];exact hv.1))
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by rw [pow_two];exact hv.2)))
  next => rfl

def rebate (A φ : Nat) := (A.sqrt-324)*1000000/φ
def fee (U : Nat) := ((4*(U.sqrt.sqrt+1)+2)/3 + 27)*1000000

theorem base_sqrt (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q) :
    |mass q a first.sqrt - (first.sqrt:ℝ)/q.totient| ≤ 24 := by
  rw [start_root]
  have he := early_estimate (n:=324) base_range hq hu ha (by decide) (by decide)
  have h7 : Real.sqrt 7/2 ≤ 4/3 := by
    nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hm : Real.sqrt ((324:ℕ):ℝ) ≤ 18 := by rw [Real.sqrt_le_iff];norm_num
  exact he.trans ((mul_le_mul h7 hm (by positivity) (by norm_num)).trans (by norm_num))

theorem root_early (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (h₀ : first ≤ n) (hn : n ≤ U) (hU : U ≤ last) :
    |mass q a n.sqrt - (n.sqrt:ℝ)/q.totient| ≤
      (((4*(U.sqrt.sqrt+1)+2)/3:Nat):ℝ) := by
  have h₁ : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by unfold first at h₀;norm_num;omega)
  have h₂ : n.sqrt ≤ first := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    ((hn.trans hU).trans_lt (by decide : last < (first+1)^2)))
  have he := early_estimate base_range hq hu ha h₁ h₂
  have h7 : Real.sqrt 7/2 ≤ 4/3 := by
    nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hm : Real.sqrt n.sqrt ≤ (U.sqrt.sqrt:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh : n.sqrt ≤ (U.sqrt.sqrt+1)^2 :=
      (Nat.sqrt_le_sqrt hn).trans (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
    exact_mod_cast hh
  have hd : 4*(U.sqrt.sqrt+1) ≤ ((4*(U.sqrt.sqrt+1)+2)/3)*3 := by omega
  have hr : 4*((U.sqrt.sqrt:ℝ)+1) ≤ (((4*(U.sqrt.sqrt+1)+2)/3:Nat):ℝ)*3 := by
    exact_mod_cast hd
  exact he.trans ((mul_le_mul h7 hm (by positivity) (by norm_num)).trans (by linarith only [hr]))

theorem rebate_close (hq : 0 < q) (hA : first ≤ A) (hl : A ≤ n)
    (hr : n.sqrt ≤ A.sqrt + q.totient+1) :
    |1000000*((n.sqrt:ℝ)/q.totient - (first.sqrt:ℝ)/q.totient) - rebate A q.totient| ≤
      3000000 := by
  have ht := Nat.totient_pos.mpr hq
  have ht' : (0:ℝ) < q.totient := by exact_mod_cast ht
  have hm : 324 ≤ A.sqrt := start_root ▸ Nat.sqrt_le_sqrt hA
  have hp : (rebate A q.totient:ℝ)*q.totient ≤ ((A.sqrt:ℝ)-324)*1000000 := by
    have h := Nat.div_mul_le_self ((A.sqrt-324)*1000000) q.totient
    unfold rebate
    have h' : ((((A.sqrt-324)*1000000/q.totient:Nat):ℝ)*q.totient) ≤
        (((A.sqrt-324:Nat):ℝ)*1000000) := by exact_mod_cast h
    rwa [Nat.cast_sub hm,Nat.cast_ofNat] at h'
  have hv : ((A.sqrt:ℝ)-324)*1000000 < ((rebate A q.totient:ℝ)+1)*q.totient := by
    have hh : (A.sqrt-324)*1000000 < (rebate A q.totient+1)*q.totient :=
      (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
    have h' : ((A.sqrt-324:Nat):ℝ)*1000000 < ((rebate A q.totient:ℝ)+1)*q.totient := by
      exact_mod_cast hh
    rwa [Nat.cast_sub hm,Nat.cast_ofNat] at h'
  have ha : (1:ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from ht)
  have hn' : (n.sqrt:ℝ) ≤ (A.sqrt:ℝ)+q.totient+1 := by exact_mod_cast hr
  have hm' : (A.sqrt:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_le_sqrt hl
  rw [start_root,abs_le]
  norm_num
  constructor <;> field_simp <;> linarith

theorem one_square_root (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hA : first ≤ A) (hl : A ≤ n) (hr : n ≤ U) (hU : U ≤ last)
    (hd : U.sqrt ≤ A.sqrt + q.totient+1) :
    |1000000*(mass q a n.sqrt-mass q a first.sqrt) - rebate A q.totient| ≤ (fee U:ℝ) := by
  have hx := abs_le.mp (root_early hq hu ha (hA.trans hl) hr hU)
  have hy := abs_le.mp (base_sqrt hq hu ha)
  have hz := abs_le.mp (rebate_close (q:=q) (by omega) hA hl ((Nat.sqrt_le_sqrt hr).trans hd))
  rw [abs_le,fee,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem even_powers (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hA : first ≤ A) (hl : A ≤ n) (hr : n ≤ U) (hU : U ≤ last)
    (hd : U.sqrt ≤ A.sqrt + q.totient+1) :
    |1000000*(∑ i ∈ sqInputs q a n, vonMangoldt i) -
      ↑(rootsFor q a q * rebate A q.totient)| ≤ (↑(rootsFor q a q * fee U):ℝ) := by
  rw [sqInputs_sum (by omega) (hA.trans hl),roots_card,Nat.cast_mul,Nat.cast_mul,
    ← nsmul_eq_mul, ← sum_const,Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ roots q a, (fee U:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact one_square_root hq hu (root_unit ha hi) hA hl hr hU hd
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def rb (c : Cfg) (A j : Nat) := rootCount c j * rebate A c.φ
def cost (c : Cfg) (U j : Nat) := rootCount c j * fee U

def residual (c : Cfg) (A j n : Nat) :=
  1000000*mass c.q (c.atR j) n - (1000000*(first:ℝ)/c.φ +
      1000000*logSum (primeSlice c.q (c.atR j) n) + ↑(rb c A j))

theorem early_tighter (h : Early) (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hn : 1 ≤ n) (hb : n ≤ first) :
    |mass q a n - (n:ℝ)/q.totient| ≤ 435 := by
  have he := early_estimate h hq hu ha hn hb
  have h7 : Real.sqrt 7/2 ≤ 4/3 := by
    nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hm : Real.sqrt n ≤ 325 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · exact_mod_cast (hb.trans (by decide : first ≤ 325^2))
  exact he.trans ((mul_le_mul h7 hm (by positivity) (by norm_num)).trans (by norm_num))

theorem value_allowance (hc : Sound c) (ha : (c.atR j).Coprime c.q)
    (hA : first ≤ A) (hl : A ≤ n) (hr : n ≤ U) (hU : U ≤ last)
    (hd : U.sqrt ≤ A.sqrt + c.φ+1) :
    -(435000000+(cost c U j:ℝ)) ≤ residual c A j n ∧
    residual c A j n ≤ (((435 + oddCap U)*1000000:Nat):ℝ) + (cost c U j:ℝ) := by
  rw [hc.phi] at hd
  have he := abs_le.mp (even_powers hc.qlo hc.qhi ha hA hl hr hU hd)
  have hf := abs_le.mp (early_tighter base_range hc.qlo hc.qhi ha (n:=first) (by decide) le_rfl)
  have ho := (oddMass_bound (q:=c.q) (a:=c.atR j) (hr.trans hU)).1
  have hb := odd_control (q:=c.q) (a:=c.atR j) (hr.trans hU) hr
  unfold residual rb cost rootCount
  rw [hc.phi, mass_partition (hA.trans hl),mul_div_assoc]
  rw [Nat.cast_mul (435 + oddCap U),Nat.cast_add]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,ho,hb]

/- Numerical safety and the two guard bits, one per side. -/
def slack (A : Nat) := A.sqrt*1745000-25000000
def over (U : Nat) := (435 + oddCap U)*1000000

theorem oddCap_le (U : Nat) : oddCap U ≤ 3300 := by
  unfold oddCap
  split_ifs <;> decide

theorem rb_low (hc : Sound c) (hA : A ≤ last) (i : Nat) :
    rb c A i ≤ 20000000000000 := by
  have hm : rootCount c i ≤ 105 := (roots_le _ _ _).trans hc.qhi
  have hr : A.sqrt ≤ 110000 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    (hA.trans_lt (by decide : last < (110000+1)^2)))
  unfold rb rebate
  exact (Nat.mul_le_mul hm ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right 1000000
    ((Nat.sub_le A.sqrt 324).trans hr)))).trans (by decide)

theorem cost_low (hc : Sound c) (hU : U ≤ last) (i : Nat) :
    cost c U i ≤ 100000000000 := by
  have hm : rootCount c i ≤ 105 := (roots_le _ _ _).trans hc.qhi
  have h₁ : U.sqrt ≤ 105000 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    (hU.trans_lt (by decide : last < (105000+1)^2)))
  have hr : U.sqrt.sqrt ≤ 330 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
    (h₁.trans_lt (by decide : 105000 < (330+1)^2)))
  have hf : fee U ≤ 500000000 := by unfold fee; omega
  exact (Nat.mul_le_mul hm hf).trans (by decide)

theorem over_low (U : Nat) : over U ≤ 4000000000 := by
  have h := oddCap_le U
  unfold over
  omega

theorem roots_mul (c : Cfg) (v : Nat) :
    c.roots*v = tiles c.w c.d (fun i => rootCount c i*v) := by
  change fill c.w (rootCount c) c.d * v = _
  rw [fill_eq, mul_comm,tiles_mul]
  exact tiles_congr fun j _ => by rw [mul_comm]

structure Price (c : Cfg) (A U j L H : Nat) : Prop where
  close : U.sqrt ≤ A.sqrt + c.φ + 1
  lo : mainPiece c U + 435000001 + cost c U j ≤ slack A + L + rb c A j
  hi : H + rb c A j + cost c U j + over U ≤ slack A + mainPiece c A

theorem paid (hc : Sound c) (hA : A ≤ last) (hU : U ≤ last)
    (hcut : 1048471 ≤ U) {v w : Nat → Nat}
    (hv : ∀ i < c.d, v i ≤ 300000000000000000)
    (hw : ∀ i < c.d, w i ≤ 300000000000000000)
    (hb : both c.φ c.ones c.heads c.flag c.roots A U
      (tiles c.w c.d v) (tiles c.w c.d w) = true)
    (hj : j < c.d) (ha : (c.atR j).Coprime c.q) :
    Price c A U j (v j) (w j) := by
  simp only [both,ite_eq_right (not_lt.mpr hcut),force_eq,root_eq,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at hb
  have hh := hb.2
  change (c.flag &&& ((c.ones*(c.heads + slack A) + tiles c.w c.d v +
      c.roots*rebate A c.φ - (c.ones*(mainPiece c U + 435000001) + c.roots*fee U)) &&&
      (c.ones*(c.heads + slack A + mainPiece c A) -
      (tiles c.w c.d w + c.roots*rebate A c.φ + c.roots*fee U + c.ones*over U)))) = c.flag at hh
  have he := congrArg (fun z : Nat => z.testBit (c.top j)) hh
  simp only [Nat.testBit_and,flag_high hc hj ha,Bool.true_and,Bool.and_eq_true,
    ones_mul hc,roots_mul,tiles_add] at he
  have hn := head_big hc
  have hsl : slack A ≤ 200000000000 := by
    have hr : A.sqrt ≤ 110000 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr
      (hA.trans_lt (by decide : last < (110000+1)^2)))
    unfold slack
    omega
  have h1 := mainPiece_bound c hA
  have h2 := mainPiece_bound c hU
  have h3 := over_low U
  refine ⟨hb.1,?_,?_⟩
  · have left := sub_high hc hj (h:=he.1) (by
      intro i hi
      have h4 := hv i hi
      have h5 := rb_low hc hA i
      unfold rb at h5
      omega) (by
      intro i _
      have h4 := cost_low hc hU i
      unfold cost at h4
      omega)
    unfold cost rb
    omega
  · have right := sub_high hc hj (h:=he.2) (by intro i hi;omega) (by
      intro i hi
      have h4 := hw i hi
      have h5 := rb_low hc hA i
      have h6 := cost_low hc hU i
      unfold rb at h5
      unfold cost at h6
      omega)
    unfold cost rb
    omega

set_option maxRecDepth 8192 in
theorem slack_le {r : ℝ} (hA : first ≤ A) (hr : (A:ℝ) ≤ r) :
    (slack A:ℝ) ≤ 1000000 * (1.745 * Real.sqrt r - 25) := by
  have h₀ : 324 ≤ A.sqrt := Nat.le_sqrt'.mpr ((by decide : 324^2 ≤ first).trans hA)
  have hr' : (A.sqrt:ℝ)^2 ≤ r :=
    (show (A.sqrt:ℝ)^2 ≤ A by exact_mod_cast Nat.sqrt_le' A).trans hr
  have hi := Real.sqrt_le_sqrt hr'
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at hi
  have h₁ : 25000000 ≤ A.sqrt*1745000 := by omega
  have ht : (slack A:ℝ) = (A.sqrt:ℝ)*1745000-25000000 := by
    unfold slack
    rw [Nat.cast_sub h₁, Nat.cast_mul]
    norm_num
  linarith only [hi,ht]

theorem price_result {L H : Nat} (hc : Sound c) (ha : (c.atR j).Coprime c.q)
    (hA : first ≤ A) (hU : U ≤ last)
    (hp : Price c A U j L H) {r : ℝ} (h₁ : (A:ℝ) ≤ r) (h₂ : r < U)
    (hl : (L:ℝ) ≤ 1000000*primePart c j r)
    (hh : 1000000*primePart c j r ≤ (H:ℝ)) :
    |sample c j r - r/c.φ| ≤ 1.745 * Real.sqrt r - 25 := by
  have hn : A ≤ ⌊r⌋₊ := Nat.le_floor h₁
  have hm : ⌊r⌋₊ < U := (Nat.floor_lt ((Nat.cast_nonneg _).trans h₁)).mpr h₂
  have hv := value_allowance hc ha hA hn hm.le hU hp.close
  change -(435000000+(cost c U j:ℝ)) ≤
    1000000*sample c j r - (1000000*(first:ℝ)/c.φ +
      1000000*primePart c j r + ↑(rb c A j)) ∧
    1000000*sample c j r - (1000000*(first:ℝ)/c.φ +
      1000000*primePart c j r + ↑(rb c A j)) ≤ (over U:ℝ) + (cost c U j:ℝ) at hv
  have hx : (mainPiece c U:ℝ) + 435000001 + cost c U j ≤
      (slack A:ℝ) + L + rb c A j := by exact_mod_cast hp.lo
  have hy : (H:ℝ) + rb c A j + cost c U j + over U ≤
      (slack A:ℝ) + mainPiece c A := by exact_mod_cast hp.hi
  have hla := (mainPiece_real hc hA).1
  have hlu := (mainPiece_real hc (hA.trans (hn.trans hm.le))).2
  have hd₁ := div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) c.φ)
  have hd₂ := div_le_div_of_nonneg_right h₂.le (Nat.cast_nonneg (α:=ℝ) c.φ)
  rw [mul_div_assoc] at hla hlu
  have hε := slack_le hA h₁
  rw [abs_le]
  constructor
  · linarith only [hv.1,hl,hx,hlu,hd₂,hε]
  · linarith only [hv.2,hh,hy,hla,hd₁,hε]

/- A prefix records every prime strictly to the left of its boundary. -/
def before (c : Cfg) (A j : Nat) := (Ico first A).filter fun p =>
  p.Prime ∧ p % c.q = c.atR j % c.q

def Checked (c : Cfg) (A : Nat) : Prop :=
  ∀ j < c.d, (c.atR j).Coprime c.q → ∀ r : ℝ, 1048471 ≤ r → r < A →
    |sample c j r - r/c.φ| ≤ 1.745 * Real.sqrt r - 25

structure Interval (c : Cfg) (A : Nat) (l r : Nat → Nat) : Prop where
  small : ∀ j < c.d, r j ≤ (before c A j).card * 25000000
  lower : ∀ j < c.d, (l j:ℝ) ≤ 1000000*logSum (before c A j)
  upper : ∀ j < c.d, 1000000*logSum (before c A j) ≤ (r j:ℝ)

def ReadyAt (c : Cfg) (A : Nat) (s : State) :=
  s.ok = true → (∃ l r : Nat → Nat,
    s.lo = tiles c.w c.d l ∧ s.hi = tiles c.w c.d r ∧ Interval c A l r) ∧ Checked c A

variable {l r : Nat → Nat}

lemma prefix_start (c : Cfg) : ReadyAt c first initial := by
  intro _
  constructor
  · refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩
    · simp [initial,tiles]
    · simp [initial,tiles]
    · constructor <;> intro j _ <;> simp [before,logSum]
  · intro j hj ha x hx hx'
    unfold first at hx'
    norm_num at hx'
    linarith

lemma Interval.limits (hs : Interval c A l r) (hA : A ≤ last) (hj : j < c.d) :
    l j ≤ 300000000000000000 ∧ r j ≤ 300000000000000000 := by
  have hl : l j ≤ r j := by exact_mod_cast (hs.lower j hj).trans (hs.upper j hj)
  have hn : (before c A j).card ≤ last := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact (Nat.sub_le _ _).trans hA
  have hr := hs.small j hj
  unfold last at hn
  omega

lemma before_left (hn : A ≤ n) : before c A j ⊆ primeSlice c.q (c.atR j) n := by
  intro p hp
  rw [before,mem_filter,mem_Ico] at hp
  rw [primeSlice,mem_filter,mem_Ioc]
  have he : p ≠ first := by
    intro e
    subst p
    have hs := hp.2.1.eq_one_or_self_of_dvd 2 (by unfold first; decide)
    unfold first at hs
    omega
  exact ⟨⟨by omega,by omega⟩,hp.2⟩

lemma before_right (hn : n < U) : primeSlice c.q (c.atR j) n ⊆ before c U j := by
  intro p hp
  rw [before,mem_filter,mem_Ico]
  rw [primeSlice,mem_filter,mem_Ioc] at hp
  exact ⟨⟨by omega,by omega⟩,hp.2⟩

lemma checked_incr (hc : Sound c) (hA : first ≤ A) (hU : U ≤ last)
    (hle : A ≤ U) (hs : Interval c A l r)
    {l' r' : Nat → Nat} (ht : Interval c U l' r') (hi : Checked c A)
    (hcheck : both c.φ c.ones c.heads c.flag c.roots A U
      (tiles c.w c.d l) (tiles c.w c.d r') = true) : Checked c U := by
  intro j hj ha x hx h₂
  rcases lt_or_ge x A with h|h₁
  · exact hi j hj ha x hx h
  have hcut : 1048471 ≤ U := by exact_mod_cast (hx.trans h₂.le)
  have hp := paid hc (hle.trans hU) hU hcut
    (fun i ih => (hs.limits (hle.trans hU) ih).1)
    (fun i ih => (ht.limits hU ih).2) hcheck hj ha
  refine price_result hc ha hA hU hp h₁ h₂ ?_ ?_
  · exact (hs.lower j hj).trans (mul_le_mul_of_nonneg_left
      (logSum_mono (before_left (Nat.le_floor h₁))) (by norm_num))
  · have hf : ⌊x⌋₊ < U := (Nat.floor_lt (by linarith)).mpr h₂
    exact (mul_le_mul_of_nonneg_left (logSum_mono (before_right hf)) (by norm_num)).trans
      (ht.upper j hj)

theorem edge_lt (hk : k < 1272) (t : Nat) :
    first ≤ edge (offset k) h t ∧ edge (offset k) h t ≤ last := by
  have hl := low_floor k
  have ht := high_ceiling hk
  unfold edge first
  omega

theorem join_before (hA : first ≤ edge u h t) (c : Cfg) (j : Nat) :
    before c (edge u h (t+1)) j = before c (edge u h t) j ∪ rowCell c u h t j ∧
    Disjoint (before c (edge u h t) j) (rowCell c u h t j) := by
  have hm := edge_mono u h t
  constructor
  · ext i
    simp only [before,mem_filter,mem_Ico,rowCell,mem_union]
    by_cases hp : i.Prime ∧ i % c.q = c.atR j % c.q <;> simp only [hp,and_true,and_false,or_false]; omega
  · rw [disjoint_left]
    intro i hi hi'
    exact (not_lt.mpr (mem_Ico.mp (mem_filter.mp hi').1).1) (mem_Ico.mp (mem_filter.mp hi).1).2

theorem row_log (hk : k < 1272) (c : Cfg) (h t j : Nat) :
    let u := offset k
    let l := lowerLog (edge u h t)
    let r := lowerLog (edge u h (t+1))+52
    let n := pieces c u h t j
    (n:ℝ)*l ≤ 1000000*logSum (rowCell c u h t j) ∧
      1000000*logSum (rowCell c u h t j) ≤ (n:ℝ)*r ∧ r ≤ 25000000 := by
  intro u l r n
  have h₁ := edge_lt (h:=h) hk t
  have h₂ := edge_lt (h:=h) hk (t+1)
  unfold first last at *
  have hA := lowerLog_bound (p:=edge u h t) (by unfold u;omega) (by unfold u;norm_num;omega)
  have hU := lowerLog_bound (p:=edge u h (t+1)) (by unfold u;omega) (by unfold u;norm_num;omega)
  have he (b : Nat) : (n:ℝ)*b = ∑ _i ∈ rowCell c u h t j, (b:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [he l,he r,logSum,Finset.mul_sum]
  refine ⟨sum_le_sum ?_,sum_le_sum ?_,hU.2.2⟩
  · intro i hi
    have hlt := (mem_Ico.mp (mem_filter.mp hi).1).1
    exact hA.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (show 0 < edge u h t by unfold u;omega)) (by exact_mod_cast hlt))
      (by norm_num))
  · intro i hi
    have hb := mem_Ico.mp (mem_filter.mp hi).1
    have hpos : 0 < edge u h t := by unfold u;omega
    have h₃ : 1000000 * Real.log (edge u h (t+1):ℝ) ≤ (r:ℝ) := by
      unfold r
      rw [Nat.cast_add,Nat.cast_ofNat]
      exact hU.2.1
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast hpos.trans_le hb.1) (show (i:ℝ) ≤ (edge u h (t+1):ℝ) by exact_mod_cast hb.2.le)) (by norm_num)).trans h₃

def plus (c : Cfg) (u h t v : Nat) (f : Nat → Nat) (j : Nat) :=
  f j + pieces c u h t j * v

def addLo (c : Cfg) (u h t : Nat) := plus c u h t (lowerLog (edge u h t))
def addHi (c : Cfg) (u h t : Nat) := plus c u h t (lowerLog (edge u h (t+1))+52)

theorem add_accuracy (hk : k < 1272) (hs : Interval c (edge (offset k) h t) l r) :
    Interval c (edge (offset k) h (t+1)) (addLo c (offset k) h t l) (addHi c (offset k) h t r) := by
  have hv := join_before (h:=h) (edge_lt hk t).1 c
  constructor
  · intro j hj
    rw [(hv j).1,card_union_of_disjoint (hv j).2,Nat.add_mul]
    exact Nat.add_le_add (hs.small j hj)
      (Nat.mul_le_mul_left _ (row_log hk c h t j).2.2)
  · intro j hj
    rw [(hv j).1,logSum_disjoint (hv j).2,mul_add]
    unfold addLo plus
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (hs.lower j hj) (row_log hk c h t j).1
  · intro j hj
    rw [(hv j).1,logSum_disjoint (hv j).2,mul_add]
    unfold addHi plus
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (hs.upper j hj) (row_log hk c h t j).2.1

theorem inc (c : Cfg) (u h t b : Nat) (v : Nat → Nat) :
    tiles c.w c.d v + tiles c.w c.d (pieces c u h t) * b =
      tiles c.w c.d (plus c u h t b v) := by
  rw [mul_comm (tiles _ _ _) b,tiles_mul, tiles_add]
  exact tiles_congr fun j _ => by rw [plus,mul_comm b]

theorem transition_eq (φ ones heads flag roots A U z : Nat) (st : State) :
    transition φ ones heads flag roots A U z st =
    ⟨st.lo+z*lowerLog A,st.hi+z*(lowerLog U+52),
      st.ok && both φ ones heads flag roots A U st.lo (st.hi+z*(lowerLog U+52))⟩ := by
  rw [transition,force_eq,force_eq]
  generalize (st.ok && both φ ones heads flag roots A U st.lo (st.hi+z*(lowerLog U+52))) = b
  cases b <;> rfl

theorem step_valid (hc : Sound c) (hk : k < 1272) {s : State}
    (hs : ReadyAt c (edge (offset k) h t) s) :
    ReadyAt c (edge (offset k) h (t+1))
      (transition c.φ c.ones c.heads c.flag c.roots
        (edge (offset k) h t) (edge (offset k) h (t+1))
        (tiles c.w c.d (pieces c (offset k) h t)) s) := by
  rw [transition_eq]
  intro hnew
  obtain ⟨hold,hb⟩ := Bool.and_eq_true_iff.mp hnew
  obtain ⟨⟨l,r,hl,hr,hw⟩,hp⟩ := hs hold
  have hi := add_accuracy hk hw
  rw [hl,hr,inc] at hb
  refine ⟨⟨_,_,?_,?_,hi⟩,checked_incr hc (edge_lt hk _).1 (edge_lt hk _).2
    (edge_mono _ _ _) hw hi hp hb⟩
  · simp only [hl,inc,addLo]
  · simp only [hr,inc,addHi]

theorem fold_ready (hc : Sound c) (hk : k < 1272) (hp : Period c h m)
    {xs : List (Nat × Nat)} (hx : Bands k xs) {s : State}
    (hs : ReadyAt c (edge (offset k) h a) s) (n : Nat) :
    ReadyAt c (edge (offset k) h (a+n)) (foldRow c (offset k) h m xs a s n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [next_row hc hp hx]
    exact step_valid hc hk ih

theorem portion_ready (hc : Sound c) (hk : k < 1272)
    {xs : List (Nat × Nat)} (hx : Bands k xs) {s : State}
    (hs : ReadyAt c (edge (offset k) (width c k) a) s) (n : Nat) :
    ReadyAt c (edge (offset k) (width c k) (a+n)) (portion c k xs a n s) := by
  intro ok
  obtain ⟨hp,he⟩ := portion_open ok
  rw [he]
  exact fold_ready hc hk hp hx hs n ((congrArg State.ok he.symm).trans ok)

lemma zero_edge (u h : Nat) : edge u h 0 = 30*u := by simp [edge]

lemma last_edge (k : Nat) (hh : 0 < h) :
    edge (offset k) h (batches h) = 30*offset (k+1) := by
  have h1 := Nat.div_add_mod (Width+h-1) h
  have h2 := Nat.mod_lt (Width+h-1) hh
  rw [Nat.mul_comm] at h1
  have he : Width ≤ batches h*h := by unfold batches;omega
  rw [edge,min_eq_left he,offset,offset,Nat.succ_mul k Width]
  omega

def Valid (c : Cfg) (k : Nat) (s : State) := ReadyAt c (30*offset k) s

theorem one_page (hc : Sound c) (hk : k < 1272)
    {xs : List (Nat × Nat)} (hx : Bands k xs) {s : State}
    (hs : Valid c k s) :
    Valid c (k+1) (portion c k xs 0 (batches (width c k)) s) := by
  intro ok
  have hp := (portion_open ok).1
  have he := portion_ready (a:=0) hc hk hx (s:=s) (by rw [zero_edge]; exact hs)
    (batches (width c k))
  rw [zero_add,last_edge k hp.hp] at he
  exact he ok

theorem march (hc : Sound c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272) {s : State}
    (hs : Valid c k s) : Valid c (k+xs.length) (track c k xs s) := by
  induction xs generalizing k s with
  | nil => rw [track_nil];exact hs
  | cons x xs ih =>
    rw [FullSheets] at hx
    rw [List.length_cons] at hk ⊢
    rw [track_cons,show k+(xs.length+1) = k+1+xs.length by omega]
    exact ih hx.2 (by omega) (one_page hc (by omega) hx.1 hs)

theorem segment (hc : Sound c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272) {s : State}
    (hs : Valid c k s) (z : Final (track c k xs s)) :
    Valid c (k+xs.length) z.out := by
  rw [← z.eq]
  exact march hc hx hk hs

abbrev Start (c : Cfg) (a : Nat) (s : State) := ReadyAt c (edge (offset 0) (width c 0) a) s

theorem start (c : Cfg) : Start c 0 initial := by
  unfold Start
  rw [zero_edge]
  exact prefix_start c

theorem start_piece (hc : Sound c) {xs : List (Nat × Nat)}
    (hx : Bands 0 xs) {s : State} (hs : Start c a s) (z : Final (firstRun c xs a n s)) :
    Start c (a+n) z.out := by
  rw [← z.eq,firstRun_eq]
  exact portion_ready hc (by decide) hx hs n

theorem start_end {s : State} (hs : Start c a s)
    (he : Width ≤ a * width c 0) : Valid c 1 s := by
  unfold Start edge at hs
  rw [min_eq_left he] at hs
  exact hs

/- A result ending at any completed page. -/
theorem full_cons {xs : List (List (Nat × Nat))} {x : List (Nat × Nat)}
    (hx : Bands k x) (h : FullSheets (k+1) xs) : FullSheets k (x::xs) := by
  rw [FullSheets]
  exact ⟨hx,h⟩

theorem drop_full {xs : List (List (Nat × Nat))} (hx : FullSheets k xs) (a : Nat) :
    FullSheets (k+a) (xs.drop a) := by
  induction a generalizing xs k with
  | zero => simpa using hx
  | succ a ih =>
    cases xs with
    | nil => simp [FullSheets]
    | cons x xs =>
      rw [FullSheets] at hx
      rw [List.drop_succ_cons,show k + a.succ = k + 1 + a by omega]
      exact ih hx.2

theorem take_full {xs : List (List (Nat × Nat))} (hx : FullSheets k xs) (a : Nat) :
    FullSheets k (xs.take a) := by
  induction a generalizing xs k with
  | zero => simp [FullSheets]
  | succ a ih =>
    cases xs with
    | nil => simp [FullSheets]
    | cons x xs =>
      rw [FullSheets] at hx
      rw [List.take_succ_cons,FullSheets]
      exact ⟨hx.1, ih hx.2⟩

theorem have_cfg (h : c ∈ profiles) : Sound c :=
  sound_of_ok (List.all_eq_true.mp profiles_ok c h)

def ToPage (k : Nat) (c : Cfg) := Checked c (30*offset k)

theorem direct {L : Nat} (h₃ : ∀ c ∈ profiles, ToPage k c)
    (hL : L < 30*offset k)
    (hq : 3 ≤ q) (hu : q ≤ 105) (h4 : q%4 ≠ 2) (ha : a.Coprime q)
    {x : ℝ} (hx : 1048471 ≤ x) (hy : x ≤ L) :
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ 1.745 * Real.sqrt x - 25 := by
  have hq' := checked_qs coverage hq h4 (by omega)
  have ha' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hm := checked_as hq' ha' (Nat.mod_lt _ (by omega))
  obtain ⟨c,hc,hf⟩ := List.any_eq_true.mp hm
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hf
  obtain ⟨rfl,hb⟩ := hf
  have hs := have_cfg hc
  have hg : c.g ∣ c.q := by rw [←hs.gq];exact dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd _ hg] at hb
  obtain ⟨j,hj,he⟩ := find_lane hs hb
  have hc' := Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one)
  have hfinal := h₃ c hc j hj hc' x hx (hy.trans_lt (by exact_mod_cast hL))
  rw [Nat.ModEq] at he
  simpa only [sample,mass,he,hs.phi] using hfinal

theorem both_parities {L : Nat} (h₃ : ∀ c ∈ profiles, ToPage k c)
    (hL : L < 30*offset k) (ht : L ≤ 10000000000)
    (hq : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    {x : ℝ} (hx : 1048471 ≤ x) (hy : x ≤ L) :
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ 1.745 * Real.sqrt x - 1 := by
  by_cases h4 : q % 4 ≠ 2
  · linarith only [direct h₃ hL hq hu h4 ha hx hy]
  let m := q/2
  have hm : q = 2*m := by unfold m;omega
  have ho : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold m;omega)
  rw [hm] at ha ⊢
  have hn : ⌊x⌋₊ ≤ 10000000000 := (Nat.floor_le_of_le hy).trans ht
  have h₁ := loss_even hn ho ha
  have h₂ := direct h₃ hL (q:=m) (by omega) (by omega) (by unfold m;omega)
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) hx hy
  rw [Nat.totient_mul ho,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact (abs_sub_le _ (mass m a ⌊x⌋₊) _).trans (by linarith only [h₁,h₂])

theorem through {L : Nat} (h₃ : ∀ c ∈ profiles, ToPage k c)
    (hL : L < 30*offset k) (ht : L ≤ 10000000000) :
    APRange L 1.74499 := by
  intro q a hq hu ha x hx hy
  by_cases h : x ≤ 1048471
  · have he := G018Packed.extra.1 q a hq hu ha x hx (by exact_mod_cast h)
    have hh : Real.sqrt 7/2 ≤ (1.74499:ℝ) := by
      nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
    exact he.trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg x))
  have hs : Real.sqrt x ≤ 100000 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,hy.trans (by exact_mod_cast (ht.trans (by decide : 10000000000 ≤ 100000^2)))⟩
  have he := both_parities h₃ hL ht hq hu ha (not_le.mp h).le hy
  linarith only [he,hs]
end
end G018Weave

#print axioms G018Weave.value_allowance
#print axioms G018Weave.price_result
#print axioms G018Weave.march
#print axioms G018Weave.start_piece
#print axioms G018Weave.both_parities
#print axioms G018Weave.through
