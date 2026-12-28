import FiberAngle
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Passing from unweighted, multiplicatively twisted Chebyshev sums to
progression prefixes. The orthogonality identity follows the argument
of Goldbach's verified CosetBlockEnergyRate, adapted here to arbitrary
real weights on a finite set.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}

def rawMode (m p : ℕ) := if p.Prime then character m (angle p) else 0

def twist (v : ℕ → ℝ) (y : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h) : ℂ :=
  ∑ p ∈ range (y+1), χ (p : ZMod h) * (v p:ℂ)

def apSum (v : ℕ → ℝ) (y h a : ℕ) :=
  ∑ p ∈ (range (y+1)).filter (fun p => p % h = a), v p

lemma chars [NeZero h] {a : ℕ} (ha : a < h) (hc : a.Coprime h)
    (v : ℕ → ℝ) (y : ℕ) :
    (∑ χ : DirichletCharacter ℂ h, χ (a : ZMod h)⁻¹ * twist v y χ) =
      (h.totient:ℂ)*(apSum v y h a:ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime a h).mpr hc
  have he (p : ℕ) : (a:ZMod h) = (p:ZMod h) ↔ p % h = a := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha,eq_comm]
  unfold twist apSum
  simp only [mul_sum,← mul_assoc,Complex.ofReal_sum]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases hx : p%h=a <;> simp [he,hx]

lemma no_character_loss [NeZero h] {a : ℕ} (ha : a < h) (hc : a.Coprime h)
    (v : ℕ → ℝ) (y : ℕ) (ht : ∀ χ : DirichletCharacter ℂ h, ‖twist v y χ‖ ≤ b) :
    |apSum v y h a| ≤ b := by
  have hpos := Nat.totient_pos.mpr (NeZero.pos h)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < h.totient by positivity)
  have hb := congrArg (fun z : ℂ => ‖z‖) (chars ha hc v y)
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at hb
  rw [← hb]
  refine (norm_sum_le ..).trans ?_
  have hu (χ : DirichletCharacter ℂ h) : ‖χ (a : ZMod h)⁻¹ * twist v y χ‖ ≤ b := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ)
  refine (sum_le_sum (s:=univ) fun i _ => hu i).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ h]

lemma raw_log (m p : ℕ) : mode m p = Real.log p * rawMode m p := by
  by_cases h : p.Prime <;> simp [mode,plain,rawMode,h,mul_comm]

def twistPrefixes :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ n ≥ X,
    ∀ h ∈ Icc 1 (Nat.log 2 n ^ 8), ∀ χ : DirichletCharacter ℂ h,
    ∀ y ≤ n, ‖twist (rawMode m) y χ‖ ≤ C*n/Real.log n^13

lemma mode_prefixes (hn : 2 ≤ n) (hh : 0 < h) (hC : 0 ≤ C)
    (ht : ∀ χ : DirichletCharacter ℂ h, ∀ y ≤ n,
      ‖twist (rawMode m) y χ‖ ≤ C*n/Real.log n^13) :
    prefixes (mode m) n h (2*C*n/Real.log n^12) := by
  intro a ha hc y hy
  let _ : NeZero h := ⟨hh.ne'⟩
  let f := fun i : ℕ => Real.log i
  let g := fun i : ℕ => if i%h = a then rawMode m i else 0
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb (i) (_hi : 0 ≤ i) (hu : i ≤ y) :
      |∑ j ∈ range (i+1),g j| ≤ C*n/Real.log n^13 := by
    unfold g
    rw [← sum_filter]
    exact no_character_loss ha hc _ i (fun χ => ht χ i (hu.trans hy))
  have he : ∑ p ∈ (Icc 1 y).filter (fun p => p % h = a),mode m p =
      ∑ p ∈ Ioc 0 y, f p * g p := by
    rw [sum_filter,show Icc 1 y = Ioc 0 y by ext i;simp only [mem_Icc,mem_Ioc];omega]
    apply sum_congr rfl
    intro p _
    rw [raw_log]
    simp [f,g,mul_ite]
  rw [he]
  rcases Nat.eq_zero_or_pos y with rfl|hp
  · simp only [Ioc_self,sum_empty,abs_zero];positivity
  have hm (i) (hi : 0 < i) (_hy : i < y) : f i ≤ f (i+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i)
  refine (abel_interval hp (fun i _ _ => Real.log_natCast_nonneg i) hm hb).trans ?_
  have hu : f y ≤ Real.log n := Real.log_le_log (by positivity) (Nat.cast_le.mpr hy)
  apply (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2*(C*n/Real.log n^13) by positivity)).trans
  exact le_of_eq (by field_simp)

theorem from_twists (h : twistPrefixes) : fixedModeAP := by
  intro m hm
  obtain ⟨C,hC,N,hN⟩ := h m hm
  refine ⟨2*C,by positivity,max 2 N,?_⟩
  intro n hn q hq
  exact mode_prefixes (by omega) (mem_Icc.mp hq).1 hC (hN _ (by omega) q hq)

lemma char_point (χ : DirichletCharacter ℂ h) (m p : ℕ) :
    ‖χ (p:ZMod h)*(rawMode m p:ℂ)‖ ≤ (m:ℝ)+1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _))
  unfold rawMode
  split
  · exact char_bound _ _
  rw [abs_zero];positivity

lemma short_prefix (χ : DirichletCharacter ℂ h) (m y : ℕ) :
    ‖twist (rawMode m) y χ‖ ≤ (y:ℝ)*(m+1) := by
  unfold twist
  apply (norm_sum_le ..).trans
  let g := fun p : ℕ => ‖χ (p:ZMod h)*(rawMode m p:ℂ)‖
  have he : g 0 = 0 := by simp [g,rawMode,Nat.not_prime_zero]
  change ∑ p ∈ range (y+1),g p ≤ _
  rw [sum_range_succ',he,add_zero]
  apply (sum_le_sum (s:=range y) (fun p _ => char_point χ m (p+1))).trans
  rw [sum_const,nsmul_eq_mul,card_range]

lemma primitive_shift (hh : 0 < h) (χ : DirichletCharacter ℂ h) (m y : ℕ) :
    ‖twist (rawMode m) y χ - twist (rawMode m) y χ.primitiveCharacter‖ ≤
      ((h+1:ℕ):ℝ) * (2*((m:ℝ)+1)) := by
  let v := fun p : ℕ => χ (p:ZMod h)*(rawMode m p:ℂ) -
    χ.primitiveCharacter (p:ZMod χ.conductor)*(rawMode m p:ℂ)
  have hz (p : ℕ) (hp : h < p) : v p = 0 := by
    by_cases hk : p.Prime
    · have ha : p.Coprime h := hk.coprime_iff_not_dvd.mpr
        (fun hg => hp.not_ge (Nat.le_of_dvd hh hg))
      have hu := χ.primitiveCharacter_apply_of_isCoprime ha.isCoprime
      push_cast at hu
      simp [v,hu]
    simp [v,rawMode,hk]
  unfold twist
  rw [← sum_sub_distrib]
  change ‖∑ p ∈ range (y+1), v p‖ ≤ _
  let S := range (y+1) ∩ range (h+1)
  have he : (∑ p ∈ range (y+1),v p) = ∑ p ∈ S,v p :=
    (sum_subset inter_subset_left (fun p hp hn => hz p (by
      have hk : p ∉ range (h+1) := fun ht => hn (mem_inter.mpr ⟨hp,ht⟩)
      rw [mem_range] at hk
      omega))).symm
  rw [he]
  have ht (p) : ‖v p‖ ≤ 2*((m:ℝ)+1) := by
    apply (norm_sub_le ..).trans
    linarith [char_point χ m p,char_point χ.primitiveCharacter m p]
  have hc : S.card ≤ h+1 := (card_le_card (show S ⊆ range (h+1) from
    inter_subset_right)).trans (by rw [card_range])
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (s:=S) (fun p _ => ht p)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

def primitiveEstimate :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ y ≥ X,
    ∀ h : ℕ, 0 < h → (h:ℝ) ≤ Real.log y ^ 16 →
    ∀ χ : DirichletCharacter ℂ h, χ.IsPrimitive →
      ‖twist (rawMode m) y χ‖ ≤ C*y/Real.log y^13

lemma logs_eventual :
    ∃ N : ℕ, ∀ n ≥ N, Real.log n ^ 26 ≤ (n:ℝ) := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 26 (by norm_num)
  obtain ⟨x,hx⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  obtain ⟨N,hN⟩ := exists_nat_gt x
  refine ⟨N+1,?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz := hx n (hN.le.trans (Nat.cast_le.mpr (by omega)))
  simp only [one_mul,add_zero] at hz
  simpa using ((div_lt_iff₀ hp).mp hz).le

lemma tiny_level (hn : 2 ≤ n) (hs : 8 ≤ Real.log n) (hl : Real.log n ^ 26 ≤ (n:ℝ))
    (hh : h ≤ Nat.log 2 n ^ 8) : (h:ℝ) * Real.log n ^ 13 ≤ n := by
  have hp : 0 < Real.log n := by linarith
  have ht : (256:ℝ) ≤ Real.log n^5 :=
    (show (256:ℝ) ≤ 8^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hs _)
  calc
    _ ≤ (256 * Real.log n ^ 8)*Real.log n^13 := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hh).trans (logH_upper hn)) (by positivity)
    _ ≤ (Real.log n^5 * Real.log n^8)*Real.log n^13 := by gcongr
    _ = Real.log n^26 := by ring
    _ ≤ _ := hl

lemma long_height (hn : 2 ≤ n) (hs : 8 ≤ Real.log n) (hh : h ≤ Nat.log 2 n ^ 8)
    (hy : n ≤ p^2) : Real.log n ≤ 2*Real.log p ∧ (h:ℝ) ≤ Real.log p^16 := by
  have hn' : 0 < n := by omega
  have hv : (n:ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast hy
  have hx := Real.log_le_log (by positivity) hv
  rw [Real.log_pow,Nat.cast_ofNat] at hx
  refine ⟨hx,?_⟩
  have ht : 256*(2:ℝ)^8 ≤ Real.log p^8 :=
    (show 256*(2:ℝ)^8 ≤ 4^8 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  calc
    _ ≤ _ := (Nat.cast_le.mpr hh).trans (logH_upper hn)
    _ ≤ 256 * (2*Real.log p)^8 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hx _) (by norm_num)
    _ = (256*2^8)*Real.log p^8 := by ring
    _ ≤ Real.log p^8 * Real.log p^8 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

lemma primitive_uniform (hp : primitiveEstimate) : twistPrefixes := by
  intro m hm
  obtain ⟨C,hC,X,hX⟩ := hp m hm
  obtain ⟨N,hN⟩ := logs_eventual
  obtain ⟨T,hT⟩ := log_after 8
  refine ⟨2^13*C+4*((m:ℝ)+1),by positivity,max (X^2) (max 2 (max N T)),?_⟩
  intro n hn h hh χ y hy
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
  have hs := (hT n (by omega)).le
  have hv := hN n (by omega)
  have hl : 0 < Real.log n := by linarith
  have h₀ : 2 ≤ n := by omega
  have hpos : 0 < h := h₁
  let _ : NeZero h := ⟨hpos.ne'⟩
  have hcn := Nat.pos_of_ne_zero χ.conductor_ne_zero
  rcases lt_or_ge (y^2) n with hsmall|hlarge
  · apply (short_prefix χ m y).trans
    rw [le_div_iff₀ (by positivity)]
    have hx : (y:ℝ)^2 < n := by exact_mod_cast hsmall
    have hsq : (y:ℝ) * Real.log n^13 ≤ n := by
      have hlog : (Real.log n^13)^2 ≤ n := by rwa [← pow_mul]
      nlinarith [sq_nonneg ((y:ℝ)-Real.log n^13)]
    have := mul_le_mul_of_nonneg_right hsq
      (by positivity : (0:ℝ) ≤ (m:ℝ)+1)
    linarith only [this,show 0 ≤ C*n by positivity,
      show 0 ≤ ((m:ℝ)+1)*n by positivity]
  have hy' : X ≤ y := by
    have he : X^2 ≤ y^2 := (show X^2 ≤ n by omega).trans hlarge
    nlinarith
  have hd := Nat.le_of_dvd hpos χ.conductor_dvd_level
  have hc := hd.trans h₂
  obtain ⟨hlog,hlevel⟩ := long_height h₀ hs hc hlarge
  have hl' : 0 < Real.log y := by linarith
  have hi := hX y hy' χ.conductor hcn hlevel χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hu : ‖twist (rawMode m) y χ.primitiveCharacter‖ ≤
      (2^13*C)*n/Real.log n^13 := by
    apply hi.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C*n * (2*Real.log y)^13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) hC)
          (pow_le_pow_left₀ hl.le hlog _) (by positivity) (by positivity)
      _ = _ := by ring
  have hc' : ((h+1:ℕ):ℝ) * (2*((m:ℝ)+1)) ≤ 4*((m:ℝ)+1)*n / Real.log n^13 := by
    rw [le_div_iff₀ (by positivity)]
    have hd' : ((h+1:ℕ):ℝ) ≤ 2*h := by exact_mod_cast (by omega : h+1 ≤ 2*h)
    calc
      _ ≤ 2*h * (2*((m:ℝ)+1)) * Real.log n^13 := by gcongr
      _ = 4*((m:ℝ)+1) * (h * Real.log n^13) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tiny_level h₀ hs hv h₂) (by positivity)
  have he := (primitive_shift hpos χ m y).trans hc'
  rw [add_mul,add_div,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hu)

#print axioms G018Fiber.chars
#print axioms G018Fiber.no_character_loss
#print axioms G018Fiber.mode_prefixes
#print axioms G018Fiber.from_twists
#print axioms G018Fiber.primitive_shift
#print axioms G018Fiber.long_height
#print axioms G018Fiber.primitive_uniform

end
end G018Fiber
