import FiberTwists


/-!
The only required analytic bounds are for m in {1,2,3,4,8}.
All reductions below are independent of the form of those bounds
outside this fixed finite set.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {m : ℕ}
def primitiveOne (m : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ y ≥ X,
    ∀ h : ℕ, 0 < h → (h:ℝ) ≤ Real.log y ^ 16 →
    ∀ χ : DirichletCharacter ℂ h, χ.IsPrimitive →
      ‖twist (rawMode m) y χ‖ ≤ C*y/Real.log y^13

def prefixOne (m : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ n ≥ X,
    ∀ h ∈ Icc 1 (Nat.log 2 n ^ 8), ∀ χ : DirichletCharacter ℂ h,
    ∀ y ≤ n, ‖twist (rawMode m) y χ‖ ≤ C*n/Real.log n^13

def apOne (m : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X : ℕ, ∀ n ≥ X,
    ∀ h ∈ Icc 1 (Nat.log 2 n ^ 8),
      prefixes (mode m) n h (C*n/Real.log n^12)


lemma uniform_one (hp : primitiveOne m) : prefixOne m := by
  obtain ⟨C,hC,X,hX⟩ := hp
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
theorem from_one (h : prefixOne m) : apOne m := by
  obtain ⟨C,hC,N,hN⟩ := h
  refine ⟨2*C,by positivity,max 2 N,?_⟩
  intro n hn q hq
  exact mode_prefixes (by omega) (mem_Icc.mp hq).1 hC (hN _ (by omega) q hq)

lemma tame_one (h : apOne m) : tame (mode m) := by
  obtain ⟨C,hC,N,hN⟩ := h
  refine ⟨⟨_,mode_dom m⟩,256*C,by positivity,max 2 N,?_⟩
  intro n hn
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)
  refine ⟨fun _ => C*n/Real.log n^12,⟨fun _ _ => by positivity,hN n (by omega)⟩,?_⟩
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (logH_upper (by omega : 2 ≤ n)) (by positivity))
  exact le_of_eq (by field_simp)


lemma tame_of_primitive (h : primitiveOne m) : tame (mode m) :=
  tame_one (from_one (uniform_one h))

#print axioms uniform_one
#print axioms from_one
#print axioms tame_one
#print axioms tame_of_primitive

end
end G018Fiber
