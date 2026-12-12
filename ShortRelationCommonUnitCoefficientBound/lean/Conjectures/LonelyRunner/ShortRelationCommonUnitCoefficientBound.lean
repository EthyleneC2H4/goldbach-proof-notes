import Mathlib

noncomputable section
namespace ShortUnit
open Finset Matrix Module
open scoped BigOperators

abbrev J := Fin 11
abbrev I := Fin 9
abbrev V := J → ℤ
abbrev Two := Fin 2
abbrev Rows := Matrix I J ℤ

def len (x : V) := ∑ i, (x i).natAbs
def ip (x y : V) := ∑ i, x i * y i
def sqLen (x : V) := ip x x
def area (x y : V) := sqLen x * sqLen y - ip x y ^ 2
def bound : ℕ := 575029477442178
def cutoff : ℕ := 52275407040198
def goal {p : ℕ} (u : J → ZMod p) :=
  ∃ (U : ZMod p) (a : V), U ≠ 0 ∧
    (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧ len a ^ 2 ≤ bound*p

variable {p : ℕ} [Fact p.Prime] {u : J → ZMod p}

lemma finish {a : V} {c : ZMod p} (hc : c ≠ 0) (hu : ∀ i, u i ≠ 0)
    (he : ∀ i, (a i : ZMod p) = c*u i) (hb : len a ^ 2 ≤ bound*p) : goal u := by
  refine ⟨c⁻¹,a,inv_ne_zero hc,fun i => ⟨?_,?_⟩,hb⟩
  · intro hz
    have h := he i
    rw [hz, Int.cast_zero] at h
    exact mul_ne_zero hc (hu i) h.symm
  · rw [he,mul_comm c,mul_assoc,mul_inv_cancel₀ hc,mul_one]

-- Average over the same multiplier on all eleven coordinates.
lemma tent_sum (k : ℕ) :
    4 * (∑ i ∈ range (2*k+1), min i (2*k+1-i)) = (2*k+1)^2 - 1 := by
  have he : ∑ i ∈ range (2*k+1), min i (2*k+1-i) =
      (∑ i ∈ range (k+1), i) + ∑ i ∈ range k, (i+1) := by
    rw [show 2*k+1 = k+1+k by omega, sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => min_eq_left (by have := mem_range.mp hi;omega)
    · rw [← sum_range_reflect (fun i => i+1) k]
      exact sum_congr rfl fun i hi => by have := mem_range.mp hi;omega
  have hs := sum_range_id_mul_two (k+1)
  have ht := sum_range_succ' (fun i : ℕ => i) k
  rw [Nat.add_sub_cancel] at hs
  rw [he,← show (∑ i ∈ range (k+1), i) = ∑ i ∈ range k, (i+1) by simpa using ht]
  have hp : 0 < (2*k+1)^2 := by positivity
  apply Nat.eq_sub_of_add_eq
  nlinarith

lemma meanAbs (hp : 11 ≤ p) :
    4 * (∑ t : ZMod p, t.valMinAbs.natAbs) = p^2 - 1 := by
  have h (t : ZMod p) : t.valMinAbs.natAbs = min t.val (p-t.val) := by
    have hlt := ZMod.val_lt t
    unfold ZMod.valMinAbs
    cases p with
    | zero => omega
    | succ n =>
      dsimp only
      split <;> omega
  let e : ZMod p → Fin p := fun t => ⟨t.val,ZMod.val_lt t⟩
  have hi : Function.Injective e := fun a b hab =>
    ZMod.val_injective p (congrArg Fin.val hab)
  let b := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hi,by rw [ZMod.card,Fintype.card_fin]⟩)
  have he : (∑ t : ZMod p, t.valMinAbs.natAbs) =
      ∑ i ∈ range p, min i (p-i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => min i (p-i)) p]
    exact Fintype.sum_equiv b _ _ (fun t => h t)
  rw [he]
  obtain ⟨k,hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  exact hk.symm ▸ tent_sum k

lemma small (hp : 11 ≤ p) (hle : p ≤ cutoff) (hu : ∀ i, u i ≠ 0) : goal u := by
  let A := fun (c : ZMod p) (i : J) => (c*u i).valMinAbs
  let S := (univ : Finset (ZMod p)).erase 0
  have hc : S.card = p-1 := by simp [S,card_erase_of_mem,ZMod.card]
  have hn : S.Nonempty := card_pos.mp (by rw [hc];omega)
  have he (i : J) : 4 * (∑ c : ZMod p, (A c i).natAbs) = p^2 - 1 := by
    have h := Equiv.sum_comp (Equiv.mulRight₀ (u i) (hu i)) (fun t : ZMod p => t.valMinAbs.natAbs)
    exact (congrArg (fun t => 4*t) h).trans (meanAbs hp)
  have hsum : 4 * (∑ c : ZMod p, len (A c)) = 11 * (p^2-1) := by
    unfold len
    rw [sum_comm,Finset.mul_sum]
    simp only [he,sum_const,card_univ,J,Fintype.card_fin,smul_eq_mul]
  have hb : (∑ c ∈ S, len (A c)) ≤ ∑ _c ∈ S, 3*p := by
    have hsub : (∑ c ∈ S, len (A c)) ≤ ∑ c : ZMod p, len (A c) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
    rw [sum_const,hc,smul_eq_mul]
    have h₁ : p^2-1 = (p-1)*(p+1) := by
      have h := Nat.sub_add_cancel (show 1 ≤ p by omega)
      have heq : (p-1)*(p+1)+1 = p^2 := by
        calc
          _ = (p-1+1)^2 := by rw [show p+1=p-1+1+1 by omega]; ring
          _ = _ := by rw [h]
      omega
    rw [h₁] at hsum
    have h₂ := Nat.mul_le_mul_left (p-1) (show 11 * (p+1) ≤ 4*(3*p) by omega)
    nlinarith only [h₂,hsum,hsub]
  obtain ⟨c,hs,hc'⟩ := exists_le_of_sum_le hn hb
  refine finish (a:=A c) (c:=c) (mem_erase.mp hs).1 hu (fun i => ZMod.coe_valMinAbs _) ?_
  have hpb : 9*p ≤ bound := by unfold bound;unfold cutoff at hle;omega
  exact (Nat.pow_le_pow_left hc' 2).trans (by nlinarith only [Nat.mul_le_mul_right p hpb])

-- Lift an integral basis of the image, without assuming that the image
-- is saturated. The resulting square determinant will be a nonzero integer.
def red {m n : Type} (A : Matrix m n ℤ) (p : ℕ) : Matrix m n (ZMod p) :=
  fun i j => (A i j : ZMod p)

def lifts {r : ℕ} (H : Rows) (Z : Matrix (Fin r) J ℤ) : Prop :=
  ∀ x : V, ∃ c : Fin r → ℤ, H *ᵥ x = (H * Zᵀ) *ᵥ c

lemma imageLifts (H : Rows) {r : ℕ}
    (hr : Module.finrank ℤ (LinearMap.range H.mulVecLin) = r) :
    ∃ Z : Matrix (Fin r) J ℤ, lifts H Z := by
  let f := H.mulVecLin
  let e := Module.finBasisOfFinrankEq ℤ (LinearMap.range f) hr
  have he (i : Fin r) : ∃ x, f x = (e i).val := (e i).property
  choose Z hZ using he
  refine ⟨Z,fun x => ?_⟩
  let y := f.rangeRestrict x
  let c : Fin r → ℤ := fun i => e.repr y i
  have h := congrArg (fun v : LinearMap.range f => v.val) (e.sum_repr y)
  change ∃ d : Fin r → ℤ, f x = (H * (Z : Matrix (Fin r) J ℤ)ᵀ) *ᵥ d
  refine ⟨c,?_⟩
  rw [← mulVec_mulVec]
  have hv : (Z : Matrix (Fin r) J ℤ)ᵀ *ᵥ c = ∑ i, c i • Z i := by
    funext j
    rw [Finset.sum_apply]
    exact Finset.sum_congr (rfl : (univ : Finset (Fin r)) = univ) fun i _ => mul_comm (Z i j) (c i)
  rw [hv]
  change f x = f (∑ i, c i • Z i)
  rw [map_sum]
  simp only [map_smul, hZ]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at h
  exact h.symm

lemma reducedRows {r : ℕ} {H : Rows} {Z : Matrix (Fin r) J ℤ}
    (hz : lifts H Z) (hi : LinearIndependent (ZMod p) (red H p).row) :
    LinearIndependent (ZMod p) (red (H * Zᵀ) p).row := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro g hg
  apply hi g
  funext j
  obtain ⟨d,hd⟩ := hz (Pi.single j 1)
  have h (i : I) : (H i j : ZMod p) =
      ∑ k : Fin r, ((H * Zᵀ) i k : ZMod p) * (d k : ZMod p) := by
    have h' := congrFun hd i
    simp only [Matrix.mulVec,dotProduct_single,mul_one] at h'
    change H i j = ∑ k, (H*Zᵀ) i k * d k at h'
    rw [h']
    push_cast
    rfl
  have he (k : Fin r) : (∑ i, g i * ((H * Zᵀ) i k : ZMod p)) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,
      red,Pi.zero_apply] using congrFun hg k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,red,Pi.zero_apply]
  simp only [h,Finset.mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by simp only [← mul_assoc, ← Finset.sum_mul,he,zero_mul]

lemma dimensions {H : Rows} (hi : LinearIndependent (ZMod p) (red H p).row) :
    Module.finrank ℤ (LinearMap.range H.mulVecLin) = 9 ∧
    Module.finrank ℤ (LinearMap.ker H.mulVecLin) = 2 := by
  obtain ⟨Z,hz⟩ := imageLifts H rfl
  have hl := (reducedRows hz hi).fintype_card_le_finrank
  have hu := (LinearMap.range H.mulVecLin).finrank_le
  have hs := H.mulVecLin.finrank_range_add_finrank_ker
  simp only [I,J,Module.finrank_pi,Fintype.card_fin] at hl hu hs
  have heq : Module.finrank ℤ (LinearMap.range H.mulVecLin) = 9 := le_antisymm hu hl
  refine ⟨heq, ?_⟩
  change Module.finrank ℤ (LinearMap.range H.mulVecLin) +
    Module.finrank ℤ (LinearMap.ker H.mulVecLin) = 11 at hs
  rw [heq] at hs
  omega

lemma kernelRows (H : Rows) (hk : Module.finrank ℤ (LinearMap.ker H.mulVecLin) = 2) :
    ∃ B : Matrix Two J ℤ, (∀ i, H *ᵥ B i = 0) ∧
      ∀ x : V, H *ᵥ x = 0 → ∃ c : Two → ℤ, x = Bᵀ *ᵥ c := by
  let f := H.mulVecLin
  let e := Module.finBasisOfFinrankEq ℤ (LinearMap.ker f) hk
  let B : Matrix Two J ℤ := fun i => (e i).val
  refine ⟨B,fun i => (e i).property,?_⟩
  intro x hx
  let y : LinearMap.ker f := ⟨x,hx⟩
  let c : Two → ℤ := fun i => e.repr y i
  refine ⟨c,?_⟩
  have h := congrArg (fun v : LinearMap.ker f => v.val) (e.sum_repr y)
  have hv : Bᵀ *ᵥ c = ∑ i, c i • B i := by
    funext j
    rw [Finset.sum_apply]
    exact Finset.sum_congr (rfl : (univ : Finset Two) = univ) fun i _ => mul_comm (B i j) (c i)
  rw [hv]
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using h.symm


abbrev Plane := Matrix Two J ℤ
def nullRows (H : Rows) (B : Plane) := ∀ i, H *ᵥ B i = 0
def spansNull (H : Rows) (B : Plane) :=
  ∀ x : V, H *ᵥ x = 0 → ∃ d : Two → ℤ, x = Bᵀ *ᵥ d

variable {H Z : Rows} {B : Plane}

lemma decompose (hz : lifts H Z) (hb : spansNull H B) (x : V) :
    ∃ (c : I → ℤ) (d : Two → ℤ), H *ᵥ x = (H * Zᵀ) *ᵥ c ∧
      x = Zᵀ *ᵥ c + Bᵀ *ᵥ d := by
  obtain ⟨c,hc⟩ := hz x
  obtain ⟨d,hd⟩ := hb (x - Zᵀ *ᵥ c) (by rw [mulVec_sub,mulVec_mulVec,← hc,sub_self])
  exact ⟨c,d,hc,by rw [← hd,add_sub_cancel]⟩

lemma goodBlock (hz : lifts H Z) (hi : LinearIndependent (ZMod p) (red H p).row) :
    IsUnit (red (H * Zᵀ) p) :=
  Matrix.linearIndependent_row_iff_isUnit.mp (reducedRows hz hi)

lemma nonzeroBlock (hz : lifts H Z) (hi : LinearIndependent (ZMod p) (red H p).row) :
    (H * Zᵀ).det ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp (goodBlock hz hi)).ne_zero
  intro he
  apply h
  change ((Int.castRingHom (ZMod p)).mapMatrix (H * Zᵀ)).det = 0
  rw [← RingHom.map_det,he,map_zero]

lemma cast_mulVec {m n : Type} [Fintype n] (A : Matrix m n ℤ) (c : n → ℤ) :
    (fun j => ((A *ᵥ c) j : ZMod p)) = red A p *ᵥ (fun j => (c j : ZMod p)) := by
  funext j
  simp [mulVec,dotProduct,red]

-- The block of lifts stays invertible modulo p. In particular every
-- modular null vector is the reduction of an integral null vector.
lemma recover (hz : lifts H Z) (hb : spansNull H B)
    (hi : LinearIndependent (ZMod p) (red H p).row) (hu : red H p *ᵥ u = 0) :
    ∃ c d : ZMod p, ∀ j, u j = c * (B 0 j : ZMod p) + d * (B 1 j : ZMod p) := by
  let x : V := fun j => (u j).val
  have hx : (fun j => (x j : ZMod p)) = u := by funext j; simp [x]
  obtain ⟨c,d,hc,he⟩ := decompose hz hb x
  have hcz : (fun j => (c j : ZMod p)) = 0 := by
    apply Matrix.mulVec_injective_of_isUnit (goodBlock hz hi)
    rw [mulVec_zero,← cast_mulVec,← hc,cast_mulVec,hx,hu]
  have hu' : u = red Bᵀ p *ᵥ (fun j => (d j : ZMod p)) := by
    rw [← hx, he]
    simp only [Pi.add_apply,Int.cast_add]
    change (fun j => ((Zᵀ *ᵥ c) j : ZMod p)) + (fun j => ((Bᵀ *ᵥ d) j : ZMod p)) = _
    rw [cast_mulVec,hcz,mulVec_zero,zero_add,cast_mulVec]
  refine ⟨d 0,d 1,fun j => ?_⟩
  rw [hu']
  simp only [mulVec,dotProduct,Two,Fin.sum_univ_two,red,transpose_apply]
  ring

abbrev T := I ⊕ Two
def order : T ≃ J := Fintype.equivOfCardEq (by simp [T,I,Two,J])

def stack (A : Rows) (B : Plane) : Matrix T T ℤ :=
  fun i j => (Matrix.fromRows A B) i (order j)

lemma stack_prod (A C : Rows) (B D : Plane) :
    stack A B * (stack C D)ᵀ =
      Matrix.fromBlocks (A*Cᵀ) (A*Dᵀ) (B*Cᵀ) (B*Dᵀ) := by
  rw [← Matrix.fromRows_mul_fromCols, ← Matrix.transpose_fromRows]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv order _ _ fun _ => rfl

lemma stack_vec (A : Rows) (B : Plane) (c : I → ℤ) (d : Two → ℤ) (j : T) :
    ((stack A B)ᵀ *ᵥ Sum.elim c d) j = (Aᵀ *ᵥ c + Bᵀ *ᵥ d) (order j) := by
  simp only [mulVec,dotProduct,transpose_apply,stack,T,Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]

lemma stack_unit (hz : lifts H Z) (hb : spansNull H B) :
    IsUnit (stack Z B)ᵀ := by
  have h (i : T) : ∃ c, (stack Z B)ᵀ *ᵥ c = Pi.single i 1 := by
    obtain ⟨c,d,_,he⟩ := decompose hz hb (Pi.single (order i) 1)
    refine ⟨Sum.elim c d,?_⟩
    funext j
    rw [stack_vec,← he]
    simp [Pi.single_apply]
  choose c hc using h
  let W : Matrix T T ℤ := fun i j => c j i
  have e : (stack Z B)ᵀ * W = 1 := by
    ext i j
    change ((stack Z B)ᵀ *ᵥ c j) i = _
    rw [hc,Matrix.one_apply,Pi.single_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_of_dvd_one ⟨W.det,by rw [← det_mul,e,det_one]⟩

lemma plane_inj (hz : lifts H Z) (hb : spansNull H B) :
    ∀ d, Bᵀ *ᵥ d = 0 → d = 0 := by
  intro d hd
  have he : (stack Z B)ᵀ *ᵥ Sum.elim 0 d = 0 := by
    funext j
    rw [stack_vec,hd,mulVec_zero,zero_add]
    rfl
  rw [← mulVec_zero (stack Z B)ᵀ] at he
  have hr := Matrix.mulVec_injective_of_isUnit (stack_unit hz hb) he
  exact funext fun j => congrFun hr (.inr j)


lemma ip_swap (x y : V) : ip x y = ip y x := by
  unfold ip
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma norm_nonneg (x : V) : 0 ≤ sqLen x :=
  Finset.sum_nonneg (s:=univ) (f:=fun j => x j * x j) fun j _ => mul_self_nonneg (x j)

lemma norm_zero {x : V} (h : sqLen x = 0) : ∀ i, x i = 0 := by
  have hz : ∀ i ∈ (univ : Finset J), x i * x i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h
  exact fun i => mul_self_eq_zero.mp (hz i (mem_univ _))

lemma length_sq (x : V) : (len x : ℤ)^2 ≤ 11 * sqLen x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℤ)) (fun i => |x i|)
  simp only [sq_abs] at h
  simpa only [one_mul,one_pow,sum_const,card_univ,J,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one,len, Nat.cast_sum,Int.natCast_natAbs,
    sqLen,ip,pow_two] using h

lemma area_nonneg (x y : V) : 0 ≤ area x y := by
  apply sub_nonneg.mpr
  simpa only [sqLen,ip,sq] using Finset.sum_mul_sq_le_sq_mul_sq univ x y

lemma mix_len (x y : V) (a b : ℤ) :
    sqLen (fun j => a*x j+b*y j) =
      a^2*sqLen x + 2*a*b*ip x y + b^2*sqLen y := by
  unfold sqLen ip
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma mix_dot (x y : V) (a b : ℤ) :
    ip x (fun j => a*x j+b*y j) = a*sqLen x + b*ip x y := by
  unfold sqLen ip
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma area_pos (hz : lifts H Z) (hb : spansNull H B) :
    0 < area (B 0) (B 1) := by
  have h (a b : ℤ) (hn : sqLen (fun j => a*B 0 j+b*B 1 j) = 0) : a = 0 ∧ b = 0 := by
    have he : Bᵀ *ᵥ ![a,b] = 0 := by
      funext j
      change (∑ i : Fin 2, B i j * (![a,b] : Fin 2 → ℤ) i) = 0
      rw [Fin.sum_univ_two]
      change B 0 j * a + B 1 j * b = 0
      rw [mul_comm _ a,mul_comm _ b]
      exact norm_zero hn j
    have h0 := plane_inj hz hb _ he
    exact ⟨congrFun h0 0,congrFun h0 1⟩
  have hn : sqLen (B 0) ≠ 0 := by
    intro h0
    have h1 := h 1 0 (by simpa using h0)
    exact one_ne_zero h1.1
  apply lt_of_le_of_ne (area_nonneg _ _)
  intro h0
  have h1 : sqLen (fun j => -ip (B 0) (B 1)*B 0 j + sqLen (B 0)*B 1 j) = 0 := by
    rw [mix_len]
    unfold area at h0
    linear_combination -sqLen (B 0) * h0
  exact hn (h _ _ h1).2

lemma gram_two (B : Plane) : (B * Bᵀ).det = area (B 0) (B 1) := by
  rw [det_fin_two]
  change sqLen (B 0) * sqLen (B 1) - ip (B 0) (B 1)*ip (B 1) (B 0) = _
  rw [ip_swap (B 1) (B 0)]
  exact congrArg (fun t => sqLen (B 0)*sqLen (B 1) - t) (sq _).symm

-- The determinant of the integral change of basis is a unit. Comparing
-- the two block products controls the kernel area without an index loss.
lemma plane_bound (hz : lifts H Z) (hn : nullRows H B) (hb : spansNull H B)
    (hi : LinearIndependent (ZMod p) (red H p).row) :
    area (B 0) (B 1) ≤ (H*Hᵀ).det := by
  have hzero : H * Bᵀ = 0 := by
    ext i j
    exact congrFun (hn j) i
  have hcross : ((stack H B) * (stack Z B)ᵀ).det =
      (H * Zᵀ).det * area (B 0) (B 1) := by
    rw [stack_prod,hzero, Matrix.det_fromBlocks_zero₁₂,gram_two]
  have hself : (stack H B).det ^2 = (H * Hᵀ).det * area (B 0) (B 1) := by
    rw [sq]
    conv_lhs => rhs; rw [← Matrix.det_transpose]
    rw [← Matrix.det_mul,stack_prod,hzero,Matrix.det_fromBlocks_zero₁₂,gram_two]
  have hu := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp (stack_unit hz hb))
  have hW : (stack Z B)ᵀ.det ^2 = 1 := by rcases hu with h|h <;> rw [h] <;> norm_num
  rw [Matrix.det_mul] at hcross
  have h2 := congrArg (fun z : ℤ => z^2) hcross
  rw [mul_pow,hW,mul_one,hself,mul_pow] at h2
  have hpos := area_pos hz hb
  have hdet := nonzeroBlock hz hi
  have hd : 1 ≤ (H * Zᵀ).det ^2 := by
    have h := sq_pos_of_ne_zero hdet
    omega
  apply le_of_mul_le_mul_right _ hpos
  rw [h2,← sq]
  exact le_mul_of_one_le_left (sq_nonneg _) hd


-- A row has at most three nonzero entries, each of magnitude at most 19.
-- The resulting trace bound and AM-GM give the required Gram determinant.
lemma row_sq (x : V) (hx : ∀ j, (x j).natAbs ≤ 19)
    (hs : (univ.filter (fun j => x j ≠ 0)).card ≤ 3) : sqLen x ≤ 1083 := by
  let S := univ.filter (fun j => x j ≠ 0)
  have he : sqLen x = ∑ j ∈ S, x j * x j := by
    symm
    apply sum_subset (filter_subset ..)
    intro j hj hne
    have hz : x j = 0 := by simpa [S] using hne
    rw [hz,zero_mul]
  have hm (j) (_ : j ∈ S) : x j * x j ≤ 361 := by
    have := hx j
    have h1 : -19 ≤ x j := by omega
    have h2 : x j ≤ 19 := by omega
    nlinarith
  rw [he]
  apply (sum_le_card_nsmul S _ _ hm).trans
  rw [nsmul_eq_mul]
  change S.card ≤ 3 at hs
  omega

lemma det_est (A : Matrix I I ℝ) (hA : A.PosSemidef) (ht : A.trace ≤ 9*1083) :
    A.det ≤ 1083^9 := by
  let z : I → ℝ := hA.isHermitian.eigenvalues
  have hz (i : I) : 0 ≤ z i := hA.eigenvalues_nonneg i
  have hs : ∑ i, z i ≤ 9*1083 := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa only [RCLike.ofReal_real_eq_id, id_eq, z] using ht
  have hd : A.det = ∏ i, z i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have hge := Real.geom_mean_le_arith_mean univ (fun _ : I => (1:ℝ)) z
    (by intro; intros;norm_num) (by simp [I]) (fun i _ => hz i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at hge
  have hcard : Fintype.card I = 9 := Fintype.card_fin 9
  rw [hcard] at hge
  have hprod : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have hu : (∏ i, z i)^(((9:ℕ):ℝ)⁻¹) ≤ 1083 := by
    apply hge.trans
    norm_num
    linarith
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hu 9
  rw [Real.rpow_inv_natCast_pow hprod (by decide : (9:ℕ) ≠ 0)] at hh
  rw [hd]
  exact hh

lemma short_bound (H : Rows)
    (hx : ∀ i j, (H i j).natAbs ≤ 19)
    (hs : ∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ 3) :
    (H * Hᵀ).det ≤ 1083^9 := by
  let A := H.map (Int.castRingHom ℝ)
  have hn : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have h (i : I) (_ : i ∈ univ) : (A * Aᵀ) i i ≤ 1083 := by
    have he : (A * Aᵀ) i i = (sqLen (H i) : ℝ) := by
      simp [A,Matrix.mul_apply,sqLen,ip]
    rw [he]
    exact_mod_cast row_sq (H i) (hx i) (hs i)
  have ht : (A * Aᵀ).trace ≤ 9*1083 := by
    have Hs := sum_le_card_nsmul univ _ 1083 h
    simpa [I,Matrix.trace] using Hs
  have he : ((H * Hᵀ).det : ℝ) = (A * Aᵀ).det := by
    rw [Int.cast_det]
    change ((H * Hᵀ).map (Int.castRingHom ℝ)).det = _
    rw [Matrix.map_mul]
    rfl
  have hb := det_est _ hn ht
  rw [← he] at hb
  exact_mod_cast hb

def blend (x y : V) (a b : ℤ) : V := fun j => a*x j + b*y j

lemma area_blend (x y : V) (a b c d : ℤ) :
    area (blend x y a b) (blend x y c d) = (a*d-b*c)^2 * area x y := by
  have he : ip (blend x y a b) (blend x y c d) =
      a*c*sqLen x + (a*d+b*c)*ip x y + b*d*sqLen y := by
    unfold blend sqLen ip
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold area
  rw [he]
  unfold blend
  rw [mix_len,mix_len]
  ring

def onLine (u : J → ZMod p) (x : V) : Prop := ∃ z : ZMod p, ∀ j, (x j : ZMod p) = z * u j

lemma line_blend {x y : V} (hx : onLine u x) (hy : onLine u y) (a b : ℤ) :
    onLine u (blend x y a b) := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  refine ⟨a*c+b*d,fun j => ?_⟩
  unfold blend
  push_cast
  rw [hc j,hd j]
  ring

-- The residue condition restricts the plane by an index of p. Exhibiting
-- two vectors of that index suffices for the reduction argument.
lemma initial {x y : V} (hu : ∀ j, u j ≠ 0)
    (hr : ∃ c d : ZMod p, ∀ j, u j = c*(x j : ZMod p) + d*(y j : ZMod p)) :
    ∃ a b : V, onLine u a ∧ onLine u b ∧ area a b = (p:ℤ)^2 * area x y := by
  obtain ⟨c,d,h⟩ := hr
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro he
      exact hu 0 (by simpa [hc,he] using h 0)
    refine ⟨blend x y 0 1,blend x y (p:ℤ) 0,⟨d⁻¹,?_⟩,⟨0,?_⟩,?_⟩
    · intro j
      rw [h j]
      simp [blend,hc,hd]
    · intro j
      simp [blend]
    · rw [area_blend];ring
  · let t := (d/c).val
    have ht : (t : ZMod p) = d/c := ZMod.natCast_zmod_val _
    refine ⟨blend x y 1 t,blend x y 0 p,⟨c⁻¹,?_⟩,⟨0,?_⟩,?_⟩
    · intro j
      unfold blend
      push_cast
      rw [ht,h j]
      field_simp
    · intro j
      simp [blend]
    · rw [area_blend];ring

lemma area_left_pos {x y : V} (h : 0 < area x y) : 0 < sqLen x := by
  by_contra! hx
  have h0 := le_antisymm hx (norm_nonneg x)
  unfold area at h
  rw [h0, zero_mul] at h
  linarith [sq_nonneg (ip x y)]

lemma area_swap (x y : V) : area x y = area y x := by
  unfold area
  rw [ip_swap x y,mul_comm]

lemma nearest (b m : ℤ) (hm : 0 < m) : ∃ q : ℤ, |2*(b - q*m)| ≤ m := by
  have hr := Int.emod_nonneg b hm.ne'
  have hs := Int.emod_lt_of_pos b hm
  have he := Int.ediv_mul_add_emod b m
  by_cases h : 2 * (b % m) ≤ m
  · exact ⟨b / m,by rw [abs_le];constructor <;> omega⟩
  · refine ⟨b / m + 1, ?_⟩
    rw [abs_le,add_mul,one_mul]
    constructor <;> omega

-- Among pairs with fixed positive squared area, minimize the first norm.
-- Subtracting a nearest multiple bounds the mixed inner product by half
-- that norm squared. Swapping the residual with the first vector is allowed.
lemma reduce_pair {x y : V} (hx : onLine u x) (hy : onLine u y) (h : 0 < area x y) :
    ∃ a : V, onLine u a ∧ 0 < sqLen a ∧ 3*sqLen a^2 ≤ 4*area x y := by
  classical
  let P := fun n : ℕ => ∃ a b : V,
    onLine u a ∧ onLine u b ∧ area a b = area x y ∧ (n : ℤ) = sqLen a
  have he : ∃ n, P n :=
    ⟨(sqLen x).toNat,x,y,hx,hy,rfl,Int.toNat_of_nonneg (norm_nonneg x)⟩
  obtain ⟨a,b,ha,hb,hab,hmin⟩ := Nat.find_spec he
  have hp : 0 < sqLen a := area_left_pos (hab.symm ▸ h)
  obtain ⟨q,hq⟩ := nearest (ip a b) (sqLen a) hp
  let w := blend a b (-q) 1
  have hw := line_blend ha hb (-q) 1
  have hwA : area a w = area x y := by
    have hid : blend a b 1 0 = a := by funext i;simp [blend]
    have hc := area_blend a b 1 0 (-q) 1
    rw [hid] at hc
    simpa [w,hab] using hc
  have hle : sqLen a ≤ sqLen w := by
    have hd : P (sqLen w).toNat :=
      ⟨w,a,hw,ha,(area_swap w a).trans hwA,Int.toNat_of_nonneg (norm_nonneg w)⟩
    have hh := Nat.find_min' he hd
    have := norm_nonneg w
    omega
  have hu : |2*ip a w| ≤ sqLen a := by
    unfold w blend
    rw [mix_dot]
    rw [show -q*sqLen a + 1*ip a b = ip a b - q*sqLen a by ring]
    exact hq
  refine ⟨a,ha,hp,?_⟩
  rw [← hwA]
  unfold area
  have hsq := sq_le_sq.mpr (show |2*ip a w| ≤ |sqLen a| by rw [abs_of_pos hp];exact hu)
  linarith only [mul_le_mul_of_nonneg_left hle hp.le,hsq]


lemma zero_reduction {a : V} (ha : 0 < sqLen a) (h : ∀ j, (a j : ZMod p) = 0) :
    (p:ℤ)^2 ≤ sqLen a := by
  have he : ∃ j, a j ≠ 0 := by
    by_contra! hz
    simp [sqLen,ip,hz] at ha
  obtain ⟨j,hj⟩ := he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (a j) p).mp (h j)
  have hp : p ≤ (a j).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natCast_dvd.mp hd)
  have ht : (p : ℤ) ≤ |a j| := by rw [Int.abs_eq_natAbs];exact_mod_cast hp
  have hsq := pow_le_pow_left₀ (Int.natCast_nonneg p) ht 2
  rw [sq_abs,sq (a j)] at hsq
  exact hsq.trans (single_le_sum (f := fun i => a i * a i)
    (fun _ _ => mul_self_nonneg _) (mem_univ j))

lemma large (hp : cutoff < p) (hu : ∀ j, u j ≠ 0)
    (H : Rows) (hi : LinearIndependent (ZMod p) (red H p).row)
    (hx : ∀ i j, (H i j).natAbs ≤ 19)
    (hs : ∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ 3)
    (he : red H p *ᵥ u = 0) : goal u := by
  obtain ⟨h1,h2⟩ := dimensions hi
  obtain ⟨Z,hz⟩ := imageLifts H h1
  obtain ⟨B,hn,hb⟩ := kernelRows H h2
  have hA := area_pos hz hb
  have hB := (plane_bound hz hn hb hi).trans (short_bound H hx hs)
  obtain ⟨x,y,hx',hy',hxy⟩ := initial hu (recover hz hb hi he)
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hxy0 : 0 < area x y := by rw [hxy];positivity
  obtain ⟨a,⟨c,hc⟩,ha,hred⟩ := reduce_pair hx' hy' hxy0
  have hnorm : sqLen a ≤ (cutoff : ℤ) * p := by
    rw [hxy] at hred
    have hnum : 4*(1083:ℤ)^9 = 3 * (cutoff:ℤ)^2 := by norm_num [cutoff]
    have heq : 3*sqLen a^2 ≤ 3 * ((cutoff:ℤ)*p)^2 := by
      calc
        _ ≤ 4*((p:ℤ)^2 * area (B 0) (B 1)) := hred
        _ ≤ 4*((p:ℤ)^2 * 1083^9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) (by norm_num)
        _ = _ := by linear_combination (p:ℤ)^2 * hnum
    have hr : 0 ≤ (cutoff:ℤ)*p := by positivity
    nlinarith only [heq,hr,ha]
  have hc0 : c ≠ 0 := by
    intro h0
    have hlow := zero_reduction (p:=p) ha (fun j => by rw [hc,h0,zero_mul])
    have hp' : (cutoff:ℤ) < p := by exact_mod_cast hp
    nlinarith only [hlow, hnorm,mul_lt_mul_of_pos_right hp' hp0]
  apply finish hc0 hu hc
  have hlen : (len a:ℤ)^2 ≤ (bound:ℤ)*p := by
    apply (length_sq a).trans
    have hx₀ : 11*(cutoff:ℤ) = (bound:ℤ) := by norm_num [cutoff,bound]
    rw [← hx₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm (by norm_num)
  exact_mod_cast hlen

end ShortUnit
end

theorem Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound : (by
  classical
  exact ∀ (p : ℕ) (hprime : p.Prime), 10 ^ 12 ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
          (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
          (∑ j, (h i j : ZMod p) * u j) = 0
      shortRows →
        ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
          (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
          (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p) := by
  classical
  intro p hp hbig u hu shortRows hrows
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p ≤ ShortUnit.cutoff
  · exact ShortUnit.small (by omega) h hu
  obtain ⟨r,hi,hr⟩ := hrows
  exact ShortUnit.large (lt_of_not_ge h) hu (r : ShortUnit.Rows) hi
    (fun i => (hr i).1) (fun i => (hr i).2.1) (funext fun i => (hr i).2.2)
