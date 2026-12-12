import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Means

noncomputable section
namespace ShortDensity
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {v : Speeds} {f g : Times} {H : ℕ} {S T : Finset I} {i j k : I}

-- Remove a minimal set of coordinates detecting the entire short-relation
-- space. Every removed coordinate gives one row on its union with the base.
def castRow (u : Row) : RatRow := fun i => (u i : ℚ)
def W (v : Speeds) (H : ℕ) := Submodule.span ℚ (castRow ''
  {u : Row | (∀ i, (u i).natAbs ≤ H) ∧ freq v u = 0})
def free (v : Speeds) (H : ℕ) (S : Finset I) :=
  ∀ r ∈ W v H, (∀ j, j ∉ S → r j = 0) → ∀ j, r j = 0

lemma Wzero {r : RatRow} (hr : r ∈ W v H) : (∑ i, (r i : ℝ) * v i) = 0 := by
  unfold W at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    simpa [castRow,freq] using (show freq v u = 0 from hu.2)
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul,sum_add_distrib,ha,hb]
  | smul c a _ ha => simp [mul_assoc,← Finset.mul_sum,ha]

lemma short_mem {u : Row} (hu : box H S u) (h : freq v u = 0) :
    castRow u ∈ W v H := Submodule.subset_span ⟨u,⟨hu.1,h⟩,rfl⟩

lemma free.alone (h : free v H S) : alone v H S := by
  intro u hu hf j
  have he := h _ (short_mem hu hf) (fun k hk => by simp [castRow,hu.2 k hk]) j
  simpa [castRow,freq] using he

structure Link (v : Speeds) (H : ℕ) (S : Finset I) (i : I) where
  row : RatRow
  mem : row ∈ W v H
  out : i ∉ S
  nz : row i ≠ 0
  supp : ∀ j, j ∉ insert i S → row j = 0
  base : free v H S

lemma chooseFree (v : Speeds) (H : ℕ) :
    ∃ S, free v H S ∧ ∀ i ∈ Sᶜ, Nonempty (Link v H S i) := by
  classical
  let A : Finset (Finset I) := univ.filter (free v H)
  have hne : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, fun r _ hs j => hs j (notMem_empty _)⟩⟩
  obtain ⟨S,hs,hmax⟩ := A.exists_max_image Finset.card hne
  have hf := (mem_filter.mp hs).2
  refine ⟨S,hf,?_⟩
  intro i hi
  have ho := mem_compl.mp hi
  have hx : ¬ free v H (insert i S) := by
    intro he
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [card_insert_of_notMem ho] at h
    omega
  unfold free at hx
  push Not at hx
  obtain ⟨r,hr,hr',j,hj⟩ := hx
  refine ⟨⟨r,hr,ho,?_,hr',hf⟩⟩
  intro he
  apply hj
  apply hf _ hr _ j
  intro k hk
  by_cases hh : k = i
  · exact hh.symm ▸ he
  · exact hr' k (by simp [hk,hh])

lemma removed_count (L : ∀ i ∈ Sᶜ, Link v H S i) :
    Sᶜ.card ≤ Module.finrank ℚ (W v H) := by
  let b : (↥Sᶜ) → ↥(W v H) := fun i => ⟨(L i i.property).row,(L i i.property).mem⟩
  have hb : LinearIndependent ℚ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    have hh := congrArg (fun w : ↥(W v H) => w.val i.val) he
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at hh
    rw [Finset.sum_eq_single i] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (L i i.property).nz
    · intro j _ hji
      have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
      have ho := mem_compl.mp i.property
      have ht := (L j j.property).supp i.val (by simp [hne,ho])
      exact mul_eq_zero_of_right _ ht
    · simp
  simpa only [Fintype.card_coe] using hb.fintype_card_le_finrank

namespace Link
variable (L : Link v H S i)

lemma partner (hv : v i ≠ 0) : ∃ j ∈ S, L.row j ≠ 0 := by
  by_contra! h
  have he := Wzero L.mem
  rw [sum_eq_single i] at he
  · exact (mul_ne_zero (by exact_mod_cast L.nz : (L.row i : ℝ) ≠ 0) hv) he
  · intro l _ hli
    by_cases hl : l ∈ S
    · simp [h _ hl]
    · simp [L.supp l (by simp [hli,hl])]
  · simp

lemma prop {u : Row} (hu : box H (insert i S) u) (hf : freq v u = 0) (j : I) :
    L.row i * (u j : ℚ) = (u i : ℚ) * L.row j := by
  let r := L.row i • castRow u - (u i : ℚ) • L.row
  have hm : r ∈ W v H := (W v H).sub_mem ((W v H).smul_mem _ (short_mem hu hf))
    ((W v H).smul_mem _ L.mem)
  have h0 : ∀ k, k ∉ S → r k = 0 := by
    intro k hk
    by_cases hki : k = i
    · subst k; simp [r,castRow,mul_comm]
    have ho : k ∉ insert i S := by simp [hk,hki]
    simp [r,castRow,hu.2 k ho,L.supp k ho]
  exact sub_eq_zero.mp (L.base r hm h0 j)

lemma without {T : Finset I} (hs : T ⊆ insert i S) (hj : L.row j ≠ 0) (hn : j ∉ T) :
    alone v H T := by
  intro u hu hf l
  have he := L.prop (hu.mono hs) hf j
  rw [hu.2 j hn,Int.cast_zero,mul_zero] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_right hj
  have hl := L.prop (hu.mono hs) hf l
  rw [hi,zero_mul] at hl
  exact_mod_cast (mul_eq_zero.mp hl).resolve_left L.nz

lemma swap (hj : L.row j ≠ 0) (hij : i ≠ j) : alone v H (insert i (S.erase j)) :=
  L.without (insert_subset_insert i (erase_subset ..)) hj (by simp [Ne.symm hij])

lemma separate {A B : Finset I} (hd : Disjoint A B) (hsub : A ∪ B ⊆ insert i S)
    (hz : ∀ l ∈ A, L.row l = 0) : splitFreq v H A B := by
  refine ⟨hd,?_⟩
  intro u hu hf l hl
  have he := L.prop (hu.mono hsub) hf l
  rw [hz l hl,mul_zero] at he
  exact_mod_cast (mul_eq_zero.mp he).resolve_left L.nz

end Link

variable {a : Speeds} {e : ℝ}

-- Dirichlet's box argument at each time gives a joint return on one of 400
-- dilates. A positive dilation leaves the limiting time mean unchanged.
def cell (x : ℝ) : Fin 20 :=
  ⟨⌊20 * Int.fract x⌋.toNat, by
    have h : ⌊20 * Int.fract x⌋ < (20 : ℤ) := Int.floor_lt.mpr (by
      push_cast; linarith [Int.fract_lt_one x])
    omega⟩

lemma cell_close {x y : ℝ} (he : cell x = cell y) : bad (x-y) := by
  have h0 (w : ℝ) : 0 ≤ ⌊20 * Int.fract w⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have heq : ⌊20 * Int.fract x⌋ = ⌊20 * Int.fract y⌋ := by
    have hh := congrArg Fin.val he
    dsimp only [cell] at hh
    have := h0 x
    have := h0 y
    omega
  have hy := Int.floor_le (20 * Int.fract y)
  have hy' := Int.lt_floor_add_one (20 * Int.fract y)
  rw [← heq] at hy hy'
  have hx := Int.floor_le (20 * Int.fract x)
  have hx' := Int.lt_floor_add_one (20 * Int.fract x)
  have h : |Int.fract x - Int.fract y| ≤ 1/20 := by rw [abs_le];constructor <;> linarith
  apply (bad_iff _).mpr
  refine ⟨⌊x⌋-⌊y⌋,?_⟩
  unfold Int.fract at h
  rw [Int.cast_sub,show x-y-((⌊x⌋:ℝ)-⌊y⌋)=x-⌊x⌋-(y-⌊y⌋) by ring]
  exact h

lemma joint_return (v : Speeds) (i j : I) (t : ℝ) :
    ∃ l : Fin 400, bad ((((l.val+1:ℕ):ℝ)*t)*v i) ∧ bad ((((l.val+1:ℕ):ℝ)*t)*v j) := by
  let F (x : Fin 401) := (cell ((x.val:ℝ)*t*v i),cell ((x.val:ℝ)*t*v j))
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp)
  obtain ⟨x,y,hxy,h⟩ : ∃ x y : Fin 401, y < x ∧ F x = F y := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨y,x,h,he.symm⟩
    · exact ⟨x,y,h,he⟩
  let l : Fin 400 := ⟨x.val-y.val-1,by omega⟩
  have eq : ((l.val+1:ℕ):ℝ) = (x.val:ℝ) - y.val := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show l.val+1+y.val=x.val by dsimp [l];omega)
  refine ⟨l,?_⟩
  rw [eq,sub_mul,sub_mul,sub_mul]
  exact ⟨cell_close (congrArg Prod.fst h),cell_close (congrArg Prod.snd h)⟩

lemma two_return (D : Data v 0 H e) (hne : i ≠ j) :
    1/400 - 2*e ≤ M ((D i).V * (D j).V) := by
  let f := (D i).V * (D j).V + (D i).Q + (D j).Q
  have hi := (D i).bv
  have hj := (D j).bv
  have hr := (hi.mul hj (by simp [hne])).reg
  have h₁ := rAdd hr (D i).bq.reg
  have h₂ := rAdd h₁.1 (D j).bq.reg
  have hf : regular f := h₂.1
  have hnm (t) : 0 ≤ f t := by
    exact add_nonneg (add_nonneg (mul_nonneg ((D i).lo t) ((D j).lo t)) ((D i).cost t))
      ((D j).cost t)
  have ht (t) (hb : bad (t*v i)) (hc : bad (t*v j)) : 1 ≤ f t := by
    have hbi := (D i).inside t (by simpa using hb)
    have hbj := (D j).inside t (by simpa using hc)
    change 1 ≤ (D i).V t * (D j).V t + (D i).Q t + (D j).Q t
    nlinarith only [hbi,hbj,mul_nonneg (sub_nonneg.mpr ((D i).hi t)) (sub_nonneg.mpr ((D j).hi t))]
  let F := fun (l : Fin 400) t => f (((l.val+1:ℕ):ℝ) * t)
  have hF (l : Fin 400) : regular (F l) ∧ M (F l) = M f := rStretch hf (by positivity)
  have hsum := rSum univ F (fun i _ => (hF i).1)
  have hlow : M 1 ≤ M (∑ l, F l) := by
    apply monoM rOne hsum.1
    intro t
    obtain ⟨l,ha,hb⟩ := joint_return v i j t
    rw [Finset.sum_apply]
    exact (ht _ ha hb).trans (single_le_sum (f := fun z => F z t)
      (fun _ _ => hnm _) (mem_univ l))
  rw [mOne,hsum.2] at hlow
  have hc : (∑ l, M (F l)) = 400 * M f := by
    simp only [fun l => (hF l).2, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hc] at hlow
  unfold f at hlow
  rw [h₂.2,h₁.2,(D i).mq,(D j).mq] at hlow
  linarith

-- A missing first harmonic bounds a triple intersection using just its
-- opposite pair and the first cosine. A second argument treats signed sums.
def hasOne (v : Speeds) (H : ℕ) (S : Finset I) (i : I) :=
  ∃ u, box H S u ∧ freq v u = 0 ∧ u i = 1

lemma baseCos (v : Speeds) (i : I) (hh : 1 ≤ H) :
    Band v H {i} (wave (v i) 0) := by
  have h := Band.cos (v := v) (point i 1) (box_point (H:=H) i (by simpa using hh)) 0
  simpa only [freq_point,Int.cast_one,one_mul] using h

lemma no_first (hh : 1 ≤ H) (hi : i ∉ S)
    (hn : ¬ hasOne v H (insert i S) i) (hf : Band v H S f) :
    M (wave (v i) 0 * f) = 0 := by
  have hw := baseCos v i hh
  have hd : Disjoint ({i} : Finset I) S := disjoint_singleton_left.mpr hi
  have hnz (u : Row) (hu : box H S u) : v i + freq v u ≠ 0 := by
    intro hz
    apply hn
    refine ⟨point i 1 + u, ?_, ?_, ?_⟩
    · simpa only [singleton_union] using ((box_point (H:=H) i (by simpa using hh)).add hu hd)
    · simpa only [freq_add,freq_point,Int.cast_one,one_mul] using
        (show freq v (point i 1 + u) = 0 by simp [freq_add,freq_point,hz])
    · simp [point,hu.2 _ hi]
  induction hf with
  | plus ha hb ih ik =>
    rw [mul_add,(rAdd (hw.mul ha hd).reg (hw.mul hb hd).reg).2,ih,ik,add_zero]
  | scale c ha ih =>
    rw [mul_smul_comm,(rScale _ (hw.mul ha hd).reg).2,ih,mul_zero]
  | cos u hu a =>
    have he := hnz _ hu.neg
    rw [freq_neg] at he
    rw [meanWaveMul,ite_eq_right (hnz _ hu),ite_eq_right he]
    norm_num

lemma wave_near {u t : ℝ} (h : bad (t*u)) : 1/2 ≤ wave u 0 t := by
  obtain ⟨z,hz⟩ := (bad_iff _).mp h
  have he : wave u 0 t = Real.cos ((t*u - z) * (2*Real.pi)) := by
    unfold wave
    rw [sub_mul, Real.cos_sub_int_mul_two_pi]
    congr 1
    ring
  have hle : |(t*u - z) * (2*Real.pi)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg (t*u - (z:ℝ))]
  rw [he]
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  have hsq := sq_le_sq.mpr (show |(t*u - z) * (2*Real.pi)| ≤ |(1:ℝ)| by simpa only [abs_one] using hle)
  linarith

lemma missing_triple (D : Data v 0 H (1/6600)) (hh : 1 ≤ H)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ha : alone v H {j,k})
    (hn : ¬ hasOne v H {i,j,k} i) :
    M ((D i).V * ((D j).V * (D k).V)) ≤ 1/100 - 9/20000 := by
  let P := (D j).V * (D k).V
  let w := wave (v i) 0
  have hp : Band v H {j,k} P := by
    simpa only [singleton_union] using ((D j).bv.mul (D k).bv (by simp [hjk]))
  have hw : Band v H {i} w := baseCos v i hh
  have hd : Disjoint ({i} : Finset I) {j,k} := by simp [hij,hik]
  have hm : M P = 1/100 := by
    unfold P
    rw [factor_alone (D j).bv (D k).bv (by simp [hjk]) (by simpa only [singleton_union]),(D j).mv,(D k).mv]
    norm_num
  have hw0 : M (w*P) = 0 := no_first hh (by simp [hij,hik]) hn hp
  have h1 := rAdd hp.reg (hw.mul hp hd).reg
  have h2 := rScale (2/3) h1.1
  have h3 := rAdd h2.1 (D i).bq.reg
  refine le_trans (monoM ((D i).bv.mul hp hd).reg h3.1 ?_) ?_
  · intro t
    have hp0 : 0 ≤ P t := mul_nonneg ((D j).lo t) ((D k).lo t)
    have hp1 : P t ≤ 1 := (mul_le_mul_of_nonneg_right ((D j).hi t) ((D k).lo t)).trans
      (by simpa using (D k).hi t)
    have hV : (D i).V t ≤ 2/3 * (1+w t) + (D i).Q t := by
      by_cases h : bad (t*v i)
      · have hl : 1/2 ≤ w t := wave_near h
        linarith only [hl,(D i).hi t,(D i).cost t]
      · have hl : -1 ≤ w t := Real.neg_one_le_cos _
        have hz := (D i).outside t (by simpa using h)
        linarith only [hl,hz]
    change (D i).V t * P t ≤ 2/3 * (P t + w t * P t) + (D i).Q t
    linarith only [mul_le_mul_of_nonneg_right hV hp0,mul_le_mul_of_nonneg_left hp1 ((D i).cost t)]
  · rw [h3.2,h2.2,h1.2,hw0,hm,(D i).mq]
    norm_num

def signedUnit (u : ℤ) := u = 1 ∨ u = -1
def start (u : ℤ) : ℝ := if u = 1 then 3 / 110 else -1 / 20
def smallArc (u : ℤ) (x : ℝ) := Int.fract (x - start u) ≤ 1 / 44

lemma smallInfo {u : ℤ} (hu : signedUnit u) {x : ℝ} (hx : smallArc u x) :
    bad x ∧ ∃ z : ℤ, 3/110 ≤ (u : ℝ)*(x-z) ∧ (u : ℝ)*(x-z) ≤ 1/20 := by
  let z := ⌊x - start u⌋
  have hlo : 0 ≤ x - start u - (z : ℝ) := Int.fract_nonneg _
  have hhi : x - start u - (z : ℝ) ≤ 1 / 44 := hx
  refine ⟨(bad_iff x).mpr ⟨z,?_⟩,z,?_⟩
  · rw [abs_le]
    rcases hu with h|h <;> norm_num [start,h] at hlo hhi <;> constructor <;> linarith
  · rcases hu with h|h <;> norm_num [start,h] at hlo hhi ⊢ <;> constructor <;> linarith

lemma force_out {u w r : ℤ} (hu : signedUnit u) (hw : signedUnit w) (hr : signedUnit r)
    {x y z : ℝ} (he : (u : ℝ)*x + (w : ℝ)*y + (r : ℝ)*z = 0)
    (hx : smallArc u x) (hy : smallArc w y) : ¬ bad z := by
  intro hz
  obtain ⟨l,h1,h2⟩ := (smallInfo hu hx).2
  obtain ⟨m,h3,h4⟩ := (smallInfo hw hy).2
  obtain ⟨n,hn⟩ := (bad_iff _).mp hz
  have hn' : |(r : ℝ)*(z-n)| ≤ 1/20 := by
    rw [abs_mul]; rcases hr with h|h <;> simpa [h] using hn
  rw [abs_le] at hn'
  have hlo : (-1:ℤ) < u*l+w*m+r*n := by
    have h : (-1:ℝ) < (u:ℝ)*l+(w:ℝ)*m+(r:ℝ)*n := by linarith
    exact_mod_cast h
  have hhi : u*l+w*m+r*n < (0:ℤ) := by
    have h : (u:ℝ)*l+(w:ℝ)*m+(r:ℝ)*n < 0 := by linarith
    exact_mod_cast h
  omega

lemma getSmall (ar : ArcHyp) (hv : v i ≠ 0) (u : ℤ) :
    Nonempty (Patch v 6798 i (fun t => smallArc u (t*v i)) (1/44) (1/6600)) := by
  have h := patches (H:=6798) (n:=6600) (K:=150) ar hv 0 (start u)
    (by decide) (by decide) (by decide)
  have hr : (150:ℝ) / 6600 = 1/44 := by norm_num
  simpa only [add_zero,hr,Nat.cast_ofNat,smallArc] using h

lemma lower_patch {α β γ x y A B C : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hc : 0 ≤ γ) (hc' : γ ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : x ≤ A ∨ y ≤ B ∨ (1-α ≤ A ∧ 1-β ≤ B ∧ γ ≤ C)) :
    x*y - ((A+C)*y+B*x) ≤ α*β*(1-γ) := by
  have hP := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc')
  have hCy := mul_nonneg hC hy
  have hAy := mul_nonneg hA hy
  have hBx := mul_nonneg hB hx
  rcases h with h | h | ⟨h1,h2,h3⟩
  · linarith only [mul_le_mul_of_nonneg_right h hy,hCy,hBx,hP]
  · linarith only [mul_le_mul_of_nonneg_left h hx,hCy,hAy,hP]
  have hab : α*β ≤ 1 := (mul_le_mul_of_nonneg_right ha' hb).trans (by simpa using hb')
  have hsum : 1 ≤ α*β*(1-γ) + A+B+C := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
      mul_le_mul_of_nonneg_right hab hc,h1,h2,h3]
  have hxy := mul_nonneg hx hy
  have hxy1 : x*y ≤ 1 := (mul_le_mul_of_nonneg_right hx' hy).trans (by simpa using hy')
  linarith only [mul_le_mul_of_nonneg_right hsum hxy,mul_le_mul_of_nonneg_left hxy1 hP,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy hx') (add_nonneg hA hC),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx hy') hB]

lemma signed_triple (ar : ArcHyp) (hv : ∀ i, v i ≠ 0) (D : Data v 0 6798 (1/6600))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (aij : alone v 6798 {i,j}) (ajk : alone v 6798 {j,k})
    {u w r : ℤ} (hu : signedUnit u) (hw : signedUnit w) (hr : signedUnit r)
    (hs : (u : ℝ)*v i + (w : ℝ)*v j + (r : ℝ)*v k = 0) :
    9/20000 ≤ M ((D i).V * (D j).V * (1-(D k).V)) := by
  obtain ⟨X⟩ := getSmall ar (hv i) u
  obtain ⟨Y⟩ := getSmall ar (hv j) w
  let A := X.Q + (D i).Q
  let B := Y.Q + (D j).Q
  have bA := X.bq.plus (D i).bq
  have bB := Y.bq.plus (D j).bq
  have dij : Disjoint ({i} : Finset I) {j} := by simp [hij]
  have dkj : Disjoint ({k} : Finset I) {j} := by simp [Ne.symm hjk]
  have bXY := X.bv.mul Y.bv dij
  have bAY := bA.mul Y.bv dij
  have bCY := (D k).bq.mul Y.bv dkj
  have bBX := bB.mul X.bv dij.symm
  have h₁ := rAdd bAY.reg bCY.reg
  have h₂ := rAdd h₁.1 bBX.reg
  have h₃ := rSub bXY.reg h₂.1
  have h₄ := ((D i).bv.mul (D j).bv dij).mul (Band.one.sub (D k).bv)
    (by simp [Ne.symm hik,Ne.symm hjk])
  refine le_trans ?_ (monoM h₃.1 h₄.reg ?_)
  · rw [h₃.2,h₂.2,h₁.2,factor_alone X.bv Y.bv dij (by simpa only [singleton_union]),
      factor_alone bA Y.bv dij (by simpa only [singleton_union]),
      factor_alone (D k).bq Y.bv dkj (by rwa [union_comm,singleton_union]),
      factor_alone bB X.bv dij.symm (by rwa [union_comm,singleton_union]),
      (rAdd X.bq.reg (D i).bq.reg).2,(rAdd Y.bq.reg (D j).bq.reg).2,
      X.mq,Y.mq,X.mv,Y.mv,(D i).mq,(D j).mq,(D k).mq]
    norm_num
  · intro t
    change X.V t * Y.V t - (A t*Y.V t+(D k).Q t*Y.V t+B t*X.V t) ≤
      (D i).V t * (D j).V t * (1-(D k).V t)
    rw [← add_mul]
    refine lower_patch ((D i).lo _) ((D i).hi _) ((D j).lo _) ((D j).hi _)
      ((D k).lo _) ((D k).hi _) (X.lo _) (X.hi _) (Y.lo _) (Y.hi _)
      (add_nonneg (X.cost _) ((D i).cost _)) (add_nonneg (Y.cost _) ((D j).cost _))
      ((D k).cost _) ?_
    by_cases hx : smallArc u (t*v i)
    · by_cases hy : smallArc w (t*v j)
      · refine Or.inr (Or.inr ⟨?_,?_,?_⟩)
        · exact le_add_of_nonneg_of_le (X.cost _) ((D i).inside t (by simpa using (smallInfo hu hx).1))
        · exact le_add_of_nonneg_of_le (Y.cost _) ((D j).inside t (by simpa using (smallInfo hw hy).1))
        · apply (D k).outside
          simp only [Pi.zero_apply,add_zero]
          exact force_out hu hw hr (by linarith only [congrArg (fun z => t*z) hs]) hx hy
      · exact Or.inr (Or.inl (le_add_of_le_of_nonneg (Y.outside t hy) ((D j).cost _)))
    · exact Or.inl (le_add_of_le_of_nonneg (X.outside t hx) ((D i).cost _))


lemma Link.unit_coeff (L : Link v H S i) {T : Finset I} (hT : T ⊆ insert i S)
    {u : Row} (hu : box H T u) (hf : freq v u = 0) (hi : u i = 1)
    (hj : hasOne v H T j) : signedUnit (u j) := by
  obtain ⟨w,hw,hf',hwj⟩ := hj
  have h₁ := L.prop (hu.mono hT) hf j
  have h₂ := L.prop (hw.mono hT) hf' j
  rw [hi, Int.cast_one,one_mul] at h₁
  rw [hwj,Int.cast_one,mul_one,← h₁] at h₂
  have he : (u j : ℚ) * w i = 1 := by
    apply mul_left_cancel₀ L.nz
    rw [mul_one]
    linear_combination -h₂
  exact Int.eq_one_or_neg_one_of_mul_eq_one (v := w i) (by exact_mod_cast he)

lemma three_freq {u : Row} (hu : box H {i,j,k} u) (hf : freq v u = 0)
    (hi : i ≠ j) (hk : i ≠ k) (hj : j ≠ k) :
    (u i : ℝ)*v i + (u j : ℝ)*v j + (u k : ℝ)*v k = 0 := by
  unfold freq at hf
  rw [← sum_subset (s₁ := ({i,j,k} : Finset I)) (subset_univ _)
    (fun l _ hl => by rw [hu.2 l hl];simp)] at hf
  simpa [hi,hk,hj,add_assoc] using hf

lemma three_return (ar : ArcHyp) (hv : ∀ i, v i ≠ 0) (D : Data v 0 6798 (1/6600))
    (L : Link v 6798 S i) (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k)
    (nj : L.row j ≠ 0) (nk : L.row k ≠ 0) :
    9/20000 ≤ M ((D i).V * (D j).V * (1-(D k).V)) := by
  have hij : i ≠ j := fun h => L.out (h.symm ▸ hj)
  have hik : i ≠ k := fun h => L.out (h.symm ▸ hk)
  have hs : ({i,j,k} : Finset I) ⊆ insert i S := by
    intro l hl; simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp_all only [mem_insert,true_or,or_true,eq_self]
  have ajk : alone v 6798 {j,k} := L.base.alone.mono (insert_subset hj (singleton_subset_iff.mpr hk))
  have aij : alone v 6798 {i,j} := L.without (insert_subset_insert i (singleton_subset_iff.mpr hj)) nk (by simp [Ne.symm hik,Ne.symm hjk])
  have aik : alone v 6798 {i,k} := L.without (insert_subset_insert i (singleton_subset_iff.mpr hk)) nj (by simp [Ne.symm hij,hjk])
  have dij : Disjoint ({i} : Finset I) {j} := by simp [hij]
  have hP := (D i).bv.mul (D j).bv dij
  have hT := hP.mul (D k).bv (by simp [Ne.symm hik,Ne.symm hjk])
  have hm : M ((D i).V * (D j).V) = 1/100 := by
    rw [factor_alone (D i).bv (D j).bv dij (by simpa only [singleton_union]),
      (D i).mv,(D j).mv]
    norm_num
  have finish (hle : M ((D i).V * (D j).V * (D k).V) ≤ 1/100 - 9/20000) :
      9/20000 ≤ M ((D i).V * (D j).V * (1-(D k).V)) := by
    rw [mul_sub,mul_one,(rSub hP.reg hT.reg).2,hm]
    linarith only [hle]
  by_cases hx : hasOne v 6798 {i,j,k} i
  · by_cases hy : hasOne v 6798 {i,j,k} j
    · by_cases hz : hasOne v 6798 {i,j,k} k
      · obtain ⟨u,hu,hf,hui⟩ := hx
        exact signed_triple ar hv D hij hik hjk aij ajk (Or.inl hui)
          (L.unit_coeff hs hu hf hui hy) (L.unit_coeff hs hu hf hui hz)
          (three_freq hu hf hij hik hjk)
      · apply finish
        rw [mul_comm]
        apply missing_triple D (by decide) hik.symm hjk.symm hij aij
        rwa [show ({k,i,j}:Finset I) = {i,j,k} by ext; simp; tauto]
    · apply finish
      rw [mul_comm (D i).V, mul_assoc]
      apply missing_triple D (by decide) hij.symm hjk hik aik
      rwa [show ({j,i,k}:Finset I) = {i,j,k} by ext; simp; tauto]
  · apply finish
    rw [mul_assoc]
    exact missing_triple D (by decide) hij hik hjk ajk hx


end ShortDensity
end
