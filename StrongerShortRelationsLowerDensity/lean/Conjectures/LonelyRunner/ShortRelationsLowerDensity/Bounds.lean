import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Links

noncomputable section
namespace ShortDensity
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {v : Speeds} {f g : Times} {H : ℕ} {S T : Finset I} {i j k : I}
variable {a : Speeds} {e : ℝ}

def safe (D : Data v a H e) (S : Finset I) : Times := ∏ i ∈ S, (1 - (D i).V)

lemma safeBand (D : Data v a H e) (S : Finset I) : Band v H S (safe D S) :=
  Band.product S _ (fun i _ => Band.one.sub (D i).bv)

lemma safePeel (D : Data v a H e) (hi : i ∈ S) :
    safe D S = (1 - (D i).V) * safe D (S.erase i) := (mul_prod_erase S _ hi).symm

lemma safePos (D : Data v a H e) (S : Finset I) (t : ℝ) : 0 ≤ safe D S t := by
  simp only [safe,Finset.prod_apply,Pi.sub_apply,Pi.one_apply]
  exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr ((D j).hi t)

lemma safeLe (D : Data v a H e) (S : Finset I) (t : ℝ) : safe D S t ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [safe]
  | @insert j s hj ih =>
    rw [safePeel D (mem_insert_self j s), erase_insert hj, Pi.mul_apply]
    exact (mul_le_of_le_one_left (safePos ..) (sub_le_self _ ((D j).lo t))).trans ih

lemma safeMono (D : Data v a H e) (hs : S ⊆ T) (t : ℝ) : safe D T t ≤ safe D S t := by
  have eq : safe D T = safe D (T \ S) * safe D S := (prod_sdiff hs).symm
  rw [eq,Pi.mul_apply]
  exact mul_le_of_le_one_left (safePos ..) (safeLe ..)

lemma safeLower (D : Data v a H e) (S : Finset I) (t : ℝ) :
    1 - ∑ j ∈ S, (D j).V t ≤ safe D S t := by
  induction S using Finset.induction_on with
  | empty => simp [safe]
  | @insert j s hj ih =>
    rw [sum_insert hj,safePeel D (mem_insert_self j s),erase_insert hj,
      Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    linarith only [ih,mul_le_of_le_one_right ((D j).lo t) (safeLe D s t)]

lemma safeMean (D : Data v a H e) (hs : alone v H S) :
    M (safe D S) = (9/10) ^ S.card := by
  have h (i : I) : M (1-(D i).V) = 9/10 := by
    rw [(rSub rOne (D i).bv.reg).2,mOne,(D i).mv]
    norm_num
  unfold safe
  rw [independent_prod _ (fun i => Band.one.sub (D i).bv) hs]
  simp only [h,prod_const]

lemma offBand (D : Data v a H e) (hi : i ∉ S) :
    Band v H (insert i S) ((D i).V * safe D S) := by
  simpa only [singleton_union] using (D i).bv.mul (safeBand D S) (disjoint_singleton_left.mpr hi)

lemma offMean (D : Data v a H e) (hi : i ∉ S) (hs : alone v H (insert i S)) :
    M ((D i).V * safe D S) = 1/10 * (9/10) ^ S.card := by
  rw [factor_alone (D i).bv (safeBand D S) (disjoint_singleton_left.mpr hi)
    (by simpa only [singleton_union] using hs), (D i).mv, safeMean D (hs.mono (subset_insert ..))]

lemma pairBand (D : Data v a H e) (hij : i ≠ j) :
    Band v H {i,j} ((D i).V * (D j).V) := by
  simpa only [singleton_union] using (D i).bv.mul (D j).bv (by simp [hij])

lemma pairMean (D : Data v a H e) (hij : i ≠ j) (ha : alone v H {i,j}) :
    M ((D i).V * (D j).V) = 1/100 := by
  rw [factor_alone (D i).bv (D j).bv (by simp [hij]) (by simpa only [singleton_union] using ha),
    (D i).mv,(D j).mv]
  norm_num

lemma many_return (D : Data v a H e) (hS : S.card = 9)
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (ha : ∀ k ∈ S, alone v H {i,j,k}) :
    1/1000 ≤ M ((D i).V * (D j).V * safe D S) := by
  let P := (D i).V * (D j).V
  have hP := pairBand D hij
  have hp : M P = 1/100 := by
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact pairMean D hij ((ha l hl).mono
      (insert_subset_insert i (insert_subset_insert j (empty_subset _))))
  let F (k : I) := P * (D k).V
  have hdis : Disjoint ({i,j} : Finset I) S := by simp [hi,hj]
  have hdk (k) (hk : k ∈ S) : Disjoint ({i,j} : Finset I) {k} :=
    disjoint_left.mpr fun l hl hx => disjoint_left.mp hdis hl
      (by rwa [mem_singleton.mp hx])
  have hfm (k) (hk : k ∈ S) : M (F k) = 1/1000 := by
    have h : alone v H (({i,j}:Finset I) ∪ {k}) := by
      rw [show (({i,j}:Finset I) ∪ {k}) = {i,j,k} by ext; simp]
      exact ha k hk
    change M (P * (D k).V) = _
    rw [factor_alone (show Band v H {i,j} P from hP) (D k).bv (hdk k hk) h, hp,(D k).mv]
    norm_num
  have hr := rSum S F (fun k hk => (hP.mul (D k).bv (hdk k hk)).reg)
  have hh := rSub hP.reg hr.1
  refine le_trans ?_ (monoM hh.1 (hP.mul (safeBand D S) hdis).reg ?_)
  · have ez : (∑ k ∈ S, M (F k)) = (9:ℝ) / 1000 := by
      rw [sum_congr (s₂ := S) (g := fun _ => 1/1000) rfl hfm, sum_const, hS]
      norm_num
    rw [hh.2, hr.2,ez]
    change _ ≤ M P - _
    rw [hp]
    norm_num
  · intro t
    change P t - (∑ k ∈ S, F k) t ≤ P t * safe D S t
    have hnn : 0 ≤ P t := mul_nonneg ((D i).lo _) ((D j).lo _)
    have h := mul_le_mul_of_nonneg_left (safeLower D S t) hnn
    rw [mul_sub,mul_one,Finset.mul_sum] at h
    rw [Finset.sum_apply]
    exact h


-- Charge an outside coordinate against the base after omitting a partner.
-- In the ten-coordinate case recover an explicit credit, even if both
-- coordinates are proportional.
def gain (D : Data v a H e) (S : Finset I) (i j : I) :=
  M ((D i).V * (D j).V * safe D (S.erase j))

lemma gainPos (D : Data v a H e) (L : Link v H S i) (hj : j ∈ S) :
    0 ≤ gain D S i j := by
  have hij : i ≠ j := fun h => L.out (h.symm ▸ hj)
  have hd : Disjoint ({i,j} : Finset I) (S.erase j) := by simp [L.out]
  rw [gain,←mZero]
  exact monoM rZero ((pairBand D hij).mul (safeBand D _) hd).reg (fun t =>
    mul_nonneg (mul_nonneg ((D i).lo _) ((D j).lo _)) (safePos ..))

lemma sharpGain (ar : ArcHyp) (hv : ∀ i, v i ≠ 0) (D : Data v 0 6798 (1/6600))
    (L : Link v 6798 S i) (hs : S.card = 10) (hj : j ∈ S) (nj : L.row j ≠ 0) :
    19/100000 ≤ gain D S i j := by
  have hij : i ≠ j := fun h => L.out (h.symm ▸ hj)
  have h9 : (S.erase j).card = 9 := by rw [card_erase_of_mem hj,hs]
  have hi : i ∉ S.erase j := fun h => L.out (mem_of_mem_erase h)
  have hjs : j ∉ S.erase j := by simp
  by_cases hx : ∃ k ∈ S.erase j, L.row k ≠ 0
  · obtain ⟨k,hk,nk⟩ := hx
    have hk' := mem_of_mem_erase hk
    have hik : i ≠ k := fun h => L.out (h.symm ▸ hk')
    have hjk : j ≠ k := (mem_erase.mp hk).1.symm
    by_cases hy : ∃ l ∈ (S.erase j).erase k, L.row l ≠ 0
    · obtain ⟨l,hl,nl⟩ := hy
      apply le_trans (by norm_num : (19:ℝ)/100000 ≤ 1/1000)
      apply many_return D h9 hi hjs hij
      intro m hm
      have hsub : ({i,j,m} : Finset I) ⊆ insert i S :=
        insert_subset_insert i (insert_subset hj (singleton_subset_iff.mpr (mem_of_mem_erase hm)))
      by_cases he : m = k
      · subst m
        have hli : l ≠ i := fun h => L.out (h ▸ mem_of_mem_erase (mem_of_mem_erase hl))
        have hlj := (mem_erase.mp (mem_of_mem_erase hl)).1
        have hlk := (mem_erase.mp hl).1
        exact L.without hsub nl (by simp [hli,hlj,hlk])
      · exact L.without hsub nk (by simp [hik.symm,hjk.symm,Ne.symm he])
    · push Not at hy
      let B := (S.erase j).erase k
      have hc : B.card = 8 := by unfold B; rw [card_erase_of_mem hk,h9]
      have hsub : B ⊆ S := (erase_subset ..).trans (erase_subset ..)
      have hdis : Disjoint B ({i,j,k} : Finset I) := by
        simp [B,hi]
      have h0 : B ∪ ({i,j,k} : Finset I) ⊆ insert i S :=
        union_subset (hsub.trans (subset_insert ..)) (insert_subset_insert i
          (insert_subset hj (singleton_subset_iff.mpr hk')))
      have hfac := L.separate hdis h0 hy
      have hP : Band v 6798 {i,j,k} ((D i).V*(D j).V*(1-(D k).V)) := by
        have h := (pairBand D hij).mul (Band.one.sub (D k).bv) (by simp [hik.symm,hjk.symm])
        rwa [show ({i,j} : Finset I) ∪ {k} = {i,j,k} by ext;simp] at h
      unfold gain
      rw [safePeel D hk,←mul_assoc,mul_comm _ (safe D _),factorM (safeBand D B) hP hfac,
        safeMean D (L.base.alone.mono hsub),hc]
      exact le_trans (by norm_num : (19:ℝ)/100000 ≤ (9/10)^8 * (9/20000))
        (mul_le_mul_of_nonneg_left (three_return ar hv D L hj hk' hjk nj nk) (by positivity))
  · push Not at hx
    have hd : Disjoint (S.erase j) ({i,j} : Finset I) := by simp [hi]
    have h0 : S.erase j ∪ ({i,j} : Finset I) ⊆ insert i S :=
      union_subset ((erase_subset ..).trans (subset_insert ..))
        (insert_subset_insert i (singleton_subset_iff.mpr hj))
    have hfac := L.separate hd h0 hx
    unfold gain
    rw [mul_comm,factorM (safeBand D _) (pairBand D hij) hfac,
      safeMean D (L.base.alone.mono (erase_subset ..)),h9]
    exact le_trans (by norm_num : (19:ℝ)/100000 ≤ (9/10)^9 * (1/400-2*(1/6600)))
      (mul_le_mul_of_nonneg_left (two_return D hij) (by positivity))

lemma offExact (D : Data v a H e) (L : Link v H S i) (hj : j ∈ S) (nj : L.row j ≠ 0) :
    M ((D i).V * safe D S) = 1/10 * (9/10)^(S.card - 1) - gain D S i j := by
  have hij : i ≠ j := fun h => L.out (h.symm ▸ hj)
  have ho : i ∉ S.erase j := fun h => L.out (mem_of_mem_erase h)
  have hr := ((pairBand D hij).mul (safeBand D (S.erase j)) (by simp [L.out])).reg
  have he : (D i).V * safe D S =
      (D i).V * safe D (S.erase j) - (D i).V * (D j).V * safe D (S.erase j) := by
    rw [safePeel D hj];ring
  rw [he,(rSub (offBand D ho).reg hr).2,offMean D ho (L.swap nj hij),card_erase_of_mem hj]
  rfl


-- At a bad time at least one boundary term cancels the entire product.
-- Keeping the other factors in each error term reduces its mean.
def charge (D : Data v a H e) (i : I) : Times :=
  (D i).Q * safe D (univ.erase i)
def minor (D : Data v a H e) : Times := safe D univ - ∑ i, charge D i

lemma chargeBand (D : Data v a H e) (i : I) : Band v H univ (charge D i) :=
  ((D i).bq.mul (safeBand D _) (by simp)).mono (subset_univ _)

lemma minorReg (D : Data v a H e) : regular (minor D) :=
  (rSub (safeBand D _).reg (rSum univ (charge D) (fun i _ => (chargeBand D i).reg)).1).1

def good (v a : Speeds) := {t : ℝ | ∀ i, 1 / 20 ≤ near (t * v i + a i)}

lemma minor_le (D : Data v a H e) (t : ℝ) : minor D t ≤ (good v a).indicator 1 t := by
  have hnn (j : I) : 0 ≤ charge D j t := mul_nonneg ((D j).cost _) (safePos ..)
  rw [minor,Pi.sub_apply,Finset.sum_apply]
  by_cases ht : t ∈ good v a
  · rw [Set.indicator_of_mem ht,Pi.one_apply]
    exact (sub_le_self _ (sum_nonneg (fun i _ => hnn i))).trans (safeLe ..)
  · rw [Set.indicator_of_notMem ht,sub_nonpos]
    change ¬ ∀ i, 1/20 ≤ near (t*v i+a i) at ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    apply le_trans _ (single_le_sum (f := fun j => charge D j t) (fun j _ => hnn j) (mem_univ i))
    rw [safePeel D (mem_univ i),Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    exact mul_le_mul_of_nonneg_right ((D i).inside t hi.le) (safePos ..)

lemma charge_at (D : Data v a H e) (hi : i ∉ T) (h : alone v H (insert i T)) :
    M (charge D i) ≤ e * (9/10)^T.card := by
  have hd := disjoint_singleton_left.mpr hi
  have he := factor_alone (D i).bq (safeBand D T) hd (by simpa only [singleton_union] using h)
  rw [(D i).mq,safeMean D (h.mono (subset_insert ..))] at he
  rw [← he]
  apply monoM (chargeBand D _).reg ((D i).bq.mul (safeBand D T) hd).reg
  intro t
  have hT : T ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun hji => hi (hji ▸ hj),mem_univ _⟩
  exact mul_le_mul_of_nonneg_left (safeMono D hT t) ((D i).cost t)

lemma charge_le (D : Data v a H e) (hv : ∀ i, v i ≠ 0)
    (hf : free v H S) (L : ∀ i ∈ Sᶜ, Link v H S i) (i : I) :
    M (charge D i) ≤ e * (9/10)^(S.card-1) := by
  by_cases hi : i ∈ S
  · have ht : alone v H (insert i (S.erase i)) := by rw [insert_erase hi];exact hf.alone
    simpa only [card_erase_of_mem hi] using charge_at D (by simp) ht
  · let l := L i (mem_compl.mpr hi)
    obtain ⟨j,hj,hn⟩ := l.partner (hv i)
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    have ho : i ∉ S.erase j := fun h => hi (mem_of_mem_erase h)
    simpa only [card_erase_of_mem hj] using charge_at D ho (l.swap hn hne)

lemma safeGlobal (D : Data v a H e) (hf : free v H S) :
    (9/10)^S.card - ∑ i ∈ Sᶜ, M ((D i).V * safe D S) ≤ M (safe D univ) := by
  let A := fun i => (D i).V * safe D S
  have hsum := rSum Sᶜ A (fun i hi => (offBand D (mem_compl.mp hi)).reg)
  rw [← safeMean D hf.alone,← hsum.2,← (rSub (safeBand D _).reg hsum.1).2]
  apply monoM (rSub (safeBand D _).reg hsum.1).1 (safeBand D _).reg
  intro t
  have he : safe D univ = safe D S * safe D Sᶜ := (prod_mul_prod_compl S _).symm
  rw [he,Pi.mul_apply,Pi.sub_apply,Finset.sum_apply]
  have h := mul_le_mul_of_nonneg_right (safeLower D Sᶜ t) (safePos D S t)
  rw [sub_mul,one_mul,Finset.sum_mul,mul_comm (safe D Sᶜ t)] at h
  exact h

lemma combine (D : Data v a H e) (hv : ∀ i, v i ≠ 0) (hf : free v H S)
    (L : ∀ i ∈ Sᶜ, Link v H S i) (C : ℝ)
    (hC : ∀ i ∈ Sᶜ, M ((D i).V * safe D S) ≤ 1/10 * (9/10)^(S.card-1) - C) :
    (9/10)^S.card - (Sᶜ.card : ℝ) * (1/10 * (9/10)^(S.card-1) - C) -
      19 * (e * (9/10)^(S.card-1)) ≤ M (minor D) := by
  have hsum := rSum univ (charge D) (fun i _ => (chargeBand D i).reg)
  unfold minor
  rw [(rSub (safeBand D _).reg hsum.1).2,hsum.2]
  apply sub_le_sub
  · apply le_trans _ (safeGlobal D hf)
    apply sub_le_sub_left
    simpa only [nsmul_eq_mul] using (sum_le_card_nsmul _ _ _ hC)
  · have h := sum_le_card_nsmul univ (fun i => M (charge D i)) _
      (fun i _ => charge_le D hv hf L i)
    simpa only [card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h

lemma wide (D : Data v a H e) (he : e ≤ 1/800)
    (hv : ∀ i, v i ≠ 0) (hf : free v H S) (L : ∀ i ∈ Sᶜ, Link v H S i)
    (hc : Sᶜ.card ≤ 8) : 11/1000 ≤ M (minor D) := by
  have ho (i : I) (hi : i ∈ Sᶜ) :
      M ((D i).V * safe D S) ≤ 1/10 * (9/10)^(S.card-1) - 0 := by
    obtain ⟨j,hj,hn⟩ := (L i hi).partner (hv i)
    rw [offExact D (L i hi) hj hn]
    exact sub_le_sub_left (gainPos D (L i hi) hj) _
  apply le_trans _ (combine D hv hf L 0 ho)
  have h19 : S.card + Sᶜ.card = 19 := by simp [I]
  have hpow : (9/10:ℝ) ^ S.card = (9/10) * (9/10) ^ (S.card-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h8 : (Sᶜ.card : ℝ) ≤ 8 := by exact_mod_cast hc
  have hmin : (9/10:ℝ)^18 ≤ (9/10:ℝ)^(S.card-1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [hpow]
  calc
    _ ≤ (9/10 - 8*(1/10) - 19*(1/800)) * (9/10:ℝ)^18 := by norm_num
    _ ≤ (9/10 - Sᶜ.card*(1/10) - 19*e) * (9/10:ℝ)^(S.card-1) :=
      mul_le_mul (by linarith only [he,h8]) hmin (by positivity) (by linarith only [he,h8])
    _ = _ := by ring

lemma critical (ar : ArcHyp) (D : Data v 0 6798 (1/6600))
    (hv : ∀ i, v i ≠ 0) (hf : free v 6798 S) (L : ∀ i ∈ Sᶜ, Link v 6798 S i)
    (hc : Sᶜ.card = 9) : 1/1800 ≤ M (minor D) := by
  have h19 : S.card + Sᶜ.card = 19 := by simp [I]
  have hs : S.card = 10 := by omega
  have ho (i : I) (hi : i ∈ Sᶜ) :
      M ((D i).V * safe D S) ≤ 1/10 * (9/10)^(S.card-1) - 19/100000 := by
    obtain ⟨j,hj,hn⟩ := (L i hi).partner (hv i)
    rw [offExact D (L i hi) hj hn]
    exact sub_le_sub_left (sharpGain ar hv D (L i hi) hs hj hn) _
  apply le_trans _ (combine D hv hf L (19/100000) ho)
  rw [hs,hc]
  norm_num

def dense (v a : Speeds) (c : ℝ) :=
  ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    (c+ε)*T ≤ (volume (Set.Icc 0 T ∩ good v a)).toReal

lemma good_meas (v a : Speeds) : MeasurableSet (good v a) := by
  have he : good v a = ⋂ i, {t | 1/20 ≤ near (t*v i+a i)} := by
    ext; simp [good]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le measurable_const (show Measurable (fun t => near (t*v i+a i)) by
    unfold near
    fun_prop)

lemma dense_of_bound (D : Data v a H e) {c : ℝ} (hc : c < M (minor D)) : dense v a c := by
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have h := (minorReg D).2.eventually (lt_mem_nhds hx')
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨x-c,t₀,sub_pos.mpr hx,(ht₀ _ le_rfl).2,?_⟩
  intro T hT
  obtain ⟨hl,hp⟩ := ht₀ T hT
  have hl' : x*T ≤ ∫ t in Set.Icc 0 T, minor D t := by
    change x < av (minor D) T at hl
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp.le]
    exact (le_div_iff₀ hp).mp hl.le
  rw [add_sub_cancel]
  have hm := good_meas v a
  have hf : IntegrableOn (minor D) (Set.Icc 0 T) volume :=
    (minorReg D).1.integrableOn_Icc
  have hi : IntegrableOn ((good v a).indicator 1) (Set.Icc 0 T) volume :=
    (integrableOn_const (μ:=volume) (s:=Set.Icc 0 T) (C:=(1:ℝ)) (measure_Icc_lt_top.ne)).indicator hm
  have hg := setIntegral_mono_on hf hi measurableSet_Icc (fun t _ => minor_le D t)
  rw [setIntegral_indicator hm] at hg
  have he : (∫ _t in Set.Icc 0 T ∩ good v a, (1:ℝ)) =
      (volume (Set.Icc 0 T ∩ good v a)).toReal := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
    rfl
  exact hl'.trans (hg.trans_eq he)

lemma wide_density (ar : ArcHyp) (hv : ∀ i, v i ≠ 0)
    (h : Module.finrank ℚ (W v 838) ≤ 8) (a : Speeds) (c : ℝ) (hc : c < 11/1000) :
    dense v a c := by
  obtain ⟨S,hf,hs⟩ := chooseFree v 838
  let L := fun i hi => Classical.choice (hs i hi)
  obtain ⟨D⟩ := getData (H:=838) (n:=800) (K:=80) ar hv a (by decide) (by decide)
    (by decide) (by norm_num)
  apply dense_of_bound D
  exact lt_of_lt_of_le hc (wide D (by norm_num) hv hf L ((removed_count L).trans h))

lemma center_density (ar : ArcHyp) (hv : ∀ i, v i ≠ 0)
    (h : Module.finrank ℚ (W v 6798) ≤ 9) (c : ℝ) (hc : c < 1/1800) :
    dense v 0 c := by
  obtain ⟨S,hf,hs⟩ := chooseFree v 6798
  let L := fun i hi => Classical.choice (hs i hi)
  obtain ⟨D⟩ := getData (H:=6798) (n:=6600) (K:=660) ar hv 0 (by decide) (by decide)
    (by decide) (by norm_num)
  apply dense_of_bound D
  have hr := (removed_count L).trans h
  rcases lt_or_eq_of_le hr with hlt|heq
  · exact lt_of_lt_of_le (lt_trans hc (by norm_num : (1:ℝ)/1800 < 11/1000))
      (wide D (by norm_num) hv hf L (by omega))
  · exact lt_of_lt_of_le hc (critical ar D hv hf L heq)

end ShortDensity
end
