import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.PrimitiveGainDivisor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Find
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A finite onset for three integer constraints, using the desk's verified
planar gain theorem. The period argument and extremal examples strengthen
our earlier argument for IntegerCostEventualPeriod.
The determinant method is inspired by the multiplicity estimate in
https://github.com/Puniru01/hilbert-bases-few-equations/blob/v1.1/papers/three-equations/paper.tex
Original proof for the Goldbach desk with OpenAI GPT-6 via Codex.
-/

namespace RayCost
open Finset
open scoped Classical
abbrev Z := ℤ × ℤ × ℤ
variable {V ι : Type} [Fintype V] {A : V → Z} {b c x y z : Z} {d : ℤ}
variable {m B t h a : ℕ} {s u v r : Finset ι}

def det (x y z : Z) : ℤ :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
    x.2.2*(y.1*z.2.1-y.2.1*z.1)

def dot (x y : Z) : ℤ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def cross (x y : Z) : Z := (x.2.1*y.2.2-x.2.2*y.2.1,
  x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def act (A : V → Z) (w : V → ℕ) : Z := ∑ i, w i • A i

lemma cross_det (x y z : Z) : dot (cross y z) x = det x y z := by
  unfold cross dot det
  dsimp only
  ring

lemma dotSum (c : Z) (s : Finset ι) (f : ι → Z) :
    dot c (∑ i ∈ s, f i) = ∑ i ∈ s,dot c (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp only [dot,Prod.fst_add,Prod.snd_add]
    ring

lemma dotAct (c : Z) (A : V → Z) (w : V → ℕ) :
    dot c (act A w) = ∑ i, (w i:ℤ)*dot c (A i) := by
  unfold act
  rw [dotSum]
  apply sum_congr rfl
  intro i _
  simp [dot,nsmul_eq_mul]
  ring

lemma closeRank (h : det x y z ≠ 0)
    (hx : det b y z = 0) (hy : det b z x = 0) (hz : det b x y = 0) : b=0 := by
  have h₁ : det x y z * b.1 = 0 := by
    unfold det at *
    linear_combination x.1*hx + y.1*hy + z.1*hz
  have h₂ : det x y z * b.2.1 = 0 := by
    unfold det at *
    linear_combination x.2.1*hx + y.2.1*hy + z.2.1*hz
  have h₃ : det x y z * b.2.2 = 0 := by
    unfold det at *
    linear_combination x.2.2*hx + y.2.2*hy + z.2.2*hz
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left h)
    (Prod.ext ((mul_eq_zero.mp h₂).resolve_left h) ((mul_eq_zero.mp h₃).resolve_left h))

lemma rankB (h : ∃ i j k, det (A i) (A j) (A k) ≠ 0) (hb : b ≠ 0) :
    ∃ i j, det b (A i) (A j) ≠ 0 := by
  obtain ⟨i,j,k,h⟩ := h
  by_contra! h'
  exact hb (closeRank h (h' _ _) (h' _ _) (h' _ _))

def Good (A : V → Z) (d : ℤ) (c : Z) := ∀ i, d ∣ dot c (A i)

omit [Fintype V] in
lemma good_sub (hx : Good A d x) (hy : Good A d y) (k : ℤ) :
    Good A d (x-k • y) := by
  intro i
  have he : dot (x-k • y) (A i) = dot x (A i)-k*dot y (A i) := by
    simp [dot,zsmul_eq_mul]
    ring
  rw [he]
  exact dvd_sub (hx i) (dvd_mul_of_dvd_right (hy i) _)

lemma smallest (hb : b ≠ 0) (hr : ∃ i j k, det (A i) (A j) (A k) ≠ 0)
    (ha : ∀ i j k, d ∣ det (A i) (A j) (A k)) :
    ∃ c : Z, Good A d c ∧ 0 < dot c b ∧ ∀ i j, dot c b ∣ det b (A i) (A j) := by
  have hc (i j : V) : Good A d (cross (A i) (A j)) :=
    fun k => by rw [cross_det];exact ha k i j
  let P := fun n : ℕ => 0 < n ∧ ∃ c, Good A d c ∧ dot c b = (n:ℤ)
  have hex : ∃ n, P n := by
    obtain ⟨i,j,h⟩ := rankB hr hb
    let u := cross (A i) (A j)
    have hu : dot u b ≠ 0 := by unfold u;rw [cross_det];exact h
    rcases hu.lt_or_gt with hn|hn
    · refine ⟨(-dot u b).toNat,by omega,-u,?_,?_⟩
      · intro k
        have he : dot (-u) (A k) = -dot u (A k) := by simp [dot];ring
        rw [he]
        exact dvd_neg.mpr (hc _ _ _)
      rw [Int.toNat_of_nonneg (by omega)]
      simp [dot];ring
    exact ⟨(dot u b).toNat,by omega,u,hc i j,by omega⟩
  obtain ⟨hn,c,H,he⟩ := Nat.find_spec hex
  have hpos : 0 < dot c b := by omega
  refine ⟨c,H,hpos,fun i j => ?_⟩
  let k := det b (A i) (A j) / dot c b
  let z := cross (A i) (A j)-k • c
  have hz : dot z b = det b (A i) (A j) % dot c b := by
    unfold z k
    rw [Int.emod_def,← cross_det]
    simp [dot,zsmul_eq_mul]
    ring
  have h₁ := Int.emod_nonneg (det b (A i) (A j)) hpos.ne'
  have h₂ := Int.emod_lt_of_pos (det b (A i) (A j)) hpos
  apply Int.dvd_of_emod_eq_zero
  by_contra hu
  have hmin := Nat.find_min' hex (m:=(dot z b).toNat)
    ⟨by omega,z,good_sub (hc i j) H k,by omega⟩
  omega

def proj (b x y v : Z) : ℤ × ℤ := (det b x v,det b y v)
def minor (u v : ℤ × ℤ) : ℤ := u.1*v.2-u.2*v.1

lemma minor_proj (b x y u v : Z) :
    minor (proj b x y u) (proj b x y v) = det b x y * det b u v := by
  simp only [minor,proj,det]
  ring

lemma mixed (b c u v w : Z) :
    det b u v*dot c w - det b u w*dot c v + det b v w*dot c u =
      dot c b*det u v w := by
  unfold det dot
  ring

lemma proj_eq (h : det b x y ≠ 0) (hc : 0 < dot c b) (u : Z)
    (hp : proj b x y u = 0) {t : ℤ} (ht : dot c u = t*dot c b) :
    u = t • b := by
  have h1 : det b x u = 0 := congrArg Prod.fst hp
  have h2 : det b y u = 0 := congrArg Prod.snd hp
  have hm := mixed b c x y u
  rw [h1,h2,ht] at hm
  have he : det u x y = t*det b x y := by
    apply mul_left_cancel₀ hc.ne'
    rw [show det u x y = det x y u by unfold det;ring]
    linarith only [hm]
  apply sub_eq_zero.mp
  apply closeRank h
  · simp [det,zsmul_eq_mul]
    unfold det at he
    linear_combination he
  · simp [det,zsmul_eq_mul]
    unfold det at h2
    linear_combination -h2
  · simp [det,zsmul_eq_mul]
    unfold det at h1
    linear_combination h1

lemma proj_sum (b x y : Z) (f : ι → Z) (s : Finset ι) :
    proj b x y (∑ i ∈ s,f i) = ∑ i ∈ s,proj b x y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [proj,det]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    apply Prod.ext <;> simp [proj,det] <;> ring

lemma proj_zero (b x y : Z) (n : ℕ) : proj b x y (n • b) = 0 := by
  apply Prod.ext <;> simp [proj,det,nsmul_eq_mul] <;> ring

lemma dot_mul (b c : Z) (n : ℕ) : dot c (n • b) = (n:ℤ)*dot c b := by
  simp [dot,nsmul_eq_mul];ring
def Minimal (W : ι → ℤ × ℤ) (u : Finset ι) :=
  u.Nonempty ∧ (∑ i ∈ u,W i)=0 ∧
    ∀ a ⊆ u, a.Nonempty → (∑ i ∈ a,W i)=0 → a=u


lemma gcd_bound (W : ι → ℤ × ℤ) (s : Finset ι) (M : ℤ)
    (hm : 0 < M) (rank : ∃ i ∈ s, ∃ j ∈ s, minor (W i) (W j) ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, M ∣ minor (W i) (W j)) :
    M ≤ (((s ×ˢ s).gcd (fun z => (minor (W z.1) (W z.2)).natAbs) : ℕ) : ℤ) := by
  let fn := fun z : ι × ι => (minor (W z.1) (W z.2)).natAbs
  let g := (s ×ˢ s).gcd fn
  have div : M.natAbs ∣ g := by
    apply Finset.dvd_gcd
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    exact Int.natAbs_dvd_natAbs.mpr (hd i hi j hj)
  have nz : g ≠ 0 := by
    obtain ⟨i,hi,j,hj,hn⟩ := rank
    have hm' : g ∣ fn (i,j) := gcd_dvd (s:=s ×ˢ s) (b:=(i,j)) (f:=fn) (mem_product.mpr ⟨hi,hj⟩)
    intro h
    rw [h,zero_dvd_iff] at hm'
    exact hn (Int.natAbs_eq_zero.mp hm')
  have hx := Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div)
  rw [Int.natAbs_of_nonneg hm.le] at hx
  exact hx

lemma transfer (W : ι → ℤ × ℤ) (G : ι → ℤ)
    (M Y : ℤ) (hp : 0 < M)
    (hr : ∃ i ∈ r, ∃ j ∈ r, minor (W i) (W j) ≠ 0)
    (hd : ∀ i ∈ r, ∀ j ∈ r, M ∣ minor (W i) (W j))
    (hb : ∀ i ∈ r, ∀ j ∈ r, ∀ k ∈ r,
      |minor (W i) (W j)*G k - minor (W i) (W k)*G j + minor (W j) (W k)*G i| ≤ M*Y)
    (hu : u ⊆ r) (hmin : Minimal W u) : |∑ i ∈ u,G i| ≤ Y := by
  have h₀ := gcd_bound W r M hp hr hd
  have h₁ := Conjectures.Goldbach.PrimitiveGainDivisor ι r u W G (M*Y)
    hmin.1 hmin.2.1 hmin.2.2 hu hr hb
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right h₀ (abs_nonneg (∑ i ∈ u,G i))).trans h₁) hp

lemma gain_lemma (f : ι → Z) (r : Finset ι) (b c x y : Z) (B : ℕ)
    (hd : 0 < d) (hc : 0 < dot c b)
    (hv : ∀ i ∈ r, d ∣ dot c (f i))
    (hh : ∀ i ∈ r, ∀ j ∈ r, dot c b ∣ det b (f i) (f j))
    (hA : ∀ i ∈ r, ∀ j ∈ r, ∀ k ∈ r, |det (f i) (f j) (f k)| ≤ d * B)
    (hxy : det b x y ≠ 0) (hx : ∃ i ∈ r, f i=x) (hy : ∃ i ∈ r, f i=y)
    (hu : u ⊆ r) (hmin : Minimal (fun i => proj b x y (f i)) u) :
    |∑ i ∈ u,dot c (f i) / d| ≤ (B:ℤ) := by
  let W := fun i => proj b x y (f i)
  let G := fun i => dot c (f i)
  let R := det b x y
  let M := |R| *dot c b
  have hpos : 0 < M := mul_pos (abs_pos.mpr hxy) hc
  have rank : ∃ i ∈ r, ∃ j ∈ r,minor (W i) (W j) ≠ 0 := by
    obtain ⟨i,hi,hi'⟩ := hx
    obtain ⟨j,hj,hj'⟩ := hy
    exact ⟨i,hi,j,hj,by unfold W;rw [hi',hj',minor_proj];exact mul_ne_zero hxy hxy⟩
  have HB : ∀ i ∈ r, ∀ j ∈ r, ∀ k ∈ r,
      |minor (W i) (W j)*G k - minor (W i) (W k)*G j + minor (W j) (W k)*G i| ≤ M*(d*B) := by
    intro i hi j hj k hk
    unfold W G
    rw [minor_proj,minor_proj,minor_proj,mul_assoc,mul_assoc,mul_assoc,
      ← mul_sub,← mul_add,mixed,abs_mul,abs_mul,abs_of_pos hc,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA i hi j hj k hk) hpos.le
  have hdiv : ∀ i ∈ r, ∀ j ∈ r, M ∣ minor (W i) (W j) := by
    intro i hi j hj
    unfold W M R
    rw [minor_proj]
    exact mul_dvd_mul (by simp) (hh i hi j hj)
  have he := transfer W G M (d*B) hpos rank hdiv HB hu hmin
  have hs : d * (∑ i ∈ u,dot c (f i)/d) = ∑ i ∈ u,G i := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => (mul_comm ..).trans (Int.ediv_mul_cancel (hv i (hu hi))))
  rw [← hs,abs_mul,abs_of_pos hd] at he
  exact le_of_mul_le_mul_left he hd

variable {W : ι → ℤ × ℤ} {G : ι → ℤ}

lemma small_zero (W : ι → ℤ × ℤ) (u : Finset ι)
    (hu : u.Nonempty) (hw : (∑ i ∈ u, W i) = 0) :
    ∃ s ⊆ u, Minimal W s := by
  let T := u.powerset.filter (fun z => z.Nonempty ∧ (∑ i ∈ z,W i)=0)
  have hne : u ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hu,hw⟩
  obtain ⟨s,hs,hsmall⟩ := exists_min_image T card ⟨_,hne⟩
  obtain ⟨hs,hn,hz⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs
  refine ⟨s,hsub,hn,hz,?_⟩
  intro r hrs hr he
  exact eq_of_subset_of_card_le hrs
    (hsmall r (mem_filter.mpr ⟨mem_powerset.mpr (hrs.trans hsub),hr,he⟩))

def residues (W : ι → ℤ × ℤ) (G : ι → ℤ) (m : ℕ) (u : Finset ι) :=
  (u.powerset.filter (fun z => z.Nonempty ∧ (∑ i ∈ z,W i)=0)).image
    (fun z => ((∑ i ∈ z,G i):ZMod m))

lemma mem_res {q : ZMod m} : q ∈ residues W G m u ↔
    ∃ v ⊆ u, v.Nonempty ∧ (∑ i ∈ v,W i)=0 ∧ ((∑ i ∈ v,G i):ZMod m)=q := by
  simp only [residues,mem_image,mem_filter,mem_powerset,and_assoc]

lemma minimal_bound (W : ι → ℤ × ℤ) (G : ι → ℤ) (m B : ℕ)
    (ht : ∀ a ⊆ u, Minimal W a → |∑ i ∈ a, G i| ≤ (B:ℤ))
    (hw : (∑ i ∈ u,W i)=0)
    (hs : ∀ a ⊆ u, a.Nonempty → (∑ i ∈ a,W i)=0 →
      (m:ℤ) ∣ (∑ i ∈ a,G i) → a=u) (hm : 0<m) :
    |∑ i ∈ u, G i| ≤ (m:ℤ)*B := by
  have aux (v : Finset ι) (hv : v ⊆ u) (hz : (∑ i ∈ v,W i)=0) :
      |∑ i ∈ v, G i| ≤ ((residues W G m v).card:ℤ)*B := by
    induction v using Finset.strongInductionOn with
    | _ v ih =>
      rcases v.eq_empty_or_nonempty with rfl|hn
      · simp;positivity
      obtain ⟨a,ha,hz'⟩ := small_zero W v hn hz
      have hp : v \ a ⊂ v := sdiff_ssubset ha hz'.1
      have hzero : (∑ i ∈ v \ a,W i)=0 := by
        have h := sum_sdiff (f:=W) ha
        rwa [hz'.2.1,add_zero,hz] at h
      have hc : residues W G m (v \ a) ⊂ residues W G m v := by
        constructor
        · intro j hj
          obtain ⟨r,hr,rr⟩ := mem_res.mp hj
          exact mem_res.mpr ⟨r,hr.trans hp.1,rr⟩
        intro hi
        have ht' : ((∑ i ∈ v,G i):ZMod m) ∈ residues W G m v :=
          mem_res.mpr ⟨v,Subset.refl _,hn,hz,rfl⟩
        obtain ⟨r,hr,hne,hz₁,he⟩ := mem_res.mp (hi ht')
        have hr' := hr.trans hp.1
        have hn' : (v \ r).Nonempty := sdiff_nonempty.mpr (fun hr₀ => hp.2 (hr₀.trans hr))
        have hz₂ : (∑ i ∈ v \ r,W i) = 0 := by
          have h := sum_sdiff (f:=W) hr'
          rwa [hz₁,add_zero,hz] at h
        have hm' : (m:ℤ) ∣ ∑ i ∈ v \ r,G i := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          have h := congrArg (fun x : ℤ => (x : ZMod m)) (sum_sdiff (f:=G) hr')
          simp only [Int.cast_add,Int.cast_sum] at h ⊢
          rw [← he] at h;exact add_right_cancel (h.trans (zero_add _).symm)
        have hh := hs _ (sdiff_subset.trans hv) hn' hz₂ hm'
        obtain ⟨p,hp⟩ := hne
        exact (mem_sdiff.mp (hh.symm ▸ hv (hr' hp) : p ∈ v \ r)).2 hp
      have ih' := ih _ hp (hp.1.trans hv) hzero
      have hg := ht a (ha.trans hv) hz'
      have hh : ((residues W G m (v \ a)).card:ℤ)+1 ≤ (residues W G m v).card := by
        exact_mod_cast (card_lt_card hc)
      rw [← sum_sdiff (f:=G) ha]
      exact (abs_add_le ..).trans ((add_le_add ih' hg).trans
        (by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg B)))
  let _ : NeZero m := ⟨hm.ne'⟩
  have hh := card_le_univ (residues W G m u)
  rw [ZMod.card] at hh
  exact (aux _ (Subset.refl _) hw).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Int.natCast_nonneg B))

lemma atom (f : ι → Z) (hn : 0 < t) (he : (∑ i ∈ s,f i) = t • b) :
    ∃ u ⊆ s, ∃ k : ℕ, 0 < k ∧ (∑ i ∈ u,f i) = k • b ∧
      ∀ a ⊆ u, a.Nonempty → ∀ l : ℤ, (∑ i ∈ a,f i) = l • b → a=u := by
  let T := s.powerset.filter (fun u => ∃ k : ℕ, 0 < k ∧ (∑ i ∈ u,f i) = k • b)
  have h₀ : s ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),t,hn,he⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image T card ⟨s,h₀⟩
  obtain ⟨hs,k,hk,hku⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hs
  refine ⟨u,hsub,k,hk,hku,?_⟩
  intro a ha hne l hl
  rcases lt_or_ge 0 l with hp|hp
  · apply eq_of_subset_of_card_le ha
    apply hmin
    refine mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hsub),l.toNat,by omega,?_⟩
    rw [hl,← natCast_zsmul,Int.toNat_of_nonneg hp.le]
  have hc : u \ a ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hsub),
      ((k:ℤ)-l).toNat,by omega,?_⟩
    rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),sub_smul,natCast_zsmul,← hku,← hl]
    exact eq_sub_of_add_eq (sum_sdiff ha)
  exact False.elim ((Nat.not_le_of_lt (card_lt_card (sdiff_ssubset ha hne))) (hmin _ hc))

lemma gain_sum (f : ι → Z) (c : Z) (hv : ∀ i ∈ s, d ∣ dot c (f i)) :
    dot c (∑ i ∈ s,f i) = d * (∑ i ∈ s,dot c (f i)/d) := by
  rw [dotSum,mul_sum]
  exact sum_congr rfl (fun i hi => ((mul_comm ..).trans (Int.ediv_mul_cancel (hv i hi))).symm)

lemma select (f : ι → Z) (r : Finset ι) (b c x y : Z) (B : ℕ)
    (hd : 0 < d) (hc : 0 < dot c b) (hb : d ∣ dot c b)
    (hv : ∀ i ∈ r, d ∣ dot c (f i))
    (hh : ∀ i ∈ r, ∀ j ∈ r, dot c b ∣ det b (f i) (f j))
    (hA : ∀ i ∈ r, ∀ j ∈ r, ∀ k ∈ r, |det (f i) (f j) (f k)| ≤ d * B)
    (hxy : det b x y ≠ 0) (hx : ∃ i ∈ r, f i=x) (hy : ∃ i ∈ r, f i=y)
    (hs : s ⊆ r) (hn : 0 < t) (he : (∑ i ∈ s,f i) = t • b) :
    ∃ u ⊆ s, ∃ k : ℕ, 0 < k ∧ k ≤ B ∧ (∑ i ∈ u,f i) = k • b := by
  obtain ⟨u,hu,k,hk,he',minimal⟩ := atom f hn he
  obtain ⟨l,hl⟩ := hb
  have hl' : 0 < l := pos_of_mul_pos_right (hl ▸ hc : 0 < d * l) hd.le
  let m := l.toNat
  have hm : 0 < m := by unfold m;omega
  have hd' : dot c b = d*m := by unfold m;rw [Int.toNat_of_nonneg hl'.le,hl]
  let W := fun i => proj b x y (f i)
  let G := fun i => dot c (f i)/d
  have hw : (∑ i ∈ u,W i)=0 := by
    unfold W
    rw [← proj_sum,he',proj_zero]
  have hG (v : Finset ι) (hvu : v ⊆ u) :
      dot c (∑ i ∈ v,f i) = d*(∑ i ∈ v,G i) :=
    gain_sum f c (fun i hi => hv i (hs (hu (hvu hi))))
  have hi : ∀ a ⊆ u, a.Nonempty → (∑ i ∈ a,W i)=0 →
      (m:ℤ) ∣ (∑ i ∈ a,G i) → a=u := by
    rintro a ha hh' hw' ⟨z,hz⟩
    apply minimal a ha hh' z
    apply proj_eq hxy hc
    · rw [proj_sum];exact hw'
    rw [hG a ha,hz,hd'];ring
  have hh' := minimal_bound W G m B
    (fun a ha => gain_lemma f r b c x y B hd hc hv hh hA hxy hx hy
      (ha.trans (hu.trans hs))) hw hi hm
  have eq : (∑ i ∈ u,G i) = (m:ℤ)*k := by
    apply mul_left_cancel₀ hd.ne'
    rw [← hG u (Subset.refl _),he',dot_mul,hd'];ring
  rw [eq,abs_of_nonneg (by positivity : (0:ℤ) ≤ m*(k:ℤ))] at hh'
  have hk' := le_of_mul_le_mul_left hh' (by exact_mod_cast hm : (0:ℤ) < m)
  exact ⟨u,hu,k,hk,by exact_mod_cast hk',he'⟩

abbrev Copies (V : Type) := Σ _ : V, ℕ

def pool (y : V → ℕ) : Finset (Copies V) := univ.sigma (fun i => range (y i))

noncomputable def count (u : Finset (Copies V)) (i : V) :=
  (u.filter (fun j => j.1 = i)).card

lemma count_pool (y : V → ℕ) : count (pool y) = y := by
  funext i
  unfold count pool
  rw [← card_range (y i)]
  symm
  refine card_bij (fun n _ => ⟨i,n⟩) ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _,hn⟩,rfl⟩
  · intro n _ m _ h
    exact congrArg (fun x : Copies V => x.2) h
  rintro ⟨v,n⟩ h
  obtain ⟨hs,he⟩ := mem_filter.mp h
  change v = i at he
  subst v
  exact ⟨n,(mem_sigma.mp hs).2,rfl⟩

lemma count_act (A : V → Z) (s : Finset (Copies V)) :
    act A (count s) = ∑ j ∈ s, A j.1 := by
  rw [act,← sum_fiberwise s (fun j => j.1)]
  apply sum_congr rfl
  intro i _
  have he : (∑ j ∈ s.filter (fun j => j.1 = i), A j.1) =
      ∑ _j ∈ s.filter (fun j => j.1 = i), A i := by
    exact sum_congr rfl (fun j hj => congrArg A (mem_filter.mp hj).2)
  rw [he,sum_const];rfl

lemma ray_piece (x : V → ℕ) (hb : b ≠ 0) (hx : act A x = b)
    (hr : ∃ i j k, det (A i) (A j) (A k) ≠ 0)
    (hd : 0 < d) (hA : ∀ i j k, d ∣ det (A i) (A j) (A k) ∧
      |det (A i) (A j) (A k)| ≤ d * B)
    (y : V → ℕ) (hn : 0 < t) (hy : act A y = t • b) :
    ∃ z ≤ y, ∃ k : ℕ, 0 < k ∧ k ≤ B ∧ act A z = k • b := by
  obtain ⟨i,j,hij⟩ := rankB hr hb
  obtain ⟨c,hc,hdot,hdvd⟩ := smallest hb hr (fun i j k => (hA i j k).1)
  have hdiv : d ∣ dot c b := by
    rw [← hx,dotAct]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hc i) _
  let f := fun z : Copies V => A z.1
  let r := pool y ∪ univ.image (fun v : V => (⟨v,0⟩ : Copies V))
  have has (u : V) : ∃ j ∈ r,f j = A u :=
    ⟨⟨u,0⟩,mem_union.mpr (Or.inr (mem_image.mpr ⟨u,mem_univ _,rfl⟩)),rfl⟩
  have he : (∑ j ∈ pool y,f j) = t • b := by
    unfold f
    rw [← count_act,count_pool,hy]
  obtain ⟨u,hu,k,hk,hk',he'⟩ :=
    select f r b c (A i) (A j) B hd hdot hdiv
      (fun z _ => hc z.1) (fun z _ w _ => hdvd z.1 w.1)
      (fun z _ w _ v _ => (hA z.1 w.1 v.1).2) hij (has i) (has j)
      (s:=pool y) subset_union_left hn he
  refine ⟨count u,?_,k,hk,hk',by rw [count_act];exact he'⟩
  intro z
  have hz : count u z ≤ count (pool y) z := card_le_card (filter_subset_filter _ hu)
  rwa [count_pool] at hz

lemma act_add (A : V → Z) (x y : V → ℕ) :
    act A (fun i => x i+y i) = act A x + act A y := by
  simp only [act,add_smul,sum_add_distrib]

lemma act_sub (A : V → Z) {x y : V → ℕ} (h : x ≤ y) :
    act A (fun i => y i-x i) + act A x = act A y := by
  rw [← act_add]
  exact congrArg _ (funext fun i => Nat.sub_add_cancel (h i))

lemma act_mul (A : V → Z) (x : V → ℕ) (t : ℕ) :
    act A (fun i => t*x i) = t • act A x := by
  unfold act
  rw [← sum_nsmul]
  exact sum_congr rfl (fun i _ => mul_smul ..)

end RayCost

/-!
Use Dickson's lemma on the positive feasible pairs. An extremal
slope is attained on their finite lower basis. After clearing the
denominator the cost defect is nonnegative and weakly decreases
after one period. A minimum of the sum over an entire period
then forces every step on the tail to be an equality.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace IntegerCostShift
open Finset
variable {V I : Type} [Fintype V]

def cost (w y : V → ℕ) := ∑ v, w v * y v

lemma cost_add (w x y : V → ℕ) :
    cost w (fun i => x i + y i) = cost w x + cost w y := by
  simp only [cost,mul_add,sum_add_distrib]

lemma cost_sub (w : V → ℕ) {x y : V → ℕ} (h : x ≤ y) :
    cost w (fun i => y i - x i) + cost w x = cost w y := by
  rw [← cost_add]
  exact congrArg _ (funext fun i => Nat.sub_add_cancel (h i))

lemma cost_mul (w x : V → ℕ) (t : ℕ) :
    cost w (fun i => t * x i) = t * cost w x := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm ..)

lemma finite_basis {α : Type} [PartialOrder α] [WellQuasiOrderedLE α] (S : Set α) :
    ∃ T : Finset α, (∀ a ∈ T, a ∈ S) ∧ ∀ a ∈ S, ∃ b ∈ T, b ≤ a := by
  classical
  let U := {b : α | Minimal (· ∈ S) b}
  have ha : IsAntichain (· ≤ ·) U := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hf : U.Finite := ha.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  refine ⟨hf.toFinset,fun a h => (show a ∈ U from hf.mem_toFinset.mp h).1,?_⟩
  intro a h
  obtain ⟨b,hb,hc⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal h
  exact ⟨b,hf.mem_toFinset.mpr hc,hb⟩

lemma periodic (g : ℕ → ℕ) (h : ℕ) (hstep : ∀ t, g (t+h) ≤ g t) :
    ∃ n, ∀ t ≥ n, g (t+h) = g t := by
  classical
  let c := fun n => ∑ i ∈ range h, g (n+i)
  have e (n : ℕ) : c (n+1) + g n = c n + g (n+h) := by
    let u := fun i => g (n+i)
    have hh := (sum_range_succ' u h).symm.trans (sum_range_succ u h)
    simpa only [c,u,Nat.add_zero,add_assoc,add_comm 1] using hh
  obtain ⟨n,hn⟩ := Nat.find_spec (show ∃ m, ∃ n, c n = m from ⟨_,0,rfl⟩)
  have hm (i : ℕ) : c n ≤ c i := by
    rw [hn]
    exact Nat.find_min' _ ⟨i,rfl⟩
  have hb (i : ℕ) (hi : n ≤ i) : c i = c n := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih => have := e i;have := hstep i;have := hm (i+1);omega
  refine ⟨n,fun t ht => ?_⟩
  have := e t
  have := hb t ht
  have := hb (t+1) (by omega)
  omega

lemma result (F : ℕ → (V → ℕ) → Prop) (w : V → ℕ)
    (ht : ∀ t, ∃ y, F t y)
    (hadd : ∀ t u x y, F t x → F u y → F (t+u) (fun v => x v+y v))
    (hsub : ∀ t u x y, F t x → F u y → t ≤ u → x ≤ y →
      F (u-t) (fun v => y v-x v)) :
    ∃ f : ℕ → ℕ, (∀ t, (∃ y, F t y ∧ cost w y = f t) ∧
      (∀ y, F t y → f t ≤ cost w y)) ∧
      ∃ h : ℕ, 0 < h ∧ (∀ t, f h * t ≤ f t * h) ∧
        ∃ N : ℕ, ∀ t ≥ N, f (t+h) = f t + f h := by
  classical
  have poss (t : ℕ) : ∃ m, ∃ y, F t y ∧ cost w y = m := by
    obtain ⟨y,hy⟩ := ht t
    exact ⟨_,y,hy,rfl⟩
  let f := fun t => Nat.find (poss t)
  have he (t) : ∃ y, F t y ∧ cost w y = f t := Nat.find_spec (poss t)
  have hm (t y) (hy : F t y) : f t ≤ cost w y := Nat.find_min' (poss t) ⟨y,hy,rfl⟩
  refine ⟨f,fun t => ⟨he t,hm t⟩,?_⟩
  let S : Set (ℕ × (V → ℕ)) := {z | 0 < z.1 ∧ F z.1 z.2}
  obtain ⟨T,hT,cover⟩ := finite_basis S
  obtain ⟨x,hx⟩ := ht 1
  obtain ⟨b,hb,_⟩ := cover (1,x) ⟨Nat.zero_lt_one,hx⟩
  obtain ⟨z,hz,hs⟩ := exists_min_image T (fun i => (cost w i.2:ℚ) / i.1) ⟨b,hb⟩
  let h := z.1
  have hp : 0 < h := (hT z hz).1
  have lower (t : ℕ) (y : V → ℕ) (hy : F t y) : f h * t ≤ cost w y * h := by
    induction t using Nat.strong_induction_on generalizing y with
    | ind t ih =>
      rcases Nat.eq_zero_or_pos t with rfl|ht'
      · simp
      obtain ⟨u,hu,hsu⟩ := cover (t,y) ⟨ht',hy⟩
      have hu' : 0 < u.1 := (hT u hu).1
      have hu₁ : u.1 ≤ t := hsu.1
      have hu₂ : u.2 ≤ y := hsu.2
      have hratio : cost w z.2*u.1 ≤ cost w u.2*h := by
        have h₀ : 0 < z.1 := hp
        exact_mod_cast (div_le_div_iff₀ (by positivity : (0:ℚ) < z.1)
          (by positivity : (0:ℚ) < u.1)).mp (hs u hu)
      have hsmall := (Nat.mul_le_mul_right u.1 (hm h z.2 (hT z hz).2)).trans hratio
      have hrest := ih (t-u.1) (by omega) _ (hsub _ _ _ _ (hT u hu).2 hy hu₁ hu₂)
      have hsum := Nat.add_le_add hrest hsmall
      rw [← Nat.mul_add,← Nat.add_mul,cost_sub w hu₂,Nat.sub_add_cancel hu₁] at hsum
      exact hsum
  have hlow (t) : f h * t ≤ f t * h := by
    obtain ⟨y,hy,ey⟩ := he t
    rw [← ey]
    exact lower t y hy
  have hadd' (t) : f (t+h) ≤ f t + f h := by
    obtain ⟨y,hy,ey⟩ := he t
    obtain ⟨z',hz',ez⟩ := he h
    simpa only [cost_add,ey,ez] using hm _ _ (hadd t h y z' hy hz')
  let g := fun t => f t*h - f h*t
  have hstep (t) : g (t+h) ≤ g t := by
    have hh := Nat.mul_le_mul_right h (hadd' t)
    rw [Nat.add_mul] at hh
    dsimp only [g]
    rw [Nat.mul_add];omega
  obtain ⟨N,hN⟩ := periodic g h hstep
  refine ⟨h,hp,hlow,N,fun t ht' => ?_⟩
  have hh := hN t ht'
  have hv := hlow t
  have hv' := hlow (t+h)
  apply Nat.eq_of_mul_eq_mul_right hp
  dsimp only [g] at hh
  rw [Nat.mul_add] at hh hv'
  rw [Nat.add_mul]
  omega

end IntegerCostShift

/-!
A fresh minimum is one that strictly improves on every earlier
value in its residue class. Each successive cut in that case
contributes another residue, and the period itself cannot be used.
Original proof with OpenAI GPT-6 via Codex.
-/
namespace IntegerCostShift
open Finset
variable {f g : ℕ → ℕ} {h H n k u v : ℕ}

def Defect (f : ℕ → ℕ) (h n : ℕ) := f n * h - f h * n

def Fresh (g : ℕ → ℕ) (h t : ℕ) :=
  ∀ s < t, s % h = t % h → g t < g s

def cheap (g : ℕ → ℕ) (h t : ℕ) :=
  ((range (t+1)).filter (fun s => g s ≤ g t)).image (fun s => s % h)

lemma mem_cheap : k ∈ cheap g h n ↔ ∃ s ≤ n, g s ≤ g n ∧ s % h=k := by
  simp only [cheap,mem_image,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc]

theorem fresh_bound (hp : 0 < h)
    (hsub : ∀ a b : ℕ, g (a+b) ≤ g a + g b)
    (hcut : ∀ t, Fresh g h t → 0 < t → ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ g t = g u+g v)
    (hf : Fresh g h n) : n ≤ (h-1)*H := by
  have bound (t : ℕ) (ht : Fresh g h t) : t+H ≤ (cheap g h t).card * H := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hit : t % h ∈ cheap g h t := mem_cheap.mpr ⟨t,le_rfl,le_rfl,rfl⟩
      rcases Nat.eq_zero_or_pos t with rfl|hu
      · have h₀ := card_pos.mpr ⟨_,hit⟩
        simpa only [zero_add,one_mul] using Nat.mul_le_mul_right H (show 1 ≤ _ from h₀)
      obtain ⟨a,b,he,hb,hB,hg⟩ := hcut t ht hu
      have ha : a < t := by omega
      have hf' : Fresh g h a := by
        intro r hr hs
        have hz : (r+b) % h = t % h := by
          rw [← he,Nat.add_mod,hs,← Nat.add_mod]
        have := ht (r+b) (by omega) hz
        have := hsub r b
        omega
      have hc : cheap g h a ⊂ cheap g h t := by
        constructor
        · intro j hj
          obtain ⟨r,hr,hy,hs⟩ := mem_cheap.mp hj
          exact mem_cheap.mpr ⟨r,by omega,by omega,hs⟩
        intro hh
        obtain ⟨r,hr,hy,hs⟩ := mem_cheap.mp (hh hit)
        have := ht r (by omega) hs
        omega
      have hm := Nat.mul_le_mul_right H (card_lt_card hc)
      rw [Nat.succ_mul] at hm
      have := ih a ha hf'
      omega
  have hs : cheap g h n ⊆ range h := by
    intro j hj
    obtain ⟨r,_,_,rfl⟩ := mem_cheap.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hh := (bound n hf).trans (Nat.mul_le_mul_right H (card_le_card hs))
  rw [card_range] at hh
  rw [Nat.sub_mul,one_mul]
  omega

lemma same_residue (hd : ∀ a, g (a+h) ≤ g a)
    (hu : u ≤ v) (he : u % h=v % h) : g v ≤ g u := by
  have e : v = u + h*(v/h-u/h) := by
    rw [Nat.mul_sub]
    have := Nat.mod_add_div u h
    have := Nat.mod_add_div v h
    omega
  have hstep (r : ℕ) : g (u+h*r) ≤ g u := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (hd _).trans ih
  exact e.symm ▸ hstep (v/h-u/h)

theorem threshold (hp : 0 < h)
    (hsub : ∀ a b : ℕ, g (a+b) ≤ g a + g b)
    (hcut : ∀ t, Fresh g h t → 0 < t → ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ g t = g u+g v)
    (hz : g h = 0) (ht : (h-1)*(H-1) ≤ n) : g (n+h) = g n := by
  have hd (a) : g (a+h) ≤ g a := by simpa only [hz,add_zero] using hsub a h
  refine le_antisymm (hd n) ?_
  by_contra! hv
  have hf : Fresh g h (n+h) := by
    intro s hs he
    rw [Nat.add_mod_right] at he
    have hsn : s ≤ n := by
      by_contra! ha
      have hd₁ : n / h < s / h := by
        by_contra! hu
        have := Nat.mul_le_mul_left h hu
        have := Nat.mod_add_div n h
        have := Nat.mod_add_div s h
        omega
      have := Nat.mul_le_mul_left h hd₁
      rw [Nat.mul_succ] at this
      have := Nat.mod_add_div n h
      have := Nat.mod_add_div s h
      omega
    exact hv.trans_le (same_residue hd hsn he)
  have hj := fresh_bound hp hsub hcut hf
  rw [Nat.mul_sub, mul_one] at ht
  omega

def Cut (f : ℕ → ℕ) (H : ℕ) := ∀ t, 0 < t →
  ∃ u v, u+v=t ∧ 0<v ∧ v ≤ H ∧ f t = f u + f v

lemma shorten (hc : Cut f H) (hp : 0 < h)
    (hl : ∀ t, f h * t ≤ f t * h) :
    ∃ v, 0 < v ∧ v ≤ H ∧ ∀ t, f v * t ≤ f t * v := by
  obtain ⟨u,v,he,hv,hV,hf⟩ := hc _ hp
  have he' : f v*h=f h*v := by
    have ha := hl u
    have hb := hl v
    have hw : f u*h+f v*h = f h*u + f h*v := by
      rw [← add_mul,← mul_add,he,← hf]
    omega
  refine ⟨v,hv,hV,fun t => Nat.le_of_mul_le_mul_right ?_ hp⟩
  rw [mul_right_comm (f v),he',mul_right_comm (f h),mul_right_comm (f t)]
  exact Nat.mul_le_mul_right v (hl t)

theorem onset (hc : Cut f H) (ha : ∀ i j, f (i+j) ≤ f i+f j)
    (hp : 0 < h) (hl : ∀ t, f h * t ≤ f t * h)
    (hle : h ≤ H) (ht : (H-1)*(H-2) ≤ n) : f (n+h) = f n + f h := by
  let g := Defect f h
  have hsub (i j) : g (i+j) ≤ g i + g j := by
    have hh := Nat.mul_le_mul_right h (ha i j)
    rw [add_mul] at hh
    dsimp only [g,Defect]
    rw [mul_add]
    omega
  have hcut : Cut g H := by
    intro t ht'
    obtain ⟨a,b,rfl,hb,hB,he⟩ := hc t ht'
    refine ⟨a,b,rfl,hb,hB,?_⟩
    have h₁ := hl a
    have h₂ := hl b
    dsimp only [g,Defect]
    rw [he,add_mul,mul_add]
    omega
  have hz : g h = 0 := by simp [g,Defect]
  let K := if h=H then H-1 else H
  have hb : (h-1)*(K-1) ≤ n := by
    apply le_trans _ ht
    by_cases he : h=H
    · rw [show K = H-1 from by simp [K,he],he];exact le_rfl
    rw [show K = H from by simp [K,he],mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc' (t) (fresh : Fresh g h t) (ht : 0 < t) :
      ∃ u v, u+v=t ∧ 0<v ∧ v ≤ K ∧ g t = g u+g v := by
    obtain ⟨u,v,rfl,hv,hm,he⟩ := hcut t ht
    have hd : v ≠ h := by
      rintro rfl
      have hu := fresh u (by omega) (Nat.add_mod_right ..).symm
      omega
    refine ⟨u,v,rfl,hv,?_,he⟩
    unfold K;split <;> omega
  have hstep := threshold hp hsub hc' hz hb
  have hm := hl n
  have hu := hl (n+h)
  dsimp only [g,Defect] at hstep
  rw [mul_add] at hstep hu
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [add_mul]
  omega

theorem all_periods (hc : Cut f H) (ha : ∀ i j, f (i+j) ≤ f i+f j)
    (h : ℕ) (hp : 0<h) (hl : ∀ t, f h*t ≤ f t*h)
    (n : ℕ) (ht : (H-1)*(H-2) ≤ n) : f (n+h) = f n + f h := by
  induction h using Nat.strong_induction_on generalizing n with
  | ind h ih =>
    by_cases he : h ≤ H
    · exact onset hc ha hp hl he ht
    obtain ⟨u,v,huv,hv,hv',hf⟩ := hc h hp
    have h₁ := hl u
    have h₂ := hl v
    have hw : f u*h+f v*h = f h*u + f h*v := by
      rw [← add_mul,← mul_add,huv,← hf]
    have opt (a : ℕ) (hb : f a*h = f h*a) (t) : f a*t ≤ f t*a := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [mul_right_comm (f a),hb,mul_right_comm (f h),mul_right_comm (f t)]
      exact Nat.mul_le_mul_right a (hl t)
    have hs := ih u (by omega) (by omega) (opt u (by omega)) n ht
    have hz := ih v (by omega) hv (opt v (by omega)) (n+u) (by omega)
    rw [hf,← huv,← add_assoc,hz,hs,add_assoc]

end IntegerCostShift

namespace RayCost
open IntegerCostShift Finset
variable {V : Type} [Fintype V] {B N : ℕ}

def Best (f : ℕ → ℕ) (h : ℕ) := 0 < h ∧ ∀ t, f h*t ≤ f t*h

def GoodRay (B N : ℕ) :=
    ∀ (V : Type) [Fintype V] (A : V → Z) (b : Z) (w x : V → ℕ),
      (∃ i j k, det (A i) (A j) (A k) ≠ 0) ∧
        (∃ d : ℤ, 0 < d ∧ ∀ i j k, d ∣ det (A i) (A j) (A k) ∧
          |det (A i) (A j) (A k)| ≤ d * B) →
      act A x = b →
      ∃ f : ℕ → ℕ,
        (∀ t : ℕ, (∃ y, act A y = t • b ∧ cost w y = f t) ∧
          ∀ y, act A y = t • b → f t ≤ cost w y) ∧
        (∃ h, h ≤ B ∧ Best f h) ∧
        (∀ h, Best f h → ∀ t ≥ N, f (t+h) = f t + f h)

theorem upper (hp : 0 < B) (hn : (B-1)*(B-2) ≤ N) : GoodRay B N := by
  classical
  rintro V inst A b w x ⟨hr,d,hd,hA⟩ hx
  by_cases hb : b = 0
  · rw [hb]
    refine ⟨fun _ => 0,?_,⟨1,hp,Nat.zero_lt_one,by simp⟩,by simp⟩
    intro t
    exact ⟨⟨fun _ => 0,by simp [act],by simp [cost]⟩,fun _ _ => Nat.zero_le _⟩
  let F := fun t : ℕ => fun y => act A y = t • b
  have hfeas (t) : ∃ y, F t y :=
    ⟨fun i => t*x i,by unfold F;rw [act_mul,hx]⟩
  have had (t u : ℕ) (y z) (hy : F t y) (hz : F u z) :
      F (t+u) (fun i => y i+z i) := by
    unfold F at *
    rw [act_add,hy,hz,add_smul]
  have hsu (t u : ℕ) (y z) (hy : F t y) (hz : F u z) (htu : t ≤ u) (h : y ≤ z) :
      F (u-t) (fun i => z i-y i) := by
    unfold F at *
    apply add_right_cancel (b:=act A y)
    rw [act_sub A h,hz,hy,← add_smul,Nat.sub_add_cancel htu]
  obtain ⟨f,hf,b₀,h₀,hb₀,_⟩ := result F w hfeas had hsu
  have ha (i j) : f (i+j) ≤ f i+f j := by
    obtain ⟨y,hy,ey⟩ := (hf i).1
    obtain ⟨z,hz,ez⟩ := (hf j).1
    simpa only [cost_add,ey,ez] using (hf _).2 _ (had _ _ _ _ hy hz)
  have hzero : f 0 = 0 := by
    have hh := (hf 0).2 (fun _ => 0) (by simp [F,act])
    simpa [cost] using hh
  have hc : Cut f B := by
    intro t ht
    by_cases h : t ≤ B
    · exact ⟨0,t,zero_add _,ht,h,by simp [hzero]⟩
    obtain ⟨y,hy,ey⟩ := (hf t).1
    obtain ⟨z,hz,k,hk,hkB,hz'⟩ := ray_piece x hb hx hr hd hA y ht hy
    have hu := hsu k t z y hz' hy (by omega) hz
    have hh := Nat.add_le_add ((hf _).2 _ hu) ((hf k).2 _ hz')
    rw [cost_sub w hz,ey] at hh
    have hv := ha (t-k) k
    rw [Nat.sub_add_cancel (by omega : k ≤ t)] at hv
    exact ⟨t-k,k,by omega,hk,hkB,le_antisymm hv hh⟩
  obtain ⟨v,hv,hV,hmin⟩ := shorten hc h₀ hb₀
  exact ⟨f,hf,⟨v,hV,hv,hmin⟩,fun h hh t ht =>
    all_periods hc ha h hh.1 hh.2 t (hn.trans ht)⟩

end RayCost

namespace RayCost
open IntegerCostShift Finset
variable {B N h : ℕ}
def vec (h : ℕ) (i : Fin 5) : Z :=
  if i=0 then (1,0,0) else if i=1 then (h,0,0) else if i=2 then ((h:ℤ)+1,0,0)
  else if i=3 then (0,1,0) else (0,0,1)
def unit (i j : Fin 5) : ℕ := if i=j then 1 else 0
def shape (h : ℕ) (x : Z) :=
  (∃ z : ℤ, 0 ≤ z ∧ z ≤ (h:ℤ)+1 ∧ x=(z,0,0)) ∨ x=(0,1,0) ∨ x=(0,0,1)

lemma shapes (h : ℕ) (i : Fin 5) : shape h (vec h i) := by
  fin_cases i <;> norm_num [shape,vec]
  omega

lemma det_bound {x y z : Z} (hx : shape h x) (hy : shape h y) (hz : shape h z) :
    |det x y z| ≤ (h:ℤ)+1 := by
  rcases hx with ⟨a,h₁,h₂,rfl⟩|rfl|rfl <;>
    rcases hy with ⟨b,h₃,h₄,rfl⟩|rfl|rfl <;>
      rcases hz with ⟨c,h₅,h₆,rfl⟩|rfl|rfl <;>
        simp [det,abs_le] <;> omega

lemma vec_first (h : ℕ) (y : Fin 5 → ℕ) :
    (act (vec h) y).1 = ((y 0+h*y 1+(h+1)*y 2 : ℕ):ℤ) := by
  simp [act,Fin.sum_univ_succ,vec]
  ring

lemma unit_cost (y : Fin 5 → ℕ) : cost (unit 0) y = y 0 := by
  simp [cost,unit]

lemma unit_act (h n : ℕ) (i : Fin 5) :
    act (vec h) (fun j => n * unit i j) = n • vec h i := by
  rw [act_mul]
  simp [act,unit]

lemma exclude (hh : 2 ≤ h) (H : GoodRay (h+1) N) : (h-1)*h ≤ N := by
  have hr : ∃ i j k, det (vec h i) (vec h j) (vec h k) ≠ 0 :=
    ⟨0,3,4,by norm_num [vec,det]⟩
  have hx : act (vec h) (unit 0) = (1,0,0) := by
    simpa only [one_mul,one_smul,show vec h 0 = (1,0,0) by simp [vec]] using unit_act h 1 0
  have hb (i j k : Fin 5) : (1:ℤ) ∣ det (vec h i) (vec h j) (vec h k) ∧
      |det (vec h i) (vec h j) (vec h k)| ≤ 1 * ((↑(h+1:ℕ)):ℤ) :=
    ⟨one_dvd _,by simpa using det_bound (shapes h i) (shapes h j) (shapes h k)⟩
  obtain ⟨f,hf,_,hperiod⟩ := H (Fin 5) (vec h) (1,0,0) (unit 0) (unit 0)
    ⟨hr,1,by decide,hb⟩ hx
  have weak (t n : ℕ) (i : Fin 5) (hi : i ≠ 0)
      (he : n • vec h i = t • ((1,0,0) : Z)) : f t = 0 := by
    have := (hf t).2 (fun j => n*unit i j) ((unit_act h n i).trans he)
    rw [unit_cost] at this
    simpa [unit,hi] using this
  have hz : f h = 0 := by
    apply weak h 1 1 (by decide)
    simp [vec,Prod.smul_mk]
  by_contra! hn
  let t := (h-1)*h-1
  have he : t+1=(h-1)*h := Nat.sub_add_cancel (by omega : 1 ≤ (h-1)*h)
  have hnext : f (t+h)=0 := by
    apply weak _ (h-1) 2 (by decide)
    have he' : (h-1)*(h+1) = t+h := by rw [mul_add,mul_one];omega
    have he'' : ((h-1:ℕ):ℤ) * ((h:ℤ)+1) = ((t+h:ℕ):ℤ) := by exact_mod_cast he'
    simp [vec,Prod.smul_mk,he'']
  have hh' := hperiod h ⟨by omega,fun k => by simp [hz]⟩ t (by unfold t;omega)
  have ht : f t = 0 := by omega
  obtain ⟨x,hx',hc⟩ := (hf t).1
  rw [unit_cost,ht] at hc
  have hhx := congrArg Prod.fst hx'
  rw [vec_first] at hhx
  have hxv : x 0 + h*x 1+(h+1)*x 2=t := by
    simp [Prod.smul_mk] at hhx
    exact_mod_cast hhx
  rw [hc,zero_add,add_mul,one_mul,← add_assoc,← mul_add] at hxv
  have hsm : x 1 + x 2 < h-1 := by
    by_contra! h₁
    have := Nat.mul_le_mul_left h h₁
    rw [mul_comm h (h-1)] at this
    omega
  have hlow := Nat.mul_le_mul_left h hsm
  rw [Nat.mul_succ,mul_comm h (h-1)] at hlow
  omega

theorem necessary (hp : 0 < B) (H : GoodRay B N) : (B-1)*(B-2) ≤ N := by
  by_cases hs : B ≤ 2
  · rw [show B-2=0 by omega,mul_zero];omega
  obtain ⟨h,rfl⟩ : ∃ h, B=h+1 := ⟨B-1,by omega⟩
  rw [Nat.add_sub_cancel,show h+1-2=h-1 by omega,mul_comm]
  exact exclude (by omega) H
end RayCost

theorem Conjectures.Goldbach.OptimalRayThreshold : (by
  classical
  exact ∀ B N : ℕ, 0 < B →
    let det := fun x y z : ℤ × ℤ × ℤ =>
      x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
        x.2.2*(y.1*z.2.1-y.2.1*z.1)
    let best := fun (f : ℕ → ℕ) (h : ℕ) =>
      0 < h ∧ ∀ t, f h * t ≤ f t * h
    ((∀ (V : Type) [Fintype V] (A : V → ℤ × ℤ × ℤ) (b : ℤ × ℤ × ℤ) (w x : V → ℕ),
      let act := fun y : V → ℕ => ∑ i, y i • A i
      let cost := fun y : V → ℕ => ∑ i, w i * y i
      (∃ i j k, det (A i) (A j) (A k) ≠ 0) ∧
        (∃ d : ℤ, 0 < d ∧ ∀ i j k, d ∣ det (A i) (A j) (A k) ∧
          |det (A i) (A j) (A k)| ≤ d * B) →
      act x = b →
      ∃ f : ℕ → ℕ,
        (∀ t : ℕ, (∃ y, act y = t • b ∧ cost y = f t) ∧
          ∀ y, act y = t • b → f t ≤ cost y) ∧
        (∃ h, h ≤ B ∧ best f h) ∧
        (∀ h, best f h → ∀ t ≥ N, f (t+h) = f t + f h)) ↔
      (B-1)*(B-2) ≤ N)) := by
  intro B N hp
  exact ⟨RayCost.necessary hp,RayCost.upper hp⟩
