import DswFurther
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg

/-!
# Reduction of the short block to a primitive product kernel

The common-divisor transform below handles every monic modulus, including
non-squarefree levels. It is inverted with the polynomial Möbius function.
Both directions preserve the exponent after an arbitrarily small loss.
The same argument transports the two regions where unconditional estimates
are available. After this step, factors of H can be absorbed on either side.

Uses the approved Selberg identity (FruitG1Affine.Selberg), the divisor
estimates and inversion from DswFourMarginReflectionRectangle, and the boxes
and factorizations from DswStepRamanujanRoughCoeff. The near-level estimate
and the zero-column step were also obtained independently in discussion 14881.
That discussion motivated comparison with a normalization on the shorter side.
-/

namespace G018Transfer
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev Kernel (K : Type) [Field K] := K[X] → K[X] → K[X] → ℂ
def nz (K : Type) [Field K] [Fintype K] [DecidableEq K] (i : ℕ) :=
  (Mi.V K i).erase 0
def level (Q : K[X]) (d : ℕ) := (Mi.M K d).filter fun c => Q ∣ c
def row (A : Kernel K) (Q a : K[X]) (d j : ℕ) (f : K[X] → ℂ) :=
  ∑ l ∈ nz K j, f l * ∑ c ∈ level Q d, A c a l

def admissible (A : Kernel K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → H ≠ 0 → IsCoprime Q H →
    i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : K[X] → ℂ,
    (∑ m ∈ nz K i, ‖row A Q (H*m) d j f‖^2) ≤
    C * (Fintype.card K:ℝ)^(2*(1+ε)*d:ℝ) * ∑ l ∈ nz K j, ‖f l‖^2

def subrow (A : Kernel K) (Q a g : K[X]) (d j : ℕ) (f : K[X] → ℂ) :=
  ∑ l ∈ (nz K j).filter (fun l => g ∣ l),
    f l * ∑ c ∈ (level Q d).filter (fun c => g ∣ c), A (c/g) (a/g) (l/g)

lemma mem_nz {x : K[X]} {i : ℕ} :
    x ∈ nz K i ↔ x ≠ 0 ∧ x.natDegree < i := by
  rw [nz,Finset.mem_erase,Mi.memV]
  exact and_congr_right fun hx => (natDegree_lt_iff_degree_lt hx).symm

lemma mem_level {c Q : K[X]} {d : ℕ} :
    c ∈ level Q d ↔ (c.Monic ∧ c.natDegree = d) ∧ Q ∣ c := by
  rw [level,Finset.mem_filter,Mi.miff]

omit [Fintype K] [DecidableEq K] in
lemma cancel_div {g : K[X]} (hg : g ≠ 0) (t : K[X]) :
    g*t/g = t := by
  exact mul_left_cancel₀ hg (EuclideanDomain.mul_div_cancel' hg (dvd_mul_right _ _))

lemma nz_dvd_image (i : ℕ) {g : K[X]} (hg : g ≠ 0) :
    (nz K i).filter (fun x => g ∣ x) = (nz K (i - g.natDegree)).image (g * ·) := by
  ext y
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨h,x,rfl⟩
    obtain ⟨hne,hdeg⟩ := mem_nz.mp h
    have hx := right_ne_zero_of_mul hne
    rw [natDegree_mul hg hx] at hdeg
    exact ⟨x,mem_nz.mpr ⟨hx,by omega⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hne,hdeg⟩ := mem_nz.mp hx
    refine ⟨mem_nz.mpr ⟨mul_ne_zero hg hne,?_⟩,dvd_mul_right _ _⟩
    rw [natDegree_mul hg hne]
    omega

omit [Fintype K] [DecidableEq K] in
lemma transfer_dvd {a b h x : K[X]} (ha : a ≠ 0) (hh : IsCoprime h b) :
    a*b ∣ (a*h)*x ↔ b ∣ x := by
  rw [mul_assoc,mul_dvd_mul_iff_left ha]
  exact ⟨fun d => hh.symm.dvd_of_dvd_mul_left d, fun d => dvd_mul_of_dvd_right d h⟩

lemma level_image {s q t : K[X]} (hs : s.Monic) (ht : t.Monic)
    (hc : IsCoprime t q) (d : ℕ) (hd : (s*t).natDegree ≤ d) :
    (level (s*q) d).filter (fun x => s*t ∣ x) =
    (level q (d - (s*t).natDegree)).image (s*t * ·) := by
  ext y
  rw [Finset.mem_filter,Finset.mem_image]
  have hg := hs.mul ht
  constructor
  · rintro ⟨h,x,rfl⟩
    obtain ⟨⟨hm,he⟩,hq⟩ := mem_level.mp h
    have hx := hg.of_mul_monic_left hm
    rw [natDegree_mul hg.ne_zero hx.ne_zero] at he
    exact ⟨x,mem_level.mpr ⟨⟨hx,by omega⟩,(transfer_dvd hs.ne_zero hc).mp hq⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨hm,he⟩,hq⟩ := mem_level.mp hx
    refine ⟨mem_level.mpr ⟨⟨hg.mul hm,?_⟩,(transfer_dvd hs.ne_zero hc).mpr hq⟩,dvd_mul_right _ _⟩
    rw [natDegree_mul hg.ne_zero hm.ne_zero]
    omega

lemma subrow_eq (A : Kernel K) {g Q s q t : K[X]}
    (hs : s.Monic) (ht : t.Monic) (hg : s*t = g)
    (hQ : s*q = Q) (hc : IsCoprime t q)
    (y : K[X]) {d j : ℕ} (hd : g.natDegree ≤ d) (f : K[X] → ℂ) :
    subrow A Q (g*y) g d j f =
    row A q y (d-g.natDegree) (j-g.natDegree) (fun x => f (g*x)) := by
  subst Q g
  have hne := (hs.mul ht).ne_zero
  rw [subrow,level_image hs ht hc d hd,nz_dvd_image j hne,Finset.sum_image
      (fun _ _ _ _ e => mul_left_cancel₀ hne e)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cancel_div hne,cancel_div hne,Finset.sum_image
      (fun _ _ _ _ e => mul_left_cancel₀ hne e)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [cancel_div hne]

-- The two inequalities are monotone under division by the common content.
abbrev Region := ℕ → ℕ → ℕ → ℕ → Prop

def Stable (R : Region) : Prop := ∀ d r i j d' r' i' j' : ℕ, R d r i j →
  d'+r ≤ d+r' → d'+i'+j'+2*r ≤ d+i+j+2*r' → R d' r' i' j'

def strip (t : ℝ) : Region := fun d r i j =>
  (d:ℝ) ≤ r+t ∨ (d:ℝ)+i+j ≤ 2*r+t

lemma stable_strip (t : ℝ) : Stable (strip t) := by
  intro d r i j d' r' i' j' h h1 h2
  have ha : (d':ℝ)+r ≤ d+r' := by exact_mod_cast h1
  have hb : (d':ℝ)+i'+j'+2*r ≤ d+i+j+2*r' := by exact_mod_cast h2
  rcases h with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

def atRate (R : Region) (A : Kernel K) (ε C : ℝ) : Prop :=
  ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → H ≠ 0 → IsCoprime Q H →
    i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d → i+j+H.natDegree ≤ 2*d →
    R d Q.natDegree i j → ∀ f : K[X] → ℂ,
    (∑ m ∈ nz K i, ‖row A Q (H*m) d j f‖^2) ≤
    C * (Fintype.card K:ℝ)^(2*(1+ε)*d:ℝ) * ∑ l ∈ nz K j, ‖f l‖^2

def w (K : Type) [Fintype K] [Field K] (g : K[X]) : ℝ :=
   (Fintype.card K : ℝ)^g.natDegree

def expBound (K : Type) [Fintype K] (d : ℕ) (ε : ℝ) : ℝ :=
  (Fintype.card K:ℝ)^(2*(1+ε)*d:ℝ)

omit [DecidableEq K] in
lemma scale_rate {ε : ℝ} (he : 0 ≤ ε) {d : ℕ} {g : K[X]} (hd : g.natDegree ≤ d) :
    (w K g)^2 * expBound K (d-g.natDegree) ε ≤ expBound K d ε := by
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  unfold w expBound
  rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hq
  rw [Nat.cast_sub hd]
  push_cast
  nlinarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) g.natDegree)]

lemma fixed_g {A : Kernel K} {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C)
    {R : Region} (hrg : Stable R) (ha : atRate R A ε C)
    {Q H g : K[X]} (hQ : Q.Monic) (hH : H ≠ 0) (hh : IsCoprime Q H)
    (hg : g.Monic) {i j d : ℕ} (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree)
    (hr : Q.natDegree ≤ d) (hz : i+j+H.natDegree ≤ 2*d) (hgj : g.natDegree < j)
    (htest : R d Q.natDegree i j) (f : K[X] → ℂ) :
    (∑ m ∈ (nz K i).filter (fun m => g ∣ H*m),
      w K g ^ 2 * ‖subrow A Q (H*m) g d j f‖^2) ≤
      C * expBound K d ε * (∑ l ∈ (nz K j).filter (fun l => g ∣ l), ‖f l‖^2) := by
  obtain ⟨s,t,q,hs,ht,heg,heq,hqt⟩ := Mi.factor g Q hg
  obtain ⟨a,b,h,hma,hmb,he',eh,hhb⟩ := Mi.factor g H hg
  have h₀ : h ≠ 0 := right_ne_zero_of_mul (eh.symm ▸ hH : a*h ≠ 0)
  have hq := hs.of_mul_monic_left (show Monic (s*q) by rw [heq]; exact hQ)
  have hqh : IsCoprime q h :=
    (hh.of_isCoprime_of_dvd_left (show q ∣ Q by rw [← heq]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      (show h ∣ H by rw [← eh]; exact dvd_mul_left _ _)
  have hsdiv : s ∣ b := by
    have hc : IsCoprime s a :=
      (hh.of_isCoprime_of_dvd_left (show s ∣ Q by rw [← heq]; exact dvd_mul_right _ _)).of_isCoprime_of_dvd_right
        (show a ∣ H by rw [← eh]; exact dvd_mul_right _ _)
    exact hc.dvd_of_dvd_mul_left (by rw [he',←heg]; exact dvd_mul_right _ _)
  have hgd := hgj.le.trans (hj.trans hr)
  have e₁ : s.natDegree+t.natDegree = g.natDegree :=
    (natDegree_mul hs.ne_zero ht.ne_zero).symm.trans (congrArg natDegree heg)
  have e₂ : s.natDegree+q.natDegree = Q.natDegree :=
    (natDegree_mul hs.ne_zero hq.ne_zero).symm.trans (congrArg natDegree heq)
  have e₃ : a.natDegree+b.natDegree = g.natDegree :=
    (natDegree_mul hma.ne_zero hmb.ne_zero).symm.trans (congrArg natDegree he')
  have e₄ : a.natDegree+h.natDegree = H.natDegree :=
    (natDegree_mul hma.ne_zero h₀).symm.trans (congrArg natDegree eh)
  have e₅ := natDegree_le_of_dvd hsdiv hmb.ne_zero
  have hm : (nz K i).filter (fun m => g ∣ H*m) =
      (nz K (i-b.natDegree)).image (b * ·) := by
    rw [← nz_dvd_image i hmb.ne_zero]
    refine Finset.filter_congr fun m _ => ?_
    rw [← he',← eh,transfer_dvd hma.ne_zero hhb]
  by_cases hem : (level Q d).filter (fun c => g ∣ c) = ∅
  · have hzero (x : K[X]) : subrow A Q x g d j f = 0 := by simp [subrow,hem]
    simp only [hzero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,Finset.sum_const_zero]
    unfold expBound
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hedeg : q.natDegree ≤ d-g.natDegree := by
    have heq' := level_image hs ht hqt.symm d (by rwa [heg])
    rw [heg,heq] at heq'
    rw [heq'] at hem
    obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    obtain ⟨z,hz,_⟩ := Finset.mem_image.mp hc
    obtain ⟨⟨hz1,hz2⟩,hz3⟩ := mem_level.mp hz
    exact (natDegree_le_of_dvd hz3 hz1.ne_zero).trans hz2.le
  by_cases hbi : b.natDegree < i
  · have hp := ha q h (i-b.natDegree) (j-g.natDegree) (d-g.natDegree) hq h₀ hqh
      (by omega) (by omega) hedeg (by omega) (hrg _ _ _ _ _ _ _ _ htest (by omega) (by omega)) (fun x => f (g*x))
    rw [hm,nz_dvd_image j hg.ne_zero,Finset.sum_image
      (fun _ _ _ _ h => mul_left_cancel₀ hmb.ne_zero h),
      Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hg.ne_zero h),← Finset.mul_sum]
    have hrw (m : K[X]) : H*(b*m) = g*(h*m) := by rw [←eh,←he'];ring
    simp only [hrw,subrow_eq A hs ht heg heq hqt.symm _ hgd]
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_
    change w K g ^ 2 * (C * expBound K (d-g.natDegree) ε * _) ≤ _
    rw [← mul_assoc, mul_left_comm (w K g ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_rate hε hgd) hC.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hmp : (nz K i).filter (fun m => g ∣ H*m) = ∅ := by
      rw [hm]
      have hez : nz K (i-b.natDegree) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hxx := (mem_nz.mp hx).2
        omega
      rw [hez,Finset.image_empty]
    rw [hmp, Finset.sum_empty]
    unfold expBound
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def divisors (D : K[X] → Finset K[X]) (a : K[X]) (j : ℕ) :=
  (D a).filter (fun g => g.natDegree < j)

def comb (D : K[X] → Finset K[X]) (t : K[X] → ℂ) (A : Kernel K)
    (c a b : K[X]) : ℂ :=
  ∑ g ∈ (D c).filter (fun g => g ∣ a ∧ g ∣ b),
    (t g * (Fintype.card K : ℂ)^g.natDegree) * A (c/g) (a/g) (b/g)

lemma open_row (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (t : K[X] → ℂ) (A : Kernel K) (Q a : K[X]) (ha : a ≠ 0)
    (d j : ℕ) (f : K[X] → ℂ) :
    row (comb D t A) Q a d j f =
      ∑ g ∈ divisors D a j,
        (t g * (Fintype.card K:ℂ) ^ g.natDegree) * subrow A Q a g d j f := by
  let T := divisors D a j
  let B := fun g l c : K[X] => if g ∣ l then
    (if g ∣ c then A (c/g) (a/g) (l/g) else 0) else 0
  let W := fun g : K[X] => t g * (Fintype.card K:ℂ)^g.natDegree
  have hterm (l : K[X]) (hl : l ∈ nz K j) (c : K[X]) (hc : c ∈ level Q d) :
      comb D t A c a l = ∑ g ∈ T, W g * B g l c := by
    have hc0 := (mem_level.mp hc).1.1.ne_zero
    have he : (D c).filter (fun g => g ∣ a ∧ g ∣ l) =
        T.filter (fun g => g ∣ l ∧ g ∣ c) := by
      ext g
      dsimp only [T,divisors]
      rw [Finset.mem_filter,hD hc0,Finset.mem_filter,Finset.mem_filter,hD ha]
      constructor
      · rintro ⟨⟨gm,gc⟩,ga,gl⟩
        exact ⟨⟨⟨gm,ga⟩,(natDegree_le_of_dvd gl (mem_nz.mp hl).1).trans_lt
          (mem_nz.mp hl).2⟩,gl,gc⟩
      · rintro ⟨⟨⟨gm,ga⟩,_⟩,gl,gc⟩
        exact ⟨⟨gm,gc⟩,ga,gl⟩
    rw [comb,he,Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : g ∣ l <;> by_cases h' : g ∣ c <;> simp [W,B,h,h']
  calc
    _ = ∑ l ∈ nz K j, f l * ∑ c ∈ level Q d, ∑ g ∈ T, W g * B g l c :=
      Finset.sum_congr rfl fun l hl => congrArg (f l * ·)
        (Finset.sum_congr rfl (hterm l hl))
    _ = ∑ l ∈ nz K j, ∑ g ∈ T, W g * (f l * ∑ c ∈ level Q d, B g l c) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum,mul_left_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum,subrow,Finset.sum_filter]
      apply congrArg
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : g ∣ l <;> simp [B,hl,Finset.sum_filter]

omit [DecidableEq K] in
lemma square_bound (S : Finset K[X]) (t f : K[X] → ℂ) (ht : ∀ g, ‖t g‖ ≤ 1) :
    ‖∑ g ∈ S, (t g * (Fintype.card K:ℂ)^g.natDegree) * f g‖^2 ≤
      (S.card:ℝ) * ∑ g ∈ S, (w K g)^2 * ‖f g‖^2 := by
  have h (g : K[X]) :
      ‖(t g * (Fintype.card K:ℂ)^g.natDegree) * f g‖ ≤ w K g * ‖f g‖ := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_left (by positivity) (ht g)
  have h₁ := (norm_sum_le S _).trans (Finset.sum_le_sum (fun g _ => h g))
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,mul_pow] using
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun g => w K g * ‖f g‖))

def pool (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) :=
  (Finset.range j).biUnion (Mi.M K)

lemma mem_pool {j : ℕ} {g : K[X]} : g ∈ pool K j ↔ g.Monic ∧ g.natDegree < j := by
  rw [pool,Finset.mem_biUnion]
  constructor
  · rintro ⟨r,hr,hg⟩
    obtain ⟨hm,he⟩ := Mi.miff.mp hg
    exact ⟨hm,he.trans_lt (Finset.mem_range.mp hr)⟩
  · rintro ⟨hg,hd⟩
    exact ⟨_,Finset.mem_range.mpr hd, Mi.miff.mpr ⟨hg,rfl⟩⟩

lemma pool_eq (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    {a : K[X]} (ha : a ≠ 0) (j : ℕ) :
    divisors D a j = (pool K j).filter (fun g => g ∣ a) := by
  ext g
  rw [divisors,Finset.mem_filter,hD ha,Finset.mem_filter,mem_pool]
  tauto

lemma pool_energy (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    {j : ℕ} {T : ℝ} (hc : ∀ l ∈ nz K j, ((D l).card:ℝ) ≤ T) (f : K[X] → ℂ) :
    (∑ g ∈ pool K j, ∑ l ∈ (nz K j).filter (fun l => g ∣ l), ‖f l‖^2) ≤
      T * ∑ l ∈ nz K j, ‖f l‖^2 := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [←Finset.sum_filter,←pool_eq D hD (mem_nz.mp hl).1,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hc l hl)) (sq_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

lemma comb_total (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (t : K[X] → ℂ) (ht : ∀ g, ‖t g‖ ≤ 1)
    {A : Kernel K} {ε C T : ℝ} (he : 0 ≤ ε) (hC : 0 < C)
    (hT : 0 ≤ T) {R : Region} (hrg : Stable R) (ha : atRate R A ε C)
    {Q H : K[X]} (hQ : Q.Monic) (hH : H ≠ 0) (hh : IsCoprime Q H)
    {i j d : ℕ} (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree)
    (hr : Q.natDegree ≤ d) (hz : i+j+H.natDegree ≤ 2*d)
    (htest : R d Q.natDegree i j)
    (hm : ∀ m ∈ nz K i, ((D (H*m)).card:ℝ) ≤ T)
    (hl : ∀ l ∈ nz K j, ((D l).card:ℝ) ≤ T)
    (f : K[X] → ℂ) :
    (∑ m ∈ nz K i, ‖row (comb D t A) Q (H*m) d j f‖^2) ≤
      T * (C * expBound K d ε * (T * ∑ l ∈ nz K j, ‖f l‖^2)) := by
  let b := fun m g : K[X] => w K g^2 * ‖subrow A Q (H*m) g d j f‖^2
  have hnn : 0 ≤ C * expBound K d ε := by unfold expBound; positivity
  have hrow (m : K[X]) (h : m ∈ nz K i) :
      ‖row (comb D t A) Q (H*m) d j f‖^2 ≤
        T * ∑ g ∈ (pool K j).filter (fun g => g ∣ H*m), b m g := by
    have hne := mul_ne_zero hH (mem_nz.mp h).1
    rw [open_row D hD t A Q _ hne,← pool_eq D hD hne]
    refine (square_bound _ t (fun g => subrow A Q (H*m) g d j f) ht).trans ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hm m h)) (Finset.sum_nonneg
      fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hT
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pool_energy D hD hl f) hnn)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [← Finset.sum_filter]
  have hg' := mem_pool.mp hg
  exact fixed_g he hC hrg ha hQ hH hh hg'.1 hi hj hr hz hg'.2 htest _

-- Both incidences of a divisor cost only a divisor function. Allocate ε/2 to
-- the original estimate and ε/4 to each side, using degrees at most 2d.
lemma comb_rate (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (t : K[X] → ℂ) (ht : ∀ g, ‖t g‖ ≤ 1)
    {A : Kernel K} {R : Region} (hst : Stable R)
    {ε B C : ℝ} (hε : 0 < ε) (hB : 0 < B) (hC : 0 < C)
    (hc : ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (ε/4 * (x.natDegree:ℝ)))
    (hb : atRate R A (ε/2) B) :
    atRate R (comb D t A) ε (C^2 * B) := by
  intro Q H i j d hQ hH hcop hi hj hr hz htest f
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by dsimp only [q];exact_mod_cast Fintype.card_pos (α:=K)
  have hp : 0 < q := by linarith
  let T := C * q ^ (ε/2 * (d:ℝ))
  have hu {x : K[X]} (hx : x ≠ 0) (hd : x.natDegree ≤ 2*d) :
      ((D x).card:ℝ) ≤ T := by
    refine (hc _ hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq ?_) hC.le)
    have he : (x.natDegree:ℝ) ≤ 2*d := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_left he hε.le]
  have hm (m : K[X]) (hm : m ∈ nz K i) : ((D (H*m)).card : ℝ) ≤ T := by
    obtain ⟨hn,hd⟩ := mem_nz.mp hm
    exact hu (mul_ne_zero hH hn) (by rw [natDegree_mul hH hn];omega)
  have hl (l : K[X]) (hl : l ∈ nz K j) : ((D l).card : ℝ) ≤ T := by
    obtain ⟨hn,hd⟩ := mem_nz.mp hl
    exact hu hn (by omega)
  refine (comb_total D hD t ht (by positivity : 0 ≤ ε/2) hB
    (by dsimp only [T];positivity : 0 ≤ T) hst hb hQ hH hcop hi hj hr hz htest hm hl f).trans
    (le_of_eq ?_)
  dsimp only [T,expBound,q]
  rw [show 2*(1+ε)*(d:ℝ) = ε/2*d + (2*(1+ε/2)*d + ε/2*d) by ring,
    Real.rpow_add hp,Real.rpow_add hp]
  ring


-- Both incidences of a divisor cost only a divisor function. Allocate ε/2 to
-- the original estimate and ε/4 to each side, using degrees at most 2d.
lemma comb_preserves (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hτ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (η * (x.natDegree : ℝ)))
    (t : K[X] → ℂ) (ht : ∀ g, ‖t g‖ ≤ 1)
    {A : Kernel K} (ha : admissible A) : admissible (comb D t A) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := ha (ε/2) (by positivity)
  obtain ⟨C,hC,hc⟩ := hτ (ε/4) (by positivity)
  have st : Stable (fun _ _ _ _ => True) := by intro _ _ _ _ _ _ _ _ _ _ _;trivial
  have h : atRate (fun _ _ _ _ => True) A (ε/2) B :=
    fun Q H i j d hQ hH hh hi hj hr hz _ => hb Q H i j d hQ hH hh hi hj hr hz
  refine ⟨C^2 * B,by positivity,?_⟩
  intro Q H i j d hQ hH hh hi hj hr hz
  exact comb_rate D hD t ht st hε hB hC hc h Q H i j d hQ hH hh hi hj hr hz trivial

def shared (D : K[X] → Finset K[X]) (c a b : K[X]) :=
  (D c).filter fun g => g ∣ a ∧ g ∣ b

section
variable (D : K[X] → Finset K[X])
  (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
include hD

omit [Fintype K] [DecidableEq K] in
lemma shared_iff {c a b g : K[X]} (hc : c.Monic) :
    g ∈ shared D c a b ↔ (g.Monic ∧ g ∣ c) ∧ g ∣ a ∧ g ∣ b := by
  rw [shared,Finset.mem_filter,hD hc.ne_zero]

omit [Fintype K] [DecidableEq K] in
lemma shared_column {c a b k : K[X]} (hc : c.Monic)
    (hk : k ∈ shared D c a b) :
    (shared D c a b).filter (fun g => g ∣ k) = D k := by
  obtain ⟨⟨hm,hd⟩,ha,hb⟩ := (shared_iff D hD hc).mp hk
  ext g
  rw [Finset.mem_filter,shared_iff D hD hc,hD hm.ne_zero]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  · exact fun h => ⟨⟨⟨h.1,h.2.trans hd⟩,h.2.trans ha,h.2.trans hb⟩,h.2⟩

omit [Fintype K] in
lemma shared_image {c a b g : K[X]} (hc : c.Monic)
    (hg : g ∈ shared D c a b) :
    (shared D (c/g) (a/g) (b/g)).image (g * ·) =
      (shared D c a b).filter (fun k => g ∣ k) := by
  obtain ⟨⟨gm,gc⟩,ga,gb⟩ := (shared_iff D hD hc).mp hg
  have hdiv : ∀ {x : K[X]}, g ∣ x → ∀ y, (y ∣ x/g ↔ g*y ∣ x) := by
    intro x h y
    rw [← mul_dvd_mul_iff_left gm.ne_zero,EuclideanDomain.mul_div_cancel' gm.ne_zero h]
  have hmc : (c/g).Monic := gm.of_mul_monic_left (by
    rw [EuclideanDomain.mul_div_cancel' gm.ne_zero gc];exact hc)
  ext k
  rw [Finset.mem_image,Finset.mem_filter,shared_iff D hD hc]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [shared_iff D hD hmc,hdiv gc,hdiv ga,hdiv gb] at hy
    exact ⟨⟨⟨gm.mul hy.1.1,hy.1.2⟩,hy.2⟩,dvd_mul_right _ _⟩
  · rintro ⟨⟨⟨hkm,hkc⟩,hka,hkb⟩,y,rfl⟩
    exact ⟨y,(shared_iff D hD hmc).mpr
      ⟨⟨gm.of_mul_monic_left hkm,(hdiv gc y).mpr hkc⟩,
      (hdiv ga y).mpr hka,(hdiv gb y).mpr hkb⟩,rfl⟩
end

omit [Fintype K] [DecidableEq K] in
lemma divide_chain {g y x : K[X]} (hg : g ≠ 0) (hy : y ≠ 0)
    (hd : g*y ∣ x) : x/g/y = x/(g*y) := by
  apply mul_left_cancel₀ (mul_ne_zero hg hy)
  rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hg hy) hd,mul_assoc]
  have hx : g ∣ x := (dvd_mul_right g y).trans hd
  have hu : y ∣ x/g := (mul_dvd_mul_iff_left hg).mp
    (by rw [EuclideanDomain.mul_div_cancel' hg hx];exact hd)
  rw [EuclideanDomain.mul_div_cancel' hy hu,EuclideanDomain.mul_div_cancel' hg hx]

lemma comb_inverse (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (μ : K[X] → ℂ)
    (hμ : ∀ k : K[X], k.Monic → (∑ g ∈ D k, μ g) = if k = 1 then 1 else 0)
    (A : Kernel K) {c : K[X]} (hc : c.Monic) (a b : K[X]) :
    comb D μ (comb D (fun _ => 1) A) c a b = A c a b := by
  let S := shared D c a b
  let R := fun g : K[X] => (Fintype.card K:ℂ)^g.natDegree * A (c/g) (a/g) (b/g)
  have hinner (g : K[X]) (hg : g ∈ S) :
      (μ g * (Fintype.card K : ℂ)^g.natDegree) *
        comb D (fun _ => 1) A (c/g) (a/g) (b/g) =
        ∑ k ∈ S.filter (fun k => g ∣ k), μ g * R k := by
    obtain ⟨⟨gm,gc⟩,_,_⟩ := (shared_iff D hD hc).mp hg
    have hmc : (c/g).Monic := gm.of_mul_monic_left (by
      rw [EuclideanDomain.mul_div_cancel' gm.ne_zero gc];exact hc)
    have him := shared_image D hD hc hg
    change _ = ∑ k ∈ (shared D c a b).filter (fun k => g ∣ k), μ g * R k
    rw [←him,Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ gm.ne_zero h),
      comb,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have ym := ((shared_iff D hD hmc).mp hy).1.1
    have he : g*y ∈ (shared D c a b).filter (fun k => g ∣ k) :=
      him ▸ (show g*y ∈ (shared D (c/g) (a/g) (b/g)).image (g * ·) from
        Finset.mem_image_of_mem (g * ·) hy)
    obtain ⟨⟨_,hd⟩,ha,hb⟩ := (shared_iff D hD hc).mp (Finset.mem_filter.mp he).1
    dsimp only [R]
    rw [divide_chain gm.ne_zero ym.ne_zero hd,divide_chain gm.ne_zero ym.ne_zero ha,
      divide_chain gm.ne_zero ym.ne_zero hb,natDegree_mul gm.ne_zero ym.ne_zero,pow_add]
    ring
  have h1 : (1:K[X]) ∈ S := (shared_iff D hD hc).mpr
    ⟨⟨monic_one,one_dvd _⟩,one_dvd _,one_dvd _⟩
  calc
    _ = ∑ g ∈ S, ∑ k ∈ S.filter (fun k => g ∣ k), μ g * R k :=
      Finset.sum_congr rfl hinner
    _ = ∑ k ∈ S, (if k = 1 then 1 else (0:ℂ)) * R k := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm := ((shared_iff D hD hc).mp hk).1.1
      rw [←Finset.sum_filter, ←Finset.sum_mul]
      change (∑ g ∈ (shared D c a b).filter (fun g => g ∣ k), μ g) * R k = _
      rw [shared_column D hD hc hk,hμ k hm]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp [R,EuclideanDomain.div_one]
      · intro k _ hk
        simp [hk]

lemma adm_ext {A B : Kernel K} (he : ∀ c : K[X], c.Monic → ∀ a b, A c a b = B c a b)
    (ha : admissible A) : admissible B := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := ha ε hε
  refine ⟨C,hC,?_⟩
  intro Q H i j d hQ hH hh hi hj hr hz f
  refine le_trans (le_of_eq ?_) (h Q H i j d hQ hH hh hi hj hr hz f)
  refine Finset.sum_congr rfl fun m _ => ?_
  have eq : row B Q (H*m) d j f = row A Q (H*m) d j f := by
    refine Finset.sum_congr rfl fun l _ => congrArg (f l * ·) ?_
    exact Finset.sum_congr rfl fun c hc =>
      (he c (mem_level.mp hc).1.1 (H*m) l).symm
  rw [eq]

theorem symmetric_iff (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hτ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (η * (x.natDegree : ℝ)))
    (μ : K[X] → ℂ) (hμ : ∀ k : K[X], k.Monic →
      (∑ g ∈ D k, μ g) = if k = 1 then 1 else 0)
    (hm : ∀ g, ‖μ g‖ ≤ 1)
    (A B : Kernel K) (he : ∀ c : K[X], c.Monic → ∀ a b,
      A c a b = comb D (fun _ => 1) B c a b) :
    admissible A ↔ admissible B := by
  constructor
  · intro ha
    have hc := adm_ext he ha
    have ht := comb_preserves D hD hτ μ hm hc
    exact adm_ext (fun _ h x y => comb_inverse D hD μ hμ B h x y) ht
  · intro hb
    have ht := comb_preserves D hD hτ (fun _ => 1) (by simp) hb
    exact adm_ext (fun c h a b => (he c h a b).symm) ht

-- The full estimate on functions vanishing at zero and the same estimate
-- on functions on the punctured box differ only by extension by zero.
theorem punctured {A : Kernel K} :
    admissible A ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      ∀ f : K[X] → ℂ, f 0 = 0 →
        (∑ m ∈ nz K i, ‖∑ l ∈ Mi.V K j,
          f l * ∑ c ∈ level Q d, A c (H*m) l‖^2) ≤
          C * (Fintype.card K:ℝ)^(2*(1+ε)*d:ℝ) * ∑ l ∈ Mi.V K j, ‖f l‖^2 := by
  constructor
  · intro ha ε he
    obtain ⟨C,hC,h⟩ := ha ε he
    refine ⟨C,hC,?_⟩
    rintro Q H r i j d hQ rfl hH hh _ hi hj hr hz f hf
    have h0 : (0 : K[X]) ∈ Mi.V K j := Mi.memV.mpr (by simp)
    have hrw (m : K[X]) :
        (∑ l ∈ Mi.V K j, f l * ∑ c ∈ level Q d, A c (H*m) l) =
          row A Q (H*m) d j f := by
      rw [← Finset.add_sum_erase _ _ h0,hf,zero_mul,zero_add];rfl
    simp_rw [hrw]
    rw [← Finset.add_sum_erase _ (fun l => ‖f l‖^2) h0, hf, norm_zero]
    simpa only [nz,sq,zero_mul,zero_add] using h Q H i j d hQ hH hh hi hj hr hz f
  · intro ha ε he
    obtain ⟨C,hC,h⟩ := ha ε he
    refine ⟨C,hC,?_⟩
    intro Q H i j d hQ hH hh hi hj hr hz f
    by_cases hi0 : 1 ≤ i
    · let w := fun l : K[X] => if l = 0 then (0:ℂ) else f l
      have h0 : w 0 = 0 := ite_eq_left rfl
      have hv : (0 : K[X]) ∈ Mi.V K j := Mi.memV.mpr (by simp)
      have hrow (m : K[X]) :
          (∑ l ∈ Mi.V K j, w l * ∑ c ∈ level Q d, A c (H*m) l) =
            row A Q (H*m) d j f := by
        rw [← Finset.add_sum_erase _ _ hv,h0,zero_mul,zero_add]
        refine Finset.sum_congr rfl fun l hl => ?_
        exact congrArg (· * _) (ite_eq_right (Finset.mem_erase.mp hl).1)
      have htot : (∑ l ∈ Mi.V K j, ‖w l‖^2) = ∑ l ∈ nz K j, ‖f l‖^2 := by
        rw [← Finset.add_sum_erase _ _ hv,h0,norm_zero,show (0:ℝ)^2=0 by norm_num,zero_add]
        exact Finset.sum_congr rfl fun l hl => by
          simp only [w,ite_eq_right (Finset.mem_erase.mp hl).1]
      have hg := h Q H _ i j d hQ rfl hH hh hi0 hi hj hr hz w h0
      simpa only [hrow,htot] using hg
    · have hem : nz K i = ∅ := by
        exact Finset.eq_empty_of_forall_notMem fun m h => by have := (mem_nz.mp h).2;omega
      rw [hem,Finset.sum_empty]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

open scoped ComplexConjugate

def form (U V : Finset K[X]) (F : K[X] → K[X] → ℂ) (L : ℝ) : Prop :=
  ∀ f : K[X] → ℂ, (∑ x ∈ U, ‖∑ y ∈ V, f y * F x y‖^2) ≤ L * ∑ y ∈ V, ‖f y‖^2

omit [Fintype K] [DecidableEq K] in
lemma transpose {U V : Finset K[X]} {F : K[X] → K[X] → ℂ}
    {L : ℝ} (hL : 0 ≤ L) (h : form U V F L) :
    form V U (fun y x => F x y) L := by
  intro f
  let g := fun y => ∑ x ∈ U, f x * F x y
  let b := fun x => ∑ y ∈ V, conj (g y) * F x y
  let T := ∑ y ∈ V, ‖g y‖^2
  let S := ∑ x ∈ U, ‖f x‖^2
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (∑ x ∈ U, f x * b x) = (T:ℂ) := by
    dsimp only [b,T]
    rw [Complex.ofReal_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    unfold g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hb : (∑ x ∈ U, ‖b x‖^2) ≤ L*T := by
    simpa only [b,T,Complex.norm_conj] using h (fun y => conj (g y))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq U (fun x => ‖f x‖) (fun x => ‖b x‖)
  have ht' : T^2 ≤ S * (L*T) := by
    have hd := norm_sum_le U (fun x => f x * b x)
    rw [e, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hd
    simp only [norm_mul] at hd
    exact ((pow_le_pow_left₀ ht hd 2).trans hc).trans (mul_le_mul_of_nonneg_left hb hs)
  change T ≤ L*S
  rcases ht.eq_or_lt with eq|pos
  · exact eq.ge.trans (mul_nonneg hL hs)
  · exact le_of_mul_le_mul_right (by nlinarith only [ht']) pos

omit [Fintype K] in
lemma embed {U V U' V' : Finset K[X]} {F F' : K[X] → K[X] → ℂ}
    (p q : K[X] → K[X]) (hp : Function.Injective p) (hq : Function.Injective q)
    (hU : U.image p ⊆ U') (hV : V.image q ⊆ V')
    (hrel : ∀ x y : K[X], F x y = F' (p x) (q y)) {L : ℝ}
    (h : form U' V' F' L) : form U V F L := by
  classical
  intro f
  let g := fun z => if z ∈ V.image q then f (Function.invFun q z) else 0
  have key (z : K[X]) (hz : z ∈ V) : g (q z) = f z := by
    dsimp only [g]
    rw [ite_eq_left (Finset.mem_image_of_mem _ hz),Function.leftInverse_invFun hq z]
  have he : (∑ z ∈ V', ‖g z‖^2) = ∑ y ∈ V, ‖f y‖^2 := by
    have h₁ := Finset.sum_subset (f:=fun z => ‖g z‖^2) hV
      (fun z _ hz => by dsimp only [g];rw [ite_eq_right hz];simp)
    rw [← h₁, Finset.sum_image hq.injOn]
    exact Finset.sum_congr rfl fun z hz => by rw [key z hz]
  let val := fun z => ‖∑ t ∈ V', g t * F' z t‖^2
  have hv (x : K[X]) : ‖∑ y ∈ V, f y * F x y‖^2 = val (p x) := by
    have h₁ := Finset.sum_subset (f:=fun z => g z * F' (p x) z) hV
      (fun z _ hz => by dsimp only [g];rw [ite_eq_right hz];simp)
    dsimp only [val]
    rw [←h₁,Finset.sum_image hq.injOn]
    exact congrArg (fun a : ℂ => ‖a‖^2)
      (Finset.sum_congr rfl fun z hz => by rw [key z hz,hrel])
  calc
    _ = ∑ x ∈ U, val (p x) := Finset.sum_congr rfl fun x _ => hv x
    _ = ∑ x ∈ U.image p, val x := (Finset.sum_image hp.injOn).symm
    _ ≤ ∑ x ∈ U', val x :=
      Finset.sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by rw [← he];exact h g

def prodKer (U : K[X] → K[X] → ℂ) : Kernel K := fun c a b => U c (a*b)
def entry (U : K[X] → K[X] → ℂ) (Q H : K[X]) (d : ℕ) (m l : K[X]) :=
  ∑ c ∈ level Q d, U c (H*m*l)

lemma enlarge {i j : ℕ} {a : K[X]} (ha : a ≠ 0) (h : i + a.natDegree ≤ j) :
    (nz K i).image (a * ·) ⊆ nz K j := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hne,hdeg⟩ := mem_nz.mp hx
  refine mem_nz.mpr ⟨mul_ne_zero ha hne,?_⟩
  rw [natDegree_mul ha hne]
  omega

lemma pad {i j I J d : ℕ} {Q H A B h : K[X]} {U : K[X] → K[X] → ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (he : H = h*A*B)
    (hi : i + A.natDegree ≤ I) (hj : j + B.natDegree ≤ J)
    {L : ℝ} (hb : form (nz K I) (nz K J) (entry U Q h d) L) :
    form (nz K i) (nz K j) (entry U Q H d) L := by
  apply embed (A * ·) (B * ·) (fun _ _ hx => mul_left_cancel₀ hA hx)
    (fun _ _ hx => mul_left_cancel₀ hB hx) (enlarge hA hi) (enlarge hB hj) _ hb
  intro m l
  unfold entry
  exact Finset.sum_congr rfl fun c _ => by rw [he,show h*A*B*m*l=h*(A*m)*(B*l) by ring]

lemma entry_transpose {Q H : K[X]} {d i j : ℕ} {U : K[X] → K[X] → ℂ}
    {L : ℝ} (hL : 0 ≤ L) (h : form (nz K i) (nz K j) (entry U Q H d) L) :
    form (nz K j) (nz K i) (entry U Q H d) L := by
  have h' := transpose hL h
  have he : (fun y x => entry U Q H d x y) = entry U Q H d := by
    funext m l
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_right_comm H l m]
  rwa [he] at h'

def Primitive (r i : ℕ) (H : K[X]) : Prop :=
  ∀ g : K[X], g.Monic → g ∣ H → 0 < g.natDegree → r < i + g.natDegree

def Boundary (U : K[X] → K[X] → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (Q H : K[X]) (i j d : ℕ),
    Q.Monic → H.Monic → IsCoprime Q H →
    1 ≤ i → i ≤ j → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d →
    (i = Q.natDegree ∨ i+j+H.natDegree = 2*d) →
    Primitive Q.natDegree i H →
    form (nz K i) (nz K j) (entry U Q H d) (C * expBound K d ε)

-- A factor can be moved to the shorter side regardless of its common factors with c.
-- This uses the product entry, not an inverse of the factor modulo c.
lemma stretch {U : K[X] → K[X] → ℂ} {Q : K[X]} {d : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (_hr : Q.natDegree ≤ d)
    (edge : ∀ (H : K[X]) (i j : ℕ),
      H.Monic → IsCoprime Q H → 1 ≤ i → i ≤ j → j ≤ Q.natDegree →
      i+j+H.natDegree ≤ 2*d →
      (i = Q.natDegree ∨ i+j+H.natDegree = 2*d) →
      Primitive Q.natDegree i H →
      form (nz K i) (nz K j) (entry U Q H d) L)
    (k : ℕ) :
    ∀ (H : K[X]) (i j : ℕ), H.Monic → IsCoprime Q H → 1 ≤ i → 1 ≤ j →
    i ≤ Q.natDegree → j ≤ Q.natDegree → i+j+H.natDegree ≤ 2*d → 2*d-(i+j) ≤ k →
    form (nz K i) (nz K j) (entry U Q H d) L := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have sorted (H : K[X]) (i j : ℕ) (hH : H.Monic) (hc : IsCoprime Q H)
        (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ Q.natDegree)
        (hsize : i+j+H.natDegree ≤ 2*d) (hk : 2*d-(i+j) ≤ k) :
        form (nz K i) (nz K j) (entry U Q H d) L := by
      by_cases hb : i = Q.natDegree ∨ i+j+H.natDegree = 2*d
      · by_cases hf : Primitive Q.natDegree i H
        · exact edge H i j hH hc h1 hij hj hsize hb hf
        unfold Primitive at hf
        push Not at hf
        obtain ⟨g,hg,hgH,hg0,hg'⟩ := hf
        obtain ⟨h,he⟩ := hgH
        have hm := hg.of_mul_monic_left (show (g*h).Monic by rw [←he];exact hH)
        have hh := hc.of_isCoprime_of_dvd_right (show h ∣ H by rw [he]; exact dvd_mul_left _ _)
        have eh : H.natDegree = g.natDegree+h.natDegree := by
          rw [he,natDegree_mul hg.ne_zero hm.ne_zero]
        have h' := ih (2*d-(i+g.natDegree+j)) (by omega) h (i+g.natDegree) j
          hm hh (by omega) (by omega) hg' hj (by omega) le_rfl
        exact pad hg.ne_zero one_ne_zero (by rw [he,mul_one,mul_comm]) le_rfl
          (by rw [natDegree_one];omega) h'
      · have h' := ih (2*d-(i+1+j)) (by omega) H (i+1) j hH hc
          (by omega) (by omega) (by omega) hj (by omega) le_rfl
        exact pad one_ne_zero one_ne_zero (by simp) (by simp) (by simp) h'
    intro H i j hH hc hi hj hi' hj' hsize hk
    rcases le_total i j with h|h
    · exact sorted H i j hH hc hi h hj' hsize hk
    · exact entry_transpose hL (sorted H j i hH hc hj h hi' (by omega) (by omega))

lemma empty_nz (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    nz K 0 = ∅ := Finset.eq_empty_of_forall_notMem (by
      intro x hx; have := (mem_nz.mp hx).2;omega)

theorem boundary_iff (U : K[X] → K[X] → ℂ) :
    admissible (prodKer U) ↔ Boundary U := by
  constructor
  · intro ha ε he
    obtain ⟨C,hC,h⟩ := ha ε he
    refine ⟨C,hC,?_⟩
    intro Q H i j d hQ hH hh _ hij hj hr hz _ _
    exact h Q H i j d hQ hH.ne_zero hh (hij.trans hj) hj hr hz
  · intro he ε hε
    obtain ⟨C,hC,h⟩ := he ε hε
    refine ⟨C,hC,?_⟩
    intro Q H i j d hQ hH hh hi hj hr hz
    have hL : 0 ≤ C * expBound K d ε := by unfold expBound;positivity
    by_cases hi0 : i=0
    · intro f
      rw [hi0,empty_nz,Finset.sum_empty]
      exact mul_nonneg hL (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hj0 : j=0
    · intro f
      simp [row,hj0,empty_nz]
    obtain ⟨a,ha⟩ := (normalize_dvd_iff.mpr (dvd_refl H) : normalize H ∣ H)
    have hm := monic_normalize hH
    have h₀ := right_ne_zero_of_mul (show normalize H * a ≠ 0 by rwa [← ha])
    have h₁ : a.natDegree = 0 := by
      have hh' := congrArg Polynomial.natDegree ha
      rw [natDegree_mul hm.ne_zero h₀, natDegree_normalize] at hh'
      omega
    have hs := stretch (U:=U) hL hr
      (fun W i' j' hw hc hp hs hj' hsum hb hf =>
        h Q W i' j' d hQ hw hc hp hs hj' hr hsum hb hf) (2*d)
      (normalize H) i j hm (hh.of_isCoprime_of_dvd_right ⟨a,ha⟩)
      (by omega) (by omega) hi hj (by rwa [natDegree_normalize]) (by omega)
    exact pad h₀ one_ne_zero (by rw [mul_one];exact ha) (by rw [h₁];omega)
      (by rw [natDegree_one];omega) hs

def strips (A : Kernel K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t →
    atRate (strip t) A ε (B * (Fintype.card K:ℝ)^(2*t:ℝ))

lemma strip_preserves (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hτ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (η * (x.natDegree : ℝ)))
    (t : K[X] → ℂ) (ht : ∀ g, ‖t g‖ ≤ 1)
    {A : Kernel K} (ha : strips A) : strips (comb D t A) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := ha (ε/2) (by positivity)
  obtain ⟨C,hC,hc⟩ := hτ (ε/4) (by positivity)
  refine ⟨C^2 * B,by positivity,?_⟩
  intro x hx
  rw [mul_assoc]
  exact comb_rate D hD t ht (stable_strip _) hε (by positivity) hC hc (hb x hx)

lemma strips_ext {A B : Kernel K} (he : ∀ c : K[X], c.Monic → ∀ a b, A c a b = B c a b)
    (ha : strips A) : strips B := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := ha ε hε
  refine ⟨C,hC,?_⟩
  intro t ht Q H i j d hQ hH hh hi hj hr hz hu f
  refine le_trans (le_of_eq ?_) (h t ht Q H i j d hQ hH hh hi hj hr hz hu f)
  refine Finset.sum_congr rfl fun m _ => ?_
  have eq : row B Q (H*m) d j f = row A Q (H*m) d j f := by
    refine Finset.sum_congr rfl fun l _ => congrArg (f l * ·) ?_
    exact Finset.sum_congr rfl fun c hc =>
      (he c (mem_level.mp hc).1.1 (H*m) l).symm
  rw [eq]

def interior (U : K[X] → K[X] → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (Q H : K[X]) (i j d : ℕ),
    Q.Monic → H.Monic → IsCoprime Q H →
    1 ≤ i → i ≤ j → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d →
    (i = Q.natDegree ∨ i+j+H.natDegree = 2*d) →
    Primitive Q.natDegree i H →
    ε*d < ((d-Q.natDegree:ℕ):ℝ) →
    2*(Q.natDegree:ℝ)+ε*d < (d:ℝ)+i+j →
    form (nz K i) (nz K j) (entry U Q H d) (C * expBound K d ε)

lemma interior_iff {U : K[X] → K[X] → ℂ} (hu : strips (prodKer U)) :
    admissible (prodKer U) ↔ interior U := by
  rw [boundary_iff]
  constructor
  · intro h ε hε
    obtain ⟨C,hC,h'⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro Q H i j d hQ hH hh hi hij hj hr hz hv hp _ _
    exact h' Q H i j d hQ hH hh hi hij hj hr hz hv hp
  · intro h ε hε
    obtain ⟨A,hA,ha⟩ := h (ε/2) (by positivity)
    obtain ⟨B,hB,hb⟩ := hu (ε/2) (by positivity)
    refine ⟨A+B,by positivity,?_⟩
    intro Q H i j d hQ hH hh hi hij hj hr hz hv hp f
    let q : ℝ := Fintype.card K
    have hq : 1 ≤ q := by dsimp only [q];exact_mod_cast Fintype.card_pos (α := K)
    have hq0 : 0 < q := by linarith
    have hn : 0 ≤ ∑ l ∈ nz K j, ‖f l‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases ht : strip (ε/2*d) d Q.natDegree i j
    · have hx := hb (ε/2*d) (by positivity) Q H i j d hQ hH.ne_zero hh (hij.trans hj)
        hj hr hz ht f
      rw [mul_assoc B,← Real.rpow_add hq0,
        show 2*(ε/2*d)+2*(1+ε/2)*d = 2*(1+ε)*d by ring] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B) (by positivity)) hn)
    · unfold strip at ht
      push Not at ht
      have hm : ε/2*d < ((d-Q.natDegree:ℕ):ℝ) := by rw [Nat.cast_sub hr];linarith
      refine (ha Q H i j d hQ hH hh hi hij hj hr hz hv hp hm ht.2 f).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hn
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hq
        (by nlinarith [Nat.cast_nonneg (α:=ℝ) d])) (by unfold expBound;positivity) (by positivity)

lemma strips_of_uniform (A : Kernel K)
    (hU : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧
      ∀ γ : ℝ, η ≤ γ → atRate (fun d r i j => strip (γ*d) d r i j) A γ B) :
    strips A := by
  intro η hη
  obtain ⟨B,hB,h⟩ := hU η hη
  refine ⟨B,hB,?_⟩
  intro t ht Q H i j d hQ hH hh hi hj hr hz hc f
  by_cases hd : d = 0
  · have h0 : i = 0 := by omega
    rw [h0, empty_nz, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let γ := η + t/d
  have hγ : η ≤ γ := le_add_of_nonneg_right (by positivity)
  have hge : t ≤ γ*d := by
    dsimp [γ];rw [add_mul,div_mul_cancel₀ _ hp.ne'];linarith [mul_pos hη hp]
  have hreg : strip (γ*d) d Q.natDegree i j := by
    unfold strip at *
    rcases hc with hc|hc
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hw := h γ hγ Q H i j d hQ hH hh hi hj hr hz hreg f
  have hq : (0:ℝ) < Fintype.card K := by positivity
  have he : 2*(1+γ)*d = 2*t+2*(1+η)*d := by
    dsimp [γ]
    field_simp
    ring
  rw [he,Real.rpow_add hq,←mul_assoc B] at hw
  exact hw

lemma strips_product (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hτ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (η * (x.natDegree : ℝ)))
    (μ : K[X] → ℂ) (hμ : ∀ k : K[X], k.Monic →
      (∑ g ∈ D k, μ g) = if k = 1 then 1 else 0)
    (hm : ∀ g, ‖μ g‖ ≤ 1)
    (A B : Kernel K) (he : ∀ c : K[X], c.Monic → ∀ a b,
      A c a b = comb D (fun _ => 1) B c a b)
    (ha : strips A) : strips B := by
  have h := strip_preserves D hD hτ μ hm (strips_ext he ha)
  exact strips_ext (fun _ hc x y => comb_inverse D hD μ hμ B hc x y) h

def on_full_box (A : Kernel K) (ε C : ℝ) (R : Region) : Prop :=
  ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → H ≠ 0 → IsCoprime Q H →
    i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d → i+j+H.natDegree ≤ 2*d →
    R d Q.natDegree i j → ∀ f : K[X] → ℂ, f 0 = 0 →
      (∑ m ∈ nz K i, ‖∑ l ∈ Mi.V K j,
        f l * ∑ c ∈ level Q d, A c (H*m) l‖^2) ≤
      C * expBound K d ε * ∑ l ∈ Mi.V K j, ‖f l‖^2

lemma from_full_box {A : Kernel K} {ε C : ℝ} {R : Region} (h : on_full_box A ε C R) :
    atRate R A ε C := by
  intro Q H i j d hQ hH hh hi hj hr hz hc f
  let v := fun x : K[X] => if x = 0 then (0:ℂ) else f x
  have h0 : v 0 = 0 := ite_eq_left rfl
  have hv : (0 : K[X]) ∈ Mi.V K j := Mi.memV.mpr (by simp)
  have hrow (m : K[X]) :
      (∑ l ∈ Mi.V K j, v l * ∑ c ∈ level Q d, A c (H*m) l) =
        row A Q (H*m) d j f := by
    rw [← Finset.add_sum_erase _ _ hv,h0,zero_mul,zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    exact congrArg (· * _) (ite_eq_right (Finset.mem_erase.mp hl).1)
  have htot : (∑ l ∈ Mi.V K j, ‖v l‖^2) = ∑ l ∈ nz K j, ‖f l‖^2 := by
    rw [← Finset.add_sum_erase _ _ hv,h0,norm_zero,show (0:ℝ)^2=0 by norm_num,zero_add]
    exact Finset.sum_congr rfl fun l hl => by simp only [v,ite_eq_right (Finset.mem_erase.mp hl).1]
  have hg := h Q H i j d hQ hH hh hi hj hr hz hc v h0
  simp only [hrow,htot] at hg
  exact hg

lemma easy_strips (A : Kernel K)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧
        ∀ γ : ℝ, η ≤ γ → on_full_box A γ B
          (fun d r i j => (d:ℝ)+i+j ≤ 2*r+γ*d))
    (hnear : ∀ γ : ℝ, 0 < γ → on_full_box A γ 1
        (fun d r _ _ => ((d-r:ℕ):ℝ) ≤ γ*d)) :
    strips A := by
  apply strips_of_uniform
  intro η hη
  obtain ⟨B,hB,h⟩ := hsmall η hη
  refine ⟨1+B,by positivity,?_⟩
  intro γ hγ
  apply from_full_box
  intro Q H i j d hQ hH hh hi hj hr hz hx f hf
  have hE : 0 ≤ expBound K d γ := by unfold expBound; positivity
  have hs : 0 ≤ ∑ l ∈ Mi.V K j, ‖f l‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hx with hl | hl
  · have h' : ((d-Q.natDegree:ℕ):ℝ) ≤ γ*d := by rw [Nat.cast_sub hr];linarith
    refine (hnear γ (lt_of_lt_of_le hη hγ) Q H i j d hQ hH hh hi hj hr hz h' f hf).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE) hs
  · refine (h γ hγ Q H i j d hQ hH hh hi hj hr hz hl f hf).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE) hs

theorem reduce_product (D : K[X] → Finset K[X])
    (hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A))
    (hτ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x : K[X], x ≠ 0 →
      ((D x).card : ℝ) ≤ C * (Fintype.card K:ℝ) ^ (η * (x.natDegree : ℝ)))
    (μ : K[X] → ℂ) (hμ : ∀ k : K[X], k.Monic →
      (∑ g ∈ D k, μ g) = if k = 1 then 1 else 0)
    (hm : ∀ g, ‖μ g‖ ≤ 1)
    (A : Kernel K) (U : K[X] → K[X] → ℂ) (he : ∀ c : K[X], c.Monic → ∀ a b,
      A c a b = comb D (fun _ => 1) (prodKer U) c a b)
    (ha : strips A) :
    admissible A ↔ interior U :=
  (symmetric_iff D hD hτ μ hμ hm A _ he).trans (interior_iff
    (strips_product D hD hτ μ hμ hm A _ he ha))

end
noncomputable section
open Polynomial Finset OddTwin.Char3Prop26Closure OddTwin.Char3ReflectionEngine
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

def slice (ψ : K → ℂ) (c z : K[X]) := G018Dsw.Ksum ψ c z 1

private lemma one_sum (χ : AddChar K ℂ) (c a b : K[X]) (hc : c.Monic) :
    G018Dsw.Ksum χ c a b = polyKloostermanSum χ c a b :=
  G018Dsw.inverse_reindex χ c a b hc (polyModInv c)
    (fun {_x _y} h e => dvd_sub_polyModInv_of_mul_sub_one h e)

private lemma selberg (χ : AddChar K ℂ) (hχ : χ ≠ 1)
    (c : K[X]) (hc : c.Monic) (a b : K[X]) :
    G018Dsw.Ksum χ c a b =
    comb monicDivisors (fun _ => 1) (prodKer (slice χ)) c a b := by
  rw [one_sum χ _ _ _ hc, FruitG1Affine.Selberg.identity hc hχ]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hc' := (div_monic_of_mem_monicDivisors hc (Finset.mem_filter.mp hg).1).1
  dsimp only [prodKer,slice]
  rw [one_sum χ _ _ _ hc',one_mul]

omit [Fintype K] in
private lemma mobius_bound (g : K[X]) : ‖(OddTwin.moebius K g : ℂ)‖ ≤ 1 := by
  unfold OddTwin.moebius
  by_cases hs : Squarefree g
  · rw [hs.moebius_eq]
    push_cast
    rw [norm_pow,norm_neg,norm_one,one_pow]
  · simp [UniqueFactorizationMonoid.moebius, hs]

set_option maxHeartbeats 1800000 in
private lemma direct_strips (χ : AddChar K ℂ) (hχ : χ ≠ 1)
    (hn : ∀ x, ‖χ x‖ = 1) (ho : Odd (Fintype.card K)) :
    strips (G018Dsw.Ksum χ) := by
  have ha : ∀ a b, χ (a+b) = χ a * χ b := χ.map_add_eq_mul'
  have hne : ∃ x, χ x ≠ 1 := by
    by_contra! h;apply hχ;ext x;exact h x
  apply easy_strips
  · intro η hη
    obtain ⟨C,hC,hτ⟩ := card_monicDivisors_le_rpow (F:=K)
      (show (0:ℝ)<η/3 by positivity)
    refine ⟨C^3, by positivity, ?_⟩
    intro γ hγ Q H i j d hQ _ _ _ _ hr _ hsize f hf
    let D : K[X] → Finset K[X] := monicDivisors
    have hD : ∀ {x A : K[X]}, A ≠ 0 → (x ∈ D A ↔ x.Monic ∧ x ∣ A) := by
      intro x A h; exact mem_monicDivisors_iff h
    have ht (x : K[X]) (hx : x ≠ 0) :
        ((D x).card:ℝ) ≤ C*(Fintype.card K:ℝ)^(γ/3 * (x.natDegree:ℝ)) := by
      refine (hτ x hx).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast Fintype.card_pos (α := K)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hw (c a b : K[X]) (hc : c.Monic) :
        ‖G018Dsw.Ksum χ c a b‖^2 ≤ ((D c).card:ℝ)^2 *
          (Fintype.card K:ℝ)^c.natDegree * G018Dsw.ν (D c) b := by
      rw [one_sum χ _ _ _ hc]
      have hfac : (2:ℝ) ^ (OddTwin.AsymmetricRough.factorSet c).card ≤ ((D c).card:ℝ) := by
        dsimp only [D]
        exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hc.ne_zero
      exact G018Dsw.common_majorant D hD (a:=a) (b:=b) hc hfac
        (FruitG1Affine.CompositeWeil.bound ho hc hχ a b) (norm_nonneg _)
    exact G018Dsw.weil_block χ D hD hw hC ht hQ rfl hr hsize f hf
  · intro γ _ Q H i j d hQ _ hh hi hj hr _ hsize f _
    rw [one_mul]
    exact G018Dsw.thin_block ha hn hne hQ rfl hh hi hj hr hsize f

theorem kl_iff (ψ : K → ℂ) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (hn : ∀ x, ‖ψ x‖ = 1) (hne : ∃ x, ψ x ≠ 1) (ho : Odd (Fintype.card K)) :
    admissible (G018Dsw.Ksum ψ) ↔ interior (slice ψ) := by
  let χ : AddChar K ℂ := ⟨ψ,G018Dsw.add_zero ψ ha hn,ha⟩
  have hχ : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := hne
    exact fun h => hx (show χ x = 1 by rw [h, one_apply])
  exact reduce_product monicDivisors (by intro x A h;exact mem_monicDivisors_iff h)
    (fun η h => card_monicDivisors_le_rpow h) (fun g => (OddTwin.moebius K g : ℂ))
    (fun _ h => sum_monicDivisors_moebius h) mobius_bound
    (G018Dsw.Ksum ψ) (slice ψ) (selberg χ hχ) (direct_strips χ hχ hn ho)

def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ψ : F → ℂ),
    (∀ a b, ψ (a+b) = ψ a * ψ b) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
      Odd (Fintype.card F) → interior (slice ψ)

-- The left side is the exact statement returned by the Goldbach desk.
theorem full_equivalence :
    (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    let Kl := fun c m l : Polynomial K =>
      ∑ x ∈ V c.natDegree, ∑ y ∈ V c.natDegree,
        if c ∣ x*y-1 then E c (m*x+l*y) else 0
    Odd q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (Q H : Polynomial K) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
    ∀ f : Polynomial K → ℂ,
      (∑ m ∈ (V i).erase 0, ‖∑ l ∈ V j, f l * ∑ c ∈ (M d).filter (fun c => Q ∣ c), Kl c (H*m) l‖^2) ≤
        C * Real.rpow (q : ℝ) (2*(1+ε)*d) * (∑ l ∈ V j, ‖f l‖^2)) ↔ Target := by
  classical
  constructor
  · intro h K _ _ ψ ha hn ht ho
    apply (kl_iff ψ ha hn ht ho).mp
    apply punctured.mpr
    intro ε hε
    obtain ⟨C,hC,hk⟩ := h K ψ ha hn ht ho ε hε
    refine ⟨C,hC,?_⟩
    intro Q H r i j d hQ he hH hh hi hj hr hrd hz f _
    exact hk Q H r i j d hQ he hH hh hi hj hr hrd hz f
  · intro h
    apply G018Dsw.original_iff.mpr
    intro K _ _ q V M ψ ha hn ht E Kl ho ε hε
    have hh := (kl_iff ψ ha hn ht ho).mpr (h K ψ ha hn ht ho)
    obtain ⟨C,hC,hk⟩ := punctured.mp hh ε hε
    refine ⟨C,hC,?_⟩
    intro Q H r i j d hQ he hH hcop hi hj hr hrd hz _ _ f hf
    exact hk Q H r i j d hQ he hH hcop hi hj hr hrd hz f hf

end
end G018Transfer

#print axioms G018Transfer.full_equivalence
