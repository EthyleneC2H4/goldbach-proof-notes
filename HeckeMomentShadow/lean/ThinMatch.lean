import ThinReserve
import ThinSigns

/-!
Reflected pairs. Two families of reserves suffice. Use the second family
to clear a diagonal and the reflections of the first family. Then use the
first family to absorb the low-dimensional rounding error.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f : ℕ → E} {a d : ℕ → ℝ} {H K R : Finset ℕ}
def keep (n : ℕ) (P H : Finset ℕ) := P.filter (fun p => p+p ≠ n ∧ n-p ∉ H)
def lefts (n : ℕ) (R : Finset ℕ) := R.filter (fun p => p < n-p ∧ n-p ∈ R)
def rights (n : ℕ) (R : Finset ℕ) := (lefts n R).image (fun p => n-p)

def mass (P : Finset ℕ) (f : ℕ → E) := ∑ p ∈ P, f p

def clean (R : Finset ℕ) (n : ℕ) := ∀ p ∈ R, p ≤ n ∧ p+p ≠ n
def safe (R H : Finset ℕ) (n : ℕ) := ∀ p ∈ R, n-p ∉ H

lemma deleted_size (P H : Finset ℕ) (n : ℕ) (h : ∀ p ∈ P, p ≤ n) :
    (P \ keep n P H).card ≤ H.card+1 := by
  have hu : P \ keep n P H ⊆ insert (n/2) (H.image (fun q => n-q)) := by
    intro p hp
    obtain ⟨hh,hm⟩ := mem_sdiff.mp hp
    have ht := h p hh
    by_cases he : p+p = n
    · exact mem_insert.mpr (Or.inl (by omega))
    have hq : n-p ∈ H := by_contra fun hq => hm (mem_filter.mpr ⟨hh,he,hq⟩)
    exact mem_insert_of_mem (mem_image.mpr ⟨n-p,hq,by omega⟩)
  exact (card_le_card hu).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

lemma keep_laws (hn : ∀ p ∈ P, p ≤ n) :
    keep n P H ⊆ P ∧ clean (keep n P H) n ∧ safe (keep n P H) H n :=
  ⟨filter_subset ..,fun p hp => ⟨hn p (mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩,
    fun _ hp => (mem_filter.mp hp).2.2⟩

lemma keep_sub (hn : ∀ p ∈ P, p ≤ n) (hs : A ⊆ P)
    (hh : ∀ p ∈ A, p+p ≠ n ∧ ∀ q ∈ H, q+p ≠ n) :
    A ⊆ keep n P H := by
  intro p hp
  have he := hn p (hs hp)
  exact mem_filter.mpr ⟨hs hp,(hh p hp).1,fun hg => (hh p hp).2 (n-p) hg (by omega)⟩

def closeToOne (R : Finset ℕ) (a : ℕ → ℝ) :=
  (∀ p ∉ R, a p = 0) ∧ ∀ p ∈ R, 7/8 ≤ a p ∧ a p ≤ 9/8

lemma remove_set (hr : R ⊆ P) (hk : K ⊆ R) (h : reserve P K f m)
    (hm : 0 < m) (hb : 32*(P \ R).card ≤ m) :
    ∃ a, closeToOne R a ∧ mix P f a = mass P f := by
  have hv : ((P \ R).card:ℝ) * (4/m) ≤ 1/8 := by
    have hw : 0 < (m:ℝ) := by exact_mod_cast hm
    have hu : (32:ℝ)*(P \ R).card ≤ m := by exact_mod_cast hb
    rw [← mul_div_assoc,div_le_iff₀ hw]
    linarith
  have hg := can_sum (g:=f) (S:=P \ R) (fun j hj =>
    h.2 j (mem_sdiff.mp hj).1 (fun he => (mem_sdiff.mp hj).2 (hk he)))
  obtain ⟨d,⟨hd,he⟩,hd'⟩ := hg.up hk hv
  let a := fun p => (if p ∈ R then (1:ℝ) else 0) + d p
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro p hp
    simp [a,hp,hd p hp]
  · intro p hp
    have h1 := abs_le.mp (he p)
    simp only [a,hp,↓reduceIte]
    constructor <;> linarith
  have hu : mix P f (fun p => if p ∈ R then 1 else 0) = ∑ p ∈ R, f p := by
    rw [mix_extend (A:=R) (fun p hp => by simp [hp]) hr]
    exact sum_congr rfl (fun p hp => by simp [hp])
  unfold a mass
  rw [mix_add,hd',hu,add_comm,sum_sdiff hr]

variable {z : ℕ → ℝ}

lemma ldata (hp : p ∈ lefts n R) :
    p ∈ R ∧ p < n-p ∧ n-p ∈ R := by exact mem_filter.mp hp

lemma rdata (hp : p ∈ rights n R) :
    p ∈ R ∧ n-p < p ∧ n-p ∈ lefts n R := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨_,hh,hh'⟩ := ldata hq
  rw [show n-(n-q) = q by omega]
  exact ⟨hh',hh,hq⟩

lemma reverse_right (hp : p ∈ lefts n R) : n-p ∈ rights n R :=
  mem_image.mpr ⟨_,hp,rfl⟩

lemma left_clear (hs : safe R H n) (hp : p ∈ lefts n R) : p ∉ H ∧ n-p ∉ H := by
  obtain ⟨hh,ht,hq⟩ := ldata hp
  have hu := hs (n-p) hq
  rw [show n-(n-p)=p by omega] at hu
  exact ⟨hu,hs p hh⟩

def jump (n : ℕ) (f : ℕ → E) (a : ℕ → ℝ) (p : ℕ) :=
  a p • f p - a (n-p) • f (n-p)

def tilt (n : ℕ) (R : Finset ℕ) (a z : ℕ → ℝ) (p : ℕ) :=
  (if p ∈ lefts n R then z p * a p else 0) -
  (if p ∈ rights n R then z (n-p) * a p else 0)

lemma tilt_left (hp : p ∈ lefts n R) (a z : ℕ → ℝ) :
    tilt n R a z p = z p * a p := by
  have ht := (ldata hp).2.1
  have hr : p ∉ rights n R := fun h => ht.not_ge (rdata h).2.1.le
  simp [tilt,hp,hr]

lemma tilt_right (hp : p ∈ lefts n R) (a z : ℕ → ℝ) :
    tilt n R a z (n-p) = -(z p * a (n-p)) := by
  have ht := (ldata hp).2.1
  have hi := reverse_right hp
  have hv := (rdata hi).2.1
  have hl : n-p ∉ lefts n R := fun h => hv.not_ge (ldata h).2.1.le
  simp [tilt,hl,hi,show n-(n-p)=p by omega]

lemma mix_tilt (hr : R ⊆ P) (f : ℕ → E) (a z : ℕ → ℝ) (n : ℕ) :
    mix P f (tilt n R a z) = ∑ p ∈ lefts n R, z p • jump n f a p := by
  have hl : lefts n R ⊆ P := fun _ hp => hr (ldata hp).1
  have hh : rights n R ⊆ P := fun _ hp => hr (rdata hp).1
  have he (T : Finset ℕ) (ht : T ⊆ P) (u : ℕ → ℝ) :
      mix P f (fun p => if p ∈ T then u p else 0) = ∑ p ∈ T, u p • f p := by
    rw [mix_extend (A:=T) (fun p hp => by simp [hp]) ht]
    exact sum_congr rfl fun p hp => by simp [hp]
  have hin : Set.InjOn (fun p => n-p) ↑(lefts n R) := by
    intro p hp q hq hg
    have hp' := (ldata hp).2.1
    have hq' := (ldata hq).2.1
    dsimp only at hg
    omega
  unfold tilt
  rw [mix_sub,he _ hl (fun p => z p * a p),he _ hh (fun p => z (n-p) * a p),
    rights,sum_image hin,← sum_sub_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  have ht := (ldata hp).2.1
  simp only [show n-(n-p)=p by omega,jump,smul_sub,mul_smul]

lemma jump_can (hr : R ⊆ P) (hs : safe R H n) (hv : reserve P H f m)
    (ha : closeToOne R a) (hp : p ∈ lefts n R) {s : ℝ} (ht : |s| ≤ 1) :
    can P H f (9/m) (s • jump n f a p) := by
  obtain ⟨hl,_,hq⟩ := ldata hp
  obtain ⟨hh,hh'⟩ := left_clear hs hp
  have h₁ := (hv.2 p (hr hl) hh).scale (a p)
  have h₂ := (hv.2 (n-p) (hr hq) hh').scale (-a (n-p))
  rw [neg_smul,abs_neg] at h₂
  have h := (h₁.add h₂).scale s
  rw [← sub_eq_add_neg] at h
  refine h.up Subset.rfl ?_
  have hu := ha.2 p hl
  have hu' := ha.2 (n-p) hq
  rw [abs_of_nonneg (show 0 ≤ a p by linarith),abs_of_nonneg (show 0 ≤ a (n-p) by linarith),
    ← add_mul]
  calc
    _ ≤ 1 * ((9/4:ℝ) * (4/m)) := mul_le_mul ht
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_nonneg (by linarith) (by positivity)) (by norm_num)
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

lemma orient (hr : R ⊆ P) (hs : safe R H n) (hv : reserve P H f m)
    (ha : closeToOne R a) (hm : 0 < m) (hk : 36*Module.finrank ℝ E ≤ m) :
    ∃ z : ℕ → ℝ, (∀ p, z p = 1 ∨ z p = -1) ∧
    ∃ d, marked H (1/4) d ∧ mix P f d = mix P f (tilt n R a z) := by
  obtain ⟨z,hz,T,hT,hk',w,hw,he⟩ := signs (lefts n R) (jump n f a)
  refine ⟨z,hz,?_⟩
  rw [mix_tilt hr,he]
  have hu := can_sum (S:=T) (g:=fun p => w p • jump n f a p) (fun p hp =>
    jump_can hr hs hv ha (hT hp) (hw p hp))
  refine hu.up Subset.rfl ?_
  have ht : (36:ℝ)*T.card ≤ m := by exact_mod_cast (Nat.mul_le_mul_left 36 hk').trans hk
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← mul_div_assoc,div_le_iff₀ hm']
  linarith

def finish (n : ℕ) (R : Finset ℕ) (a z d : ℕ → ℝ) (p : ℕ) :=
  (a p + tilt n R a z p) - d p

lemma finish_zero (ha : closeToOne R a) (hh : H ⊆ R) (hd : marked H (1/4) d)
    (n : ℕ) (z : ℕ → ℝ) (hp : p ∉ R) :
    finish n R a z d p = 0 := by
  simp [finish,tilt,ha.1 p hp,hd.1 p (fun h => hp (hh h))]

lemma finish_pair (hs : safe R H n) (hd : marked H (1/4) d) (a : ℕ → ℝ)
    (hp : p ∈ lefts n R) :
    finish n R a z d p = (1+z p)*a p ∧ finish n R a z d (n-p) = (1-z p)*a (n-p) := by
  obtain ⟨hh,hq⟩ := left_clear hs hp
  unfold finish
  rw [tilt_left hp,tilt_right hp,hd.1 p hh,hd.1 (n-p) hq]
  constructor <;> ring

lemma finish_cap (hs : safe R H n) (ha : closeToOne R a) (hh : H ⊆ R)
    (hz : ∀ p, z p = 1 ∨ z p = -1) (hd : marked H (1/4) d) (p : ℕ) :
    0 ≤ finish n R a z d p ∧ finish n R a z d p ≤ 9/4 := by
  by_cases hp : p ∈ R
  · obtain ⟨ht,hv⟩ := ha.2 p hp
    by_cases hl : p ∈ lefts n R
    · rw [(finish_pair (z:=z) hs hd a hl).1]
      rcases hz p with h|h <;> rw [h] <;> constructor <;> linarith
    by_cases hr : p ∈ rights n R
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      rw [(finish_pair (z:=z) hs hd a hq).2]
      rcases hz q with h|h <;> rw [h] <;> constructor <;> linarith
    have hv' := abs_le.mp (hd.2 p)
    simp only [finish,tilt,hl,hr,↓reduceIte,sub_zero,add_zero]
    constructor <;> linarith
  rw [finish_zero ha hh hd n z hp]
  norm_num

lemma finish_cross (hc : clean R n) (hs : safe R H n) (ha : closeToOne R a) (hh : H ⊆ R)
    (hz : ∀ p, z p = 1 ∨ z p = -1) (hd : marked H (1/4) d) (p : ℕ) :
    finish n R a z d p * finish n R a z d (n-p) = 0 := by
  have hem (q) (hq : q ∈ lefts n R) :
      finish n R a z d q * finish n R a z d (n-q) = 0 := by
    obtain ⟨h₁,h₂⟩ := finish_pair (z:=z) hs hd a hq
    rw [h₁,h₂]
    rcases hz q with h|h <;> rw [h] <;> ring
  by_cases hp : p ∈ R
  · by_cases hq : n-p ∈ R
    · obtain ⟨hp',ht⟩ := hc p hp
      by_cases he : p < n-p
      · exact hem p (mem_filter.mpr ⟨hp,he,hq⟩)
      have hu : n-(n-p) = p := by omega
      have hv : n-p ∈ lefts n R := mem_filter.mpr ⟨hq,by omega,hu.symm ▸ hp⟩
      have hg := hem (n-p) hv
      rw [hu,mul_comm] at hg
      exact hg
    rw [finish_zero ha hh hd n z hq,mul_zero]
  rw [finish_zero ha hh hd n z hp,zero_mul]

def matched (P : Finset ℕ) (n : ℕ) (f : ℕ → E) :=
  ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 9/4) ∧ (∀ p ∉ P, h p = 0) ∧
    (∀ p, h p * h (n-p) = 0) ∧ mix P f h = mass P f

theorem match_two (hn : ∀ p ∈ P, p ≤ n) (h₁ : reserve P H f u) (h₂ : reserve P K f v)
    (hu : 0 < u) (hk : 36*Module.finrank ℝ E ≤ u)
    (hv : 32*(H.card+1) ≤ v)
    (havoid : ∀ p ∈ H ∪ K, p+p ≠ n ∧ ∀ q ∈ H, q+p ≠ n) :
    matched P n f := by
  have hH := keep_sub (H:=H) hn h₁.1 (fun p hp => havoid p (mem_union_left _ hp))
  have hK := keep_sub (H:=H) hn h₂.1 (fun p hp => havoid p (mem_union_right _ hp))
  obtain ⟨hr,hc,hs⟩ := keep_laws (H:=H) hn
  have hw := (Nat.mul_le_mul_left 32 (deleted_size P H n hn)).trans hv
  obtain ⟨a,ha,he⟩ := remove_set hr hK h₂ (by omega) hw
  obtain ⟨z,hz,d,hd,hf⟩ := orient hr hs h₁ ha hu hk
  refine ⟨finish n (keep n P H) a z d,finish_cap hs ha hH hz hd,
    fun p hp => finish_zero ha hH hd n z (fun h => hp (hr h)),
    finish_cross hc hs ha hH hz hd,?_⟩
  unfold finish
  rw [mix_sub,mix_add,hf,add_sub_cancel_right,he]

def exactMoments (x : ℕ → ℝ) (n r : ℕ) :=
  ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 9/4) ∧ (∀ p ∉ central n, h p = 0) ∧
    (∀ p, h p * h (n-p) = 0) ∧
      ∀ a : Fin 30, ∀ j < r,
        let F := (central n).filter (fun p => p % 30 = a.val)
        (∑ p ∈ F, h p * Real.log p * x p ^ j) = ∑ p ∈ F, Real.log p * x p ^ j

lemma matched.exact (hm : matched (central n) n (feat x r)) : exactMoments x n r := by
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := hm
  refine ⟨h,h₁,h₂,h₃,?_⟩
  intro b j hj
  have hu := congrFun h₄ (b,⟨j,hj⟩)
  simp only [mix,mass,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,feat,mul_ite,mul_zero,
    ← mul_assoc,← sum_filter] at hu
  exact hu

#print axioms G018Thin.remove_set
#print axioms G018Thin.mix_tilt
#print axioms G018Thin.orient
#print axioms G018Thin.finish_cross
#print axioms G018Thin.match_two
#print axioms G018Thin.matched.exact

end
end G018Thin
