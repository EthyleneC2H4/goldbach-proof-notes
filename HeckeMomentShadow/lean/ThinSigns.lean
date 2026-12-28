import Mathlib

/-!
Rounding on a finite box in a real vector space. Move along an interior
dependence to a face. A point on a face of minimal dimension leaves a
residual supported on at most finrank many of the original columns.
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

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {f : ℕ → E} {a d : ℕ → ℝ} {s t : ℝ}

lemma dependence (f : ℕ → E) (h : Module.finrank ℝ E < S.card) :
    ∃ d : ℕ → ℝ, (∀ i ∉ S, d i = 0) ∧ (∑ i ∈ S, d i • f i) = 0 ∧ ∃ i ∈ S, d i ≠ 0 := by
  have hn : ¬LinearIndependent ℝ (fun i : S => f i) := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [Fintype.card_coe] at ht
    exact h.not_ge ht
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d := fun j => if hj : j ∈ S then a ⟨j,hj⟩ else 0
  refine ⟨d,fun j hj => by simp [d,hj],?_,i.val,i.property,by simpa [d] using hi⟩
  rw [Finset.sum_subtype S (p:=fun j => j ∈ S) (F:=inferInstanceAs (Fintype ↥S)) (fun _ => Iff.rfl) (fun j => d j • f j)]
  simpa [d] using ha

def flex (P : Finset ℕ) (a : ℕ → ℝ) := P.filter (fun p => |a p| < 1)

def edge (a d : ℝ) := if 0 < d then (1-a)/d else (-1-a)/d

omit [FiniteDimensional ℝ E] in
lemma hit {a d : ℝ} (ha : |a| < 1) (hd : d ≠ 0) :
    0 < edge a d ∧ |a + edge a d * d| = 1 ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ edge a d → |a+s*d| ≤ 1 := by
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  rcases lt_or_gt_of_ne hd with hn|hn
  · simp only [edge,hn.not_gt,↓reduceIte]
    refine ⟨div_pos_of_neg_of_neg (by linarith) hn,?_,?_⟩
    · rw [div_mul_cancel₀ _ hd,show a + (-1-a) = -1 by ring,abs_neg,abs_one]
    intro s hs hh
    have ht := (le_div_iff_of_neg hn).mp hh
    exact abs_le.mpr ⟨by linarith,by nlinarith⟩
  simp only [edge,hn,↓reduceIte]
  refine ⟨div_pos (by linarith) hn,?_,?_⟩
  · rw [div_mul_cancel₀ _ hd,show a + (1-a) = 1 by ring,abs_one]
  intro s hs hh
  have ht := (le_div_iff₀ hn).mp hh
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

lemma face_step (ha : ∀ p ∈ P, |a p| ≤ 1) (hz : ∑ p ∈ P, a p • f p = 0)
    (hk : Module.finrank ℝ E < (flex P a).card) :
    ∃ b : ℕ → ℝ, (∀ p ∈ P, |b p| ≤ 1) ∧ (∑ p ∈ P, b p • f p = 0) ∧
      (flex P b).card < (flex P a).card := by
  obtain ⟨d,hd,hs,i,hi,hi'⟩ := dependence f hk
  let T := (flex P a).filter (fun p => d p ≠ 0)
  let e := fun p => edge (a p) (d p)
  obtain ⟨j,hj,hmin⟩ := exists_min_image T e ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
  obtain ⟨he,hv,_⟩ := hit (mem_filter.mp hj₁).2 hj₂
  let b := fun p => a p + e j * d p
  have hb (p) (hp : d p = 0) : b p = a p := by simp [b,hp]
  refine ⟨b,?_,?_,?_⟩
  · intro p hp
    by_cases hm : d p = 0
    · rw [hb p hm];exact ha p hp
    have hu : p ∈ flex P a := by_contra fun h => hm (hd p h)
    exact (hit (mem_filter.mp hu).2 hm).2.2 (e j) he.le
      (hmin p (mem_filter.mpr ⟨hu,hm⟩))
  · have hs' : ∑ p ∈ P, d p • f p = 0 := by
      rw [← sum_subset (show flex P a ⊆ P from filter_subset ..)
        (fun p _ hp => by rw [hd p hp,zero_smul])]
      exact hs
    simp only [b,add_smul,mul_smul,sum_add_distrib,← smul_sum,hz,hs',smul_zero,add_zero]
  have hsub : flex P b ⊆ flex P a := by
    intro p hp
    by_contra hu
    obtain ⟨hp',hp''⟩ := mem_filter.mp hp
    rw [hb p (hd p hu)] at hp''
    exact hu (mem_filter.mpr ⟨hp',hp''⟩)
  exact card_lt_card ((ssubset_iff_of_subset hsub).mpr
    ⟨j,hj₁,fun h => hv.not_lt (mem_filter.mp h).2⟩)

lemma minimal_face (P : Finset ℕ) (f : ℕ → E) :
    ∃ a : ℕ → ℝ, (∀ p ∈ P, |a p| ≤ 1) ∧ (∑ p ∈ P, a p • f p = 0) ∧
      (flex P a).card ≤ Module.finrank ℝ E := by
  let good := fun k => ∃ a : ℕ → ℝ, (∀ p ∈ P, |a p| ≤ 1) ∧
    (∑ p ∈ P, a p • f p = 0) ∧ (flex P a).card = k
  have h : ∃ k, good k := ⟨_,fun _ => 0,by simp,by simp,rfl⟩
  obtain ⟨a,ha,hz,hk⟩ := Nat.find_spec h
  refine ⟨a,ha,hz,?_⟩
  by_contra! hn
  obtain ⟨b,hb,he,ht⟩ := face_step ha hz hn
  rw [hk] at ht
  exact ht.not_ge (Nat.find_min' h ⟨b,hb,he,rfl⟩)

def signOne (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

lemma signs (P : Finset ℕ) (f : ℕ → E) :
    ∃ u : ℕ → ℝ, (∀ p, u p = 1 ∨ u p = -1) ∧
    ∃ T ⊆ P, T.card ≤ Module.finrank ℝ E ∧ ∃ d : ℕ → ℝ, (∀ p ∈ T, |d p| ≤ 1) ∧
      ∑ p ∈ P, u p • f p = ∑ p ∈ T, d p • f p := by
  obtain ⟨a,ha,hz,hk⟩ := minimal_face P f
  let u := fun p => signOne (a p)
  refine ⟨u,fun p => by unfold u signOne;split <;> simp,flex P a,filter_subset ..,hk,
    fun p => u p - a p,?_,?_⟩
  · intro p hp
    have hv := abs_lt.mp (mem_filter.mp hp).2
    dsimp only [u,signOne]
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have he (p) (hp : p ∈ P) (hh : p ∉ flex P a) : (u p-a p) • f p = 0 := by
    have hv : |a p| = 1 :=
      (ha p hp).eq_or_lt.resolve_right (fun h => hh (mem_filter.mpr ⟨hp,h⟩))
    have hu : u p = a p := by
      unfold u signOne
      split
      · rwa [abs_of_nonneg ‹_›,eq_comm] at hv
      rw [abs_of_neg (lt_of_not_ge ‹_›)] at hv
      linarith
    rw [hu,sub_self,zero_smul]
  rw [sum_subset (show flex P a ⊆ P from filter_subset ..) he]
  simp only [sub_smul,sum_sub_distrib,hz,sub_zero]

#print axioms G018Thin.dependence
#print axioms G018Thin.face_step
#print axioms G018Thin.minimal_face
#print axioms G018Thin.signs

end
end G018Thin
