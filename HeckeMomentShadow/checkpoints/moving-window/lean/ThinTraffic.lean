import ThinFlow

/-!
Moving exceptional sets. Only newly appearing elements contribute to the
bound; old elements may persist for an arbitrary number of steps.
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

def seen (F : ℕ → Finset ℕ) (n : ℕ) := (range (n+1)).biUnion F
lemma seen_iff : p ∈ seen F n ↔ ∃ i ≤ n, p ∈ F i := by simp [seen]

lemma seen_le (F : ℕ → Finset ℕ) (n : ℕ) : (seen F n).card ≤ flux F n := by
  induction n with
  | zero => simp [seen,flux]
  | succ n ih =>
    have hu : seen F (n+1) ⊆ seen F n ∪ (F (n+1) \ F n) := by
      intro p hp
      obtain ⟨i,hi,hi'⟩ := seen_iff.mp hp
      by_cases hh : i ≤ n
      · exact mem_union_left _ (seen_iff.mpr ⟨i,hh,hi'⟩)
      have : i = n+1 := by omega
      subst i
      by_cases h : p ∈ F n
      · exact mem_union_left _ (seen_iff.mpr ⟨n,le_rfl,h⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi',h⟩)
    rw [flux_succ]
    exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_right ih _))

variable {ι : Type} {s : Finset ι} {f g : ι → Finset ℕ}
lemma biunion_diff (s : Finset ι) (f g : ι → Finset ℕ) :
    (s.biUnion f \ s.biUnion g).card ≤ ∑ a ∈ s, (f a \ g a).card := by
  apply le_trans (b:=(s.biUnion fun a => f a \ g a).card) _ card_biUnion_le
  apply card_le_card
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  obtain ⟨a,ha,hf⟩ := mem_biUnion.mp h₁
  exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hf,fun hg => h₂ (mem_biUnion.mpr ⟨a,ha,hg⟩)⟩⟩

lemma flux_biunion (s : Finset ι) (f : ι → ℕ → Finset ℕ) (n : ℕ) :
    flux (fun j => s.biUnion (fun a => f a j)) n ≤ ∑ a ∈ s, flux (f a) n := by
  induction n with
  | zero => simpa [flux] using (card_biUnion_le (s:=s) (t:=fun a => f a 0))
  | succ n ih =>
    simp only [flux_succ,sum_add_distrib]
    exact Nat.add_le_add ih (biunion_diff s (fun a => f a (n+1)) (fun a => f a n))

lemma union_diff (S T U V : Finset ℕ) :
    ((S ∪ T) \ (U ∪ V)).card ≤ (S \ U).card + (T \ V).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  rcases mem_union.mp h₁ with h|h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun h' => h₂ (mem_union_left _ h')⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun h' => h₂ (mem_union_right _ h')⟩)

lemma flux_union (F G : ℕ → Finset ℕ) (n : ℕ) :
    flux (fun i => F i ∪ G i) n ≤ flux F n + flux G n := by
  induction n with
  | zero => simpa [flux] using card_union_le (F 0) (G 0)
  | succ n ih =>
    rw [flux_succ,flux_succ F,flux_succ G,add_add_add_comm (flux F n)]
    exact Nat.add_le_add ih (union_diff ..)

def twice (S : Finset ℕ) := S.image (fun p => p+p)
def pairs (S T : Finset ℕ) := (S ×ˢ T).image (fun w => w.1+w.2)
lemma pairs_iff : n ∈ pairs S T ↔ ∃ i ∈ S, ∃ j ∈ T, i+j=n := by
  simp [pairs,and_assoc]

lemma pairs_size (S T : Finset ℕ) : (pairs S T).card ≤ S.card*T.card :=
  card_image_le.trans (by rw [card_product])

lemma pairs_diff (S T U V : Finset ℕ) :
    (pairs S T \ pairs U V).card ≤ (S \ U).card*T.card + S.card*(T \ V).card := by
  apply le_trans _ (Nat.add_le_add (pairs_size _ _) (pairs_size _ _))
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
  obtain ⟨p,hp,q,hq,he⟩ := pairs_iff.mp h₁
  by_cases hg : p ∈ U
  · exact mem_union_right _ (pairs_iff.mpr ⟨p,hp,q,mem_sdiff.mpr
      ⟨hq,fun ht => h₂ (pairs_iff.mpr ⟨p,hg,q,ht,he⟩)⟩,he⟩)
  exact mem_union_left _ (pairs_iff.mpr ⟨p,mem_sdiff.mpr ⟨hp,hg⟩,q,hq,he⟩)

lemma flux_pairs (hf : ∀ i ≤ n, (F i).card ≤ u) (hg : ∀ i ≤ n, (G i).card ≤ v) :
    flux (fun i => pairs (F i) (G i)) n ≤ flux F n*v + u*flux G n := by
  induction n with
  | zero =>
    simp only [flux,range_zero,sum_empty,add_zero]
    exact le_add_right
      ((pairs_size (F 0) (G 0)).trans (Nat.mul_le_mul_left _ (hg 0 le_rfl)))
  | succ n ih =>
    rw [flux_succ,flux_succ F,flux_succ G,Nat.add_mul,Nat.mul_add,
      add_add_add_comm (flux F n*v)]
    refine Nat.add_le_add (ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))) ?_
    exact (pairs_diff ..).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (hg _ le_rfl)) (Nat.mul_le_mul_right _ (hf _ le_rfl)))

def hazards (F G : ℕ → Finset ℕ) (n : ℕ) :=
  seen (fun i => pairs (F i) (G i)) n ∪ twice (seen G n)

lemma hazards_bound (hf : ∀ i ≤ n, (F i).card ≤ u) (hg : ∀ i ≤ n, (G i).card ≤ v) :
    (hazards F G n).card ≤ flux F n*v + u*flux G n + flux G n := by
  exact (card_union_le ..).trans (Nat.add_le_add ((seen_le ..).trans (flux_pairs hf hg))
    (card_image_le.trans (seen_le ..)))

lemma avoid (he : i ∉ hazards F G n) (hi : i ≤ n) (hp : p ∈ G i) :
    p+p ≠ i ∧ ∀ q ∈ F i, q+p ≠ i := by
  refine ⟨fun h => he (mem_union_right _ (mem_image.mpr ⟨p,seen_iff.mpr ⟨i,hi,hp⟩,h⟩)),?_⟩
  intro q hq h
  exact he (mem_union_left _ (seen_iff.mpr ⟨i,hi,pairs_iff.mpr ⟨q,hq,p,hp,h⟩⟩))
#print axioms G018Thin.seen_le
#print axioms G018Thin.flux_biunion
#print axioms G018Thin.flux_pairs
#print axioms G018Thin.hazards_bound
#print axioms G018Thin.avoid

end
end G018Thin
