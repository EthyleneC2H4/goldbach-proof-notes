import ThinBasis

/-!
Dynamic packing of interpolation bases along nested finite sets.
Each replacement charges just one new reserve, even if the observation
set changes by an arbitrary number of elements at once.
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

def pool (m : ℕ) (F : ℕ → Finset ℕ) := (range m).biUnion F

def bank (x : ℕ → ℝ) (r m : ℕ) (S : Finset ℕ) (F : ℕ → Finset ℕ) :=
  (∀ i < m, F i ⊆ S ∧ nodes x (F i) ∧ (F i).card ≤ r) ∧
  ∀ i < m, ∀ j < m, i ≠ j → Disjoint (F i) (F j)

def cash (x : ℕ → ℝ) (c : ℝ) (m : ℕ) (F : ℕ → Finset ℕ) :=
  ∏ i ∈ range m, vol x c (F i)

def ready (x : ℕ → ℝ) (r m : ℕ) (S : Finset ℕ) (F : ℕ → Finset ℕ) :=
  ∀ p ∈ S, p ∉ pool m F → ∀ i < m, blend x r p (F i)

lemma pool_iff : p ∈ pool m F ↔ ∃ i < m, p ∈ F i := by simp [pool]
lemma pool_mem (hi : i < m) : F i ⊆ pool m F := fun _ hp => pool_iff.mpr ⟨i,hi,hp⟩

lemma bank.incl (h : bank x r m S F) : pool m F ⊆ S := by
  intro p hp
  obtain ⟨i,hi,hh⟩ := pool_iff.mp hp
  exact (h.1 i hi).1 hh

lemma bank.size (h : bank x r m S F) : (pool m F).card ≤ m*r := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _i ∈ range m,r)
  · exact sum_le_sum fun i hi => (h.1 i (mem_range.mp hi)).2.2
  simp

lemma bank.limit (h : bank x r m S F) (hs : mesh x c W S) (hv : (2:ℝ)^k ≤ cash x c m F) :
    k ≤ (r+W*r*r)*m := by
  by_contra! hn
  apply (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hn).not_ge
  apply hv.trans
  rw [pow_mul, ← card_range m, ← Finset.prod_const]
  simp only [card_range]
  refine prod_le_prod₀ (fun _ _ => vol_nn hs.1 x _) ?_
  intro i hi
  obtain ⟨ht,_,hb⟩ := h.1 _ (mem_range.mp hi)
  exact bound (hs.restrict ht) hb

lemma bank.up (h : bank x r m S F) (ht : S ⊆ T) : bank x r m T F :=
  ⟨fun i hi => ⟨(h.1 i hi).1.trans ht,(h.1 i hi).2⟩,h.2⟩

lemma empty_bank (x : ℕ → ℝ) (r m : ℕ) (S : Finset ℕ) : bank x r m S (fun _ => ∅) := by
  simp [bank,nodes]

lemma bank.exchange (h : bank x r m S F) (hs : mesh x c W S) (hn : ¬ready x r m S F) :
    ∃ G, bank x r m S G ∧ (pool m G \ pool m F).card ≤ 1 ∧
      2 * cash x c m F ≤ cash x c m G := by
  unfold ready at hn
  push Not at hn
  obtain ⟨p,hp,hq,i,hi,hu⟩ := hn
  obtain ⟨ht,hb,hr⟩ := h.1 i hi
  obtain ⟨A,ha,hz,hr',hv⟩ := improve hs hb ht hr hp hu
  let G := fun j => if j = i then A else F j
  have hg : G i = A := by simp [G]
  have hg' {j} (hj : j ≠ i) : G j = F j := by simp [G,hj]
  have hi' (j) (hj : j < m) (hj' : j ≠ i) : Disjoint A (F j) := by
    apply Disjoint.mono_left ha
    exact disjoint_insert_left.mpr ⟨fun hh => hq (pool_mem hj hh),h.2 i hi j hj hj'.symm⟩
  refine ⟨G,⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · subst j;rw [hg]; exact ⟨ha.trans (insert_subset hp ht),hz,hr'⟩
    rw [hg' he];exact h.1 j hj
  · intro j hj k hk he
    by_cases hj' : j = i
    · subst j;rw [hg,hg' he.symm];exact hi' k hk he.symm
    by_cases hk' : k = i
    · subst k;rw [hg' hj',hg];exact (hi' j hj hj').symm
    rw [hg' hj',hg' hk'];exact h.2 j hj k hk he
  · suffices pool m G \ pool m F ⊆ {p} from (card_le_card this).trans (by simp)
    intro q hmem
    obtain ⟨hmg,hmf⟩ := mem_sdiff.mp hmem
    obtain ⟨j,hj,hj'⟩ := pool_iff.mp hmg
    by_cases he : j = i
    · subst j
      rw [hg] at hj'
      exact mem_singleton.mpr ((mem_insert.mp (ha hj')).resolve_right (fun hh => hmf (pool_mem hi hh)))
    rw [hg' he] at hj'
    exact (hmf (pool_mem hj hj')).elim
  have ht' : i ∈ range m := mem_range.mpr hi
  have hsame : (∏ j ∈ (range m).erase i, vol x c (G j)) =
      ∏ j ∈ (range m).erase i, vol x c (F j) :=
    prod_congr rfl (fun j hj => by rw [hg' (mem_erase.mp hj).1])
  unfold cash
  rw [← mul_prod_erase _ (fun j => vol x c (F j)) ht',
      ← mul_prod_erase _ (fun j => vol x c (G j)) ht',hsame,hg,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (prod_nonneg fun _ _ => vol_nn hs.1 _ _)

lemma diff_card (A B V : Finset ℕ) :
    (A \ V).card ≤ (A \ B).card + (B \ V).card := by
  suffices A \ V ⊆ (A \ B) ∪ (B \ V) from (card_le_card this).trans (card_union_le ..)
  intro p hp
  obtain ⟨ha,hv⟩ := mem_sdiff.mp hp
  by_cases hh : p ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,hv⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hh⟩)

lemma settle (h : bank x r m S F) (hs : mesh x c W S) (hk : (2:ℝ)^k ≤ cash x c m F) :
    ∃ G, bank x r m S G ∧ ready x r m S G ∧
      (2:ℝ)^(k + (pool m G \ pool m F).card) ≤ cash x c m G := by
  let good : ℕ → Prop := fun j => ∃ G, bank x r m S G ∧
    k + (pool m G \ pool m F).card ≤ j ∧ (2:ℝ)^j ≤ cash x c m G
  have h0 : good k := ⟨F,h,by simp,hk⟩
  obtain ⟨G,hg,hj,he⟩ := Nat.findGreatest_spec (h.limit hs hk) h0
  refine ⟨G,hg,?_,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans he⟩
  by_contra hn
  obtain ⟨H,hh,hz,hv⟩ := hg.exchange hs hn
  let j := Nat.findGreatest good ((r+W*r*r)*m)
  have hw : (2:ℝ)^(j+1) ≤ cash x c m H := by
    rw [pow_succ'];exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans hv
  apply Nat.findGreatest_is_greatest (P:=good) (Nat.lt_succ_self j) (hh.limit hs hw)
  refine ⟨H,hh,?_,hw⟩
  have := diff_card (pool m H) (pool m G) (pool m F)
  change k + _ ≤ j at hj
  omega

def flux (F : ℕ → Finset ℕ) (n : ℕ) :=
  (F 0).card + ∑ j ∈ range n, (F (j+1) \ F j).card

lemma flux_succ (F : ℕ → Finset ℕ) (n : ℕ) :
    flux F (n+1) = flux F n + (F (n+1) \ F n).card := by
  simp [flux,sum_range_succ,add_assoc]

lemma flux_congr (hh : ∀ i ≤ n, F i = G i) : flux F n = flux G n := by
  induction n with
  | zero => simp [flux,hh 0 le_rfl]
  | succ n ih =>
    rw [flux_succ,flux_succ,ih (fun i hi => hh i (by omega)),hh n (by omega),hh (n+1) le_rfl]

lemma flux_reverse (F : ℕ → Finset ℕ) (n : ℕ) :
    flux (fun i => F (n-i)) n = flux F n := by
  have he (m : ℕ) : (F m).card + ∑ j ∈ range m, (F j \ F (j+1)).card = flux F m := by
    induction m with
    | zero => simp [flux]
    | succ m ih =>
      rw [sum_range_succ,flux_succ,← ih]
      have h₁ := card_sdiff_add_card_inter (F m) (F (m+1))
      have h₂ := card_sdiff_add_card_inter (F (m+1)) (F m)
      rw [inter_comm (F m)] at h₁
      omega
  rw [← he n,flux,Nat.sub_zero,← sum_range_reflect (fun j => (F j \ F (j+1)).card)]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  have := mem_range.mp hj
  rw [show n - (j+1) = n - 1 - j by omega,show n-1-j+1 = n-j by omega]

lemma flow (r m : ℕ) (hs : ∀ i ≤ n, mesh x c W (F i))
    (hu : ∀ i < n, F i ⊆ F (i+1)) :
    ∃ G : ℕ → ℕ → Finset ℕ,
      (∀ i ≤ n, bank x r m (F i) (G i) ∧ ready x r m (F i) (G i)) ∧
      (2:ℝ)^flux (fun i => pool m (G i)) n ≤ cash x c m (G n) := by
  induction n with
  | zero =>
    have hb : (2:ℝ)^0 ≤ cash x c m (fun _ => ∅) := by simp [cash,vol]
    obtain ⟨G,hg,hh,he⟩ := settle (empty_bank x r m (F 0)) (hs 0 le_rfl) hb
    refine ⟨fun _ => G,?_,?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨hg,hh⟩
    have he₀ : pool m (fun _ => ∅) = ∅ := by ext i;simp only [pool_iff];simp
    simpa [flux,he₀] using he
  | succ n ih =>
    obtain ⟨G,hg,hh⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => hu i (by omega))
    obtain ⟨H,h₁,h₂,h₃⟩ :=
      settle ((hg n le_rfl).1.up (hu n (by omega))) (hs (n+1) le_rfl) hh
    let R := fun j => if j ≤ n then G j else H
    have hr (i) (hi : i ≤ n) : R i = G i := by simp [R,hi]
    have he : R (n+1) = H := by simp [R]
    refine ⟨R,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hi'
      · rw [he];exact ⟨h₁,h₂⟩
      rw [hr i (by omega)]
      exact hg i (by omega)
    rw [flux_succ,flux_congr (G:=fun j => pool m (G j)) (fun i hi => by rw [hr i hi]),
      he,hr n le_rfl]
    exact h₃

def store (x : ℕ → ℝ) (r m : ℕ) (S A : Finset ℕ) :=
  ∃ F, bank x r m S F ∧ ready x r m S F ∧ pool m F = A

lemma store.size (h : store x r m S A) : A.card ≤ m*r := by
  obtain ⟨_,hb,_,rfl⟩ := h
  exact hb.size

lemma store.incl (h : store x r m S A) : A ⊆ S := by
  obtain ⟨_,hb,_,rfl⟩ := h
  exact hb.incl

lemma nested (r m : ℕ) (hs : ∀ i ≤ n, mesh x c W (F i))
    (hu : (∀ i < n, F i ⊆ F (i+1)) ∨ (∀ i < n, F (i+1) ⊆ F i)) :
    ∃ G : ℕ → Finset ℕ, (∀ i ≤ n, store x r m (F i) (G i)) ∧
      flux G n ≤ (r+W*r*r)*m := by
  rcases hu with hu|hu
  · obtain ⟨G,hg,hv⟩ := flow r m hs hu
    exact ⟨fun i => pool m (G i),fun i hi => ⟨G i,(hg i hi).1,(hg i hi).2,rfl⟩,
      (hg n le_rfl).1.limit (hs _ le_rfl) hv⟩
  have ht (i) (_hi : i ≤ n) := hs (n-i) (by omega)
  have hm (i) (hi : i < n) : F (n-i) ⊆ F (n-(i+1)) := by
    simpa only [show n-(i+1)+1 = n-i by omega] using hu (n-(i+1)) (by omega)
  obtain ⟨G,hg,hv⟩ := flow r m (F:=fun i => F (n-i)) ht hm
  refine ⟨fun i => pool m (G (n-i)),?_,?_⟩
  · intro i hi
    have he := hg (n-i) (by omega)
    rw [show n-(n-i)=i by omega] at he
    exact ⟨G (n-i),he.1,he.2,rfl⟩
  rw [flux_reverse (fun i => pool m (G i)) n]
  exact (hg n le_rfl).1.limit (ht n le_rfl) hv
#print axioms G018Thin.bank.exchange
#print axioms G018Thin.settle
#print axioms G018Thin.flux_reverse
#print axioms G018Thin.flow
#print axioms G018Thin.nested

end
end G018Thin
