import Mathlib

/-!
Finite interpolation for ordered observations. A maximal potential controls
the number of changes of interpolation nodes. Both the bound and the choice
of earlier observations are independent of any distribution theorem.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {key : ℕ → ℕ}

def scaled (x : ℕ → ℝ) (c : ℝ) (p q : ℕ) := c * |x p-x q|
def row (x : ℕ → ℝ) (c : ℝ) (p : ℕ) (B : Finset ℕ) :=
  ∏ q ∈ B, scaled x c p q
def vol (x : ℕ → ℝ) (c : ℝ) (B : Finset ℕ) :=
  (2:ℝ)^B.card * ∏ i ∈ B, row x c i (B.erase i)
def nodes (x : ℕ → ℝ) (B : Finset ℕ) := Set.InjOn x B
def mesh (x : ℕ → ℝ) (c : ℝ) (W : ℕ) (S : Finset ℕ) :=
  0 < c ∧ ∀ i ∈ S, ∀ j ∈ S,
    scaled x c i j ≤ (2:ℝ)^W ∧ (x i ≠ x j → 1 ≤ scaled x c i j)

def blend (x : ℕ → ℝ) (r : ℕ) (p : ℕ) (S : Finset ℕ) :=
  ∃ a : ℕ → ℝ, (∀ q ∈ S, |a q| ≤ 2) ∧
    ∀ j < r, ∑ q ∈ S, a q*x q^j = x p^j

lemma mesh.restrict (h : mesh x c W S) (ht : T ⊆ S) : mesh x c W T :=
  ⟨h.1,fun _i hi _j hj => h.2 _ (ht hi) _ (ht hj)⟩

lemma scaled_sym (x : ℕ → ℝ) (c : ℝ) (i j : ℕ) : scaled x c i j = scaled x c j i :=
  congrArg (c*·) (abs_sub_comm _ _)

lemma row_nn (hc : 0 < c) (x : ℕ → ℝ) (i : ℕ) (B : Finset ℕ) : 0 ≤ row x c i B :=
  prod_nonneg (fun _ _ => mul_nonneg hc.le (abs_nonneg _))

lemma vol_insert (x : ℕ → ℝ) (c : ℝ) (hi : i ∉ B) :
    vol x c (insert i B) = 2 * vol x c B * (row x c i B)^2 := by
  have hv : ∏ j ∈ B, row x c j ((insert i B).erase j) =
      row x c i B * ∏ j ∈ B, row x c j (B.erase j) := by
    unfold row
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ i := by rintro rfl;contradiction
    rw [erase_insert_of_ne hne.symm, prod_insert (fun hg => hi (mem_erase.mp hg).2),
      scaled_sym x c j i]
  rw [vol,card_insert_of_notMem hi,prod_insert hi,erase_insert hi,hv,pow_succ]
  unfold vol; ring

lemma vol_nn (hc : 0 < c) (x : ℕ → ℝ) (B : Finset ℕ) : 0 ≤ vol x c B :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => row_nn hc x _ _)

lemma bound (h : mesh x c W B) (hb : B.card ≤ r) :
    vol x c B ≤ (2:ℝ)^(r+W*r*r) := by
  have hx (i : ℕ) (hi : i ∈ B) : row x c i (B.erase i) ≤ ((2:ℝ)^W)^r := by
    have hl : (B.erase i).card ≤ r := (card_le_card (erase_subset ..)).trans hb
    calc
      _ ≤ ∏ _j ∈ B.erase i, (2:ℝ)^W := prod_le_prod₀
        (fun _ _ => mul_nonneg h.1.le (abs_nonneg _))
        (fun j hj => (h.2 i hi _ (mem_erase.mp hj).2).1)
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hl
  rw [vol,pow_add,pow_mul 2 (W*r),pow_mul 2 W]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) ?_
    (prod_nonneg fun _ _ => row_nn h.1 x _ _) (by positivity)
  apply le_trans (prod_le_prod₀ (fun _ _ => row_nn h.1 x _ _) hx)
  rw [prod_const]
  exact pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ (by norm_num))) hb

lemma blend.mono (h : blend x r p B) (ht : B ⊆ T) : blend x r p T := by
  obtain ⟨a,ha,ha'⟩ := h
  refine ⟨fun q => if q ∈ B then a q else 0,?_,?_⟩
  · intro q _
    dsimp only;split
    · exact ha _ ‹_›
    norm_num
  intro j hj
  rw [← ha' j hj,← sum_subset ht (f:=fun q => (if q ∈ B then a q else 0)*x q^j)
    (by intro q _ hq; simp [hq])]
  exact sum_congr rfl (fun i hi => by simp [hi])

lemma blend.near (hi : i ∈ B) (he : x i = x p) (r : ℕ) : blend x r p B := by
  refine ⟨fun q => if q = i then 1 else 0,?_,?_⟩
  · intro q _;dsimp only;split <;> norm_num
  intro j hj
  simp [ite_mul,hi,he]

lemma nodes.insert_of_new (h : nodes x B) (ht : ∀ i ∈ B, x i ≠ x p) :
    nodes x (insert p B) := by
  intro a ha b hb he
  change a ∈ insert p B at ha; change b ∈ insert p B at hb
  rcases mem_insert.mp ha with ha₀|ha₁ <;> rcases mem_insert.mp hb with hb₀|hb₁
  · exact ha₀.trans hb₀.symm
  · exact (ht b hb₁ (he.symm.trans (congrArg x ha₀))).elim
  · exact (ht a ha₁ (he.trans (congrArg x hb₀))).elim
  exact h ha₁ hb₁ he

def lag (x : ℕ → ℝ) (p : ℕ) (B : Finset ℕ) (i : ℕ) :=
  Polynomial.eval (x p) (Lagrange.basis B x i)

lemma lag_sum (h : nodes x B) (p : ℕ) (hj : j < B.card) :
    ∑ i ∈ B, lag x p B i * x i^j = x p^j := by
  have hd : ((Polynomial.X : Polynomial ℝ)^j).degree < B.card := by
    rw [Polynomial.degree_X_pow];exact_mod_cast hj
  have hh := congrArg (Polynomial.eval (x p)) (Lagrange.eq_interpolate h hd)
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at hh
  simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C] at hh
  exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans hh.symm

lemma row_pos (h : nodes x B) (hc : 0 < c) (hi : i ∈ B) : 0 < row x c i (B.erase i) := by
  apply prod_pos
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr (fun he => hne (h hj hi he.symm))))

lemma lag_row (h : nodes x B) (c : ℝ) (hi : i ∈ B) (p : ℕ) :
    |lag x p B i| * row x c i (B.erase i) = row x c p (B.erase i) := by
  unfold lag Lagrange.basis row
  rw [Polynomial.eval_prod,Finset.abs_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hu : |x i - x j| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun he => hne (h hj hi he.symm))
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    Polynomial.eval_X,abs_mul,abs_inv,scaled]
  field_simp

lemma improve (hs : mesh x c W S) (h : nodes x B) (hb : B ⊆ S) (hr : B.card ≤ r)
    (hp : p ∈ S) (hu : ¬blend x r p B) :
    ∃ A ⊆ insert p B, nodes x A ∧ A.card ≤ r ∧ 2 * vol x c B ≤ vol x c A := by
  have ht (i) (hi : i ∈ B) : x i ≠ x p := fun he => hu (blend.near hi he r)
  have hh : p ∉ B := fun hn => ht p hn rfl
  rcases hr.eq_or_lt with hfull|hroom
  · obtain ⟨i,hi,hv⟩ : ∃ i ∈ B, 2 < |lag x p B i| := by
      by_contra! hg
      exact hu ⟨lag x p B,hg,fun j hj => lag_sum h p (by omega)⟩
    have hz : p ∉ B.erase i := fun h' => hh (mem_erase.mp h').2
    have he := erase_subset i B
    have hj : nodes x (B.erase i) := fun _ ha _ hb' => h (he ha) (he hb')
    refine ⟨insert p (B.erase i),insert_subset_insert p he,
      hj.insert_of_new (fun a ha => ht a (he ha)),?_,?_⟩
    · rw [card_insert_of_notMem hz,card_erase_of_mem hi]
      have hi0 := card_pos.mpr (show B.Nonempty from ⟨i,hi⟩)
      omega
    have hi' : i ∉ B.erase i := notMem_erase _ _
    have hstep := vol_insert x c hi'
    rw [insert_erase hi] at hstep
    rw [vol_insert x c hz,hstep,← lag_row h c hi p,mul_pow]
    have ht' : 2 ≤ |lag x p B i|^2 := by nlinarith
    calc
      _ = 2 * vol x c (B.erase i) * (2 * row x c i (B.erase i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)) (mul_nonneg (by norm_num) (vol_nn hs.1 _ _))
  refine ⟨insert p B,Subset.rfl,h.insert_of_new ht,
    by rw [card_insert_of_notMem hh]; omega,?_⟩
  have hw : 1 ≤ row x c p B :=
    one_le_prod₀ (fun i hi => (hs.2 p hp i (hb hi)).2 (ht i hi).symm)
  rw [vol_insert x c hh]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (vol_nn hs.1 _ _)) (one_le_pow₀ hw)

def fronts (x : ℕ → ℝ) (r : ℕ) (key : ℕ → ℕ) (S Z : Finset ℕ) :=
  ∀ p ∈ S, p ∉ Z → ∃ B ⊆ Z, (∀ i ∈ B, key i ≤ key p) ∧ blend x r p B

lemma fronts.mono (h : fronts x r key S T) (ht : T ⊆ A) : fronts x r key S A := by
  intro p hp hq
  obtain ⟨B,hb,hh⟩ := h p hp (fun hs => hq (ht hs))
  exact ⟨B,hb.trans ht,hh⟩

lemma chain (hs : mesh x c W S) (r : ℕ) (key : ℕ → ℕ) :
    ∃ Z ⊆ S, fronts x r key S Z ∧
      ∃ B ⊆ Z, nodes x B ∧ B.card ≤ r ∧ (2:ℝ)^Z.card ≤ vol x c B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · refine ⟨∅,Subset.rfl,fun p hp => by simp at hp,∅,Subset.rfl,?_,by simp,by simp [vol]⟩
      simp [nodes]
    obtain ⟨p,hp,hmax⟩ := exists_max_image S key hne
    obtain ⟨Z,hz,hf,B,hb,hh,hr,hv⟩ := ih (S.erase p) (erase_ssubset hp)
      (hs.restrict (erase_subset ..))
    have hz' := hz.trans (erase_subset ..)
    by_cases ht : blend x r p B
    · refine ⟨Z,hz',?_,B,hb,hh,hr,hv⟩
      intro q hq hq'
      by_cases he : q = p
      · subst q
        exact ⟨B,hb,fun _ h => hmax _ (hz' (hb h)),ht⟩
      exact hf q (mem_erase.mpr ⟨he,hq⟩) hq'
    obtain ⟨A,ha,hj,hc,hg⟩ := improve hs hh (hb.trans hz') hr hp ht
    refine ⟨insert p Z,insert_subset hp hz',?_,A,ha.trans (insert_subset_insert p hb),hj,hc,?_⟩
    · intro q hq hq'
      have hg' : q ≠ p := by intro he;subst q;exact hq' (mem_insert_self ..)
      exact (hf.mono (subset_insert p Z)) q (mem_erase.mpr ⟨hg',hq⟩) hq'
    have hn : p ∉ Z := fun he => (mem_erase.mp (hz he)).1 rfl
    rw [card_insert_of_notMem hn,pow_succ']
    exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans hg

lemma records (hs : mesh x c W S) (r : ℕ) (key : ℕ → ℕ) :
    ∃ Z ⊆ S, Z.card ≤ r + W*r*r ∧ fronts x r key S Z := by
  obtain ⟨Z,hz,hf,B,hb,_,hr,hv⟩ := chain hs r key
  refine ⟨Z,hz,?_,hf⟩
  by_contra! hp
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hp).not_ge
    (hv.trans (bound (hs.restrict (hb.trans hz)) hr))

#print axioms G018Thin.lag_sum
#print axioms G018Thin.improve
#print axioms G018Thin.chain
#print axioms G018Thin.records

end
end G018Thin
