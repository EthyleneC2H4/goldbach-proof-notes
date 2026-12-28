import WeightRatio

/-!
The logarithm of the total Vandermonde weight bounds the sensitivity
of arriving observations. This bound does not depend on the duration
of the observation.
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

def topCount (W L r : ℕ) : ℕ := r + L*r + (r+W*r*r)

lemma low_rank_count (r : ℕ) (hs : S.card ≤ 2^L) :
    (S.powerset.filter fun B => B.card ≤ r).card ≤ 2^(r+L*r) := by
  let T := S.powerset.filter fun B => B.card ≤ r
  have hf : Set.MapsTo (fun B : Finset ℕ => B.card) (↑T) (↑(range (r+1))) :=
    by
      intro B h
      change B ∈ T at h
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2)
  have hg (i) (hi : i ∈ range (r+1)) :
      (T.filter (fun B => B.card = i)).card ≤ (2^L)^r := by
    have hh : T.filter (fun B => B.card = i) ⊆ S.powersetCard i := by
      intro B hb
      obtain ⟨hb',he⟩ := mem_filter.mp hb
      exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp hb').1,he⟩
    apply (card_le_card hh).trans
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hs i).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  rw [card_eq_sum_card_fiberwise hf,pow_add,pow_mul]
  exact (sum_le_sum hg).trans (by
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

lemma Z_upper (r : ℕ) (hs : S.card ≤ 2^L) (hh : mesh x c W S) :
    Z x c r S ≤ (2:ℝ)^topCount W L r := by
  let T := S.powerset.filter (fun B => B.card ≤ r)
  have ht : T ⊆ S.powerset := filter_subset ..
  have he : Z x c r S = ∑ B ∈ T, wt x c r B :=
    (sum_subset ht (fun B hb hg => by
      have hn : ¬B.card ≤ r := fun h => hg (mem_filter.mpr ⟨hb,h⟩)
      simp [wt,hn])).symm
  have h (B : Finset ℕ) (hb : B ∈ T) : wt x c r B ≤ (2:ℝ)^(r+W*r*r) := by
    obtain ⟨hb',hu⟩ := mem_filter.mp hb
    simp only [wt,hu,↓reduceIte]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(bound (hh.restrict (mem_powerset.mp hb')) hu).trans ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [he,topCount,pow_add]
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast low_rank_count r hs) (by positivity)

lemma Z_log (r : ℕ) (hs : S.card ≤ 2^L) (hh : mesh x c W S) :
    Real.log (Z x c r S) ≤ topCount W L r := by
  have ht := Real.log_le_log (Z_pos ..) (Z_upper r hs hh)
  rw [Real.log_pow] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)))

def sens (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then S.powerset.inf' ⟨∅,by simp⟩ (fun B => ratio x c r (insert p B) p) else 0

lemma sens_nn (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) :
    0 ≤ sens x c r S p := by
  unfold sens;split
  · exact le_inf' _ _ (fun _ _ => ratio_nn ..)
  exact le_rfl

lemma sens_off (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (hp : p ∉ S) :
    sens x c r S p = 0 := by simp [sens,hp]

lemma sens_le (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) :
    sens x c r S p ≤ ratio x c r S p := by
  by_cases hp : p ∈ S
  · simp only [sens,hp,↓reduceIte]
    have h : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    apply le_trans (inf'_le _ h)
    rw [insert_eq_of_mem hp]
  rw [sens_off x c r hp]
  exact ratio_nn ..

lemma sens_down (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (ht : S ⊆ T) (hp : p ∈ S) :
    sens x c r T p ≤ sens x c r S p := by
  simp only [sens,hp,ht hp,↓reduceIte]
  apply le_inf'
  intro B hb
  exact inf'_le _ (mem_powerset.mpr ((mem_powerset.mp hb).trans ht))

lemma sens_le_total (hs : mesh x c W S) (hp : p ∈ S) (a : ℕ → ℝ) (r : ℕ) :
    |lin x r a p| ≤ sens x c r S p * (∑ i ∈ S, |lin x r a i|) := by
  simp only [sens,hp,↓reduceIte]
  obtain ⟨B,hb,he⟩ := exists_mem_eq_inf' (show S.powerset.Nonempty from ⟨∅,by simp⟩) (fun B => ratio x c r (insert p B) p)
  rw [he]
  have hb' := insert_subset hp (mem_powerset.mp hb)
  exact (ratio_bound (hs.restrict hb') (mem_insert_self ..) a r).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hb' (fun _ _ _ => abs_nonneg _))
      (ratio_nn ..))

lemma sens_sum (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S T : Finset ℕ) :
    ∑ p ∈ T, sens x c r S p ≤ 2*r := by
  have ht : ∑ p ∈ T, sens x c r S p = ∑ p ∈ T ∩ S, sens x c r S p :=
    (sum_subset inter_subset_left (fun p hp hh =>
      sens_off _ _ _ fun h => hh (mem_inter.mpr ⟨hp,h⟩))).symm
  rw [ht]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => sens_nn ..)).trans
    ((sum_le_sum (s:=S) (fun p _ => sens_le x c r S p)).trans (ratio_sum ..))

lemma charge (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (ht : S ⊆ T) :
    ∑ p ∈ T \ S, sens x c r T p ≤ 2*(Real.log (Z x c r T) - Real.log (Z x c r S)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T = S
    · simp [he]
    obtain ⟨p,hp,hn⟩ := (ssubset_iff_of_subset ht).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨ht,Ne.symm he⟩)
    have hb : S ⊆ T.erase p := by
      intro q hq
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hq),ht hq⟩
    have hg := ih _ (erase_ssubset hp) hb
    have heq : T \ S = insert p (T.erase p \ S) := by
      rw [← insert_sdiff_of_notMem (T.erase p) hn,insert_erase hp]
    rw [heq,sum_insert (show p ∉ T.erase p \ S from fun h =>
      (mem_erase.mp (mem_sdiff.mp h).1).1 rfl)]
    have h₁ := (sens_le x c r T p).trans (ratio_log ..)
    have h₂ := (sum_le_sum (s:=T.erase p \ S) (fun q hq =>
      sens_down x c r (erase_subset p T) (mem_sdiff.mp hq).1)).trans hg
    linarith

lemma charge_all (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S T : Finset ℕ) :
    ∑ p ∈ T, sens x c r S p ≤ 2*Real.log (Z x c r S) := by
  have h₀ : Z x c r ∅ = 1 := by simp [Z,wt,vol]
  have hu := charge x c r (empty_subset S)
  rw [h₀,Real.log_one,sub_zero,sdiff_empty] at hu
  have ht : ∑ p ∈ T, sens x c r S p = ∑ p ∈ T ∩ S, sens x c r S p :=
    (sum_subset inter_subset_left (fun p hp hh =>
      sens_off _ _ _ fun h => hh (mem_inter.mpr ⟨hp,h⟩))).symm
  rw [ht]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sens_nn ..)).trans hu

#print axioms G018Thin.Z_log
#print axioms G018Thin.sens_down
#print axioms G018Thin.sens_le_total
#print axioms G018Thin.sens_sum
#print axioms G018Thin.charge
#print axioms G018Thin.charge_all

end
end G018Thin

/-!
Total positive variation on a finite interval. The value at time zero
is included, making the quantity independent of the direction of time.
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

variable {f g : ℕ → ℝ} {d t : ℝ}
def upCost (f : ℕ → ℝ) (n : ℕ) :=
  f 0 + ∑ i ∈ range n, max (f (i+1) - f i) 0

lemma up_succ (f : ℕ → ℝ) (n : ℕ) :
    upCost f (n+1) = upCost f n + max (f (n+1) - f n) 0 := by
  simp [upCost,sum_range_succ,add_assoc]

lemma here_le (f : ℕ → ℝ) (hi : i ≤ n) : f i ≤ upCost f n := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [upCost]
  | succ n ih =>
    rw [up_succ]
    rcases Nat.eq_or_lt_of_le hi with h|h
    · subst i
      have hz := ih (i:=n) le_rfl
      linarith [le_max_left (f (n+1)-f n) 0]
    exact le_trans (ih (by omega)) (le_add_of_nonneg_right (le_max_right ..))

lemma up_back (f : ℕ → ℝ) (n : ℕ) :
    upCost (fun i => f (n-i)) n = upCost f n := by
  have he (m : ℕ) : f m + ∑ i ∈ range m, max (f i - f (i+1)) 0 = upCost f m := by
    induction m with
    | zero => simp [upCost]
    | succ m ih =>
      rw [sum_range_succ,up_succ,← ih]
      rcases le_total (f m) (f (m+1)) with h|h
      · rw [max_eq_right (by linarith : f m-f (m+1) ≤ 0),
          max_eq_left (by linarith : 0 ≤ f (m+1)-f m)]
        ring
      rw [max_eq_left (by linarith : 0 ≤ f m-f (m+1)),
          max_eq_right (by linarith : f (m+1)-f m ≤ 0)]
      ring
  rw [← he n,upCost,Nat.sub_zero,← sum_range_reflect (fun i => max (f i - f (i+1)) 0)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n-(i+1) = n-1-i by omega,show n-1-i+1 = n-i by omega]

lemma up_mul (f : ℕ → ℝ) (n : ℕ) (hd : 0 ≤ d) :
    upCost (fun i => d*f i) n = d*upCost f n := by
  simp only [upCost,mul_add,mul_sum,← mul_sub, mul_max_of_nonneg _ _ hd,mul_zero]

lemma up_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (n : ℕ) :
    upCost (fun i => ∑ p ∈ s, f p i) n ≤ ∑ p ∈ s, upCost (f p) n := by
  induction n with
  | zero => simp [upCost]
  | succ n ih =>
    simp only [up_succ,sum_add_distrib]
    refine add_le_add ih (max_le ?_ ?_)
    · rw [← sum_sub_distrib]
      exact sum_le_sum (fun _ _ => le_max_left ..)
    exact sum_nonneg (fun _ _ => le_max_right ..)

def loadSum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ S, upCost (fun i => f i p) n

lemma load_initial (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    loadSum S f 0 = ∑ p ∈ S, f 0 p := by simp [loadSum,upCost]

lemma load_succ (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    loadSum S f (n+1) = loadSum S f n + ∑ p ∈ S, max (f (n+1) p - f n p) 0 := by
  simp only [loadSum,up_succ,sum_add_distrib]

variable {a b' : ℕ → ℕ → ℝ}

lemma joint_increase {f g f' g' : ℕ → ℝ} (S : Finset ℕ)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hf : ∀ p ∈ S, 0 ≤ f' p) :
    (∑ p ∈ S, ∑ q ∈ S, max (f p*g q - f' p*g' q) 0) ≤
      (∑ p ∈ S, max (f p-f' p) 0)*(∑ q ∈ S, g q) +
      (∑ p ∈ S, f' p)*(∑ q ∈ S, max (g q-g' q) 0) := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  refine max_le ?_ (add_nonneg (mul_nonneg (le_max_right ..) (hg q hq))
    (mul_nonneg (hf p hp) (le_max_right ..)))
  calc
    _ = (f p-f' p)*g q + f' p*(g q-g' q) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (hg q hq))
      (mul_le_mul_of_nonneg_left (le_max_left ..) (hf p hp))

lemma joint_bound (ha : ∀ i ≤ n, (∑ p ∈ S, a i p) ≤ t)
    (hn : ∀ i ≤ n, ∀ p ∈ S, 0 ≤ a i p) :
    (∑ p ∈ S, ∑ q ∈ S, upCost (fun i => a i p*a i q) n) ≤
      2*t*loadSum S a n := by
  induction n with
  | zero =>
    rw [load_initial]
    simp only [upCost,range_zero,sum_empty,add_zero,← mul_sum,← sum_mul]
    have hh : 0 ≤ ∑ p ∈ S, a 0 p := sum_nonneg (hn _ le_rfl)
    have := ha _ le_rfl
    nlinarith
  | succ n ih =>
    simp only [up_succ,sum_add_distrib]
    rw [load_succ,mul_add]
    apply add_le_add (ih (fun i hi => ha i (by omega)) (fun i hi => hn i (by omega)))
    have hv := joint_increase (g':=a n) (f:=a (n+1)) S (hn (n+1) le_rfl) (hn n (by omega))
    apply hv.trans
    have hv₀ : 0 ≤ ∑ p ∈ S, max (a (n+1) p-a n p) 0 := sum_nonneg (fun _ _ => le_max_right ..)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ha (n+1) le_rfl) hv₀)
      (mul_le_mul_of_nonneg_right (ha n (by omega)) hv₀)).trans ?_
    exact le_of_eq (by ring)

def corr (S : Finset ℕ) (a : ℕ → ℕ → ℝ) (X i : ℕ) :=
  ∑ p ∈ S, ∑ q ∈ S, if p+q = X+i then a i p*a i q else 0

def diag (S : Finset ℕ) (a : ℕ → ℕ → ℝ) (X i : ℕ) :=
  ∑ p ∈ S, if p+p = X+i then a i p else 0

lemma charge_one (f : ℕ → ℝ) (h₀ : 0 ≤ f 0) (k X n : ℕ) :
    (∑ i ∈ range (n+1), if k = X+i then f i else 0) ≤ upCost f n := by
  by_cases he : ∃ i ≤ n, k = X+i
  · obtain ⟨i,hi,hk⟩ := he
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))
      (fun j _ hj => by simp [show k ≠ X+j by omega])]
    simpa only [hk,↓reduceIte] using here_le f hi
  rw [sum_eq_zero (fun i hi => by
    have := mem_range.mp hi;simp [show k ≠ X+i from fun h => he ⟨i,by omega,h⟩])]
  exact h₀.trans (here_le f (by omega : 0 ≤ n))

lemma corr_total (X : ℕ) (ha : ∀ i ≤ n, (∑ p ∈ S, a i p) ≤ t)
    (hn : ∀ i ≤ n, ∀ p ∈ S, 0 ≤ a i p) :
    (∑ i ∈ range (n+1), corr S a X i) ≤ 2*t*loadSum S a n := by
  unfold corr
  rw [sum_comm]
  refine le_trans ?_ (joint_bound ha hn)
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  exact sum_le_sum (fun q hq => charge_one (fun i => a i p * a i q)
    (mul_nonneg (hn 0 (by omega) p hp) (hn 0 (by omega) q hq)) (p+q) X n)

lemma diag_total (X n : ℕ) (ha : ∀ p ∈ S, 0 ≤ a 0 p) :
    (∑ i ∈ range (n+1), diag S a X i) ≤ loadSum S a n := by
  unfold diag
  rw [sum_comm]
  exact sum_le_sum (fun p hp => charge_one (fun i => a i p) (ha p hp) (p+p) X n)

#print axioms G018Thin.up_back
#print axioms G018Thin.joint_bound
#print axioms G018Thin.charge_one
#print axioms G018Thin.corr_total
#print axioms G018Thin.diag_total

end
end G018Thin

/-!
Combine the algebraic sensitivity estimate with the variation bound.
The order of the observations is arbitrary in each monotone stream.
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


lemma rise (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (A : Finset ℕ) (ht : S ⊆ T) :
    (∑ p ∈ A, max (sens x c r T p - sens x c r S p) 0) ≤
      2*(Real.log (Z x c r T) - Real.log (Z x c r S)) := by
  let f := fun p => max (sens x c r T p - sens x c r S p) 0
  have hh (p) (hp : p ∉ T \ S) : f p = 0 := by
    by_cases h : p ∈ S
    · exact max_eq_right (sub_nonpos.mpr (sens_down x c r ht h))
    have hn : p ∉ T := fun he => hp (mem_sdiff.mpr ⟨he,h⟩)
    simp [f,sens_off x c r h,sens_off x c r hn]
  have hu (p) (_hp : p ∈ T \ S) : f p ≤ sens x c r T p :=
    max_le (sub_le_self _ (sens_nn ..)) (sens_nn ..)
  have he : ∑ p ∈ A, f p = ∑ p ∈ A ∩ (T \ S), f p :=
    (sum_subset inter_subset_left (fun p hp hn => hh p fun h => hn (mem_inter.mpr ⟨hp,h⟩))).symm
  change (∑ p ∈ A, f p) ≤ _
  rw [he]
  refine le_trans ?_ ((sum_le_sum hu).trans (charge x c r ht))
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right ..)

lemma rising_load (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (A : Finset ℕ) (ht : ∀ i < n, F i ⊆ F (i+1)) :
    loadSum A (fun i => sens x c r (F i)) n ≤ 2*Real.log (Z x c r (F n)) := by
  induction n with
  | zero => rw [load_initial];exact charge_all ..
  | succ n ih =>
    rw [load_succ]
    refine (add_le_add (ih (fun i hi => ht _ (by omega))) (rise x c r A (ht n (by omega)))).trans ?_
    exact le_of_eq (by ring)

lemma monotone_load (r : ℕ) (A : Finset ℕ) (hs : ∀ i ≤ n, mesh x c W (F i))
    (hh : ∀ i ≤ n, (F i).card ≤ 2^L)
    (ht : (∀ i < n, F i ⊆ F (i+1)) ∨ (∀ i < n, F (i+1) ⊆ F i)) :
    loadSum A (fun i => sens x c r (F i)) n ≤ 2*(topCount W L r:ℝ) := by
  rcases ht with h|h
  · exact (rising_load x c r A h).trans
      (mul_le_mul_of_nonneg_left (Z_log r (hh n le_rfl) (hs n le_rfl)) (by norm_num))
  have hb (i) (hi : i < n) : F (n-i) ⊆ F (n-(i+1)) := by
    simpa only [show n-(i+1)+1 = n-i by omega] using h (n-(i+1)) (by omega)
  have hg := rising_load x c r A (F:=fun i => F (n-i)) hb
  have ht' : loadSum A (fun i => sens x c r (F (n-i))) n =
      loadSum A (fun i => sens x c r (F i)) n :=
    sum_congr rfl (fun p _ => up_back (fun i => sens x c r (F i) p) n)
  rw [ht',Nat.sub_self] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (Z_log r (hh 0 (by omega)) (hs 0 (by omega))) (by norm_num))

#print axioms G018Thin.rise
#print axioms G018Thin.rising_load
#print axioms G018Thin.monotone_load

end
end G018Thin
