import ThinBasis

/-!
Vandermonde weights on all independent subsets through rank r.
The average of their indicator vectors dominates pointwise L¹
sensitivity. Both repeated nodes and a deficient rank are allowed.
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

variable {z a : ℕ → ℝ}

def wt (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (B : Finset ℕ) : ℝ :=
  if B.card ≤ r then Real.sqrt (vol x c B) else 0
def Z (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) :=
  ∑ B ∈ S.powerset, wt x c r B
def gain (x : ℕ → ℝ) (c : ℝ) (r p : ℕ) (S : Finset ℕ) :=
  ∑ B ∈ S.powerset, wt x c r (insert p B)
def lin (x : ℕ → ℝ) (r : ℕ) (a : ℕ → ℝ) (p : ℕ) :=
  ∑ j ∈ range r, a j * x p^j

lemma wt_nn (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (B : Finset ℕ) : 0 ≤ wt x c r B := by
  unfold wt;split <;> positivity

lemma Z_bot (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) : 1 ≤ Z x c r S := by
  have he : (∅ : Finset ℕ) ∈ S.powerset := by simp
  simpa [Z,wt,vol] using single_le_sum (f:=wt x c r) (fun _ _ => wt_nn ..) he

lemma Z_pos (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) : 0 < Z x c r S :=
  lt_of_lt_of_le zero_lt_one (Z_bot ..)

lemma Z_mono (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (ht : S ⊆ T) :
    Z x c r S ≤ Z x c r T :=
  sum_le_sum_of_subset_of_nonneg (fun _ hb => mem_powerset.mpr ((mem_powerset.mp hb).trans ht))
    (fun _ _ _ => wt_nn ..)

lemma Z_add (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (hp : p ∉ S) :
    Z x c r (insert p S) = Z x c r S + gain x c r p S :=
  sum_powerset_insert hp _

lemma wt_nodes (h : 0 < wt x c r B) : B.card ≤ r ∧ nodes x B := by
  have hr : B.card ≤ r := by
    by_contra hn
    simp [wt,hn] at h
  refine ⟨hr,?_⟩
  intro i hi j hj he
  by_contra hne
  have hz : row x c i (B.erase i) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne,hj⟩) (by simp [scaled,he])
  have hv : vol x c B = 0 := by
    unfold vol
    rw [prod_eq_zero (s:=B) (f:=fun i => row x c i (B.erase i)) hi hz,mul_zero]
  simp [wt,hr,hv] at h

lemma lin_lag (h : nodes x B) (p : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ B, lag x p B i * lin x B.card a i = lin x B.card a p := by
  unfold lin
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← lag_sum h p (mem_range.mp hj),mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

lemma wt_replace (h : nodes x B) (hr : B.card ≤ r) (c : ℝ) (hp : p ∉ B) (hi : i ∈ B) :
    wt x c r (insert p (B.erase i)) = |lag x p B i| * wt x c r B := by
  have hn := card_pos.mpr (show B.Nonempty from ⟨i,hi⟩)
  have ht : p ∉ B.erase i := fun hz => hp (mem_erase.mp hz).2
  have hsize : (insert p (B.erase i)).card ≤ r := by
    rw [card_insert_of_notMem ht,card_erase_of_mem hi];omega
  have hh := vol_insert x c (show i ∉ B.erase i from notMem_erase _ _)
  rw [insert_erase hi] at hh
  have hv : vol x c (insert p (B.erase i)) = |lag x p B i|^2 * vol x c B := by
    rw [vol_insert x c ht,← lag_row h c hi p,hh]
    ring
  simp only [wt,hsize,hr,↓reduceIte,hv,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]

lemma wt_insert (hs : mesh x c W S) (hb : B ⊆ S)
    (hp : p ∈ S) (hr : B.card < r) (hnew : ∀ i ∈ B, x i ≠ x p) :
    wt x c r B ≤ wt x c r (insert p B) := by
  have hn : p ∉ B := fun h => hnew p h rfl
  have hv : 1 ≤ row x c p B :=
    one_le_prod₀ (fun j hj => (hs.2 _ hp _ (hb hj)).2 (hnew j hj).symm)
  have hcard : (insert p B).card ≤ r := by rw [card_insert_of_notMem hn];omega
  simp only [wt,hcard,hr.le,↓reduceIte,vol_insert x c hn]
  apply Real.sqrt_le_sqrt
  have hz := vol_nn hs.1 x B
  exact le_trans (b:=2 * vol x c B) (by linarith)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hv))

def exchangeSum (x : ℕ → ℝ) (c : ℝ) (r p : ℕ) (z : ℕ → ℝ) (B : Finset ℕ) :=
  ∑ i ∈ B, |z i| * wt x c r (insert p (B.erase i))

lemma exchange_nn (x : ℕ → ℝ) (c : ℝ) (r p : ℕ) (z : ℕ → ℝ) (B : Finset ℕ) :
    0 ≤ exchangeSum x c r p z B :=
  sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (wt_nn ..))

lemma major (hs : mesh x c W (insert p S)) (hp : p ∉ S) (hb : B ⊆ S)
    (a : ℕ → ℝ) (r : ℕ) :
    |lin x r a p| * wt x c r B ≤
      |lin x r a p| * wt x c r (insert p B) + exchangeSum x c r p (lin x r a) B := by
  have hh : p ∉ B := fun he => hp (hb he)
  have ht := mul_nonneg (abs_nonneg (lin x r a p)) (wt_nn x c r (insert p B))
  rcases (wt_nn x c r B).eq_or_lt with hz|hz
  · rw [← hz,mul_zero];exact add_nonneg ht (exchange_nn ..)
  obtain ⟨hr,hx⟩ := wt_nodes hz
  rcases hr.eq_or_lt with rfl|hr
  · refine le_trans ?_ (le_add_of_nonneg_left ht)
    nth_rw 1 [← lin_lag hx p a]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hz.le) ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [abs_mul,wt_replace hx le_rfl c hh hi]
    exact le_of_eq (by ring)
  by_cases hg : ∀ i ∈ B, x i ≠ x p
  · exact le_trans (mul_le_mul_of_nonneg_left (wt_insert hs
      (hb.trans (subset_insert ..)) (mem_insert_self ..) hr hg) (abs_nonneg _))
      (le_add_of_nonneg_right (exchange_nn ..))
  push Not at hg
  obtain ⟨i,hi,he⟩ := hg
  have he' : row x c p (B.erase i) = row x c i (B.erase i) := by simp [row,scaled,he]
  have hv := vol_insert x c (show i ∉ B.erase i from notMem_erase _ _)
  rw [insert_erase hi] at hv
  have hc : (insert p (B.erase i)).card = B.card := by
    have := card_pos.mpr (show B.Nonempty from ⟨i,hi⟩)
    rw [card_insert_of_notMem (show p ∉ B.erase i from fun h => hh (mem_erase.mp h).2),
      card_erase_of_mem hi]
    omega
  have hwt : wt x c r (insert p (B.erase i)) = wt x c r B := by
    rw [wt,wt,hc,vol_insert x c (show p ∉ B.erase i from fun h => hh (mem_erase.mp h).2),he',← hv]
  refine le_trans ?_ (le_add_of_nonneg_left ht)
  unfold exchangeSum
  refine le_trans ?_ (single_le_sum (f:=fun j => |lin x r a j| * wt x c r (insert p (B.erase j)))
    (fun _ _ => mul_nonneg (abs_nonneg _) (wt_nn ..)) hi)
  simp [hwt,lin,he]

lemma exchange_bound (x : ℕ → ℝ) (c : ℝ) (r p : ℕ) (z : ℕ → ℝ) (S : Finset ℕ) :
    ∑ B ∈ S.powerset, exchangeSum x c r p z B ≤ (∑ i ∈ S, |z i|) * gain x c r p S := by
  let f (i : ℕ) (B : Finset ℕ) := if i ∈ B then wt x c r (insert p (B.erase i)) else 0
  have he (B : Finset ℕ) (hb : B ∈ S.powerset) :
      exchangeSum x c r p z B = ∑ i ∈ S, |z i| * f i B := by
    rw [← sum_subset (mem_powerset.mp hb) (fun i _ hi => by simp [f,hi])]
    exact sum_congr rfl (fun i hi => by simp [f,hi])
  rw [sum_congr rfl he,sum_comm,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h₁ := sum_powerset_insert (notMem_erase i S) (f i)
  rw [insert_erase hi] at h₁
  have hh (B) (hb : B ∈ (S.erase i).powerset) : i ∉ B :=
    fun h => (mem_erase.mp (mem_powerset.mp hb h)).1 rfl
  rw [h₁,sum_eq_zero (fun B hb => show f i B = 0 by simp [f,hh B hb]),zero_add]
  unfold gain
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show (S.erase i).powerset ⊆ S.powerset from
      fun _ hb => mem_powerset.mpr ((mem_powerset.mp hb).trans (erase_subset ..)))
    (fun _ _ _ => wt_nn ..))
  exact le_of_eq (sum_congr rfl fun B hb => by simp [f,erase_insert (hh B hb)])

lemma point_estimate (hs : mesh x c W (insert p S)) (hp : p ∉ S) (a : ℕ → ℝ) (r : ℕ) :
    |lin x r a p| * Z x c r (insert p S) ≤
      2 * gain x c r p S * (∑ i ∈ insert p S, |lin x r a i|) := by
  let z := lin x r a
  have he := sum_le_sum (s:=S.powerset) (fun B hb => major hs hp (mem_powerset.mp hb) a r)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  change |z p| * Z x c r S ≤ |z p| * gain x c r p S +
    ∑ B ∈ S.powerset, exchangeSum x c r p z B at he
  have hh := he.trans (add_le_add le_rfl (exchange_bound x c r p z S))
  rw [Z_add x c r hp,sum_insert hp]
  have h₀ : 0 ≤ gain x c r p S := sum_nonneg fun _ _ => wt_nn ..
  have h₁ : 0 ≤ (∑ i ∈ S, |z i|) := sum_nonneg fun _ _ => abs_nonneg _
  change |z p| * _ ≤ _ * (|z p| + ∑ i ∈ S, |z i|)
  nlinarith only [hh,mul_nonneg h₀ h₁]

def ratio (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) :=
  2*(Z x c r S - Z x c r (S.erase p)) / Z x c r S

lemma ratio_nn (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) :
    0 ≤ ratio x c r S p := by
  unfold ratio
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Z_mono _ _ _ (erase_subset ..))))
    (Z_pos ..).le

lemma ratio_bound (hs : mesh x c W S) (hp : p ∈ S) (a : ℕ → ℝ) (r : ℕ) :
    |lin x r a p| ≤ ratio x c r S p * (∑ i ∈ S, |lin x r a i|) := by
  have he := point_estimate (p:=p) (S:=S.erase p) (by rw [insert_erase hp];exact hs)
    (notMem_erase _ _) a r
  rw [insert_erase hp] at he
  have hh := Z_add x c r (notMem_erase p S)
  rw [insert_erase hp] at hh
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (Z_pos ..),
    show Z x c r S - Z x c r (S.erase p) = gain x c r p (S.erase p) by linarith]
  exact he

lemma ratio_sum (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, ratio x c r S p ≤ 2*r := by
  have he (p) (hp : p ∈ S) :
      Z x c r S - Z x c r (S.erase p) =
        ∑ B ∈ S.powerset, if p ∈ B then wt x c r B else 0 := by
    have hu := Z_add x c r (notMem_erase p S)
    have hv := sum_powerset_insert (notMem_erase p S)
      (fun B => if p ∈ B then wt x c r B else 0)
    rw [insert_erase hp] at hu hv
    have hz : ∑ B ∈ (S.erase p).powerset, (if p ∈ B then wt x c r B else 0) = 0 := by
      apply sum_eq_zero
      intro B hb
      have hn : p ∉ B := fun h => (mem_erase.mp (mem_powerset.mp hb h)).1 rfl
      simp [hn]
    rw [hu,hv,hz]
    simp [gain]
  have hb (B : Finset ℕ) (hB : B ∈ S.powerset) :
      (∑ p ∈ S, if p ∈ B then wt x c r B else 0) ≤ (r:ℝ)*wt x c r B := by
    rw [← sum_filter,show S.filter (fun p => p ∈ B) = B from by
      ext p;exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_powerset.mp hB h,h⟩⟩,
      sum_const,nsmul_eq_mul]
    by_cases hh : B.card ≤ r
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (wt_nn ..)
    simp [wt,hh]
  unfold ratio
  rw [← sum_div,← mul_sum,sum_congr rfl he,sum_comm,div_le_iff₀ (Z_pos ..),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum hb).trans (by rw [← mul_sum];exact le_rfl))
    (by norm_num)

lemma ratio_log (x : ℕ → ℝ) (c : ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) :
    ratio x c r S p ≤ 2*(Real.log (Z x c r S) - Real.log (Z x c r (S.erase p))) := by
  have hp := Z_pos x c r S
  have hq := Z_pos x c r (S.erase p)
  have ht := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at ht
  unfold ratio
  rw [mul_div_assoc,sub_div,div_self hp.ne']
  linarith
#print axioms G018Thin.major
#print axioms G018Thin.exchange_bound
#print axioms G018Thin.point_estimate
#print axioms G018Thin.ratio_bound
#print axioms G018Thin.ratio_sum
#print axioms G018Thin.ratio_log

end
end G018Thin
