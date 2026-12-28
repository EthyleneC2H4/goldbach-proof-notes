import JointRoutes
import DampedCriterion

/- An elementary loss of order (log n)^(1/3) in the local factor suffices.
The two nonzero reduced classes modulo 6 are the only ones used here. -/
namespace G018RealRoots
open G018Transfer Finset Filter
open G018TransferWindow (S S_pos D v v_pos)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {m p n j i k X : ℕ} {s : Finset ℕ} {ε : ℝ}

def Valid (s : Finset ℕ) := ∀ p ∈ s, p.Prime ∧ 5 ≤ p

lemma residues (h : Valid s) (hp : p ∈ s) :
    (p%6=1 ∨ p%6=5) ∧ 3*(p/3)+1 ≤ p ∧ 1 ≤ p/3 := by
  obtain ⟨h₁,h₂⟩ := h p hp
  have hi := h₁.eq_two_or_odd
  have hd : ¬ 3 ∣ p := fun hh => by have := (Nat.dvd_prime h₁).mp hh;omega
  omega

lemma rank_bound (h : Valid s) (hp : p ∈ s) (ht : ∀ q ∈ s, q ≤ p) :
    3*s.card+1 ≤ p := by
  have hr : s.card ≤ (Icc 1 (p/3)).card := by
    apply card_le_card_of_injOn (fun q => q/3)
    · intro q hq
      exact mem_Icc.mpr ⟨(residues h hq).2.2,Nat.div_le_div_right (ht q hq)⟩
    intro q hq v hv he
    have h₁ := (residues h hq).1
    have h₂ := (residues h hv).1
    dsimp at he
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hr
  have := (residues h hp).2.1
  omega

lemma single_step (hp : 5 ≤ p) (h : 3*(k+1)+1 ≤ p) :
    (1+v p)^3 * (max 1 (3*(k:ℝ))) ≤ 3*((k:ℝ)+1) := by
  have hh : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hc : (0:ℝ) < p-2 := by linarith
  by_cases hk : k=0
  · subst k
    have hh' : 1+v p ≤ 4/3 := by
      unfold v
      have ht := one_div_le_one_div_of_le (show (0:ℝ)<3 by norm_num)
        (by linarith : (3:ℝ) ≤ p-2)
      linarith
    norm_num
    linarith only [pow_le_pow_left₀ (add_nonneg zero_le_one (v_pos hp).le) hh' 3]
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hh' : 3*((k:ℝ)+1)+1 ≤ p := by exact_mod_cast h
  have ht : 1+v p ≤ (3*k+3:ℝ)/(3*k+2) := by
    unfold v
    have hv : (0:ℝ) < 3*k+2 := by positivity
    have hw := one_div_le_one_div_of_le hv (by linarith : (3*k+2:ℝ) ≤ p-2)
    rwa [show (3*k+3:ℝ)/(3*k+2)=1+1/(3*k+2:ℝ) by field_simp;ring,
      add_le_add_iff_left]
  rw [max_eq_right (by linarith : (1:ℝ) ≤ 3*k)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg zero_le_one (v_pos hp).le) ht 3) (by positivity)).trans ?_
  field_simp
  nlinarith

theorem cube (h : Valid s) :
    (∏ p ∈ s, (1+v p))^3 ≤ max 1 (3*(s.card:ℝ)) := by
  induction s using Finset.induction_on_max with
  | empty => norm_num
  | insert p t hlt ih =>
    have hn : p ∉ t := fun hp => (hlt p hp).false
    have hp := h p (mem_insert_self ..)
    have hv := rank_bound h (mem_insert_self p t) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact le_rfl
      exact (hlt i hi).le)
    have ht := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem hn] at hv
    rw [prod_insert hn,mul_pow,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
      max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) t.card])]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg (add_nonneg zero_le_one (v_pos hp.2).le) _)).trans
      (single_step hp.2 hv)

lemma local_bound (hm : 0 < m) (hu : m ≤ 2^(k+1)) (hk : 1 ≤ k) :
    S m ^ 3 ≤ 6*k := by
  have hh : Valid (D m) := fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hp : 2^(D m).card ≤ 2^(k+1) := by
    have hd := (prod_dvd_prod_of_subset (D m) m.primeFactors (fun i => i)
      (filter_subset ..)).trans (Nat.prod_primeFactors_dvd m)
    exact (pow_card_le_prod (D m) (fun i => i) 2 (fun p h => (hh p h).1.two_le)).trans
      ((Nat.le_of_dvd hm hd).trans hu)
  have hc : (D m).card ≤ k+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  refine (cube hh).trans (max_le ?_ ?_)
  · exact_mod_cast (show 1 ≤ 6*k by omega)
  · exact_mod_cast (show 3*(D m).card ≤ 6*k by omega)

lemma side_cap (hf : Frame n) (he : Even n)
    (hj : j ≤ width n) (hm : m = n+6*j ∨ m = n-6*j)
    (hd : ¬G018Joint.danger m) (hl : 65536 ≤ m) :
    R n m * L n ≤ 3*n*S m := by
  have hw := hf.2.1
  rw [Nat.even_iff] at he
  have hem : Even m := by rw [Nat.even_iff];omega
  have hu : charge G018Mean.singular m < width m*(m:ℝ)^2/100000 := by
    by_contra! h
    exact hd ⟨hl,hem,Or.inr (by linarith only [h])⟩
  have hv : 0 < (width m:ℝ) := Nat.cast_pos.mpr (by unfold width;omega)
  have h₁ : |err G018Mean.singular m| ≤ (m:ℝ)/250 := by
    have hi : 0 ≤ ∑ i ∈ Icc 1 (width m), edgeSq G018Mean.singular m i := by unfold edgeSq;positivity
    unfold charge at hu
    have hh : (err G018Mean.singular m)^2 < (m:ℝ)^2/100000 := by
      apply lt_of_mul_lt_mul_left _ hv.le
      linarith only [hu,hi]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]; linarith only [hh,sq_nonneg (m:ℝ)]
  have h₂ := side_price (m:=m) G018Joint.normal hf (by omega) hem (by omega) (by omega)
  refine h₂.trans ?_
  rw [mul_comm (3*(n:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (S_pos m).le
  unfold budget scale
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  have ht := mul_le_mul_of_nonneg_right G018Mean.bracket.2 (Nat.cast_nonneg (α:=ℝ) n)
  split <;> linarith only [h₁,ht,hm',Nat.cast_nonneg (α:=ℝ) n]

lemma loss (hm : m ≤ n + 6*k) : A m ≤ R n m + 12*k := by
  let extra := Icc 1 (6*k) ∪ Ico n (n+6*k)
  have hs : pool m m ⊆ pool n m ∪ extra := by
    intro p hp
    simp only [pool,P,mem_filter,mem_Ico] at hp
    rw [mem_union]
    by_cases ht : p < n ∧ m-p < n
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,ht.1⟩,hp.1.2⟩,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,ht.2⟩,hp.2.2⟩⟩)
    right
    simp only [extra,mem_union,mem_Icc,mem_Ico]
    omega
  have h : extra.card ≤ 12*k := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Icc,Nat.card_Ico];omega
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left h _))

lemma width_cut (hf : Frame n) : (width n:ℝ) ≤ cut n := by
  have hn := hf.1
  have hi : 16 ≤ Nat.log 2 n := by have := G018Transfer.bit_min hn;unfold width at this;omega
  have h (t : ℕ) (ht : 16 ≤ t) : (t+1)^2 ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t];nlinarith
  have hh : (width n:ℝ)^2 ≤ n := by
    exact_mod_cast (h _ hi).trans (Nat.pow_log_le_self 2 (by omega : n≠0))
  have hv := Real.le_sqrt_of_sq_le hh
  rw [Real.sqrt_eq_rpow] at hv
  exact hv.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n by omega)) (by norm_num))

lemma side_min (hf : Frame n) (he : Even n) (hj : j ≤ width n)
    (hm : m = n+6*j ∨ m = n-6*j)
    (hd : ¬G018Joint.danger m) (hl : 65536 ≤ m) :
    (n:ℝ)/10 ≤ R n m * L n := by
  have hw := hf.2.2.2.1
  rw [Nat.even_iff] at he
  have hem : Even m := by rw [Nat.even_iff];omega
  have hx := (G018Joint.safe hl hem hd).2.1
  have h₀ := hf.1
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  have hm'' : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by omega)
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : (m:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hlog : Real.log m ≤ 2*Real.log n := by
    have hp := Real.log_le_log hm₀ hs
    rw [Real.log_pow,Nat.cast_ofNat] at hp
    exact hp
  have hl' : L m ≤ 4*L n := by
    unfold L
    linarith only [pow_le_pow_left₀ (Real.log_natCast_nonneg m) hlog 2]
  have hA : (A m:ℝ) ≤ R n m + 12*width n := by
    exact_mod_cast loss (show m ≤ n+6*width n by omega)
  have hL : 0 ≤ L n := sq_nonneg _
  have hu := mul_le_mul_of_nonneg_right (width_cut hf) hL
  have hc := mul_le_mul_of_nonneg_right hA hL
  have hcc := mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (A m))
  linarith only [hu,hc,hcc,hx,hf.2.2.2.2.1,hm'',hn]

def size (n : ℕ) := 131072 ≤ n ∧ Frame n ∧ 20250000 ≤ Real.sqrt (width n)
def goodWindow (n : ℕ) := size n ∧
  ∀ m ∈ Icc (n-6*width n) (n+6*width n), ¬G018Joint.danger m
def sample (n i : ℕ) := n-6*width n+6*i
def a (n i : ℕ) := (R n (sample n i):ℝ)
def fringe (n : ℕ) := 65536 ≤ n ∧ Even n ∧ ¬goodWindow n
def badSet (X : ℕ) := (range (X+1)).filter fringe

lemma width_tends : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [eventually_ge_atTop (2^c:ℕ)] with n hn
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)

lemma eventually_size : ∀ᶠ n : ℕ in atTop, size n := by
  have h := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_tends)
  filter_upwards [eventually_ge_atTop 131072,eventually_frame,h.eventually_ge_atTop 20250000]
    with n hn hf hq using ⟨hn,hf,hq⟩

lemma S_small (h : size n) (hm : 0 < m) (hu : m ≤ n+6*width n) :
    150*S m ≤ Real.sqrt (width n) := by
  have hf := h.2.1
  have hk := G018Transfer.bit_min hf.1
  have hc := local_bound hm (hu.trans hf.2.2.1) (by omega)
  have hr := h.2.2
  let k := width n
  have hl : (150:ℝ)^3*6 ≤ Real.sqrt k := by norm_num;exact hr
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Real.sqrt_nonneg _)
  rw [mul_pow,show Real.sqrt (width n)^3=Real.sqrt k * k by
    dsimp [k];rw [pow_succ',Real.sq_sqrt (by positivity)]]
  apply le_trans (mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (150:ℝ)^3))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)

lemma sample_bounds (h : goodWindow n) (he : Even n) (hi : i ≤ 2*width n) :
    (n:ℝ)/10 ≤ a n i * L n ∧
    150*(a n i * L n) ≤ 3*n*Real.sqrt (width n) := by
  have hf := h.1.2.1
  have hw := hf.2.2.2.1
  have hn := h.1.1
  have hl : 65536 ≤ sample n i := by unfold sample;omega
  have hu : sample n i ∈ Icc (n-6*width n) (n+6*width n) := by
    rw [mem_Icc,sample];omega
  have hs := h.2 _ hu
  obtain ⟨j,hj,hm⟩ : ∃ j ≤ width n,
      sample n i = n+6*j ∨ sample n i = n-6*j := by
    rcases le_total i (width n) with hi'|hi'
    · exact ⟨width n-i,by omega,Or.inr (by unfold sample;omega)⟩
    exact ⟨i-width n,by omega,Or.inl (by unfold sample;omega)⟩
  refine ⟨side_min hf he hj hm hs hl,?_⟩
  have ht := side_cap hf he hj hm hs hl
  have hv := S_small h.1 (show 0 < sample n i by omega) (mem_Icc.mp hu).2
  unfold a
  linarith only [ht,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)]

theorem regular (h : goodWindow n) (he : Even n) :
    G018Damped.regular (2*width n) (Real.sqrt (width n)) (a n) := by
  have hn := h.1.1
  have hp : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hl : 0 < L n := sq_pos_of_pos (Real.log_pos hp)
  refine ⟨by linarith only [h.1.2.2],?_,?_⟩
  · intro i hi
    apply pos_of_mul_pos_left _ hl.le
    linarith only [hp,(sample_bounds h he hi).1]
  intro i hi j hj
  apply le_of_mul_le_mul_right _ hl
  have hv := mul_le_mul_of_nonneg_left (sample_bounds h he hj).1
    (Real.sqrt_nonneg (width n:ℝ))
  linarith only [(sample_bounds h he hi).2,hv]

def realTest (n : ℕ) :=
  0 < G018Damped.poly (a n) (2*width n) (width n) 1 ∧
    ∃ z : Fin (2*width n) → ℝ, Function.Injective z ∧
      ∀ i, z i < 0 ∧ G018Damped.poly (a n) (2*width n) (width n) (z i) = 0

theorem holds (h : goodWindow n) (he : Even n) : realTest n := by
  have hr := G018Damped.roots (regular h he)
  rw [Real.sq_sqrt (by positivity : 0 ≤ (width n:ℝ))] at hr
  exact hr

lemma covers (h : G018Joint.danger n) : fringe n := by
  refine ⟨h.1,h.2.1,?_⟩
  intro hs
  exact hs.2 n (mem_Icc.mpr ⟨Nat.sub_le ..,Nat.le_add_right ..⟩) h

theorem cover_count {b : ℕ} (hb : ∀ n ≥ b, size n) (X : ℕ) :
    (badSet X).card ≤ b + (G018Joint.marked (2*X)).card * (12*width X+1) := by
  let around := fun m => Icc (m-6*width X) (m+6*width X)
  have hs : badSet X ⊆ range b ∪ (G018Joint.marked (2*X)).biUnion around := by
    intro n hn
    obtain ⟨hr,hl,he,hf⟩ := mem_filter.mp hn
    have hh := mem_range.mp hr
    rw [mem_union,mem_range]
    rcases lt_or_ge n b with hn|hn
    · exact Or.inl hn
    have h := hb n hn
    have ht := h.2.1.2.1
    have hw : width n ≤ width X := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hg : ¬(∀ m ∈ Icc (n-6*width n) (n+6*width n), ¬G018Joint.danger m) :=
      fun g => hf ⟨h,g⟩
    push Not at hg
    obtain ⟨m,hm,hd⟩ := hg
    rw [mem_Icc] at hm
    refine Or.inr (mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩,?_⟩)
    rw [mem_Icc];omega
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  rw [card_range]
  apply Nat.add_le_add_left
  apply card_biUnion_le_card_mul
  intro m _
  dsimp only [around];rw [Nat.card_Icc];omega

lemma width_upper {t : ℝ} (ht : 0 < t) :
    ∀ᶠ X : ℕ in atTop, ((12*width X+1:ℕ):ℝ) ≤ 25 * (X:ℝ)^t := by
  filter_upwards [eventually_ge_atTop 2,G018Transfer.tiny_log t ht (1/2) (by norm_num) 1]
    with X hx hh
  have hs : (2:ℝ)^Nat.log 2 X ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0)
  have hp := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at hp
  rw [pow_one] at hh
  have hv := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by
    linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))
  have ha := Real.one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast (show 1≤X by omega)) ht.le
  unfold width;push_cast
  linarith only [hh,hp,hv,ha]

theorem bound (h : G018Pan.Line) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((badSet X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_size
  have ht : 0 < ε/2 := by positivity
  obtain ⟨B,hB,hb⟩ := G018Joint.cardinal h ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp (width_upper ht)
  let C := N + M + 1 + 25 * B * (2:ℝ)^(1/2+ε/2)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro X hx
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr hx
  have hu := Real.one_le_rpow (show (1:ℝ)≤X by exact_mod_cast hx)
    (show (0:ℝ)≤1/2+ε by positivity)
  have hinit : (N:ℝ)+M+1 ≤ C := le_add_of_nonneg_right (by positivity)
  by_cases hs : X < M
  · have hc : (badSet X).card ≤ X+1 := by
      simpa only [badSet,card_range] using card_filter_le (range (X+1)) fringe
    have ha : ((badSet X).card:ℝ) ≤ M := by exact_mod_cast (show (badSet X).card ≤ M by omega)
    exact (ha.trans (by linarith : (M:ℝ) ≤ C)).trans
      (le_mul_of_one_le_right (by unfold C;positivity) hu)
  have hc : ((badSet X).card:ℝ) ≤
      (N:ℝ) + (G018Joint.marked (2*X)).card * ((12*width X+1:ℕ):ℝ) := by
    exact_mod_cast cover_count hN X
  have hv := mul_le_mul (hb (2*X) (by omega)) (hM X (by omega)) (by positivity) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hp.le] at hv
  have hr : (X:ℝ)^(1/2+ε/2)*(X:ℝ)^(ε/2) = (X:ℝ)^(1/2+ε) := by
    rw [← Real.rpow_add hp,show 1/2+ε/2+ε/2=1/2+ε by ring]
  have h₀ : (N:ℝ) ≤ ((N:ℝ)+M+1)*(X:ℝ)^(1/2+ε) :=
    le_trans (by linarith : (N:ℝ) ≤ (N:ℝ)+M+1) (le_mul_of_one_le_right (by positivity) hu)
  apply hc.trans
  apply le_trans (add_le_add h₀ hv)
  unfold C
  rw [add_mul]
  apply le_of_eq
  rw [← hr]
  ring

theorem criterion :
  (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
      let T := fun i : ℕ => i*(i-1)/2
      let F := fun x : ℝ => ∑ i ∈ Finset.range (2*k+1),
        (R (n-6*k+6*i) : ℝ) * (k:ℝ)^(T (2*k)-T i) * x^i
      0 < F 1 ∧ ∃ z : Fin (2*k) → ℝ, Function.Injective z ∧ ∀ i, z i < 0 ∧ F (z i) = 0) ↔ ∀ n : ℕ, fringe n → realTest n := by
  constructor
  · intro h n hd
    exact h n hd.1 hd.2.1
  intro h n hn he
  change realTest n
  by_cases ht : goodWindow n
  · exact holds ht he
  exact h n ⟨hn,he,ht⟩

end
end G018RealRoots
#print axioms G018RealRoots.cube
#print axioms G018RealRoots.side_cap
#print axioms G018RealRoots.side_min
#print axioms G018RealRoots.regular
#print axioms G018RealRoots.holds
#print axioms G018RealRoots.covers
#print axioms G018RealRoots.bound
#print axioms G018RealRoots.criterion
