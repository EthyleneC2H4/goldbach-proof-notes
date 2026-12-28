import Mathlib
import FrontierPanPrimePowerCorrectionOneLog

/-!
Exact moment matching after a reflection-free thinning. We first solve a
finite interpolation problem, using a difference in the moments to avoid
a determinant estimate. For the Goldbach TH-8002 problem.
Developed with OpenAI GPT-6 via Codex.
-/
namespace G018Shadow
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {p q i j k D m n M r u v : ℕ} {x w E : ℕ → ℝ}
variable {S U P : Finset ℕ} {R B c ε δ : ℝ}

def unitNodes (x : ℕ → ℝ) (S : Finset ℕ) : Prop := ∀ p ∈ S, |x p| ≤ 1
def separated (x : ℕ → ℝ) (δ : ℝ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ ≤ |x p - x q|
def supported (S : Finset ℕ) (a : ℕ → ℝ) : Prop := ∀ p, p ∉ S → a p = 0
def represent (S : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) (E a : ℕ → ℝ) : Prop :=
  ∀ j < r, ∑ p ∈ S, a p*x p^j = E j

lemma rep_large (h : represent S x r E w) (hs : supported S w) (ht : S ⊆ U) :
    represent U x r E w := by
  intro j hj
  rw [← h j hj]
  symm
  exact sum_subset ht (fun p _ hp => by rw [hs _ hp,zero_mul])

lemma interpolate (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 0 ≤ B)
    (hx : unitNodes x S) (hs : separated x δ S) (hr : r ≤ S.card)
    (he : ∀ j < r, |E j| ≤ B) :
    ∃ a : ℕ → ℝ, supported S a ∧ represent S x r E a ∧
      ∑ p ∈ S, |a p| ≤ B*(5/δ)^r := by
  induction r generalizing B E S with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ => rfl,fun j hj => False.elim (by omega),?_⟩
    simpa using hb
  | succ r ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase p
    let F (j : ℕ) := E (j+1) - x p*E j
    have hF (j : ℕ) (hj : j<r) : |F j| ≤ 2*B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [he (j+1) (by omega),mul_le_mul (hx p hp) (he j (by omega))
        (abs_nonneg _) zero_le_one]
    have hsub : T ⊆ S := erase_subset _ _
    have hr' : r ≤ T.card := by rw [show T = _ from rfl,card_erase_of_mem hp];omega
    obtain ⟨a,ha,hrep,hb'⟩ := ih (S:=T) (B:=2*B) (E:=F) (by positivity)
      (fun i hi => hx _ (hsub hi))
      (fun i hi j hj h => hs i (hsub hi) j (hsub hj) h) hr' hF
    let b (i : ℕ) := a i/(x i-x p)
    let c (i : ℕ) := if i=p then E 0 - ∑ j ∈ T, b j else b i
    have heq (i : ℕ) (hi : i ∈ T) : c i=b i := ite_eq_right (mem_erase.mp hi).1
    have hdv (i : ℕ) (hi : i ∈ T) : δ ≤ |x i-x p| := hs i (hsub hi) p hp (mem_erase.mp hi).1
    have hh : ∑ i ∈ T, |b i| ≤ 2*B*(5/δ)^r/δ := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hb' hd.le)
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      rw [show b i = _ from rfl,abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hd (hdv i hi)
    have h₀ : c p = E 0-∑ j ∈ T, b j := by simp only [c,ite_true]
    refine ⟨c,?_,?_,?_⟩
    · intro i hi
      have hne : i≠p := by rintro rfl;contradiction
      dsimp only [c,b]
      rw [ite_eq_right hne,ha i (fun h => hi (hsub h)),zero_div]
    · intro j hj
      induction j with
      | zero =>
        rw [← add_sum_erase _ _ hp]
        simp only [pow_zero,mul_one,h₀]
        rw [sum_congr (s₁:=T) rfl (fun i hi => heq i hi)]
        ring
      | succ j hj' =>
        have hrj := hrep j (by omega)
        have ht : ∑ i ∈ S, c i*x i^(j+1) - x p*(∑ i ∈ S, c i*x i^j) =
            ∑ i ∈ T,a i*x i^j := by
          rw [mul_sum,← sum_sub_distrib,← add_sum_erase S _ hp]
          have hv : c p*x p^(j+1)-x p*(c p*x p^j)=0 := by rw [pow_succ];ring
          rw [hv,zero_add]
          apply sum_congr rfl
          intro i hi
          have hne : x i-x p ≠ 0 := abs_pos.mp (hd.trans_le (hdv i hi))
          rw [heq i hi,pow_succ]
          dsimp only [b]
          field_simp
        rw [hj' (by omega),hrj] at ht
        unfold F at ht
        linarith
    · rw [← add_sum_erase S _ hp,h₀]
      have hv : ∑ i ∈ T, |c i| = ∑ i ∈ T, |b i| :=
        sum_congr rfl (fun i hi => by rw [heq i hi])
      change |E 0-∑ i ∈ T,b i| + ∑ i ∈ T,|c i| ≤ _
      rw [hv]
      have hpow := one_le_pow₀ (show 1 ≤ 5/δ by rw [le_div_iff₀ hd];linarith) (n:=r)
      have hw : B ≤ B*(5/δ)^r/δ := by
        rw [le_div_iff₀ hd]
        exact mul_le_mul_of_nonneg_left (hd'.trans hpow) hb
      rw [pow_succ]
      simp only [div_eq_mul_inv] at hh hw ⊢
      linarith only [abs_sub (E 0) (∑ i ∈ T,b i),
        abs_sum_le_sum_abs b T,he 0 (by omega),hh,hw]

def sparse (x : ℕ → ℝ) (δ : ℝ) (M : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, (S.filter (fun q => |x q-x p| < δ)).card ≤ M

lemma sparse_small (hs : sparse x δ M S) (hu : U ⊆ S) : sparse x δ M U := by
  intro p hp
  exact (card_le_card (filter_subset_filter _ hu)).trans (hs p (hu hp))

lemma pick (hd : 0 < δ) (hs : sparse x δ M S) (h : r*M ≤ S.card) (hm : 0 < M) :
    ∃ T ⊆ S, T.card=r ∧ separated x δ T := by
  induction r generalizing S with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,by simp [separated]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by omega)
    let U := S.filter (fun q => |x q-x p| < δ)
    have hus : U ⊆ S := filter_subset .. 
    have hU : U.card ≤ M := hs p hp
    have hh : r*M ≤ (S \ U).card := by
      have ht := card_sdiff_add_card_eq_card hus
      omega
    obtain ⟨T,hT,ht,ht'⟩ := ih (sparse_small hs (sdiff_subset ..)) hh
    have hu : p ∉ T := fun ha =>
      (Finset.mem_sdiff.mp (hT ha)).2 (mem_filter.mpr ⟨hp,by simpa using hd⟩)
    have hsep : ∀ i ∈ T, δ ≤ |x i-x p| := by
      intro i hi
      have hb := Finset.mem_sdiff.mp (hT hi)
      exact le_of_not_gt (fun hg => hb.2 (mem_filter.mpr ⟨hb.1,hg⟩))
    refine ⟨insert p T,insert_subset hp (hT.trans (sdiff_subset ..)),by rw [card_insert_of_notMem hu,ht],?_⟩
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hii
    · rcases mem_insert.mp hj with rfl|hj
      · contradiction
      rw [abs_sub_comm];exact hsep j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hsep i hii
    exact ht' i hii j hj hne

lemma spread (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 0 ≤ B) (hc : 0 ≤ c)
    (hx : unitNodes x S) (hs : sparse x δ M S) (hm : 0 < M)
    (hsize : r*M + m*r ≤ S.card) (he : ∀ j < r, |E j| ≤ B) (hbound : B*(5/δ)^r ≤ c) :
    ∃ a : ℕ → ℝ, supported S a ∧ (∀ p, |a p| ≤ c) ∧
      represent S x r (fun j => (m:ℝ)*E j) a := by
  induction m generalizing S with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ => rfl,fun _ => by simpa using hc,by simp [represent]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨T,hT,ht,ht'⟩ := pick hd hs (show r*M ≤ S.card by omega) hm
    obtain ⟨a,ha,har,hab⟩ := interpolate hd hd' hb (S:=T)
      (fun i hi => hx _ (hT hi)) ht' ht.ge he
    have hv : r*M + m*r ≤ (S \ T).card := by
      have hw := card_sdiff_add_card_eq_card hT
      omega
    obtain ⟨b,hb₁,hb₂,hb₃⟩ := ih (S:=S \ T)
      (fun i hi => hx _ (Finset.mem_sdiff.mp hi).1)
      (sparse_small hs (sdiff_subset ..)) hv
    refine ⟨fun i => a i+b i,?_,?_,?_⟩
    · intro i hi
      dsimp only
      rw [ha i (fun h => hi (hT h)),hb₁ i (fun h => hi (Finset.mem_sdiff.mp h).1),add_zero]
    · intro i
      dsimp only
      by_cases hi : i ∈ T
      · rw [hb₁ i (fun h => (Finset.mem_sdiff.mp h).2 hi),add_zero]
        exact (single_le_sum (f:=fun i => |a i|) (fun _ _ => abs_nonneg _) hi).trans (hab.trans hbound)
      rw [ha i hi,zero_add];exact hb₂ i
    intro j hj
    simp only [add_mul,sum_add_distrib,rep_large har ha hT j hj,
      rep_large hb₃ hb₁ (sdiff_subset ..) j hj,Nat.cast_add,Nat.cast_one]
    ring

lemma scale_spread (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 0 ≤ B) (hm : 0 < M)
    (hx : unitNodes x S) (hs : sparse x δ M S)
    (hsize : 2*r*M ≤ S.card) (he : ∀ j < r, |E j| ≤ B) (hbound : 4*B*(5/δ)^r ≤ M) :
    ∃ a : ℕ → ℝ, supported S a ∧ (∀ p, |a p| ≤ 1/4) ∧ represent S x r E a := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  let F := fun j => E j/(M:ℝ)
  have hv (j : ℕ) (hj : j<r) : |F j| ≤ B/M := by
    dsimp [F];rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (he j hj) hp.le
  have hv' : B/(M:ℝ)*(5/δ)^r ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hbound]
  obtain ⟨a,ha,hl,hf⟩ := spread (m:=M) hd hd' (by positivity) (by norm_num : (0:ℝ)≤1/4)
    hx hs hm (by rw [show r*M+M*r=2*r*M by ring];exact hsize) hv hv'
  exact ⟨a,ha,hl,fun j hj => (hf j hj).trans (mul_div_cancel₀ _ hp.ne')⟩

def weight (w : ℕ → ℝ) (S : Finset ℕ) := ∀ p ∈ S, 1/2 ≤ w p ∧ w p ≤ 1
def discrepancy (x w : ℕ → ℝ) (S U : Finset ℕ) (j : ℕ) :=
  ∑ p ∈ S,w p*x p^j - 2*∑ p ∈ U,w p*x p^j

lemma enough (hr : 0 < r) (hw : weight w S) (hu : U ⊆ S)
    (hsize : 16*r*M ≤ S.card) (hB : B ≤ M)
    (he : |discrepancy x w S U 0| ≤ B) :
    2*r*M ≤ U.card := by
  have hl : (S.card:ℝ)*(1/2) ≤ ∑ p ∈ S, w p := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=S) (fun p hp => (hw p hp).1)
  have hh : ∑ p ∈ U, w p ≤ U.card := by
    simpa using sum_le_sum (s:=U) (fun p hp => (hw p (hu hp)).2)
  simp only [discrepancy,pow_zero,mul_one] at he
  have h₀ : (M:ℝ) ≤ (r:ℝ)*M := by exact_mod_cast (Nat.le_mul_of_pos_left M hr)
  have h₁ : 16*(r:ℝ)*M ≤ S.card := by exact_mod_cast hsize
  suffices 2*(r:ℝ)*M ≤ U.card by exact_mod_cast this
  linarith only [h₀,h₁,hB,hl,hh,(abs_le.mp he).2]

lemma redistribute (hr : 0 < r) (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 0 ≤ B) (hm : 0 < M)
    (hx : unitNodes x S) (hs : sparse x δ M S) (hw : weight w S) (hu : U ⊆ S)
    (hsize : 16*r*M ≤ S.card) (hbound : 4*B*(5/δ)^r ≤ M)
    (he : ∀ j < r, |discrepancy x w S U j| ≤ B) :
    ∃ a : ℕ → ℝ, supported U a ∧ (∀ p, 0 ≤ a p ∧ a p ≤ 5/2) ∧
      ∀ j < r, ∑ p ∈ S, a p*w p*x p^j = ∑ p ∈ S,w p*x p^j := by
  have hl := one_le_pow₀ (show 1≤5/δ by rw [le_div_iff₀ hd];linarith) (n:=r)
  have hc : B ≤ M := by
    linarith only [le_mul_of_one_le_right hb hl,hbound,hb]
  obtain ⟨b,hb',hb₁,hb₂⟩ := scale_spread hd hd' hb hm (fun p hp => hx _ (hu hp))
    (sparse_small hs hu) (enough hr hw hu hsize hc (he _ hr)) he hbound
  let a := fun i => if i ∈ U then 2 + b i / w i else 0
  refine ⟨a,fun i hi => ite_eq_right hi,?_,?_⟩
  · intro i
    by_cases hi : i ∈ U
    · have hw₁ := (hw i (hu hi)).1
      have wp : 0 < w i := by linarith
      have hv : |b i/w i| ≤ 1/2 := by
        rw [abs_div,abs_of_pos wp,div_le_iff₀ wp];linarith only [hw₁,hb₁ i]
      dsimp only [a]
      rw [ite_eq_left hi]
      constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2]
    norm_num [a,hi]
  intro j hj
  have hh := hb₂ j hj
  unfold discrepancy at hh
  calc
    _ = ∑ p ∈ U, a p*w p*x p^j := by
      symm
      apply sum_subset hu
      intro p hp hpu
      simp [a,hpu]
    _ = ∑ p ∈ U, (2*(w p*x p^j) + b p*x p^j) := by
      apply sum_congr rfl
      intro p hp
      have hw₁ := (hw p (hu hp)).1
      have wp : w p ≠ 0 := by linarith
      dsimp only [a]
      rw [ite_eq_left hp,add_mul,div_mul_cancel₀ _ wp]
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,hh];ring

lemma sign_select {ι : Type} [Fintype ι] (v : ℕ → ι → ℝ)
    (hv : ∀ p j, |v p j| ≤ 2) (S : Finset ℕ) :
    ∃ t : ℕ → ℝ, (∀ p, t p = 1 ∨ t p = -1) ∧
      (∑ j, (∑ p ∈ S, t p*v p j)^2) ≤ S.card * (Fintype.card ι:ℝ) * 4 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => Or.inl rfl,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨t,ht,hb⟩ := ih
    let y (a : ℝ) (i : ℕ) := if i = p then a else t i
    let u (j : ι) := ∑ i ∈ S, t i * v i j
    let L (a : ℝ) := ∑ j, (∑ i ∈ insert p S, y a i*v i j)^2
    let B := ((insert p S).card:ℝ)*Fintype.card ι*4
    have he (a : ℝ) (j : ι) : ∑ i ∈ insert p S, y a i*v i j = a*v p j + u j := by
      rw [sum_insert hp,show y a p=a by simp [y]]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [show y a i=t i by exact ite_eq_right (by rintro rfl;contradiction)]
    have hu : L 1+L (-1) ≤ 2*B := by
      have ht : L 1+L (-1) = ∑ j, (2*(u j)^2+2*(v p j)^2) := by
        dsimp only [L]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [he,he]
        ring
      have h₁ : ∑ j, (v p j)^2 ≤ (Fintype.card ι:ℝ)*4 := by
        calc
          _ ≤ ∑ _j : ι, (4:ℝ) := by
            apply sum_le_sum
            intro j _
            have hh := pow_le_pow_left₀ (abs_nonneg _) (hv p j) 2
            rw [sq_abs] at hh
            norm_num at hh
            exact hh
          _ = _ := by simp
      rw [ht,sum_add_distrib,← mul_sum,← mul_sum]
      dsimp only [B,u]
      rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
      linarith only [hb,h₁]
    have hl : L 1 ≤ B ∨ L (-1) ≤ B := by by_contra! hh;linarith only [hu,hh.1,hh.2]
    have hc (a : ℝ) (h : a=1 ∨ a = -1) (i : ℕ) : y a i = 1 ∨ y a i = -1 := by
      dsimp only [y]
      split
      · exact h
      · exact ht i
    rcases hl with h|h
    · exact ⟨y 1,hc 1 (Or.inl rfl),h⟩
    exact ⟨y (-1),hc (-1) (Or.inr rfl),h⟩

def orient (t : ℕ → ℝ) (m p : ℕ) : ℝ :=
  if p < m then t p else if p=m then -1 else -t (2*m-p)

lemma sign_values {t : ℕ → ℝ} (ht : ∀ i,t i = 1 ∨ t i = -1) (m p : ℕ) :
    orient t m p = 1 ∨ orient t m p = -1 := by
  unfold orient
  split_ifs
  · exact ht p
  · exact Or.inr rfl
  rcases ht (2*m-p) with h|h <;> simp [h]

lemma pair_zero {t : ℕ → ℝ} (h : p ≤ 2*m) (hu : orient t m p=1) :
    orient t m (2*m-p) ≠ 1 := by
  unfold orient at hu ⊢
  rcases lt_trichotomy p m with hl|hl|hl
  · rw [ite_eq_left hl] at hu
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.sub_sub_self h,hu]
    norm_num
  · subst p;norm_num at hu
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at hu
  rw [ite_eq_left (by omega)];linarith

lemma split_sign (t f : ℕ → ℝ) (m : ℕ) :
    ∑ p ∈ range (2*m+1), orient t m p*f p =
    (∑ p ∈ range m,t p*(f p - f (2*m-p))) - f m := by
  rw [show 2*m+1=m+(m+1) by omega,sum_range_add,sum_range_succ']
  have hl : (∑ p ∈ range m, orient t m p*f p) = ∑ p ∈ range m,t p*f p := by
    apply sum_congr rfl
    intro p hp;rw [orient,ite_eq_left (mem_range.mp hp)]
  have hr : (∑ p ∈ range m,orient t m (m+(p+1))*f (m+(p+1))) =
      ∑ p ∈ range m,-(t p*f (2*m-p)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro p hp
    rw [mem_range] at hp
    rw [show m+(m-1-p+1)=2*m-p by omega,orient,ite_eq_right (by omega),
      ite_eq_right (by omega),Nat.sub_sub_self (by omega),neg_mul]
  rw [hl,hr,Nat.add_zero,show orient t m m = -1 by simp [orient], sum_neg_distrib]
  simp only [mul_sub,sum_sub_distrib]
  ring

def residue (P : Finset ℕ) (a : Fin 30) := P.filter fun p => p % 30 = a.val
def noise (n r : ℕ) := Real.sqrt (120*r*n:ℝ) + 1

lemma thin {m : ℕ} (hp : P ⊆ range (2*m+1)) (hx : unitNodes x P)
    (hw : weight w P) (r : ℕ) :
    ∃ U ⊆ P, (∀ p ∈ U, 2*m-p ∉ U) ∧
    ∀ a : Fin 30, ∀ i < r, |discrepancy x w (residue P a) (residue U a) i| ≤ noise (2*m) r := by
  let f (p : ℕ) (j : Fin 30 × Fin r) :=
    if p ∈ residue P j.1 then w p * x p ^ j.2.val else 0
  have hb (p : ℕ) (j : Fin 30 × Fin r) : |f p j| ≤ 1 := by
    dsimp only [f]
    split
    next h =>
      have hi := (mem_filter.mp h).1
      have ht : 0 ≤ w p := (by norm_num : (0:ℝ) ≤ 1/2).trans (hw p hi).1
      rw [abs_mul,abs_pow,abs_of_nonneg ht]
      exact (mul_le_of_le_one_left (by positivity) (hw p hi).2).trans (pow_le_one₀ (abs_nonneg _) (hx p hi))
    norm_num
  let v (p : ℕ) (j : Fin 30 × Fin r) := f p j - f (2*m-p) j
  have hv (p : ℕ) (j : Fin 30 × Fin r) : |v p j| ≤ 2 := by
    apply le_trans (abs_sub _ _)
    linarith only [hb p j,hb (2*m-p) j]
  obtain ⟨t,ht,hE⟩ := sign_select v hv (range m)
  let U := P.filter (fun p => orient t m p = 1)
  have hU : U ⊆ P := filter_subset .. 
  refine ⟨U,hU,?_,?_⟩
  · intro p h h'
    exact pair_zero (Nat.le_of_lt_succ (mem_range.mp (hp (hU h)))) (mem_filter.mp h).2
      (mem_filter.mp h').2
  intro a i hi
  let j : Fin 30 × Fin r := (a,⟨i,hi⟩)
  let y := ∑ p ∈ range m, t p*v p j
  have hY : y^2 ≤ 120*r*((2*m:ℕ):ℝ) := by
    have h₀ : y^2 ≤ ∑ j, (∑ p ∈ range m,t p*v p j)^2 :=
      single_le_sum (f:=fun w => (∑ p ∈ range m, t p*v p w)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    apply h₀.trans
    apply hE.trans
    rw [card_range,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg (α:=ℝ) m)]
  have hR : |y| ≤ Real.sqrt (120*r*((2*m:ℕ):ℝ)) := Real.le_sqrt_of_sq_le
    (by rw [sq_abs];exact hY)
  have hdis : discrepancy x w (residue P a) (residue U a) i =
      -(∑ p ∈ range (2*m+1), orient t m p*f p j) := by
    have hr : residue U a ⊆ residue P a := filter_subset_filter _ hU
    have hr' : residue U a = (residue P a).filter fun p => orient t m p = 1 := by
      ext p
      simp only [residue,U,mem_filter];tauto
    have ht' : residue P a ⊆ range (2*m+1) := (filter_subset ..).trans hp
    have hs : ∑ p ∈ range (2*m+1), orient t m p*f p j =
        ∑ p ∈ residue P a, orient t m p*f p j := by
      symm
      apply sum_subset ht'
      intro p _ hh
      simp [f,j,hh]
    rw [hs,discrepancy,hr',sum_filter, mul_sum,← sum_sub_distrib,← sum_neg_distrib]
    apply sum_congr rfl
    intro p h
    have hf : f p j = w p*x p^i := by simp [f,j,h]
    rw [hf]
    rcases sign_values ht m p with h₁|h₁
    · rw [ite_eq_left h₁,h₁];ring
    rw [ite_eq_right (by rw [h₁];norm_num),h₁];ring
  rw [hdis,abs_neg,split_sign t (fun p => f p j)]
  exact (abs_sub y (f m j)).trans (add_le_add hR (hb m j))

def matched (x w : ℕ → ℝ) (n r : ℕ) (P : Finset ℕ) (c : ℝ) :=
  ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ c) ∧ supported P h ∧
    (∀ p ∈ P,h p*h (n-p)=0) ∧
    ∀ a : Fin 30, ∀ i < r,
      (∑ p ∈ residue P a,h p*w p*x p^i) = ∑ p ∈ residue P a,w p*x p^i

lemma exact_match (hen : Even n) (hp : P ⊆ range (n+1)) (hx : unitNodes x P)
    (hw : weight w P) (hr : 0 < r) (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 0 < M)
    (hs : sparse x δ M P)
    (hsize : ∀ a : Fin 30, (residue P a).Nonempty → 16*r*M ≤ (residue P a).card)
    (hh : 4*noise n r*(5/δ)^r ≤ M) :
    matched x w n r P (5/2) := by
  obtain ⟨m,hm'⟩ := hen
  rw [← two_mul] at hm'
  subst n
  obtain ⟨U,hU,hu,ha⟩ := thin hp hx hw r
  have hchoose (a : Fin 30) :
      ∃ z : ℕ → ℝ, supported (residue U a) z ∧ (∀ p, 0 ≤ z p ∧ z p ≤ 5/2) ∧
        ∀ i < r, ∑ p ∈ residue P a,z p*w p*x p^i = ∑ p ∈ residue P a,w p*x p^i := by
    by_cases h : (residue P a).Nonempty
    · exact redistribute hr hd hd' (by unfold noise;positivity) hm
        (fun i hi => hx i (mem_filter.mp hi).1)
        (sparse_small hs (filter_subset ..)) (fun i hi => hw i (mem_filter.mp hi).1)
        (filter_subset_filter _ hU) (hsize a h) hh (ha a)
    refine ⟨fun _ => 0,fun _ _ => rfl,fun _ => by norm_num,?_⟩
    intro i hi
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
  choose z hz using hchoose
  let a (p : ℕ) : Fin 30 := ⟨p % 30,Nat.mod_lt _ (by decide)⟩
  let y (p : ℕ) := z (a p) p
  have hsub : supported U y := fun p hp =>
    (hz (a p)).1 p (fun h => hp (mem_filter.mp h).1)
  refine ⟨y,fun p => (hz (a p)).2.1 p,fun p hp => hsub p (fun h => hp (hU h)),?_,?_⟩
  · intro p _
    by_cases h : p ∈ U
    · rw [hsub _ (hu _ h),mul_zero]
    rw [hsub _ h,zero_mul]
  intro v i hi
  rw [← (hz v).2.2 i hi]
  apply sum_congr rfl
  intro p hp
  have hv : a p=v := Fin.ext (mem_filter.mp hp).2
  dsimp only [y]
  rw [hv]

def central (n : ℕ) := (Icc ((n+2)/3) (2*n/3)).filter Nat.Prime
def normalized (n p : ℕ) := Real.log p / Real.log n

lemma central_info (hn : 1000000000000 ≤ n) (hp : p ∈ central n) :
    30 < p ∧ p ≤ n ∧ Nat.Coprime (p % 30) 30 ∧
    1/2 ≤ normalized n p ∧ normalized n p ≤ 1 := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  rw [mem_Icc] at hi
  have hc : p.Coprime 30 := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0<30) h;omega)
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec,Nat.gcd_comm]
    exact hc
  · have hs : (n:ℝ) ≤ (p:ℝ)^2 := by
      have hh : n≤3*p := by omega
      have h3 : 3≤p := by omega
      exact_mod_cast (show n≤p^2 by nlinarith)
    have ht : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_le_log (lt_trans zero_lt_one ht) hs
    rw [Real.log_pow] at hl
    unfold normalized
    rw [le_div_iff₀ (Real.log_pos ht)]
    norm_num at hl;linarith
  · have ht : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
    unfold normalized
    exact (div_le_one (Real.log_pos ht)).mpr
      (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (by omega)))

def delta (n : ℕ) : ℤ := ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
def node (p : ℕ) := (delta p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))

-- Exact statement of the desk's Deligne input.
def Deligne : Prop :=
  let tau (n : ℕ) : ℤ :=
    (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
  ∀ (p : ℕ), Nat.Prime p → (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11

lemma node_le (h : Deligne) (hp : p.Prime) : |node p| ≤ 1 := by
  have ht : (delta p)^2 ≤ 4*(p:ℤ)^11 := by
    unfold Deligne at h
    have hh := h p hp
    have hl := hp.pos
    unfold delta
    rw [← Nat.sub_add_cancel hl] at hh ⊢
    rw [Polynomial.coeff_X_mul] 
    dsimp only at hh
    rw [Nat.add_sub_cancel] at hh
    exact hh
  have hu : (delta p:ℝ)^2 ≤ 4*(p:ℝ)^11 := by exact_mod_cast ht
  have hr : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hl := hp.pos
  rw [node,abs_div,abs_of_pos (by positivity : 0 < 2*(p:ℝ)^(11/2:ℝ)),
    div_le_one (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,hr]
  linarith

def AP (q a b : ℕ) : ℝ := ∑ i ∈ range (b+1),
    if i % q = a % q then ArithmeticFunction.vonMangoldt i else 0

-- The unmodified BMOR small-moduli estimate at real arguments.
def SmallAP : Prop :=
  let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (_hq3 : 3 ≤ q) (_hq105 : q ≤ 105) (_ha : a.Coprime q)
    (_hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x

lemma ap30 (H : SmallAP) (ha : m.Coprime 30) (hn : 2000000000 ≤ n) :
    |AP 30 m n - (n:ℝ)/8| ≤ (n:ℝ)/1000 := by
  have h := H 30 m n (by decide) (by decide) ha (by exact_mod_cast hn)
  have hr : (3:ℝ) ≤ n := by exact_mod_cast (show 3≤n by omega)
  have hl := (Real.log_le_log (by norm_num) hr)
  have hl' : 1 ≤ Real.log n := by linarith only [hl,Real.log_three_gt_d9]
  dsimp only at h
  rw [show Nat.totient 30=8 by decide +kernel,Nat.cast_ofNat,Nat.floor_natCast] at h
  refine h.trans ?_
  apply (div_le_iff₀ (by linarith : 0 < Real.log n)).mpr
  linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]

def low (n : ℕ) := (n-1)/3
def high (n : ℕ) := 2*n/3

lemma theta_cost (a : Fin 30) (hn : 1000000000000 ≤ n) :
    AP 30 a.val (high n) - AP 30 a.val (low n) ≤
      (residue (central n) a).card * Real.log n + 2*Real.sqrt n := by
  let S := Ico (low n+1) (high n+1)
  let f (p : ℕ) := if p % 30 = a.val then ArithmeticFunction.vonMangoldt p else 0
  let g (p : ℕ) := if p.Prime ∧ p % 30 = a.val then Real.log p else 0
  have he : AP 30 a.val (high n) - AP 30 a.val (low n) = ∑ p ∈ S,f p := by
    unfold S f AP
    rw [sum_Ico_eq_sub _ (by unfold low high;omega),Nat.mod_eq_of_lt a.isLt]
  have hs : S ⊆ range (n+1) := by
    intro p hp
    have := (mem_Ico.mp hp).2
    unfold high at this
    rw [mem_range];omega
  have hm : (∑ p ∈ S, g p) ≤ (residue (central n) a).card * Real.log n := by
    have heq : S.filter (fun p => p.Prime ∧ p % 30 = a.val) = residue (central n) a := by
      ext p
      simp only [S,low,high,residue,central,mem_filter,mem_Ico,mem_Icc]
      constructor
      · rintro ⟨h,hp,ha⟩; exact ⟨⟨⟨by omega,by omega⟩,hp⟩,ha⟩
      · rintro ⟨⟨h,hp⟩,ha⟩; exact ⟨⟨by omega,by omega⟩,hp,ha⟩
    unfold g
    rw [← sum_filter,heq,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have hi := central_info hn (mem_filter.mp hp).1
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hi.2.1)
  have hal (p : ℕ) : 0 ≤ G018Sharp.defect p :=
    sub_nonneg.mpr (G018Sharp.wt_mem _).2
  have hdef : (∑ p ∈ S, G018Sharp.defect p) ≤ 2*Real.sqrt n := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hal _)).trans ?_
    rw [G018Sharp.defect_sum]
    exact (G018Sharp.psi_sub_theta (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [G018Sharp.best_ub]) (Real.sqrt_nonneg n))
  rw [he]
  refine le_trans ?_ (add_le_add hm hdef)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases hp : p % 30 = a.val
  · by_cases hq : p.Prime <;> simp [g,f,hp,hq,G018Sharp.defect,G018Sharp.wt]
  simp only [f,g,ite_eq_right hp,hp,and_false,ite_false,zero_add]
  exact hal _

lemma cardinal (H : SmallAP) (a : Fin 30) (hn : 1000000000000 ≤ n)
    (hnon : (residue (central n) a).Nonempty) :
    (n:ℝ) ≤ 100 * (residue (central n) a).card * Real.log n := by
  obtain ⟨p,hp⟩ := hnon
  obtain ⟨hc,he⟩ := mem_filter.mp hp
  have hcop : a.val.Coprime 30 := by rw [← he];exact (central_info hn hc).2.2.1
  have hl := (abs_le.mp (ap30 H hcop (show 2000000000≤low n by unfold low;omega))).2
  have hu := (abs_le.mp (ap30 H hcop (show 2000000000≤high n by unfold high;omega))).1
  have hv : 3*(low n:ℝ) ≤ n := by exact_mod_cast (show 3*low n ≤ n by unfold low;omega)
  have hw : 2*(n:ℝ) ≤ 3*high n+3 := by exact_mod_cast (show 2*n ≤ 3*high n+3 by unfold high;omega)
  have hx : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt n ≤ (n:ℝ)/1000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]
  linarith only [theta_cost a hn,hs,hv,hw,hx,hl,hu]

def height (n : ℕ) := ⌊Real.log n ^ (1/8:ℝ)⌋₊
def sep (t : ℕ) := 1/(t:ℝ)^4
def rank (t : ℕ) := 2*t^2+1
def cap (n t : ℕ) := n/t^11

lemma height_bounds (n : ℕ) :
    (height n:ℝ)^8 ≤ Real.log n ∧ Real.log n < ((height n:ℝ)+1)^8 := by
  have hh := Real.log_natCast_nonneg n
  have he : (Real.log n^(1/8:ℝ))^8 = Real.log n := by
    rw [← Real.rpow_mul_natCast hh];norm_num
  have hp : 0 ≤ Real.log n^(1/8:ℝ) := Real.rpow_nonneg hh _
  have hl : (height n:ℝ) ≤ Real.log n^(1/8:ℝ) := Nat.floor_le hp
  have hu : Real.log n^(1/8:ℝ) < (height n:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨(pow_le_pow_left₀ (by positivity) hl 8).trans_eq he,
    he.symm.trans_lt (pow_lt_pow_left₀ hu hp (by decide))⟩

lemma height_top : Tendsto height atTop atTop := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp h
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [u.eventually_ge_atTop (k:ℝ)] with n hn using Nat.le_floor hn

variable {t : ℕ}

lemma rank_le (ht : 2000000 ≤ t) : rank t ≤ 3*t^2 := by
  unfold rank
  nlinarith

lemma rank_real (ht : 2000000 ≤ t) : (rank t:ℝ) ≤ 3*(t:ℝ)^2 := by
  exact_mod_cast rank_le ht

lemma cap_fits (ht : 2000000 ≤ t) (hu : Real.log n < ((t:ℝ)+1)^8)
    (hn : 1 < n) (hc : (n:ℝ) ≤ 100*(r:ℝ)*Real.log n) :
    16*rank t*cap n t ≤ r := by
  have hp : (2000000:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (1:ℝ) ≤ t := by linarith
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have hs : Real.log n ≤ 256*(t:ℝ)^8 := by
    apply hu.le.trans
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)+1)
      (show (t:ℝ)+1 ≤ 2*(t:ℝ) by linarith) 8
    rw [mul_pow] at hh
    norm_num at hh;exact hh
  have hm : (cap n t:ℝ)*(t:ℝ)^11 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (t^11)
  have hq := mul_le_mul (rank_real ht) hs hl.le (by positivity)
  have hx := mul_le_mul_of_nonneg_right hp (show 0 ≤ (t:ℝ)^10 by positivity)
  have hw : 1600*(rank t:ℝ)*Real.log n ≤ (t:ℝ)^11 := by
    linarith only [hq,hx,show 0 ≤ (t:ℝ)^10 by positivity]
  suffices 16*(rank t:ℝ)*cap n t ≤ r by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) (cap n t)),hm,hc]

lemma logroom (ht : 2000000 ≤ t) (hn : 1 < n) (hl : (t:ℝ)^8 ≤ Real.log n) :
    (t:ℝ)^(16*t^2) ≤ Real.sqrt n := by
  have hp : (2000000:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (1:ℝ) ≤ t := by linarith
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hv := Real.log_le_sub_one_of_pos (show (0:ℝ) < t by linarith)
  have hw : 32*(t:ℝ)^3 ≤ (t:ℝ)^8 := by
    have hs := pow_le_pow_right₀ ht' (by decide : 4≤8)
    have hx := mul_le_mul_of_nonneg_right hp (show 0 ≤ (t:ℝ)^3 by positivity)
    linarith only [hs,hx,show 0 ≤ (t:ℝ)^3 by positivity]
  apply Real.le_sqrt_of_sq_le
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (t:ℝ)),hw,hl,sq_nonneg (t:ℝ)]

lemma noise_le (ht : 2000000 ≤ t) (hn : 1<n) :
    noise n (rank t) ≤ 21*t*Real.sqrt n := by
  have ht₀ : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr := Real.one_le_sqrt.mpr hn'
  have hv : Real.sqrt (120*rank t*n:ℝ) ≤ 20*t*Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (rank_real ht) (Nat.cast_nonneg n),
      mul_nonneg (sq_nonneg (t:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)]
  unfold noise
  linarith only [hv,one_le_mul_of_one_le_of_one_le ht₀ hr]

lemma exponential_room (ht : 2000000 ≤ t) (hn : 1 < n) (hl : (t:ℝ)^8 ≤ Real.log n) :
    2*(t:ℝ)^11 * (4*noise n (rank t)*(5/sep t)^rank t) ≤ n := by
  have hp : (2000000:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (1:ℝ) ≤ t := by linarith
  have hv : 5/sep t ≤ (t:ℝ)^5 := by
    rw [sep,div_div_eq_mul_div,div_one,pow_succ' (t:ℝ) 4]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
  have ht₀ : 0 < sep t := by unfold sep;positivity
  have hv' : (5/sep t)^rank t ≤ (t:ℝ)^(15*t^2) := by
    refine (pow_le_pow_left₀ (by positivity) hv (rank t)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht' (by have := rank_le ht;omega)
  have hu : 168*(t:ℝ)^12*(t:ℝ)^(15*t^2) ≤ (t:ℝ)^(16*t^2) := by
    calc
      _ ≤ (t:ℝ)*(t:ℝ)^12*(t:ℝ)^(15*t^2) := by
        gcongr
        linarith
      _ = (t:ℝ)^(13+15*t^2) := by rw [pow_add,show (13:ℕ)=12+1 by decide,pow_succ];ring
      _ ≤ _ := pow_le_pow_right₀ ht' (by nlinarith only [ht])
  have hb := noise_le ht hn
  calc
    _ ≤ 2*(t:ℝ)^11 * (4*(21*t*Real.sqrt n)*((t:ℝ)^(15*t^2))) := by
      have hh : 0 ≤ noise n (rank t) := by unfold noise;positivity
      gcongr
    _ = (168*(t:ℝ)^12*(t:ℝ)^(15*t^2))*Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (hu.trans (logroom ht hn hl)) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma budget_ready (ht : 2000000 ≤ t) (hn : 1<n) (hl : (t:ℝ)^8 ≤ Real.log n) :
    0 < sep t ∧ sep t ≤ 1 ∧ 0 < cap n t ∧
      4*noise n (rank t)*(5/sep t)^rank t ≤ cap n t := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hs : 0 < sep t := by unfold sep;positivity
  have ht' : sep t ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp) |>.trans (by norm_num)
  have h₀ : 1 ≤ noise n (rank t) := by unfold noise;linarith only [Real.sqrt_nonneg (120*rank t*n:ℝ)]
  have ha : 1 ≤ (5/sep t)^rank t := one_le_pow₀ ((le_div_iff₀ hs).mpr (by linarith))
  let W := 4*noise n (rank t)*(5/sep t)^rank t
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by linarith) ha
  have hb : (n:ℝ) < ((cap n t:ℝ)+1)*(t:ℝ)^11 := by
    have hv := Nat.lt_mul_div_succ n (show 0<t^11 by positivity)
    rw [mul_comm] at hv
    exact_mod_cast hv
  have he : W ≤ cap n t := by
    have hv : (0:ℝ) < (t:ℝ)^11 := by positivity
    have hh : 2*(t:ℝ)^11*W ≤ n := exponential_room ht hn hl
    apply le_of_mul_le_mul_right _ hv
    linarith only [hb,hh,mul_le_mul_of_nonneg_right hw hv.le]
  exact ⟨hs,ht',Nat.cast_pos.mp (show (0:ℝ)<cap n t by linarith),he⟩

def crowd (n : ℕ) :=
  ∀ z : ℝ,
    ((range (n+1)).filter fun p => p.Prime ∧ |node p-z| < sep (height n)).card *
      (height n)^11 ≤ n

theorem correct (H : SmallAP) (hd : Deligne)
    (hn : 1000000000000 ≤ n) (he : Even n) (ht : 2000000 ≤ height n) (hc : crowd n) :
    matched node (fun p => Real.log p) n (rank (height n)) (central n) (5/2) := by
  have h₁ : central n ⊆ range (n+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (central_info hn hp).2.1)
  have h₂ : unitNodes node (central n) := fun p hp => node_le hd (mem_filter.mp hp).2
  have h₃ : weight (normalized n) (central n) := fun p hp => (central_info hn hp).2.2.2
  obtain ⟨hs,hs',hm,hb⟩ := budget_ready ht (by omega : 1<n) (height_bounds n).1
  have hr : 0 < rank (height n) := by unfold rank;omega
  have hsp : sparse node (sep (height n)) (cap n (height n)) (central n) := by
    intro p _
    apply (Nat.le_div_iff_mul_le (show 0<(height n)^11 by positivity)).mpr
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (hc (node p))
    intro q hq
    obtain ⟨hu,hv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h₁ hu,(mem_filter.mp hu).2,hv⟩
  have hsz : ∀ a : Fin 30, (residue (central n) a).Nonempty →
      16*rank (height n)*cap n (height n) ≤ (residue (central n) a).card :=
    fun a ha => cap_fits ht (height_bounds n).2 (by omega) (cardinal H a hn ha)
  obtain ⟨y,hy,hu,hp,hy'⟩ := exact_match he h₁ h₂ h₃ hr hs hs' hm hsp hsz hb
  refine ⟨y,hy,hu,hp,?_⟩
  intro a j hj
  have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
  apply (div_left_inj₀ hl.ne').mp
  rw [Finset.sum_div,Finset.sum_div]
  simpa only [normalized,div_mul_eq_mul_div,← mul_div_assoc] using hy' a j hj

theorem sparse_global (H : SmallAP) (hd : Deligne)
    (hc : ∀ᶠ n : ℕ in atTop, crowd n) :
    ∀ᶠ n : ℕ in atTop, Even n →
      matched node (fun p => Real.log p) n (rank (height n)) (central n) (5/2) := by
  filter_upwards [eventually_ge_atTop 1000000000000,height_top.eventually_ge_atTop 2000000,hc]
    with n hn ht hh he using correct H hd hn he ht hh

end
end G018Shadow

theorem G018Shadow.shadow_of_global (H : G018Shadow.SmallAP) (hd : G018Shadow.Deligne)
    (hc : ∀ᶠ n : ℕ in Filter.atTop, G018Shadow.crowd n) :
    (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (G018Shadow.sparse_global H hd hc)
  refine ⟨N,?_⟩
  intro n hn he P d
  obtain ⟨h,hb,ho,hp,hm⟩ := hN n hn he
  refine ⟨h,fun p => ⟨(hb p).1,(hb p).2.trans (by norm_num)⟩,ho,hp,?_⟩
  intro a k hk
  have hu : k ≤ 2*G018Shadow.height n := hk
  have hv : k < G018Shadow.rank (G018Shadow.height n) := by
    unfold G018Shadow.rank
    have hh : G018Shadow.height n ≤ G018Shadow.height n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  exact hm a k hv
#print axioms G018Shadow.interpolate
#print axioms G018Shadow.spread
#print axioms G018Shadow.redistribute
#print axioms G018Shadow.sign_select
#print axioms G018Shadow.thin
#print axioms G018Shadow.exact_match
#print axioms G018Shadow.node_le
#print axioms G018Shadow.cardinal
#print axioms G018Shadow.logroom
#print axioms G018Shadow.exponential_room
#print axioms G018Shadow.budget_ready
#print axioms G018Shadow.correct
#print axioms G018Shadow.sparse_global
#print axioms G018Shadow.shadow_of_global
