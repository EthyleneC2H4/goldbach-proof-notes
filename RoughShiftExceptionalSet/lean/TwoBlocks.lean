import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
A direct deterministic reduction of the rough-shift cost problem to a single
length of local intervals. The two end blocks use every integer in their
ranges. The representation identity in energy_le is adapted from the
accepted RoughShiftCertificate.Energy (Apache 2.0, Goldbach desk).
OpenAI GPT-6 and Codex.
-/
open Finset
namespace G018Shift
noncomputable section

def overlap (B : Finset ℕ) (a b : ℕ) :=
  (((B ×ˢ B).filter (fun uv => uv.1+a = uv.2+b)).card : ℝ)

def price (B A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, overlap B a b

def hit (B : Finset ℕ) (a j : ℕ) :=
  ∑ u ∈ B, if u+a=j then (1:ℝ) else 0

theorem energy_le {N K : ℕ} {B A : Finset ℕ}
    (hb : ∀ u ∈ B, u < N) (ha : ∀ a ∈ A, a < K) :
    price B A ≤  ∑ j ∈ range (N+K), (∑ a ∈ A, hit B a j)^2 := by
  let S := range (N+K)
  have mem (a : ℕ) (ha' : a ∈ A) (u : ℕ) (hu : u ∈ B) : u+a ∈ S :=
    mem_range.mpr (Nat.add_lt_add (hb _ hu) (ha _ ha'))
  have dot (a : ℕ) (ha' : a ∈ A) (b : ℕ) :
      ∑ j ∈ S, hit B a j * hit B b j = overlap B a b := by
    unfold hit overlap
    rw [card_filter,sum_product]
    push_cast
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single_of_mem (u+a) (mem a ha' u hu)]
    · simp [eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a h
  rw [sum_comm]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset a A)
    (fun b _ _ => Nat.cast_nonneg _))
  exact le_of_eq (sum_congr rfl fun b _ => (dot a h b).symm)

def Window (B : Finset ℕ) (m : ℕ) (U : ℝ) : Prop :=
  ∀ i : ℕ, ((B.filter (fun u => i ≤ u ∧ u < i+m)).card : ℝ) ≤ U

def band (N m d : ℕ) := Ico d (N+d+m)

lemma local_hit {B : Finset ℕ} {N m : ℕ} {U : ℝ}
    (hB : ∀ u ∈ B, u < N) (hw : Window B m U) (d j : ℕ) :
    (∑ a ∈ Ico d (d+m),hit B a j) ≤ if j ∈ band N m d then U else 0 := by
  unfold hit
  rw [sum_comm]
  split
  · let b := j+1-(d+m)
    apply le_trans _ (hw b)
    rw [card_filter]
    push_cast
    apply sum_le_sum
    intro u _
    by_cases h : ∃ a ∈ Ico d (d+m), u+a=j
    · obtain ⟨a,ha,rfl⟩ := h
      rw [mem_Ico] at ha
      have hmem : b ≤ u ∧ u < b+m := by unfold b;omega
      simp [hmem.1,hmem.2,ha.1,ha.2]
    · have he : (∑ a ∈ Ico d (d+m), if u+a=j then (1:ℝ) else 0) = 0 :=
        sum_eq_zero (fun a ha => ite_eq_right (fun e => h ⟨a,ha,e⟩))
      rw [he]
      split <;> norm_num
  · rename_i hj
    exact le_of_eq (sum_eq_zero (fun u hu => sum_eq_zero (fun a ha => ite_eq_right (fun e => by
      apply hj
      rw [mem_Ico] at ha
      rw [band,mem_Ico]
      have ht := hB _ hu
      omega))))

def ends (m d : ℕ) := Ico 0 m ∪ Ico d (d+m)
lemma ends_disjoint {m d : ℕ} (hd : m ≤ d) : Disjoint (Ico 0 m) (Ico d (d+m)) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  rw [mem_Ico] at hu hv
  omega

lemma ends_card {m d : ℕ} (hd : m ≤ d) : (ends m d).card = 2*m := by
  rw [ends,card_union_of_disjoint (ends_disjoint hd),Nat.card_Ico,Nat.card_Ico]
  omega

lemma length_square {S A B : Finset ℕ} (hA : A ⊆ S) (hB : B ⊆ S) (U : ℝ) :
    ∑ j ∈ S, ((if j ∈ A then U else 0) + (if j ∈ B then U else 0))^2 =
    ((A.card:ℝ) + B.card + 2*(A ∩ B).card)*U^2 := by
  have e (j : ℕ) :
      ((if j ∈ A then U else 0) + (if j ∈ B then U else 0))^2 =
      (if j ∈ A then U^2 else 0)+(if j ∈ B then U^2 else 0)+
        (if j ∈ A ∩ B then 2*U^2 else 0) := by
    by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [a,b]
    ring
  have h (X : Finset ℕ) (hx : X ⊆ S) (c : ℝ) :
      ∑ j ∈ S, (if j ∈ X then c else 0) = X.card * c := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hx,sum_const,nsmul_eq_mul]
  simp_rw [e,sum_add_distrib]
  rw [h A hA,h B hB,h (A ∩ B) (inter_subset_left.trans hA)]
  ring

theorem end_energy {B : Finset ℕ} {N m d : ℕ} {U : ℝ}
    (hB : ∀ u ∈ B, u < N) (hw : Window B m U) (hm : m ≤ d) (hd : d ≤ N) :
    price B (ends m d) ≤ (4*(N:ℝ)+4*m-2*d)*U^2 := by
  have ha : ∀ a ∈ ends m d, a < d+m := by
    intro a h
    simp only [ends,mem_union,mem_Ico] at h
    omega
  have a : band N m 0 ⊆ range (N+(d+m)) := by
    intro i hi
    simp only [band,mem_Ico] at hi
    rw [mem_range];omega
  have b : band N m d ⊆ range (N+(d+m)) := by
    intro i hi
    simp only [band,mem_Ico] at hi
    rw [mem_range];omega
  have he : band N m 0 ∩ band N m d = Ico d (N+m) := by
    ext i; simp only [band,mem_inter,mem_Ico];omega
  apply (energy_le hB ha).trans
  apply le_trans _ (le_of_eq (length_square a b U) |>.trans (show _ ≤ _ from ?_))
  · apply sum_le_sum
    intro j _
    refine pow_le_pow_left₀ (sum_nonneg fun i _ => sum_nonneg fun u _ => by split <;> norm_num) ?_ 2
    rw [ends,sum_union (ends_disjoint hm)]
    simpa only [zero_add] using add_le_add (local_hit hB hw 0 j) (local_hit hB hw d j)
  · rw [he]
    simp only [band,Nat.card_Ico,Nat.sub_zero]
    rw [Nat.cast_sub (by omega : d ≤ N+m),Nat.cast_sub (by omega : d ≤ N+d+m)]
    push_cast
    exact le_of_eq (by ring)

def Admissible (N : ℕ) (B : Finset ℕ) (Y D : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 100*a ≤ N) ∧
    10*(N:ℝ) ≤ (A.card:ℝ)*Y ∧ (N:ℝ)*price B A ≤ D*((A.card:ℝ)*Y)^2

lemma average_bound {N m c D Y : ℝ} (hN : 0 < N) (hm : N ≤ 100010*m)
    (hD : (995016/1000000:ℝ)*c^2 ≤ D) :
    N*((4*N+4*m-2*(999*m))*(c*m*Y/N)^2) ≤ D*((2*m)*Y)^2 := by
  have ht : 4*N+4*m-2*(999*m) ≤ 4*(995016/1000000)*N := by linarith
  calc
    _ ≤ N*(4*(995016/1000000)*N*(c*m*Y/N)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) hN.le
    _ = 995016/1000000*c^2 * ((2*m)*Y)^2 := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (sq_nonneg _)

theorem end_blocks {B : Finset ℕ} {N : ℕ} {D c Y : ℝ}
    (hn : 1000000000 ≤ N) (hB : ∀ u ∈ B, u < N) (hy : 600000 ≤ Y)
    (hw : Window B (N/100000) (c*(N/100000:ℕ)*Y/N))
    (hD : 995016/1000000*c^2 ≤ D) : Admissible N B Y D := by
  let m := N/100000
  have he : m ≤ 999*m := by omega
  have hm : (N:ℝ) ≤ 100010*m := by exact_mod_cast (show N ≤ 100010*m by unfold m;omega)
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨ends m (999*m),?_,?_,?_⟩
  · intro a ha
    simp only [ends,mem_union,mem_Ico,m] at ha
    omega
  · rw [ends_card he,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hm,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]
  · have hb := end_energy hB hw he (by unfold m;omega)
    rw [ends_card he,Nat.cast_mul,Nat.cast_ofNat]
    rw [Nat.cast_mul,Nat.cast_ofNat] at hb
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans (average_bound hp hm hD)

theorem exception_criterion {B : Finset ℕ} {N : ℕ} {Y : ℝ}
    (hn : 1000000000 ≤ N) (hB : ∀ u ∈ B, u < N) (hy : 600000 ≤ Y)
    (hw : Window B (N/100000) ((25267/10000:ℝ)*(N/100000:ℕ)*Y/N)) :
    Admissible N B Y (6352452/1000000) :=
  end_blocks hn hB hy hw (by norm_num)

theorem parent_criterion {B : Finset ℕ} {N : ℕ} {Y : ℝ}
    (hn : 1000000000 ≤ N) (hB : ∀ u ∈ B, u < N) (hy : 600000 ≤ Y)
    (hw : Window B (N/100000) ((31701/10000:ℝ)*(N/100000:ℕ)*Y/N)) :
    Admissible N B Y 10 :=
  end_blocks hn hB hy hw (by norm_num)

def eulerFactor (k : ℕ) : ℝ :=
  if 2 < k then 1 - 1/((k:ℝ)-1)^2 else 1

theorem factor_unit (k : ℕ) : 0 ≤ eulerFactor k ∧ eulerFactor k ≤ 1 := by
  rw [eulerFactor]
  split
  · rename_i h
    have hk : (3:ℝ) ≤ k := by exact_mod_cast h
    have h' : 1 ≤ ((k:ℝ)-1)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr h'),
      sub_le_self _ (by positivity)⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma telescope (n : ℕ) :
    ∏ k ∈ range (n+3), eulerFactor k = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [prod_range_succ,eulerFactor]
  | succ n ih =>
    rw [show n+1+3=n+3+1 by omega,prod_range_succ,ih,eulerFactor,ite_eq_left (by omega)]
    push_cast
    rw [show (n:ℝ)+3-1=n+2 by ring]
    field_simp
    ring

lemma reverse_prod {α : Type} {f : α → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    {s t : Finset α} (hs : s ⊆ t) : (∏ i ∈ t,f i) ≤ ∏ i ∈ s,f i := by
  classical
  rw [← prod_sdiff hs]
  have small (w : Finset α) : (∏ i ∈ w, f i) ≤ 1 := by
    induction w using Finset.induction_on with
    | empty => simp
    | @insert a v ha ih =>
      rw [prod_insert ha]
      exact (mul_le_of_le_one_left (prod_nonneg fun i _ => (h i).1) (h a).2).trans ih
  have hl := small (t \ s)
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => (h i).1) hl

theorem half_product : (1:ℝ)/2 ≤ ∏' p : Nat.Primes, eulerFactor p.1 := by
  let P (s : Finset Nat.Primes) := ∏ p ∈ s,eulerFactor p.1
  have hp : Antitone P := fun _ _ h => reverse_prod (fun i => factor_unit i.1) h
  have hmin (s : Finset Nat.Primes) : 1/2 ≤ P s := by
    let t := s.image (fun p : Nat.Primes => p.val)
    let n := t.sup id
    have ht : t ⊆ range (n+3) := by
      intro x hx
      have h : x ≤ n := le_sup (f:=id) hx
      rw [mem_range]
      omega
    have he : P s = ∏ i ∈ t,eulerFactor i :=
      (prod_image Nat.Primes.coe_nat_injective.injOn).symm
    rw [he]
    apply le_trans _ (reverse_prod factor_unit ht)
    rw [telescope,le_div_iff₀ (by positivity)]
    linarith
  have hb : BddBelow (Set.range P) := ⟨1/2,by rintro _ ⟨s,rfl⟩;exact hmin s⟩
  have ht : HasProd (fun p : Nat.Primes => eulerFactor p.1) (⨅ s,P s) :=
    tendsto_atTop_ciInf hp hb
  rw [ht.tprod_eq]
  exact le_ciInf hmin

def scale (N : ℕ) :=
  2 * (∏' p : Nat.Primes,eulerFactor p.1) *
    (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
    (N:ℝ) / Real.log N ^ 2

theorem scale_large {N : ℕ} (h : 2^30 ≤ N) : 600000 ≤ scale N := by
  let v : ℝ := (N:ℝ)/2^30
  have hn : (2:ℝ)^30 ≤ N := by exact_mod_cast h
  have hv : 1 ≤ v := (one_le_div (by positivity)).mpr hn
  have h0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hs := Real.one_le_sqrt.mpr hv
  have hl := Real.log_le_sub_one_of_pos ((show (0:ℝ)<1 by norm_num).trans_le hs)
  rw [Real.log_sqrt h0.le] at hl
  have he : Real.log N ≤ 30*Real.sqrt v := by
    rw [show (N:ℝ) = 2^30*v by unfold v;ring,
       Real.log_mul (by positivity) h0.ne',Real.log_pow]
    push_cast
    linarith only [hs,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg _) he 2
  rw [mul_pow,Real.sq_sqrt h0.le] at hsq
  have hx : 600000 * Real.log N ^ 2 ≤ (N:ℝ) := by
    unfold v at hsq
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hp : 0 < Real.log N := Real.log_pos (by linarith)
  have ha : (1:ℝ) ≤ 2 * ∏' p : Nat.Primes,eulerFactor p.1 := by linarith [half_product]
  have hb : (1:ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    suffices ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1:ℝ) ≤ ∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2) from
      this _ fun p hp => (mem_filter.mp hp).2
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p v hs ih =>
      rw [prod_insert hs]
      have ht : (2:ℝ) < p := by exact_mod_cast h p (mem_insert_self _ _)
      refine one_le_mul_of_one_le_of_one_le ?_ (ih fun i hi => h _ (mem_insert_of_mem hi))
      exact (one_le_div (by linarith)).mpr (by linarith)
  rw [scale,le_div_iff₀ (by positivity)]
  exact hx.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le ha hb))

open scoped Classical in
def badPool (N : ℕ) : Finset ℕ :=
  let z := (N:ℝ)^(50/309:ℝ)
  let R := (Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
  R.filter fun n => ¬ n.Prime ∧ (N-n).Prime

lemma pool_lt {N : ℕ} : ∀ u ∈ badPool N, u < N :=
  fun _ hu => (mem_Ico.mp (mem_filter.mp (mem_filter.mp hu).1).1).2

def Local (c : ℝ) (N : ℕ) :=
  Window (badPool N) (N/100000) (c*(N/100000:ℕ)*scale N/N)

open scoped Classical in
def bad (P : ℕ → Prop) (X : ℕ) :=
  (Icc 4 X).filter fun N => Even N ∧ ¬P N

def Thin (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ((bad P X).card:ℝ) ≤ C * (X:ℝ)^(1/3 + ε)

def Exceptional : Prop := (by
  classical
  exact
    let Good : ℕ → Prop := fun N =>
      let L := Real.log (N:ℝ)
      let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
        1-1/((p.1:ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
        (N:ℝ)/L^2
      let z := (N:ℝ) ^ (50/309:ℝ)
      let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
      let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
      let F := fun (A : Finset ℕ) =>
        ∑ a ∈ A, ∑ b ∈ A.erase a,
          (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
      ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
        10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
        (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun N => Even N ∧ ¬ Good N)).card:ℝ) ≤
        C * (X:ℝ)^(1/3 + ε))

def Parent : Prop := (by
  classical
  exact ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
    let F := fun (A : Finset ℕ) =>
      ∑ a ∈ A, ∑ b ∈ A.erase a,
        (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
    ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
      10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
      (N:ℝ) * F A ≤ 10 * ((A.card:ℝ) * Y)^2)

theorem move_exceptions {P Q : ℕ → Prop} (h : Thin P)
    (hs : ∀ N : ℕ, 10^11 ≤ N → Even N → P N → Q N) : Thin Q := by
  classical
  intro e he
  obtain ⟨C,hC,h⟩ := h e he
  refine ⟨10^11+C,by positivity,?_⟩
  intro X hX
  have hj : bad Q X ⊆ range (10^11) ∪ bad P X := by
    intro n hn
    obtain ⟨hn,hev,hq⟩ := mem_filter.mp hn
    rcases lt_or_ge n (10^11) with hl|hl
    · exact mem_union.mpr (Or.inl (mem_range.mpr hl))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,hev,fun p => hq (hs n hl hev p)⟩))
  have hk := (card_le_card hj).trans (card_union_le _ _)
  rw [card_range] at hk
  have hb : ((bad Q X).card:ℝ) ≤ (10:ℝ)^11+(bad P X).card := by exact_mod_cast hk
  have hm : (1:ℝ) ≤ (X:ℝ)^(1/3 + e) :=
    Real.one_le_rpow (by exact_mod_cast hX) (by positivity)
  rw [add_mul]
  exact hb.trans (add_le_add (le_mul_of_one_le_right (by norm_num) hm) (h X hX))

theorem to_exceptional (h : Thin (Local (25267/10000))) : Exceptional := by
  change Thin (fun N => Admissible N (badPool N) (scale N) (6352452/1000000))
  apply move_exceptions h
  intro N hn _ hw
  exact exception_criterion (by omega) pool_lt (scale_large (by omega)) hw

theorem to_parent (h : ∃ M : ℕ, ∀ N ≥ M, Even N → Local (31701/10000) N) : Parent := by
  obtain ⟨M,hM⟩ := h
  change ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N → Admissible N (badPool N) (scale N) 10
  refine ⟨max M (2^30),by omega,?_⟩
  intro N hn he
  exact parent_criterion (by omega) pool_lt (scale_large (by omega)) (hM N (by omega) he)


/-- All intervals have a fixed, rational relative length 100001/10^10.
The index j is fixed before the exceptional-set estimate is applied. -/
def fixed (c : ℝ) (j N : ℕ) : Prop :=
  (((badPool N).filter fun u =>
    j*N ≤ 10^10*u ∧ 10^10*u < (j+100001)*N).card:ℝ) ≤
      c * (100001/10^10) * scale N

lemma bad_member {P : ℕ → Prop} {n X : ℕ} :
    n ∈ bad P X ↔ n ∈ Icc 4 X ∧ Even n ∧ ¬P n := by simp [bad]

lemma thin_and {P Q : ℕ → Prop} (h : Thin P) (h' : Thin Q) :
    Thin (fun n => P n ∧ Q n) := by
  classical
  intro e he
  obtain ⟨C,hC,hc⟩ := h e he
  obtain ⟨D,hD,hd⟩ := h' e he
  refine ⟨C+D,by positivity,?_⟩
  intro X hX
  have hs : bad (fun n => P n ∧ Q n) X ⊆ bad P X ∪ bad Q X := by
    intro i hi
    obtain ⟨ht,he',hn⟩ := bad_member.mp hi
    by_cases hp : P i
    · exact mem_union.mpr (Or.inr (bad_member.mpr ⟨ht,he',fun q => hn ⟨hp,q⟩⟩))
    · exact mem_union.mpr (Or.inl (bad_member.mpr ⟨ht,he',hp⟩))
  have hv := (card_le_card hs).trans (card_union_le _ _)
  rw [add_mul]
  exact le_trans (by exact_mod_cast hv :
    ((bad (fun n => P n ∧ Q n) X).card:ℝ) ≤ (bad P X).card + ((bad Q X).card:ℝ))
    (add_le_add (hc X hX) (hd X hX))

lemma thin_all (P : ℕ → ℕ → Prop) (r : ℕ) (h : ∀ j < r, Thin (P j)) :
    Thin (fun n => ∀ j < r, P j n) := by
  induction r with
  | zero =>
    intro e _
    refine ⟨1,by norm_num,?_⟩
    intro X _
    simp [bad]
    positivity
  | succ r ih =>
    have hh := thin_and (ih fun i hi => h i (by omega)) (h r (by omega))
    apply move_exceptions hh
    intro N _ _ hk j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · exact hk.1 j hlt
    · exact hk.2

lemma cover (N i : ℕ) (hi : i < N) :
    ∃ j < 10^10, ∀ u : ℕ, i ≤ u → u < i+N/100000 →
      j*N ≤ 10^10*u ∧ 10^10*u < (j+100001)*N := by
  let j := 10^10*i/N
  have hn : 0 < N := by omega
  have hlo : j*N ≤ 10^10*i := Nat.div_mul_le_self _ _
  have hhi : 10^10*i < (j+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self j)
  refine ⟨j,(Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left hi (by decide)),?_⟩
  intro u hu hv
  refine ⟨hlo.trans (Nat.mul_le_mul_left _ hu),?_⟩
  rw [add_mul,one_mul] at hhi
  rw [add_mul]
  omega

lemma transfer {N : ℕ} (hn : 10^11 ≤ N) {c c' : ℝ}
    (hc : c*(100001/10^10)*(N:ℝ) ≤ c'*(N/100000:ℕ))
    (hall : ∀ j < 10^10, fixed c j N) : Local c' N := by
  intro i
  have h1 : 2^30 ≤ N := by omega
  have hs : 0 ≤ scale N := by linarith only [scale_large h1]
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨j,hj,hsub⟩ : ∃ j < 10^10, ∀ u ∈ badPool N, i ≤ u → u < i+N/100000 →
      j*N ≤ 10^10*u ∧ 10^10*u < (j+100001)*N := by
    rcases lt_or_ge i N with hi|hi
    · obtain ⟨j,hj,hh⟩ := cover N i hi
      exact ⟨j,hj, fun u _ => hh u⟩
    · exact ⟨0,by decide,fun u hu h _ => by have := pool_lt u hu;omega⟩
  have hm : (badPool N).filter (fun u => i ≤ u ∧ u < i+N/100000) ⊆
      (badPool N).filter (fun u => j*N ≤ 10^10*u ∧ 10^10*u < (j+100001)*N) := by
    intro u he
    obtain ⟨hu,hi,hr⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hu,hsub u hu hi hr⟩
  refine (Nat.cast_le.mpr (card_le_card hm)).trans ((hall j hj).trans ?_)
  exact (le_div_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_right hc hs])

lemma floor_bound {N : ℕ} (hn : 10^11 ≤ N) :
    (10:ℝ)^11 ≤ N ∧ (N:ℝ) ≤ 100000*((N/100000:ℕ):ℝ)+100000 := by
  exact ⟨by exact_mod_cast hn,by
    exact_mod_cast (show N ≤ 100000*(N/100000)+100000 by omega)⟩

theorem from_fixed_exceptional (h : ∀ j < 10^10, Thin (fixed (2526669/1000000) j)) :
    Exceptional := by
  apply to_exceptional
  apply move_exceptions (thin_all _ _ h)
  intro N hn _ hs
  exact transfer hn (by linarith only [(floor_bound hn).1,(floor_bound hn).2]) hs

theorem from_fixed_parent
    (h : ∃ M : ℕ, ∀ N ≥ M, Even N → ∀ j < 10^10, fixed (317/100) j N) : Parent := by
  obtain ⟨M,h⟩ := h
  apply to_parent
  refine ⟨max M (10^11),?_⟩
  intro N hn he
  have hi : 10^11 ≤ N := by omega
  exact transfer hi (by linarith only [(floor_bound hi).1,(floor_bound hi).2])
    (h N (by omega) he)

end
end G018Shift
#print axioms G018Shift.half_product
#print axioms G018Shift.end_energy
#print axioms G018Shift.to_parent
#print axioms G018Shift.to_exceptional
#print axioms G018Shift.from_fixed_parent
#print axioms G018Shift.from_fixed_exceptional
