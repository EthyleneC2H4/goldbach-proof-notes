import Soundness
import LongSeed

namespace G018Wide
open Finset G018Packed G018Transfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {p n m x t i k d j y b M : ℕ}

lemma tag_ok (hp : p ≤ 2097152) : tag p = true ↔ p.Prime := by
  rw [tag]
  split
  · exact mark_ok (by omega)
  rw [decide_eq_true_eq,show fac1449=Nat.factorial 1449 by decide +kernel]
  exact viaFactorial (by omega) (by decide) (by omega)

lemma tall_pack (t b : ℕ) :
    tall b t = (pack (fun i => dig (b+i)) (2^t), ∑ i ∈ range (2^t), dig (b+i)) := by
  induction t generalizing b with
  | zero => simp [tall,pack]
  | succ t ih =>
    rw [tall,cat,ih,ih]
    dsimp only
    rw [shift,pack,pack,pack,pow_succ 2 t,mul_two,sum_range_add,sum_range_add,sum_mul]
    simp only [add_assoc]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [pow_add];ring

lemma tall_start (M : ℕ) :
    tall 0 M = (pack dig (2^M), ∑ i ∈ range (2^M), dig i) := by
  rw [tall_pack];simp

lemma tall_card (hm : m ≤ 1048576) : ∑ i ∈ range m, dig i = (U m).card := by
  rw [U,card_filter]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [dig,tag_ok (show 2*i+1 ≤ 2097152 by omega)]

lemma tall_set (hm : m ≤ 1048576) : pack dig m = ∑ i ∈ U m, rad^i := by
  rw [pack,U,sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [dig,tag_ok (show 2*i+1 ≤ 2097152 by omega)]
  split <;> simp

lemma all_for {M : ℕ} (h : (tall 0 M).2 < rad-1)
    (hM : 2^M ≤ 1048576) (hm : m ≤ 2^M) : (U m).card < rad-1 := by
  rw [tall_start] at h
  change (∑ i ∈ range (2^M), dig i) < rad-1 at h
  rw [tall_card hM] at h
  have hh : U m ⊆ U (2^M) := by
    intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hq).1).trans_le hm),
      (mem_filter.mp hq).2⟩
  exact (card_le_card hh).trans_lt h

lemma below_all (h : (tall 0 20).2 < rad-1) (hm : m ≤ 1048576) :
    (U m).card < rad-1 := all_for (M:=20) h (by decide) hm

lemma total_prefix (h : (tall 0 20).2 < rad-1) (hm : m ≤ 1048576) :
    initial (tall 0 20).1 m % (rad-1) = (U m).card := by
  rw [tall_start]
  dsimp only
  have hx : ∀ i < m, dig i < rad := by intro i _;unfold dig rad;split <;> decide
  rw [initial_rad,chop dig (show m ≤ 2^20 from hm),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (low_sum hx),tall_set hm]
  have he : rad ≡ 1 [MOD rad-1] := by decide
  have ht : ∀ s : Finset ℕ, (∑ i ∈ s, rad^i) ≡ s.card [MOD rad-1] := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,card_empty]
    | @insert j s hn ih =>
      rw [sum_insert hn,card_insert_of_notMem hn,add_comm s.card]
      simpa only [one_pow] using (he.pow j).add ih
  exact (show (∑ i ∈ U m, rad^i) % (rad-1) = (U m).card % (rad-1) from ht _).trans
    (Nat.mod_eq_of_lt (below_all h hm))

lemma large_square (hm : m ≤ 1048576) :
    pack dig m * pack dig m = pack (fun i => (fibre m i).card) (2*m) := by
  let f (q : ℕ × ℕ) := q.1+q.2
  have h (q : ℕ × ℕ) (hq : q ∈ boxes m) : f q ∈ range (2*m) := by
    simp only [boxes,U,mem_product,mem_filter,mem_range] at hq
    dsimp [f];rw [mem_range];omega
  rw [tall_set hm,sum_mul_sum]
  have ht : (∑ i ∈ U m, ∑ j ∈ U m, rad^i * rad^j) = ∑ q ∈ boxes m, rad^(f q) := by
    rw [boxes,sum_product]
    simp only [f,pow_add]
  rw [ht,← sum_fiberwise_of_maps_to h,pack]
  apply sum_congr rfl
  intro i hi
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro q hq
  rw [(mem_filter.mp hq).2]


lemma fibre_limit (h : (U m).card < rad-1) (i : ℕ) : (fibre m i).card < rad := by
  have hv : (fibre m i).card ≤ (U m).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      exact (mem_product.mp (mem_filter.mp hq).1).1
    intro p hp q hq he
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    exact Prod.ext he (by omega)
  omega

lemma full_decode (hM : 2^M ≤ 1048576) (h : (tall 0 M).2 < rad-1) (hi : i < 2^M) :
    ((tall 0 M).1*(tall 0 M).1)/rad^i % rad = A (2*i+2) := by
  have hh := all_for h hM le_rfl
  rw [tall_start]
  dsimp only
  rw [large_square hM,lowDigit (fun j _ => fibre_limit hh j) (by omega),fibre_card hi]

variable {l : ℕ}

lemma clipped (hm : 2^M ≤ 1048576) (h : (tall 0 M).2 < rad-1) (hk : 3*k ≤ x) (hl : l < 2^t)
    (hu : x+2^t+3*k ≤ 2^M) (hy : ∀ j ≤ 6*k, value y j =
      value (clip ((tall 0 M).1*(tall 0 M).1) (x-3*k) (2^t+6*k)) (l+j)) :
    fits (2*(x+l)+2) k y := by
  intro i hi
  have hv : 3*i ≤ 6*k := by omega
  rw [peak,hy _ hv,value_clip (by omega),value_rad,full_decode hm h (by omega)]
  congr 1
  omega

def Inspect (z : ℕ) (k x : ℕ) : Bool :=
  let u := initial z (x+512) % (rad-1)
  run k u 9 x (clip (z*z) (x-3*k) (512+6*k))

lemma inspect_sound (h : (tall 0 20).2 < rad-1) (hk : 3*k ≤ x) (hn : 0 < k)
    (hu : x + 512 + 3*k ≤ 1048576) (h₁ : 2^(k-1) ≤ 2*x+2)
    (h₂ : 2*(x+512) < 2^k) (hx : Inspect (tall 0 20).1 k x = true) :
    TrueOn (2*x+2) (2*(x+512)) := by
  intro n hl hi he
  have hj : width n = k := by
    have hw := Nat.le_log_of_pow_le (by decide : 1 < 2) (h₁.trans hl)
    have hm := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self _ (by omega : n≠0)).trans_lt (hi.trans_lt h₂))
    unfold width;omega
  rw [Nat.even_iff] at he
  let l := n/2-x-1
  have hv : 2*(x+l)+2=n := by dsimp [l];omega
  have hd : l < 2^9 := by dsimp [l];omega
  let u := initial (tall 0 20).1 (x+512) % (rad-1)
  let y := clip ((tall 0 20).1*(tall 0 20).1) (x-3*k) (512+6*k)
  change run k u 9 x y = true at hx
  obtain ⟨w,hw,hy⟩ := run_pass hx hd
  have hf := clipped (by decide : 2^20 ≤ 1048576) h hk hd hu hy
  have hc : (P n).card ≤ u := by
    unfold u
    rw [total_prefix h (by omega),← P_card]
    apply card_le_card
    intro i hi'
    simp only [P,mem_filter,mem_Ico] at hi' ⊢
    exact ⟨⟨hi'.1.1,hi'.1.2.trans_le hi⟩,hi'.2⟩
  rw [← hv] at hj hc ⊢
  exact pass_gives hf (by omega) hj hc hw

end
end G018Wide
#print axioms G018Wide.tag_ok
#print axioms G018Wide.tall_pack
#print axioms G018Wide.tall_card
#print axioms G018Wide.total_prefix
#print axioms G018Wide.full_decode
#print axioms G018Wide.inspect_sound
namespace G018Wide
open G018Packed
theorem tile {k x : ℕ} (hk : 3*k ≤ x) (hn : 0 < k)
    (hu : x + 512 + 3*k ≤ 1048576) (h₁ : 2^(k-1) ≤ 2*x+2)
    (h₂ : 2*(x+512) < 2^k) (hx : checkAt k x = true) :
    TrueOn (2*x+2) (2*(x+512)) := by
  have hb : (tall 0 20).2 < rad-1 := by rw [seed_eq];exact below
  apply inspect_sound hb hk hn hu h₁ h₂
  rw [seed_eq];exact hx
end G018Wide
#print axioms G018Wide.tile
