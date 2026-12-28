import Mathlib
import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Checker
import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Rows

-- SPDX-License-Identifier: Apache-2.0
-- Digit arithmetic adapted to 9-bit spacing and binary weights from
-- chiyahoho, TwelveStripsModuloFourHundredFortyThree, Bits, Conv, Cover,
-- goldbach-proofs 9dd45a5b124e23f06e0981e2440cece81389d7ab.
namespace FiveGrid
open Finset
open scoped Classical

def conv (w k : ℕ) : ℕ := w * (1+512^443) * k / 512^443

def rs (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, 512 ^ j

theorem rs_identity (n : ℕ) : rs n * 511 + 1 = 512 ^ n := by
  simpa [rs] using geom_sum_mul_add (511 : ℕ) n

theorem rs_div (n : ℕ) : (512 ^ n - 1) / 511 = rs n := by
  have h := rs_identity n
  omega

theorem rep_rs : rep = rs 443 := rs_div 443

theorem rs_add (m n : ℕ) : rs (m + n) = rs m + 512 ^ m * rs n := by
  simp [rs, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem rep_split (i : ℕ) (hi : i < 443) :
    rep = 512 ^ (i + 1) * rs (442 - i) + 512 ^ i + rs i := by
  rw [rep_rs, show 443 = i + (1 + (442 - i)) by omega, rs_add, rs_add]
  simp [rs, pow_succ]
  ring

theorem mul_rep_digit (c i : ℕ) (hc : c < 512) (hi : i < 443) :
    dig (c * rep) i = c := by
  have hp : 0 < 512 ^ i := by positivity
  have hr := rs_identity i
  have hl : c * rs i < 512 ^ i := by nlinarith
  unfold dig
  rw [rep_split i hi]
  have he : c * (512 ^ (i + 1) * rs (442 - i) + 512 ^ i + rs i) =
      512 ^ i * (c * 512 * rs (442 - i) + c) + c * rs i := by
    rw [pow_succ]
    ring
  rw [he, Nat.mul_add_div hp, Nat.div_eq_of_lt hl, add_zero]
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc]

theorem base_pow (i : ℕ) : 512 ^ i = 2 ^ (9 * i) := by
  rw [pow_mul]
  norm_num

theorem dig_and (a b i : ℕ) : dig (a &&& b) i = dig a i &&& dig b i := by
  unfold dig
  rw [base_pow, Nat.and_div_two_pow, show 512 = 2 ^ 9 by norm_num,
    Nat.and_mod_two_pow]

theorem digit_bit (n i j : ℕ) (hj : j < 9) :
    Nat.testBit (dig n i) j = Nat.testBit n (9 * i + j) := by
  unfold dig
  rw [base_pow, show 512 = 2 ^ 9 by norm_num,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

theorem full_bit (i : ℕ) (hi : i < 443) :
    Nat.testBit (256 * rep) (9 * i + 8) = true := by
  rw [← digit_bit _ i 8 (by omega), mul_rep_digit 256 i (by norm_num) hi]
  decide

theorem dig_add_carry (x y i : ℕ) : ∃ e : ℕ, e ≤ 1 ∧
    dig (x + y) i = (dig x i + dig y i + e) % 512 := by
  let e := if 512 ^ i ≤ x % 512 ^ i + y % 512 ^ i then 1 else 0
  refine ⟨e, ?_, ?_⟩
  · dsimp [e]
    split <;> omega
  · unfold dig
    rw [Nat.add_div (by positivity)]
    dsimp [e]
    omega

theorem dig_shift (n k i : ℕ) :
    dig (n * 512 ^ k) i = if k ≤ i then dig n (i - k) else 0 := by
  induction k generalizing i with
  | zero => simp [dig]
  | succ k ih =>
    cases i with
    | zero => simp [dig, pow_succ, ← Nat.mul_assoc]
    | succ i =>
      have he : dig (n * 512 ^ (k + 1)) (i + 1) = dig (n * 512 ^ k) i := by
        simp only [dig, pow_succ, ← Nat.mul_assoc]
        rw [Nat.mul_div_mul_right _ _ (by norm_num : 0 < 512)]
      rw [he, ih]
      simp

theorem dig_low (n m k i : ℕ) (hi : i < k) :
    dig (n + m * 512 ^ k) i = dig n i := by
  have he (z : ℕ) : dig z i = z % 512 ^ (i + 1) / 512 ^ i := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
    rfl
  rw [he, he]
  have hd : 512 ^ (i + 1) ∣ m * 512 ^ k := by
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow 512 (by omega)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem dig_div (n k i : ℕ) :
    dig n (k + i) = dig (n / 512 ^ k) i := by
  simp [dig, pow_add, Nat.div_div_eq_div_mul]

theorem dig_w_bound (w : ℕ) (hw : w < 512 ^ 443)
    (hd : ∀ j : ℕ, j < 443 → dig w j < 2) (i : ℕ) : dig w i < 2 := by
  by_cases hi : i < 443
  · exact hd i hi
  · have hp : 512 ^ 443 ≤ 512 ^ i := Nat.pow_le_pow_right (by decide : 0 < (512:ℕ)) (by omega)
    have hz : w / 512 ^ i = 0 := Nat.div_eq_of_lt (hw.trans_le hp)
    simp [dig, hz]

set_option maxRecDepth 4096 in
theorem dig_duplicate (w t : ℕ) (hw : w < 512 ^ 443) :
    dig (w * (1 + 512 ^ 443)) t =
      if t < 443 then dig w t else dig w (t - 443) := by
  rw [Nat.mul_add, Nat.mul_one]
  by_cases ht : t < 443
  · simp only [ht, ite_true]
    exact dig_low w w 443 t ht
  · simp only [ht, ite_false]
    have he : t = 443 + (t - 443) := by omega
    rw [he, dig_div]
    have hq : (w + w * 512 ^ 443) / 512 ^ 443 = w := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add]
    rw [hq]
    rw [show 443 + (t - 443) - 443 = t - 443 by omega]

theorem dig_sum (f : ℕ → ℕ)
    (hd : ∀ j ∈ Finset.range 43, ∀ i : ℕ, dig (f j) i < 2) (i : ℕ) :
    dig (∑ j ∈ Finset.range 43, f j) i = ∑ j ∈ Finset.range 43, dig (f j) i := by
  have hb (t : ℕ) : (∑ j ∈ Finset.range 43, dig (f j) t) < 512 := by
    have h := Finset.sum_le_sum (s := Finset.range 43)
      (f := fun j => dig (f j) t) (g := fun _ => 1)
      (fun j hj => Nat.le_sub_one_of_lt (hd j hj t))
    norm_num at h
    omega
  have hq (t : ℕ) : (∑ j ∈ Finset.range 43, f j) / 512 ^ t =
      ∑ j ∈ Finset.range 43, f j / 512 ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have he : (∑ j ∈ Finset.range 43, f j / 512 ^ t) =
          512 * (∑ j ∈ Finset.range 43, (f j / 512 ^ t) / 512) +
          ∑ j ∈ Finset.range 43, dig (f j) t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        exact (Nat.div_add_mod (f j / 512 ^ t) 512).symm
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, he,
        Nat.mul_add_div (by norm_num : 0 < 512), Nat.div_eq_of_lt (hb t), add_zero]
      simp [Nat.div_div_eq_div_mul]
  rw [dig, hq, Finset.sum_nat_mod]
  change (∑ j ∈ Finset.range 43, dig (f j) i) % 512 = _
  exact Nat.mod_eq_of_lt (hb i)

theorem dig_shift_duplicate (w a j i : ℕ) (hw : w < 512 ^ 443) (hi : i < 443) :
    dig (w * (1 + 512 ^ 443) * 512 ^ (443 - (a*j % 443))) (443 + i) =
      dig w ((i + a*j) % 443) := by
  have hr : a*j % 443 < 443 := Nat.mod_lt _ (by norm_num)
  rw [dig_shift, ite_eq_left (by omega)]
  have he : 443 + i - (443 - a*j % 443) = i + a*j % 443 := by omega
  rw [he, dig_duplicate w _ hw]
  have hm : (i + a*j) % 443 = (i + a*j % 443) % 443 := by omega
  rw [hm]
  by_cases ht : i + a*j % 443 < 443
  · simp [ht, Nat.mod_eq_of_lt ht]
  · simp only [ht, ite_false]
    have he : (i + a*j % 443) % 443 = i + a*j % 443 - 443 := by omega
    rw [he]

theorem conv_eq (w a i : ℕ) (hw : w < 512 ^ 443)
    (hd : ∀ j : ℕ, j < 443 → dig w j < 2) (hi : i < 443) :
    dig (conv w (kernel a)) i = ∑ j ∈ Finset.range 43, dig w ((i + a*j) % 443) := by
  have hk : kernel a = ∑ j ∈ Finset.range 43, 512 ^ (443 - (a*j % 443)) := by
    have he (l : List ℕ) :
        l.foldr (fun j t => 512 ^ (443 - (a*j % 443)) + t) 0 =
          (l.map (fun j => 512 ^ (443 - (a*j % 443)))).sum := by
      induction l with
      | nil => rfl
      | cons j l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
    unfold kernel
    rw [he]
    simpa only [List.toFinset_range] using (List.sum_toFinset (fun j => 512 ^ (443 - (a*j % 443)))
      (List.nodup_range (n := 43))).symm
  unfold conv
  rw [← dig_div, hk, Finset.mul_sum]
  rw [dig_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact dig_shift_duplicate w a j i hw hi
  · intro j hj t
    rw [dig_shift]
    split
    · rw [dig_duplicate w _ hw]
      split <;> exact dig_w_bound w hw hd _
    · norm_num

lemma digit_bound (N n : ℕ) (hn : n < 512 ^ N) :
    n % 511 ≤ ∑ j ∈ Finset.range N, dig n j := by
  induction N generalizing n with
  | zero => simp_all
  | succ N ih =>
    have hq : n / 512 < 512 ^ N := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [pow_succ, Nat.mul_comm] using hn
    have hh := ih (n / 512) hq
    have he : n % 511 = (n % 512 + (n / 512) % 511) % 511 := by
      conv_lhs => rw [← Nat.mod_add_div n 512]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [Finset.sum_range_succ']
    have hd : ∀ j, dig n (j + 1) = dig (n / 512) j := by
      intro j
      simp [dig, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp_rw [hd]
    simp only [dig, pow_zero, Nat.div_one]
    rw [he]
    simpa [Nat.add_comm, dig] using le_trans (Nat.mod_le (n % 512 + (n / 512) % 511) 511) (Nat.add_le_add_left hh (n % 512))



abbrev Pt := ZMod 443

def free (i t : ℕ) : Finset Pt :=
  univ.filter fun x => 43 ≤ ((slope i : Pt) * x - t).val

def Models (w : ℕ) (F : Finset Pt) : Prop :=
  w < 512^443 ∧ ∀ j : ℕ, j < 443 → dig w j = if (j:Pt) ∈ F then 1 else 0

lemma Models.small {w : ℕ} {F : Finset Pt} (hw : Models w F) (j : ℕ) (hj : j < 443) :
    dig w j < 2 := by rw [hw.2 j hj]; split <;> decide

lemma Models.cap {w : ℕ} {F : Finset Pt} (hw : Models w F) : w % 511 ≤ F.card := by
  have h := digit_bound _ _ hw.1
  apply h.trans
  trans ∑ j ∈ range 443, if (j:Pt) ∈ F then (1:ℕ) else 0
  · exact le_of_eq (sum_congr rfl (fun j h => hw.2 j (mem_range.mp h)))
  rw [sum_boole,Nat.cast_id]
  refine card_le_card_of_injOn (fun j : ℕ => (j:Pt)) (fun _ hj => (mem_filter.mp hj).2) ?_
  intro i hi j hj he
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
    ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at hh

lemma Models.meet {w z : ℕ} {F G : Finset Pt} (hw : Models w F) (hz : Models z G) :
    Models (w &&& z) (F ∩ G) := by
  refine ⟨Nat.and_le_left.trans_lt hw.1,fun i hi => ?_⟩
  rw [dig_and,hw.2 i hi,hz.2 i hi]
  by_cases h : (i:Pt) ∈ F <;> by_cases g : (i:Pt) ∈ G <;> simp [h,g]

lemma dig_or (a b i : ℕ) : dig (a ||| b) i = dig a i ||| dig b i := by
  unfold dig
  rw [base_pow,Nat.or_div_two_pow,show 512 = 2^9 by decide,Nat.or_mod_two_pow]

lemma Models.join {w z : ℕ} {F G : Finset Pt} (hw : Models w F) (hz : Models z G) :
    Models (w ||| z) (F ∪ G) := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [base_pow]
    exact Nat.or_lt_two_pow (by simpa only [base_pow] using hw.1) (by simpa only [base_pow] using hz.1)
  rw [dig_or,hw.2 i hi,hz.2 i hi]
  by_cases h : (i:Pt) ∈ F <;> by_cases g : (i:Pt) ∈ G <;> simp [h,g]

lemma invSlope (i : ℕ) (hi : i < 12) : (revDir i : Pt) * (slope i : Pt) = 1 := by
  interval_cases i <;> decide +kernel

lemma kernels (i : ℕ) (h1 : 3 ≤ i) (h2 : i < 12) :
    fastK i = (1 + 512^443) * kernel (revDir i) := by
  interval_cases i <;> decide +kernel

lemma blank_ok (i : ℕ) (hi : i < 5) : blank i < 512^443 ∧
    (List.range 443).all (fun j => dig (blank i) j ==
      (if (slope i * j) % 443 < 43 then 0 else 1)) = true := by
  interval_cases i <;> decide +kernel

lemma smaller (i : ℕ) (hi : i < 5) : revDir i ≤ 443 := by
  interval_cases i <;> decide

lemma rot_digit (u j t : ℕ) (hu : u < 512^443) (hj : j < 443) (ht : t < 443)
    (hd : ∀ k < 443, dig u k < 2) :
    dig (((u * (1+512^443)) >>> (9*t)) &&& rep) j = dig u ((j+t) % 443) := by
  rw [dig_and,show dig rep j = 1 from by simpa using mul_rep_digit 1 j (by decide) hj,
    Nat.shiftRight_eq_div_pow,← base_pow, ← dig_div, dig_duplicate u _ hu]
  have h : (if t+j < 443 then dig u (t+j) else dig u (t+j-443)) = dig u ((j+t) % 443) := by
    split <;> exact congrArg (dig u) (by omega)
  rw [h]
  have := hd ((j+t) % 443) (Nat.mod_lt _ (by decide))
  rcases show dig u ((j+t) % 443) = 0 ∨ dig u ((j+t) % 443) = 1 by omega with he|he <;>
    rw [he] <;> decide

lemma free_word {i : ℕ} (hi : i < 5) (s : ℕ) : Models (freeWord i s) (free i s) := by
  obtain ⟨hw,hv⟩ := blank_ok i hi
  have h (j : ℕ) (hj : j < 443) : dig (blank i) j = if slope i * j % 443 < 43 then 0 else 1 :=
    beq_iff_eq.mp (List.all_eq_true.mp hv j (List.mem_range.mpr hj))
  have hd (j : ℕ) (hj : j < 443) : dig (blank i) j < 2 := by rw [h j hj];split <;> decide
  unfold freeWord
  refine ⟨Nat.and_le_right.trans_lt (by decide +kernel : rep < 512^443),fun j hj => ?_⟩
  rw [rot_digit _ _ _ hw hj (Nat.mod_lt _ (by decide)) hd,h _ (Nat.mod_lt _ (by decide))]
  let t := (443-revDir i)*s % 443
  have ht : ((t:ℕ):Pt) = -(revDir i : Pt)*s := by
    unfold t
    rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_sub (smaller i hi)]
    rw [show ((443:ℕ):Pt) = 0 by decide +kernel,zero_sub]
  have he : slope i * ((j+t) % 443) % 443 = ((slope i:Pt)*j - s).val := by
    rw [← ZMod.val_natCast,Nat.cast_mul,← ZMod.val_natCast,ZMod.natCast_zmod_val,
      Nat.cast_add,ht,mul_add,neg_mul,mul_neg,← mul_assoc _ (revDir i:Pt),mul_comm _ (revDir i:Pt),
      invSlope i (by omega),one_mul,sub_eq_add_neg]
  rw [he]
  simp only [free,mem_filter,mem_univ,true_and,← not_lt]
  split_ifs <;> rfl

lemma fits_bound {w i c : ℕ} (h1 : 3 ≤ i) (h2 : i < 12) (h : fits w i c = true)
    (hc : c ≤ 43) (x : ℕ) (hx : x < 443)
    (hsmall : dig (conv w (kernel (revDir i))) x < 256) :
    dig (conv w (kernel (revDir i))) x ≤ c := by
  unfold fits at h
  rw [kernels i h1 h2,← mul_assoc,Nat.shiftRight_eq_div_pow,
    show 2^3987=512^443 by decide +kernel] at h
  have hg : (conv w (kernel (revDir i)) + (255-c)*rep) &&& (256*rep) = 0 := beq_iff_eq.mp h
  have hb := congrArg (fun n => Nat.testBit n (9*x+8)) hg
  have ht : Nat.testBit (conv w (kernel (revDir i)) + (255-c)*rep) (9*x+8) = false := by
    simpa [full_bit x hx] using hb
  rw [← digit_bit _ x 8 (by decide)] at ht
  obtain ⟨e,he,hu⟩ := dig_add_carry (conv w (kernel (revDir i))) ((255-c)*rep) x
  rw [hu,mul_rep_digit _ _ (by omega) hx,Nat.testBit_eq_decide_div_mod_eq] at ht
  simp only [decide_eq_false_iff_not] at ht
  omega

lemma left_inv {i : ℕ} (hi : i < 12) (x : Pt) :
    (revDir i : Pt) * ((slope i:Pt) * x) = x := by rw [← mul_assoc,invSlope i hi,one_mul]

lemma coord_inj {i : ℕ} (hi : i < 12) (t : ℕ) :
    Function.Injective (fun x : Pt => ((slope i:Pt)*x-t).val) := by
  intro x y h
  have hh := sub_left_inj.mp (ZMod.val_injective 443 h)
  exact (left_inv hi x).symm.trans ((congrArg ((revDir i:Pt) * ·) hh).trans (left_inv hi y))

lemma valid_cap {w i c : ℕ} {F : Finset Pt} (hw : Models w F) (h1 : 3 ≤ i) (h2 : i < 12)
    (h : fits w i c = true) (hc : c ≤ 43) (t : ℕ) :
    (F \ free i t).card ≤ c := by
  let b := (revDir i*t) % 443
  let g := fun j : ℕ => (b + revDir i*j) % 443
  have hb : b < 443 := Nat.mod_lt _ (by decide)
  have hd := conv_eq w (revDir i) b hw.1 hw.small hb
  have hsmall : dig (conv w (kernel (revDir i))) b < 256 := by
    rw [hd]
    refine (sum_le_card_nsmul _ _ 1 (fun j _ => Nat.le_of_lt_succ
      (hw.small _ (Nat.mod_lt _ (by decide : 0 < 443))))).trans_lt ?_
    norm_num
  have hf := fits_bound h1 h2 h hc b hb hsmall
  rw [hd] at hf
  refine le_trans ?_ hf
  change _ ≤ ∑ j ∈ range 43, dig w (g j)
  trans ∑ j ∈ range 43, if (g j:Pt) ∈ F then 1 else 0
  · rw [sum_boole,Nat.cast_id]
    refine card_le_card_of_injOn (fun x : Pt => ((slope i:Pt)*x-t).val) ?_
      (coord_inj h2 t).injOn
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    have hh : ((slope i:Pt)*x-t).val < 43 :=
      lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨mem_univ _,hl⟩)
    refine mem_filter.mpr ⟨mem_range.mpr hh,?_⟩
    have he : ((g ((slope i:Pt)*x-t).val:ℕ):Pt) = x := by
      unfold g b
      rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_add,
        ← ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_mul,
        ZMod.natCast_zmod_val,mul_sub,left_inv h2]
      ring
    rwa [he]
  · exact le_of_eq (sum_congr rfl fun j _ => (hw.2 (g j) (Nat.mod_lt _ (by decide))).symm)

-- A budget consists of a cap for every unprocessed strip and a reserve
-- for the endpoint uncertainty of the intervals already selected.
def Good (F : Finset Pt) (is : List ℕ) (fee : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i ∈ is, ∀ t : ℕ, (F \ free i t).card ≤ c i) ∧
    fee + (is.map c).sum < F.card

lemma tests_sound {F : Finset Pt} {w : ℕ} (hw : Models w F)
    (is : List ℕ) (hi : ∀ i ∈ is, 3 ≤ i ∧ i < 12) (hn : is.Nodup)
    (m a : ℕ) (h : tests w is m a = true) :
    ∃ c : ℕ → ℕ, (∀ i ∈ is, ∀ t : ℕ, (F \ free i t).card ≤ c i) ∧ (is.map c).sum < m := by
  induction is generalizing m a with
  | nil => exact ⟨fun _ => 0,by simp,by simpa [tests] using h⟩
  | cons i is ih =>
    obtain ⟨hx,hrest⟩ := List.nodup_cons.mp hn
    obtain ⟨h1,h2⟩ := hi i (by simp)
    rw [tests,Bool.and_eq_true] at h
    let v := 43 - a % 32
    obtain ⟨c,hc,hs⟩ := ih (fun i h => hi i (List.mem_cons_of_mem _ h))
      hrest (m-v) (a >>> 5) h.2
    refine ⟨fun j => if j = i then v else c j,?_,?_⟩
    · intro j hj t
      rcases List.mem_cons.mp hj with rfl|hj
      · simp only [↓reduceIte]
        exact valid_cap hw h1 h2 h.1 (Nat.sub_le ..) t
      · dsimp only
        rw [ite_eq_right (show j ≠ i by rintro rfl;contradiction)]
        exact hc _ hj t
    · have hmap : is.map (fun j => if j=i then v else c j) = is.map c := by
        exact List.map_congr_left fun j hj => ite_eq_right (by rintro rfl;contradiction)
      rw [List.map_cons,List.sum_cons,hmap,ite_eq_left rfl]
      omega

lemma paid {F : Finset Pt} {w : ℕ} (hw : Models w F)
    {is : List ℕ} (hi : ∀ i ∈ is, 3 ≤ i ∧ i < 12) (hn : is.Nodup)
    {a fee : ℕ} (h : tests w is (w % 511 - fee) a = true) : Good F is fee := by
  obtain ⟨c,hc,hs⟩ := tests_sound hw is hi hn _ _ h
  exact ⟨c,hc,by have := hw.cap;omega⟩

def box (F : Finset Pt) (i s h : ℕ) := F ∩ (free i s ∪ free i (s+h-1))

lemma Models.extend {w : ℕ} {F : Finset Pt} (hw : Models w F)
    {i : ℕ} (hi : i < 5) (s h : ℕ) :
    Models (boxWord w i s h) (box F i s h) :=
  hw.meet ((free_word hi _).join (free_word hi _))

lemma mem_free {x : Pt} {i s : ℕ} : x ∈ free i s ↔ 43 ≤ ((slope i:Pt)*x-s).val := by
  simp [free]

lemma shift_coord (a : Pt) {s t : ℕ} (hle : s ≤ t) (h : t-s < 443) (hu : (a-t).val < 43)
    (hsmall : t-s < 64) : (a-s).val = (a-t).val + (t-s) := by
  have hg : ((↑(t-s):Pt)).val = t-s := ZMod.val_natCast_of_lt h
  have he : a-s = a-t+(↑(t-s):Pt) := by rw [Nat.cast_sub hle];ring
  rw [he,ZMod.val_add_of_lt (by omega),hg]

lemma free_middle {i s t e : ℕ} (hs : s ≤ t) (he : t ≤ e) (hl : e-s < 64) :
    free i t ⊆ free i s ∪ free i e := by
  intro x hx
  rw [mem_union,mem_free,mem_free]
  rw [mem_free] at hx
  by_contra! hn
  have hse := shift_coord ((slope i:Pt)*x) (hs.trans he) (by omega) hn.2 (by omega)
  have hte := shift_coord ((slope i:Pt)*x) he (by omega) hn.2 (by omega)
  omega

lemma free_loss {i s t e : ℕ} (hi : i < 5) (hs : s ≤ t) (he : t ≤ e) (hl : e-s < 64) :
    ((free i s ∪ free i e) \ free i t).card ≤ e-s := by
  let g := fun x : Pt => ((slope i:Pt)*x-t).val
  have hx : Set.MapsTo g (↑((free i s ∪ free i e) \ free i t) : Set Pt)
      (↑(Ico (43-(t-s)) 43 ∪ range (e-t)) : Set ℕ) := by
    intro x h
    obtain ⟨hu,ht⟩ := mem_sdiff.mp h
    rw [mem_free,not_le] at ht
    refine mem_union.mpr ?_
    rcases mem_union.mp hu with h1|h2
    · left
      rw [mem_free,shift_coord _ hs (by omega) ht (by omega)] at h1
      exact mem_Ico.mpr ⟨by unfold g;omega,ht⟩
    · right
      rw [mem_free] at h2
      apply mem_range.mpr
      by_contra! hg
      have hz : ((↑(e-t):Pt)).val=e-t := ZMod.val_natCast_of_lt (by omega)
      have heq : (slope i:Pt)*x-e = (slope i:Pt)*x-t-(↑(e-t):Pt) := by
        rw [Nat.cast_sub he]; ring
      unfold g at hg
      rw [heq,ZMod.val_sub (by omega),hz] at h2
      omega
  refine (card_le_card_of_injOn g hx (coord_inj (by omega : i < 12) t).injOn).trans
    ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,card_range]
  omega

lemma Good.shrink {F G : Finset Pt} {is : List ℕ} {f g : ℕ} (h : Good F is f)
    (hsub : G ⊆ F) (hl : (F \ G).card + g ≤ f) : Good G is g := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,fun i hi t => (card_le_card (sdiff_subset_sdiff hsub (Subset.rfl))).trans (hc i hi t),?_⟩
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma Good.drop {F : Finset Pt} {is : List ℕ} {i f : ℕ} (h : Good F (i::is) f)
    (t : ℕ) : Good (F ∩ free i t) is f := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,fun j hj u => (card_le_card (sdiff_subset_sdiff inter_subset_left
    Subset.rfl)).trans (hc j (List.mem_cons_of_mem _ hj) u),?_⟩
  have ha := hc i (by simp) t
  have hb := card_sdiff_add_card_inter F (free i t)
  rw [List.map_cons,List.sum_cons] at hs
  omega

lemma Good.trim {F : Finset Pt} {is : List ℕ} {i s t h fee : ℕ}
    (hg : Good (box F i s h) is (fee+(h-1))) (hi : i < 5) (hh : h < 64)
    (hs : s ≤ t) (ht : t < s+h) :
    Good (F ∩ free i t) is fee := by
  have hu : t ≤ s+h-1 := by omega
  have hl : s+h-1-s < 64 := by omega
  refine hg.shrink (inter_subset_inter (Subset.rfl) (free_middle hs hu hl)) ?_
  have hsub : box F i s h \ (F ∩ free i t) ⊆ (free i s ∪ free i (s+h-1)) \ free i t := by
    intro x hx
    simp only [box,mem_sdiff,mem_inter] at hx ⊢
    exact ⟨hx.1.2,fun he => hx.2 ⟨hx.1.1,he⟩⟩
  have := (card_le_card hsub).trans (free_loss hi hs hu hl)
  omega

lemma tail_bounds : ∀ i ∈ tail, 3 ≤ i ∧ i < 12 := by
  intro i hi
  simp [tail] at hi
  omega

lemma more_bounds {j : ℕ} (hj : j = 3 ∨ j = 4) :
    ∀ i ∈ j::tail, 3 ≤ i ∧ i < 12 := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · omega
  · exact tail_bounds _ h

lemma final_sound {w i : ℕ} {F : Finset Pt} (hw : Models w F) (hi : i < 5)
    (f n s a t : ℕ) (ok : finalRow w i f n s a = true) (hs : s ≤ t) (ht : t < 443) :
    Good (F ∩ free i t) tail f := by
  induction n generalizing s a with
  | zero => simp [finalRow] at ok;omega
  | succ n ih =>
    simp only [finalRow,show ¬443 ≤ s by omega,↓reduceIte,Bool.and_eq_true] at ok
    by_cases he : t < s + a % 64
    · exact (paid (hw.extend hi s (a % 64)) tail_bounds (by decide) ok.1).trim hi
        (Nat.mod_lt _ (by decide)) hs he
    · exact ih _ _ ok.2 (by omega)

lemma trim_zero {F : Finset Pt} {is : List ℕ} {i s t h : ℕ}
    (hg : Good (box F i s h) is (h-1)) (hi : i < 5) (hh : h < 64)
    (hs : s ≤ t) (ht : t < s+h) :
    Good (F ∩ free i t) is 0 :=
  Good.trim (fee := 0) (by simpa only [zero_add] using hg) hi hh hs ht

lemma middle_sound {w i j : ℕ} {F : Finset Pt} (hw : Models w F) (hi : i < 5)
    (hj : j = 3 ∨ j = 4) (n s a t u : ℕ) (ok : middleRow w i j n s a = true)
    (hs : s ≤ t) (ht : t < 443) (hu : u < 443) :
    Good ((F ∩ free i t) ∩ free j u) tail 0 := by
  induction n generalizing s a with
  | zero => simp [middleRow] at ok;omega
  | succ n ih =>
    simp only [middleRow,show ¬443 ≤ s by omega,↓reduceIte] at ok
    have hh : a % 64 < 64 := Nat.mod_lt _ (by decide)
    have hz := hw.extend hi s (a % 64)
    split at ok <;> rw [Bool.and_eq_true] at ok
    · by_cases he : t < s + a % 64
      · have hn : (j::tail).Nodup := by rcases hj with rfl|rfl <;> decide
        exact (trim_zero (paid hz (more_bounds hj) hn ok.1) hi hh hs he).drop u
      · exact ih _ _ ok.2 (by omega)
    · by_cases he : t < s + a % 64
      · have hg := final_sound hz (by omega : j < 5) _ _ _ _ u ok.1 (by omega) hu
        unfold box at hg
        rw [inter_right_comm] at hg ⊢
        exact trim_zero (F := F ∩ free j u) hg hi hh hs he
      · exact ih _ _ ok.2 (by omega)

lemma root_sound {w : ℕ} {F : Finset Pt} (hw : Models w F)
    (s a t u v : ℕ) (ok : rootTest w s a = true) (hs : s ≤ t) (he : t < s + step a)
    (hu : u < 443) (hv : v < 443) :
    Good (((F ∩ free 2 t) ∩ free 3 u) ∩ free 4 v) tail 0 := by
  have hh : step a < 64 := by unfold step;split <;> omega
  have hz := hw.extend (by decide : 2 < 5) s (step a)
  simp only [rootTest] at ok
  split at ok
  · have h : ∀ i ∈ 3::4::tail, 3 ≤ i ∧ i < 12 := by
      intro i hi
      simp [tail] at hi
      omega
    exact ((trim_zero (paid hz h (by decide) ok) (by decide) hh hs he).drop u).drop v
  · rename_i h
    have hstep : step a = 1 := ite_eq_right h
    rw [hstep] at he
    have heq : box F 2 s (step a) = F ∩ free 2 t := by
      rw [hstep,show t=s by omega]
      simp [box]
    rw [heq] at hz
    split at ok
    · exact middle_sound hz (by decide : 3 < 5) (Or.inr rfl) _ _ _ u v ok (by omega) hu hv
    · rw [inter_right_comm]
      exact middle_sound hz (by decide : 4 < 5) (Or.inl rfl) _ _ _ v u ok (by omega) hv hu

lemma normal (hall : ∀ j : ℕ, j ≤ 221 → Ticket j 0 443) (j t u v : ℕ)
    (hj : j ≤ 221) (ht : t < 443) (hu : u < 443) (hv : v < 443) :
    Good ((((free 0 0 ∩ free 1 (326+j)) ∩ free 2 t) ∩ free 3 u) ∩ free 4 v) tail 0 := by
  obtain ⟨s,a,hs,he,ok⟩ := hall j hj t (Nat.zero_le _) ht
  exact root_sound ((free_word (by decide : 0 < 5) 0).meet
    (free_word (by decide : 1 < 5) (326+j))) s a t u v ok hs he hu hv

-- Translating the board fixes the first phase. Reflection reverses
-- each length-43 interval about its midpoint, sending z to 42-z.
def move (d : Pt) (flip : Bool) (x : Pt) := if flip then d-x else x-d
def moveStart (d : Pt) (flip : Bool) (i : ℕ) (s : Pt) : Pt :=
  if flip then (slope i:Pt)*d - s - 42 else s - (slope i:Pt)*d

lemma reverse_interval (z : Pt) : 43 ≤ ((42:Pt)-z).val ↔ 43 ≤ z.val := by
  have small (v : Pt) (h : v.val < 43) : ((42:Pt)-v).val < 43 := by
    have hf : (42:Pt).val = 42 := by decide
    rw [ZMod.val_sub (by omega),hf]
    omega
  constructor
  · intro h
    by_contra! h'
    exact (not_lt.mpr h) (small z h')
  · intro h
    by_contra! h'
    have hh := small _ h'
    rw [sub_sub_cancel] at hh
    omega

lemma move_free (d : Pt) (flip : Bool) (i t s : ℕ) (x : Pt)
    (hs : (s:Pt) = moveStart d flip i (t:Pt)) :
    move d flip x ∈ free i s ↔ x ∈ free i t := by
  rw [mem_free,mem_free,hs]
  cases flip
  · simp only [move,moveStart,Bool.false_eq_true,↓reduceIte]
    rw [show (slope i:Pt)*(x-d)-(t-(slope i:Pt)*d) = (slope i:Pt)*x-t by ring]
  · simp only [move,moveStart,↓reduceIte]
    rw [show (slope i:Pt)*(d-x)-((slope i:Pt)*d-t-42) = 42-((slope i:Pt)*x-t) by ring,
      reverse_interval]

lemma pullback {F G : Finset Pt} {d : Pt} {flip : Bool}
    (hg : Good G tail 0) (hf : ∀ x, move d flip x ∈ G ↔ x ∈ F) : Good F tail 0 := by
  have hinj : Function.Injective (move d flip) := by
    intro x y h
    cases flip <;> simp [move] at h <;> exact h
  have hc : G.card ≤ F.card := by
    let back := fun x : Pt => if flip then d-x else x+d
    have hi : Function.LeftInverse (move d flip) back := by
      intro x
      cases flip <;> simp [move,back]
    refine card_le_card_of_injOn back ?_ hi.injective.injOn
    intro x hx
    exact (hf _).mp (by rw [hi x];exact hx)
  obtain ⟨c,hc',hs⟩ := hg
  refine ⟨c,?_,hs.trans_le hc⟩
  intro i hi t
  refine le_trans ?_ (hc' i hi (moveStart d flip i (t:Pt)).val)
  refine card_le_card_of_injOn (move d flip) ?_ hinj.injOn
  intro x hx
  rw [mem_coe,mem_sdiff, hf, move_free d flip i t _ _ (ZMod.natCast_zmod_val _)]
  exact mem_sdiff.mp hx

lemma center (a b : Pt) : ∃ d : Pt, ∃ flip : Bool, ∃ j : ℕ, j ≤ 221 ∧
    (↑(0:ℕ):Pt) = moveStart d flip 0 a ∧ (↑(326+j):Pt) = moveStart d flip 1 b := by
  let c := (revDir 0:Pt)*a
  let z := b-(slope 1:Pt)*c-326
  have hc : (slope 0:Pt)*c = a := by
    unfold c
    rw [← mul_assoc,mul_comm (slope 0:Pt),invSlope 0 (by decide),one_mul]
  by_cases h : z.val ≤ 221
  · refine ⟨c,false,z.val,h,?_,?_⟩
    · simp [moveStart,hc]
    · simp only [moveStart,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_ofNat,
        ZMod.natCast_zmod_val]
      unfold z
      ring
  · have hj : (-z).val ≤ 221 := by
      have hn : z ≠ 0 := by intro he;simp [he] at h
      let : NeZero z := ⟨hn⟩
      rw [ZMod.val_neg_of_ne_zero z]
      omega
    have hoff : (slope 1:Pt) * (revDir 0:Pt) * 42 - 42 = 326 + 326 := by decide +kernel
    refine ⟨c + (revDir 0:Pt)*42,true,(-z).val,hj,?_,?_⟩
    · simp only [moveStart,↓reduceIte,mul_add,hc, Nat.cast_zero]
      rw [← mul_assoc,mul_comm (slope 0:Pt),invSlope 0 (by decide),one_mul]
      ring
    · simp only [moveStart,↓reduceIte,Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_zmod_val]
      unfold z
      linear_combination -hoff

def rest (b : Fin 12 → Fin 443) : Finset Pt :=
  (((free 0 (b 0).val ∩ free 1 (b 1).val) ∩ free 2 (b 2).val) ∩
    free 3 (b 3).val) ∩ free 4 (b 4).val

lemma full (hall : ∀ j : ℕ, j ≤ 221 → Ticket j 0 443) (b : Fin 12 → Fin 443) :
    Good (rest b) tail 0 := by
  obtain ⟨d,r,j,hj,h0,h1⟩ := center (b 0).val (b 1).val
  let p (i : Fin 12) := moveStart d r i.val (b i).val
  refine pullback (d:=d) (flip:=r)
    (normal hall j (p 2).val (p 3).val (p 4).val hj
      (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)) ?_
  intro x
  simp only [rest,mem_inter]
  rw [move_free d r 0 _ _ x h0, move_free d r 1 _ _ x h1,
      move_free d r 2 (b 2).val _ x (ZMod.natCast_zmod_val (p 2)),
      move_free d r 3 (b 3).val _ x (ZMod.natCast_zmod_val (p 3)),
      move_free d r 4 (b 4).val _ x (ZMod.natCast_zmod_val (p 4))]

def window (i : Fin 12) (s : Fin 443) : Finset (Fin 443) :=
  let r := fun j : Fin 12 => [11,13,17,7,16,15,9,5,4,12,3,1].getD j.val 0
  univ.filter (fun x : Fin 443 => (r i * x.val + 443 - s.val) % 443 < 43)

def used (b : Fin 12 → Fin 443) : Finset (Fin 443) :=
  (univ.filter (fun i : Fin 12 => i.val < 5)).biUnion (fun i => window i (b i))

lemma window_iff (x : Fin 443) (i : Fin 12) (s : Fin 443) :
    x ∈ window i s ↔ (x.val:Pt) ∉ free i.val s.val := by
  have hd : ∀ j : Fin 12,
      [11,13,17,7,16,15,9,5,4,12,3,1].getD j.val 0 = slope j.val := by decide +kernel
  simp only [window,mem_filter,mem_univ,true_and,hd,mem_free,not_le]
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega : s.val ≤ slope i.val * x.val + 443),
    Nat.cast_add,Nat.cast_mul,show (↑(443:ℕ):Pt) = 0 by decide,add_zero]

lemma used_iff (b : Fin 12 → Fin 443) (x : Fin 443) :
    x ∉ used b ↔ (x.val:Pt) ∈ rest b := by
  have he : univ.filter (fun i : Fin 12 => i.val < 5) = {0,1,2,3,4} := by decide +kernel
  simp only [used,he,mem_biUnion,mem_insert,mem_singleton,rest,mem_inter,window_iff]
  constructor
  · intro h
    have hn (i : Fin 12) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
        (x.val:Pt) ∈ free i.val (b i).val :=
      by_contra fun hn => h ⟨i,hi,hn⟩
    exact ⟨⟨⟨⟨hn 0 (by decide),hn 1 (by decide)⟩,hn 2 (by decide)⟩,hn 3 (by decide)⟩,
      hn 4 (by decide)⟩
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ ⟨i,hi,h⟩
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact h h0
    · exact h h1
    · exact h h2
    · exact h h3
    · exact h h4

lemma rest_card (b : Fin 12 → Fin 443) : (used b).card + (rest b).card ≤ 443 := by
  have hc : (rest b).card ≤ (univ \ used b).card := by
    refine card_le_card_of_injOn (fun x : Pt => (⟨x.val,ZMod.val_lt x⟩:Fin 443)) ?_ ?_
    · intro x hx
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,(used_iff b _).mpr ?_⟩
      simpa only [mem_coe,ZMod.natCast_zmod_val] using hx
    · intro x _ y _ h
      exact ZMod.val_injective 443 (congrArg Fin.val h)
  have h := card_sdiff_add_card_eq_card (subset_univ (used b))
  rw [card_univ,Fintype.card_fin] at h
  omega

lemma remaining (b : Fin 12 → Fin 443) (hg : Good (rest b) tail 0) :
    let T := univ.filter (fun i : Fin 12 => 5 ≤ i.val)
    ∃ cap : Fin 12 → ℕ, (∀ i ∈ T, ∀ t : Fin 443, (window i t \ used b).card ≤ cap i) ∧
      (used b).card + ∑ i ∈ T, cap i < 443 := by
  obtain ⟨c,hc,hs⟩ := hg
  have he : univ.filter (fun i : Fin 12 => 5 ≤ i.val) = {5,6,7,8,9,10,11} := by decide +kernel
  refine ⟨fun i => c i.val,?_,?_⟩
  · intro i hi t
    have hm : i.val ∈ tail := by
      have h5 := (mem_filter.mp hi).2
      simp [tail]
      omega
    refine le_trans ?_ (hc i.val hm t.val)
    refine card_le_card_of_injOn (fun x : Fin 443 => (x.val:Pt)) ?_ ?_
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(used_iff b x).mp hb,(window_iff x i t).mp ha⟩
    · intro x _ y _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt y.isLt] at hv
      exact Fin.ext hv
  · have ha : ∑ i ∈ univ.filter (fun i : Fin 12 => 5 ≤ i.val), c i.val =
        (tail.map c).sum := by
      rw [he]
      simp [tail]
    rw [ha]
    have := rest_card b
    omega

end FiveGrid

theorem Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips : (by
  classical
  exact
    let r := fun i : Fin 12 => [11,13,17,7,16,15,9,5,4,12,3,1].getD i.val 0
    let strip := fun (i : Fin 12) (s : Fin 443) =>
      Finset.univ.filter (fun x : Fin 443 => (r i * x.val + 443 - s.val) % 443 < 43)
    ∀ b : Fin 12 → Fin 443, ∃ k : ℕ, k ≤ 5 ∧
      let U := (Finset.univ.filter (fun i : Fin 12 => i.val < k)).biUnion (fun i => strip i (b i))
      let T := Finset.univ.filter (fun i : Fin 12 => k ≤ i.val)
      ∃ cap : Fin 12 → ℕ, (∀ i ∈ T, ∀ t : Fin 443, (strip i t \ U).card ≤ cap i) ∧
        U.card + ∑ i ∈ T, cap i < 443) := by
  classical
  intro r strip b
  exact ⟨5,le_rfl, FiveGrid.remaining b (FiveGrid.full FiveGrid.rows b)⟩
