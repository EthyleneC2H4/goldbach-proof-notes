import RampCore
import RampSmall

namespace G018Ramp
open Finset G018Packed
noncomputable section

def od (d : ℕ) : ℝ := if d.Coprime 2 then mu d/d.totient else 0
def partialSum (m : ℕ) (x : ℝ) := ∑ d ∈ Icc 1 m, od d * Real.log (x/d)

lemma main_eq_odd (x : ℝ) : mainSum 2 x = partialSum ⌊x⌋₊ x := by
  simp only [mainSum,partialSum,od,sum_filter,ite_mul,zero_mul]

lemma iw_spec {d : ℕ} (hd : 0 < d) :
    |(iw d:ℝ)| ≤ 1000000 ∧ (iw d:ℝ) ≤ 1000000*od d := by
  rw [iw,od,count_correct]
  by_cases hh : d.Coprime 2
  · rw [ite_eq_left hh,ite_eq_left hh.gcd_eq_one]
    have ht := Nat.totient_pos.mpr hd
    have h : (0:ℤ)<d.totient := by exact_mod_cast ht
    have h1 : -1 ≤ ArithmeticFunction.moebius d ∧ ArithmeticFunction.moebius d ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with g|g|g <;> norm_num [g]
    constructor
    · rw [abs_le]
      constructor
      · exact_mod_cast (Int.le_ediv_iff_mul_le h).mpr (by omega :
          (-1000000:ℤ)*d.totient ≤ 1000000*ArithmeticFunction.moebius d)
      · exact_mod_cast (Int.ediv_le_iff_le_mul h).mpr (by omega :
          1000000*ArithmeticFunction.moebius d < 1000000*(d.totient:ℤ)+d.totient)
    · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      unfold mu
      exact_mod_cast Int.ediv_mul_le (1000000*ArithmeticFunction.moebius d) h.ne'
  · rw [ite_eq_right hh,ite_eq_right (show d.gcd 2 ≠ 1 from hh)];norm_num

theorem digit_term {m d : ℕ} (hu : m ≤ 2^20) (hd : 1 ≤ d) (he : d ≤ m) :
    (iw d:ℝ)*logK m - (iw d:ℝ)*logK d - 36000000 ≤
    1000000000000*(od d * Real.log ((m:ℝ)/d)) := by
  have hm := hd.trans he
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hq : (0:ℝ)<d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log ((m:ℝ)/d) := Real.log_nonneg ((one_le_div hq).mpr (by exact_mod_cast he))
  have h1 := logK_approx hm hu
  have h2 := logK_approx hd (he.trans hu)
  have h3 : |(logK m:ℝ)-logK d - 1000000*Real.log ((m:ℝ)/d)| ≤ 36 := by
    rw [Real.log_div hp.ne' hq.ne',abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  obtain ⟨h4,h5⟩ := iw_spec hd
  have h6 := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h6
  have h7 := mul_le_mul_of_nonneg_right h5 hl
  linarith only [(abs_le.mp h6).2,h7]

lemma pair_eq (m : ℕ) :
    scaledPair m =
      (∑ d ∈ Icc 1 m, iw d, ∑ d ∈ Icc 1 m, iw d * (logK d:ℤ)) := by
  induction m with
  | zero => simp [scaledPair]
  | succ n ih =>
    change ((scaledPair n).1 + iw (n+1),(scaledPair n).2 + iw (n+1) * logK (n+1)) = _
    rw [ih,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]

lemma passes_bound {n : ℕ} (hn : n ≤ 2^20) (h : passes n = true) :
    (127/125:ℝ) ≤ partialSum n n := by
  rw [passes,decide_eq_true_eq,pair_eq] at h
  have h0 := sum_le_sum (s:=Icc 1 n)
    (fun d hd => digit_term hn (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel,← Finset.mul_sum] at h0
  have he : (1016000000000:ℝ) + 36000000*n ≤
      (∑ d ∈ Icc 1 n,(iw d:ℝ)) * (logK n:ℝ) - (∑ d ∈ Icc 1 n, (iw d:ℝ)*logK d) := by
    have ht := (Int.cast_le (R:=ℝ)).mpr h
    dsimp only at ht
    push_cast at ht
    exact ht
  unfold partialSum
  linarith only [h0,he]

lemma all_pass {m : ℕ} (h : allOk m = true) :
    ∀ n, 4 ≤ n → n < m+4 → passes n = true := by
  induction m with
  | zero => intro n hn hu;omega
  | succ m ih =>
    change (allOk m && passes (4+m)) = true at h
    rw [Bool.and_eq_true] at h
    intro n hn hu
    by_cases hl : n=4+m
    · rw [hl];exact h.2
    · exact ih h.1 n hn (by omega)

lemma increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    partialSum n y - partialSum n x =
      (∑ d ∈ Icc 1 n, od d) * (Real.log y - Real.log x) := by
  rw [partialSum,partialSum,← sum_sub_distrib,Finset.sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have ht := (mem_Icc.mp hd).1
  have hh : (d:ℝ) ≠ 0 := by positivity
  rw [Real.log_div hx.ne' hh,Real.log_div hy.ne' hh]
  ring

lemma next_endpoint (n : ℕ) :
    partialSum (n+1) (↑(n+1:ℕ)) = partialSum n (↑(n+1:ℕ)) := by
  unfold partialSum
  rw [sum_Icc_succ_top (by omega),div_self (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0),
    Real.log_one,mul_zero,add_zero]

lemma between {x : ℝ} {n : ℕ} (hn : 0 < n) (hl : (n:ℝ) ≤ x) (hu : x ≤ (n+1:ℕ))
    (h1 : (127/125:ℝ) ≤ partialSum n n) (h2 : (127/125:ℝ) ≤ partialSum (n+1) (n+1:ℕ)) :
    (127/125:ℝ) ≤ partialSum n x := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx := h0.trans_le hl
  have ht : (0:ℝ) < (n+1:ℕ) := by positivity
  rcases le_total 0 (∑ d ∈ Icc 1 n, od d) with h|h
  · apply h1.trans
    rw [← sub_nonneg,increment h0 hx]
    exact mul_nonneg h (sub_nonneg.mpr (Real.log_le_log h0 hl))
  · rw [next_endpoint] at h2
    apply h2.trans
    rw [← sub_nonneg,increment ht hx]
    exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (Real.log_le_log hx hu))

theorem odd_all (checks : allOk 1277 = true) {x : ℝ} (hx : 4 ≤ x) :
    (127/125:ℝ) ≤ mainSum 2 x := by
  rcases lt_or_ge x 1280 with h|h
  · rw [main_eq_odd]
    have h1 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have h2 : ⌊x⌋₊ < 1280 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast h)
    refine between (by omega) (Nat.floor_le (by linarith))
      (by push_cast;exact (Nat.lt_floor_add_one _).le) ?_ ?_
    · exact passes_bound (by omega) (all_pass checks _ h1 (by omega))
    · exact passes_bound (by omega) (all_pass checks _ (by omega) (by omega))
  · exact universal_main (by decide) (by decide) h

lemma nonnegative_remove {p : ℕ} {w : ℕ → ℝ}
    (hp : p.Prime) (hw : 0 ≤ w p) (h : ∀ x, 0 ≤ moment w x) (x : ℝ) :
    0 ≤ moment (remove w p) x := by
  suffices ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → 0 ≤ moment (remove w p) y from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    rcases lt_or_ge y 1 with hh|hh
    · rw [moment_empty _ hh]
    have hn : 0 < n := by rw [← hy];exact Nat.le_floor (by exact_mod_cast hh)
    have h1 := ih (n/p) (Nat.div_lt_self hn hp.one_lt) (y/p) (by rw [Nat.floor_div_natCast,hy])
    have h2 := mul_nonneg (div_nonneg hw (Nat.cast_nonneg p)) h1
    have h3 := h y
    rw [remove_identity w hp] at h3
    linarith only [h2,h3]

theorem positive_exclusions {w : ℕ → ℝ} {S : Finset ℕ}
    (h : ∀ x, 0 ≤ moment w x) (hs : ∀ p ∈ S, p.Prime ∧ 0 ≤ w p) :
    ∀ x, moment w x ≤ moment (exclude w S) x := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    rw [show exclude w ∅ = w by ext i;simp [exclude]]
  | @insert p s hn ih =>
    have hl := ih (fun q hq => hs q (mem_insert_of_mem hq))
    obtain ⟨hp,hw⟩ := hs p (mem_insert_self _ _)
    have h₁ : exclude w (insert p s) = remove (exclude w s) p := by
      ext q
      by_cases h' : q=p <;> simp [h',exclude,remove]
    have h₂ : 0 ≤ exclude w s p := by simpa only [exclude,ite_eq_right hn] using hw
    have h₃ : ∀ y, 0 ≤ moment (exclude w s) y := fun y => (h y).trans (hl y)
    intro x
    rw [h₁]
    apply (hl x).trans
    rw [remove_identity (exclude w s) hp x]
    exact sub_le_self _ (mul_nonneg (div_nonneg h₂ (Nat.cast_nonneg _))
      (nonnegative_remove hp h₂ h₃ _))

lemma monotone_even {N : ℕ} (hN : 0 < N) (he : Even N) (x : ℝ) :
    mainSum 2 x ≤ mainSum N x := by
  let s := selected 2 x
  let w := remove (oddFactors s) 2
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p h
    exact ⟨(mem_filter.mp h).2.1,(mem_Icc.mp (mem_filter.mp h).1).1⟩
  have hh : 2 ∉ s := fun h => (lt_irrefl 2) (hs 2 h).2
  have hp : ∀ y : ℝ, 0 ≤ moment w y := nonnegative_remove Nat.prime_two
    (by simp [oddFactors,hh]) fun y => (odd_bounds hs y).1
  have hw : ∀ p ∈ N.primeFactors, p.Prime ∧ 0 ≤ w p := by
    intro p h
    have ht := (Nat.mem_primeFactors.mp h).1
    have ht' : (1:ℝ) < p := by exact_mod_cast ht.one_lt
    refine ⟨ht,?_⟩
    have hz : (0:ℝ) < p-1 := by linarith
    unfold w remove oddFactors
    split_ifs <;> positivity
  have h2 : scaledWeights 2 x = w := by
    ext p
    simp [scaledWeights, Nat.prime_two.primeFactors,exclude,w,s]
  have hn : scaledWeights N x = exclude w N.primeFactors := by
    ext p
    by_cases hp2 : p=2
    · subst p;simp [scaledWeights,exclude,w,remove]
    by_cases hm : p ∈ N.primeFactors
    · simp [scaledWeights,w,exclude,hp2,hm]
    have h1 : p ∈ selected 2 x ↔ p ∈ selected N x := by
      constructor
      · intro hh'
        have hpp := (hs _ hh').1
        exact mem_filter.mpr ⟨(mem_filter.mp hh').1,hpp,
          fun hd => hm (Nat.mem_primeFactors.mpr ⟨hpp,hd,hN.ne'⟩)⟩
      · intro h'
        obtain ⟨hm',ht,_⟩ := mem_filter.mp h'
        exact mem_filter.mpr ⟨hm',ht,fun hd => by
          have := Nat.le_of_dvd (by decide : 0<2) hd
          have := (mem_Icc.mp hm').1
          omega⟩
    simp [scaledWeights,w,exclude,hp2,hm,remove,oddFactors,s,h1]
  rw [main_eq (by decide : 0<2) (by decide),main_eq hN he,h2,hn]
  exact positive_exclusions hp hw x

theorem floor_uniform (checks : allOk 1277 = true) {N : ℕ} (hN : 0 < N) (he : Even N)
    {x : ℝ} (hx : 4 ≤ x) : (127/125:ℝ) ≤ mainSum N x :=
  (odd_all checks hx).trans (monotone_even hN he x)


theorem all_scales {N : ℕ} (hN : 0 < N) (he : Even N)
    {x : ℝ} (hx : 4 ≤ x) : (127/125:ℝ) ≤ mainSum N x :=
  floor_uniform little_full hN he hx

end
end G018Ramp
#print axioms G018Ramp.monotone_even
#print axioms G018Ramp.all_scales
