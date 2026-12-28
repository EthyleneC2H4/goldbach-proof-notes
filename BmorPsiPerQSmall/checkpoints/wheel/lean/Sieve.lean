import Atoms
import Mathlib.NumberTheory.Chebyshev
namespace G018Wheel
noncomputable section

def Progression (p m z : Nat) : Prop :=
  ∀ i, z.testBit i = true ↔ p ∣ i ∧ i < p*m

theorem Progression.extend {p m z j : Nat} (h : Progression p m z) (hj : j ≤ m) :
    Progression p (m+j) (z ||| (z <<< (p*j))) := by
  intro i
  have hm := Nat.mul_le_mul_left p hj
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, h, h, Nat.mul_add]
  have hd : p ∣ p*j := dvd_mul_right p j
  constructor
  · rintro (⟨d, le⟩|⟨le, d, lt⟩)
    · exact ⟨d, by omega⟩
    · exact ⟨by simpa [Nat.add_sub_of_le le] using dvd_add hd d, by omega⟩
  · rintro ⟨d, lt⟩
    by_cases lo : i < p*m
    · exact .inl ⟨d, lo⟩
    · exact .inr ⟨by omega, Nat.dvd_sub d hd, by omega⟩

theorem repeatWord_ok (p k : Nat) (hp : 0 < p) :
    Progression p (2^k) (repeatWord p k) := by
  induction k with
  | zero =>
    intro i
    change (1 : Nat).testBit i = true ↔ p ∣ i ∧ i < p*2^0
    have eo := Nat.testBit_two_pow (n:=0) (m:=i)
    simp only [pow_zero] at eo ⊢
    rw [eo, decide_eq_true_eq, Nat.mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _, hp⟩
    · rintro ⟨d, lt⟩
      by_contra hh
      exact (not_lt.mpr (Nat.le_of_dvd (by omega) d)) lt
  | succ k ih =>
    have g := ih.extend (j:=2^k) le_rfl
    rw [pow_succ, Nat.mul_two]
    change Progression p _ (repeatWord p k ||| (repeatWord p k <<< (p <<< k)))
    rwa [Nat.shiftLeft_eq p k]

theorem pattern_ok (p n : Nat) (hp : 0 < p) (hn : 0 < n) :
    Progression p n (pattern p n) := by
  have h := Nat.log2_self_le (by omega : n ≠ 0)
  have h' := Nat.lt_log2_self (n:=n)
  rw [pow_succ] at h'
  have hi := (repeatWord_ok p n.log2 hp).extend (j:=n-2^n.log2) (by omega)
  rw [Nat.add_sub_of_le h] at hi
  let x := repeatWord p n.log2
  change Progression p n (x ||| (x <<< (p * (n - (1 <<< n.log2)))))
  rwa [Nat.shiftLeft_eq 1 n.log2, Nat.one_mul]

theorem mask_ok (n i : Nat) : (M n).testBit i = decide (i < n) := by
  rw [M, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem strike_ok (s : Template) (hs : tag s = true) (u r i : Nat) (hi : i < Width) :
    (s.bits >>> ((u + r*s.inv)%s.p)).testBit i = true ↔ s.p ∣ 30*(u+i)+r := by
  simp only [tag, decide_eq_true_eq] at hs
  obtain ⟨hp, hb, he⟩ := hs
  have hp' : 0 < s.p := by omega
  have hr : s.p.Coprime 30 := by
    have h := ((Nat.mod_modEq (30*s.inv) s.p).gcd_eq).symm
    rw [he, Nat.gcd_one_left] at h
    exact (Nat.Coprime.of_dvd_right (dvd_mul_right 30 s.inv) (show Nat.Coprime s.p (30*s.inv) from
      (Nat.coprime_iff_gcd_eq_one.mpr h).symm))
  let t := ((u + r*s.inv)%s.p)
  have hlt : t+i < s.p * (Width/s.p+2) := by
    have hh := Nat.mod_lt (u+r*s.inv) hp'
    have he' := Nat.div_add_mod Width s.p
    have he'' := Nat.mod_lt Width hp'
    rw [Nat.mul_add]
    unfold t
    omega
  rw [Nat.testBit_shiftRight, ← s.stored, stripe, pattern_ok s.p (Width/s.p+2) hp' (by positivity), and_iff_left hlt]
  have h1 : (30*s.inv) ≡ 1 [MOD s.p] := by
    unfold Nat.ModEq
    rw [he,Nat.mod_eq_of_lt (by omega : 1 < s.p)]
  have h2 : 30*(t+i) ≡ 30*(u+i)+r [MOD s.p] := by
    apply (((Nat.mod_modEq (u+r*s.inv) s.p).add_right i).mul_left 30).trans
    convert (h1.mul_left r).add_left (30*(u+i)) using 1 <;> ring
  rw [← h2.dvd_iff (dvd_refl _)]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, hr.dvd_of_dvd_mul_left⟩

theorem product_ok (i : Nat) : product i = i.factorial := by
  induction i with
  | zero => rfl
  | succ k ih =>
    change (k+1)*product k = _
    rw [ih, Nat.factorial_succ]

theorem skip_ok {n : Nat} (h : skip n = true) : ¬ n.Prime := by
  intro hp
  have hlt := hp.two_le
  have hg := (hp.coprime_factorial_of_lt (show min 320 (n-1) < n by omega)).gcd_eq_one
  simp [skip, product_ok, hg] at h

theorem skips_ok {p a k : Nat} (h : skips a k = true) (ha : a ≤ p) (hb : p < a+k) :
    ¬ p.Prime := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (skips a k && skip (a+k)) = true at h
    rw [Bool.and_eq_true] at h
    rcases (show p < a+k ∨ p = a+k by omega) with hle|rfl
    · exact ih h.1 hle
    · exact skip_ok h.2

theorem every_tag {a b : Nat} {l : List Template}
    (hc : check b l a = true) : ∀ s ∈ l, tag s = true := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at hc
    intro s hs
    rcases List.mem_cons.mp hs with rfl|h
    · exact hc.1.1
    · exact ih hc.2 _ h

theorem every_prime {a b : Nat} {l : List Template} (hc : check b l a = true)
    (p : Nat) (hp : p.Prime) (ha : a ≤ p) (hb : p < b) :
    ∃ s ∈ l, s.p = p := by
  induction l generalizing a with
  | nil =>
    rw [check] at hc
    exact False.elim (skips_ok hc ha (by omega) hp)
  | cons t l ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at hc
    rcases lt_trichotomy p t.p with h|h|h
    · exact False.elim (skips_ok hc.1.2 ha (by omega) hp)
    · exact ⟨t, by simp, h.symm⟩
    · obtain ⟨s, hmem, hEq⟩ := ih hc.2 h
      exact ⟨s, .tail _ hmem, hEq⟩

def Ready (a b : Nat) (l : List (List Template)) : Prop :=
  (∀ s ∈ l.flatten, tag s = true) ∧
  (∀ p : Nat, p.Prime → a ≤ p → p < b → ∃ s ∈ l.flatten, s.p = p)

theorem Batch.ready {a b : Nat} (s : Batch a b) : Ready a b [s.entries] := by
  simp only [Ready, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact ⟨every_tag s.verified, every_prime s.verified⟩

theorem Ready.append {a b c : Nat} {l r : List (List Template)}
    (hl : Ready a b l) (hr : Ready b c r) : Ready a c (l ++ r) := by
  rw [Ready, List.flatten_append]
  constructor
  · intro s hs
    exact (List.mem_append.mp hs).elim (hl.1 s) (hr.1 s)
  · intro p hp ha hc
    rcases lt_or_ge p b with h|h
    · obtain ⟨t, ht, e⟩ := hl.2 p hp ha h
      exact ⟨t, List.mem_append_left _ ht, e⟩
    · obtain ⟨t, ht, e⟩ := hr.2 p hp h hc
      exact ⟨t, List.mem_append_right _ ht, e⟩

theorem scan_spec {u r i : Nat} (hi : i < Width) (l : List Template)
    (h : ∀ s ∈ l, tag s = true) :
    (scan u r l).testBit i = true ↔ ∃ s ∈ l, s.p ∣ 30*(u+i)+r := by
  induction l with
  | nil => simp [scan]
  | cons t l ih =>
    change (((t.bits >>> ((u+r*t.inv)%t.p)) ||| scan u r l) : Nat).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true,
      ih (fun s hs => h s (.tail _ hs)), strike_ok t (h t (.head _)) u r i hi]
    simp

theorem scanAll_spec {u r i : Nat} (hi : i < Width) (l : List (List Template))
    (h : ∀ s ∈ l.flatten, tag s = true) :
    (scanAll u r l).testBit i = true ↔ ∃ s ∈ l.flatten, s.p ∣ 30*(u+i)+r := by
  induction l with
  | nil => simp [scanAll]
  | cons t l ih =>
    rw [List.flatten_cons] at h ⊢
    change ((scan u r t ||| scanAll u r l) : Nat).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih (fun s hs => h s (List.mem_append_right _ hs)),
      scan_spec hi t (fun s hs => h s (List.mem_append_left _ hs))]
    simp [List.mem_append, or_and_right, exists_or]

def wheel (r : Nat) : Prop := r ∈ ([1,7,11,13,17,19,23,29] : List Nat)

theorem wheel_unit {r : Nat} (h : wheel r) : r.Coprime 30 := by
  unfold wheel at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem wheel_small {u r i : Nat} (h : wheel r) (hn : 1 < 30*(u+i)+r) :
    7 ≤ (30*(u+i)+r).minFac := by
  let n := 30*(u+i)+r
  have hc : n.Coprime 30 := by
    rw [show n = r+30*(u+i) by unfold n; omega, Nat.coprime_add_mul_left_left]; exact wheel_unit h
  have hp := Nat.minFac_prime (n:=n) (by unfold n;omega)
  have hd := Nat.minFac_dvd n
  have hn' := (Nat.Coprime.of_dvd_left hd hc)
  have haux : ∀ k < 7, k.Prime → ¬ k.Coprime 30 := by decide
  exact le_of_not_gt (fun hl => haux _ hl hp hn')


def PageSpec (u r z : Nat) : Prop :=
  ∀ i, z.testBit i = true ↔ i < Width ∧ (30*(u+i)+r).Prime

theorem page_ok {u r b : Nat} {l : List (List Template)} (hs : Ready 7 b l)
    (hu : 3500 ≤ u) (hb : 30*(u+Width) ≤ b^2) (hr : wheel r) :
    PageSpec u r (page u r l) := by
  intro i
  have hu' : r < 30 := by
    simp only [wheel, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  let n := 30*(u+i)+r
  have hn : bound < n := by unfold bound n; omega
  have hn1 : 1 < n := by unfold n; omega
  rw [page, Nat.testBit_xor, Nat.testBit_and, mask_ok]
  by_cases hi : i < Width
  · have he : (scanAll u r l).testBit i = true ↔ ¬ n.Prime := by
      rw [scanAll_spec hi l hs.1]
      constructor
      · rintro ⟨s, hmem, hd⟩ hp
        have htag := hs.1 s hmem
        simp only [tag, decide_eq_true_eq] at htag
        rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> omega
      · intro hp
        have hmin := Nat.minFac_sq_le_self (by omega) hp
        have hn' : n < b^2 := by unfold n; omega
        have hmin' : n.minFac < b := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left h 2
          omega
        obtain ⟨s, hm, hEq⟩ := hs.2 _ (Nat.minFac_prime (by omega : n ≠ 1))
          (wheel_small hr hn1) hmin'
        exact ⟨s, hm, by rw [hEq]; exact Nat.minFac_dvd n⟩
    simpa [hi, n] using not_congr he
  · simp [hi]

theorem page_at {k r b : Nat} {l : List (List Template)} (hs : Ready 7 b l)
    (hb : 30*(offset k+Width) ≤ b^2) (hr : wheel r) :
    PageSpec (offset k) r (page (offset k) r l) :=
  page_ok hs (by unfold offset; omega) hb hr

end
end G018Wheel
#print axioms G018Wheel.page_at
