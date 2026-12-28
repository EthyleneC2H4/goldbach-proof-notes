import Conjectures.Goldbach.BmorPsiPerQSmall.Clockwork
import Conjectures.Goldbach.BmorPsiPerQSmall.Seeds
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
    (s.bits >>> ((u + r*s.inv) % s.p)).testBit i = true ↔ s.p ∣ 30*(u+i)+r := by
  simp only [tag, decide_eq_true_eq] at hs
  obtain ⟨hp, hb, he⟩ := hs
  have hp' : 0 < s.p := by omega
  have hr : s.p.Coprime 30 := by
    have h := ((Nat.mod_modEq (30*s.inv) s.p).gcd_eq).symm
    rw [he, Nat.gcd_one_left] at h
    exact (Nat.Coprime.of_dvd_right (dvd_mul_right 30 s.inv) (show Nat.Coprime s.p (30*s.inv) from
      (Nat.coprime_iff_gcd_eq_one.mpr h).symm))
  let t := ((u + r*s.inv) % s.p)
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
    change (((t.bits >>> ((u+r*t.inv) % t.p)) ||| scan u r l) : Nat).testBit i = true ↔ _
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
/- Formal connection of each cached word to all of its prime flags.
   Written with OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section

def allR : List Nat := [1,7,11,13,17,19,23,29]
def Bands (k : Nat) (xs : List (Nat × Nat)) : Prop :=
  xs.map Prod.fst = allR ∧ ∀ x ∈ xs, PageSpec (offset k) x.1 x.2
abbrev Chart (k : Nat) := {xs : List (Nat × Nat) // Bands k xs}

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def chart (k : Nat) {b : Nat} {l : List (List Template)} (hs : Ready 7 b l)
    (hb : 30*(offset k+Width) ≤ b^2)
    (z1 : Subtype (fun z => page (offset k) 1 l = z))
    (z7 : Subtype (fun z => page (offset k) 7 l = z))
    (z11 : Subtype (fun z => page (offset k) 11 l = z))
    (z13 : Subtype (fun z => page (offset k) 13 l = z))
    (z17 : Subtype (fun z => page (offset k) 17 l = z))
    (z19 : Subtype (fun z => page (offset k) 19 l = z))
    (z23 : Subtype (fun z => page (offset k) 23 l = z))
    (z29 : Subtype (fun z => page (offset k) 29 l = z))
    : Chart k := by
  refine ⟨[(1, z1.val),(7, z7.val),(11, z11.val),(13, z13.val),(17, z17.val),(19, z19.val),(23, z23.val),(29, z29.val)], rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change PageSpec _ 1 z1.val
    rw [← z1.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 7 z7.val
    rw [← z7.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 11 z11.val
    rw [← z11.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 13 z13.val
    rw [← z13.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 17 z17.val
    rw [← z17.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 19 z19.val
    rw [← z19.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 23 z23.val
    rw [← z23.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 29 z29.val
    rw [← z29.property]
    exact page_at hs hb (by unfold wheel; decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds1 : Ready 7 740 packs1 :=
  batch00.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds2 : Ready 7 1638 packs2 :=
  seeds1.append batch01.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds3 : Ready 7 2672 packs3 :=
  seeds2.append batch02.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds4 : Ready 7 3692 packs4 :=
  seeds3.append batch03.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds5 : Ready 7 4788 packs5 :=
  seeds4.append batch04.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds6 : Ready 7 5862 packs6 :=
  seeds5.append batch05.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds7 : Ready 7 6992 packs7 :=
  seeds6.append batch06.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds8 : Ready 7 8180 packs8 :=
  seeds7.append batch07.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds9 : Ready 7 9338 packs9 :=
  seeds8.append batch08.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds10 : Ready 7 10488 packs10 :=
  seeds9.append batch09.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds11 : Ready 7 11780 packs11 :=
  seeds10.append batch10.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds12 : Ready 7 12920 packs12 :=
  seeds11.append batch11.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds13 : Ready 7 14160 packs13 :=
  seeds12.append batch12.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds14 : Ready 7 15362 packs14 :=
  seeds13.append batch13.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds15 : Ready 7 16632 packs15 :=
  seeds14.append batch14.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds16 : Ready 7 17904 packs16 :=
  seeds15.append batch15.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds17 : Ready 7 19214 packs17 :=
  seeds16.append batch16.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds18 : Ready 7 20412 packs18 :=
  seeds17.append batch17.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds19 : Ready 7 21702 packs19 :=
  seeds18.append batch18.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds20 : Ready 7 22974 packs20 :=
  seeds19.append batch19.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds21 : Ready 7 24180 packs21 :=
  seeds20.append batch20.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds22 : Ready 7 25602 packs22 :=
  seeds21.append batch21.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds23 : Ready 7 26864 packs23 :=
  seeds22.append batch22.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds24 : Ready 7 28212 packs24 :=
  seeds23.append batch23.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds25 : Ready 7 29484 packs25 :=
  seeds24.append batch24.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds26 : Ready 7 30882 packs26 :=
  seeds25.append batch25.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds27 : Ready 7 32252 packs27 :=
  seeds26.append batch26.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds28 : Ready 7 33504 packs28 :=
  seeds27.append batch27.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds29 : Ready 7 34782 packs29 :=
  seeds28.append batch28.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds30 : Ready 7 36210 packs30 :=
  seeds29.append batch29.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds31 : Ready 7 37512 packs31 :=
  seeds30.append batch30.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds32 : Ready 7 38918 packs32 :=
  seeds31.append batch31.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds33 : Ready 7 40242 packs33 :=
  seeds32.append batch32.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds34 : Ready 7 41628 packs34 :=
  seeds33.append batch33.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds35 : Ready 7 42864 packs35 :=
  seeds34.append batch34.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds36 : Ready 7 44282 packs36 :=
  seeds35.append batch35.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds37 : Ready 7 45752 packs37 :=
  seeds36.append batch36.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds38 : Ready 7 47162 packs38 :=
  seeds37.append batch37.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds39 : Ready 7 48542 packs39 :=
  seeds38.append batch38.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds40 : Ready 7 49892 packs40 :=
  seeds39.append batch39.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds41 : Ready 7 51342 packs41 :=
  seeds40.append batch40.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds42 : Ready 7 52698 packs42 :=
  seeds41.append batch41.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds43 : Ready 7 54084 packs43 :=
  seeds42.append batch42.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds44 : Ready 7 55530 packs44 :=
  seeds43.append batch43.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds45 : Ready 7 56828 packs45 :=
  seeds44.append batch44.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds46 : Ready 7 58172 packs46 :=
  seeds45.append batch45.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds47 : Ready 7 59540 packs47 :=
  seeds46.append batch46.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds48 : Ready 7 61008 packs48 :=
  seeds47.append batch47.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds49 : Ready 7 62498 packs49 :=
  seeds48.append batch48.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds50 : Ready 7 63842 packs50 :=
  seeds49.append batch49.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds51 : Ready 7 65394 packs51 :=
  seeds50.append batch50.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds52 : Ready 7 66822 packs52 :=
  seeds51.append batch51.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds53 : Ready 7 68172 packs53 :=
  seeds52.append batch52.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds54 : Ready 7 69762 packs54 :=
  seeds53.append batch53.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds55 : Ready 7 71144 packs55 :=
  seeds54.append batch54.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds56 : Ready 7 72494 packs56 :=
  seeds55.append batch55.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds57 : Ready 7 73962 packs57 :=
  seeds56.append batch56.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds58 : Ready 7 75378 packs58 :=
  seeds57.append batch57.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds59 : Ready 7 76838 packs59 :=
  seeds58.append batch58.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds60 : Ready 7 78234 packs60 :=
  seeds59.append batch59.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds61 : Ready 7 79758 packs61 :=
  seeds60.append batch60.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds62 : Ready 7 81098 packs62 :=
  seeds61.append batch61.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds63 : Ready 7 82530 packs63 :=
  seeds62.append batch62.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds64 : Ready 7 84060 packs64 :=
  seeds63.append batch63.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds65 : Ready 7 85518 packs65 :=
  seeds64.append batch64.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds66 : Ready 7 87012 packs66 :=
  seeds65.append batch65.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds67 : Ready 7 88524 packs67 :=
  seeds66.append batch66.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds68 : Ready 7 89924 packs68 :=
  seeds67.append batch67.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds69 : Ready 7 91374 packs69 :=
  seeds68.append batch68.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds70 : Ready 7 92780 packs70 :=
  seeds69.append batch69.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds71 : Ready 7 94262 packs71 :=
  seeds70.append batch70.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds72 : Ready 7 95630 packs72 :=
  seeds71.append batch71.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds73 : Ready 7 97152 packs73 :=
  seeds72.append batch72.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds74 : Ready 7 98712 packs74 :=
  seeds73.append batch73.ready
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem seeds75 : Ready 7 100101 packs75 :=
  seeds74.append batch74.ready
end
end G018Wheel
/-! Arithmetic progression histograms for the shifted wheel. OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section
open Finset

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by
  cases x <;> rfl

theorem pow2_eq (k : Nat) : pow2 k = 2^k := by
  change (1 : ℕ) <<< k = _
  rw [Nat.shiftLeft_eq, one_mul]

theorem M_eq (k : Nat) : M k = 2^k-1 := by
  rw [M, Nat.shiftLeft_eq, one_mul]

def tiles (w n : Nat) (f : Nat → Nat) := ∑ i ∈ range n, f i * (2^w)^i

variable {w n k i j : Nat} {f g : Nat → Nat}

theorem tiles_succ (w n : Nat) (f : Nat → Nat) :
    tiles w (n+1) f = tiles w n f + f n * (2^w)^n :=
  sum_range_succ _ _

theorem tiles_add (w n : Nat) (f g : Nat → Nat) :
    tiles w n f + tiles w n g = tiles w n (fun i => f i + g i) := by
  simp only [tiles,add_mul,sum_add_distrib]

theorem tiles_mul (w n : Nat) (f : Nat → Nat) (a : Nat) :
    a * tiles w n f = tiles w n (fun i => a * f i) := by
  simp only [tiles,Finset.mul_sum,mul_assoc]

theorem tiles_congr (h : ∀ i < n, f i = g i) : tiles w n f = tiles w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem tiles_small (h : ∀ i < n, f i < 2^w) : tiles w n f < (2^w)^n := by
  induction n with
  | zero => simp [tiles]
  | succ n ih =>
    rw [tiles_succ,pow_succ]
    calc
      _ < (2^w)^n+f n*(2^w)^n :=
        Nat.add_lt_add_right (ih (fun i hi => h i (by omega))) _
      _ = (2^w)^n*(f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem tiles_mod (h : ∀ i < n, f i < 2^w) (hk : k ≤ n) :
    tiles w n f % (2^w)^k = tiles w k f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : tiles w (k+m) f = tiles w k f + tiles w m (fun i => f (k+i)) * (2^w)^k := by
    unfold tiles
    rw [sum_range_add,sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (tiles_small (fun i hi => h i (by omega)))]

theorem tiles_digit (h : ∀ i < n, f i < 2^w) (hi : i < n) :
    tiles w n f / (2^w)^i % 2^w = f i := by
  rw [← Nat.mod_mul_right_div_self,← pow_succ,tiles_mod h (show i+1 ≤ n from hi),tiles_succ,
    Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (tiles_small (fun k (hk : k < i) => h k (by omega))),zero_add]

theorem tiles_bit (h : ∀ i < n, f i < 2^w) (hi : i < n) (hj : j < w) :
    (tiles w n f).testBit (w*i+j) = (f i).testBit j := by
  rw [add_comm, Nat.testBit_add,pow_mul]
  have hd := tiles_digit h hi
  have ht := congrArg (fun x : Nat => x.testBit j) hd
  rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] at ht
  exact ht

theorem tile_cases (hw : 0 < w) (h : ∀ i < n, f i < 2^w) (k : Nat) :
    (tiles w n f).testBit k = (decide (k/w < n) && (f (k/w)).testBit (k % w)) := by
  by_cases hi : k/w < n
  · rw [decide_eq_true hi,Bool.true_and, ← tiles_bit h hi (Nat.mod_lt k hw),Nat.div_add_mod]
  · rw [decide_eq_false hi,Bool.false_and]
    have hs := tiles_small h
    rw [← pow_mul] at hs
    rw [Nat.div_lt_iff_lt_mul hw,mul_comm n w] at hi
    exact Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tiles_full (w n : Nat) :
    tiles w n (fun _ => M w) = M (w*n) := by
  induction n with
  | zero => simp [tiles,M_eq]
  | succ n ih =>
    rw [tiles_succ,ih,M_eq,M_eq,M_eq,Nat.mul_succ,pow_add,pow_mul]
    have h : 0 < 2^w := by positivity
    have h' : 0 < (2^w)^n := by positivity
    rw [Nat.sub_mul,one_mul,Nat.mul_comm (2^w) ((2^w)^n)]
    have hz := Nat.mul_le_mul_left ((2^w)^n) h
    omega

theorem tiles_ones (hw : 0 < w) (n : Nat) :
    M (w*n) / M w = tiles w n (fun _ => 1) := by
  have hm : 0 < M w := by
    rw [M_eq]
    have hl := Nat.lt_two_pow_self (n:=w)
    omega
  have he : M (w*n) = M w * tiles w n (fun _ => 1) := by
    rw [tiles_mul]
    simpa using (tiles_full w n).symm
  rw [he,Nat.mul_div_cancel_left _ hm]

theorem bars_eq {e : Nat} (hk : 0 < k) (he : 0 < e) :
    bars k e = tiles (k*e) (280000/(k*e)+1) (fun _ => M k) := by
  change M (k*e*(280000/(k*e)+1)) / M (k*e) * M k = _
  rw [tiles_ones (Nat.mul_pos hk he),mul_comm,tiles_mul]
  simp

theorem bar_bit {e : Nat} (hk : 0 < k) (he : 0 < e)
    (hi : k*i < 280000) (hj : j < k) :
    (bars k e).testBit (k*i+j) = decide (i % e = 0) := by
  have hke := Nat.mul_pos hk he
  have hmid : k*(i % e)+j < k*e := by
    have hh := Nat.mul_le_mul_left k (show i % e+1 ≤ e from Nat.mod_lt _ he)
    rw [Nat.mul_succ] at hh
    omega
  have ha : i/e < 280000/(k*e)+1 := by
    have hi' : k*i/(k*e) ≤ 280000/(k*e) := Nat.div_le_div_right (Nat.le_of_lt hi)
    rw [Nat.mul_div_mul_left _ _ hk] at hi'
    omega
  have hp : M k < 2^(k*e) := by
    have hz := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ k*e from
      Nat.le_mul_of_pos_right _ he)
    rw [M_eq]
    have hg : 0 < 2^k := by positivity
    omega
  have eq : k*i+j = k*e*(i/e)+(k*(i % e)+j) := by
    rw [← add_assoc,mul_assoc,← mul_add,Nat.div_add_mod]
  rw [bars_eq hk he,eq,tiles_bit (fun _ _ => hp) ha hmid,M_eq,Nat.testBit_two_pow_sub_one]
  apply decide_eq_decide.mpr
  constructor
  · intro ht
    by_contra hne
    have ht' := Nat.le_mul_of_pos_right k (show 0 < i % e by omega)
    omega
  · intro h
    simpa [h] using hj

theorem bars_select {e : Nat} (hk : 0 < k) (he : 0 < e)
    (hn : k*n ≤ 280000) (h : ∀ i < n, f i < 2^k) :
    (tiles k n f &&& bars k e) = tiles k n (fun i => if i % e = 0 then f i else 0) := by
  have hh : ∀ i < n, (if i % e = 0 then f i else 0) < 2^k := by
    intro i hi
    split
    · exact h i hi
    · exact Nat.two_pow_pos _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,tile_cases hk h, tile_cases hk hh]
  by_cases hi : t/k < n
  · have hlt := (Nat.mul_lt_mul_of_pos_left hi hk).trans_le hn
    have heq := bar_bit hk he hlt (Nat.mod_lt t hk)
    rw [Nat.div_add_mod] at heq
    rw [heq]
    by_cases h0 : t/k % e = 0 <;> simp [h0]
  · simp [hi]

def atoms (k : Nat) (S : Finset Nat) (p : Nat → Nat) := ∑ i ∈ S, 2^(k*p i)
def freq (S : Finset Nat) (p : Nat → Nat) (i : Nat) := (S.filter fun a => p a = i).card

theorem atoms_tiles {S : Finset Nat} {p : Nat → Nat} (hp : ∀ i ∈ S, p i < n) :
    atoms k S p = tiles k n (freq S p) := by
  unfold atoms
  rw [← Finset.sum_fiberwise_of_maps_to (g:=p) (t:=range n)
    (fun i hi => mem_range.mpr (hp i hi))]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _a ∈ S with p _a = i, (2^k)^i := by
      refine sum_congr rfl fun a ha => ?_
      rw [pow_mul, (mem_filter.mp ha).2]
    _ = _ := by rw [sum_const,smul_eq_mul]; rfl

theorem atom_select {S : Finset Nat} {p : Nat → Nat} {e : Nat}
    (hk : 0 < k) (he : 0 < e)
    (hp : ∀ i ∈ S, k*p i+k ≤ 280000)
    (hf : ∀ i, freq S p i < 2^k) :
    (atoms k S p &&& bars k e) = atoms k (S.filter fun a => p a % e = 0) p := by
  let n := 280000/k
  have hn : k*n ≤ 280000 := Nat.mul_div_le _ _
  have h : ∀ i ∈ S, p i < n := by
    intro i hi
    apply Nat.le_div_iff_mul_le hk |>.mpr
    rw [Nat.succ_mul,mul_comm (p i)]
    exact hp i hi
  rw [atoms_tiles h,bars_select hk he hn (fun i _ => hf i),
    atoms_tiles (n:=n) (fun a ha => h a (mem_filter.mp ha).1)]
  refine tiles_congr fun i _ => ?_
  unfold freq
  rw [filter_filter]
  by_cases hi : i % e = 0
  · rw [ite_eq_left hi]
    congr 1
    ext a
    simp only [mem_filter]
    exact ⟨fun ⟨ha,hp'⟩ => ⟨ha,by rw [hp']; exact hi,hp'⟩,
      fun ⟨ha,_,hp'⟩ => ⟨ha,hp'⟩⟩
  · rw [ite_eq_right hi,eq_comm,card_eq_zero,filter_eq_empty_iff]
    exact fun a _ ⟨h₀,h₁⟩ => hi (h₁ ▸ h₀)

theorem atom_shift (k d j : Nat) (S : Finset Nat) (p : Nat → Nat) :
    atoms k S p <<< (k*j*d) = atoms k S (fun i => p i + j*d) := by
  rw [Nat.shiftLeft_eq,atoms, sum_mul]
  exact sum_congr rfl fun i _ => by rw [← pow_add,mul_assoc k j,← Nat.mul_add]

variable {e d s : Nat}

theorem hop_injective (hc : e.Coprime d) {p j t : Nat} (hj : j < e) (ht : t < e)
    (h : (p+j*d) % e = (p+t*d) % e) : j = t := by
  have hm : p+j*d ≡ p+t*d [MOD e] := h
  have ha := hm.add_left_cancel'
  have hb : d*j ≡ d*t [MOD e] := by rw [mul_comm d j,mul_comm d t];exact ha
  exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hb).eq_of_lt_of_lt hj ht

theorem hop_exists (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    ∃ j < e, (p+j*d) % e = 0 := by
  let f : Fin e → Fin e := fun j => ⟨(p+j.val*d) % e, Nat.mod_lt _ he⟩
  have hf : Function.Injective f := fun a b h => Fin.ext
    (hop_injective (p:=p) hc a.isLt b.isLt (congrArg Fin.val h))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨0,he⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

def hop (e d p : Nat) := if h : ∃ j < e, (p+j*d) % e = 0 then h.choose else 0
def slot (e d p : Nat) := (p+hop e d p*d)/e

theorem hop_spec (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    hop e d p < e ∧ (p+hop e d p*d) % e = 0 := by
  have h := hop_exists he hc p
  rw [hop,dite_eq_left h]
  exact h.choose_spec

theorem slot_spec (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    e*slot e d p = p+hop e d p*d :=
  Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (hop_spec he hc p).2)

theorem slot_unique (he : 0 < e) (hc : e.Coprime d) {p r : Nat} (hj : j < e)
    (hr : e*r = p+j*d) : slot e d p = r := by
  have h := hop_spec he hc p
  have hj' : hop e d p = j := hop_injective (p:=p) hc h.1 hj (by rw [h.2,← hr,Nat.mul_mod_right])
  apply Nat.eq_of_mul_eq_mul_left he
  rw [slot_spec he hc,hj',hr]

theorem slot_mul (hk : 0 < k) (he : 0 < e) (ha : k.Coprime d) (hb : e.Coprime d)
    (p : Nat) : slot (k*e) d p = slot e d (slot k d p) := by
  have hj := (hop_spec hk ha p).1
  have ht := (hop_spec he hb (slot k d p)).1
  have hm := Nat.mul_le_mul_left k ht
  rw [Nat.mul_succ] at hm
  apply slot_unique (j:= hop k d p + k*hop e d (slot k d p)) (Nat.mul_pos hk he)
    (ha.mul_left hb) (by omega)
  rw [Nat.mul_assoc k e, slot_spec he hb, Nat.mul_add k, slot_spec hk ha]
  ring

theorem slot_freq (hk : 0 < k) (hc : k.Coprime d) (S : Finset Nat) (s d' i : Nat) :
    freq S (fun a => slot k d (a+s)+d') i ≤ k := by
  rw [freq]
  refine le_trans ?_ (le_of_eq (card_range k))
  apply card_le_card_of_injOn (fun a => hop k d (a+s))
  · exact fun a _ => mem_range.mpr (hop_spec hk hc _).1
  · intro a ha b hb he
    have heq : hop k d (a+s) = hop k d (b+s) := he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hslot : slot k d (a+s) = slot k d (b+s) := Nat.add_right_cancel (ha'.trans hb'.symm)
    have e1 := slot_spec hk hc (a+s)
    rw [heq,hslot,slot_spec hk hc] at e1
    omega

theorem fragments_sum (k d e z m : Nat) :
    fragments k d z m e = ∑ j ∈ range e, ((z <<< (k*j*d)) &&& m) := by
  induction e with
  | zero => simp [fragments]
  | succ e ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem frag_bound (hk : 0 < k) (hc : k.Coprime d) (hs : s < d)
    (hi : i < Width) (hj : j < e) :
    k*(slot k d (i+s)+j*d)+k ≤ Width + k*e*d + k := by
  rw [Nat.mul_add, slot_spec hk hc,← Nat.mul_assoc k j]
  have hp := (hop_spec hk hc (i+s)).1
  have ha := Nat.mul_le_mul_left k hj
  rw [Nat.mul_succ] at ha
  have hb := Nat.mul_le_mul_right d (show hop k d (i+s)+1+k*j ≤ k*e by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hb
  omega

theorem fragments_ok {S : Finset Nat} (hS : ∀ i ∈ S, i < Width)
    (hk : 0 < k) (he : 0 < e) (hc : k.Coprime d) (hd : e.Coprime d) (hs : s < d)
    (hsize : Width + k*e*d+k ≤ 280000) :
    fragments k d (atoms k S fun i => slot k d (i+s)) (bars k e) e =
      atoms (k*e) S (fun i => slot (k*e) d (i+s)) := by
  let p (i : Nat) := slot k d (i+s)
  rw [fragments_sum]
  calc
    _ = ∑ j ∈ range e, ∑ i ∈ S,
        if (p i+j*d) % e = 0 then 2^(k*(p i+j*d)) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [atom_shift,atom_select hk he _ _,atoms,sum_filter]
      · intro i hi
        exact (frag_bound hk hc hs (hS i hi) (mem_range.mp hj)).trans hsize
      · intro i
        exact (slot_freq hk hc S s (j*d) i).trans_lt Nat.lt_two_pow_self
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hh := hop_spec he hd (p i)
      rw [sum_eq_single (hop e d (p i))]
      · dsimp only
        rw [ite_eq_left hh.2,slot_mul hk he hc hd,Nat.mul_assoc,slot_spec he hd]
      · intro j hj hne
        exact ite_eq_right (fun h => hne (hop_injective (p:=p i) hd (mem_range.mp hj) hh.1
          (h.trans hh.2.symm)))
      · exact fun hn => False.elim (hn (mem_range.mpr hh.1))

theorem widen_ok {S : Finset Nat} (hS : ∀ i ∈ S, i < Width)
    (he : 0 < e) (hd : e.Coprime d) (hs : s < d)
    (hn : Width + e^n*d+e^n ≤ 280000) :
    widen d e (atoms 1 S (fun i => i+s)) n =
      atoms (e^n) S (fun i => slot (e^n) d (i+s)) := by
  induction n with
  | zero =>
    have heq : ∀ i, slot 1 d i = i := fun i =>
      slot_unique (j:=0) (by decide) (by simp) (by decide) (by simp)
    simp [heq, widen]
  | succ n ih =>
    rw [pow_succ] at hn ⊢
    have ha := Nat.le_mul_of_pos_right (e^n) he
    have hb := Nat.mul_le_mul_right d ha
    change (force (widen d e _ n) fun x =>
      force (bars (e^n) e) fun m => fragments (e^n) d x m e) = _
    rw [force_eq,force_eq,ih (by omega)]
    exact fragments_ok hS (pow_pos he n) he (hd.pow_left n) hd hs (by omega)

def band (u r : Nat) := (range Width).filter (fun i => (30*(u+i)+r).Prime)

theorem band_lt {u r a : Nat} (ha : a ∈ band u r) : a < Width :=
  mem_range.mp (mem_filter.mp ha).1

theorem band_word {z u r : Nat} (h : PageSpec u r z) (s : Nat) :
    z <<< s = atoms 1 (band u r) (fun i => i+s) := by
  have he : z = tiles 1 Width (fun i => if i ∈ band u r then 1 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hsmall : ∀ i < Width, (if i ∈ band u r then 1 else 0) < 2^1 := by
      intro a _
      split <;> decide
    rw [tile_cases (by decide) hsmall]
    apply Bool.eq_iff_iff.mpr
    rw [h i, Bool.and_eq_true,decide_eq_true_eq,Nat.div_one,Nat.mod_one,Nat.testBit_zero]
    by_cases hi : i ∈ band u r
    · have hh := mem_filter.mp hi
      simp [hi,mem_range.mp hh.1,hh.2]
    · rw [ite_eq_right hi]
      simpa [band] using hi
  rw [Nat.shiftLeft_eq,he,tiles,sum_mul]
  conv_rhs => unfold atoms band; rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hpr : (30*(u+i)+r).Prime
  · have hm : i ∈ band u r := mem_filter.mpr ⟨hi,hpr⟩
    simp [hm,hpr,pow_add]
  · have hm : i ∉ band u r := by simp [band,hpr]
    simp [hm,hpr]

-- Structural hypotheses checked for each profile.
structure Sound (c : Cfg) : Prop where
  qlo : 3 ≤ c.q
  qhi : c.q ≤ 105
  gp : 0 < c.g
  gd : c.g ∣ 30
  gq : c.g*c.d = c.q
  dp : 0 < c.d
  dhi : c.d ≤ 105
  blt : c.b < c.g
  inv : (30/c.g)*c.v ≡ 1 [MOD c.d]
  ep : 0 < c.e
  ed : c.e.Coprime c.d
  wlo : 64 ≤ c.w
  whi : c.w ≤ 125
  hp : 0 < c.h
  bh : c.B ∣ c.h
  phi : c.φ = c.q.totient

def pos (c : Cfg) (u n : Nat) :=
  slot c.w c.d (n/30-u+c.phase u (n % 30))

def bandValue (c : Cfg) (u r : Nat) :=
  if r % c.g = c.b then atoms c.w (band u r) (fun i => slot c.w c.d (i+c.phase u r)) else 0

theorem chartSum_ok {c : Cfg} (hc : Sound c) (u : Nat) (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, PageSpec u x.1 x.2) :
    chartSum c u xs = ((xs.map Prod.fst).map (bandValue c u)).sum := by
  obtain ⟨hq,hq',hg,hg',hgq,hd,hd',hb,hv,he,he',hw,hw',_,_,_⟩ := hc
  induction xs with
  | nil => simp [chartSum]
  | cons x xs ih =>
    obtain ⟨r,z⟩ := x
    have hz : PageSpec u r z := h _ (.head _)
    have hh := ih (fun x hx => h x (.tail _ hx))
    rw [chartSum,List.map_cons,List.map_cons,List.sum_cons]
    change chartSum c u xs + (if r % c.g = c.b then
      widen c.d c.e (z <<< c.phase u r) c.l else 0) = bandValue c u r + _
    rw [hh,add_comm,bandValue,band_word hz]
    have hs : c.phase u r < c.d := Nat.mod_lt _ hd
    have hsize : Width + c.w*c.d + c.w ≤ 280000 := by
      have hmul := Nat.mul_le_mul hw' hd'
      unfold Width
      omega
    rw [widen_ok (fun i hi => band_lt hi) he he' hs hsize]
    rfl

def pool (c : Cfg) (u : Nat) := (Ico (30*u) (30*(u+Width))).filter
  (fun n => n.Prime ∧ n % 30 % c.g = c.b)

theorem mem_pool {c : Cfg} {u n : Nat} : n ∈ pool c u ↔
    (30*u ≤ n ∧ n < 30*(u+Width)) ∧ n.Prime ∧ n % 30 % c.g = c.b := by
  simp [pool]

theorem wheel_full {p : ℕ} (hp : p.Prime) (h : 5 < p) : p % 30 ∈ allR.toFinset := by
  have hc : p.Coprime 30 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have ht := Nat.le_of_dvd (by decide : 0 < 30) hd
    interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp | exact (by decide : ¬ _ ∣ 30) hd
  have h' : (p % 30).Coprime 30 := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec 30 p]
    exact hc.symm.gcd_eq_one
  have all : ∀ i : Fin 30, i.val.Coprime 30 → i.val ∈ allR.toFinset := by decide
  exact all ⟨p % 30,Nat.mod_lt _ (by decide)⟩ h'

theorem pool_fiber (c : Cfg) (u r : Nat) (hr : r < 30) :
    (∑ n ∈ pool c u with n % 30 = r, 2^(c.w*pos c u n)) = bandValue c u r := by
  rw [bandValue]
  split
  next he =>
    refine sum_bij' (fun n _ => n/30-u) (fun i _ => 30*(u+i)+r) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hrn⟩ := mem_filter.mp hn
      obtain ⟨⟨hl,hh⟩,hp,_⟩ := mem_pool.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show 30*(u+(n/30-u))+r = n by omega]⟩
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      rw [mem_range] at hi
      have hm : (30*(u+i)+r) % 30 = r := by omega
      exact mem_filter.mpr ⟨mem_pool.mpr ⟨⟨by omega,by omega⟩,hp,by rwa [hm]⟩,hm⟩
    · intro n hn
      rw [mem_filter,mem_pool] at hn
      omega
    · intro i hi
      omega
    · intro n hn
      rw [pos,(mem_filter.mp hn).2]
  next he =>
    apply sum_eq_zero
    intro n hn
    obtain ⟨hn1,rfl⟩ := mem_filter.mp hn
    exact False.elim (he (mem_pool.mp hn1).2.2)

theorem chart_atoms {c : Cfg} (hc : Sound c) {k : Nat} {xs : List (Nat × Nat)}
    (h : Bands k xs) :
    chartSum c (offset k) xs = atoms c.w (pool c (offset k)) (pos c (offset k)) := by
  rw [chartSum_ok hc _ xs h.2,h.1,← List.sum_toFinset _ (by decide : allR.Nodup),atoms]
  have hm : ∀ n ∈ pool c (offset k), n % 30 ∈ allR.toFinset := by
    intro n hn
    rw [mem_pool] at hn
    exact wheel_full hn.2.1 (by unfold offset at hn; omega)
  rw [← sum_fiberwise_of_maps_to (g:=fun n => n % 30) hm]
  refine sum_congr rfl fun r hr => (pool_fiber c _ _ ?_).symm
  simp only [allR,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega

variable {c : Cfg} {u a : Nat}
lemma Sound.wp (hc : Sound c) : 0 < c.w := lt_of_lt_of_le (by decide) hc.wlo
lemma Sound.wd (hc : Sound c) : c.w.Coprime c.d := hc.ed.pow_left _
lemma Sound.bp (hc : Sound c) : 0 < c.B := Nat.mul_pos hc.wp hc.dp
lemma Sound.Bhi (hc : Sound c) : c.B ≤ 13125 := Nat.mul_le_mul hc.whi hc.dhi
lemma Sound.phip (hc : Sound c) : 0 < c.φ := by
  rw [hc.phi]
  exact Nat.totient_pos.mpr (lt_of_lt_of_le (by decide) hc.qlo)
lemma Sound.qdiv (hc : Sound c) : c.q ∣ 30*c.d := by
  rw [← hc.gq]
  exact mul_dvd_mul hc.gd (dvd_refl _)

theorem atR_mod (hc : Sound c) {s t : Nat} :
    c.atR s ≡ c.atR t [MOD c.q] ↔ s ≡ t [MOD c.d] := by
  constructor
  · intro h
    have hz : 30*(c.w*s) ≡ 30*(c.w*t) [MOD c.q] := (Nat.ModEq.add_right_cancel' c.b h)
    rw [← hc.gq] at hz
    have hu : (30/c.g)*(c.w*s) ≡ (30/c.g)*(c.w*t) [MOD c.d] := by
      apply Nat.ModEq.mul_left_cancel' hc.gp.ne'
      rwa [← mul_assoc c.g (30/c.g),← mul_assoc c.g (30/c.g),Nat.mul_div_cancel' hc.gd]
    have hv := hu.mul_left c.v
    rw [← mul_assoc c.v (30/c.g),← mul_assoc c.v (30/c.g),mul_comm c.v (30/c.g)] at hv
    have hw := ((hc.inv.mul_right (c.w*s)).symm.trans hv).trans (hc.inv.mul_right (c.w*t))
    rw [one_mul,one_mul] at hw
    exact Nat.ModEq.cancel_left_of_coprime hc.wd.symm.gcd_eq_one hw
  · intro h
    exact (((h.mul_left c.w).mul_left' 30).of_dvd hc.qdiv).add_right c.b

theorem pos_bounds (hc : Sound c) (_hn : n ∈ pool c u) :
    n/30-u ≤ c.w * pos c u n ∧ c.w * pos c u n < n/30-u + c.B := by
  let x := n/30-u+c.phase u (n % 30)
  have h1 := (hop_spec hc.wp hc.wd x).1
  have h2 := Nat.mul_le_mul_right c.d h1
  have h3 : c.phase u (n % 30) < c.d := Nat.mod_lt _ hc.dp
  rw [Nat.succ_mul] at h2
  change n/30-u ≤ c.w * slot c.w c.d x ∧ c.w * slot c.w c.d x < n/30-u + c.w*c.d
  rw [slot_spec hc.wp hc.wd]
  unfold x at *
  omega

theorem pos_class (hc : Sound c) (hn : n ∈ pool c u) :
    c.atR (pos c u n) ≡ n [MOD c.q] := by
  let r := n % 30
  let i := n/30-u
  have hi := mem_pool.mp hn
  have hi' : i+u = n/30 := by unfold i;omega
  have hc' : c.w*pos c u n ≡ i+c.phase u r [MOD c.d] := by
    rw [pos,slot_spec hc.wp hc.wd]
    exact (show i+c.phase u r+hop c.w c.d (i+c.phase u r)*c.d ≡ i+c.phase u r [MOD c.d]
      by rw [Nat.ModEq,Nat.add_mul_mod_self_right])
  have hphase := (Nat.mod_modEq (u+r/c.g*c.v) c.d).add_left i
  have hz := hc'.trans hphase
  rw [← add_assoc,hi'] at hz
  have hm := ((hz.mul_left' 30).of_dvd hc.qdiv).add_right c.b
  refine hm.trans ?_
  have htail := (hc.inv.mul_left' c.g).mul_right (r/c.g)
  rw [hc.gq,← mul_assoc c.g _ c.v,Nat.mul_div_cancel' hc.gd,mul_one] at htail
  have htail' := (htail.add_right c.b).add_left (30*(n/30))
  rw [show c.b = r % c.g from hi.2.2.symm, Nat.div_add_mod] at htail'
  rw [show 30*(n/30)+r = n from Nat.div_add_mod _ _] at htail'
  convert htail' using 1
  · rw [hi.2.2.symm]; unfold r;ring

theorem atoms_bound (hn : 0 < n) {S : Finset Nat} {p : Nat → Nat} (hp : ∀ a ∈ S, p a < n)
    (hs : S.card+1 < 2^w) : atoms w S p < M (w*n) := by
  rw [M_eq,pow_mul]
  obtain _|n := n
  · omega
  · rw [pow_succ,mul_comm _ (2^w)]
    have hu : atoms w S p ≤ S.card * (2^w)^n :=
      calc
        _ ≤ ∑ _a ∈ S, (2^w)^n := by
          apply sum_le_sum
          intro i hi
          rw [pow_mul]
          exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (hp i hi))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have hu' := Nat.mul_le_mul_right ((2^w)^n) hs
    rw [Nat.succ_mul, Nat.succ_mul] at hu'
    have hz : 0 < (2^w)^n := by positivity
    omega

theorem atoms_lt {S : Finset Nat} {p : Nat → Nat} (hp : ∀ a ∈ S, p a < n)
    (hs : S.card+1 < 2^w) : atoms w S p < 2^(w*n) := by
  by_cases h : n = 0
  · have he : S = ∅ := eq_empty_of_forall_notMem (fun a ha => by have := hp a ha;omega)
    simp [he,atoms,h]
  · have hz := atoms_bound (by omega) hp hs
    rw [M_eq] at hz
    omega

theorem atoms_mod {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (n : Nat) :
    atoms w S p % 2^(w*n) = atoms w (S.filter fun a => p a < n) p := by
  have he := sum_filter_add_sum_filter_not S (fun a => p a < n) (fun a => (2:Nat)^(w*p a))
  have hd : 2^(w*n) ∣ ∑ a ∈ S with ¬p a < n, (2:Nat)^(w*p a) := by
    refine dvd_sum fun a ha => pow_dvd_pow _ ?_
    exact Nat.mul_le_mul_left _ (le_of_not_gt (mem_filter.mp ha).2)
  have hl : atoms w (S.filter fun a => p a < n) p < 2^(w*n) :=
    atoms_lt (fun a ha => (mem_filter.mp ha).2)
      (lt_of_le_of_lt (Nat.succ_le_succ (card_filter_le _ _)) hs)
  rw [atoms,← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt hl

theorem window {S : Finset Nat} {p : Nat → Nat} (hs : S.card+1 < 2^w)
    (hk : 0 < k) (t : Nat) :
    ((atoms w S p >>> (t*(w*k))) &&& M (w*k)) =
      atoms w (S.filter fun a => p a/k = t) (fun i => p i - t*k) := by
  rw [M_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← pow_add, show t*(w*k)+w*k = w*((t+1)*k) by ring,atoms_mod hs]
  let T := S.filter (fun a => p a < (t+1)*k)
  have he : atoms w T p = atoms w (T.filter fun a => p a < t*k) p +
      atoms w (S.filter fun a => p a/k = t) (fun i => p i-t*k) * 2^(t*(w*k)) := by
    rw [atoms,← sum_filter_add_sum_filter_not T (fun a => p a < t*k)]
    congr 1
    have hsets : (T.filter fun a => ¬p a < t*k) = S.filter (fun a => p a/k = t) := by
      ext a
      simp only [T,mem_filter]
      rw [← Nat.div_lt_iff_lt_mul hk,← Nat.div_lt_iff_lt_mul hk,and_assoc]
      apply and_congr_right; intro _
      omega
    rw [hsets,atoms,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have ha' := (mem_filter.mp ha).2
    have hle : t*k ≤ p a := (Nat.le_div_iff_mul_le hk).mp ha'.ge
    rw [← pow_add,show t*(w*k) = w*(t*k) by ring,← Nat.mul_add,Nat.sub_add_cancel hle]
  have hlt : atoms w (T.filter fun a => p a < t*k) p < 2^(t*(w*k)) := by
    rw [show t*(w*k) = w*(t*k) by ring]
    exact atoms_lt (fun a ha => (mem_filter.mp ha).2)
      (lt_of_le_of_lt (Nat.succ_le_succ ((card_filter_le _ _).trans (card_filter_le _ _))) hs)
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,zero_add]

lemma pow_fold (_hd : 0 < d) (w n : Nat) :
    2^(w*n) ≡ 2^(w*(n % d)) [MOD M (w*d)] := by
  have h : 2^(w*d) ≡ 1 [MOD M (w*d)] := by
    symm
    exact (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr (by rw [M_eq])
  have h' := h.pow (n/d)
  rw [one_pow, ← pow_mul] at h'
  have h'' := h'.mul_right (2^(w*(n % d)))
  rw [one_mul,← pow_add,mul_assoc,← mul_add,Nat.div_add_mod] at h''
  exact h''

theorem atoms_fold {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (hd : 0 < d) :
    atoms w S p % M (w*d) = atoms w S (fun a => p a % d) := by
  have he : atoms w S p ≡ atoms w S (fun a => p a % d) [MOD M (w*d)] := by
    unfold atoms
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a t ha ih =>
      rw [sum_insert ha,sum_insert ha]
      exact (pow_fold hd w (p a)).add (ih (lt_of_le_of_lt (Nat.succ_le_succ
        (card_le_card (subset_insert a _))) hs))
  exact (show _ = _ % M (w*d) from he).trans
    (Nat.mod_eq_of_lt (atoms_bound hd (fun i _ => Nat.mod_lt (p i) hd) hs))

theorem counts_word {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (hd : 0 < d) (hk : 0 < k) (hdk : d ∣ k) (t : Nat) :
    counts (w*k) (M (w*k)) (M (w*d)) (atoms w S p) t =
      tiles w d (freq (S.filter fun a => p a/k = t) (fun i => p i % d)) := by
  change ((((atoms w S p) >>> (t*(w*k))) &&& M (w*k)) % M (w*d)) = _
  rw [window hs hk,atoms_fold
    (lt_of_le_of_lt (Nat.succ_le_succ (card_filter_le _ _)) hs) hd,
    ← atoms_tiles (n:=d) (fun i _ => Nat.mod_lt (p i) hd)]
  refine sum_congr rfl fun i hi => ?_
  have hle : t*k ≤ p i :=
    (Nat.le_div_iff_mul_le hk).mp (mem_filter.mp hi).2.ge
  have hdv : d ∣ t*k := dvd_mul_of_dvd_right hdk _
  have he : (p i-t*k) % d = p i % d :=
    (Nat.modEq_iff_dvd' (Nat.sub_le (p i) (t*k))).mpr (by rwa [Nat.sub_sub_self hle])
  dsimp only
  rw [he]

def Cfg.K (c : Cfg) := c.h / c.w
lemma Sound.hK (hc : Sound c) : c.w*c.K = c.h :=
  Nat.mul_div_cancel' (dvd_trans (dvd_mul_right _ c.d) hc.bh)

lemma Sound.Kp (hc : Sound c) : 0 < c.K := by
  have h := hc.hK
  have hp := hc.hp
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
  omega

lemma Sound.dK (hc : Sound c) : c.d ∣ c.K := by
  apply Nat.dvd_of_mul_dvd_mul_left hc.wp
  rw [hc.hK]
  exact hc.bh

theorem pool_small (hc : Sound c) (u : Nat) :
    (pool c u).card+1 < 2^c.w := by
  have hs : (pool c u).card ≤ 30*Width := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.succ_le_succ hs)
    (by decide : 30*Width+1 < 2^64)) (Nat.pow_le_pow_right (by decide) hc.wlo)

def batch (c : Cfg) (u t : Nat) := (pool c u).filter fun n => pos c u n/c.K = t
def tally (c : Cfg) (u t : Nat) := freq (batch c u t) (fun n => pos c u n % c.d)

theorem counts_ok (hc : Sound c) {xs : List (Nat × Nat)} (h : Bands k xs) (t : Nat) :
    counts c.h (M c.h) (M c.B) (chartSum c (offset k) xs) t =
      tiles c.w c.d (tally c (offset k) t) := by
  rw [chart_atoms hc h]
  have hg := counts_word (p:=pos c (offset k)) (pool_small hc (offset k)) hc.dp hc.Kp hc.dK t
  rwa [hc.hK] at hg
end
end G018Wheel
namespace G018Wheel
noncomputable section
open Finset
variable {c : Cfg} {u n j : Nat}

def bank (e : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (e^n,bars (e^n) e)::bank e n

theorem withBank_eq {α : Type} (e l : Nat) (f : List (Nat × Nat) → α) :
    withBank e l f = f (bank e l) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    change (force (e^l) fun k =>
      force (bars k e) fun m => withBank e l (fun ms => f ((k,m)::ms))) = _
    rw [force_eq,force_eq,ih,bank]

theorem spread_eq (d e z n : Nat) :
    spread d e z (bank e n) = widen d e z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bank,spread,ih]
    change _ = force (widen d e z n) (fun x =>
      force (bars (e^n) e) (fun m => fragments (e^n) d x m e))
    simp only [force_eq]

theorem sprayed_eq (c : Cfg) (u : Nat) (xs : List (Nat × Nat)) :
    sprayed c (bank c.e c.l) u xs = chartSum c u xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨r,z⟩ := v
    rw [sprayed,chartSum,spread_eq,ih]

theorem history_cons (c : Cfg) (k : Nat) (x : List (Nat × Nat))
    (l : List (List (Nat × Nat))) (s : State) :
    history c k (x::l) s = history c (k+1) l (applySheet c (offset k) x s) := by
  rw [history]

theorem caches_eq (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) :
    cachedSheets c (bank c.e c.l) (M c.h) (M c.B) c.ones c.heads c.flag c.roots k xs st =
      history c k xs st := by
  induction xs generalizing k st with
  | nil => rfl
  | cons x xs ih =>
    rw [cachedSheets,force_eq,force_eq,sprayed_eq,force_eq,history_cons,← ih]
    simp only [applySheet,force_eq,Cfg.corr]

theorem cached_eq (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) :
    cached c k xs st = history c k xs st := by
  simp only [cached,force_eq,withBank_eq,caches_eq]

def cell (c : Cfg) (u t j : Nat) :=
  (batch c u t).filter (fun n => pos c u n % c.d = j)

def seen (c : Cfg) (u t j : Nat) :=
  (Ico first (30*(u+Width))).filter fun n =>
    n.Prime ∧ n % c.q = c.atR j % c.q ∧ (n < 30*u ∨ pos c u n / c.K < t)

variable {t : Nat}

theorem mem_seen :
    n ∈ seen c u t j ↔ (first ≤ n ∧ n < 30*(u+Width)) ∧
      n.Prime ∧ n % c.q = c.atR j % c.q ∧ (n < 30*u ∨ pos c u n / c.K < t) := by
  simp [seen]

theorem in_pool (hc : Sound c)
    (hr : 30*u ≤ n ∧ n < 30*(u+Width)) (hp : n.Prime)
    (ha : n % c.q = c.atR j % c.q) :
    n ∈ pool c u := by
  refine mem_pool.mpr ⟨hr,hp, ?_⟩
  have hg : c.g ∣ c.q := by rw [← hc.gq];exact dvd_mul_right _ _
  have he := (show n ≡ c.atR j [MOD c.q] from ha).of_dvd hg
  have hdiv : c.g ∣ 30*(c.w*j) := dvd_mul_of_dvd_left hc.gd _
  rw [Nat.mod_mod_of_dvd n hc.gd]
  rw [Nat.ModEq,Cfg.atR,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,
    zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hc.blt] at he
  exact he

theorem cell_iff (hc : Sound c) (hj : j < c.d) :
    n ∈ cell c u t j ↔ (30*u ≤ n ∧ n < 30*(u+Width)) ∧ n.Prime ∧
      n % c.q = c.atR j % c.q ∧ pos c u n / c.K = t := by
  rw [cell,batch,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨hn,ht⟩,h⟩
    obtain ⟨hr,hp,_⟩ := mem_pool.mp hn
    have hm : pos c u n ≡ j [MOD c.d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hj]; exact h
    exact ⟨hr,hp,(pos_class hc hn).symm.trans ((atR_mod hc).mpr hm),ht⟩
  · rintro ⟨hr,hp,ha,ht⟩
    have hn := in_pool hc hr hp ha
    have he := (atR_mod hc).mp ((pos_class hc hn).trans ha)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj] at he
    exact ⟨⟨hn,ht⟩,he⟩

theorem cell_disjoint (hc : Sound c) (hj : j < c.d) (u t : Nat) :
    Disjoint (seen c u t j) (cell c u t j) := by
  rw [disjoint_left]
  intro n hn hm
  rw [mem_seen] at hn
  rw [cell_iff hc hj] at hm
  omega

theorem seen_step (hc : Sound c) (hu : 3500 ≤ u) (hj : j < c.d) (t : Nat) :
    seen c u (t+1) j = seen c u t j ∪ cell c u t j := by
  ext n
  rw [mem_union, mem_seen,mem_seen,cell_iff hc hj]
  unfold first
  by_cases hp : n.Prime <;> by_cases ha : n % c.q = c.atR j % c.q <;>
    simp only [hp,ha,true_and,false_and,and_false,or_false]
  omega

theorem rows_enough (hc : Sound c) : Width+c.B ≤ c.rows*c.h := by
  have h := Nat.div_add_mod (Width+c.B+c.h-1) c.h
  have hr := Nat.mod_lt (Width+c.B+c.h-1) hc.hp
  unfold Cfg.rows
  rw [mul_comm _ c.h]
  omega

theorem low_le_high (c : Cfg) (u t : Nat) : c.low u t ≤ c.high u t := by
  unfold Cfg.low Cfg.high
  omega

theorem limits (c : Cfg) (u t : Nat) :
    30*u ≤ c.low u t ∧ c.high u t ≤ 30*(u+Width) := by
  unfold Cfg.low Cfg.high
  omega

theorem edge_eq (hc : Sound c) (u : Nat) :
    c.low u c.rows = 30*(u+Width) ∧ c.high u c.rows = 30*(u+Width) := by
  have h := rows_enough hc
  unfold Cfg.low Cfg.high
  omega

theorem before_time (hc : Sound c) (u n t : Nat) :
    pos c u n / c.K < t ↔ c.w * pos c u n < t*c.h := by
  rw [Nat.div_lt_iff_lt_mul hc.Kp, ← Nat.mul_lt_mul_left hc.wp,
    show c.w*(t*c.K) = t*c.h by rw [mul_left_comm, hc.hK]]

theorem seen_upper (hc : Sound c) (hn : n ∈ seen c u t j) : n < c.high u t := by
  obtain ⟨⟨_,hu⟩,hp,ha,h⟩ := mem_seen.mp hn
  rw [before_time hc] at h
  by_cases hlo : n < 30*u
  · exact hlo.trans_le (limits c u t).1 |>.trans_le (low_le_high _ _ _)
  have hh := pos_bounds hc (in_pool hc (u:=u) ⟨by omega,hu⟩ hp ha)
  unfold Cfg.high
  omega

theorem seen_lower (hc : Sound c) (h₁ : first ≤ n) (h₂ : n < c.low u t)
    (hp : n.Prime) (ha : n % c.q = c.atR j % c.q) :
    n ∈ seen c u t j := by
  have hu := (limits c u t).2
  have hlt := h₂.trans_le (low_le_high _ _ _)
  refine mem_seen.mpr ⟨⟨h₁, hlt.trans_le hu⟩,hp,ha,?_⟩
  rw [before_time hc]
  by_cases hlo : n < 30*u
  · exact Or.inl hlo
  have hh := pos_bounds hc (in_pool hc (u:=u) ⟨by omega,by omega⟩ hp ha)
  unfold Cfg.low at h₂
  omega

theorem cell_bounds (hc : Sound c) (hj : j < c.d) (hn : n ∈ cell c u t j) :
    c.low u t ≤ n ∧ n < c.high u (t+1) := by
  obtain ⟨hr,hp,ha,he⟩ := (cell_iff hc hj).mp hn
  have hh := pos_bounds hc (in_pool hc hr hp ha)
  have h1 := (before_time hc u n t).not.mp (not_lt.mpr he.ge)
  have h2 := (before_time hc u n (t+1)).mp (by omega)
  unfold Cfg.low Cfg.high
  omega

theorem seen_end (hc : Sound c) (k j : Nat) :
    seen c (offset k) c.rows j = seen c (offset (k+1)) 0 j := by
  have he : offset (k+1) = offset k + Width := by
    rw [offset,offset,Nat.add_mul,one_mul,add_assoc]
  ext n
  constructor
  · intro hn
    obtain ⟨⟨hl,hu⟩,hp,ha,_⟩ := mem_seen.mp hn
    exact mem_seen.mpr ⟨⟨hl,by rw [he];omega⟩,hp,ha,.inl (by rwa [he])⟩
  · intro hn
    obtain ⟨⟨hl,_⟩,hp,ha,hu⟩ := mem_seen.mp hn
    simp only [he,Nat.not_lt_zero,or_false] at hu
    exact seen_lower hc hl (by rwa [(edge_eq hc _).1]) hp ha

theorem seen_start (c : Cfg) (j : Nat) : seen c (offset 0) 0 j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  simp only [Nat.not_lt_zero,or_false,mem_seen,show offset 0 = 3500 by rfl,first] at hn
  omega

def primeSlice (q a n : Nat) :=
  (Ioc first n).filter fun i => i.Prime ∧ i % q = a % q

theorem early_slice (hc : Sound c) (h : n < c.low u t) :
    primeSlice c.q (c.atR j) n ⊆ seen c u t j := by
  intro i hi
  simp only [primeSlice, mem_filter, mem_Ioc] at hi
  exact seen_lower hc hi.1.1.le (hi.1.2.trans_lt h) hi.2.1 hi.2.2

theorem late_slice (hc : Sound c) (h : c.high u t ≤ n) :
    seen c u t j ⊆ primeSlice c.q (c.atR j) n := by
  intro i hi
  have hu := (seen_upper hc hi).trans_le h
  obtain ⟨⟨hl,_⟩,hp,ha,_⟩ := mem_seen.mp hi
  have he : i ≠ first := by
    intro e
    subst i
    have hs := hp.eq_one_or_self_of_dvd 2 (by unfold first; decide)
    unfold first at hs
    omega
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu.le⟩,hp,ha⟩
end
end G018Wheel
