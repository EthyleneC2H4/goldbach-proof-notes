import Powers
/-! The 167 residue profiles and passage from odd moduli to all parities.
    OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section
open Finset G018AP
variable {c : Cfg} {a : Nat}

def cfgOK (c : Cfg) : Bool := decide (
  3 ≤ c.q ∧ c.q ≤ 105 ∧ 0 < c.g ∧ c.g ∣ 30 ∧ c.g*c.d = c.q ∧
  0 < c.d ∧ c.d ≤ 105 ∧ c.b < c.g ∧ (30/c.g)*c.v%c.d = 1%c.d ∧
  0 < c.e ∧ c.e.gcd c.d = 1 ∧ 64 ≤ c.w ∧ c.w ≤ 125 ∧
  0 < c.h ∧ c.B ∣ c.h ∧ c.φ = G018Packed.countAt c.q c.q)

theorem sound_of_ok {c : Cfg} (h : cfgOK c = true) : Sound c := by
  rw [cfgOK,decide_eq_true_eq,G018Packed.count_correct] at h
  obtain ⟨a,b,c',d,e,f,g,i,j,k,l,m,n,o,p,r⟩ := h
  exact ⟨a,b,c',d,e,f,g,i,j,k,Nat.coprime_iff_gcd_eq_one.mpr l,m,n,o,p,r⟩

def matched (xs : List Cfg) (q a : Nat) :=
  xs.any fun c => (c.q == q) && (a%c.g == c.b)

def checkAs (xs : List Cfg) (q : Nat) : Nat → Bool :=
  Nat.rec true (fun i h => h && if i.gcd q = 1 then matched xs q i else true)

def checkQs (xs : List Cfg) : Nat → Bool :=
  Nat.rec true (fun q h => h && if 3 ≤ q ∧ q%4 ≠ 2 then checkAs xs q q else true)

theorem checked_as {xs : List Cfg} {q a n : Nat} (h : checkAs xs q n = true)
    (ha : a.Coprime q) (hl : a < n) : matched xs q a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (checkAs xs q n && if n.gcd q = 1 then matched xs q n else true) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : a = n
    · subst n; simpa [ha.gcd_eq_one] using h.2
    exact ih h.1 (by omega)

theorem checked_qs {xs : List Cfg} {q n : Nat} (h : checkQs xs n = true)
    (hq : 3 ≤ q) (h4 : q%4 ≠ 2) (hu : q < n) : checkAs xs q q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (checkQs xs n && if 3 ≤ n ∧ n%4 ≠ 2 then checkAs xs n n else true) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : q = n
    · subst n; simpa [hq,h4] using h.2
    exact ih h.1 (by omega)

theorem find_lane (hc : Sound c) (ha : a%c.g = c.b) :
    ∃ j < c.d, c.atR j ≡ a [MOD c.q] := by
  let z := slot c.w c.d (a/c.g*c.v)
  let j := z%c.d
  refine ⟨j,Nat.mod_lt _ hc.dp,?_⟩
  have he : c.w*j ≡ a/c.g*c.v [MOD c.d] := by
    apply ((Nat.mod_modEq z c.d).mul_left c.w).trans
    unfold z
    rw [slot_spec hc.wp hc.wd,Nat.ModEq,Nat.add_mul_mod_self_right]
  apply (((he.mul_left' 30).of_dvd hc.qdiv).add_right c.b).trans
  have hs := (hc.inv.mul_left' c.g).mul_right (a/c.g)
  rw [hc.gq,← mul_assoc c.g _ c.v,Nat.mul_div_cancel' hc.gd,mul_one] at hs
  have hm := hs.add_right (a%c.g)
  rw [Nat.div_add_mod] at hm
  rw [← ha,mul_comm (a/c.g) c.v,← mul_assoc]
  exact hm

def DirectBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → q%4 ≠ 2 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ x/24000

theorem listed_band {xs : List Cfg} (h₁ : xs.all cfgOK = true)
    (h₂ : checkQs xs 106 = true) (h₃ : ∀ c ∈ xs, Listed c) : DirectBand := by
  intro q a hq hu h4 ha x hx hy
  have hq' := checked_qs h₂ hq h4 (by omega)
  have ha' : (a%q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have hm := checked_as hq' ha' (Nat.mod_lt _ (by omega))
  obtain ⟨c,hc,hf⟩ := List.any_eq_true.mp hm
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hf
  obtain ⟨rfl,hb⟩ := hf
  have hs := sound_of_ok (List.all_eq_true.mp h₁ c hc)
  have hg : c.g ∣ c.q := by rw [←hs.gq];exact dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd _ hg] at hb
  obtain ⟨j,hj,he⟩ := find_lane hs hb
  have hc' := Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one)
  have hfinal := h₃ c hc j hj hc' x hx hy
  rw [Nat.ModEq] at he
  simpa only [mass,he] using hfinal

-- Lift from m to 2*m using the observation in the verified cut
-- Task2151d33a3e5e4c787ae85cb5. Here it suffices to count powers of two
-- through exponent 33. There is no assumption on logarithmic asymptotics.
open ArithmeticFunction

theorem loss_even {q a n : Nat} (hn : n ≤ 10000000000)
    (hq : Nat.Coprime 2 q) (ha : a.Coprime (2*q)) :
    |mass (2*q) a n - mass q a n| ≤ 24 := by
  let f (m : Nat) := (range (n+1)).filter fun i => i%m = a%m
  have hsub : f (2*q) ⊆ f q := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(show i ≡ a [MOD 2*q] from he).of_dvd (dvd_mul_left q 2)⟩
  have he (m : Nat) : mass m a n = ∑ i ∈ f m, vonMangoldt i := by rw [mass];simp [f,sum_filter]
  have ha' : ¬ 2 ∣ a := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 q) ha).symm
  let S := f q \ f (2*q)
  let T := S.filter fun i => vonMangoldt i ≠ 0
  have ht : T ⊆ (Icc 1 33).image (fun i : Nat => 2^i) := by
    intro i hi
    obtain ⟨hs,hne⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    obtain ⟨hr,hm⟩ := mem_filter.mp h1
    have hi₂ : 2 ∣ i := by
      by_contra h
      have hd : i ≡ a [MOD 2] := by unfold Nat.ModEq;omega
      exact h2 (mem_filter.mpr ⟨hr,(Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨hd,hm⟩⟩)
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hne)
    have h2p := Nat.prime_two.dvd_of_dvd_pow hi₂
    have heq : 2 = p := (hp.eq_one_or_self_of_dvd _ h2p).resolve_left (by decide)
    subst p
    have hb : k < 34 := by
      rw [mem_range] at hr
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      exact (Nat.le_of_lt_succ hr).trans_lt (hn.trans_lt (by decide))
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,rfl⟩
  have hpos : 0 ≤ ∑ i ∈ S, vonMangoldt i := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_sub_comm,he,he,← sum_sdiff_eq_sub hsub,abs_of_nonneg hpos]
  have hne : (∑ i ∈ S, vonMangoldt i) = ∑ i ∈ T, vonMangoldt i := by
    rw [show T = S.filter (fun i => vonMangoldt i ≠ 0) from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : vonMangoldt i = 0 <;> simp [h]
  rw [hne]
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)).trans ?_
  calc
    _ = ∑ _i ∈ Icc 1 33, Real.log 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [vonMangoldt_apply_pow (by have hh := (mem_Icc.mp hi).1;omega),
        vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    _ ≤ 24 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      norm_num
      linarith [Real.log_two_lt_d9]

theorem log_band {x : ℝ} (hx : 2000000000 ≤ x) (hy : x ≤ 10000000000) :
    x/24000 + 24 < 9600/10^7*x/Real.log x := by
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hu : Real.log x ≤ 2303/100 := by
    have ht := Real.log_le_log (by linarith : 0 < x)
      (show x ≤ (10:ℝ)^10 by norm_num;exact hy)
    rw [Real.log_pow,Real.log_ten_eq] at ht
    norm_num at ht
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  rw [lt_div_iff₀ hl]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by linarith))
  linarith

def SmallBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 10000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x

theorem all_parities (h : DirectBand) : SmallBand := by
  intro q a hq hu ha x hx hy
  refine lt_of_le_of_lt ?_ (log_band hx hy)
  by_cases h4 : q%4 ≠ 2
  · exact (h q a hq hu h4 ha x hx hy).trans (le_add_of_nonneg_right (by norm_num))
  let m := q/2
  have hm : q = 2*m := by unfold m;omega
  have ho : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold m;omega)
  rw [hm] at ha ⊢
  have hn : ⌊x⌋₊ ≤ 10000000000 := Nat.floor_le_of_le (by exact_mod_cast hy)
  have h₁ := loss_even hn ho ha
  have h₂ := h m a (by omega) (by omega) (by unfold m;omega)
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) x hx hy
  rw [Nat.totient_mul ho,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact (abs_sub_le _ (mass m a ⌊x⌋₊) _).trans (by rw [add_comm (x/24000)];exact add_le_add h₁ h₂)


def profiles := [c3v1,c3v2,c4v1,c5v1,c5v2,c5v3,c5v4,c7v0,c8v1,c9v1,c9v2,c11v0,c12v1,c12v5,c13v0,c15v1,c15v2,c15v4,c15v7,c15v8,c15v11,c15v13,c15v14,c16v1,c17v0,c19v0,c20v1,c20v3,c20v7,c20v9,c21v1,c21v2,c23v0,c24v1,c24v5,c25v1,c25v2,c25v3,c25v4,c27v1,c27v2,c28v1,c29v0,c31v0,c32v1,c33v1,c33v2,c35v1,c35v2,c35v3,c35v4,c36v1,c36v5,c37v0,c39v1,c39v2,c40v1,c40v3,c40v7,c40v9,c41v0,c43v0,c44v1,c45v1,c45v2,c45v4,c45v7,c45v8,c45v11,c45v13,c45v14,c47v0,c48v1,c48v5,c49v0,c51v1,c51v2,c52v1,c53v0,c55v1,c55v2,c55v3,c55v4,c56v1,c57v1,c57v2,c59v0,c60v1,c60v7,c60v11,c60v13,c60v17,c60v19,c60v23,c60v29,c61v0,c63v1,c63v2,c64v1,c65v1,c65v2,c65v3,c65v4,c67v0,c68v1,c69v1,c69v2,c71v0,c72v1,c72v5,c73v0,c75v1,c75v2,c75v4,c75v7,c75v8,c75v11,c75v13,c75v14,c76v1,c77v0,c79v0,c80v1,c80v3,c80v7,c80v9,c81v1,c81v2,c83v0,c84v1,c84v5,c85v1,c85v2,c85v3,c85v4,c87v1,c87v2,c88v1,c89v0,c91v0,c92v1,c93v1,c93v2,c95v1,c95v2,c95v3,c95v4,c96v1,c96v5,c97v0,c99v1,c99v2,c100v1,c100v3,c100v7,c100v9,c101v0,c103v0,c104v1,c105v1,c105v2,c105v4,c105v7,c105v8,c105v11,c105v13,c105v14]

set_option maxRecDepth 65536
set_option maxHeartbeats 90000000
theorem profiles_ok : profiles.all cfgOK = true := by decide +kernel
theorem coverage : checkQs profiles 106 = true := by decide +kernel

theorem catalogue_complete (h : ∀ c ∈ profiles, Listed c) : SmallBand :=
  all_parities (listed_band profiles_ok coverage h)

end
end G018Wheel
#print axioms G018Wheel.catalogue_complete
