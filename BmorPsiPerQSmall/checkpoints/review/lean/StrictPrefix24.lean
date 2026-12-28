import Conjectures.Goldbach.BmorPsiPerQSmall.BaseCase
import Conjectures.Goldbach.BmorPsiPerQSmall.Bridge2

/-! Closed subinterval verified with all residue profiles and the initial
range. Generated from the same Transport and Front proof as the final band.
No unverified high-range inputs are used. OpenAI GPT-6 with Codex. -/
namespace G018StrictPrefix24
noncomputable section
open G018Wheel Finset ArithmeticFunction
open G018AP (mass)

def Listed (c : Cfg) : Prop :=
  ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x ≤ 7549852199 →
    |mass c.q (c.atR j) ⌊x⌋₊ - x/c.q.totient| ≤ x/24000

lemma listed_of_valid {c : Cfg} (hc : Sound c) {st : State} (hs : st.ok = true)
    (hv : Valid c 960 0 st) : Listed c := by
  have hh := (hv hs).2
  intro j hj ha x hl hu
  have he : x < (7549852200:ℝ) := by linarith
  have hu' := hh.upper j hj ha x hl (by
    rw [show c.low (offset 960) 0 = 7549852200 by simp [Cfg.low,offset,Width]]
    exact_mod_cast he)
  have hl' := hh.lower j hj ha x hl (by
    rw [show c.high (offset 960) 0 = 7549852200 by simp [Cfg.high,offset,Width]]
    exact_mod_cast he)
  rw [hc.phi] at hu' hl'
  unfold sample at hu' hl'
  rw [abs_le]
  constructor <;> linarith only [hu',hl']
def DirectBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → q % 4 ≠ 2 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 7549852199 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ x/24000

theorem listed_band {xs : List Cfg} (h₁ : xs.all cfgOK = true)
    (h₂ : checkQs xs 106 = true) (h₃ : ∀ c ∈ xs, Listed c) : DirectBand := by
  intro q a hq hu h4 ha x hx hy
  have hq' := checked_qs h₂ hq h4 (by omega)
  have ha' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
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

def SmallBand : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ 105 → a.Coprime q →
  ∀ x : ℝ, 2000000000 ≤ x → x ≤ 7549852199 →
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x

theorem all_parities (h : DirectBand) : SmallBand := by
  intro q a hq hu ha x hx hy
  have hupp : x ≤ 10000000000 := by linarith
  refine lt_of_le_of_lt ?_ (log_band hx hupp)
  by_cases h4 : q % 4 ≠ 2
  · exact (h q a hq hu h4 ha x hx hy).trans (le_add_of_nonneg_right (by norm_num))
  let m := q/2
  have hm : q = 2*m := by unfold m;omega
  have ho : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold m;omega)
  rw [hm] at ha ⊢
  have hn : ⌊x⌋₊ ≤ 10000000000 := Nat.floor_le_of_le (by exact_mod_cast hupp)
  have h₁ := loss_even hn ho ha
  have h₂ := h m a (by omega) (by omega) (by unfold m;omega)
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) ha) x hx hy
  rw [Nat.totient_mul ho,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  exact (abs_sub_le _ (mass m a ⌊x⌋₊) _).trans (by rw [add_comm (x/24000)];exact add_le_add h₁ h₂)

theorem catalogue_complete (h : ∀ c ∈ profiles, Listed c) : SmallBand :=
  all_parities (listed_band profiles_ok coverage h)


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem row_verification (h : Early) (c : Cfg)
    (s00 : Final (cached c 0 V00 initial))
    (s01 : Final (cached c 40 V01 s00.out))
    (s02 : Final (cached c 80 V02 s01.out))
    (s03 : Final (cached c 120 V03 s02.out))
    (s04 : Final (cached c 160 V04 s03.out))
    (s05 : Final (cached c 200 V05 s04.out))
    (s06 : Final (cached c 240 V06 s05.out))
    (s07 : Final (cached c 280 V07 s06.out))
    (s08 : Final (cached c 320 V08 s07.out))
    (s09 : Final (cached c 360 V09 s08.out))
    (s10 : Final (cached c 400 V10 s09.out))
    (s11 : Final (cached c 440 V11 s10.out))
    (s12 : Final (cached c 480 V12 s11.out))
    (s13 : Final (cached c 520 V13 s12.out))
    (s14 : Final (cached c 560 V14 s13.out))
    (s15 : Final (cached c 600 V15 s14.out))
    (s16 : Final (cached c 640 V16 s15.out))
    (s17 : Final (cached c 680 V17 s16.out))
    (s18 : Final (cached c 720 V18 s17.out))
    (s19 : Final (cached c 760 V19 s18.out))
    (s20 : Final (cached c 800 V20 s19.out))
    (s21 : Final (cached c 840 V21 s20.out))
    (s22 : Final (cached c 880 V22 s21.out))
    (s23 : Final (cached c 920 V23 s22.out))
    (hc : Sound c) : Listed c := by
  have hd := correctOfEarly h hc
  have v00 := update00 hc hd (Valid.start c) s00
  have v01 := update01 hc hd v00 s01
  have v02 := update02 hc hd v01 s02
  have v03 := update03 hc hd v02 s03
  have v04 := update04 hc hd v03 s04
  have v05 := update05 hc hd v04 s05
  have v06 := update06 hc hd v05 s06
  have v07 := update07 hc hd v06 s07
  have v08 := update08 hc hd v07 s08
  have v09 := update09 hc hd v08 s09
  have v10 := update10 hc hd v09 s10
  have v11 := update11 hc hd v10 s11
  have v12 := update12 hc hd v11 s12
  have v13 := update13 hc hd v12 s13
  have v14 := update14 hc hd v13 s14
  have v15 := update15 hc hd v14 s15
  have v16 := update16 hc hd v15 s16
  have v17 := update17 hc hd v16 s17
  have v18 := update18 hc hd v17 s18
  have v19 := update19 hc hd v18 s19
  have v20 := update20 hc hd v19 s20
  have v21 := update21 hc hd v20 s21
  have v22 := update22 hc hd v21 s22
  have v23 := update23 hc hd v22 s23
  exact listed_of_valid hc (st:=s23.out) rfl v23

lemma next_profile {c : Cfg} {xs : List Cfg}
    (h : Sound c → Listed c) (ht : ∀ x ∈ xs, Sound x → Listed x) :
    ∀ x ∈ c::xs, Sound x → Listed x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h'
  · exact h
  · exact ht _ h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem partial_check (h : Early) : SmallBand := by
  apply catalogue_complete
  suffices he : ∀ c ∈ profiles, Sound c → Listed c from
    fun c hc => he c hc (sound_of_ok (List.all_eq_true.mp profiles_ok _ hc))
  unfold profiles
  refine next_profile (row_verification h c3v1 H00_3_1 H01_3_1 H02_3_1 H03_3_1 H04_3_1 H05_3_1 H06_3_1 H07_3_1 H08_3_1 H09_3_1 H10_3_1 H11_3_1 H12_3_1 H13_3_1 H14_3_1 H15_3_1 H16_3_1 H17_3_1 H18_3_1 H19_3_1 H20_3_1 H21_3_1 H22_3_1 H23_3_1) ?_
  refine next_profile (row_verification h c3v2 H00_3_2 H01_3_2 H02_3_2 H03_3_2 H04_3_2 H05_3_2 H06_3_2 H07_3_2 H08_3_2 H09_3_2 H10_3_2 H11_3_2 H12_3_2 H13_3_2 H14_3_2 H15_3_2 H16_3_2 H17_3_2 H18_3_2 H19_3_2 H20_3_2 H21_3_2 H22_3_2 H23_3_2) ?_
  refine next_profile (row_verification h c4v1 H00_4_1 H01_4_1 H02_4_1 H03_4_1 H04_4_1 H05_4_1 H06_4_1 H07_4_1 H08_4_1 H09_4_1 H10_4_1 H11_4_1 H12_4_1 H13_4_1 H14_4_1 H15_4_1 H16_4_1 H17_4_1 H18_4_1 H19_4_1 H20_4_1 H21_4_1 H22_4_1 H23_4_1) ?_
  refine next_profile (row_verification h c5v1 H00_5_1 H01_5_1 H02_5_1 H03_5_1 H04_5_1 H05_5_1 H06_5_1 H07_5_1 H08_5_1 H09_5_1 H10_5_1 H11_5_1 H12_5_1 H13_5_1 H14_5_1 H15_5_1 H16_5_1 H17_5_1 H18_5_1 H19_5_1 H20_5_1 H21_5_1 H22_5_1 H23_5_1) ?_
  refine next_profile (row_verification h c5v2 H00_5_2 H01_5_2 H02_5_2 H03_5_2 H04_5_2 H05_5_2 H06_5_2 H07_5_2 H08_5_2 H09_5_2 H10_5_2 H11_5_2 H12_5_2 H13_5_2 H14_5_2 H15_5_2 H16_5_2 H17_5_2 H18_5_2 H19_5_2 H20_5_2 H21_5_2 H22_5_2 H23_5_2) ?_
  refine next_profile (row_verification h c5v3 H00_5_3 H01_5_3 H02_5_3 H03_5_3 H04_5_3 H05_5_3 H06_5_3 H07_5_3 H08_5_3 H09_5_3 H10_5_3 H11_5_3 H12_5_3 H13_5_3 H14_5_3 H15_5_3 H16_5_3 H17_5_3 H18_5_3 H19_5_3 H20_5_3 H21_5_3 H22_5_3 H23_5_3) ?_
  refine next_profile (row_verification h c5v4 H00_5_4 H01_5_4 H02_5_4 H03_5_4 H04_5_4 H05_5_4 H06_5_4 H07_5_4 H08_5_4 H09_5_4 H10_5_4 H11_5_4 H12_5_4 H13_5_4 H14_5_4 H15_5_4 H16_5_4 H17_5_4 H18_5_4 H19_5_4 H20_5_4 H21_5_4 H22_5_4 H23_5_4) ?_
  refine next_profile (row_verification h c7v0 H00_7_0 H01_7_0 H02_7_0 H03_7_0 H04_7_0 H05_7_0 H06_7_0 H07_7_0 H08_7_0 H09_7_0 H10_7_0 H11_7_0 H12_7_0 H13_7_0 H14_7_0 H15_7_0 H16_7_0 H17_7_0 H18_7_0 H19_7_0 H20_7_0 H21_7_0 H22_7_0 H23_7_0) ?_
  refine next_profile (row_verification h c8v1 H00_8_1 H01_8_1 H02_8_1 H03_8_1 H04_8_1 H05_8_1 H06_8_1 H07_8_1 H08_8_1 H09_8_1 H10_8_1 H11_8_1 H12_8_1 H13_8_1 H14_8_1 H15_8_1 H16_8_1 H17_8_1 H18_8_1 H19_8_1 H20_8_1 H21_8_1 H22_8_1 H23_8_1) ?_
  refine next_profile (row_verification h c9v1 H00_9_1 H01_9_1 H02_9_1 H03_9_1 H04_9_1 H05_9_1 H06_9_1 H07_9_1 H08_9_1 H09_9_1 H10_9_1 H11_9_1 H12_9_1 H13_9_1 H14_9_1 H15_9_1 H16_9_1 H17_9_1 H18_9_1 H19_9_1 H20_9_1 H21_9_1 H22_9_1 H23_9_1) ?_
  refine next_profile (row_verification h c9v2 H00_9_2 H01_9_2 H02_9_2 H03_9_2 H04_9_2 H05_9_2 H06_9_2 H07_9_2 H08_9_2 H09_9_2 H10_9_2 H11_9_2 H12_9_2 H13_9_2 H14_9_2 H15_9_2 H16_9_2 H17_9_2 H18_9_2 H19_9_2 H20_9_2 H21_9_2 H22_9_2 H23_9_2) ?_
  refine next_profile (row_verification h c11v0 H00_11_0 H01_11_0 H02_11_0 H03_11_0 H04_11_0 H05_11_0 H06_11_0 H07_11_0 H08_11_0 H09_11_0 H10_11_0 H11_11_0 H12_11_0 H13_11_0 H14_11_0 H15_11_0 H16_11_0 H17_11_0 H18_11_0 H19_11_0 H20_11_0 H21_11_0 H22_11_0 H23_11_0) ?_
  refine next_profile (row_verification h c12v1 H00_12_1 H01_12_1 H02_12_1 H03_12_1 H04_12_1 H05_12_1 H06_12_1 H07_12_1 H08_12_1 H09_12_1 H10_12_1 H11_12_1 H12_12_1 H13_12_1 H14_12_1 H15_12_1 H16_12_1 H17_12_1 H18_12_1 H19_12_1 H20_12_1 H21_12_1 H22_12_1 H23_12_1) ?_
  refine next_profile (row_verification h c12v5 H00_12_5 H01_12_5 H02_12_5 H03_12_5 H04_12_5 H05_12_5 H06_12_5 H07_12_5 H08_12_5 H09_12_5 H10_12_5 H11_12_5 H12_12_5 H13_12_5 H14_12_5 H15_12_5 H16_12_5 H17_12_5 H18_12_5 H19_12_5 H20_12_5 H21_12_5 H22_12_5 H23_12_5) ?_
  refine next_profile (row_verification h c13v0 H00_13_0 H01_13_0 H02_13_0 H03_13_0 H04_13_0 H05_13_0 H06_13_0 H07_13_0 H08_13_0 H09_13_0 H10_13_0 H11_13_0 H12_13_0 H13_13_0 H14_13_0 H15_13_0 H16_13_0 H17_13_0 H18_13_0 H19_13_0 H20_13_0 H21_13_0 H22_13_0 H23_13_0) ?_
  refine next_profile (row_verification h c15v1 H00_15_1 H01_15_1 H02_15_1 H03_15_1 H04_15_1 H05_15_1 H06_15_1 H07_15_1 H08_15_1 H09_15_1 H10_15_1 H11_15_1 H12_15_1 H13_15_1 H14_15_1 H15_15_1 H16_15_1 H17_15_1 H18_15_1 H19_15_1 H20_15_1 H21_15_1 H22_15_1 H23_15_1) ?_
  refine next_profile (row_verification h c15v2 H00_15_2 H01_15_2 H02_15_2 H03_15_2 H04_15_2 H05_15_2 H06_15_2 H07_15_2 H08_15_2 H09_15_2 H10_15_2 H11_15_2 H12_15_2 H13_15_2 H14_15_2 H15_15_2 H16_15_2 H17_15_2 H18_15_2 H19_15_2 H20_15_2 H21_15_2 H22_15_2 H23_15_2) ?_
  refine next_profile (row_verification h c15v4 H00_15_4 H01_15_4 H02_15_4 H03_15_4 H04_15_4 H05_15_4 H06_15_4 H07_15_4 H08_15_4 H09_15_4 H10_15_4 H11_15_4 H12_15_4 H13_15_4 H14_15_4 H15_15_4 H16_15_4 H17_15_4 H18_15_4 H19_15_4 H20_15_4 H21_15_4 H22_15_4 H23_15_4) ?_
  refine next_profile (row_verification h c15v7 H00_15_7 H01_15_7 H02_15_7 H03_15_7 H04_15_7 H05_15_7 H06_15_7 H07_15_7 H08_15_7 H09_15_7 H10_15_7 H11_15_7 H12_15_7 H13_15_7 H14_15_7 H15_15_7 H16_15_7 H17_15_7 H18_15_7 H19_15_7 H20_15_7 H21_15_7 H22_15_7 H23_15_7) ?_
  refine next_profile (row_verification h c15v8 H00_15_8 H01_15_8 H02_15_8 H03_15_8 H04_15_8 H05_15_8 H06_15_8 H07_15_8 H08_15_8 H09_15_8 H10_15_8 H11_15_8 H12_15_8 H13_15_8 H14_15_8 H15_15_8 H16_15_8 H17_15_8 H18_15_8 H19_15_8 H20_15_8 H21_15_8 H22_15_8 H23_15_8) ?_
  refine next_profile (row_verification h c15v11 H00_15_11 H01_15_11 H02_15_11 H03_15_11 H04_15_11 H05_15_11 H06_15_11 H07_15_11 H08_15_11 H09_15_11 H10_15_11 H11_15_11 H12_15_11 H13_15_11 H14_15_11 H15_15_11 H16_15_11 H17_15_11 H18_15_11 H19_15_11 H20_15_11 H21_15_11 H22_15_11 H23_15_11) ?_
  refine next_profile (row_verification h c15v13 H00_15_13 H01_15_13 H02_15_13 H03_15_13 H04_15_13 H05_15_13 H06_15_13 H07_15_13 H08_15_13 H09_15_13 H10_15_13 H11_15_13 H12_15_13 H13_15_13 H14_15_13 H15_15_13 H16_15_13 H17_15_13 H18_15_13 H19_15_13 H20_15_13 H21_15_13 H22_15_13 H23_15_13) ?_
  refine next_profile (row_verification h c15v14 H00_15_14 H01_15_14 H02_15_14 H03_15_14 H04_15_14 H05_15_14 H06_15_14 H07_15_14 H08_15_14 H09_15_14 H10_15_14 H11_15_14 H12_15_14 H13_15_14 H14_15_14 H15_15_14 H16_15_14 H17_15_14 H18_15_14 H19_15_14 H20_15_14 H21_15_14 H22_15_14 H23_15_14) ?_
  refine next_profile (row_verification h c16v1 H00_16_1 H01_16_1 H02_16_1 H03_16_1 H04_16_1 H05_16_1 H06_16_1 H07_16_1 H08_16_1 H09_16_1 H10_16_1 H11_16_1 H12_16_1 H13_16_1 H14_16_1 H15_16_1 H16_16_1 H17_16_1 H18_16_1 H19_16_1 H20_16_1 H21_16_1 H22_16_1 H23_16_1) ?_
  refine next_profile (row_verification h c17v0 H00_17_0 H01_17_0 H02_17_0 H03_17_0 H04_17_0 H05_17_0 H06_17_0 H07_17_0 H08_17_0 H09_17_0 H10_17_0 H11_17_0 H12_17_0 H13_17_0 H14_17_0 H15_17_0 H16_17_0 H17_17_0 H18_17_0 H19_17_0 H20_17_0 H21_17_0 H22_17_0 H23_17_0) ?_
  refine next_profile (row_verification h c19v0 H00_19_0 H01_19_0 H02_19_0 H03_19_0 H04_19_0 H05_19_0 H06_19_0 H07_19_0 H08_19_0 H09_19_0 H10_19_0 H11_19_0 H12_19_0 H13_19_0 H14_19_0 H15_19_0 H16_19_0 H17_19_0 H18_19_0 H19_19_0 H20_19_0 H21_19_0 H22_19_0 H23_19_0) ?_
  refine next_profile (row_verification h c20v1 H00_20_1 H01_20_1 H02_20_1 H03_20_1 H04_20_1 H05_20_1 H06_20_1 H07_20_1 H08_20_1 H09_20_1 H10_20_1 H11_20_1 H12_20_1 H13_20_1 H14_20_1 H15_20_1 H16_20_1 H17_20_1 H18_20_1 H19_20_1 H20_20_1 H21_20_1 H22_20_1 H23_20_1) ?_
  refine next_profile (row_verification h c20v3 H00_20_3 H01_20_3 H02_20_3 H03_20_3 H04_20_3 H05_20_3 H06_20_3 H07_20_3 H08_20_3 H09_20_3 H10_20_3 H11_20_3 H12_20_3 H13_20_3 H14_20_3 H15_20_3 H16_20_3 H17_20_3 H18_20_3 H19_20_3 H20_20_3 H21_20_3 H22_20_3 H23_20_3) ?_
  refine next_profile (row_verification h c20v7 H00_20_7 H01_20_7 H02_20_7 H03_20_7 H04_20_7 H05_20_7 H06_20_7 H07_20_7 H08_20_7 H09_20_7 H10_20_7 H11_20_7 H12_20_7 H13_20_7 H14_20_7 H15_20_7 H16_20_7 H17_20_7 H18_20_7 H19_20_7 H20_20_7 H21_20_7 H22_20_7 H23_20_7) ?_
  refine next_profile (row_verification h c20v9 H00_20_9 H01_20_9 H02_20_9 H03_20_9 H04_20_9 H05_20_9 H06_20_9 H07_20_9 H08_20_9 H09_20_9 H10_20_9 H11_20_9 H12_20_9 H13_20_9 H14_20_9 H15_20_9 H16_20_9 H17_20_9 H18_20_9 H19_20_9 H20_20_9 H21_20_9 H22_20_9 H23_20_9) ?_
  refine next_profile (row_verification h c21v1 H00_21_1 H01_21_1 H02_21_1 H03_21_1 H04_21_1 H05_21_1 H06_21_1 H07_21_1 H08_21_1 H09_21_1 H10_21_1 H11_21_1 H12_21_1 H13_21_1 H14_21_1 H15_21_1 H16_21_1 H17_21_1 H18_21_1 H19_21_1 H20_21_1 H21_21_1 H22_21_1 H23_21_1) ?_
  refine next_profile (row_verification h c21v2 H00_21_2 H01_21_2 H02_21_2 H03_21_2 H04_21_2 H05_21_2 H06_21_2 H07_21_2 H08_21_2 H09_21_2 H10_21_2 H11_21_2 H12_21_2 H13_21_2 H14_21_2 H15_21_2 H16_21_2 H17_21_2 H18_21_2 H19_21_2 H20_21_2 H21_21_2 H22_21_2 H23_21_2) ?_
  refine next_profile (row_verification h c23v0 H00_23_0 H01_23_0 H02_23_0 H03_23_0 H04_23_0 H05_23_0 H06_23_0 H07_23_0 H08_23_0 H09_23_0 H10_23_0 H11_23_0 H12_23_0 H13_23_0 H14_23_0 H15_23_0 H16_23_0 H17_23_0 H18_23_0 H19_23_0 H20_23_0 H21_23_0 H22_23_0 H23_23_0) ?_
  refine next_profile (row_verification h c24v1 H00_24_1 H01_24_1 H02_24_1 H03_24_1 H04_24_1 H05_24_1 H06_24_1 H07_24_1 H08_24_1 H09_24_1 H10_24_1 H11_24_1 H12_24_1 H13_24_1 H14_24_1 H15_24_1 H16_24_1 H17_24_1 H18_24_1 H19_24_1 H20_24_1 H21_24_1 H22_24_1 H23_24_1) ?_
  refine next_profile (row_verification h c24v5 H00_24_5 H01_24_5 H02_24_5 H03_24_5 H04_24_5 H05_24_5 H06_24_5 H07_24_5 H08_24_5 H09_24_5 H10_24_5 H11_24_5 H12_24_5 H13_24_5 H14_24_5 H15_24_5 H16_24_5 H17_24_5 H18_24_5 H19_24_5 H20_24_5 H21_24_5 H22_24_5 H23_24_5) ?_
  refine next_profile (row_verification h c25v1 H00_25_1 H01_25_1 H02_25_1 H03_25_1 H04_25_1 H05_25_1 H06_25_1 H07_25_1 H08_25_1 H09_25_1 H10_25_1 H11_25_1 H12_25_1 H13_25_1 H14_25_1 H15_25_1 H16_25_1 H17_25_1 H18_25_1 H19_25_1 H20_25_1 H21_25_1 H22_25_1 H23_25_1) ?_
  refine next_profile (row_verification h c25v2 H00_25_2 H01_25_2 H02_25_2 H03_25_2 H04_25_2 H05_25_2 H06_25_2 H07_25_2 H08_25_2 H09_25_2 H10_25_2 H11_25_2 H12_25_2 H13_25_2 H14_25_2 H15_25_2 H16_25_2 H17_25_2 H18_25_2 H19_25_2 H20_25_2 H21_25_2 H22_25_2 H23_25_2) ?_
  refine next_profile (row_verification h c25v3 H00_25_3 H01_25_3 H02_25_3 H03_25_3 H04_25_3 H05_25_3 H06_25_3 H07_25_3 H08_25_3 H09_25_3 H10_25_3 H11_25_3 H12_25_3 H13_25_3 H14_25_3 H15_25_3 H16_25_3 H17_25_3 H18_25_3 H19_25_3 H20_25_3 H21_25_3 H22_25_3 H23_25_3) ?_
  refine next_profile (row_verification h c25v4 H00_25_4 H01_25_4 H02_25_4 H03_25_4 H04_25_4 H05_25_4 H06_25_4 H07_25_4 H08_25_4 H09_25_4 H10_25_4 H11_25_4 H12_25_4 H13_25_4 H14_25_4 H15_25_4 H16_25_4 H17_25_4 H18_25_4 H19_25_4 H20_25_4 H21_25_4 H22_25_4 H23_25_4) ?_
  refine next_profile (row_verification h c27v1 H00_27_1 H01_27_1 H02_27_1 H03_27_1 H04_27_1 H05_27_1 H06_27_1 H07_27_1 H08_27_1 H09_27_1 H10_27_1 H11_27_1 H12_27_1 H13_27_1 H14_27_1 H15_27_1 H16_27_1 H17_27_1 H18_27_1 H19_27_1 H20_27_1 H21_27_1 H22_27_1 H23_27_1) ?_
  refine next_profile (row_verification h c27v2 H00_27_2 H01_27_2 H02_27_2 H03_27_2 H04_27_2 H05_27_2 H06_27_2 H07_27_2 H08_27_2 H09_27_2 H10_27_2 H11_27_2 H12_27_2 H13_27_2 H14_27_2 H15_27_2 H16_27_2 H17_27_2 H18_27_2 H19_27_2 H20_27_2 H21_27_2 H22_27_2 H23_27_2) ?_
  refine next_profile (row_verification h c28v1 H00_28_1 H01_28_1 H02_28_1 H03_28_1 H04_28_1 H05_28_1 H06_28_1 H07_28_1 H08_28_1 H09_28_1 H10_28_1 H11_28_1 H12_28_1 H13_28_1 H14_28_1 H15_28_1 H16_28_1 H17_28_1 H18_28_1 H19_28_1 H20_28_1 H21_28_1 H22_28_1 H23_28_1) ?_
  refine next_profile (row_verification h c29v0 H00_29_0 H01_29_0 H02_29_0 H03_29_0 H04_29_0 H05_29_0 H06_29_0 H07_29_0 H08_29_0 H09_29_0 H10_29_0 H11_29_0 H12_29_0 H13_29_0 H14_29_0 H15_29_0 H16_29_0 H17_29_0 H18_29_0 H19_29_0 H20_29_0 H21_29_0 H22_29_0 H23_29_0) ?_
  refine next_profile (row_verification h c31v0 H00_31_0 H01_31_0 H02_31_0 H03_31_0 H04_31_0 H05_31_0 H06_31_0 H07_31_0 H08_31_0 H09_31_0 H10_31_0 H11_31_0 H12_31_0 H13_31_0 H14_31_0 H15_31_0 H16_31_0 H17_31_0 H18_31_0 H19_31_0 H20_31_0 H21_31_0 H22_31_0 H23_31_0) ?_
  refine next_profile (row_verification h c32v1 H00_32_1 H01_32_1 H02_32_1 H03_32_1 H04_32_1 H05_32_1 H06_32_1 H07_32_1 H08_32_1 H09_32_1 H10_32_1 H11_32_1 H12_32_1 H13_32_1 H14_32_1 H15_32_1 H16_32_1 H17_32_1 H18_32_1 H19_32_1 H20_32_1 H21_32_1 H22_32_1 H23_32_1) ?_
  refine next_profile (row_verification h c33v1 H00_33_1 H01_33_1 H02_33_1 H03_33_1 H04_33_1 H05_33_1 H06_33_1 H07_33_1 H08_33_1 H09_33_1 H10_33_1 H11_33_1 H12_33_1 H13_33_1 H14_33_1 H15_33_1 H16_33_1 H17_33_1 H18_33_1 H19_33_1 H20_33_1 H21_33_1 H22_33_1 H23_33_1) ?_
  refine next_profile (row_verification h c33v2 H00_33_2 H01_33_2 H02_33_2 H03_33_2 H04_33_2 H05_33_2 H06_33_2 H07_33_2 H08_33_2 H09_33_2 H10_33_2 H11_33_2 H12_33_2 H13_33_2 H14_33_2 H15_33_2 H16_33_2 H17_33_2 H18_33_2 H19_33_2 H20_33_2 H21_33_2 H22_33_2 H23_33_2) ?_
  refine next_profile (row_verification h c35v1 H00_35_1 H01_35_1 H02_35_1 H03_35_1 H04_35_1 H05_35_1 H06_35_1 H07_35_1 H08_35_1 H09_35_1 H10_35_1 H11_35_1 H12_35_1 H13_35_1 H14_35_1 H15_35_1 H16_35_1 H17_35_1 H18_35_1 H19_35_1 H20_35_1 H21_35_1 H22_35_1 H23_35_1) ?_
  refine next_profile (row_verification h c35v2 H00_35_2 H01_35_2 H02_35_2 H03_35_2 H04_35_2 H05_35_2 H06_35_2 H07_35_2 H08_35_2 H09_35_2 H10_35_2 H11_35_2 H12_35_2 H13_35_2 H14_35_2 H15_35_2 H16_35_2 H17_35_2 H18_35_2 H19_35_2 H20_35_2 H21_35_2 H22_35_2 H23_35_2) ?_
  refine next_profile (row_verification h c35v3 H00_35_3 H01_35_3 H02_35_3 H03_35_3 H04_35_3 H05_35_3 H06_35_3 H07_35_3 H08_35_3 H09_35_3 H10_35_3 H11_35_3 H12_35_3 H13_35_3 H14_35_3 H15_35_3 H16_35_3 H17_35_3 H18_35_3 H19_35_3 H20_35_3 H21_35_3 H22_35_3 H23_35_3) ?_
  refine next_profile (row_verification h c35v4 H00_35_4 H01_35_4 H02_35_4 H03_35_4 H04_35_4 H05_35_4 H06_35_4 H07_35_4 H08_35_4 H09_35_4 H10_35_4 H11_35_4 H12_35_4 H13_35_4 H14_35_4 H15_35_4 H16_35_4 H17_35_4 H18_35_4 H19_35_4 H20_35_4 H21_35_4 H22_35_4 H23_35_4) ?_
  refine next_profile (row_verification h c36v1 H00_36_1 H01_36_1 H02_36_1 H03_36_1 H04_36_1 H05_36_1 H06_36_1 H07_36_1 H08_36_1 H09_36_1 H10_36_1 H11_36_1 H12_36_1 H13_36_1 H14_36_1 H15_36_1 H16_36_1 H17_36_1 H18_36_1 H19_36_1 H20_36_1 H21_36_1 H22_36_1 H23_36_1) ?_
  refine next_profile (row_verification h c36v5 H00_36_5 H01_36_5 H02_36_5 H03_36_5 H04_36_5 H05_36_5 H06_36_5 H07_36_5 H08_36_5 H09_36_5 H10_36_5 H11_36_5 H12_36_5 H13_36_5 H14_36_5 H15_36_5 H16_36_5 H17_36_5 H18_36_5 H19_36_5 H20_36_5 H21_36_5 H22_36_5 H23_36_5) ?_
  refine next_profile (row_verification h c37v0 H00_37_0 H01_37_0 H02_37_0 H03_37_0 H04_37_0 H05_37_0 H06_37_0 H07_37_0 H08_37_0 H09_37_0 H10_37_0 H11_37_0 H12_37_0 H13_37_0 H14_37_0 H15_37_0 H16_37_0 H17_37_0 H18_37_0 H19_37_0 H20_37_0 H21_37_0 H22_37_0 H23_37_0) ?_
  refine next_profile (row_verification h c39v1 H00_39_1 H01_39_1 H02_39_1 H03_39_1 H04_39_1 H05_39_1 H06_39_1 H07_39_1 H08_39_1 H09_39_1 H10_39_1 H11_39_1 H12_39_1 H13_39_1 H14_39_1 H15_39_1 H16_39_1 H17_39_1 H18_39_1 H19_39_1 H20_39_1 H21_39_1 H22_39_1 H23_39_1) ?_
  refine next_profile (row_verification h c39v2 H00_39_2 H01_39_2 H02_39_2 H03_39_2 H04_39_2 H05_39_2 H06_39_2 H07_39_2 H08_39_2 H09_39_2 H10_39_2 H11_39_2 H12_39_2 H13_39_2 H14_39_2 H15_39_2 H16_39_2 H17_39_2 H18_39_2 H19_39_2 H20_39_2 H21_39_2 H22_39_2 H23_39_2) ?_
  refine next_profile (row_verification h c40v1 H00_40_1 H01_40_1 H02_40_1 H03_40_1 H04_40_1 H05_40_1 H06_40_1 H07_40_1 H08_40_1 H09_40_1 H10_40_1 H11_40_1 H12_40_1 H13_40_1 H14_40_1 H15_40_1 H16_40_1 H17_40_1 H18_40_1 H19_40_1 H20_40_1 H21_40_1 H22_40_1 H23_40_1) ?_
  refine next_profile (row_verification h c40v3 H00_40_3 H01_40_3 H02_40_3 H03_40_3 H04_40_3 H05_40_3 H06_40_3 H07_40_3 H08_40_3 H09_40_3 H10_40_3 H11_40_3 H12_40_3 H13_40_3 H14_40_3 H15_40_3 H16_40_3 H17_40_3 H18_40_3 H19_40_3 H20_40_3 H21_40_3 H22_40_3 H23_40_3) ?_
  refine next_profile (row_verification h c40v7 H00_40_7 H01_40_7 H02_40_7 H03_40_7 H04_40_7 H05_40_7 H06_40_7 H07_40_7 H08_40_7 H09_40_7 H10_40_7 H11_40_7 H12_40_7 H13_40_7 H14_40_7 H15_40_7 H16_40_7 H17_40_7 H18_40_7 H19_40_7 H20_40_7 H21_40_7 H22_40_7 H23_40_7) ?_
  refine next_profile (row_verification h c40v9 H00_40_9 H01_40_9 H02_40_9 H03_40_9 H04_40_9 H05_40_9 H06_40_9 H07_40_9 H08_40_9 H09_40_9 H10_40_9 H11_40_9 H12_40_9 H13_40_9 H14_40_9 H15_40_9 H16_40_9 H17_40_9 H18_40_9 H19_40_9 H20_40_9 H21_40_9 H22_40_9 H23_40_9) ?_
  refine next_profile (row_verification h c41v0 H00_41_0 H01_41_0 H02_41_0 H03_41_0 H04_41_0 H05_41_0 H06_41_0 H07_41_0 H08_41_0 H09_41_0 H10_41_0 H11_41_0 H12_41_0 H13_41_0 H14_41_0 H15_41_0 H16_41_0 H17_41_0 H18_41_0 H19_41_0 H20_41_0 H21_41_0 H22_41_0 H23_41_0) ?_
  refine next_profile (row_verification h c43v0 H00_43_0 H01_43_0 H02_43_0 H03_43_0 H04_43_0 H05_43_0 H06_43_0 H07_43_0 H08_43_0 H09_43_0 H10_43_0 H11_43_0 H12_43_0 H13_43_0 H14_43_0 H15_43_0 H16_43_0 H17_43_0 H18_43_0 H19_43_0 H20_43_0 H21_43_0 H22_43_0 H23_43_0) ?_
  refine next_profile (row_verification h c44v1 H00_44_1 H01_44_1 H02_44_1 H03_44_1 H04_44_1 H05_44_1 H06_44_1 H07_44_1 H08_44_1 H09_44_1 H10_44_1 H11_44_1 H12_44_1 H13_44_1 H14_44_1 H15_44_1 H16_44_1 H17_44_1 H18_44_1 H19_44_1 H20_44_1 H21_44_1 H22_44_1 H23_44_1) ?_
  refine next_profile (row_verification h c45v1 H00_45_1 H01_45_1 H02_45_1 H03_45_1 H04_45_1 H05_45_1 H06_45_1 H07_45_1 H08_45_1 H09_45_1 H10_45_1 H11_45_1 H12_45_1 H13_45_1 H14_45_1 H15_45_1 H16_45_1 H17_45_1 H18_45_1 H19_45_1 H20_45_1 H21_45_1 H22_45_1 H23_45_1) ?_
  refine next_profile (row_verification h c45v2 H00_45_2 H01_45_2 H02_45_2 H03_45_2 H04_45_2 H05_45_2 H06_45_2 H07_45_2 H08_45_2 H09_45_2 H10_45_2 H11_45_2 H12_45_2 H13_45_2 H14_45_2 H15_45_2 H16_45_2 H17_45_2 H18_45_2 H19_45_2 H20_45_2 H21_45_2 H22_45_2 H23_45_2) ?_
  refine next_profile (row_verification h c45v4 H00_45_4 H01_45_4 H02_45_4 H03_45_4 H04_45_4 H05_45_4 H06_45_4 H07_45_4 H08_45_4 H09_45_4 H10_45_4 H11_45_4 H12_45_4 H13_45_4 H14_45_4 H15_45_4 H16_45_4 H17_45_4 H18_45_4 H19_45_4 H20_45_4 H21_45_4 H22_45_4 H23_45_4) ?_
  refine next_profile (row_verification h c45v7 H00_45_7 H01_45_7 H02_45_7 H03_45_7 H04_45_7 H05_45_7 H06_45_7 H07_45_7 H08_45_7 H09_45_7 H10_45_7 H11_45_7 H12_45_7 H13_45_7 H14_45_7 H15_45_7 H16_45_7 H17_45_7 H18_45_7 H19_45_7 H20_45_7 H21_45_7 H22_45_7 H23_45_7) ?_
  refine next_profile (row_verification h c45v8 H00_45_8 H01_45_8 H02_45_8 H03_45_8 H04_45_8 H05_45_8 H06_45_8 H07_45_8 H08_45_8 H09_45_8 H10_45_8 H11_45_8 H12_45_8 H13_45_8 H14_45_8 H15_45_8 H16_45_8 H17_45_8 H18_45_8 H19_45_8 H20_45_8 H21_45_8 H22_45_8 H23_45_8) ?_
  refine next_profile (row_verification h c45v11 H00_45_11 H01_45_11 H02_45_11 H03_45_11 H04_45_11 H05_45_11 H06_45_11 H07_45_11 H08_45_11 H09_45_11 H10_45_11 H11_45_11 H12_45_11 H13_45_11 H14_45_11 H15_45_11 H16_45_11 H17_45_11 H18_45_11 H19_45_11 H20_45_11 H21_45_11 H22_45_11 H23_45_11) ?_
  refine next_profile (row_verification h c45v13 H00_45_13 H01_45_13 H02_45_13 H03_45_13 H04_45_13 H05_45_13 H06_45_13 H07_45_13 H08_45_13 H09_45_13 H10_45_13 H11_45_13 H12_45_13 H13_45_13 H14_45_13 H15_45_13 H16_45_13 H17_45_13 H18_45_13 H19_45_13 H20_45_13 H21_45_13 H22_45_13 H23_45_13) ?_
  refine next_profile (row_verification h c45v14 H00_45_14 H01_45_14 H02_45_14 H03_45_14 H04_45_14 H05_45_14 H06_45_14 H07_45_14 H08_45_14 H09_45_14 H10_45_14 H11_45_14 H12_45_14 H13_45_14 H14_45_14 H15_45_14 H16_45_14 H17_45_14 H18_45_14 H19_45_14 H20_45_14 H21_45_14 H22_45_14 H23_45_14) ?_
  refine next_profile (row_verification h c47v0 H00_47_0 H01_47_0 H02_47_0 H03_47_0 H04_47_0 H05_47_0 H06_47_0 H07_47_0 H08_47_0 H09_47_0 H10_47_0 H11_47_0 H12_47_0 H13_47_0 H14_47_0 H15_47_0 H16_47_0 H17_47_0 H18_47_0 H19_47_0 H20_47_0 H21_47_0 H22_47_0 H23_47_0) ?_
  refine next_profile (row_verification h c48v1 H00_48_1 H01_48_1 H02_48_1 H03_48_1 H04_48_1 H05_48_1 H06_48_1 H07_48_1 H08_48_1 H09_48_1 H10_48_1 H11_48_1 H12_48_1 H13_48_1 H14_48_1 H15_48_1 H16_48_1 H17_48_1 H18_48_1 H19_48_1 H20_48_1 H21_48_1 H22_48_1 H23_48_1) ?_
  refine next_profile (row_verification h c48v5 H00_48_5 H01_48_5 H02_48_5 H03_48_5 H04_48_5 H05_48_5 H06_48_5 H07_48_5 H08_48_5 H09_48_5 H10_48_5 H11_48_5 H12_48_5 H13_48_5 H14_48_5 H15_48_5 H16_48_5 H17_48_5 H18_48_5 H19_48_5 H20_48_5 H21_48_5 H22_48_5 H23_48_5) ?_
  refine next_profile (row_verification h c49v0 H00_49_0 H01_49_0 H02_49_0 H03_49_0 H04_49_0 H05_49_0 H06_49_0 H07_49_0 H08_49_0 H09_49_0 H10_49_0 H11_49_0 H12_49_0 H13_49_0 H14_49_0 H15_49_0 H16_49_0 H17_49_0 H18_49_0 H19_49_0 H20_49_0 H21_49_0 H22_49_0 H23_49_0) ?_
  refine next_profile (row_verification h c51v1 H00_51_1 H01_51_1 H02_51_1 H03_51_1 H04_51_1 H05_51_1 H06_51_1 H07_51_1 H08_51_1 H09_51_1 H10_51_1 H11_51_1 H12_51_1 H13_51_1 H14_51_1 H15_51_1 H16_51_1 H17_51_1 H18_51_1 H19_51_1 H20_51_1 H21_51_1 H22_51_1 H23_51_1) ?_
  refine next_profile (row_verification h c51v2 H00_51_2 H01_51_2 H02_51_2 H03_51_2 H04_51_2 H05_51_2 H06_51_2 H07_51_2 H08_51_2 H09_51_2 H10_51_2 H11_51_2 H12_51_2 H13_51_2 H14_51_2 H15_51_2 H16_51_2 H17_51_2 H18_51_2 H19_51_2 H20_51_2 H21_51_2 H22_51_2 H23_51_2) ?_
  refine next_profile (row_verification h c52v1 H00_52_1 H01_52_1 H02_52_1 H03_52_1 H04_52_1 H05_52_1 H06_52_1 H07_52_1 H08_52_1 H09_52_1 H10_52_1 H11_52_1 H12_52_1 H13_52_1 H14_52_1 H15_52_1 H16_52_1 H17_52_1 H18_52_1 H19_52_1 H20_52_1 H21_52_1 H22_52_1 H23_52_1) ?_
  refine next_profile (row_verification h c53v0 H00_53_0 H01_53_0 H02_53_0 H03_53_0 H04_53_0 H05_53_0 H06_53_0 H07_53_0 H08_53_0 H09_53_0 H10_53_0 H11_53_0 H12_53_0 H13_53_0 H14_53_0 H15_53_0 H16_53_0 H17_53_0 H18_53_0 H19_53_0 H20_53_0 H21_53_0 H22_53_0 H23_53_0) ?_
  refine next_profile (row_verification h c55v1 H00_55_1 H01_55_1 H02_55_1 H03_55_1 H04_55_1 H05_55_1 H06_55_1 H07_55_1 H08_55_1 H09_55_1 H10_55_1 H11_55_1 H12_55_1 H13_55_1 H14_55_1 H15_55_1 H16_55_1 H17_55_1 H18_55_1 H19_55_1 H20_55_1 H21_55_1 H22_55_1 H23_55_1) ?_
  refine next_profile (row_verification h c55v2 H00_55_2 H01_55_2 H02_55_2 H03_55_2 H04_55_2 H05_55_2 H06_55_2 H07_55_2 H08_55_2 H09_55_2 H10_55_2 H11_55_2 H12_55_2 H13_55_2 H14_55_2 H15_55_2 H16_55_2 H17_55_2 H18_55_2 H19_55_2 H20_55_2 H21_55_2 H22_55_2 H23_55_2) ?_
  refine next_profile (row_verification h c55v3 H00_55_3 H01_55_3 H02_55_3 H03_55_3 H04_55_3 H05_55_3 H06_55_3 H07_55_3 H08_55_3 H09_55_3 H10_55_3 H11_55_3 H12_55_3 H13_55_3 H14_55_3 H15_55_3 H16_55_3 H17_55_3 H18_55_3 H19_55_3 H20_55_3 H21_55_3 H22_55_3 H23_55_3) ?_
  refine next_profile (row_verification h c55v4 H00_55_4 H01_55_4 H02_55_4 H03_55_4 H04_55_4 H05_55_4 H06_55_4 H07_55_4 H08_55_4 H09_55_4 H10_55_4 H11_55_4 H12_55_4 H13_55_4 H14_55_4 H15_55_4 H16_55_4 H17_55_4 H18_55_4 H19_55_4 H20_55_4 H21_55_4 H22_55_4 H23_55_4) ?_
  refine next_profile (row_verification h c56v1 H00_56_1 H01_56_1 H02_56_1 H03_56_1 H04_56_1 H05_56_1 H06_56_1 H07_56_1 H08_56_1 H09_56_1 H10_56_1 H11_56_1 H12_56_1 H13_56_1 H14_56_1 H15_56_1 H16_56_1 H17_56_1 H18_56_1 H19_56_1 H20_56_1 H21_56_1 H22_56_1 H23_56_1) ?_
  refine next_profile (row_verification h c57v1 H00_57_1 H01_57_1 H02_57_1 H03_57_1 H04_57_1 H05_57_1 H06_57_1 H07_57_1 H08_57_1 H09_57_1 H10_57_1 H11_57_1 H12_57_1 H13_57_1 H14_57_1 H15_57_1 H16_57_1 H17_57_1 H18_57_1 H19_57_1 H20_57_1 H21_57_1 H22_57_1 H23_57_1) ?_
  refine next_profile (row_verification h c57v2 H00_57_2 H01_57_2 H02_57_2 H03_57_2 H04_57_2 H05_57_2 H06_57_2 H07_57_2 H08_57_2 H09_57_2 H10_57_2 H11_57_2 H12_57_2 H13_57_2 H14_57_2 H15_57_2 H16_57_2 H17_57_2 H18_57_2 H19_57_2 H20_57_2 H21_57_2 H22_57_2 H23_57_2) ?_
  refine next_profile (row_verification h c59v0 H00_59_0 H01_59_0 H02_59_0 H03_59_0 H04_59_0 H05_59_0 H06_59_0 H07_59_0 H08_59_0 H09_59_0 H10_59_0 H11_59_0 H12_59_0 H13_59_0 H14_59_0 H15_59_0 H16_59_0 H17_59_0 H18_59_0 H19_59_0 H20_59_0 H21_59_0 H22_59_0 H23_59_0) ?_
  refine next_profile (row_verification h c60v1 H00_60_1 H01_60_1 H02_60_1 H03_60_1 H04_60_1 H05_60_1 H06_60_1 H07_60_1 H08_60_1 H09_60_1 H10_60_1 H11_60_1 H12_60_1 H13_60_1 H14_60_1 H15_60_1 H16_60_1 H17_60_1 H18_60_1 H19_60_1 H20_60_1 H21_60_1 H22_60_1 H23_60_1) ?_
  refine next_profile (row_verification h c60v7 H00_60_7 H01_60_7 H02_60_7 H03_60_7 H04_60_7 H05_60_7 H06_60_7 H07_60_7 H08_60_7 H09_60_7 H10_60_7 H11_60_7 H12_60_7 H13_60_7 H14_60_7 H15_60_7 H16_60_7 H17_60_7 H18_60_7 H19_60_7 H20_60_7 H21_60_7 H22_60_7 H23_60_7) ?_
  refine next_profile (row_verification h c60v11 H00_60_11 H01_60_11 H02_60_11 H03_60_11 H04_60_11 H05_60_11 H06_60_11 H07_60_11 H08_60_11 H09_60_11 H10_60_11 H11_60_11 H12_60_11 H13_60_11 H14_60_11 H15_60_11 H16_60_11 H17_60_11 H18_60_11 H19_60_11 H20_60_11 H21_60_11 H22_60_11 H23_60_11) ?_
  refine next_profile (row_verification h c60v13 H00_60_13 H01_60_13 H02_60_13 H03_60_13 H04_60_13 H05_60_13 H06_60_13 H07_60_13 H08_60_13 H09_60_13 H10_60_13 H11_60_13 H12_60_13 H13_60_13 H14_60_13 H15_60_13 H16_60_13 H17_60_13 H18_60_13 H19_60_13 H20_60_13 H21_60_13 H22_60_13 H23_60_13) ?_
  refine next_profile (row_verification h c60v17 H00_60_17 H01_60_17 H02_60_17 H03_60_17 H04_60_17 H05_60_17 H06_60_17 H07_60_17 H08_60_17 H09_60_17 H10_60_17 H11_60_17 H12_60_17 H13_60_17 H14_60_17 H15_60_17 H16_60_17 H17_60_17 H18_60_17 H19_60_17 H20_60_17 H21_60_17 H22_60_17 H23_60_17) ?_
  refine next_profile (row_verification h c60v19 H00_60_19 H01_60_19 H02_60_19 H03_60_19 H04_60_19 H05_60_19 H06_60_19 H07_60_19 H08_60_19 H09_60_19 H10_60_19 H11_60_19 H12_60_19 H13_60_19 H14_60_19 H15_60_19 H16_60_19 H17_60_19 H18_60_19 H19_60_19 H20_60_19 H21_60_19 H22_60_19 H23_60_19) ?_
  refine next_profile (row_verification h c60v23 H00_60_23 H01_60_23 H02_60_23 H03_60_23 H04_60_23 H05_60_23 H06_60_23 H07_60_23 H08_60_23 H09_60_23 H10_60_23 H11_60_23 H12_60_23 H13_60_23 H14_60_23 H15_60_23 H16_60_23 H17_60_23 H18_60_23 H19_60_23 H20_60_23 H21_60_23 H22_60_23 H23_60_23) ?_
  refine next_profile (row_verification h c60v29 H00_60_29 H01_60_29 H02_60_29 H03_60_29 H04_60_29 H05_60_29 H06_60_29 H07_60_29 H08_60_29 H09_60_29 H10_60_29 H11_60_29 H12_60_29 H13_60_29 H14_60_29 H15_60_29 H16_60_29 H17_60_29 H18_60_29 H19_60_29 H20_60_29 H21_60_29 H22_60_29 H23_60_29) ?_
  refine next_profile (row_verification h c61v0 H00_61_0 H01_61_0 H02_61_0 H03_61_0 H04_61_0 H05_61_0 H06_61_0 H07_61_0 H08_61_0 H09_61_0 H10_61_0 H11_61_0 H12_61_0 H13_61_0 H14_61_0 H15_61_0 H16_61_0 H17_61_0 H18_61_0 H19_61_0 H20_61_0 H21_61_0 H22_61_0 H23_61_0) ?_
  refine next_profile (row_verification h c63v1 H00_63_1 H01_63_1 H02_63_1 H03_63_1 H04_63_1 H05_63_1 H06_63_1 H07_63_1 H08_63_1 H09_63_1 H10_63_1 H11_63_1 H12_63_1 H13_63_1 H14_63_1 H15_63_1 H16_63_1 H17_63_1 H18_63_1 H19_63_1 H20_63_1 H21_63_1 H22_63_1 H23_63_1) ?_
  refine next_profile (row_verification h c63v2 H00_63_2 H01_63_2 H02_63_2 H03_63_2 H04_63_2 H05_63_2 H06_63_2 H07_63_2 H08_63_2 H09_63_2 H10_63_2 H11_63_2 H12_63_2 H13_63_2 H14_63_2 H15_63_2 H16_63_2 H17_63_2 H18_63_2 H19_63_2 H20_63_2 H21_63_2 H22_63_2 H23_63_2) ?_
  refine next_profile (row_verification h c64v1 H00_64_1 H01_64_1 H02_64_1 H03_64_1 H04_64_1 H05_64_1 H06_64_1 H07_64_1 H08_64_1 H09_64_1 H10_64_1 H11_64_1 H12_64_1 H13_64_1 H14_64_1 H15_64_1 H16_64_1 H17_64_1 H18_64_1 H19_64_1 H20_64_1 H21_64_1 H22_64_1 H23_64_1) ?_
  refine next_profile (row_verification h c65v1 H00_65_1 H01_65_1 H02_65_1 H03_65_1 H04_65_1 H05_65_1 H06_65_1 H07_65_1 H08_65_1 H09_65_1 H10_65_1 H11_65_1 H12_65_1 H13_65_1 H14_65_1 H15_65_1 H16_65_1 H17_65_1 H18_65_1 H19_65_1 H20_65_1 H21_65_1 H22_65_1 H23_65_1) ?_
  refine next_profile (row_verification h c65v2 H00_65_2 H01_65_2 H02_65_2 H03_65_2 H04_65_2 H05_65_2 H06_65_2 H07_65_2 H08_65_2 H09_65_2 H10_65_2 H11_65_2 H12_65_2 H13_65_2 H14_65_2 H15_65_2 H16_65_2 H17_65_2 H18_65_2 H19_65_2 H20_65_2 H21_65_2 H22_65_2 H23_65_2) ?_
  refine next_profile (row_verification h c65v3 H00_65_3 H01_65_3 H02_65_3 H03_65_3 H04_65_3 H05_65_3 H06_65_3 H07_65_3 H08_65_3 H09_65_3 H10_65_3 H11_65_3 H12_65_3 H13_65_3 H14_65_3 H15_65_3 H16_65_3 H17_65_3 H18_65_3 H19_65_3 H20_65_3 H21_65_3 H22_65_3 H23_65_3) ?_
  refine next_profile (row_verification h c65v4 H00_65_4 H01_65_4 H02_65_4 H03_65_4 H04_65_4 H05_65_4 H06_65_4 H07_65_4 H08_65_4 H09_65_4 H10_65_4 H11_65_4 H12_65_4 H13_65_4 H14_65_4 H15_65_4 H16_65_4 H17_65_4 H18_65_4 H19_65_4 H20_65_4 H21_65_4 H22_65_4 H23_65_4) ?_
  refine next_profile (row_verification h c67v0 H00_67_0 H01_67_0 H02_67_0 H03_67_0 H04_67_0 H05_67_0 H06_67_0 H07_67_0 H08_67_0 H09_67_0 H10_67_0 H11_67_0 H12_67_0 H13_67_0 H14_67_0 H15_67_0 H16_67_0 H17_67_0 H18_67_0 H19_67_0 H20_67_0 H21_67_0 H22_67_0 H23_67_0) ?_
  refine next_profile (row_verification h c68v1 H00_68_1 H01_68_1 H02_68_1 H03_68_1 H04_68_1 H05_68_1 H06_68_1 H07_68_1 H08_68_1 H09_68_1 H10_68_1 H11_68_1 H12_68_1 H13_68_1 H14_68_1 H15_68_1 H16_68_1 H17_68_1 H18_68_1 H19_68_1 H20_68_1 H21_68_1 H22_68_1 H23_68_1) ?_
  refine next_profile (row_verification h c69v1 H00_69_1 H01_69_1 H02_69_1 H03_69_1 H04_69_1 H05_69_1 H06_69_1 H07_69_1 H08_69_1 H09_69_1 H10_69_1 H11_69_1 H12_69_1 H13_69_1 H14_69_1 H15_69_1 H16_69_1 H17_69_1 H18_69_1 H19_69_1 H20_69_1 H21_69_1 H22_69_1 H23_69_1) ?_
  refine next_profile (row_verification h c69v2 H00_69_2 H01_69_2 H02_69_2 H03_69_2 H04_69_2 H05_69_2 H06_69_2 H07_69_2 H08_69_2 H09_69_2 H10_69_2 H11_69_2 H12_69_2 H13_69_2 H14_69_2 H15_69_2 H16_69_2 H17_69_2 H18_69_2 H19_69_2 H20_69_2 H21_69_2 H22_69_2 H23_69_2) ?_
  refine next_profile (row_verification h c71v0 H00_71_0 H01_71_0 H02_71_0 H03_71_0 H04_71_0 H05_71_0 H06_71_0 H07_71_0 H08_71_0 H09_71_0 H10_71_0 H11_71_0 H12_71_0 H13_71_0 H14_71_0 H15_71_0 H16_71_0 H17_71_0 H18_71_0 H19_71_0 H20_71_0 H21_71_0 H22_71_0 H23_71_0) ?_
  refine next_profile (row_verification h c72v1 H00_72_1 H01_72_1 H02_72_1 H03_72_1 H04_72_1 H05_72_1 H06_72_1 H07_72_1 H08_72_1 H09_72_1 H10_72_1 H11_72_1 H12_72_1 H13_72_1 H14_72_1 H15_72_1 H16_72_1 H17_72_1 H18_72_1 H19_72_1 H20_72_1 H21_72_1 H22_72_1 H23_72_1) ?_
  refine next_profile (row_verification h c72v5 H00_72_5 H01_72_5 H02_72_5 H03_72_5 H04_72_5 H05_72_5 H06_72_5 H07_72_5 H08_72_5 H09_72_5 H10_72_5 H11_72_5 H12_72_5 H13_72_5 H14_72_5 H15_72_5 H16_72_5 H17_72_5 H18_72_5 H19_72_5 H20_72_5 H21_72_5 H22_72_5 H23_72_5) ?_
  refine next_profile (row_verification h c73v0 H00_73_0 H01_73_0 H02_73_0 H03_73_0 H04_73_0 H05_73_0 H06_73_0 H07_73_0 H08_73_0 H09_73_0 H10_73_0 H11_73_0 H12_73_0 H13_73_0 H14_73_0 H15_73_0 H16_73_0 H17_73_0 H18_73_0 H19_73_0 H20_73_0 H21_73_0 H22_73_0 H23_73_0) ?_
  refine next_profile (row_verification h c75v1 H00_75_1 H01_75_1 H02_75_1 H03_75_1 H04_75_1 H05_75_1 H06_75_1 H07_75_1 H08_75_1 H09_75_1 H10_75_1 H11_75_1 H12_75_1 H13_75_1 H14_75_1 H15_75_1 H16_75_1 H17_75_1 H18_75_1 H19_75_1 H20_75_1 H21_75_1 H22_75_1 H23_75_1) ?_
  refine next_profile (row_verification h c75v2 H00_75_2 H01_75_2 H02_75_2 H03_75_2 H04_75_2 H05_75_2 H06_75_2 H07_75_2 H08_75_2 H09_75_2 H10_75_2 H11_75_2 H12_75_2 H13_75_2 H14_75_2 H15_75_2 H16_75_2 H17_75_2 H18_75_2 H19_75_2 H20_75_2 H21_75_2 H22_75_2 H23_75_2) ?_
  refine next_profile (row_verification h c75v4 H00_75_4 H01_75_4 H02_75_4 H03_75_4 H04_75_4 H05_75_4 H06_75_4 H07_75_4 H08_75_4 H09_75_4 H10_75_4 H11_75_4 H12_75_4 H13_75_4 H14_75_4 H15_75_4 H16_75_4 H17_75_4 H18_75_4 H19_75_4 H20_75_4 H21_75_4 H22_75_4 H23_75_4) ?_
  refine next_profile (row_verification h c75v7 H00_75_7 H01_75_7 H02_75_7 H03_75_7 H04_75_7 H05_75_7 H06_75_7 H07_75_7 H08_75_7 H09_75_7 H10_75_7 H11_75_7 H12_75_7 H13_75_7 H14_75_7 H15_75_7 H16_75_7 H17_75_7 H18_75_7 H19_75_7 H20_75_7 H21_75_7 H22_75_7 H23_75_7) ?_
  refine next_profile (row_verification h c75v8 H00_75_8 H01_75_8 H02_75_8 H03_75_8 H04_75_8 H05_75_8 H06_75_8 H07_75_8 H08_75_8 H09_75_8 H10_75_8 H11_75_8 H12_75_8 H13_75_8 H14_75_8 H15_75_8 H16_75_8 H17_75_8 H18_75_8 H19_75_8 H20_75_8 H21_75_8 H22_75_8 H23_75_8) ?_
  refine next_profile (row_verification h c75v11 H00_75_11 H01_75_11 H02_75_11 H03_75_11 H04_75_11 H05_75_11 H06_75_11 H07_75_11 H08_75_11 H09_75_11 H10_75_11 H11_75_11 H12_75_11 H13_75_11 H14_75_11 H15_75_11 H16_75_11 H17_75_11 H18_75_11 H19_75_11 H20_75_11 H21_75_11 H22_75_11 H23_75_11) ?_
  refine next_profile (row_verification h c75v13 H00_75_13 H01_75_13 H02_75_13 H03_75_13 H04_75_13 H05_75_13 H06_75_13 H07_75_13 H08_75_13 H09_75_13 H10_75_13 H11_75_13 H12_75_13 H13_75_13 H14_75_13 H15_75_13 H16_75_13 H17_75_13 H18_75_13 H19_75_13 H20_75_13 H21_75_13 H22_75_13 H23_75_13) ?_
  refine next_profile (row_verification h c75v14 H00_75_14 H01_75_14 H02_75_14 H03_75_14 H04_75_14 H05_75_14 H06_75_14 H07_75_14 H08_75_14 H09_75_14 H10_75_14 H11_75_14 H12_75_14 H13_75_14 H14_75_14 H15_75_14 H16_75_14 H17_75_14 H18_75_14 H19_75_14 H20_75_14 H21_75_14 H22_75_14 H23_75_14) ?_
  refine next_profile (row_verification h c76v1 H00_76_1 H01_76_1 H02_76_1 H03_76_1 H04_76_1 H05_76_1 H06_76_1 H07_76_1 H08_76_1 H09_76_1 H10_76_1 H11_76_1 H12_76_1 H13_76_1 H14_76_1 H15_76_1 H16_76_1 H17_76_1 H18_76_1 H19_76_1 H20_76_1 H21_76_1 H22_76_1 H23_76_1) ?_
  refine next_profile (row_verification h c77v0 H00_77_0 H01_77_0 H02_77_0 H03_77_0 H04_77_0 H05_77_0 H06_77_0 H07_77_0 H08_77_0 H09_77_0 H10_77_0 H11_77_0 H12_77_0 H13_77_0 H14_77_0 H15_77_0 H16_77_0 H17_77_0 H18_77_0 H19_77_0 H20_77_0 H21_77_0 H22_77_0 H23_77_0) ?_
  refine next_profile (row_verification h c79v0 H00_79_0 H01_79_0 H02_79_0 H03_79_0 H04_79_0 H05_79_0 H06_79_0 H07_79_0 H08_79_0 H09_79_0 H10_79_0 H11_79_0 H12_79_0 H13_79_0 H14_79_0 H15_79_0 H16_79_0 H17_79_0 H18_79_0 H19_79_0 H20_79_0 H21_79_0 H22_79_0 H23_79_0) ?_
  refine next_profile (row_verification h c80v1 H00_80_1 H01_80_1 H02_80_1 H03_80_1 H04_80_1 H05_80_1 H06_80_1 H07_80_1 H08_80_1 H09_80_1 H10_80_1 H11_80_1 H12_80_1 H13_80_1 H14_80_1 H15_80_1 H16_80_1 H17_80_1 H18_80_1 H19_80_1 H20_80_1 H21_80_1 H22_80_1 H23_80_1) ?_
  refine next_profile (row_verification h c80v3 H00_80_3 H01_80_3 H02_80_3 H03_80_3 H04_80_3 H05_80_3 H06_80_3 H07_80_3 H08_80_3 H09_80_3 H10_80_3 H11_80_3 H12_80_3 H13_80_3 H14_80_3 H15_80_3 H16_80_3 H17_80_3 H18_80_3 H19_80_3 H20_80_3 H21_80_3 H22_80_3 H23_80_3) ?_
  refine next_profile (row_verification h c80v7 H00_80_7 H01_80_7 H02_80_7 H03_80_7 H04_80_7 H05_80_7 H06_80_7 H07_80_7 H08_80_7 H09_80_7 H10_80_7 H11_80_7 H12_80_7 H13_80_7 H14_80_7 H15_80_7 H16_80_7 H17_80_7 H18_80_7 H19_80_7 H20_80_7 H21_80_7 H22_80_7 H23_80_7) ?_
  refine next_profile (row_verification h c80v9 H00_80_9 H01_80_9 H02_80_9 H03_80_9 H04_80_9 H05_80_9 H06_80_9 H07_80_9 H08_80_9 H09_80_9 H10_80_9 H11_80_9 H12_80_9 H13_80_9 H14_80_9 H15_80_9 H16_80_9 H17_80_9 H18_80_9 H19_80_9 H20_80_9 H21_80_9 H22_80_9 H23_80_9) ?_
  refine next_profile (row_verification h c81v1 H00_81_1 H01_81_1 H02_81_1 H03_81_1 H04_81_1 H05_81_1 H06_81_1 H07_81_1 H08_81_1 H09_81_1 H10_81_1 H11_81_1 H12_81_1 H13_81_1 H14_81_1 H15_81_1 H16_81_1 H17_81_1 H18_81_1 H19_81_1 H20_81_1 H21_81_1 H22_81_1 H23_81_1) ?_
  refine next_profile (row_verification h c81v2 H00_81_2 H01_81_2 H02_81_2 H03_81_2 H04_81_2 H05_81_2 H06_81_2 H07_81_2 H08_81_2 H09_81_2 H10_81_2 H11_81_2 H12_81_2 H13_81_2 H14_81_2 H15_81_2 H16_81_2 H17_81_2 H18_81_2 H19_81_2 H20_81_2 H21_81_2 H22_81_2 H23_81_2) ?_
  refine next_profile (row_verification h c83v0 H00_83_0 H01_83_0 H02_83_0 H03_83_0 H04_83_0 H05_83_0 H06_83_0 H07_83_0 H08_83_0 H09_83_0 H10_83_0 H11_83_0 H12_83_0 H13_83_0 H14_83_0 H15_83_0 H16_83_0 H17_83_0 H18_83_0 H19_83_0 H20_83_0 H21_83_0 H22_83_0 H23_83_0) ?_
  refine next_profile (row_verification h c84v1 H00_84_1 H01_84_1 H02_84_1 H03_84_1 H04_84_1 H05_84_1 H06_84_1 H07_84_1 H08_84_1 H09_84_1 H10_84_1 H11_84_1 H12_84_1 H13_84_1 H14_84_1 H15_84_1 H16_84_1 H17_84_1 H18_84_1 H19_84_1 H20_84_1 H21_84_1 H22_84_1 H23_84_1) ?_
  refine next_profile (row_verification h c84v5 H00_84_5 H01_84_5 H02_84_5 H03_84_5 H04_84_5 H05_84_5 H06_84_5 H07_84_5 H08_84_5 H09_84_5 H10_84_5 H11_84_5 H12_84_5 H13_84_5 H14_84_5 H15_84_5 H16_84_5 H17_84_5 H18_84_5 H19_84_5 H20_84_5 H21_84_5 H22_84_5 H23_84_5) ?_
  refine next_profile (row_verification h c85v1 H00_85_1 H01_85_1 H02_85_1 H03_85_1 H04_85_1 H05_85_1 H06_85_1 H07_85_1 H08_85_1 H09_85_1 H10_85_1 H11_85_1 H12_85_1 H13_85_1 H14_85_1 H15_85_1 H16_85_1 H17_85_1 H18_85_1 H19_85_1 H20_85_1 H21_85_1 H22_85_1 H23_85_1) ?_
  refine next_profile (row_verification h c85v2 H00_85_2 H01_85_2 H02_85_2 H03_85_2 H04_85_2 H05_85_2 H06_85_2 H07_85_2 H08_85_2 H09_85_2 H10_85_2 H11_85_2 H12_85_2 H13_85_2 H14_85_2 H15_85_2 H16_85_2 H17_85_2 H18_85_2 H19_85_2 H20_85_2 H21_85_2 H22_85_2 H23_85_2) ?_
  refine next_profile (row_verification h c85v3 H00_85_3 H01_85_3 H02_85_3 H03_85_3 H04_85_3 H05_85_3 H06_85_3 H07_85_3 H08_85_3 H09_85_3 H10_85_3 H11_85_3 H12_85_3 H13_85_3 H14_85_3 H15_85_3 H16_85_3 H17_85_3 H18_85_3 H19_85_3 H20_85_3 H21_85_3 H22_85_3 H23_85_3) ?_
  refine next_profile (row_verification h c85v4 H00_85_4 H01_85_4 H02_85_4 H03_85_4 H04_85_4 H05_85_4 H06_85_4 H07_85_4 H08_85_4 H09_85_4 H10_85_4 H11_85_4 H12_85_4 H13_85_4 H14_85_4 H15_85_4 H16_85_4 H17_85_4 H18_85_4 H19_85_4 H20_85_4 H21_85_4 H22_85_4 H23_85_4) ?_
  refine next_profile (row_verification h c87v1 H00_87_1 H01_87_1 H02_87_1 H03_87_1 H04_87_1 H05_87_1 H06_87_1 H07_87_1 H08_87_1 H09_87_1 H10_87_1 H11_87_1 H12_87_1 H13_87_1 H14_87_1 H15_87_1 H16_87_1 H17_87_1 H18_87_1 H19_87_1 H20_87_1 H21_87_1 H22_87_1 H23_87_1) ?_
  refine next_profile (row_verification h c87v2 H00_87_2 H01_87_2 H02_87_2 H03_87_2 H04_87_2 H05_87_2 H06_87_2 H07_87_2 H08_87_2 H09_87_2 H10_87_2 H11_87_2 H12_87_2 H13_87_2 H14_87_2 H15_87_2 H16_87_2 H17_87_2 H18_87_2 H19_87_2 H20_87_2 H21_87_2 H22_87_2 H23_87_2) ?_
  refine next_profile (row_verification h c88v1 H00_88_1 H01_88_1 H02_88_1 H03_88_1 H04_88_1 H05_88_1 H06_88_1 H07_88_1 H08_88_1 H09_88_1 H10_88_1 H11_88_1 H12_88_1 H13_88_1 H14_88_1 H15_88_1 H16_88_1 H17_88_1 H18_88_1 H19_88_1 H20_88_1 H21_88_1 H22_88_1 H23_88_1) ?_
  refine next_profile (row_verification h c89v0 H00_89_0 H01_89_0 H02_89_0 H03_89_0 H04_89_0 H05_89_0 H06_89_0 H07_89_0 H08_89_0 H09_89_0 H10_89_0 H11_89_0 H12_89_0 H13_89_0 H14_89_0 H15_89_0 H16_89_0 H17_89_0 H18_89_0 H19_89_0 H20_89_0 H21_89_0 H22_89_0 H23_89_0) ?_
  refine next_profile (row_verification h c91v0 H00_91_0 H01_91_0 H02_91_0 H03_91_0 H04_91_0 H05_91_0 H06_91_0 H07_91_0 H08_91_0 H09_91_0 H10_91_0 H11_91_0 H12_91_0 H13_91_0 H14_91_0 H15_91_0 H16_91_0 H17_91_0 H18_91_0 H19_91_0 H20_91_0 H21_91_0 H22_91_0 H23_91_0) ?_
  refine next_profile (row_verification h c92v1 H00_92_1 H01_92_1 H02_92_1 H03_92_1 H04_92_1 H05_92_1 H06_92_1 H07_92_1 H08_92_1 H09_92_1 H10_92_1 H11_92_1 H12_92_1 H13_92_1 H14_92_1 H15_92_1 H16_92_1 H17_92_1 H18_92_1 H19_92_1 H20_92_1 H21_92_1 H22_92_1 H23_92_1) ?_
  refine next_profile (row_verification h c93v1 H00_93_1 H01_93_1 H02_93_1 H03_93_1 H04_93_1 H05_93_1 H06_93_1 H07_93_1 H08_93_1 H09_93_1 H10_93_1 H11_93_1 H12_93_1 H13_93_1 H14_93_1 H15_93_1 H16_93_1 H17_93_1 H18_93_1 H19_93_1 H20_93_1 H21_93_1 H22_93_1 H23_93_1) ?_
  refine next_profile (row_verification h c93v2 H00_93_2 H01_93_2 H02_93_2 H03_93_2 H04_93_2 H05_93_2 H06_93_2 H07_93_2 H08_93_2 H09_93_2 H10_93_2 H11_93_2 H12_93_2 H13_93_2 H14_93_2 H15_93_2 H16_93_2 H17_93_2 H18_93_2 H19_93_2 H20_93_2 H21_93_2 H22_93_2 H23_93_2) ?_
  refine next_profile (row_verification h c95v1 H00_95_1 H01_95_1 H02_95_1 H03_95_1 H04_95_1 H05_95_1 H06_95_1 H07_95_1 H08_95_1 H09_95_1 H10_95_1 H11_95_1 H12_95_1 H13_95_1 H14_95_1 H15_95_1 H16_95_1 H17_95_1 H18_95_1 H19_95_1 H20_95_1 H21_95_1 H22_95_1 H23_95_1) ?_
  refine next_profile (row_verification h c95v2 H00_95_2 H01_95_2 H02_95_2 H03_95_2 H04_95_2 H05_95_2 H06_95_2 H07_95_2 H08_95_2 H09_95_2 H10_95_2 H11_95_2 H12_95_2 H13_95_2 H14_95_2 H15_95_2 H16_95_2 H17_95_2 H18_95_2 H19_95_2 H20_95_2 H21_95_2 H22_95_2 H23_95_2) ?_
  refine next_profile (row_verification h c95v3 H00_95_3 H01_95_3 H02_95_3 H03_95_3 H04_95_3 H05_95_3 H06_95_3 H07_95_3 H08_95_3 H09_95_3 H10_95_3 H11_95_3 H12_95_3 H13_95_3 H14_95_3 H15_95_3 H16_95_3 H17_95_3 H18_95_3 H19_95_3 H20_95_3 H21_95_3 H22_95_3 H23_95_3) ?_
  refine next_profile (row_verification h c95v4 H00_95_4 H01_95_4 H02_95_4 H03_95_4 H04_95_4 H05_95_4 H06_95_4 H07_95_4 H08_95_4 H09_95_4 H10_95_4 H11_95_4 H12_95_4 H13_95_4 H14_95_4 H15_95_4 H16_95_4 H17_95_4 H18_95_4 H19_95_4 H20_95_4 H21_95_4 H22_95_4 H23_95_4) ?_
  refine next_profile (row_verification h c96v1 H00_96_1 H01_96_1 H02_96_1 H03_96_1 H04_96_1 H05_96_1 H06_96_1 H07_96_1 H08_96_1 H09_96_1 H10_96_1 H11_96_1 H12_96_1 H13_96_1 H14_96_1 H15_96_1 H16_96_1 H17_96_1 H18_96_1 H19_96_1 H20_96_1 H21_96_1 H22_96_1 H23_96_1) ?_
  refine next_profile (row_verification h c96v5 H00_96_5 H01_96_5 H02_96_5 H03_96_5 H04_96_5 H05_96_5 H06_96_5 H07_96_5 H08_96_5 H09_96_5 H10_96_5 H11_96_5 H12_96_5 H13_96_5 H14_96_5 H15_96_5 H16_96_5 H17_96_5 H18_96_5 H19_96_5 H20_96_5 H21_96_5 H22_96_5 H23_96_5) ?_
  refine next_profile (row_verification h c97v0 H00_97_0 H01_97_0 H02_97_0 H03_97_0 H04_97_0 H05_97_0 H06_97_0 H07_97_0 H08_97_0 H09_97_0 H10_97_0 H11_97_0 H12_97_0 H13_97_0 H14_97_0 H15_97_0 H16_97_0 H17_97_0 H18_97_0 H19_97_0 H20_97_0 H21_97_0 H22_97_0 H23_97_0) ?_
  refine next_profile (row_verification h c99v1 H00_99_1 H01_99_1 H02_99_1 H03_99_1 H04_99_1 H05_99_1 H06_99_1 H07_99_1 H08_99_1 H09_99_1 H10_99_1 H11_99_1 H12_99_1 H13_99_1 H14_99_1 H15_99_1 H16_99_1 H17_99_1 H18_99_1 H19_99_1 H20_99_1 H21_99_1 H22_99_1 H23_99_1) ?_
  refine next_profile (row_verification h c99v2 H00_99_2 H01_99_2 H02_99_2 H03_99_2 H04_99_2 H05_99_2 H06_99_2 H07_99_2 H08_99_2 H09_99_2 H10_99_2 H11_99_2 H12_99_2 H13_99_2 H14_99_2 H15_99_2 H16_99_2 H17_99_2 H18_99_2 H19_99_2 H20_99_2 H21_99_2 H22_99_2 H23_99_2) ?_
  refine next_profile (row_verification h c100v1 H00_100_1 H01_100_1 H02_100_1 H03_100_1 H04_100_1 H05_100_1 H06_100_1 H07_100_1 H08_100_1 H09_100_1 H10_100_1 H11_100_1 H12_100_1 H13_100_1 H14_100_1 H15_100_1 H16_100_1 H17_100_1 H18_100_1 H19_100_1 H20_100_1 H21_100_1 H22_100_1 H23_100_1) ?_
  refine next_profile (row_verification h c100v3 H00_100_3 H01_100_3 H02_100_3 H03_100_3 H04_100_3 H05_100_3 H06_100_3 H07_100_3 H08_100_3 H09_100_3 H10_100_3 H11_100_3 H12_100_3 H13_100_3 H14_100_3 H15_100_3 H16_100_3 H17_100_3 H18_100_3 H19_100_3 H20_100_3 H21_100_3 H22_100_3 H23_100_3) ?_
  refine next_profile (row_verification h c100v7 H00_100_7 H01_100_7 H02_100_7 H03_100_7 H04_100_7 H05_100_7 H06_100_7 H07_100_7 H08_100_7 H09_100_7 H10_100_7 H11_100_7 H12_100_7 H13_100_7 H14_100_7 H15_100_7 H16_100_7 H17_100_7 H18_100_7 H19_100_7 H20_100_7 H21_100_7 H22_100_7 H23_100_7) ?_
  refine next_profile (row_verification h c100v9 H00_100_9 H01_100_9 H02_100_9 H03_100_9 H04_100_9 H05_100_9 H06_100_9 H07_100_9 H08_100_9 H09_100_9 H10_100_9 H11_100_9 H12_100_9 H13_100_9 H14_100_9 H15_100_9 H16_100_9 H17_100_9 H18_100_9 H19_100_9 H20_100_9 H21_100_9 H22_100_9 H23_100_9) ?_
  refine next_profile (row_verification h c101v0 H00_101_0 H01_101_0 H02_101_0 H03_101_0 H04_101_0 H05_101_0 H06_101_0 H07_101_0 H08_101_0 H09_101_0 H10_101_0 H11_101_0 H12_101_0 H13_101_0 H14_101_0 H15_101_0 H16_101_0 H17_101_0 H18_101_0 H19_101_0 H20_101_0 H21_101_0 H22_101_0 H23_101_0) ?_
  refine next_profile (row_verification h c103v0 H00_103_0 H01_103_0 H02_103_0 H03_103_0 H04_103_0 H05_103_0 H06_103_0 H07_103_0 H08_103_0 H09_103_0 H10_103_0 H11_103_0 H12_103_0 H13_103_0 H14_103_0 H15_103_0 H16_103_0 H17_103_0 H18_103_0 H19_103_0 H20_103_0 H21_103_0 H22_103_0 H23_103_0) ?_
  refine next_profile (row_verification h c104v1 H00_104_1 H01_104_1 H02_104_1 H03_104_1 H04_104_1 H05_104_1 H06_104_1 H07_104_1 H08_104_1 H09_104_1 H10_104_1 H11_104_1 H12_104_1 H13_104_1 H14_104_1 H15_104_1 H16_104_1 H17_104_1 H18_104_1 H19_104_1 H20_104_1 H21_104_1 H22_104_1 H23_104_1) ?_
  refine next_profile (row_verification h c105v1 H00_105_1 H01_105_1 H02_105_1 H03_105_1 H04_105_1 H05_105_1 H06_105_1 H07_105_1 H08_105_1 H09_105_1 H10_105_1 H11_105_1 H12_105_1 H13_105_1 H14_105_1 H15_105_1 H16_105_1 H17_105_1 H18_105_1 H19_105_1 H20_105_1 H21_105_1 H22_105_1 H23_105_1) ?_
  refine next_profile (row_verification h c105v2 H00_105_2 H01_105_2 H02_105_2 H03_105_2 H04_105_2 H05_105_2 H06_105_2 H07_105_2 H08_105_2 H09_105_2 H10_105_2 H11_105_2 H12_105_2 H13_105_2 H14_105_2 H15_105_2 H16_105_2 H17_105_2 H18_105_2 H19_105_2 H20_105_2 H21_105_2 H22_105_2 H23_105_2) ?_
  refine next_profile (row_verification h c105v4 H00_105_4 H01_105_4 H02_105_4 H03_105_4 H04_105_4 H05_105_4 H06_105_4 H07_105_4 H08_105_4 H09_105_4 H10_105_4 H11_105_4 H12_105_4 H13_105_4 H14_105_4 H15_105_4 H16_105_4 H17_105_4 H18_105_4 H19_105_4 H20_105_4 H21_105_4 H22_105_4 H23_105_4) ?_
  refine next_profile (row_verification h c105v7 H00_105_7 H01_105_7 H02_105_7 H03_105_7 H04_105_7 H05_105_7 H06_105_7 H07_105_7 H08_105_7 H09_105_7 H10_105_7 H11_105_7 H12_105_7 H13_105_7 H14_105_7 H15_105_7 H16_105_7 H17_105_7 H18_105_7 H19_105_7 H20_105_7 H21_105_7 H22_105_7 H23_105_7) ?_
  refine next_profile (row_verification h c105v8 H00_105_8 H01_105_8 H02_105_8 H03_105_8 H04_105_8 H05_105_8 H06_105_8 H07_105_8 H08_105_8 H09_105_8 H10_105_8 H11_105_8 H12_105_8 H13_105_8 H14_105_8 H15_105_8 H16_105_8 H17_105_8 H18_105_8 H19_105_8 H20_105_8 H21_105_8 H22_105_8 H23_105_8) ?_
  refine next_profile (row_verification h c105v11 H00_105_11 H01_105_11 H02_105_11 H03_105_11 H04_105_11 H05_105_11 H06_105_11 H07_105_11 H08_105_11 H09_105_11 H10_105_11 H11_105_11 H12_105_11 H13_105_11 H14_105_11 H15_105_11 H16_105_11 H17_105_11 H18_105_11 H19_105_11 H20_105_11 H21_105_11 H22_105_11 H23_105_11) ?_
  refine next_profile (row_verification h c105v13 H00_105_13 H01_105_13 H02_105_13 H03_105_13 H04_105_13 H05_105_13 H06_105_13 H07_105_13 H08_105_13 H09_105_13 H10_105_13 H11_105_13 H12_105_13 H13_105_13 H14_105_13 H15_105_13 H16_105_13 H17_105_13 H18_105_13 H19_105_13 H20_105_13 H21_105_13 H22_105_13 H23_105_13) ?_
  refine next_profile (row_verification h c105v14 H00_105_14 H01_105_14 H02_105_14 H03_105_14 H04_105_14 H05_105_14 H06_105_14 H07_105_14 H08_105_14 H09_105_14 H10_105_14 H11_105_14 H12_105_14 H13_105_14 H14_105_14 H15_105_14 H16_105_14 H17_105_14 H18_105_14 H19_105_14 H20_105_14 H21_105_14 H22_105_14 H23_105_14) ?_
  simp


theorem complete : (let ψAP := fun (x : ℝ) (q a : ℕ) =>
    ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x) (hstop : x ≤ 7549852199),
        |ψAP x q a - x / (q.totient : ℝ)| < (9600 : ℝ) / 10 ^ 7 * x / Real.log x) := by
  intro ψAP q a x hq3 hq105 ha hx hstop
  exact partial_check G018Packed.small_base q a hq3 hq105 ha x (by norm_num at hx; exact hx) hstop

end
end G018StrictPrefix24

#print axioms G018StrictPrefix24.complete
