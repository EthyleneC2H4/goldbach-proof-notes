import Gauge
/-!
Independent consequences of finite interval data. All numerical inputs
are explicit hypotheses. The statements use the same normalization as
the frozen BMOR problem. OpenAI GPT-6 with Codex.
-/
namespace G018Wider
open Finset ArithmeticFunction G018AP
noncomputable section

def allClasses (M Q : Nat) (d : ℝ) : Prop :=
  ∀ q a : Nat, 3 ≤ q → q ≤ Q → a.Coprime q → Window q a 1 M d

def larger (d : ℝ) : Prop :=
  ∀ q a : Nat, 106 ≤ q → q ≤ 10000 → a.Coprime q → Window q a 1 8000000000 d

theorem combined (hs : APRange (10^13) (Real.sqrt 7/2)) {d : ℝ}
    (hl : larger d) (hd : d ≤ 5/4) :
    IsLeast {e : ℝ | allClasses 8000000000 10000 e} (Real.sqrt 7/2) := by
  constructor
  · intro q a hq hu ha x hx hy
    by_cases h : q ≤ 105
    · exact hs q a hq h ha x hx (hy.trans (by norm_num))
    have h5 : (5:ℝ)/4 ≤ Real.sqrt 7/2 := by
      nlinarith only [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
    exact (hl q a (by omega) hu ha x hx hy).trans
      (mul_le_mul_of_nonneg_right (hd.trans h5) (Real.sqrt_nonneg x))
  · intro c h
    exact lower_constant (M:=8000000000) (by decide)
      (fun q a hq hu => h q a hq (by omega))

variable {q a n : Nat}
def residues (q a n : Nat) := (range (n+1)).filter fun i => i%q = a%q
def primes (q a n : Nat) := (residues q a n).filter Nat.Prime
def theta (q a n : Nat) := ∑ i ∈ primes q a n, vonMangoldt i
def extra (q a n : Nat) := ∑ i ∈ residues q a n with ¬i.Prime, vonMangoldt i

theorem eq_sum (q a n : Nat) :
    mass q a n = ∑ i ∈ residues q a n, vonMangoldt i := by simp [mass,residues,sum_filter]

theorem split_mass (q a n : Nat) : mass q a n = theta q a n + extra q a n := by
  rw [eq_sum,theta,primes,extra,sum_filter_add_sum_filter_not]

theorem lower (q a n : Nat) : theta q a n ≤ mass q a n := by
  rw [split_mass]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vonMangoldt_nonneg)

theorem comparison (q a n : Nat) : mass (2*q) a n ≤ mass q a n := by
  rw [eq_sum,eq_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h₁, (show i ≡ a [MOD 2*q] from h₂).of_dvd (dvd_mul_left q 2)⟩

theorem loss_two (hq : Nat.Coprime 2 q) (ha : a.Coprime (2*q)) (n : Nat) :
    theta q a n ≤ mass (2*q) a n + Real.log 2 := by
  let S := primes q a n
  let T := residues (2*q) a n
  have hao := (Nat.prime_two.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right 2 q) ha).symm
  have hs : S \ T ⊆ {2} := by
    intro i hi
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp hi
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,he⟩ := mem_filter.mp hm
    have heven : 2 ∣ i := by
      by_contra ho
      have hd : i ≡ a [MOD 2] := by unfold Nat.ModEq; omega
      exact hnot (mem_filter.mpr ⟨hl,(Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨hd,he⟩⟩)
    exact mem_singleton.mpr ((hp.eq_one_or_self_of_dvd 2 heven).resolve_left (by decide)).symm
  have h₁ : (∑ i ∈ S \ T, vonMangoldt i) ≤ Real.log 2 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    rw [sum_singleton,vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h₂ : (∑ i ∈ S ∩ T, vonMangoldt i) ≤ mass (2*q) a n := by
    rw [eq_sum]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => vonMangoldt_nonneg)
  have heq := sum_sdiff (f:=fun i => vonMangoldt i) (show S ∩ T ⊆ S from inter_subset_left)
  have hdiff : S \ (S ∩ T) = S \ T := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [hdiff] at heq
  change (∑ i ∈ S, vonMangoldt i) ≤ _
  linarith only [h₁,h₂,heq]

def WindowData (q n : Nat) (x c d : ℝ) : Prop :=
  ∀ a : Nat, a.Coprime q →
    |theta q a n - x/q.totient| ≤ c * Real.sqrt x ∧ extra q a n ≤ d * Real.sqrt x

theorem odd_and_double {x c d : ℝ} (hq : Nat.Coprime 2 q) (hx : 8000000000 ≤ x)
    (hd : (8:ℝ)/1000000 ≤ d) (hw : WindowData q n x c d)
    {b : Nat} (hb : b = q ∨ b = 2*q) (ha : a.Coprime b) :
    |mass b a n - x/b.totient| ≤ (c+d)*Real.sqrt x := by
  have hq' : q ∣ b := by rcases hb with rfl|h <;> simp [*]
  have hd' : 0 ≤ d*Real.sqrt x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨ht,he⟩ := hw a (Nat.Coprime.of_dvd_right hq' ha)
  have hd2 : Real.log 2 ≤ d * Real.sqrt x := by
    have h90 : (89000:ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hv := mul_le_mul hd h90 (by norm_num) (by linarith)
    linarith only [Real.log_two_lt_d9,hv]
  have lo : theta q a n ≤ mass b a n + d * Real.sqrt x := by
    rcases hb with rfl|rfl
    · exact (lower _ _ _).trans (le_add_of_nonneg_right hd')
    · exact (loss_two hq ha _).trans (add_le_add_right hd2 _)
  have hi : mass b a n ≤ mass q a n := by rcases hb with rfl|rfl; exact le_rfl; exact comparison _ _ _
  have hφ : b.totient = q.totient := by
    rcases hb with rfl|rfl
    · rfl
    · rw [Nat.totient_mul hq,Nat.totient_prime Nat.prime_two,show 2-1 = (1:Nat) by rfl,one_mul]
  rw [hφ,abs_le]
  rw [split_mass q] at hi
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,he,lo,hi]
end
end G018Wider
#print axioms G018Wider.combined
#print axioms G018Wider.odd_and_double
