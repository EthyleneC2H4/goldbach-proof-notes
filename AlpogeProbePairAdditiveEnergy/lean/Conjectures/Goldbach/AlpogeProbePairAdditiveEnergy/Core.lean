import Mathlib

-- Finite orthogonal sieve. No distribution hypothesis on primes is used.
noncomputable section
namespace PairSieve
open Finset Real Filter
open scoped Topology BigOperators

abbrev PF := Finset ℕ
def modulus (s : PF) : ℕ := ∏ p ∈ s, p
def primes (s : PF) := ∀ p ∈ s, Nat.Prime p
def small (P : PF) (D : ℕ) := P.powerset.filter fun s => modulus s ≤ D
def term (w : ℕ → ℝ) (s : PF) := ∏ p ∈ s, w p
def mass (P : PF) (w : ℕ → ℝ) (D : ℕ) := ∑ s ∈ small P D, term w s

variable {s t P : PF} {m n p D z : ℕ}

lemma primes.mono (h : primes P) (hs : s ⊆ P) : primes s := fun p hp => h p (hs hp)
lemma primes.pos (h : primes P) : 0 < modulus P := prod_pos (fun p hp => (h p hp).pos)
lemma primes.ins (h : primes (insert p s)) : primes s := h.mono (subset_insert ..)
lemma primes.both (h : primes P) (hs : s ⊆ P) (ht : t ⊆ P) : primes (s ∪ t) :=
  h.mono (union_subset hs ht)
lemma mem_small : s ∈ small P D ↔ s ⊆ P ∧ modulus s ≤ D := by simp [small]

lemma modulus_inj (hp : primes P) (D : ℕ) : Set.InjOn modulus (small P D : Set PF) := by
  intro s hs t ht he
  have h₁ := Nat.primeFactors_prod (hp.mono (mem_small.mp hs).1)
  have h₂ := Nat.primeFactors_prod (hp.mono (mem_small.mp ht).1)
  exact h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂)

lemma small_card (hp : primes P) (D : ℕ) : (small P D).card ≤ D := by
  have h : Set.MapsTo modulus (small P D) (Icc 1 D) := fun a ha =>
    mem_Icc.mpr ⟨(hp.mono (mem_small.mp ha).1).pos,(mem_small.mp ha).2⟩
  simpa using card_le_card_of_injOn modulus h (modulus_inj hp D)

lemma crt (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (f g : ℕ → ℝ) (hf : ∀ x, f (x % m) = f x) (hg : ∀ x, g (x % n) = g x) :
    ∑ x ∈ range (m*n), f x * g x = (∑ x ∈ range m, f x) * ∑ x ∈ range n, g x := by
  let e := fun x => (x % m,x % n)
  have hi : Set.InjOn e (range (m*n)) := by
    intro x hx y hy h
    have h₁ : x ≡ y [MOD m] := congrArg Prod.fst h
    have h₂ : x ≡ y [MOD n] := congrArg Prod.snd h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have he : (range (m*n)).image e = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hm),mem_range.mpr (Nat.mod_lt x hn)⟩
    · rw [card_image_of_injOn hi,card_product,card_range,card_range,card_range]
  let F : ℕ × ℕ → ℝ := fun a => f a.1 * g a.2
  calc
    _ = ∑ x ∈ (range (m*n)).image e, F x := by
      rw [sum_image hi]
      exact sum_congr rfl fun x _ => by simp only [e,F,hf,hg]
    _ = _ := by rw [he,sum_product];simp only [F,Finset.sum_mul,Finset.mul_sum];exact sum_comm

def times (w : ℕ → ℕ → ℝ) (s : PF) (x : ℕ) := ∏ p ∈ s, w p x
def cycles (w : ℕ → ℕ → ℝ) := ∀ p x : ℕ, w p (x % p) = w p x

lemma period {w} (hw : cycles w) (s : PF) (x : ℕ) :
    times w s (x % modulus s) = times w s x := by
  refine prod_congr rfl fun p hp => ?_
  have hd : p ∣ modulus s := dvd_prod_of_mem (fun p => p) hp
  rw [← hw p (x % modulus s), Nat.mod_mod_of_dvd _ hd, hw]

lemma full (s : PF) (hs : primes s) (w : ℕ → ℕ → ℝ) (hw : cycles w) :
    ∑ x ∈ range (modulus s), times w s x = ∏ p ∈ s, ∑ x ∈ range p, w p x := by
  induction s using Finset.induction_on with
  | empty => simp [modulus,times]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self ..)
    have hc : p.Coprime (modulus s) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpr (hs.ins q hq)).mpr
        (fun e => hp (e.symm ▸ hq))
    have he : modulus (insert p s) = p*modulus s := prod_insert hp
    have hx (x) : times w (insert p s) x = w p x * times w s x := prod_insert hp
    simp only [he,hx]
    rw [crt hpr.pos hs.ins.pos hc (w p) (times w s) (hw p) (period hw s),ih hs.ins,prod_insert hp]

-- A final incomplete period costs at most its length.
lemma incomplete (f : ℕ → ℝ) (hm : 0 < m) (hf : ∀ x, f (x % m) = f x)
    (hb : ∀ x, f x ≤ 1) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∑ x ∈ range m, f x = m*a) (N : ℕ) :
    ∑ x ∈ range N, f x ≤ N*a + m := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N < m
    · apply le_trans (sum_le_card_nsmul _ _ 1 (fun i _ => hb i))
      rw [card_range, nsmul_eq_mul, mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast h.le)
    have hi := ih (N-m) (by omega)
    have he (x) : f (m+x) = f x := by rw [← hf (m+x), Nat.add_mod_left, hf]
    have ht : ∑ x ∈ range N, f x = (∑ x ∈ range m, f x) + ∑ x ∈ range (N-m), f x := by
      conv_lhs => rw [← Nat.add_sub_of_le (by omega : m ≤ N)]
      rw [sum_range_add]
      simp only [he]
    rw [ht,hs]
    rw [Nat.cast_sub (by omega : m ≤ N)] at hi
    linarith only [hi]

def rate (p : ℕ) := 4 / ((p:ℝ)-4)
def pulse (B : ℕ → PF) (p x : ℕ) := if x % p ∈ B p then (-1:ℝ) else rate p

structure Usable (P : PF) (B : ℕ → PF) : Prop where
  hp : primes P
  large : ∀ p ∈ P, 8 ≤ p
  sub : ∀ p ∈ P, B p ⊆ range p
  count : ∀ p ∈ P, (B p).card = 4

variable {B : ℕ → PF}

lemma rate_pos (hp : 8 ≤ p) : 0 < rate p := by
  unfold rate
  have ht : (8:ℝ) ≤ p := by exact_mod_cast hp
  exact div_pos (by norm_num) (by linarith)

lemma pulse_abs (h : Usable P B) (hp : p ∈ P) (x : ℕ) : |pulse B p x| ≤ 1 := by
  unfold pulse
  split
  · norm_num
  · have ht : (8:ℝ) ≤ p := by exact_mod_cast h.large p hp
    rw [abs_of_pos (rate_pos (h.large p hp))]
    exact (div_le_iff₀ (by linarith : (0:ℝ)<p-4)).mpr (by linarith)

lemma pulse_cycle (B : ℕ → PF) : cycles (pulse B) := by
  intro p x
  simp [pulse]

lemma pulse_sum (h : Usable P B) (hp : p ∈ P) (F : ℝ → ℝ) :
    ∑ x ∈ range p, F (pulse B p x) = 4*F (-1) + ((p:ℝ)-4)*F (rate p) := by
  have he : (range p).filter (· ∈ B p) = B p := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h' => h.sub p hp h'))
  have hh : ((range p).filter (fun x => x ∉ B p)).card + (B p).card = p := by
    conv_lhs => rhs; rw [← he]
    rw [add_comm,card_filter_add_card_filter_not,card_range]
  rw [h.count p hp] at hh
  rw [← sum_filter_add_sum_filter_not (range p) (· ∈ B p)]
  have h1 : ∀ x ∈ (range p).filter (· ∈ B p), F (pulse B p x) = F (-1) := by
    intro x hx
    obtain ⟨hr,hb⟩ := mem_filter.mp hx
    simp [pulse,Nat.mod_eq_of_lt (mem_range.mp hr),hb]
  have h2 : ∀ x ∈ (range p).filter (fun x => x ∉ B p), F (pulse B p x) = F (rate p) := by
    intro x hx
    obtain ⟨hr,hb⟩ := mem_filter.mp hx
    simp [pulse,Nat.mod_eq_of_lt (mem_range.mp hr),hb]
  rw [sum_congr rfl h1, sum_congr rfl h2, he, sum_const,sum_const,h.count p hp,
    nsmul_eq_mul,nsmul_eq_mul]
  have heq : (((range p).filter (fun x => x ∉ B p)).card : ℝ) + 4 = p := by exact_mod_cast hh
  rw [eq_sub_of_add_eq heq]
  norm_num

lemma pulse_zero (h : Usable P B) (hp : p ∈ P) : ∑ x ∈ range p, pulse B p x = 0 := by
  have he := pulse_sum h hp (fun x => x)
  have ht : (8:ℝ) ≤ p := by exact_mod_cast h.large p hp
  have hn : (p:ℝ)-4 ≠ 0 := by linarith
  dsimp only [rate] at he
  rw [he]
  field_simp
  ring

lemma pulse_sq (h : Usable P B) (hp : p ∈ P) :
    ∑ x ∈ range p, pulse B p x * pulse B p x = p * rate p := by
  have he := pulse_sum h hp (fun x => x*x)
  have ht : (8:ℝ) ≤ p := by exact_mod_cast h.large p hp
  have hn : (p:ℝ)-4 ≠ 0 := by linarith
  rw [he]
  unfold rate
  field_simp
  ring

def cross (B : ℕ → PF) (s t : PF) (p x : ℕ) : ℝ :=
  (if p ∈ s then pulse B p x else 1) * (if p ∈ t then pulse B p x else 1)

lemma cross_cycle (B : ℕ → PF) (s t : PF) : cycles (cross B s t) := by
  intro p x
  simp only [cross, pulse_cycle B p x]

lemma cross_eq (s t : PF) (x : ℕ) :
    times (cross B s t) (s ∪ t) x = times (pulse B) s x * times (pulse B) t x := by
  simp only [times, cross,prod_mul_distrib,prod_ite_mem]
  rw [inter_eq_right.mpr subset_union_left,inter_eq_right.mpr subset_union_right]

lemma cross_abs (h : Usable P B) (hs : s ⊆ P) (ht : t ⊆ P) (x : ℕ) :
    times (cross B s t) (s ∪ t) x ≤ 1 := by
  apply le_trans (le_abs_self _)
  unfold times
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p hp
  have hx := pulse_abs h ((union_subset hs ht) hp) x
  unfold cross
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_)
  · split
    · exact hx
    · simp
  · split
    · exact hx
    · simp

lemma orthogonal (h : Usable P B) (hs : s ⊆ P) (ht : t ⊆ P) :
    ∑ x ∈ range (modulus (s ∪ t)), times (cross B s t) (s ∪ t) x =
    (modulus (s ∪ t) : ℝ) * (if s = t then term rate s else 0) := by
  rw [full _ (h.hp.both hs ht) _ (cross_cycle B s t)]
  by_cases he : s = t
  · subst t
    rw [union_idempotent,ite_eq_left rfl]
    unfold modulus term
    rw [Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    simpa only [cross,ite_eq_left hp] using pulse_sq h (hs hp)
  · rw [ite_eq_right he,mul_zero]
    have hex : ∃ p, (p ∈ s ∧ p ∉ t) ∨ (p ∈ t ∧ p ∉ s) := by
      by_contra! hn
      apply he
      ext p
      exact ⟨(hn p).1,(hn p).2⟩
    obtain ⟨p,hp⟩ := hex
    rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
    · apply prod_eq_zero (mem_union_left _ ha)
      simpa [cross,ha,hb] using pulse_zero h (hs ha)
    · apply prod_eq_zero (mem_union_right _ ha)
      simpa [cross,ha,hb] using pulse_zero h (ht ha)

lemma cross_bound (h : Usable P B) (hs : s ∈ small P D) (ht : t ∈ small P D) (N : ℕ) :
    ∑ x ∈ range N, times (pulse B) s x * times (pulse B) t x ≤
      N * (if s = t then term rate s else (0:ℝ)) + (D:ℝ)^2 := by
  obtain ⟨hs',hds⟩ := mem_small.mp hs
  obtain ⟨ht',hdt⟩ := mem_small.mp ht
  have hmod : modulus (s ∪ t) ≤ D^2 := by
    have hi : 1 ≤ modulus (s ∩ t) := (h.hp.mono (inter_subset_left.trans hs')).pos
    calc
      _ ≤ modulus (s ∪ t) * modulus (s ∩ t) := Nat.le_mul_of_pos_right _ hi
      _ = modulus s * modulus t := prod_union_inter
      _ ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hds hdt
  have ha : 0 ≤ if s = t then term rate s else (0:ℝ) := by
    split
    · exact prod_nonneg fun p hp => (rate_pos (h.large _ (hs' hp))).le
    · exact le_rfl
  have hh := incomplete _ (h.hp.both hs' ht').pos (period (cross_cycle B s t) _)
    (cross_abs h hs' ht') _ ha (orthogonal h hs' ht') N
  simp only [cross_eq] at hh
  exact hh.trans (add_le_add_right (by exact_mod_cast hmod : (modulus (s ∪ t) : ℝ) ≤ (D:ℝ)^2) _)

def weight (P : PF) (B : ℕ → PF) (D x : ℕ) := ∑ s ∈ small P D, times (pulse B) s x

lemma square_bound (h : Usable P B) (D N : ℕ) :
    ∑ x ∈ range N, (weight P B D x)^2 ≤ N * mass P rate D + (D:ℝ)^4 := by
  let A := small P D
  let F := fun s x => times (pulse B) s x
  have he : ∑ x ∈ range N, (weight P B D x)^2 =
      ∑ s ∈ A, ∑ t ∈ A, ∑ x ∈ range N, F s x * F t x := by
    simp only [weight, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_comm
  rw [he]
  calc
    _ ≤ ∑ s ∈ A, ∑ t ∈ A, ((N:ℝ) * (if s = t then term rate s else 0) + (D:ℝ)^2) :=
      sum_le_sum fun _ hs => sum_le_sum fun _ ht => cross_bound h hs ht N
    _ = N * mass P rate D + (A.card:ℝ) * ((A.card:ℝ) * (D:ℝ)^2) := by
      have hz (s) (hs : s ∈ A) :
          (∑ t ∈ A, ((N:ℝ) * (if s = t then term rate s else 0) + (D:ℝ)^2)) =
            N * term rate s + (A.card:ℝ) * (D:ℝ)^2 := by
        rw [sum_add_distrib, ← Finset.mul_sum, sum_const,nsmul_eq_mul]
        simp [hs]
      rw [sum_congr rfl hz, sum_add_distrib, ← Finset.mul_sum,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      have hc : (A.card:ℝ) ≤ D := by exact_mod_cast small_card h.hp D
      have he' : (D:ℝ)^4 = (D:ℝ)* ((D:ℝ) * (D:ℝ)^2) := by ring
      rw [he']
      gcongr

lemma finite_sieve (h : Usable P B) {N : ℕ} (hD : D^4 ≤ N)
    {X : PF} (hx : X ⊆ range N) (hs : ∀ x ∈ X, ∀ p ∈ P, x % p ∉ B p)
    (hm : 1 ≤ mass P rate D) :
    (X.card : ℝ) * mass P rate D ≤ 2*N := by
  have he (x) (hX : x ∈ X) : weight P B D x = mass P rate D := by
    refine sum_congr rfl fun s hS => prod_congr rfl fun p hp => ?_
    exact ite_eq_right (hs x hX p ((mem_small.mp hS).1 hp))
  have hu : (X.card:ℝ) * (mass P rate D)^2 ≤ N * mass P rate D + (D:ℝ)^4 := by
    calc
      _ = ∑ x ∈ X, (weight P B D x)^2 := by
        rw [sum_congr (g := fun _ => (mass P rate D)^2) rfl (fun x hX => by rw [he x hX]),
          sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ range N, (weight P B D x)^2 :=
        sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := square_bound h D N
  have ht : (D:ℝ)^4 ≤ N := by exact_mod_cast hD
  have hh : 0 < mass P rate D := lt_of_lt_of_le zero_lt_one hm
  apply le_of_mul_le_mul_right _ hh
  linarith only [hu,ht,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N)]

lemma one_le_mass (h : Usable P B) (hD : 1 ≤ D) : 1 ≤ mass P rate D := by
  have hz : (∅ : PF) ∈ small P D := mem_small.mpr ⟨empty_subset _,by simpa [modulus]⟩
  apply le_trans (show (1:ℝ) ≤ term rate ∅ by simp [term])
  exact single_le_sum (f := term rate) (fun s hs => prod_nonneg fun _ hp =>
    (rate_pos (h.large _ ((mem_small.mp hs).1 hp))).le) hz

-- An elementary logarithmic moment estimate, by counting multiples.
def Pr (z : ℕ) := (Icc 2 z).filter Nat.Prime
lemma inPr : p ∈ Pr z ↔ p.Prime ∧ p ≤ z := by
  simp only [Pr,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩

lemma prodLog (hp : primes P) :
    log (modulus P : ℝ) = ∑ p ∈ P, log p := by
  unfold modulus
  rw [Nat.cast_prod,log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero : ∀ p ∈ P, (p:ℝ) ≠ 0)]

lemma prime_moment (hz : 0 < z) (hp : P ⊆ Pr z) :
    ∑ p ∈ P, log p / p ≤ 2 * log z := by
  have hP : primes P := fun p h => (inPr.mp (hp h)).1
  have hw (i : ℕ) (hi : i ∈ range z) :
      (∑ p ∈ P, if p ∣ i+1 then log p else 0) ≤ log z := by
    let X := P.filter fun p => p ∣ i+1
    have hX : primes X := hP.mono (filter_subset ..)
    have hsub : X ⊆ (i+1).primeFactors := by
      intro p h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨hP p ha,hb,by omega⟩
    have hle : modulus X ≤ z := by
      apply le_trans _ (show i+1 ≤ z from mem_range.mp hi)
      apply Nat.le_of_dvd (by omega)
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
    rw [← sum_filter]
    rw [← prodLog hX]
    exact Real.log_le_log (by exact_mod_cast hX.pos) (by exact_mod_cast hle)
  have hs := sum_le_sum hw
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hz : (0:ℝ)<z)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * (∑ i ∈ range z, if p ∣ i+1 then log p else 0) := by
      apply sum_le_sum
      intro p h
      have hpr := hP p h
      have hpos := hpr.pos
      have hl := (inPr.mp (hp h)).2
      have hq : z ≤ 2 * (z / p) * p := by
        have ha := Nat.lt_mul_div_succ z hpos
        have hb := Nat.div_pos hl hpos
        nlinarith
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
      have hr : (z:ℝ) ≤ 2 * ((z / p : ℕ):ℝ) * p := by exact_mod_cast hq
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by exact_mod_cast hpos : 0 < (p:ℝ))).mpr
      have hn : 0 ≤ log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
      linarith only [mul_le_mul_of_nonneg_right hr hn]
    _ ≤ _ := by rw [← Finset.mul_sum];linarith only [hs]

lemma weight_log {w : ℕ → ℝ} (h : primes P) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∑ s ∈ P.powerset, term w s * log (modulus s : ℝ) =
    (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P, w p / (1 + w p) * log p := by
  induction P using Finset.induction_on with
  | empty => simp [term,modulus]
  | @insert p P hp ih =>
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q hq => hw _ (mem_insert_of_mem hq)
    have hp0 := hw p (mem_insert_self ..)
    have h1 : (1:ℝ) + w p ≠ 0 := by positivity
    have he (s : PF) (hs : s ∈ P.powerset) :
        term w (insert p s) * log (modulus (insert p s) : ℝ) =
        w p * (term w s * log (modulus s : ℝ)) + w p * log p * term w s := by
      have ht : p ∉ s := fun a => hp (mem_powerset.mp hs a)
      have hq := h.ins.mono (mem_powerset.mp hs)
      have hx : primes (insert p s) := h.mono (insert_subset_insert p (mem_powerset.mp hs))
      rw [prodLog hx,prodLog hq, sum_insert ht]
      unfold term
      rw [prod_insert ht]
      ring
    rw [sum_powerset_insert hp, sum_congr (s₂:=P.powerset) (f:=fun s =>
      term w (insert p s) * log (modulus (insert p s) : ℝ)) rfl he,
      sum_add_distrib,← Finset.mul_sum, ← Finset.mul_sum, ih h.ins hw', prod_insert hp,sum_insert hp]
    have ht : ∑ s ∈ P.powerset, term w s = ∏ p ∈ P, (1+w p) := (prod_one_add P).symm
    rw [ht]
    field_simp
    ring

lemma half_mass (hz : 2 ≤ z) (hp : P ⊆ Pr z) {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hW : ∀ p ∈ P, w p / (1 + w p) ≤ 4 / (p : ℝ)) :
    (∏ p ∈ P, (1+w p)) ≤ 2 * mass P w (z^16) := by
  let W := ∏ p ∈ P, (1+w p)
  have hP : primes P := fun p h => (inPr.mp (hp h)).1
  have hW0 : 0 ≤ W := prod_nonneg (fun p h => add_nonneg zero_le_one (hw p h))
  have hl : 0 < log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hm : (∑ p ∈ P, w p / (1+w p) * log p) ≤ 8 * log z := by
    calc
      _ ≤ ∑ p ∈ P, 4 * (log p / p) := by
        refine sum_le_sum fun p h => ?_
        have hx : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast (hP p h).pos)
        exact (mul_le_mul_of_nonneg_right (hW p h) hx).trans (by right;ring)
      _ ≤ _ := by rw [← Finset.mul_sum];linarith only [prime_moment (by omega) hp]
  have ht : (16 * log z) * (W - mass P w (z^16)) ≤ W * (8 * log z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm hW0)
    unfold W
    rw [← weight_log hP hw, prod_one_add, mass,small,Finset.sum_filter,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply sum_le_sum
    intro s h
    have hs := mem_powerset.mp h
    have hm0 : 0 ≤ term w s := prod_nonneg (fun p h => hw _ (hs h))
    have hle : 0 ≤ log (modulus s : ℝ) := log_nonneg (by exact_mod_cast (hP.mono hs).pos)
    split
    · simp only [term,sub_self,mul_zero]
      exact mul_nonneg hm0 hle
    · rename_i hgt
      have hb : 16 * log z ≤ log (modulus s : ℝ) := by
        have hh := Real.log_le_log (by positivity : (0:ℝ)<(z:ℝ)^16)
          (show (z:ℝ)^16 ≤ (modulus s:ℝ) by exact_mod_cast (le_of_not_ge hgt))
        rw [Real.log_pow] at hh
        norm_num at hh
        exact hh
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left hb hm0
  change W ≤ _
  apply le_of_mul_le_mul_right _ hl
  linarith only [ht]

def ratio (p : ℕ) : ℝ := (p:ℝ) / ((p:ℝ)-1)

lemma p_at_least (hp : Nat.Prime p) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le

lemma ratio_pos (hp : Nat.Prime p) : 0 < ratio p :=
  div_pos (by have := p_at_least hp;linarith) (by have := p_at_least hp;linarith)

lemma geom (hp : p.Prime) (z : ℕ) :
    ∑ i ∈ range z, ((p:ℝ)⁻¹)^i ≤ ratio p := by
  have h := p_at_least hp
  have h1 : 0 < (p:ℝ) := by linarith
  have ht : 0 < 1 - (p:ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_one₀ h1]
    linarith
  have he : ratio p * (1 - (p:ℝ)⁻¹) = 1 := by
    unfold ratio
    have hne : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp
  apply le_of_mul_le_mul_right _ ht
  rw [he,geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

lemma recover (hn : 0 < n) (hz : n ≤ z) :
    ∏ p : Pr z, p.val ^ n.factorization p.val = n := by
  rw [prod_coe_sort (Pr z) (fun p => p ^ n.factorization p)]
  have hsub : n.primeFactors ⊆ Pr z := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact inPr.mpr ⟨hpr,(Nat.le_of_dvd hn hd).trans hz⟩
  rw [← Finset.prod_subset hsub]
  · have h := Nat.prod_factorization_pow_eq_self hn.ne'
    simpa only [Finsupp.prod,Nat.support_factorization] using h
  · intro p _ hp
    have hh : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    rw [hh,pow_zero]

-- Every positive integer up to z occurs among the finite products of prime powers.
lemma euler_lower (hz : 2 ≤ z) : log z ≤ ∏ p ∈ Pr z, ratio p := by
  let t := fun _ : Pr z => range z
  let f := fun (p : Pr z) (i : ℕ) => ((p.val : ℝ)⁻¹)^i
  let E := fun (a : ℕ) (p : Pr z) => a.factorization p.val
  have hid (a : ℕ) (ha : a ∈ Icc 1 z) : ∏ p : Pr z, p.val ^ E a p = a :=
    recover (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  have hinj : Set.InjOn E (Icc 1 z : Finset ℕ) := by
    intro a ha b hb he
    exact (hid a ha).symm.trans ((congrArg (fun g : (↥(Pr z) → ℕ) =>
      ∏ p : Pr z, p.val ^ g p) he).trans (hid b hb))
  have him : (Icc 1 z).image E ⊆ Fintype.piFinset t := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact Fintype.mem_piFinset.mpr (fun p => mem_range.mpr
      ((Nat.factorization_lt p.val (show a ≠ 0 by omega)).trans_le h2))
  calc
    _ ≤ log ((z+1:ℕ) : ℝ) := log_le_log (by positivity) (by simp)
    _ ≤ (harmonic z : ℝ) := log_add_one_le_harmonic z
    _ = ∑ i ∈ Icc 1 z, (i:ℝ)⁻¹ := by rw [harmonic_eq_sum_Icc];push_cast;rfl
    _ ≤ ∑ g ∈ Fintype.piFinset t, ∏ p, f p (g p) := by
      refine sum_le_sum_of_injOn E hinj him ?_ ?_
      · intro a ha
        dsimp only [f]
        simp only [inv_pow,Finset.prod_inv_distrib]
        have he : (∏ p : Pr z, (p.val : ℝ)^ E a p) = (a:ℝ) := by exact_mod_cast hid a ha
        rw [he]
      · intro g _ _
        exact prod_nonneg fun p _ => by unfold f; positivity
    _ = ∏ p, ∑ i ∈ t p, f p i := (prod_univ_sum t f).symm
    _ ≤ ∏ p : Pr z, ratio p.val := by
      refine prod_le_prod₀ (fun p _ => sum_nonneg (fun i _ => by unfold f;positivity)) ?_
      intro p _
      exact geom (inPr.mp p.property).1 _
    _ = _ := prod_coe_sort _ _

lemma reciprocal_mass (hp : primes P) (D : ℕ) :
    mass P (fun p => (p:ℝ)⁻¹) D ≤ 1 + log D := by
  have hx : (small P D).image modulus ⊆ Icc 1 D := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨(hp.mono (mem_small.mp hs).1).pos,(mem_small.mp hs).2⟩
  apply le_trans _ (harmonic_le_one_add_log D)
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine sum_le_sum_of_injOn modulus (modulus_inj hp D) hx ?_ (fun _ _ _ => by positivity)
  intro s _
  simp [term,modulus]

lemma euler_upper (hz : 2 ≤ z) (hP : P ⊆ Pr z) :
    ∏ p ∈ P, ratio p ≤ (2 * (1+16*log z))^2 := by
  have ha (p) (h : p ∈ P) : p.Prime := (inPr.mp (hP h)).1
  have hb : (∏ p ∈ P, (1+(p:ℝ)⁻¹)) ≤ 2 * (1+16*log z) := by
    have ht := half_mass hz hP (w := fun p => (p:ℝ)⁻¹)
      (fun _ _ => by positivity) (by
        intro p h
        have hn := p_at_least (ha p h)
        have hd : 0 < (p:ℝ) := by linarith
        apply le_trans (div_le_self (by positivity) (by simp))
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hd.le)
    apply ht.trans
    have h := reciprocal_mass ha (z^16)
    rw [Nat.cast_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  apply le_trans _ (pow_le_pow_left₀ (prod_nonneg (by intro p _;positivity)) hb 2)
  rw [← Finset.prod_pow]
  refine prod_le_prod₀ (fun p h => (ratio_pos (ha p h)).le) ?_
  intro p h
  have h2 := p_at_least (ha p h)
  have h3 : 0 < (p:ℝ) := by linarith
  unfold ratio
  apply (div_le_iff₀ (by linarith : (0:ℝ) < p-1)).mpr
  field_simp
  nlinarith [mul_nonneg h3.le (sub_nonneg.mpr h2)]


end PairSieve
end
