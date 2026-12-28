import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A weighted Legendre sieve at integer quotient arguments

This independent audit checks the total mass against the sums over reduced
residue classes in BMOR. The least-prime-factor description below keeps a
prime itself, even after its own sieve step. No lists of primes are assumed.

Proof and audit program developed with OpenAI GPT-6 and Codex.
-/
namespace G018Legendre

open Finset Real
noncomputable section

/-- Integers in [2,v] left immediately before testing p. -/
def live (p v : ℕ) : Finset ℕ :=
  (Icc 2 v).filter fun n => n.Prime ∨ p ≤ n.minFac

variable {p v m n : ℕ}

theorem mem_live : n ∈ live p v ↔ 2 ≤ n ∧ n ≤ v ∧ (n.Prime ∨ p ≤ n.minFac) := by
  simp [live, and_assoc]

theorem growing (p : ℕ) (h : m ≤ n) : live p m ⊆ live p n := by
  intro i hi
  obtain ⟨a,b,c⟩ := mem_live.mp hi
  exact mem_live.mpr ⟨a,b.trans h,c⟩

theorem fewer (p v : ℕ) : live (p+1) v ⊆ live p v := by
  intro i hi
  obtain ⟨a,b,c⟩ := mem_live.mp hi
  exact mem_live.mpr ⟨a,b,c.imp id (fun h => (Nat.le_succ p).trans h)⟩

theorem init (v : ℕ) : live 2 v = Icc 2 v := by
  ext i
  rw [mem_live, mem_Icc]
  exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,Or.inr
    (Nat.minFac_prime (by omega : i ≠ 1)).two_le⟩⟩

theorem prime_at (p : ℕ) : p ∈ live p p ↔ p.Prime := by
  rw [mem_live]
  refine ⟨fun ⟨h,_,q⟩ => q.elim id ?_,fun hp => ⟨hp.two_le,le_rfl,Or.inl hp⟩⟩
  exact fun hm => Nat.prime_def_minFac.mpr ⟨h,le_antisymm
    (Nat.minFac_le (by omega)) hm⟩

theorem detect (p : ℕ) : p.Prime ↔ (live p (p-1)).card < (live p p).card := by
  constructor
  · intro hp
    apply card_lt_card
    refine ⟨growing p (Nat.sub_le ..),fun he => ?_⟩
    have H := (mem_live.mp (he ((prime_at p).mpr hp))).2.1
    have := hp.two_le
    omega
  · intro h
    by_contra hn
    apply Nat.not_le_of_lt h
    apply card_le_card
    intro n hn'
    obtain ⟨a,b,c⟩ := mem_live.mp hn'
    have hne : n ≠ p := fun e => hn ((prime_at p).mp (e ▸ hn'))
    exact mem_live.mpr ⟨a,by omega,c⟩

theorem gone : n ∈ live p v \ live (p+1) v ↔
    2 ≤ n ∧ n ≤ v ∧ ¬n.Prime ∧ n.minFac = p := by
  rw [mem_sdiff, mem_live, mem_live]
  constructor
  · rintro ⟨⟨a,b,c⟩,h⟩
    have hn : ¬n.Prime := fun hp => h ⟨a,b,Or.inl hp⟩
    have hi : ¬p+1 ≤ n.minFac := fun hp => h ⟨a,b,Or.inr hp⟩
    exact ⟨a,b,hn,by have := c.resolve_left hn; omega⟩
  · rintro ⟨a,b,c,e⟩
    exact ⟨⟨a,b,Or.inr e.ge⟩,fun ⟨_,_,d⟩ => by have := d.resolve_left c; omega⟩

theorem skip (h : ¬p.Prime ∨ v < p^2) : live (p+1) v = live p v := by
  apply Subset.antisymm (fewer p v)
  intro n hn
  by_contra hx
  obtain ⟨a,b,c,e⟩ := gone.mp (mem_sdiff.mpr ⟨hn,hx⟩)
  subst p
  exact h.elim (fun hn => hn (Nat.minFac_prime (by omega))) (fun hlt =>
    (Nat.not_lt_of_ge ((Nat.minFac_sq_le_self (by omega) c).trans b)) hlt)

theorem finish (h : v < p^2) : live p v = (Icc 2 v).filter Nat.Prime := by
  ext i
  rw [mem_live, mem_filter, mem_Icc]
  refine ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c.elim id ?_⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,Or.inl c⟩⟩
  intro hp
  by_contra hi
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hp 2).trans
    ((Nat.minFac_sq_le_self (by omega) hi).trans b))) h

/-- Multipliers to remove from the p-th row, with the prime p retained. -/
def factors (p v : ℕ) := live p (v/p) \ live p (p-1)

theorem mem_factors (hp : p.Prime) :
    m ∈ factors p v ↔ p ≤ m ∧ m*p ≤ v ∧ p ≤ m.minFac := by
  rw [factors, mem_sdiff, mem_live, mem_live, Nat.le_div_iff_mul_le hp.pos]
  have ha := hp.two_le
  constructor
  · rintro ⟨⟨h,hv,q⟩,hu⟩
    have hl : p ≤ m := by
      by_contra hh
      exact hu ⟨h,by omega,q⟩
    exact ⟨hl,hv,q.elim (fun hh => hh.minFac_eq.symm ▸ hl) id⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨by omega,b,Or.inr c⟩,fun ⟨_,e,_⟩ => by omega⟩

/-- The sets of removed integers and surviving multipliers are in bijection. -/
theorem erase_multiples (hp : p.Prime) (v : ℕ) :
    live p v \ live (p+1) v = (factors p v).image (fun x => x*p) := by
  ext n
  rw [gone, mem_image]
  have h2 := hp.two_le
  constructor
  · rintro ⟨h,hv,hc,e⟩
    obtain ⟨m,hm⟩ : p ∣ n := e ▸ Nat.minFac_dvd n
    rw [mul_comm] at hm
    have hl : p ≤ m := by
      have ht := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      rw [e,pow_two,hm] at ht
      exact (Nat.mul_le_mul_right_iff hp.pos).mp ht
    refine ⟨m,(mem_factors hp).mpr ⟨hl,hm ▸ hv,?_⟩,hm.symm⟩
    rw [← e]
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    exact dvd_trans (Nat.minFac_dvd m) (dvd_of_mul_right_eq p hm.symm)
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨hl,hle,hf⟩ := (mem_factors hp).mp hm
    have hgt : p < m*p := by
      simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < m) hp.pos
    have hy : 2 ≤ m*p := by omega
    have hd : p ∣ m*p := dvd_mul_left p m
    have hnp : ¬(m*p).Prime := fun q =>
      ((q.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega))
    refine ⟨hy,hle,hnp,le_antisymm (Nat.minFac_le_of_dvd h2 hd) ?_⟩
    suffices m*p = 1 ∨ p ≤ (m*p).minFac from this.resolve_left (by omega)
    rw [Nat.le_minFac]
    intro d hd hdm
    rcases hd.dvd_mul.mp hdm with h | h
    · exact hf.trans (Nat.minFac_le_of_dvd hd.two_le h)
    · exact hp.minFac_eq ▸ Nat.minFac_le_of_dvd hd.two_le h

theorem initial_card (v : ℕ) : (live 2 v).card = v-1 := by
  rw [init, Nat.card_Icc]
  omega

theorem before_sub (hp : p.Prime) (h : p^2 ≤ v) : live p (p-1) ⊆ live p (v/p) := by
  apply growing
  exact (Nat.sub_le _ _).trans ((Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [← pow_two]))

theorem remove_card (hp : p.Prime) (h : p^2 ≤ v) :
    (live (p+1) v).card = (live p v).card - ((live p (v/p)).card - (live p (p-1)).card) := by
  have a := congrArg Finset.card (erase_multiples hp v)
  rw [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he),
    card_sdiff_of_subset (fewer p v), factors, card_sdiff_of_subset (before_sub hp h)] at a
  have b := card_le_card (fewer p v)
  omega

/-- Natural log weight of a sieve row. -/
def mass (p v : ℕ) : ℝ := ∑ n ∈ live p v, Real.log (n : ℝ)

theorem initial_mass (v : ℕ) : mass 2 v = Real.log (v.factorial : ℝ) := by
  rw [mass, init]
  induction v with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (n+1), Nat.cast_mul,
        log_mul (by positivity) (by positivity), add_comm]

theorem weighted_step (hp : p.Prime) (h : p^2 ≤ v) :
    mass (p+1) v = mass p v - (mass p (v/p) - mass p (p-1) +
      (((live p (v/p)).card - (live p (p-1)).card : ℕ) : ℝ) * log p) := by
  have ht := sum_sdiff (f := fun x : ℕ => log (x : ℝ)) (fewer p v)
  have hf := sum_sdiff (f := fun x : ℕ => log (x : ℝ)) (before_sub hp h)
  rw [erase_multiples hp, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he)] at ht
  have he : ∑ x ∈ factors p v, log ((x*p : ℕ) : ℝ) =
      ∑ x ∈ factors p v, (log (x : ℝ) + log (p : ℝ)) := by
    apply sum_congr rfl
    intro i hi
    have hpos := lt_of_lt_of_le hp.pos ((mem_factors hp).mp hi).1
    have := hp.pos
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,factors,card_sdiff_of_subset (before_sub hp h)] at ht
  unfold mass
  linear_combination ht - hf

theorem final_set (h : v < p^2) : live p v = Nat.primesLE v := by
  rw [finish h]
  ext i
  rw [mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨b.two_le,a⟩,b⟩⟩

theorem final_mass (h : v < p^2) : mass p v = Chebyshev.theta v := by
  rw [mass, final_set h, Chebyshev.theta_eq_sum_primesLE_log]

/-- Extra powers are needed just for primes at most the integer square root. -/
def extra (v : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE v.sqrt, ((Nat.log p v - 1 : ℕ) : ℝ) * log p

theorem extra_spec (v : ℕ) : Chebyshev.psi v = Chebyshev.theta v + extra v := by
  have hw : Nat.primesLE v.sqrt ⊆ Nat.primesLE v :=
    Nat.primesLE_mono (Nat.sqrt_le_self _)
  have h := sum_subset (f := fun p => ((Nat.log p v - 1 : ℕ) : ℝ) * log p) hw
  have hz : extra v = ∑ p ∈ Nat.primesLE v,
      ((Nat.log p v - 1 : ℕ) : ℝ) * log p := by
    apply h
    intro p hp hnot
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
    have hpos := b.pos
    have hs : v < p^2 := by
      rw [pow_two,← Nat.sqrt_lt]
      exact lt_of_not_ge (fun he => hnot (Nat.mem_primesLE.mpr ⟨he,b⟩))
    have hmp := (Nat.log_lt_iff_lt_pow b.one_lt (by omega : v ≠ 0)).mpr hs
    rw [show Nat.log p v - 1 = 0 by omega]
    simp
  rw [hz,Chebyshev.psi_eq_sum_mul_log_prime,Chebyshev.theta_eq_sum_primesLE_log,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
  rw [Nat.cast_sub (Nat.log_pos b.one_lt a)]
  push_cast
  ring

theorem readout (v : ℕ) :
    (live (v.sqrt+1) v).card = Nat.primeCounting v ∧
    mass (v.sqrt+1) v = Chebyshev.theta v ∧
    mass (v.sqrt+1) v + extra v = Chebyshev.psi v := by
  have h : v < (v.sqrt+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  rw [final_set h,Nat.primesLE_card_eq_primeCounting,final_mass h,extra_spec v]
  exact ⟨rfl,rfl,rfl⟩

/-- Sieve rows need only arguments up to the square root, and quotients
X/i with i ≤ X/(sqrt(X)+1). This collection is closed under division. -/
def stored (X v : ℕ) : Prop :=
  v ≤ X.sqrt ∨ ∃ i, 0 < i ∧ i ≤ X/(X.sqrt+1) ∧ v = X/i

theorem quotient_index (X i : ℕ) (hi : 0 < i) :
    i ≤ X/(X.sqrt+1) ↔ X.sqrt < X/i := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.succ_pos _),
    Nat.le_div_iff_mul_le hi, mul_comm i]

theorem quotient_stored (X i : ℕ) (hi : 0 < i) : stored X (X/i) := by
  rcases le_or_gt (X/i) X.sqrt with h | h
  · exact Or.inl h
  · exact Or.inr ⟨i,hi,(quotient_index X i hi).mpr h,rfl⟩

theorem stored_div {X : ℕ} (hv : stored X v) (hp : 0 < p) : stored X (v/p) := by
  rcases hv with h|⟨i,hi,_,rfl⟩
  · exact Or.inl ((Nat.div_le_self v p).trans h)
  · rw [Nat.div_div_eq_div_mul]
    exact quotient_stored _ _ (Nat.mul_pos hi hp)

theorem use_earlier (hp : p.Prime) (hv : p^2 ≤ v) :
    p-1 ≤ v/p ∧ v/p < v := by
  have hpos : 0 < v := lt_of_lt_of_le (pow_pos hp.pos 2) hv
  exact ⟨(Nat.sub_le p 1).trans ((Nat.le_div_iff_mul_le hp.pos).mpr
    (by rwa [← pow_two])), Nat.div_lt_self hpos hp.one_lt⟩

/-- Half the logarithm of (1+t)/(1-t). -/
def H (t : ℝ) : ℝ := (1/2)*Real.log ((1+t)/(1-t))

/-- The interval in the code for the odd power series through degree 45
has one extra unit of size 2^(-70) for the omitted tail. -/
theorem series45 {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1/3) :
    let s := ∑ i ∈ range 23, t^(2*i+1) / (2*(i:ℝ)+1)
    2*s ≤ Real.log ((1+t)/(1-t)) ∧
    Real.log ((1+t)/(1-t)) ≤ 2*s+1/2^70 := by
  intro s
  have lo : s ≤ H t := Real.sum_range_le_log_div h (by linarith) _
  have hi : H t ≤ s + t^47/(1-t^2) := Real.log_div_le_sum_range_add h (by linarith) 23
  have hb : t^47/(1-t^2) ≤ (1/3 : ℝ)^47 / (1-(1/3 : ℝ)^2) := by
    gcongr
  have hh : 2*((1/3 : ℝ)^47 / (1-(1/3 : ℝ)^2)) ≤ 1/2^70 := by norm_num
  unfold H at lo hi
  constructor <;> linarith

/-- Save a factor of three in the tail by retaining two extra terms.
This bound is used for the factorial remainder. -/
theorem short_series {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1/3) :
    t + t^3/3 ≤ H t ∧ H t ≤ t + t^3/(3*(1-t^2)) := by
  have lt : t < 1 := by linarith
  have h1 := Real.sum_range_le_log_div h lt 2
  have h2 := Real.log_div_le_sum_range_add h lt 3
  norm_num [sum_range_succ] at h1 h2
  refine ⟨h1,le_trans h2 ?_⟩
  have hh : 0 < 1 - t^2 := by nlinarith
  field_simp
  have a : 0 ≤ 1-6*t^2 := by nlinarith
  nlinarith [mul_nonneg (pow_nonneg h 5) a]

/-- The remainder of the leading two terms, without a limiting constant. -/
def remF (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) - (((n:ℝ)+1/2)*log n - n)

/-- First-order correction to the remainder. -/
def smoothF (n : ℕ) : ℝ := remF n - 1/(12*(n:ℝ))

theorem rem_step (h : 0 < n) :
    remF n - remF (n+1) = (2*(n:ℝ)+1)*H (1/(2*(n:ℝ)+1)) - 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have he : (1+1/(2*(n:ℝ)+1))/(1-1/(2*(n:ℝ)+1)) = (n+1:ℝ)/n := by
    have ht : 1 - 1/(2*(n:ℝ)+1) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr (by linarith)))
    rw [div_eq_div_iff ht hp.ne']
    field_simp
    ring
  rw [remF, remF, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul (by positivity) (by positivity), H, he, log_div (by positivity) hp.ne']
  ring

theorem smooth_step (ha : 0 < n) (hb : n ≤ m) :
    0 ≤ smoothF (m+1) - smoothF m ∧
    smoothF (m+1) - smoothF m ≤ 1/(48*(n:ℝ)^2)*(1/(m:ℝ)-1/((m:ℝ)+1)) := by
  have han : (0:ℝ) < n := by exact_mod_cast ha
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hb
  have hm : (1:ℝ) ≤ m := by exact_mod_cast ha.trans_le hb
  have hp : (0:ℝ) < m := by linarith
  have hh : 0 < 2*(m:ℝ)+1 := by positivity
  let t : ℝ := 1/(2*(m:ℝ)+1)
  have ht : t ≤ 1/3 := by
    unfold t
    rw [div_le_div_iff₀ hh (by norm_num)]
    linarith
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : 0 < 1-t^2 := by nlinarith
  obtain ⟨hl,hu⟩ := short_series ht0 ht
  have hs : smoothF (m+1) - smoothF m =
      1/(12*(m:ℝ)*(m+1)) + 1 - (2*(m:ℝ)+1)*H t := by
    rw [smoothF,smoothF,Nat.cast_add,Nat.cast_one]
    have hr := rem_step (ha.trans_le hb)
    change _ = _ * H t - 1 at hr
    rw [show remF (m+1) = remF m - ((2*(m:ℝ)+1)*H t-1) by linarith]
    field_simp
    ring
  rw [hs]
  constructor
  · have he : (2*(m:ℝ)+1)*(t+t^3/(3*(1-t^2))) = 1/(12*(m:ℝ)*(m+1)) + 1 := by
      have heq : 1-t^2 = 4*(m:ℝ)*(m+1)/(2*(m:ℝ)+1)^2 := by
        unfold t
        field_simp
        ring
      rw [heq]
      unfold t
      field_simp
      ring
    linarith only [mul_le_mul_of_nonneg_left hu hh.le,he]
  · have he : 1/(12*(m:ℝ)*(m+1)) + 1 - (2*(m:ℝ)+1)*(t+t^3/3) =
        1/(12*(2*(m:ℝ)+1)^2)*(1/(m:ℝ)-1/((m:ℝ)+1)) := by
      unfold t
      field_simp
      ring
    apply le_trans _ (show 1/(12*(2*(m:ℝ)+1)^2)*(1/(m:ℝ)-1/((m:ℝ)+1)) ≤
         1/(48*(n:ℝ)^2)*(1/(m:ℝ)-1/((m:ℝ)+1)) from ?_)
    · linarith only [mul_le_mul_of_nonneg_left hl hh.le,he]
    · apply mul_le_mul_of_nonneg_right
      · exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_le_pow_left₀ han.le hnm 2])
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le hp (by linarith))

theorem telescope (ha : 0 < n) (hv : n ≤ v) :
    0 ≤ smoothF v - smoothF n ∧
    smoothF v - smoothF n ≤ 1/(48*(n:ℝ)^2)*(1/(n:ℝ)-1/(v:ℝ)) := by
  induction v, hv using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    have hh := smooth_step ha hv
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith [hh.1,ih.1]
    · linarith only [hh.2,ih.2]

theorem factorial_bounds (ha : 0 < n) (hv : n ≤ v) :
    let prediction := ((v:ℝ)+1/2)*log v - v + smoothF n + 1/(12*(v:ℝ))
    prediction ≤ mass 2 v ∧ mass 2 v ≤ prediction + 1/(48*(n:ℝ)^3) := by
  intro prediction
  have hn : (0:ℝ) < n := by exact_mod_cast ha
  have h := telescope ha hv
  have he : 1/(48*(n:ℝ)^2)*(1/(n:ℝ)-1/(v:ℝ)) ≤ 1/(48*(n:ℝ)^3) := by
    calc
      _ ≤ 1/(48*(n:ℝ)^2)*(1/(n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sub_le_self _ (by positivity)
      _ = _ := by field_simp
  have ht := h.2.trans he
  rw [initial_mass]
  have hh := h.1
  rw [smoothF,remF] at ht hh
  unfold prediction
  constructor <;> linarith only [hh,ht]

/-- A numerical row encloses both the exact count and exact log sum.
The width represents an upper bound on the loss from directed rounding. -/
structure Row where
  cnt : ℕ
  lo : ℝ
  width : ℝ

def Row.ok (s : Row) (p v : ℕ) : Prop :=
  s.cnt = (live p v).card ∧ s.lo ≤ mass p v ∧ mass p v ≤ s.lo + s.width

theorem drop_ok (hp : p.Prime) (h : p^2 ≤ v)
    {s b a : Row} (hs : s.ok p v) (hb : b.ok p (v/p)) (ha : a.ok p (p-1))
    {L U : ℝ} (hL : L ≤ log p) (hU : log p ≤ U)
    {w : ℝ} (hw : s.width + b.width + a.width +
       ((b.cnt-a.cnt : ℕ) : ℝ)*(U-L) ≤ w) :
    Row.ok ⟨s.cnt - (b.cnt-a.cnt),
      s.lo - (b.lo+b.width - a.lo + ((b.cnt-a.cnt : ℕ) : ℝ)*U), w⟩ (p+1) v := by
  have c := hs.1
  have d := hb.1
  have e := ha.1
  have hd : (0:ℝ) ≤ ((b.cnt-a.cnt : ℕ) : ℝ) := by positivity
  simp only [Row.ok]
  rw [remove_card hp h,weighted_step hp h,← c,← d,← e]
  refine ⟨rfl,?_,?_⟩
  · linarith only [hs.2.1,hb.2.2,ha.2.1,mul_le_mul_of_nonneg_left hU hd]
  · linarith only [hs.2.2,hb.2.1,ha.2.2,mul_le_mul_of_nonneg_left hL hd,hw]

/-- Conditions on the initial enclosures and the updates of a quotient table.
The branch testing for a prime uses the two adjacent counts only. -/
structure Trace (X : ℕ) (T : ℕ → ℕ → Row) : Prop where
  initial : ∀ v, stored X v → (T 2 v).ok 2 v
  step : ∀ p v, 2 ≤ p → p ≤ X.sqrt → stored X v →
    if (T p (p-1)).cnt < (T p p).cnt ∧ p^2 ≤ v then
      ∃ L U w : ℝ, L ≤ log p ∧ log p ≤ U ∧
        (T p v).width + (T p (v/p)).width + (T p (p-1)).width +
          (((T p (v/p)).cnt-(T p (p-1)).cnt : ℕ) : ℝ)*(U-L) ≤ w ∧
        T (p+1) v = ⟨(T p v).cnt - ((T p (v/p)).cnt-(T p (p-1)).cnt),
          (T p v).lo - ((T p (v/p)).lo + (T p (v/p)).width - (T p (p-1)).lo +
            (((T p (v/p)).cnt-(T p (p-1)).cnt : ℕ) : ℝ)*U), w⟩
    else T (p+1) v = T p v

variable {X : ℕ} {T : ℕ → ℕ → Row}

theorem Trace.correct (e : Trace X T) (hp : 2 ≤ p) (hX : p ≤ X.sqrt+1) :
    ∀ v, stored X v → (T p v).ok p v := by
  induction p,hp using Nat.le_induction with
  | base => exact e.initial
  | succ p hp ih =>
    have hpx : p ≤ X.sqrt := by omega
    specialize ih (by omega)
    intro v hv
    have hs := e.step p v hp hpx hv
    have ha := ih (p-1) (Or.inl (by omega))
    have hd := ih p (Or.inl hpx)
    have pick : (T p (p-1)).cnt < (T p p).cnt ↔ p.Prime := by
      rw [ha.1,hd.1,detect]
    split at hs
    · rename_i h
      have pp := pick.mp h.1
      have hb := ih _ (stored_div hv pp.pos)
      obtain ⟨_,_,_,hL,hU,hw,he⟩ := hs
      rw [he]
      exact drop_ok pp h.2 (ih v hv) hb ha hL hU hw
    · rename_i h
      rw [pick] at h
      have hm : ¬p.Prime ∨ v < p^2 := by
        by_cases hpp : p.Prime
        · exact Or.inr (lt_of_not_ge (fun hv' => h ⟨hpp,hv'⟩))
        · exact Or.inl hpp
      rw [hs,Row.ok,mass,skip hm]
      exact ih v hv

theorem Trace.result (e : Trace X T) (hX : 1 ≤ X)
    {L U : ℝ} (hL : L ≤ extra X) (hU : extra X ≤ U) :
    let z := T (X.sqrt+1) X
    z.cnt = Nat.primeCounting X ∧
    z.lo ≤ Chebyshev.theta X ∧ Chebyshev.theta X ≤ z.lo + z.width ∧
    z.lo + L ≤ Chebyshev.psi X ∧ Chebyshev.psi X ≤ z.lo + z.width + U := by
  intro z
  have h : stored X X := by simpa using quotient_stored X 1 (by decide)
  have hs : 1 ≤ X.sqrt := Nat.le_sqrt.mpr hX
  have hz : z.ok (X.sqrt+1) X := e.correct (by omega) le_rfl _ h
  obtain ⟨hc,ht,hp⟩ := readout X
  rw [← hc,← ht,← hp]
  exact ⟨hz.1,hz.2.1,hz.2.2,add_le_add hz.2.1 hL,add_le_add hz.2.2 hU⟩

end
end G018Legendre

#print axioms G018Legendre.detect
#print axioms G018Legendre.erase_multiples
#print axioms G018Legendre.initial_mass
#print axioms G018Legendre.weighted_step
#print axioms G018Legendre.readout
#print axioms G018Legendre.stored_div
#print axioms G018Legendre.series45
#print axioms G018Legendre.factorial_bounds
#print axioms G018Legendre.drop_ok
#print axioms G018Legendre.Trace.result
