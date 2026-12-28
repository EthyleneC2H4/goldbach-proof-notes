import LiS2Rosser

/-!
Three successive least-prime decompositions on actual complements.
Only the second prime below N^(13/100) is expanded a third time.
-/
noncomputable section
namespace LiS2
open Finset
open scoped Classical

lemma firstAt_disjoint (N : ℕ) (z y : ℝ) :
    (↑(band N z y) : Set ℕ).PairwiseDisjoint (firstAt N) := by
  have sep {q r : ℕ} (hq : q ∈ band N z y) (hlt : q < r) :
      Disjoint (firstAt N q) (firstAt N r) := by
    rw [disjoint_left]
    intro m hm hn
    have hp := (ok.mp (mem_filter.mp hq).1).2
    exact (mem_filter.mp (mem_filter.mp hn).1).2 q
      (ok.mpr ⟨by exact_mod_cast hlt,hp⟩) (mem_filter.mp hm).2
  intro q hq r hr hn
  rcases lt_or_gt_of_ne hn with hl|hg
  · exact sep hq hl
  · exact (sep hr hg).symm

lemma row_by_mark (N k : ℕ) {z y : ℝ} (hzy : z ≤ y) (hc : k.Coprime (core N y)) :
    row N k y = row N k z - ∑ q ∈ band N z y, row N (k*q) q := by
  have h : (∑ m ∈ sifted N z \ sifted N y, if k ∣ m then (1:ℝ) else 0) =
      row N k z - row N k y := by
    rw [sum_sdiff_eq_sub (cutoff_mono N hzy),sum_boole,sum_boole]
    rfl
  rw [partition,sum_biUnion (firstAt_disjoint N z y)] at h
  apply eq_sub_iff_add_eq.mpr
  have he : (∑ q ∈ band N z y, row N (k*q) q) = row N k z - row N k y := by
    rw [← h]
    refine sum_congr rfl fun q hq => ?_
    have hcop : Nat.Coprime k q := Nat.coprime_prod_right_iff.mp hc q (mem_filter.mp hq).1
    rw [row,← sum_boole,firstAt,sum_filter]
    refine sum_congr rfl fun m _ => ?_
    have ht : k*q ∣ m ↔ q ∣ m ∧ k ∣ m :=
      ⟨fun ha => ⟨(dvd_mul_left _ _).trans ha,(dvd_mul_right _ _).trans ha⟩,
       fun ha => hcop.mul_dvd_of_dvd_of_dvd ha.2 ha.1⟩
    by_cases hq' : q ∣ m <;> by_cases hk' : k ∣ m <;> simp [ht,hq',hk']
  rw [he]
  ring

def inner (N : ℕ) := (N:ℝ)^(6/100:ℝ)
def mid (N : ℕ) := (N:ℝ)^(13/100:ℝ)
def far (N : ℕ) := (N:ℝ)^(139/1000:ℝ)
def outer (N : ℕ) := band N (start N) (stop N)
def middle (N q : ℕ) := band N (start N) (min (q:ℝ) (mid N))
def late (N q : ℕ) := band N (mid N) (min (q:ℝ) (far N))
def last (N r : ℕ) := band N (inner N) r

lemma start_mid {N : ℕ} (hn : 1 ≤ N) : start N ≤ mid N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

lemma inner_start {N : ℕ} (hn : 1 ≤ N) : inner N ≤ start N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

lemma mem_band {N q : ℕ} {z y : ℝ} :
    q ∈ band N z y ↔ z ≤ q ∧ (q:ℝ) < y ∧ q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N := by
  rw [band,mem_filter,ok,and_comm]

lemma keep_two {N : ℕ} (hn : 1 ≤ N) (q : ℕ) :
    (∑ r ∈ middle N q, row N (q*r) r) + (∑ r ∈ late N q, row N (q*r) r) ≤
      ∑ r ∈ band N (start N) q, row N (q*r) r := by
  have hsub : middle N q ∪ late N q ⊆ band N (start N) q := by
    intro r hr
    rcases mem_union.mp hr with hm|hl
    · obtain ⟨ha,hb,hc⟩ := mem_band.mp hm
      exact mem_band.mpr ⟨ha,(lt_min_iff.mp hb).1,hc⟩
    · obtain ⟨ha,hb,hc⟩ := mem_band.mp hl
      exact mem_band.mpr ⟨(start_mid hn).trans ha,(lt_min_iff.mp hb).1,hc⟩
  have hd : Disjoint (middle N q) (late N q) := by
    rw [disjoint_left]
    intro r hm hl
    exact (lt_min_iff.mp (mem_band.mp hm).2.1).2.not_ge (mem_band.mp hl).1
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold row; positivity)

-- Recovering the last mark from the product lets us sum over products
-- directly. This keeps the divisor multiplicity in the low-level estimate.
def marked (A : Finset ℕ) (B : ℕ → Finset ℕ) :=
  (A.sigma B).image (fun x => x.1*x.2)

def ready (N : ℕ) (A : Finset ℕ) :=
  ∀ k ∈ A, 0 < k ∧ k.Coprime N ∧ 2 ≤ k.minFac

def below (N : ℕ) (A : Finset ℕ) (B : ℕ → Finset ℕ) :=
  ∀ k ∈ A, ∀ r ∈ B k, r.Prime ∧ r < k.minFac ∧ r.Coprime N

lemma recover {k r : ℕ} (hp : r.Prime) (hr : r < k.minFac) :
    (k*r).minFac = r := by
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left r k)
  have hpr := Nat.minFac_prime (show k*r ≠ 1 from fun h =>
    hp.not_dvd_one (h ▸ dvd_mul_left r k))
  rcases hpr.dvd_mul.mp (Nat.minFac_dvd (k*r)) with hd|hd
  · have := Nat.minFac_le_of_dvd hpr.two_le hd
    omega
  · exact (Nat.le_of_dvd hp.pos hd).antisymm (by
      rcases (Nat.dvd_prime hp).mp hd with hh|hh
      · exact (hpr.ne_one hh).elim
      · exact hh.ge)

lemma mark_sum {N : ℕ} {A : Finset ℕ} {B : ℕ → Finset ℕ}
    (h : below N A B) (F : ℕ → ℝ) :
    (∑ k ∈ marked A B, F k) = ∑ q ∈ A, ∑ r ∈ B q, F (q*r) := by
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => x.1*x.2) ↑(A.sigma B) := by
    rintro ⟨q,r⟩ hx ⟨p,u⟩ hy he
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    obtain ⟨hc,hd⟩ := mem_sigma.mp hy
    obtain ⟨hr,hr',_⟩ := h q ha r hb
    obtain ⟨hu,hu',_⟩ := h p hc u hd
    change q*r=p*u at he
    have hru := (recover hr hr').symm.trans ((congrArg Nat.minFac he).trans (recover hu hu'))
    subst u
    exact congrArg (fun v => (⟨v,r⟩ : (_ : ℕ) × ℕ)) (Nat.mul_right_cancel hr.pos he)
  rw [marked,sum_image hinj,sum_sigma]

lemma mark_ready {N : ℕ} {A : Finset ℕ} {B : ℕ → Finset ℕ}
    (hA : ready N A) (h : below N A B) : ready N (marked A B) := by
  intro k hk
  obtain ⟨⟨q,r⟩,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨ha,hb⟩ := mem_sigma.mp hx
  obtain ⟨hp,hl,hc⟩ := h q ha r hb
  obtain ⟨hq,hq',_⟩ := hA q ha
  exact ⟨Nat.mul_pos hq hp.pos,hq'.mul_left hc,(recover hp hl).symm ▸ hp.two_le⟩

lemma outer_ready (N : ℕ) : ready N (outer N) := by
  intro q hq
  obtain ⟨_,_,hp,_,hc⟩ := mem_band.mp hq
  exact ⟨hp.pos,hc,by rw [hp.minFac_eq]; exact hp.two_le⟩

lemma mid_below (N : ℕ) : below N (outer N) (middle N) := by
  intro q hq r hr
  obtain ⟨_,hl,hp,_,hc⟩ := mem_band.mp hr
  have hpr := (mem_band.mp hq).2.2.1
  rw [hpr.minFac_eq]
  exact ⟨hp,by exact_mod_cast (lt_min_iff.mp hl).1,hc⟩

lemma late_below (N : ℕ) : below N (outer N) (late N) := by
  intro q hq r hr
  obtain ⟨_,hl,hp,_,hc⟩ := mem_band.mp hr
  have hpr := (mem_band.mp hq).2.2.1
  rw [hpr.minFac_eq]
  exact ⟨hp,by exact_mod_cast (lt_min_iff.mp hl).1,hc⟩

def pairSet (N : ℕ) := marked (outer N) (middle N)
def lateSet (N : ℕ) := marked (outer N) (late N)
def third (N k : ℕ) := last N k.minFac
def tripleSet (N : ℕ) := marked (pairSet N) (third N)
def least (k : ℕ) : ℝ := k.minFac

lemma third_below (N : ℕ) : below N (pairSet N) (third N) := by
  intro k _ u hu
  obtain ⟨_,hl,hp,_,hc⟩ := mem_band.mp hu
  exact ⟨hp,by exact_mod_cast hl,hc⟩

lemma pair_ready (N : ℕ) : ready N (pairSet N) :=
  mark_ready (outer_ready N) (mid_below N)
lemma late_ready (N : ℕ) : ready N (lateSet N) :=
  mark_ready (outer_ready N) (late_below N)
lemma triple_ready (N : ℕ) : ready N (tripleSet N) :=
  mark_ready (pair_ready N) (third_below N)

lemma min_core {k N : ℕ} {z : ℝ} (hz : z ≤ least k) :
    k.Coprime (core N z) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hlt : p < k.minFac := by
    exact_mod_cast (ok.mp hp).1.trans_le (show z ≤ (k.minFac:ℝ) from hz)
  exact ((ok.mp hp).2.1.coprime_iff_not_dvd.mpr fun hd =>
    hlt.not_ge (Nat.minFac_le_of_dvd (ok.mp hp).2.1.two_le hd)).symm

def total (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) := ∑ k ∈ A, row N k (z k)

lemma pair_cut {N : ℕ} (hn : 1 ≤ N) (k : ℕ) (hk : k ∈ pairSet N) :
    inner N ≤ least k := by
  obtain ⟨⟨q,r⟩,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨ha,hb⟩ := mem_sigma.mp hx
  obtain ⟨hp,hl,_⟩ := mid_below N q ha r hb
  change inner N ≤ ((q*r).minFac:ℝ)
  rw [recover hp hl]
  exact (inner_start hn).trans (mem_band.mp hb).1

lemma pair_total {N : ℕ} (hn : 1 ≤ N) :
    total N (pairSet N) least =
    total N (pairSet N) (fun _ => inner N) - total N (tripleSet N) least := by
  unfold total tripleSet
  rw [mark_sum (third_below N), ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [row_by_mark N k (pair_cut hn k hk) (min_core le_rfl)]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hp,hl,_⟩ := third_below N k hk u hu
  rw [least,recover hp hl]

lemma last_mark_sum {N : ℕ} {A : Finset ℕ} {B : ℕ → Finset ℕ} (h : below N A B) :
    total N (marked A B) least = ∑ q ∈ A, ∑ r ∈ B q, row N (q*r) r := by
  unfold total
  rw [mark_sum h]
  refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  obtain ⟨hp,hl,_⟩ := h q hq r hr
  rw [least,recover hp hl]

theorem four_terms {N : ℕ} (hn : 1 ≤ N) :
    (loss N (start N) (stop N) : ℝ) ≤
      total N (outer N) (fun _ => start N) - total N (pairSet N) (fun _ => inner N) +
      total N (tripleSet N) least - total N (lateSet N) least := by
  rw [sub_add,← pair_total hn,pairSet,lateSet,last_mark_sum (mid_below N),
    last_mark_sum (late_below N),total,← sum_sub_distrib,← sum_sub_distrib,loss,Nat.cast_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,_,hp,_,_⟩ := mem_band.mp hq
  change row N q q ≤ _
  rw [row_by_mark N q hl (coprime_small hp le_rfl)]
  linarith only [keep_two hn q]

-- The constants are rounded outwards from the proposed integral budgets.
-- The analytic bounds on the prime counts remain explicit.
def FourBounds : Prop :=
  ∃ M : ℕ, ∀ N ≥ M, Even N →
    total N (outer N) (fun _ => start N) ≤ (7337/1000) * theta N ∧
    (277/100) * theta N ≤ total N (pairSet N) (fun _ => inner N) ∧
    total N (tripleSet N) least ≤ (1397/1000) * theta N ∧
    (27/1000) * theta N ≤ total N (lateSet N) least

lemma four_to_band (h : FourBounds) : BandEstimate := by
  intro δ hδ
  obtain ⟨M,hM⟩ := h
  refine ⟨max M 1,fun N hN he => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hM N (by omega) he
  have hn : 0 ≤ theta N := le_trans (by positivity) (theta_lower N)
  refine (four_terms (by omega : 1 ≤ N)).trans ?_
  have hc : (5937/1000:ℝ) ≤ budget + δ := by unfold budget; linarith
  exact le_trans (by linarith only [h₁,h₂,h₃,h₄]) (mul_le_mul_of_nonneg_right hc hn)

theorem from_four (hw : WangInput) (h : FourBounds) : Frozen :=
  transfer hw (four_to_band h)


-- Low/high splitting for every layer, with either orientation.
def stageMass (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool) : ℝ :=
  ∑ k ∈ A, ∑ d ∈ mods N (z k) (L k), rho N (z k) (L k) b d * principal N (k*d)
def stageError (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool)
    (p : ℕ → Prop) [DecidablePred p] : ℝ :=
  ∑ k ∈ A, ∑ d ∈ (mods N (z k) (L k)).filter (fun d => p (k*d)),
    rho N (z k) (L k) b d * (piAP N (k*d) - principal N (k*d))
def lowMod (N : ℕ) (σ : ℝ) (m : ℕ) : Prop := (m:ℝ) ≤ (N:ℝ)^σ
def highMod (N : ℕ) (σ : ℝ) (m : ℕ) : Prop := (N:ℝ)^σ < m
def Level (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) :=
  ∀ k ∈ A, 1 < L k ∧ z k ≤ L k
def BelowLeast (A : Finset ℕ) (z : ℕ → ℝ) :=
  ∀ k ∈ A, z k ≤ least k

lemma stage_split (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool) (σ : ℝ) :
    (∑ k ∈ A, apRow N k (z k) (L k) b) =
      stageMass N A z L b + stageError N A z L b (highMod N σ) + stageError N A z L b (lowMod N σ) := by
  unfold stageMass stageError apRow
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : ((k*d:ℕ):ℝ) ≤ (N:ℝ)^σ
  · simp only [highMod,lowMod,h,not_lt.mpr h,↓reduceIte]
    ring
  · simp only [highMod,lowMod,h,lt_of_not_ge h,↓reduceIte]
    ring

def Small (N : ℕ) (σ δ : ℝ) : Prop :=
  ∀ (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool),
    ready N A → BelowLeast A z →
    |stageError N A z L b (lowMod N σ)| ≤ δ * theta N

theorem stages_small (σ δ : ℝ) (hσ : 0 ≤ σ) (hlt : σ < 1/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, Small N σ δ := by
  filter_upwards [low_uniform σ δ hσ hlt hδ] with N h
  intro A z L b ha hz
  unfold stageError
  apply h
  intro k hk d hd
  obtain ⟨hd,hle⟩ := mem_filter.mp hd
  obtain ⟨hpos,_,hdv,hc⟩ := mod_info hd
  obtain ⟨hk',hkn,_⟩ := ha k hk
  exact ⟨Nat.mul_pos hk' hpos,hle,Nat.Coprime.of_dvd_right hdv (min_core (hz k hk)),
    hkn.mul_left hc,rho_small ..⟩

def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x

lemma stage_bound {N : ℕ} {σ δ : ℝ} (hs : Small N σ δ)
    {A : Finset ℕ} {z : ℕ → ℝ} {L : ℕ → ℕ} (hb : ready N A) (hz : BelowLeast A z)
    (hl : Level A z L) (b : Bool) :
    orient b (total N A z) ≤ orient b (stageMass N A z L b) +
      orient b (stageError N A z L b (highMod N σ)) + δ * theta N := by
  have hu := abs_le.mp (hs A z L b hb hz)
  have hb' (k : ℕ) (hk : k ∈ A) := row_bounds N k (z k) (L k) (hl k hk).1 (hl k hk).2
    (min_core (hz k hk))
  unfold total orient
  cases b
  · have h := sum_le_sum (s := A) (fun k hk => (hb' k hk).1)
    rw [stage_split _ _ _ _ _ σ] at h
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [h,hu.1]
  · have h := sum_le_sum (s := A) (fun k hk => (hb' k hk).2)
    rw [stage_split _ _ _ _ _ σ] at h
    simp only [↓reduceIte]
    linarith only [h,hu.2]

-- The four level functions can depend on N and on the product of the
-- marked primes. The same functions must work in the mass and the error.
structure Plan (N : ℕ) where
  one : ℕ → ℕ
  two : ℕ → ℕ
  three : ℕ → ℕ
  finalPair : ℕ → ℕ
  one_ok : Level (outer N) (fun _ => start N) one
  two_ok : Level (pairSet N) (fun _ => inner N) two
  three_ok : Level (tripleSet N) least three
  final_ok : Level (lateSet N) least finalPair

def mass {N : ℕ} (v : Plan N) : ℝ :=
  stageMass N (outer N) (fun _ => start N) v.one true -
    stageMass N (pairSet N) (fun _ => inner N) v.two false +
    stageMass N (tripleSet N) least v.three true -
    stageMass N (lateSet N) least v.finalPair false

def upperTail {N : ℕ} (v : Plan N) (σ : ℝ) : ℝ :=
  stageError N (outer N) (fun _ => start N) v.one true (highMod N σ) -
    stageError N (pairSet N) (fun _ => inner N) v.two false (highMod N σ) +
    stageError N (tripleSet N) least v.three true (highMod N σ) -
    stageError N (lateSet N) least v.finalPair false (highMod N σ)

theorem reduce_four {N : ℕ} (hn : 1 ≤ N) {σ δ : ℝ} (hs : Small N σ δ)
    (v : Plan N) : (loss N (start N) (stop N):ℝ) ≤
      mass v + upperTail v σ + 4 * δ * theta N := by
  have hz : BelowLeast (outer N) (fun _ => start N) := by
    intro q hq
    obtain ⟨hl,_,hp,_⟩ := mem_band.mp hq
    rw [least,hp.minFac_eq]
    exact hl
  have h₁ := stage_bound hs (outer_ready N) hz v.one_ok true
  have h₂ := stage_bound hs (pair_ready N) (pair_cut hn) v.two_ok false
  have h₃ := stage_bound hs (triple_ready N) (fun _ _ => le_rfl) v.three_ok true
  have h₄ := stage_bound hs (late_ready N) (fun _ _ => le_rfl) v.final_ok false
  simp only [orient,Bool.false_eq_true,↓reduceIte] at h₁ h₂ h₃ h₄
  unfold mass upperTail
  exact (four_terms hn).trans (by linarith only [h₁,h₂,h₃,h₄])

-- The same plan supplies both estimates. The numbers leave a separate
-- allowance of 1/4000 on each of the four low parts.
def MarkedEstimates (σ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, Even N → ∃ v : Plan N,
    mass v ≤ (5935/1000) * theta N ∧ upperTail v σ ≤ (5/1000) * theta N

theorem band_of_marked {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2) (hh : MarkedEstimates σ) :
    BandEstimate := by
  intro ε hε
  apply Filter.eventually_atTop.1
  filter_upwards [hh,stages_small σ (1/4000) hσ hlt (by norm_num),Filter.eventually_ge_atTop 1]
    with N ha hs hn
  intro he
  obtain ⟨v,hm,hu⟩ := ha he
  have ht : 0 ≤ theta N := le_trans (by positivity) (theta_lower N)
  have hb : (5941/1000:ℝ) ≤ budget + ε := by unfold budget; linarith
  refine (reduce_four hn hs v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb ht))
  linarith only [hm,hu]

theorem from_marked {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2)
    (hw : WangInput) (hh : MarkedEstimates σ) : Frozen :=
  transfer hw (band_of_marked hσ hlt hh)

end LiS2
end
