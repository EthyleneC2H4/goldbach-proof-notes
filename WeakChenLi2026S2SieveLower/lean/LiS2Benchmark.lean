import Mathlib

/-!
A check for the S₂ normalization in Runbo Li, Mathematical Reports 28(78)
(2026), pp. 39–61, DOI 10.59277/mrar.2026.28.78.1.2.39, equations (12) and (14).
The fixed-level comparison below uses the classical lower profile on 0 < s ≤ 4.
It is a constraint on that one method. The paper uses varying levels.
Local work with OpenAI Codex. No prime distribution estimate is assumed here.
-/
noncomputable section
namespace LiS2
open Real Finset
open scoped Classical

def target : ℝ := 6533916/1000000
def ratio : ℝ := 309/50

-- Lower sieve branch through s = 4. The parameter g cancels in the main term.
def low (g s : ℝ) : ℝ := if s ≤ 2 then 0 else 2 * exp g * log (s - 1) / s

def direct (g d : ℝ) : ℝ := 2 * exp (-g) * ratio * low g (ratio * d)

lemma cancel (g : ℝ) {d : ℝ} (hd : 2 < ratio*d) :
    direct g d = 4 * log (ratio*d - 1) / d := by
  have hr : 0 < ratio := by norm_num [ratio]
  have h : 0 < d := by by_contra! hn; nlinarith
  rw [direct,low,ite_eq_right (not_le.mpr hd),exp_neg]
  field_simp
  ring

-- A rational enclosure on log x by expanding at 2. The final term bounds
-- the entire geometric tail and is independent of floating point arithmetic.
lemma enclosure {x : ℝ} (hx : 0 < x) (ht : |1 - x/2| < 1) (n : ℕ) :
    let t := 1-x/2
    let S := ∑ i ∈ range n, t^(i+1)/((i:ℝ)+1)
    let E := |t|^(n+1)/(1-|t|)
    0.6931471803 - S - E < log x ∧ log x < 0.6931471808 - S + E := by
  have h := Real.abs_log_sub_add_sum_range_le ht n
  rw [sub_sub_cancel, Real.log_div hx.ne' (by norm_num),abs_le] at h
  dsimp only
  constructor <;> linarith only [h.1,h.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma half (g : ℝ) :
    589731252/100000000 < direct g (1/2) ∧ direct g (1/2) < 589731254/100000000 := by
  rw [cancel g (by norm_num [ratio])]
  have h := enclosure (x := 209/100) (by norm_num) (by norm_num) 8
  norm_num [sum_range_succ] at h
  norm_num [ratio]
  constructor <;> linarith only [h.1,h.2]

lemma left_log :
    log (ratio * (57728/100000) - 1) < target * (57728/100000) / 4 := by
  have h := enclosure (x := ratio * (57728/100000) - 1)
    (by norm_num [ratio]) (by norm_num [ratio]) 12
  apply lt_trans h.2
  norm_num [ratio,target,sum_range_succ]

lemma right_log :
    target * (57729/100000) / 4 < log (ratio * (57729/100000) - 1) := by
  have h := enclosure (x := ratio * (57729/100000) - 1)
    (by norm_num [ratio]) (by norm_num [ratio]) 12
  apply lt_trans _ h.1
  norm_num [ratio,target,sum_range_succ]

-- A tangent at the left endpoint of the threshold bracket works for all
-- smaller levels, including the endpoints of the zero branch.
theorem insufficient (g d : ℝ) (hd : d ≤ 57728/100000) : direct g d < target := by
  by_cases hz : ratio*d ≤ 2
  · rw [direct,low,ite_eq_left hz,mul_zero]
    norm_num [target]
  have hc := lt_of_not_ge hz
  have h : 0 < d := by unfold ratio at hc; linarith
  rw [cancel g hc,div_lt_iff₀ h]
  have hx : 0 < ratio*d-1 := by linarith
  have hy : 0 < ratio * (57728/100000)-1 := by norm_num [ratio]
  have ht := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at ht
  have hb := left_log
  unfold ratio target at *
  norm_num at ht hb ⊢
  linarith only [ht,hb,hd]

theorem above (g : ℝ) : target < direct g (57729/100000) := by
  rw [cancel g (by norm_num [ratio]),lt_div_iff₀ (by norm_num)]
  linarith only [right_log]

theorem required_level {g d : ℝ} (h : target ≤ direct g d) :
    57728/100000 < d := lt_of_not_ge fun hd => (insufficient g d hd).not_ge h

-- First branches from the differential-difference equations on pp. 47–48.
structure Profile (g : ℝ) (F f : ℝ → ℝ) : Prop where
  upper : ∀ u : ℝ, 0 < u → u ≤ 2 → F u = 2 * exp g / u
  lower : ∀ u : ℝ, 0 < u → u ≤ 2 → f u = 0
  contF : ContinuousOn (fun x => x * F x) (Set.Icc 2 3)
  contf : ContinuousOn (fun x => x * f x) (Set.Icc 2 4)
  dF : ∀ x ∈ Set.Ioo (2:ℝ) 3, HasDerivAt (fun t => t * F t) (f (x-1)) x
  df : ∀ x ∈ Set.Ioo (2:ℝ) 4, HasDerivAt (fun t => t * f t) (F (x-1)) x

lemma flat {s : ℝ} (hs : 2 < s) {u : ℝ → ℝ} (hc : ContinuousOn u (Set.Icc 2 s))
    (hd : ∀ x ∈ Set.Ioo (2:ℝ) s, HasDerivAt u 0 x) : u s = u 2 := by
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope u (fun _ => 0) hs hc hd
  have h := (div_eq_zero_iff.mp hx.symm).resolve_right (sub_ne_zero.mpr hs.ne')
  exact sub_eq_zero.mp h

variable {g : ℝ} {F f : ℝ → ℝ}

lemma upper_branch (p : Profile g F f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3) :
    F s = 2 * exp g / s := by
  by_cases h : s ≤ 2
  · exact p.upper s hs h
  have hc := p.contF.mono (Set.Icc_subset_Icc le_rfl hs')
  have he := flat (lt_of_not_ge h) hc (by
    intro x hx
    have hd := p.dF x ⟨hx.1,hx.2.trans_le hs'⟩
    rw [p.lower _ (by linarith [hx.1]) (by linarith [hx.2])] at hd
    exact hd)
  rw [p.upper 2 (by norm_num) le_rfl] at he
  rw [eq_div_iff hs.ne']
  linarith only [he]

theorem lower_branch (p : Profile g F f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 4) :
    f s = low g s := by
  unfold low
  split_ifs with h
  · exact p.lower _ hs h
  let u := fun x : ℝ => x*f x - 2 * exp g * log (x-1)
  have hc : ContinuousOn u (Set.Icc 2 s) := by
    have hl : ContinuousOn (fun x : ℝ => log (x-1)) (Set.Icc 2 s) :=
      (continuousOn_id.sub continuousOn_const).log (fun x hx => by
        change x - 1 ≠ 0
        linarith [hx.1])
    exact (p.contf.mono (Set.Icc_subset_Icc le_rfl hs')).sub (continuousOn_const.mul hl)
  have he := flat (lt_of_not_ge h) hc (by
    intro x hx
    have hd := p.df x ⟨hx.1,hx.2.trans_le hs'⟩
    rw [upper_branch p (by linarith [hx.1]) (by linarith [hx.2])] at hd
    have hl := (((hasDerivAt_id' x).sub_const 1).log
      (show x-1 ≠ 0 by linarith [hx.1])).const_mul (2 * exp g)
    convert hd.sub hl using 1
    ring)
  unfold u at he
  rw [p.lower 2 (by norm_num) le_rfl,show (2:ℝ)-1=1 by norm_num,log_one] at he
  rw [eq_div_iff hs.ne']
  linarith only [he]

theorem level_obstruction (p : Profile g F f) {d : ℝ} (hd : 0 < d)
    (hle : d ≤ 57728/100000) :
    2 * exp (-g) * ratio * f (ratio*d) < target := by
  have hr : 0 < ratio := by norm_num [ratio]
  rw [lower_branch p (mul_pos hr hd) (by unfold ratio; linarith)]
  exact insufficient g d hle

-- The same complement set, prime exclusions and strict cutoffs as the frozen S₂.
def allowed (N : ℕ) (z : ℝ) :=
  (range ⌈z⌉₊).filter (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N)

def input (N : ℕ) := ((range (N+1)).filter Nat.Prime).image (fun p => N-p)

def sifted (N : ℕ) (z : ℝ) :=
  (input N).filter (fun a => ∀ q ∈ allowed N z, ¬q ∣ a)

def firstAt (N q : ℕ) := (sifted N q).filter (fun a => q ∣ a)

def band (N : ℕ) (z y : ℝ) := (allowed N y).filter (fun q : ℕ => z ≤ (q:ℝ))

def loss (N : ℕ) (z y : ℝ) : ℕ := ∑ q ∈ band N z y, (firstAt N q).card

lemma ok {N q : ℕ} {z : ℝ} :
    q ∈ allowed N z ↔ (q:ℝ) < z ∧ q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N := by
  simp only [allowed,mem_filter,mem_range,Nat.lt_ceil]

lemma cutoff_mono (N : ℕ) {z y : ℝ} (h : z ≤ y) : sifted N y ⊆ sifted N z := by
  intro a ha
  obtain ⟨hx,hw⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hx,fun q hq => hw q ?_⟩
  exact ok.mpr ⟨(ok.mp hq).1.trans_le h,(ok.mp hq).2⟩

-- Assign each loss to the smallest admissible prime.
lemma partition (N : ℕ) (z y : ℝ) :
    sifted N z \ sifted N y = (band N z y).biUnion (firstAt N) := by
  ext m
  rw [mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨hz,hy⟩
    obtain ⟨hi,hf⟩ := mem_filter.mp hz
    have ht : ((allowed N y).filter (fun q => q ∣ m)).Nonempty := by
      by_contra h
      exact hy (mem_filter.mpr ⟨hi,fun q hq hd => h ⟨q,mem_filter.mpr ⟨hq,hd⟩⟩⟩)
    let q := ((allowed N y).filter (fun q => q ∣ m)).min' ht
    have hq : q ∈ (allowed N y).filter (fun t => t ∣ m) := min'_mem _ ht
    obtain ⟨hp,hd⟩ := mem_filter.mp hq
    refine ⟨q,mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,hd⟩⟩
    · exact le_of_not_gt fun h => hf q (ok.mpr ⟨h,(ok.mp hp).2⟩) hd
    · intro r hr hrd
      have hlt := (ok.mp hr).1
      have hy' := hlt.trans (ok.mp hp).1
      have hle : q ≤ r := min'_le _ r (mem_filter.mpr ⟨ok.mpr ⟨hy',(ok.mp hr).2⟩,hrd⟩)
      exact hlt.not_ge (by exact_mod_cast hle)
  · rintro ⟨q,hq,hm⟩
    obtain ⟨hp,hz⟩ := mem_filter.mp hq
    obtain ⟨hs,hd⟩ := mem_filter.mp hm
    exact ⟨cutoff_mono N hz hs,fun hy => (mem_filter.mp hy).2 q hp hd⟩

theorem buchstab (N : ℕ) {z y : ℝ} (h : z ≤ y) :
    loss N z y + (sifted N y).card = (sifted N z).card := by
  have sep {q r : ℕ} (hq : q ∈ band N z y) (hlt : q < r) :
      Disjoint (firstAt N q) (firstAt N r) := by
    rw [disjoint_left]
    intro m hm hn
    have hp := (ok.mp (mem_filter.mp hq).1).2
    exact (mem_filter.mp (mem_filter.mp hn).1).2 q
      (ok.mpr ⟨by exact_mod_cast hlt,hp⟩) (mem_filter.mp hm).2
  have hd : (↑(band N z y) : Set ℕ).PairwiseDisjoint (firstAt N) := by
    intro q hq r hr hn
    rcases lt_or_gt_of_ne hn with hl|hg
    · exact sep hq hl
    · exact (sep hr hg).symm
  have eq := card_sdiff_add_card_eq_card (cutoff_mono N h)
  rw [partition,card_biUnion hd] at eq
  exact eq

-- Exact type of the c46408e8c accepted theorem by nnzphy, kept as a parameter.
def WangInput : Prop := (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let normalizedSieve : ℕ → ℝ := fun N =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
      (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
        (Classical.propDecidable (hasSurvived N (N - p))))
        1 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (9356847524533 / 750000000000 : ℝ) - ε ≤ normalizedSieve N)

-- Official prepared target, retained verbatim to check the transfer.
def Frozen : Prop := (by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    let sifted : ℕ → ℝ → Finset ℕ := fun N z =>
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((6533916/1000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ))

def defect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

def base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
  1-1/((l.1 : ℝ)-1)^2 else 1

def theta (N : ℕ) := base *
  ((N.primeFactors.filter (fun l => 2 < l)).prod (fun l => ((l:ℝ)-1)/((l:ℝ)-2))) *
  (N:ℝ) / (Real.log (N:ℝ))^2

lemma base_eq : base = ∏' p : ℕ, (1 - defect p) := by
  let f := fun p : ℕ => 1 - defect p
  let e := fun p : Nat.Primes => p.val
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext h
  have hs : Function.mulSupport f ⊆ Set.range e := by
    intro p h
    by_cases hp : p.Prime
    · exact ⟨⟨p,hp⟩,rfl⟩
    · exact (h (by simp [f,defect,hp])).elim
  refine Eq.trans ?_ (hinj.tprod_eq hs)
  refine tprod_congr fun p => ?_
  by_cases hp : 2 < p.val <;> simp [e,defect,hp,p.property]

def start (N : ℕ) : ℝ := (N:ℝ)^(9/100:ℝ)
def stop (N : ℕ) : ℝ := (N:ℝ)^(50/309:ℝ)
def wang : ℝ := 9356847524533/750000000000
def budget : ℝ := 4456410524533/750000000000

def acceptedPrimes (N : ℕ) :=
  (range N).filter (fun p => p.Prime ∧ ¬p ∣ N)

def passes (N a : ℕ) : Prop :=
  ∀ q ∈ (range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N),
    (q:ℝ) < start N → ¬ q ∣ a

def count (N : ℕ) : ℝ :=
  ∑ p ∈ range N, if p ∈ acceptedPrimes N ∧ passes N (N-p) then (1:ℝ) else 0

lemma count_le {N : ℕ} (hN : 1 ≤ N) :
    count N ≤ ((sifted N (start N)).card:ℝ) := by
  let P := (range N).filter fun p => p ∈ acceptedPrimes N ∧ passes N (N-p)
  have hs : P.image (fun p => N-p) ⊆ sifted N (start N) := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    have hlt := mem_range.mp hl
    refine mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr
      ⟨mem_range.mpr (by omega),(mem_filter.mp ha).2.1⟩,rfl⟩,?_⟩
    intro q hq
    obtain ⟨hlq,hpr,hne,hcop⟩ := ok.mp hq
    have hle : start N ≤ N :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num)
    have ht : q < N := by exact_mod_cast hlq.trans_le hle
    have htwo := hpr.two_le
    exact hb q (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,by omega,
      hpr.coprime_iff_not_dvd.mp hcop⟩) hlq
  have hi : Set.InjOn (fun p => N-p) ↑P := by
    intro p hp q hq he
    have h₁ := mem_range.mp (mem_filter.mp (show p ∈ P from hp)).1
    have h₂ := mem_range.mp (mem_filter.mp (show q ∈ P from hq)).1
    dsimp at he
    omega
  have h := card_le_card hs
  rw [card_image_iff.mpr hi] at h
  rw [count,sum_boole]
  exact_mod_cast h

lemma wang_form (h : WangInput) (e : ℝ) (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → wang - e ≤ count N / theta N := by
  obtain ⟨N₀,h₀⟩ := h e he
  refine ⟨N₀,fun N hN hE => ?_⟩
  rw [theta,base_eq]
  exact h₀ N hN hE

-- An explicit sufficient analytic input, stated entirely on the original primes.
def BandEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    (loss N (start N) (stop N) : ℝ) ≤ (budget + δ) * theta N

lemma baseline (hw : WangInput) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      0 < theta N ∧ (wang - δ) * theta N ≤ ((sifted N (start N)).card:ℝ) := by
  let e := min δ 1
  obtain ⟨M,hm⟩ := wang_form hw e (lt_min hδ (by norm_num))
  refine ⟨max M 4,le_max_right _ _,fun N hn he => ?_⟩
  have h := hm N (by omega) he
  have ht : 0 < theta N := by
    have hp : 0 < wang - e := by
      have := min_le_right δ (1:ℝ)
      unfold wang e
      linarith
    have hp' := hp.trans_le h
    have hc : 0 ≤ count N := by
      unfold count
      rw [sum_boole]
      positivity
    exact (div_pos_iff.mp hp').elim (fun t => t.2) (fun t => (hc.not_gt t.1).elim)
  refine ⟨ht, le_trans ?_ (count_le (by omega : 1 ≤ N))⟩
  exact (le_div_iff₀ ht).mp ((sub_le_sub_left (min_le_left δ 1) wang).trans h)

lemma exact_budget : wang - budget = target := by norm_num [wang,budget,target]

-- A sharp sufficient threshold for the loss when using only the Wang constant.
theorem transfer (hw : WangInput) (hb : BandEstimate) : Frozen := by
  intro ε hε
  have he := half_pos hε
  obtain ⟨M,hm,hm'⟩ := baseline hw (ε/2) he
  obtain ⟨K,hk⟩ := hb (ε/2) he
  refine ⟨max M K,by omega,fun N hn hEven => ?_⟩
  obtain ⟨ht,hl⟩ := hm' N (by omega) hEven
  have hu := hk N (by omega) hEven
  have hz : start N ≤ stop N :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hc : (loss N (start N) (stop N):ℝ) + (sifted N (stop N)).card =
      (sifted N (start N)).card := by exact_mod_cast buchstab N hz
  change (target - ε) * theta N ≤ ((sifted N (stop N)).card:ℝ)
  rw [← exact_budget]
  linarith only [hc,hl,hu]

end LiS2
end
