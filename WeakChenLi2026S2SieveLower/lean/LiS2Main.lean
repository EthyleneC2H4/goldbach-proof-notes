import LiS2Marked

/-!
Mertens normalization uniform in the moving cut, including the moving
least prime factor. The factor N in the excluded primes is left intact.
-/
noncomputable section
namespace LiS2
open Finset Real Filter
open scoped Classical

lemma prime_asymp (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
    |((primes N).card:ℝ) / ((N:ℝ) / log N) - 1| ≤ δ := by
  obtain ⟨M,_,hm⟩ := SieveDirect.li2_ratio_asymp (half_pos hδ)
  obtain ⟨K,hK,hb⟩ := PrimeBV.pnt_li2_error 2 (by norm_num)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (2*K/δ), (tendsto_natCast_atTop_atTop
    (R := ℝ)).eventually hb, eventually_ge_atTop M, eventually_ge_atTop 2] with N h h₁ h₂ h₃
  have hn : 1 < (N:ℝ) := by exact_mod_cast h₃
  have hl := Real.log_pos hn
  have hf : primes N = (Icc 1 N).filter Nat.Prime := by
    apply Finset.ext
    intro p
    rw [primes,mem_filter,mem_filter,mem_range,mem_Icc]
    exact ⟨fun ⟨hl,hp⟩ => ⟨⟨hp.pos,by omega⟩,hp⟩,fun ⟨hp,ha⟩ => ⟨by omega,ha⟩⟩
  rw [Nat.floor_natCast,← hf,Real.rpow_neg hl.le,Real.rpow_ofNat] at h₁
  have hh : |((primes N).card:ℝ) / ((N:ℝ)/log N) - ChenCore.li2 N / ((N:ℝ)/log N)| ≤ δ/2 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<N/log N),div_le_iff₀ (by positivity)]
    apply h₁.trans
    change 2*K/δ ≤ log N at h
    rw [div_le_iff₀ hδ] at h
    field_simp
    linarith
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (hm N h₂)).trans (le_of_eq (by ring)))

def density (N : ℕ) (z : ℝ) :=
  ∏ p ∈ allowed N z, (1 - 1 / ((p:ℝ) - 1))

lemma allowed_eq (N : ℕ) (z : ℝ) : allowed N z = ChenCore.siftPrimes N 1 z := by
  apply Finset.ext
  intro p
  rw [allowed,ChenCore.siftPrimes,mem_filter,mem_filter,mul_one]
  constructor
  · rintro ⟨hl,hp,hne,hc⟩
    have := hp.two_le
    exact ⟨hl,hp,by omega,hp.coprime_iff_not_dvd.mp hc⟩
  · rintro ⟨hl,hp,ht,hc⟩
    exact ⟨hl,hp,by omega,hp.coprime_iff_not_dvd.mpr hc⟩

lemma density_eq (N : ℕ) (z : ℝ) : density N z =
    BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) := by
  rw [← allowed_eq]
  refine prod_congr rfl fun p hp => ?_
  have h := (ok.mp hp).2
  have := h.1.two_le
  have : 2 < p := by omega
  simp [ChenCore.chenG,this]

def scale (N : ℕ) (z : ℝ) := 2 * exp (-eulerMascheroniConstant) * log N / log z

lemma density_factor {N : ℕ} (hN : 1 < (N:ℝ)) {z : ℝ} (hz : 1 < z) :
    ((N:ℝ) / log N) *
        (2 * ChenCore.singularFactor N 1 * exp (-eulerMascheroniConstant) / log z) =
      scale N z * theta N := by
  rw [scale,theta,ChenCore.singularFactor, mul_one]
  change ((N:ℝ) / log N) * (2 * (base * _) * _ / _) = _
  have hn := log_pos hN
  have hl := log_pos hz
  field_simp

private lemma two_errors {x y A B η δ : ℝ}
    (hp : 0 ≤ A) (hq : 0 ≤ B) (he : 0 < η) (hu : η ≤ 1) (hd : η ≤ δ/3)
    (hx : |x-A| ≤ η*A) (hy : |y-B| ≤ η*B) :
    |x*y-A*B| ≤ δ*(A*B) := by
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have hx₀ : 0 ≤ (1-η)*A := mul_nonneg (by linarith) hp
  have hy₀ : 0 ≤ (1-η)*B := mul_nonneg (by linarith) hq
  have hlo := mul_le_mul (show (1-η)*A ≤ x by linarith only [h₁.1])
    (show (1-η)*B ≤ y by linarith only [h₂.1]) hy₀ (by linarith)
  have hhi := mul_le_mul (show x ≤ (1+η)*A by linarith only [h₁.2])
    (show y ≤ (1+η)*B by linarith only [h₂.2]) (by linarith) (by positivity)
  have h₃ : 1-δ ≤ (1-η)^2 := by nlinarith
  have h₄ : (1+η)^2 ≤ 1+δ := by nlinarith
  have hab := mul_nonneg hp hq
  exact abs_le.mpr ⟨by linarith only [hlo,mul_le_mul_of_nonneg_right h₃ hab],
    by linarith only [hhi,mul_le_mul_of_nonneg_right h₄ hab]⟩

-- In particular z may run through prime values. No constant depends on z.
theorem moving_density (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ z : ℝ, (N:ℝ)^(6/100:ℝ) ≤ z → z ≤ N →
      |((primes N).card:ℝ) * density N z - scale N z * theta N| ≤
        δ * (scale N z * theta N) := by
  let η := min 1 (δ/3)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨M,hm⟩ := ChenMertens.chen_eulerProd_asymp_mul η he
  filter_upwards [prime_asymp η he,eventually_ge_atTop M,eventually_ge_atTop 4]
    with N h hN hN'
  intro heven z hz hlo
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hz' : 1 < z := lt_of_lt_of_le (Real.one_lt_rpow hn (by norm_num)) hz
  have hs : (N:ℝ)^(ChenCore.t0 / 2) ≤ z :=
    (Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num [ChenCore.t0])).trans hz
  have hq := hm N 1 z hN heven le_rfl (by simpa using (show 1 ≤ N by omega)) hs hlo
  have hp : 0 < (N:ℝ)/log N := div_pos (by linarith) (log_pos hn)
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  rw [density_eq,← density_factor hn hz']
  have hpos := ChenCore.singularFactor_pos N 1
  have hl := log_pos hz'
  exact two_errors hp.le (by positivity) he (min_le_left ..) (min_le_right ..) h hq

-- Exactly isolate the local Rosser density. No asymptotic error has
-- been introduced by the removal of the marked primes from the modulus.
def raw (N : ℕ) (z : ℝ) (D : ℕ) (b : Bool) :=
  ∑ d ∈ mods N z D, rho N z D b d / (d.totient:ℝ)

lemma row_factor (N k : ℕ) (z : ℝ) (D : ℕ) (b : Bool) (hc : k.Coprime (core N z)) :
    (∑ d ∈ mods N z D, rho N z D b d * principal N (k*d)) =
    ((primes N).card:ℝ) / k.totient * raw N z D b := by
  rw [raw,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [principal,Nat.totient_mul (Nat.Coprime.of_dvd_right (mod_info hd).2.2.1 hc),Nat.cast_mul]
  ring

lemma density_pos (N : ℕ) (z : ℝ) : 0 < density N z := by
  apply prod_pos
  intro p hp
  obtain ⟨_,hpr,hne,_⟩ := ok.mp hp
  have := hpr.two_le
  have hr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))

-- Prime-box measure in precisely the same half-open intervals as the
-- least-divisor decomposition, in every dimension, with distinct factors.
def boxSum (N : ℕ) : List (ℝ × ℝ) → Finset ℕ → ℝ
  | [], _ => 1
  | (a,b) :: rest, used =>
      ∑ p ∈ (band N ((N:ℝ)^a) ((N:ℝ)^b)).filter (fun p => p ∉ used),
        (1 / (p.totient:ℝ)) * boxSum N rest (insert p used)

lemma bin_match {N : ℕ} {a : ℝ} (ha : 2 < (N:ℝ)^a) (b : ℝ) :
    band N ((N:ℝ)^a) ((N:ℝ)^b) = ChenMertens.primeBinCoprime N 1 a b := by
  apply Finset.ext
  intro p
  rw [band,mem_filter,ok,ChenMertens.primeBinCoprime,mem_filter,
    ChenMertens.mem_primeBin_iff,mul_one]
  constructor
  · rintro ⟨⟨hu,hp,_,hc⟩,hl⟩
    exact ⟨⟨hp,hl,hu⟩,hp.coprime_iff_not_dvd.mp hc⟩
  · rintro ⟨⟨hp,hl,hu⟩,hc⟩
    have ht := ha.trans_le hl
    exact ⟨⟨hu,hp,by intro he; rw [he] at ht; norm_num at ht,hp.coprime_iff_not_dvd.mpr hc⟩,hl⟩

lemma box_match (boxes : List (ℝ × ℝ)) (hx : ∀ ab ∈ boxes, 0 < ab.1) :
    ∀ᶠ N : ℕ in atTop, ∀ (U : Finset ℕ) (r : ℝ), boxSum N boxes U =
      ChenMertens.primeIterSum N 1 (fun _ => 1) boxes U r := by
  induction boxes with
  | nil => exact Eventually.of_forall (fun _ _ _ => rfl)
  | cons ab rest ih =>
    obtain ⟨a,b⟩ := ab
    have ha : 0 < a := hx (a,b) (by simp)
    have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually_gt_atTop 2,ih (fun x h => hx x (List.mem_cons_of_mem _ h))]
      with N hn hr
    intro U r
    change 2 < (N:ℝ)^a at hn
    rw [boxSum,ChenMertens.primeIterSum,bin_match hn b]
    refine sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (ChenMertens.mem_primeBin_iff.mp
      (mem_filter.mp (mem_filter.mp hp).1).1).1
    rw [Nat.totient_prime hpr,Nat.cast_sub hpr.pos,Nat.cast_one,
      hr (insert p U) (r-log p/log N)]

theorem box_limit (boxes : List (ℝ × ℝ)) (hx : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, |boxSum N boxes ∅ -
      (boxes.map (fun ab => log (ab.2 / ab.1))).prod| ≤ δ := by
  obtain ⟨M,hm⟩ := ChenMertens.prime_reciprocal_box_integral boxes hx δ hδ
  filter_upwards [box_match boxes (fun x h => (hx x h).1),eventually_ge_atTop M,
    eventually_ge_atTop 1] with N he hn hN
  have heq : boxes.map (fun ab => log (ab.2 / ab.1)) =
      boxes.map (fun ab => ∫ x in ab.1..ab.2, (1:ℝ) / x) := by
    apply List.map_congr_left
    intro ab hab
    obtain ⟨h₁,h₂⟩ := hx ab hab
    exact (integral_one_div_of_pos h₁ (h₁.trans h₂)).symm
  rw [heq,he ∅ 0]
  exact (hm N 1 hn le_rfl (by simpa using hN)).2

-- Local Rosser factor, normalized to the full Euler product at the actual cut.
def model (N k : ℕ) (z : ℝ) (D : ℕ) (b : Bool) : ℝ :=
  scale N z * (raw N z D b / density N z / (k.totient:ℝ))

def modelSum (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool) : ℝ :=
  ∑ k ∈ A, model N k (z k) (L k) b

def variation (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool) : ℝ :=
  ∑ k ∈ A, |model N k (z k) (L k) b|

def GoodCuts (N : ℕ) (A : Finset ℕ) (z : ℕ → ℝ) :=
  ∀ k ∈ A, inner N ≤ z k ∧ z k ≤ N ∧ z k ≤ least k

lemma theta_nn (N : ℕ) : 0 ≤ theta N := le_trans (by positivity) (theta_lower N)

theorem stage_model (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (A : Finset ℕ) (z : ℕ → ℝ) (L : ℕ → ℕ) (b : Bool), GoodCuts N A z →
      |stageMass N A z L b - modelSum N A z L b * theta N| ≤
        variation N A z L b * (δ * theta N) := by
  filter_upwards [moving_density δ hδ,eventually_ge_atTop 2] with N h hn
  intro he A z L b hz
  rw [stageMass,modelSum,variation,sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hl,hu,hc⟩ := hz k hk
  have hp := density_pos N (z k)
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have hzp : 1 < z k := (Real.one_lt_rpow hn' (by norm_num : (0:ℝ)<6/100)).trans_le hl
  have hpos : 0 ≤ scale N (z k) :=
    div_nonneg (mul_nonneg (by positivity) (log_pos hn').le) (log_pos hzp).le
  let v := raw N (z k) (L k) b / density N (z k) / (k.totient:ℝ)
  have hv := mul_le_mul_of_nonneg_right (h he (z k) hl hu) (abs_nonneg v)
  rw [row_factor _ _ _ _ _ (min_core hc),model]
  have heq : ((primes N).card:ℝ) / k.totient * raw N (z k) (L k) b =
      ((primes N).card:ℝ) * density N (z k) * v := by
    unfold v
    field_simp
  rw [heq]
  change |_ - scale N (z k) * v * theta N| ≤ |scale N (z k) * v| * _
  rw [show scale N (z k) * v * theta N = scale N (z k) * theta N * v by ring,
    ← sub_mul,abs_mul,abs_mul,abs_of_nonneg hpos]
  exact hv.trans (le_of_eq (by ring))

lemma cuts_outer {N : ℕ} (hn : 1 ≤ N) : GoodCuts N (outer N) (fun _ => start N) := by
  intro q hq
  obtain ⟨hl,_,hp,_⟩ := mem_band.mp hq
  rw [least,hp.minFac_eq]
  exact ⟨inner_start hn,Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num),hl⟩

lemma cuts_pair {N : ℕ} (hn : 1 ≤ N) : GoodCuts N (pairSet N) (fun _ => inner N) := by
  intro k hk
  exact ⟨le_rfl,Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num),pair_cut hn k hk⟩

lemma cuts_late {N : ℕ} (hn : 1 ≤ N) : GoodCuts N (lateSet N) least := by
  intro k hk
  obtain ⟨⟨q,r⟩,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨hp,hl,_⟩ := late_below N q hq r hr
  obtain ⟨hg,hu,_⟩ := mem_band.mp hr
  have hf : far N ≤ N :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  change inner N ≤ least (q*r) ∧ least (q*r) ≤ N ∧ _
  rw [least,recover hp hl]
  exact ⟨(inner_start hn).trans ((start_mid hn).trans hg),
    ((lt_min_iff.mp hu).2.trans_le hf).le,le_rfl⟩

lemma cuts_triple {N : ℕ} (hn : 1 ≤ N) : GoodCuts N (tripleSet N) least := by
  intro k hk
  obtain ⟨⟨m,u⟩,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨hm,hu⟩ := mem_sigma.mp hx
  obtain ⟨hp,hl,_⟩ := third_below N m hm u hu
  obtain ⟨hg,ht,_⟩ := mem_band.mp hu
  have hm' : (m.minFac:ℝ) ≤ N := by
    obtain ⟨⟨q,r⟩,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,hr⟩ := mem_sigma.mp hy
    obtain ⟨hpr,hlt,_⟩ := mid_below N q hq r hr
    have hj : mid N ≤ N :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
    change ((q*r).minFac:ℝ) ≤ N
    rw [recover hpr hlt]
    exact ((lt_min_iff.mp (mem_band.mp hr).2.1).2.trans_le hj).le
  change inner N ≤ least (m*u) ∧ least (m*u) ≤ N ∧ _
  rw [least,recover hp hl]
  exact ⟨hg,(ht.trans_le hm').le,le_rfl⟩

def mainCoefficient {N : ℕ} (v : Plan N) : ℝ :=
  modelSum N (outer N) (fun _ => start N) v.one true -
    modelSum N (pairSet N) (fun _ => inner N) v.two false +
    modelSum N (tripleSet N) least v.three true -
    modelSum N (lateSet N) least v.finalPair false

def normCost {N : ℕ} (v : Plan N) : ℝ :=
  variation N (outer N) (fun _ => start N) v.one true +
    variation N (pairSet N) (fun _ => inner N) v.two false +
    variation N (tripleSet N) least v.three true +
    variation N (lateSet N) least v.finalPair false

theorem mass_estimate (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ v : Plan N,
      mass v ≤ (mainCoefficient v + δ * normCost v) * theta N := by
  filter_upwards [stage_model δ hδ,eventually_ge_atTop 1] with N h hn
  intro he v
  have h₁ := (abs_le.mp (h he _ _ v.one true (cuts_outer hn))).2
  have h₂ := (abs_le.mp (h he _ _ v.two false (cuts_pair hn))).1
  have h₃ := (abs_le.mp (h he _ _ v.three true (cuts_triple hn))).2
  have h₄ := (abs_le.mp (h he _ _ v.finalPair false (cuts_late hn))).1
  unfold mass mainCoefficient normCost
  linarith only [h₁,h₂,h₃,h₄]

-- The first inequality depends on the Rosser weights and finite prime
-- products. The second is a one-sided estimate restricted to large moduli.
def Remaining (σ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Even N → ∃ v : Plan N,
    mainCoefficient v + η * normCost v ≤ 5935/1000 ∧
    upperTail v σ ≤ 5/1000 * theta N

theorem reduce_remaining {σ : ℝ} (hh : Remaining σ) : MarkedEstimates σ := by
  obtain ⟨η,hη,h⟩ := hh
  filter_upwards [h,mass_estimate η hη] with N hN hm
  intro he
  obtain ⟨v,hv,ht⟩ := hN he
  exact ⟨v,(hm he v).trans (mul_le_mul_of_nonneg_right hv (theta_nn N)),ht⟩

theorem from_remaining {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2)
    (hw : WangInput) (hh : Remaining σ) : Frozen :=
  from_marked hσ hlt hw (reduce_remaining hh)

end LiS2
end
