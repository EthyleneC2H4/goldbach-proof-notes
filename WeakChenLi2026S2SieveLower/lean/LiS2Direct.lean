import LiS2Main

-- SPDX-License-Identifier: Apache-2.0
-- Specialized from LogTruSoul's Dyadic2kLitRiNarrowStripSieve/RI/
-- RosserSource.lean and RosserUpperDensity.lean (0cfc678b73a212188ea876468ee4f516c7df9793).
-- This version sums directly over the finite divisors used in LiS2.raw.
/-! The dimension-one density source specializes the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc` to the RI sieve weights. -/

namespace LiS2.Direct
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open Finset GoldbachRoughFifth in
noncomputable def rosserBand (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p) : BoundingSieve where
  support := (Icc 1 (∏ p∈P,p)).filter fun n => n.Coprime (∏ p∈P,p)
  prodPrimes := ∏ p∈P,p
  prodPrimes_squarefree := by
    have h := Nat.squarefree_prod_primeFactors (∏ p∈P,p)
    rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)] at h
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := ((∏ p∈P,p).totient:ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p h _ := by
    rw [progressionDensity_prime h]
    have h₁ : (1:ℝ)<p := by exact_mod_cast h.one_lt
    exact one_div_pos.mpr (sub_pos.mpr h₁)
  nu_lt_one_of_prime p h hd := by
    have h₀ := prod_pos (fun q hq => (hp q hq).1.pos)
    have hm := Nat.mem_primeFactors.mpr ⟨h,hd,h₀.ne'⟩
    rw [Nat.primeFactors_prod (fun q hq => (hp q hq).1)] at hm
    have h₂ : (2:ℝ)<p := by exact_mod_cast (hp p hm).2
    rw [progressionDensity_prime h]; exact (div_lt_one (by linarith)).mpr (by linarith)
open Finset MathlibNt.SieveTheory.SwitchingPrinciple in
theorem rosser_band_local :
    ∃ K : ℝ,2≤K ∧ ∀ (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p),
      HasDimensionOneLocalProductBound (rosserBand P hp) K := by
  obtain ⟨J,hJ,hmain⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩; intro P hp a b ha hab
  have hf : (rosserBand P hp).prodPrimes.primeFactors=P := Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf]
  let B := P.filter fun (p : ℕ) => a≤(p:ℝ) ∧ (p:ℝ)<b
  have hb (p : ℕ) (h : p∈B) := hp p (mem_filter.mp h).1
  have h := hmain B hb a b ha hab (fun p h => (mem_filter.mp h).2)
  have hla : 0<Real.log a := Real.log_pos (by linarith)
  have hlb : 0≤Real.log b := Real.log_nonneg (by linarith)
  calc
    _ = ∏ p∈B,(1-1/((p:ℝ)-1))⁻¹ := by
      apply prod_congr rfl; intro p hp'; change (1-GoldbachRoughFifth.progressionDensity p)⁻¹=_
      rw [GoldbachRoughFifth.progressionDensity_prime (hb p hp').1]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 J) hla.le))
      (div_nonneg hlb hla.le))

def rosserDensityProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))

open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve

theorem rosserSieveAmplitude_eq :
    suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
  suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract

lemma mass_identity (N : ℕ) (z : ℝ) (D : ℕ)
    (hp : ∀ p ∈ allowed N z, p.Prime ∧ 2 < p) :
    (rosserBand (allowed N z) hp).mainSum
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight (core N z) D) =
    raw N z D false := by
  classical
  change (∑ d ∈ (core N z).divisors, rho N z D false d * (d.totient:ℝ)⁻¹) = _
  simp only [← div_eq_mul_inv]
  symm
  refine sum_subset (filter_subset (fun d => d < D) _) ?_
  intro d hd h
  have hle : D ≤ d := le_of_not_gt fun hl => h (mem_filter.mpr ⟨hd,hl⟩)
  rw [rho_off hle,zero_div]

theorem lower_density {s ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (N : ℕ) (y : ℝ), y ≤ (D : ℝ) ^ (1 / s) →
      density N y * (suzukiContinuousLowerFactor s - ε) ≤ raw N y D false := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hlo⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLA := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hLA, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hLA hD hD₂
  intro N y hcut
  let P := allowed N y
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := by
    obtain ⟨_,hpr,hn,_⟩ := ok.mp h
    have := hpr.two_le
    exact ⟨hpr,by omega⟩
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := Nat.lt_ceil.mpr ((ok.mp (show p ∈ P from hf ▸ h)).1.trans_le hcut)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hlower := hlo S K hK (hlocal P hp) D hD₂ s hs (hσ _ hD) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤
    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hlower
  rw [he, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hc] at hlower
  have hmass := mass_identity N y D hp
  refine le_trans ?_ hmass.le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hLA _).2.le _) hV).trans hlower

lemma profile_low {s : ℝ} (h₂ : 2 ≤ s) (h₄ : s ≤ 4) :
    suzukiContinuousLowerFactor s = 2 * Real.exp Real.eulerMascheroniConstant *
      Real.log (s - 1) / s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract h₂ h₄,
    suzukiLowerSieveFactorFirstInterval_eq_log h₂ h₄,rosserSieveAmplitude_eq]

open Real
open scoped Topology Classical

def cutoff (N : ℕ) (d : ℝ) : ℕ := ⌈(N:ℝ)^d⌉₊
def seed : ℝ := 2 * exp (-eulerMascheroniConstant) * ratio

lemma seed_pos : 0 < seed := by unfold seed ratio; positivity

lemma scale_stop {N : ℕ} (hn : 1 < (N:ℝ)) : scale N (stop N) = seed := by
  unfold scale stop seed ratio
  rw [log_rpow (by positivity)]
  have := log_pos hn
  field_simp

lemma product_profile {d : ℝ} (h₂ : 2 < ratio*d) (h₄ : ratio*d ≤ 4) :
    seed * suzukiContinuousLowerFactor (ratio*d) = direct eulerMascheroniConstant d := by
  rw [profile_low h₂.le h₄,direct,low,ite_eq_right (not_le.mpr h₂)]
  rfl

lemma cut_pos {d : ℝ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => cutoff N d) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma cut_root {d : ℝ} (hd : 0 < d) (N : ℕ) :
    stop N ≤ (cutoff N d:ℝ) ^ (1 / (ratio*d)) := by
  have hr : 0 < ratio := by unfold ratio; norm_num
  have h : (N:ℝ)^d ≤ (cutoff N d:ℝ) := Nat.le_ceil _
  have he := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / (ratio*d))
  rw [← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ)),
    show d * (1 / (ratio*d)) = 50/309 by unfold ratio; field_simp] at he
  exact he

lemma d_positive {d : ℝ} (hd : 2 < ratio*d) : 50/309 < d := by unfold ratio at hd; linarith

lemma stop_range {N : ℕ} (hn : 1 < (N:ℝ)) :
    (N:ℝ)^(6/100:ℝ) ≤ stop N ∧ stop N ≤ (N:ℝ) :=
  ⟨rpow_le_rpow_of_exponent_le hn.le (by norm_num),
    rpow_le_self_of_one_le hn.le (by norm_num)⟩

lemma cut_range {d : ℝ} (hd : 2 < ratio*d) {N : ℕ} (hn : 1 < (N:ℝ)) :
    1 < cutoff N d ∧ stop N ≤ (cutoff N d:ℝ) := by
  have h := d_positive hd
  exact ⟨Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow hn (show 0 < d by linarith)),
    (rpow_le_rpow_of_exponent_le hn.le h.le).trans (Nat.le_ceil _)⟩

lemma choose_margin {k c : ℝ} (hc : 0 < c) (h : c < seed * k) :
    ∃ e : ℝ, 0 < e ∧ e < k ∧ c < (1-e)*seed*(k-e) := by
  have hp : 0 < k := pos_of_mul_pos_right (hc.trans h) seed_pos.le
  have hm : Continuous (fun e : ℝ => (1-e)*seed*(k-e)) := by fun_prop
  have ht : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), c < (1-e)*seed*(k-e) :=
    hm.continuousAt.eventually (lt_mem_nhds (by simpa using h))
  have hb := (ht.filter_mono nhdsWithin_le_nhds).and
    ((gt_mem_nhds hp).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  obtain ⟨e,⟨h₁,h₂⟩,h₃⟩ := (hb.and self_mem_nhdsWithin).exists
  exact ⟨e,h₃,h₂,h₁⟩

-- The full main term, expressed in the target normalization, at any
-- exponent in the first nonzero interval of the linear lower sieve.
theorem main_lower {d c : ℝ} (h₂ : 2 < ratio*d) (h₄ : ratio*d ≤ 4)
    (hc : 0 < c) (hmargin : c < direct eulerMascheroniConstant d) :
    ∀ᶠ N : ℕ in atTop, Even N →
      c * theta N ≤ ((primes N).card:ℝ) * raw N (stop N) (cutoff N d) false := by
  rw [← product_profile h₂ h₄] at hmargin
  obtain ⟨e,he,hek,hc'⟩ := choose_margin hc hmargin
  have hd : 0 < d := by linarith [d_positive h₂]
  have ht := (cut_pos hd).eventually (lower_density h₂.le he)
  filter_upwards [moving_density e he,ht,eventually_ge_atTop 2] with N h h' hN
  intro hE
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hlim := (abs_le.mp (h hE (stop N) (stop_range hn).1 (stop_range hn).2)).1
  rw [scale_stop hn] at hlim
  have hh : (1-e)*seed*theta N ≤ ((primes N).card:ℝ) * density N (stop N) := by
    linarith only [hlim]
  have hD := h' N (stop N) (cut_root hd N)
  apply le_trans (mul_le_mul_of_nonneg_right hc'.le (theta_nn N))
  apply le_trans _ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ ((primes N).card:ℝ)))
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hek.le)]

def rem (N : ℕ) (d : ℝ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ m ∈ (mods N (stop N) (cutoff N d)).filter P,
    rho N (stop N) (cutoff N d) false m * (piAP N m - principal N m)

lemma low_error (σ ε : ℝ) (hσ : 0 ≤ σ) (hσ' : σ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℝ, |rem N d (lowMod N σ)| ≤ ε * theta N := by
  filter_upwards [low_uniform σ ε hσ hσ' hε] with N h
  intro d
  let D := (mods N (stop N) (cutoff N d)).filter (lowMod N σ)
  let w := rho N (stop N) (cutoff N d) false
  have h' := h {1} (fun _ => D) (fun _ => w) (by
    intro k hk m hm
    obtain rfl := mem_singleton.mp hk
    obtain ⟨hm,hl⟩ := mem_filter.mp hm
    obtain ⟨hp,_,_,hc⟩ := mod_info hm
    rw [one_mul]
    exact ⟨hp,hl,Nat.coprime_one_left _,hc,rho_small ..⟩)
  simpa only [sum_singleton,one_mul,rem,D,w] using h'

lemma tail_empty {N : ℕ} {d σ : ℝ} (hN : 1 ≤ N) (hd : d ≤ σ) :
    rem N d (highMod N σ) = 0 := by
  have hx : (N:ℝ)^d ≤ (N:ℝ)^σ :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hd
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm,hg⟩ := mem_filter.mp hm
  have hl : (m:ℝ) < (N:ℝ)^d := Nat.lt_ceil.mp (mod_info hm).2.1
  exact ((hl.trans_le hx).not_ge (le_of_lt hg)).elim

lemma split_lower (N : ℕ) (d σ : ℝ) :
    apRow N 1 (stop N) (cutoff N d) false =
      ((primes N).card:ℝ) * raw N (stop N) (cutoff N d) false +
        rem N d (highMod N σ) + rem N d (lowMod N σ) := by
  rw [apRow,raw,mul_sum,rem,rem,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [one_mul]
  by_cases hh : (m:ℝ) ≤ (N:ℝ)^σ
  · simp only [lowMod,highMod,hh,not_lt.mpr hh,↓reduceIte,principal]
    ring
  · simp only [lowMod,highMod,hh,lt_of_not_ge hh,↓reduceIte,principal]
    ring

-- At the chosen exponent the only term beyond the mass calculation and BV
-- is the signed contribution of the displayed high moduli.
theorem mass_plus_tail {d c : ℝ} (h₂ : 2 < ratio*d) (h₄ : ratio*d ≤ 4)
    (hc : 0 < c) (hg : c < direct eulerMascheroniConstant d)
    {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2) :
    ∀ᶠ N : ℕ in atTop, Even N → c * theta N + rem N d (highMod N σ) ≤
      ((sifted N (stop N)).card:ℝ) := by
  let e := (direct eulerMascheroniConstant d - c)/2
  have he : 0 < e := by unfold e; linarith
  have hmid := main_lower h₂ h₄ (show 0 < c+e by positivity) (by unfold e; linarith)
  filter_upwards [hmid, low_error σ e hσ hlt he, eventually_ge_atTop 2] with N h h₁ hn
  intro heven
  have hcut := cut_range h₂ (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hcount := (row_bounds N 1 (stop N) (cutoff N d) hcut.1 hcut.2 (Nat.coprime_one_left _)).1
  rw [split_lower N d σ] at hcount
  have hr : row N 1 (stop N) = ((sifted N (stop N)).card:ℝ) := by simp [row]
  rw [hr] at hcount
  linarith only [h heven,(abs_le.mp (h₁ d)).1,hcount]

theorem below_half {d c : ℝ} (h₂ : 2 < ratio*d) (hd : d < 1/2)
    (hc : 0 < c) (hg : c < direct eulerMascheroniConstant d) :
    ∀ᶠ N : ℕ in atTop, Even N → c * theta N ≤ ((sifted N (stop N)).card:ℝ) := by
  have h0 : 0 ≤ d := by linarith [d_positive h₂]
  have h₄ : ratio*d ≤ 4 := by unfold ratio; linarith
  filter_upwards [mass_plus_tail h₂ h₄ hc hg h0 hd,eventually_ge_atTop 1] with N h hn
  intro he
  simpa only [tail_empty hn le_rfl,add_zero] using h he

-- Approach d = 1/2 from the left. In particular the coefficient can
-- be taken arbitrarily close to 8 log(209/100) without a new hypothesis.
theorem half_limit {c : ℝ} (hc : 0 < c) (hu : c < 8 * log (209/100)) :
    ∀ᶠ N : ℕ in atTop, Even N → c * theta N ≤ ((sifted N (stop N)).card:ℝ) := by
  let F := fun x : ℝ => 4 * log (ratio*x-1) / x
  have h : ContinuousAt F (1/2) := by
    unfold F
    have hg : Continuous (fun t : ℝ => ratio*t-1) := by fun_prop
    have hh := hg.continuousAt (x := 1/2) |>.log (by norm_num [ratio])
    exact (continuousAt_const.mul hh).div continuousAt_id (by norm_num)
  have h₁ : c < F (1/2) := by
    unfold F
    norm_num [ratio]
    linarith only [hu]
  have hg : ∀ᶠ d in 𝓝 (1/2:ℝ), c < F d := h.eventually (lt_mem_nhds h₁)
  have hb : ∀ᶠ d in 𝓝 (1/2:ℝ), 1/3 < d := lt_mem_nhds (by norm_num)
  have ht : ∀ᶠ d in 𝓝[<] (1/2:ℝ), c < F d ∧ 1/3 < d :=
    (hg.and hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,⟨hcd,hd⟩,hlt⟩ := (ht.and self_mem_nhdsWithin).exists
  have hx : 2 < ratio*d := by unfold ratio; linarith
  exact below_half hx hlt hc (by rw [cancel _ hx]; exact hcd)

theorem explicit_lower :
    ∀ᶠ N : ℕ in atTop, Even N →
      (589731252/100000000:ℝ) * theta N ≤ ((sifted N (stop N)).card:ℝ) := by
  apply half_limit (by norm_num)
  have hh := (half 0).1
  rw [cancel 0 (by norm_num [ratio])] at hh
  norm_num [ratio] at hh ⊢
  linarith only [hh]

-- The remaining one-sided estimate uses the genuine moving residue N.
def Tail58 : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    -(14/1000) * theta N ≤ rem N (58/100) (highMod N (4999/10000))

lemma margin58 : target + 14/1000 < direct eulerMascheroniConstant (58/100) := by
  rw [cancel _ (by norm_num [ratio])]
  have h := (enclosure (x := ratio*(58/100) - 1)
    (by norm_num [ratio]) (by norm_num [ratio]) 12).1
  norm_num [ratio,target,sum_range_succ] at h ⊢
  linarith only [h]

theorem from_tail58 (hh : Tail58) : Frozen := by
  have h := mass_plus_tail (d := 58/100) (by norm_num [ratio]) (by norm_num [ratio])
    (by norm_num [target]) margin58 (by norm_num : (0:ℝ) ≤ 4999/10000) (by norm_num)
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and hh)
  refine ⟨max 4 M,le_max_left ..,fun N hn he => ?_⟩
  obtain ⟨hu,hv⟩ := hM N (by omega)
  change (target - ε) * theta N ≤ ((sifted N (stop N)).card:ℝ)
  linarith only [hu he,hv he,mul_nonneg hε.le (theta_nn N)]

end
end LiS2.Direct

namespace LiS2.Direct
open Filter Real

theorem endpoint (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      (8 * log (209 / 100) - ε) * theta N ≤ ((sifted N (stop N)).card:ℝ) := by
  by_cases h : 0 < 8 * log (209 / 100) - ε
  · obtain ⟨M,hm⟩ := eventually_atTop.mp (half_limit h (by linarith))
    exact ⟨max 4 M,le_max_left ..,fun N hn => hm N (by omega)⟩
  · exact ⟨4,le_rfl,fun N _ _ => (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
      (theta_nn N)).trans (by positivity)⟩

end LiS2.Direct

-- Comparison with the prepared statement. In each case only the coefficient
-- changes. We do not assign the official theorem name to a weaker result.
theorem LiS2.s2_explicit : (by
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
      ((589731252/100000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := by
  intro base theta sifted ε hε
  obtain ⟨M,hm⟩ := Filter.eventually_atTop.mp LiS2.Direct.explicit_lower
  refine ⟨max 4 M,le_max_left ..,fun N hn he => ?_⟩
  change (589731252/100000000 - ε) * LiS2.theta N ≤
    ((LiS2.sifted N (LiS2.stop N)).card:ℝ)
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (LiS2.theta_nn N)).trans
    (hm N (by omega) he)

theorem LiS2.s2_limit : (by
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
      ((8 * Real.log (209 / 100) : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := LiS2.Direct.endpoint
