import LiS2Compatibility

/-!
Low-modulus part of the signed progression sum for Li's second sieve count.
We use the accepted weighted Bombieri–Vinogradov theorem and the Mertens
product in ChenProgressionsNThirtieth. The residue is the moving integer N.
Developed with OpenAI Codex.
-/
noncomputable section
namespace LiS2
open Finset Filter Real
open scoped Classical

lemma piAP_eq (N m : ℕ) : piAP N m = ChenCore.primeAPCount N m (N % m) := by
  unfold piAP ChenCore.primeAPCount primes
  rw [Nat.floor_natCast]
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ))
  apply Finset.ext
  intro p
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range,Finset.mem_filter,Finset.mem_Icc]
  unfold Nat.ModEq
  constructor
  · rintro ⟨⟨hl,hp⟩,he⟩
    exact ⟨⟨hp.pos,by omega⟩,hp,he⟩
  · rintro ⟨⟨_,hl⟩,hp,he⟩
    exact ⟨⟨by omega,hp⟩,he⟩

def pntGap (N : ℕ) : ℝ := |((primes N).card:ℝ) - ChenCore.li2 N|

lemma deviation {N m : ℕ} (hm : 0 < m) (hc : Nat.Coprime m N) :
    |piAP N m - principal N m| ≤ ChenCore.maxPrimeAPError N m + pntGap N / m.totient := by
  have hcop : Nat.Coprime (N % m) m := by
    change Nat.gcd (N % m) m = 1
    rw [← Nat.gcd_rec]
    exact hc
  have he := PrimeBV.abs_primeAPCount_sub_li2_le_max
    (X := N) (x := N) (by positivity) le_rfl (Nat.mod_lt N hm) hcop
  rw [piAP_eq,principal]
  refine (abs_sub_le _ _ _).trans (add_le_add he ?_)
  rw [← sub_div, abs_div,abs_of_nonneg (by positivity : 0 ≤ (m.totient:ℝ)),abs_sub_comm]
  exact le_rfl

-- A pair with product m is recorded by its first divisor, even if
-- the supports for different q overlap.
lemma collect_pairs (Q : Finset ℕ) (D : ℕ → Finset ℕ) (Y : ℕ)
    (h : ∀ q ∈ Q, ∀ d ∈ D q, q*d ∈ Icc 1 Y)
    (F : ℕ → ℝ) (hf : ∀ m, 0 ≤ F m) :
    (∑ q ∈ Q, ∑ d ∈ D q, F (q*d)) ≤
      ∑ m ∈ Icc 1 Y, (m.divisors.card:ℝ) * F m := by
  let A := Σ _ : ℕ, ℕ
  let f := fun x : A => (⟨x.1*x.2,x.1⟩ : A)
  let S := Q.sigma D
  let T := (Icc 1 Y).sigma (fun m => m.divisors)
  have hmem (x : A) (hx : x ∈ S) : x.1*x.2 ∈ Icc 1 Y :=
    h _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2
  have hi : Set.InjOn f ↑S := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ _ he
    have h₁ : q*d = q'*d' := congrArg Sigma.fst he
    have h₂ : q = q' := congrArg (fun x : A => (x.2 : ℕ)) he
    subst q'
    have hp : 1 ≤ q*d := (mem_Icc.mp (hmem _ hx)).1
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    exact congrArg (fun n : ℕ => (⟨q,n⟩ : A)) (Nat.mul_left_cancel hq h₁)
  have ht : S.image f ⊆ T := by
    rw [image_subset_iff]
    intro x hx
    exact mem_sigma.mpr ⟨hmem x hx,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,Nat.ne_of_gt (mem_Icc.mp (hmem x hx)).1⟩⟩
  have hh : (∑ x ∈ S, F (x.1*x.2)) ≤ ∑ x ∈ T, F x.1 :=
    sum_le_sum_of_injOn f hi ht (fun _ _ => le_rfl) (fun x _ _ => hf x.1)
  simpa only [S,T,sum_sigma,sum_const,nsmul_eq_mul] using hh

lemma inv_mass (Q : Finset ℕ) (D : ℕ → Finset ℕ) {Y : ℕ} (hY : 1 ≤ Y)
    (h : ∀ q ∈ Q, ∀ d ∈ D q, q*d ∈ Icc 1 Y)
    (hc : ∀ q ∈ Q, ∀ d ∈ D q, Nat.Coprime q d) :
    (∑ q ∈ Q, ∑ d ∈ D q, (1:ℝ) / (q*d).totient) ≤ (exp 1 * (1+log Y))^2 := by
  let g := fun q : ℕ => (1:ℝ)/q.totient
  have hbound := ExceptionalModuli.sum_inv_totient_le Y hY
  have hh : (∑ a ∈ Icc 1 Y, g a)^2 ≤ (exp 1 * (1+log Y))^2 :=
    pow_le_pow_left₀ (sum_nonneg (fun i _ => by positivity)) hbound 2
  apply le_trans _ hh
  rw [sq, sum_mul]
  simp_rw [mul_sum]
  rw [sum_sigma',sum_sigma']
  let e := fun x : (_ : ℕ) × ℕ => x
  refine sum_le_sum_of_injOn e (Set.injOn_id _) ?_ ?_ ?_
  · rw [image_subset_iff]
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hp,hle⟩ := mem_Icc.mp (h q hq d hd)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hp,
      (Nat.le_of_dvd hp (dvd_mul_right q d)).trans hle⟩,mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left hp,(Nat.le_of_dvd hp (dvd_mul_left d q)).trans hle⟩⟩
  · rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    dsimp only [g,e]
    rw [Nat.totient_mul (hc q hq d hd),Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro a _ _
    unfold g
    positivity

lemma pnt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      pntGap N ≤ C * (N:ℝ) * (log N) ^ (-(5:ℝ)) := by
  obtain ⟨C,hC,he⟩ := PrimeBV.pnt_li2_error 5 (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually he] with N h
  rw [Nat.floor_natCast] at h
  have hp : primes N = (Icc 1 N).filter Nat.Prime := by
    apply Finset.ext
    intro p
    rw [primes,mem_filter,mem_filter,mem_range,mem_Icc]
    exact ⟨fun ⟨hl,ha⟩ => ⟨⟨ha.pos,by omega⟩,ha⟩,fun ⟨hh,ha⟩ => ⟨by omega,ha⟩⟩
  rwa [pntGap,hp]

lemma single_error {N q d : ℕ} (hpos : 0 < q*d) (hcop : Nat.Coprime (q*d) N)
    {v : ℝ} (hv : |v| ≤ 1) :
    |v * (piAP N (q*d) - principal N (q*d))| ≤
      ChenCore.maxPrimeAPError N (q*d) + pntGap N * (1 / (q*d).totient) := by
  rw [abs_mul, ← mul_div_assoc, mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (deviation hpos hcop)

theorem sum_error (N : ℕ) (Q : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    {Y : ℕ} (hY : 1 ≤ Y)
    (h : ∀ q ∈ Q, ∀ d ∈ D q, q*d ∈ Icc 1 Y ∧ Nat.Coprime q d ∧
      Nat.Coprime (q*d) N ∧ |w q d| ≤ 1) :
    |∑ q ∈ Q, ∑ d ∈ D q, w q d * (piAP N (q*d) - principal N (q*d))| ≤
      (∑ m ∈ Icc 1 Y, (m.divisors.card:ℝ) * ChenCore.maxPrimeAPError N m) +
        pntGap N * (exp 1 * (1 + log Y))^2 := by
  have hs := fun q hq d hd => (h q hq d hd).1
  have hc := fun q hq d hd => (h q hq d hd).2.1
  have ha := collect_pairs Q D Y hs _ (PrimeBV.maxPrimeAPError_nonneg N)
  have hb := mul_le_mul_of_nonneg_left (inv_mass Q D hY hs hc)
    (show 0 ≤ pntGap N from abs_nonneg _)
  refine le_trans ?_ (add_le_add ha hb)
  rw [mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hm,_,hn,hv⟩ := h q hq d hd
  exact single_error (mem_Icc.mp hm).1 hn hv

lemma theta_lower (N : ℕ) :
    (1/2:ℝ) * N / (log N)^2 ≤ theta N := by
  have h := ChenCore.singularFactor_ge_half N 1
  rw [ChenCore.singularFactor, mul_one] at h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ N)) (sq_nonneg _)

private lemma absorb {C K δ L X Y : ℝ}
    (_hC : 0 < C) (hK : 0 < K) (hδ : 0 < δ) (hL : 1 ≤ L) (hX : 0 ≤ X)
    (hbig : 2 * (C + 4 * K * exp 1 ^ 2) / δ ≤ L)
    (hY : 0 ≤ Y) (hYL : Y ≤ L) :
    C * X * L ^ (-(3:ℝ)) + (K * X * L ^ (-(5:ℝ))) * (exp 1 * (1+Y)) ^ 2 ≤
      δ * ((1/2:ℝ) * X / L^2) := by
  have hp : 0 < L := by linarith
  have hh : (exp 1 * (1+Y)) ^ 2 ≤ (exp 1 * (2*L)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))) ?_
  rw [Real.rpow_neg hp.le,Real.rpow_neg hp.le,Real.rpow_ofNat,Real.rpow_ofNat]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hbig) hX
  field_simp
  linarith only [h]

-- Arbitrary signed families, controlled uniformly below any fixed level < 1/2.
theorem low_uniform (σ δ : ℝ) (hσ : 0 ≤ σ) (hlt : σ < 1/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ q ∈ Q, ∀ d ∈ D q, 0 < q*d ∧ ((q*d:ℕ):ℝ) ≤ (N:ℝ)^σ ∧
        Nat.Coprime q d ∧ Nat.Coprime (q*d) N ∧ |w q d| ≤ 1) →
      |∑ q ∈ Q, ∑ d ∈ D q, w q d * (piAP N (q*d) - principal N (q*d))| ≤ δ * theta N := by
  obtain ⟨C,hC,hb⟩ := PrimeBV.max_prime_bv_weighted σ hlt 1 3 (by norm_num)
  obtain ⟨K,hK,hp⟩ := pnt_bound
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb,hp,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2 * (C + 4 * K * exp 1 ^ 2) / δ),
    eventually_ge_atTop 1] with N h₁ h₂ h₃ h₄ hn
  intro Q D w hw
  simp only [pow_one] at h₁
  let Y := ⌊(N:ℝ)^σ⌋₊
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hY : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hn' hσ)
  have hY' : (1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have hy : log Y ≤ log N := log_le_log (by linarith) ((Nat.floor_le
    (by positivity : 0 ≤ (N:ℝ)^σ)).trans (Real.rpow_le_self_of_one_le hn' (by linarith)))
  have hu := sum_error N Q D w hY (by
    intro q hq d hd
    obtain ⟨hl,hr,hrest⟩ := hw q hq d hd
    exact ⟨mem_Icc.mpr ⟨hl,Nat.le_floor hr⟩,hrest⟩)
  refine hu.trans ((add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))).trans ?_)
  exact (absorb hC hK hδ h₃ (by positivity) h₄ (Real.log_nonneg hY') hy).trans
    (mul_le_mul_of_nonneg_left (theta_lower N) hδ.le)

def sectionSum (N : ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (p : ℕ → Prop) [DecidablePred p] : ℝ :=
  ∑ q ∈ band N (start N) (stop N), ∑ d ∈ (D q).filter (fun d => p (q*d)),
    w q d * (piAP N (q*d) - principal N (q*d))

lemma split_remainder (N : ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (σ : ℝ) :
    remainder N D w = sectionSum N D w (fun m => (m:ℝ) ≤ (N:ℝ)^σ) +
      sectionSum N D w (fun m => (N:ℝ)^σ < m) := by
  unfold remainder sectionSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : ((q*d:ℕ):ℝ) ≤ (N:ℝ)^σ
  · simp only [h,not_lt.mpr h,↓reduceIte,add_zero]
  · simp only [h,lt_of_not_ge h,↓reduceIte,zero_add]

theorem low_part (σ δ : ℝ) (hσ : 0 ≤ σ) (hlt : σ < 1/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ D w, Valid N D w →
      (∀ q ∈ band N (start N) (stop N), ∀ d ∈ D q, |w q d| ≤ 1) →
      |sectionSum N D w (fun m => (m:ℝ) ≤ (N:ℝ)^σ)| ≤ δ * theta N := by
  filter_upwards [low_uniform σ δ hσ hlt hδ] with N h
  intro D w hv hw
  apply h
  intro q hq d hd
  obtain ⟨hd,hle⟩ := mem_filter.mp hd
  obtain ⟨_,hp,_,hc⟩ := ok.mp (mem_filter.mp hq).1
  have hh := (hv q hq).2 d hd
  exact ⟨Nat.mul_pos hp.pos hh.1,hle,(hv q hq).1.1 d hd,hc.mul_left hh.2,hw q hq d hd⟩

-- A remaining hypothesis involving high moduli only. Neither a small-prime
-- exceptional term nor a below-half remainder is passed to the caller.
def HighEstimates (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, Even N →
    ∃ (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      Valid N D w ∧ (∀ q ∈ band N (start N) (stop N), ∀ d ∈ D q, |w q d| ≤ 1) ∧
      mainMass N D w ≤ (budget + ε) * theta N ∧
      sectionSum N D w (fun m => (N:ℝ)^σ < m) ≤ ε * theta N

theorem close_low {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2)
    (he : HighEstimates σ) : Estimates := by
  intro ε hε
  obtain ⟨M,hM⟩ := he (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (low_part σ (ε/2) hσ hlt (half_pos hε))
  refine ⟨max M K,fun N hn hN => ?_⟩
  obtain ⟨D,w,hv,hw,hm,hh⟩ := hM N (by omega) hN
  have hl := (le_abs_self _).trans (hK N (by omega) D w hv hw)
  have ht : 0 ≤ theta N := le_trans (by positivity) (theta_lower N)
  refine ⟨D,w,hv,hm.trans (mul_le_mul_of_nonneg_right (by linarith) ht),?_⟩
  rw [split_remainder N D w σ]
  exact (add_le_add hl hh).trans (le_of_eq (by ring))

theorem from_high {σ : ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/2)
    (hw : WangInput) (he : HighEstimates σ) : Frozen :=
  from_AP hw (close_low hσ hlt he)

end LiS2
end
