import BlanketBridge
/- Stronger joint estimate for both BMOR challenges, with explicit finite inputs. OpenAI GPT-6 and Codex. -/

namespace G018Strong
open G018AP G018Tail65 G018Uniform Conjectures.Goldbach.GmUnsmoothPsiApAux
noncomputable section

lemma log17 : Real.log (1700000000000:ℝ) ≤ 28.17 := by
  have ht := (G018Packed.logK_approx (p:=17) (by decide) (by decide)).2
  have hh : G018Packed.logK 17 ≤ 2834000 := by decide +kernel
  have hu : (G018Packed.logK 17:ℝ) ≤ 2834000 := by exact_mod_cast hh
  rw [show (1700000000000:ℝ) = 17*10^11 by norm_num,Real.log_mul (by norm_num)
    (by norm_num), Real.log_pow,Real.log_ten_eq]
  norm_num at ht ⊢
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

lemma strong_margin {x : ℝ} (hx : 1700000000000 ≤ x) :
    Real.sqrt x * (0.0419*(Real.log x)^2+4.04) < x/(1240*Real.log x) := by
  let t := Real.log x - Real.log 1700000000000
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log (by norm_num) hx)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have ht' : Real.log x ≤ 28.17+t := by unfold t;linarith only [log17]
  have hx' : 0 < x := by linarith
  have hY : 0 < Real.sqrt x := by positivity
  have hE : Real.sqrt x = Real.sqrt 1700000000000 * Real.exp (t/2) := by
    have hA : t/2 = Real.log (Real.sqrt x) - Real.log (Real.sqrt 1700000000000) := by
      unfold t
      rw [Real.log_sqrt hx'.le,Real.log_sqrt (by norm_num)]
      ring
    rw [hA,Real.exp_sub,Real.exp_log hY,Real.exp_log (by positivity)]
    field_simp
  have hE' : (1+t/6)^3 ≤ Real.exp (t/2) := by
    rw [show t/2 = ↑(3:ℕ)*(t/6) by push_cast;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t/6)]) 3
  have hm : 1303000 ≤ Real.sqrt 1700000000000 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hB : (0.0419*Real.log x^2+4.04)*(1240*Real.log x) < Real.sqrt x := by
    calc
      _ ≤ (0.0419*(28.17+t)^2+4.04)*(1240*(28.17+t)) := by gcongr
      _ < 1303000*(1+t/6)^3 := by linarith only [ht,sq_nonneg t,pow_nonneg ht 3]
      _ ≤ _ := by rw [hE];exact mul_le_mul hm hE' (by positivity) (by positivity)
  rw [lt_div_iff₀ (by positivity : 0 < 1240*Real.log x),mul_assoc]
  exact (mul_lt_mul_of_pos_left hB hY).trans_eq (Real.mul_self_sqrt hx'.le)

theorem broader_tail (h : Nonvanishing)
    (d a : ℕ) (x : ℝ) (hd : 3 ≤ d) (hu : d ≤ 10000) (ha : a.Coprime d)
    (hx : 1700000000000 ≤ x) :
    |G018AP.mass d a ⌊x⌋₊ - x/d.totient| < x/(1240*Real.log x) := by
  let Y := Real.sqrt x
  let m : ℝ := d.totient
  let c := width d Y
  let δ := c/Y
  have hy : 800000 ≤ Y := Real.le_sqrt_of_sq_le (by linarith)
  have hy' : 0 < Y := by linarith
  have hm : 1 ≤ m := by unfold m;exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (by omega))
  obtain ⟨hw,hδ',hw'⟩ := width_size hd hy
  have hcp : 0 < c := lt_of_lt_of_le (by norm_num) hw
  have hδ : 0 < δ := by unfold δ; positivity
  have hY : (d:ℝ)<Real.sqrt x :=
    lt_of_le_of_lt (show (d:ℝ) ≤ 10000 by exact_mod_cast hu) (by linarith)
  have hp := priced hd hu (by linarith : 0 < x) (large_log (show 640000000000 ≤ x by linarith only [hx])) hy
  have hv := (log_u_small hd hu).2
  have hu' : Real.log (qmaxNat d:ℝ) ≤ 9.22 :=
    (Real.log_le_log (by unfold qmaxNat;split <;> norm_cast <;> omega)
      (show (qmaxNat d:ℝ) ≤ d by unfold qmaxNat;split <;> norm_cast <;> omega)).trans hv
  have hb := bounds_uniform hw hw' hp (large_log (show 640000000000 ≤ x by linarith only [hx])) hδ.le hδ' hu' hv hm hy
  have he' := g018_price_part2_norm_error_bound h hd ha (by linarith) hY hw
    (hδ'.trans (by norm_num))
  refine lt_of_le_of_lt ?_ (strong_margin hx)
  rw [G018Tail65.ap_eq]
  change |psiAP x d a - x/m| ≤ _
  rw [abs_le]
  have h₁ := mul_le_mul_of_nonneg_left hb.1 hy'.le
  have h₂ := mul_le_mul_of_nonneg_left hb.2 hy'.le
  dsimp only [G018Tail65.extra,δ,c,Y,m] at h₁ h₂ ⊢
  dsimp only at he'
  constructor <;> linarith only [h₁,h₂,he'.1,he'.2]


lemma sqrt_transfer {b x κ : ℝ} (hb : 2 ≤ Real.log b) (hb' : 0 < b) (hx : b ≤ x)
    (hk : 0 ≤ κ) (h : 1240*κ*Real.log b < Real.sqrt b) :
    κ*Real.sqrt x < x/(1240*Real.log x) := by
  have hp := hb'.trans_le hx
  have h0 : 0 < Real.log x := by linarith only [hb,Real.log_le_log hb' hx]
  have hy := Real.sqrt_pos.mpr hb'
  have hx' := Real.sqrt_pos.mpr hp
  let s := Real.sqrt x / Real.sqrt b
  have hs : 1 ≤ s := (one_le_div hy).mpr (Real.sqrt_le_sqrt hx)
  have hl : Real.log x ≤ Real.log b*s := by
    have ht := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    have hu : Real.log s = Real.log x/2-Real.log b/2 := by
      unfold s;rw [Real.log_div hx'.ne' hy.ne',Real.log_sqrt hp.le,Real.log_sqrt hb'.le]
    nlinarith only [ht,hu,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs)]
  have hmain : 1240*κ*Real.log x < Real.sqrt x := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans_lt ?_
    rw [← mul_assoc]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right h (show 0 < s by linarith))
    unfold s;field_simp
  rw [lt_div_iff₀ (by positivity : 0 < 1240*Real.log x)]
  linarith only [mul_lt_mul_of_pos_left hmain hx',Real.sq_sqrt hp.le]

lemma low_sqrt {x : ℝ} (hx : 1000000000 ≤ x) :
    (1.22:ℝ)*Real.sqrt x < x/(1240*Real.log x) := by
  have he : 2 ≤ Real.log 1000000000 ∧ Real.log 1000000000 ≤ 20.724 := by
    rw [show (1000000000:ℝ) = 10^9 by norm_num,Real.log_pow,Real.log_ten_eq]
    norm_num
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
      Real.log_five_gt_d9,Real.log_five_lt_d9]
  refine sqrt_transfer he.1 (by norm_num) hx (by norm_num) ?_
  have hl : 31622 ≤ Real.sqrt 1000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [he.2,hl]

lemma high_sqrt {x : ℝ} (hx : 1300000000 ≤ x) :
    (1.323:ℝ)*Real.sqrt x < x/(1240*Real.log x) := by
  have he : 2 ≤ Real.log 1300000000 ∧ Real.log 1300000000 ≤ 21.1 := by
    rw [show (1300000000:ℝ) = (13/10)*10^9 by norm_num,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_ten_eq]
    norm_num
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13/10)
    have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 13/10)
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
      Real.log_five_gt_d9,Real.log_five_lt_d9]
  refine sqrt_transfer he.1 (by norm_num) hx (by norm_num) ?_
  have hl : 36000 ≤ Real.sqrt 1300000000 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [he.2,hl]

def Strong : Prop :=
  ∀ (q a : ℕ) (x : ℝ), 3 ≤ q → q ≤ 10000 → a.Coprime q → 1000000000 ≤ x →
    |mass q a ⌊x⌋₊ - x/q.totient| < x/(1240*Real.log x)

structure FiniteInputs : Prop where
  early : ∀ (q a : ℕ) (x : ℝ), 3 ≤ q → q ≤ 105 → a.Coprime q →
    1000000000 ≤ x → x ≤ 1300000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ 1.22*Real.sqrt x
  small : ∀ (q a : ℕ) (x : ℝ), 3 ≤ q → q ≤ 105 → a.Coprime q →
    1300000000 ≤ x → x ≤ 1700000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ 1.323*Real.sqrt x
  large : ∀ (q a : ℕ) (x : ℝ), 106 ≤ q → q ≤ 10000 → a.Coprime q →
    1000000000 ≤ x → x ≤ 1700000000000 →
    |mass q a ⌊x⌋₊ - x/q.totient| ≤ 0.677*(x/(840*Real.log x))

theorem joined (h : Nonvanishing) (v : FiniteInputs) : Strong := by
  intro q a x hq hu ha hx
  by_cases hT : 1700000000000 ≤ x
  · exact broader_tail h q a x hq hu ha hT
  by_cases hl : q ≤ 105
  · by_cases hx' : x ≤ 1300000000
    · exact (v.early q a x hq hl ha hx hx').trans_lt (low_sqrt hx)
    · exact (v.small q a x hq hl ha (by linarith) (by linarith)).trans_lt (high_sqrt (by linarith))
  refine (v.large q a x (by omega) hu ha hx (by linarith)).trans_lt ?_
  have hp : 0 < Real.log x := Real.log_pos (by linarith)
  field_simp
  linarith

theorem implies_both (s : Strong) : ShortTarget ∧ Whole := by
  constructor
  · intro q a x hq hu ha hx
    have hp : 0 < Real.log x := Real.log_pos (by linarith)
    refine (s q a x hq (by omega) ha (by linarith)).le.trans ?_
    field_simp
    linarith
  · intro q a x hq hu ha hx
    have hp : 0 < Real.log x := Real.log_pos (by linarith)
    refine (s q a x hq hu ha (by linarith)).trans_le ?_
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)

end
end G018Strong
#print axioms G018Strong.broader_tail
#print axioms G018Strong.joined
#print axioms G018Strong.implies_both
