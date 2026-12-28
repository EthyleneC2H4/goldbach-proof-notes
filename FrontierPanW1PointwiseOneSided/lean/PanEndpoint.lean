import FrontierPanPositiveSignedTails
import FrontierPanPrimePowerCorrectionOneLog
import Conjectures.Goldbach.GrhProgressionError

/-!
A conditional reduction of the actual Pan W1 question to its half-cut
endpoint. We explicitly assume Dirichlet GRH, use the published estimate
GrhProgressionError, and keep a separate bound for non-reduced classes.
The idea of using a log-cubed progression estimate is also in the
Goldbach Frontier authors' SingleNPanGRH.lean (Apache 2.0), in the
verified module FrontierPanSingleTargetBound.Goldbach.SingleNPanGRH.
This file asserts an equivalence and a necessary quantitative lower
bound. It does not assert that either side of the equivalence is true.
OpenAI GPT-6 with Codex.
-/

namespace G018Pan
open Goldbach.SingleN Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {d j k m n p t N K D : ℕ} {x δ α ε : ℝ}

def MajorControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
    |rN N - (refMain (cut δ N) N - panT (cut δ N) N)| ≤ C * (N:ℝ)^(1-δ)*Real.log N^3

def AtHalf : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → Real.sqrt N * Real.log N^4 ≤ rN N

lemma half_cut (N : ℕ) : cut (1/2) N = N := by norm_num [cut]
lemma half_target (N : ℕ) : target N (1/2) = Real.sqrt N * Real.log N ^ 4 := by
  rw [target,show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow]

lemma half_pair (N : ℕ) : refMain N N - panT N N = rN N := by
  have he (d : ℕ) (hd : d ∈ Icc 1 (N-1)) : endpt N N d = 0 := by
    have hm := (mem_Icc.mp hd).1
    unfold endpt
    have ht := Nat.mul_le_mul_right (N+1) hm
    omega
  have hf : refMain N N = 0 := by
    unfold refMain
    rw [sum_eq_zero fun d hd => ?_,neg_zero]
    simp [expected,he d hd]
  have hg : panS N N = 0 := by
    rw [panS_eq_progression]
    change -(∑ d ∈ Icc 1 (N-1), cost d * ap N N d) = 0
    rw [sum_eq_zero fun d hd => ?_,neg_zero]
    simp [ap,he d hd]
  rw [rN_eq_panS_sub_panT N N,hf,hg]

lemma fixed_half (N : ℕ) : good N (1/2) ↔ Real.sqrt N * Real.log N^4 ≤ rN N := by
  rw [good,half_cut,half_target,← half_pair]
  constructor <;> intro h <;> linarith

lemma power_grows {a H : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, H ≤ (n:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop H)

lemma log_grows (H : ℝ) : ∀ᶠ n : ℕ in atTop, H ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop H)

theorem half_iff (hA : MajorControl) : W ↔ AtHalf := by
  rw [positive]
  constructor
  · rintro ⟨δ,_,hu,h⟩
    obtain ⟨C,hC,hm⟩ := hA
    rcases hu.lt_or_eq with hu|rfl
    · filter_upwards [h,eventually_ge_atTop 2,log_grows (2*C),
        power_grows (H:=2) (sub_pos.mpr hu)] with N hN h₂ hL hp he
      have h0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
      have l0 : 0 < Real.log N := by linarith
      have hv := (abs_le.mp (hm δ N h₂)).1
      have hw := hN he
      unfold good target at hw
      have h₁ : C*(N:ℝ)^(1-δ)*Real.log N^3 ≤
          ((N:ℝ)^(1-δ)*Real.log N^4)/2 := by
        linarith only [mul_le_mul_of_nonneg_right hL
          (by positivity : 0 ≤ (N:ℝ)^(1-δ)*Real.log N^3)]
      have h₃ : 2*Real.sqrt N ≤ (N:ℝ)^(1-δ) := by
        rw [Real.sqrt_eq_rpow]
        have hz := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (N:ℝ)^(1/2:ℝ))
        rwa [← Real.rpow_add h0,show (1:ℝ)/2-δ+1/2=1-δ by ring] at hz
      linarith only [hw,hv,h₁,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ Real.log N^4)]
    · filter_upwards [h] with N hN hEven
      exact (fixed_half N).mp (hN hEven)
  · intro h
    refine ⟨1/2,by norm_num,le_rfl,?_⟩
    filter_upwards [h] with N hN hEven
    exact (fixed_half N).mpr (hN hEven)

def APBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

lemma weak_nonunit {S : Finset ℕ} (hd : 1 ≤ d) (hu : d ≤ N)
    (hc : S ⊆ range (N+1)) (hbad : ∀ i ∈ S, i.Prime → i ∣ d) :
    ∑ i ∈ S, vonMangoldt i ≤ 2*Real.sqrt N + Real.log N := by
  have hn : ∀ i, 0 ≤ G018Sharp.defect i :=
    fun i => sub_nonneg.mpr (G018Sharp.wt_mem i).2
  have he : ∑ i ∈ S, G018Sharp.defect i ≤ 2*Real.sqrt N := by
    refine (sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => hn i)).trans ?_
    rw [G018Sharp.defect_sum]
    exact (G018Sharp.psi_sub_theta (by positivity)).trans (mul_le_mul_of_nonneg_right
      (by linarith only [G018Sharp.best_ub]) (Real.sqrt_nonneg _))
  have hq : ∑ i ∈ S, G018Sharp.wt i ≤ Real.log N := by
    have ht : S.filter Nat.Prime ⊆ d.divisors := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
      exact Nat.mem_divisors.mpr ⟨hbad i hi₁ hi₂,by omega⟩
    have he' : ∑ i ∈ S, G018Sharp.wt i = ∑ i ∈ S.filter Nat.Prime, vonMangoldt i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hp : i.Prime
      · rw [G018Sharp.wt,ite_eq_left hp,ite_eq_left hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [G018Sharp.wt,hp]
    rw [he']
    refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    rw [ArithmeticFunction.vonMangoldt_sum]
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)
  unfold G018Sharp.defect at he
  rw [sum_sub_distrib] at he
  linarith only [he,hq]

lemma logarithm (hN : 2 ≤ N) : 1/2 ≤ Real.log N := by
  linarith only [Real.log_two_gt_d9,Real.log_le_log
    (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hN : (2:ℝ) ≤ N)]

lemma low_cost (hN : 2 ≤ N) : 2*Real.sqrt N+Real.log N ≤ 12*Real.sqrt N*Real.log N^2 := by
  have h1 := logarithm hN
  have h2 : (1:ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤N by omega))
  have hl := Real.log_natCast_nonneg N
  have ht : 1/4 ≤ Real.log N ^ 2 := by nlinarith
  have hv : Real.log N ≤ 2*Real.log N^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right h2 hl
  have ha := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg N)
  have hb := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg N)
  linarith only [ha,hb,hs,mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (sq_nonneg (Real.log N))]

lemma localAP (hA : APBound) : ∃ C : ℝ, 0 < C ∧ ∀ N d y : ℕ,
    2 ≤ N → 1 ≤ d → d ≤ N → y ≤ N →
    |(∑ n ∈ (Icc 1 y).filter (fun n => n ≡ N [MOD d]),vonMangoldt n)
      - (if N.Coprime d then (y:ℝ)/d.totient else 0)| ≤ C*Real.sqrt N*Real.log N^2 := by
  obtain ⟨C,hC,hest⟩ := hA
  refine ⟨9*C+12,by positivity,?_⟩
  intro N d y hN hd hu hy
  have hL := logarithm hN
  have hS := Real.sqrt_nonneg (N:ℝ)
  have hu' : (1:ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤N by omega))
  have hprice : 2*Real.sqrt N+Real.log N ≤ (9*C+12)*Real.sqrt N*Real.log N^2 :=
    (low_cost hN).trans (by gcongr;linarith)
  by_cases hb : N.Coprime d
  · rw [ite_eq_left hb]
    by_cases h : 2 ≤ y
    · have hs := hest d N y hd hb h
      have he : ((Icc 1 y).filter fun n => n ≡ N [MOD d]) ⊆
          (range (y+1)).filter fun n => n%d=N%d := by
        intro i hi
        exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hi).1).2;omega),
          (mem_filter.mp hi).2⟩
      have hsum : (∑ i ∈ (Icc 1 y).filter (fun n => n ≡ N [MOD d]), vonMangoldt i) =
          ∑ i ∈ (range (y+1)).filter (fun n => n%d=N%d), vonMangoldt i := by
        refine sum_subset he ?_
        intro i hi hne
        obtain ⟨hir,him⟩ := mem_filter.mp hi
        have hz : i=0 := by
          by_contra hn
          exact hne (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_of_lt_succ (mem_range.mp hir)⟩,him⟩)
        simp [hz]
      rw [hsum]
      have hu₀ : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
      have hy₀ : (2:ℝ) ≤ y := by exact_mod_cast h
      have hN₀ : (2:ℝ) ≤ N := by exact_mod_cast hN
      have hl : 0 ≤ Real.log (2*(d:ℝ)*y) := Real.log_nonneg (by nlinarith)
      have h1 : Real.log (2*(d:ℝ)*y) ≤ 3*Real.log N := by
        have ht : 2*(d:ℝ)*y ≤ (N:ℝ)^3 := by
          rw [show (N:ℝ)^3=(N:ℝ)*N*N by ring]
          gcongr
        simpa using Real.log_le_log (by positivity) ht
      refine hs.trans ?_
      calc
        _ ≤ C * Real.sqrt N * (3*Real.log N)^2 := by gcongr
        _ = 9*C*Real.sqrt N*Real.log N^2 := by ring
        _ ≤ _ := by gcongr;linarith
    · refine le_trans ?_ hprice
      have hm : y=0 ∨ y=1 := by omega
      have hφ : (1:ℝ) ≤ d.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hd)
      rcases hm with rfl|rfl
      · simp;linarith
      · simp only [Icc_self,sum_filter,sum_singleton,ArithmeticFunction.vonMangoldt_apply_one,
          ite_self,zero_sub,abs_neg,Nat.cast_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/d.totient)]
        exact (div_le_one_of_le₀ hφ (by positivity)).trans (by linarith)
  · rw [ite_eq_right hb,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    refine (weak_nonunit hd hu ?_ ?_).trans hprice
    · intro i hi
      exact mem_range.mpr (((mem_Icc.mp (mem_filter.mp hi).1).2.trans hy).trans_lt (by omega))
    · intro i hi hp
      by_contra h
      exact hb (Nat.coprime_iff_gcd_eq_one.mpr
        ((Nat.ModEq.gcd_eq (mem_filter.mp hi).2).symm.trans
          (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one))

lemma cut_scale (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (lev N (cut δ N):ℝ) * Real.sqrt N ≤ (N:ℝ)^(1-δ) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hk : (N:ℝ)^(1/2+δ) < (cut δ N:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (lev N (cut δ N):ℝ) ≤ (N:ℝ)^(1/2-δ) := by
    calc
      _ ≤ ((N-1:ℕ):ℝ) / ((cut δ N+1:ℕ):ℝ) := Nat.cast_div_le
      _ ≤ (N:ℝ) / ((cut δ N:ℝ)+1) := by
        rw [Nat.cast_add,Nat.cast_one]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ ≤ (N:ℝ) / (N:ℝ)^(1/2+δ) := div_le_div_of_nonneg_left hp.le (by positivity) hk.le
      _ = _ := by
        rw [show (1:ℝ)/2-δ = 1-(1/2+δ) by ring,Real.rpow_sub hp,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hp,show (1:ℝ)/2-δ+1/2=1-δ by ring]

theorem control_of_AP (h : APBound) : MajorControl := by
  obtain ⟨C,hC,hh⟩ := localAP h
  refine ⟨C,hC,?_⟩
  intro δ N hN
  let K := cut δ N
  let E (d : ℕ) := cost d * (ap N K d - if N.Coprime d then expected N K d else 0)
  have eq : refMain K N - panT K N - rN N = ∑ d ∈ Icc 1 (N-1), E d := by
    rw [rN_eq_panS_sub_panT K N,panS_eq_progression,refMain]
    change -(∑ d ∈ Icc 1 (N-1), if N.Coprime d then cost d * expected N K d else 0) -
      panT K N - (-(∑ d ∈ Icc 1 (N-1),cost d*ap N K d) - panT K N) = _
    rw [sub_sub_sub_cancel_right,neg_sub_neg,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold E
    split <;> ring
  have hz : ∑ d ∈ Icc 1 (lev N K), E d = ∑ d ∈ Icc 1 (N-1), E d := by
    refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) ?_
    intro d hd he
    have ht : lev N K < d := lt_of_not_ge fun hl => he (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hl⟩)
    simp [E,ap,expected,empty_ap ht]
  rw [abs_sub_comm,eq,← hz]
  have hl := Real.log_natCast_nonneg N
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 (lev N K), Real.log N * (C*Real.sqrt N*Real.log N^2) := by
      refine sum_le_sum fun d hd => ?_
      have hd' := mem_Icc.mp hd
      have hdN := hd'.2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      unfold E
      rw [abs_mul]
      exact mul_le_mul (cost_bound hdN) (hh N d (endpt N K d) hN hd'.1 hdN (Nat.sub_le _ _))
        (abs_nonneg _) hl
    _ = C*((lev N K:ℝ)*Real.sqrt N)*Real.log N^3 := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cut_scale δ N (by omega)) hC.le) (by positivity)

def pairs (N : ℕ) := (range (N+1)).filter fun p => Nat.Prime p ∧ Nat.Prime (N-p)

lemma weighted_pairs (N : ℕ) :
    rN N - G018Sharp.loss N ≤ ((pairs N).card:ℝ) * Real.log N ^ 2 := by
  have h : rN N = ∑ i ∈ range (N+1), vonMangoldt i * vonMangoldt (N-i) := by
    unfold rN
    apply sum_subset
    · intro i hi
      rw [mem_range];have hv := mem_Icc.mp hi;omega
    · intro i hi he
      rw [mem_range] at hi
      rw [mem_Icc] at he
      rcases (show i=0 ∨ i=N by omega) with rfl|rfl <;> simp
  rw [h,G018Sharp.loss,sub_sub_cancel]
  have hf : ∑ i ∈ range (N+1), G018Sharp.wt i * G018Sharp.wt (N-i) =
      ∑ i ∈ pairs N, G018Sharp.wt i * G018Sharp.wt (N-i) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hn
    have hne : ¬(Nat.Prime i ∧ Nat.Prime (N-i)) := fun he => hn (mem_filter.mpr ⟨hi,he⟩)
    unfold G018Sharp.wt
    split_ifs <;> simp_all only [not_true_eq_false,zero_mul,mul_zero,and_self]
  rw [hf]
  calc
    _ ≤ ∑ _i ∈ pairs N, Real.log N^2 := by
      refine sum_le_sum fun i hi => ?_
      have hv := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
      rw [sq]
      exact mul_le_mul ((G018Sharp.wt_mem _).2.trans (G018Sharp.pointwise_log hv))
        ((G018Sharp.wt_mem _).2.trans (G018Sharp.pointwise_log (Nat.sub_le _ _)))
        (G018Sharp.wt_mem _).1 (Real.log_natCast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem pair_rate (hA : MajorControl) (hw : W) :
    ∀ᶠ N : ℕ in atTop, Even N →
      Real.sqrt N*(Real.log N^2 - 2.8524/Real.log N) ≤ ((pairs N).card:ℝ) := by
  filter_upwards [(half_iff hA).mp hw,log_grows 1] with N hN hL he
  have hp : 0 < Real.log N := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log N ^ 2)
  refine le_trans ?_ (weighted_pairs N)
  have eq : Real.sqrt N*(Real.log N^2 - 2.8524/Real.log N)*Real.log N^2 =
      Real.sqrt N*Real.log N^4 - 2.8524*Real.sqrt N*Real.log N := by field_simp
  rw [eq]
  exact sub_le_sub (hN he) (G018Sharp.one_log N).2

def Line : Prop :=
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem pan_control (grh : Line) : MajorControl :=
  control_of_AP (Conjectures.Goldbach.GrhProgressionError grh)
end
end G018Pan

theorem G018Pan.W1_criterion (grh : G018Pan.Line) :
  (by
  classical
  exact
    ∃ δ : ℝ, δ ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
        let M : ℝ :=
          -(∑ d ∈ Finset.Icc 1 (N - 1),
            if Nat.Coprime N d then
              (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
                (((N - d * (K + 1) : ℕ) : ℝ) / (Nat.totient d : ℝ))
            else 0)
        let T : ℝ :=
          ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
            (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) *
              ArithmeticFunction.vonMangoldt (N - k * j)
        T ≤ M - (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ 4) ↔
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    Real.sqrt N * (Real.log N)^4 ≤
      ∑ m ∈ Finset.Icc 1 (N-1), ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (N-m) := by
  change G018Pan.W ↔ _
  rw [G018Pan.half_iff (G018Pan.pan_control grh)]
  exact Filter.eventually_atTop

theorem G018Pan.necessary_rate (grh : G018Pan.Line) (hw : G018Pan.W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      Real.sqrt N*(Real.log N^2 - 2.8524/Real.log N) ≤
      (((Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (N-p))).card:ℝ) :=
  Filter.eventually_atTop.mp (G018Pan.pair_rate (G018Pan.pan_control grh) hw)

#print axioms G018Pan.weak_nonunit
#print axioms G018Pan.localAP
#print axioms G018Pan.control_of_AP
#print axioms G018Pan.half_iff
#print axioms G018Pan.fixed_half
#print axioms G018Pan.W1_criterion
#print axioms G018Pan.necessary_rate
