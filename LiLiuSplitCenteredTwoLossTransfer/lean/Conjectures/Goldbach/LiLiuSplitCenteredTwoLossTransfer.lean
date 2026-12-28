import Mathlib
import Conjectures.Goldbach.LiLiuSplitPairExactTwistBudget

open Filter

-- A fixed choice ε = 1/128 absorbs each one-sided error into N/1000.
private lemma centered_loss (Z : ℕ → ℝ) (hz : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 4 ≤ N → Even N → -C * (N : ℝ) ^ (63/64 + ε) ≤ Z N) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 4 ≤ n → Even n → -(n:ℝ) / 1000 ≤ Z n := by
  obtain ⟨C,_,hC⟩ := hz (1/128) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/128:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/128)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (1000*C)))
  refine ⟨M, fun n hn h4 ev => le_trans ?_ (hC n h4 ev)⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := mul_le_mul_of_nonneg_right (hM n hn)
    (Real.rpow_nonneg hn0.le ((63:ℝ)/64+1/128))
  rw [← Real.rpow_add hn0, show (1/128:ℝ)+(63/64+1/128) = 1 by norm_num,
    Real.rpow_one] at h
  linarith

private lemma centered_arith {n S a b c d z : ℝ} (hn : 0 < n) (hs : 1 ≤ S)
    (ha : 51/100 * S ≤ a/n) (hc : -n/1000 ≤ c) (hd : -n/1000 ≤ d)
    (hz : z ≤ 1) (hb : 6*b = a + 2*c + (d-z/227*a)) :
    S/12 ≤ b/n := by
  rw [le_div_iff₀ hn] at ha ⊢
  have hSn := mul_le_mul_of_nonneg_right hs hn.le
  have hx : 0 ≤ a := by linarith
  have hza := mul_le_mul_of_nonneg_right hz hx
  linarith

theorem Conjectures.Goldbach.LiLiuSplitCenteredTwoLossTransfer : (by
  classical
  exact
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    let f : ℝ → ℝ := fun u => rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)
    let P := fun N : ℕ => (Finset.Ico 1 N).filter (fun p =>
      p.Prime ∧ Nat.Coprime p N ∧ p ≠ 229)
    let w := fun (N p : ℕ) => f ((p : ℝ) / N)^2 * theta p * theta (N-p)
    let splitMass : ℕ → ℝ := fun N =>
      (∑ p ∈ (Finset.Ico 1 N).filter (fun p =>
        Nat.Coprime p N ∧ p ≠ 229 ∧ rootCount p = 3),
        f ((p : ℝ) / N) ^ 2 * theta p * theta (N - p)) / N
    let chi := fun p : ℕ => (jacobiSym (p : ℤ) 229 : ℝ)
    let cubic := fun N : ℕ => ∑ p ∈ P N, ((rootCount p : ℝ)-1)*w N p
    let disc := fun N : ℕ => ∑ p ∈ P N, (chi p + chi N / 227)*w N p
    let lower := fun Z : ℕ → ℝ => ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 4 ≤ N → Even N → -C * (N : ℝ) ^ (63/64 + ε) ≤ Z N
    lower cubic → lower disc → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      1 ≤ sigma N → (51/100 : ℝ)*sigma N ≤ (∑ p ∈ P N, w N p)/(N : ℝ) →
        sigma N / 12 ≤ splitMass N) := by
  classical
  intro twin sigma rho theta mass rootCount f P w splitMass chi cubic disc lower hC hD
  obtain ⟨M,u⟩ := centered_loss cubic hC
  obtain ⟨L,v⟩ := centered_loss disc hD
  refine ⟨4+M+L, by omega, ?_⟩
  intro N hN ev hs ha
  have h4 : 4 ≤ N := by omega
  have hz : chi N ≤ 1 := by
    dsimp [chi]
    rcases jacobiSym.trichotomy (N : ℤ) 229 with e|e|e <;> rw [e] <;> norm_num
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let G := (P N).filter fun p => rootCount p = 3
  have he : 6 * (∑ p ∈ G, w N p) = (∑ p ∈ P N, w N p) + 2 * cubic N +
      ∑ p ∈ P N, chi p * w N p :=
    Conjectures.Goldbach.LiLiuSplitPairExactTwistBudget N f
  have hd : disc N = (∑ p ∈ P N, chi p * w N p) + chi N / 227 * ∑ p ∈ P N, w N p := by
    simp only [disc, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hb : 6 * (∑ p ∈ G, w N p) = (∑ p ∈ P N, w N p) + 2 * cubic N +
      (disc N - chi N/227 * ∑ p ∈ P N, w N p) := by rw [hd,add_sub_cancel_right,he]
  refine (centered_arith hN0 hs ha (u N (by omega) h4 ev) (v N (by omega) h4 ev)
    hz hb).trans ?_
  -- Extra nonprime indices in the original sum have weight zero.
  apply le_of_eq
  change (∑ p ∈ G, w N p) / (N : ℝ) =
    (∑ p ∈ (Finset.Ico 1 N).filter (fun p =>
      Nat.Coprime p N ∧ p ≠ 229 ∧ rootCount p = 3), w N p) / (N:ℝ)
  congr 1
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    obtain ⟨hp',hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,_,hco,he'⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_filter.mpr ⟨hi,hco,he',hr⟩
  · intro p hp hnot
    obtain ⟨hi,hco,he',hr⟩ := Finset.mem_filter.mp hp
    have hn : ¬ p.Prime := fun h => hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hi,h,hco,he'⟩, hr⟩)
    simp [w, theta, hn]
