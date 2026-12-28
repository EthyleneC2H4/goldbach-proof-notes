import Mathlib
import Conjectures.LonelyRunner.WeightedRatioForestSafeShift

-- Specialize the weighted forest to ratios two to one, using the
-- symmetric seed grid in the task brief. Developed with OpenAI Codex.
namespace DriftSeed
noncomputable section
open Finset

def dist (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

lemma near {t u : ℝ} (k : ℤ) (ht : 0 < t) (hu : t < 1)
    (h : u = k+t ∨ u = k-t) : dist u ≤ t := by
  have hf := Int.fract_eq_self.mpr ⟨ht.le,hu⟩
  unfold dist
  rcases h with rfl|rfl
  · rw [add_comm,Int.fract_add_intCast,hf]
    exact min_le_left _ _
  · rw [sub_eq_add_neg,add_comm,Int.fract_add_intCast,Int.fract_neg (by rw [hf]; exact ht.ne'),hf]
    exact (min_le_right ..).trans (by linarith)

lemma budget {N p m c e : ℕ} (hn : 20 ≤ N) (hp : N^2 < p)
    (hc : c = 2*N/5) (hm : m = N-1-c) (he : m ≤ c+e) :
    m * (2*p/N+1) < p + e * (2*p/(N*2)) := by
  let r := m-c
  have h₁ : r ≤ e := by unfold r; omega
  have h₂ : m+r ≤ N := by unfold r;omega
  have h₃ : 2*m+1 ≤ N+r := by unfold r;omega
  rw [mul_comm N 2,Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  refine lt_of_lt_of_le ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right (p/N) h₁) p)
  refine lt_of_mul_lt_mul_right (a := N) ?_ (Nat.zero_le _)
  have h₄ := Nat.mul_le_mul_left m (Nat.div_mul_le_self (2*p) N)
  have h₅ := Nat.mul_le_mul_right p h₃
  have h₆ := Nat.mul_le_mul_right N h₂
  have h₇ := Nat.mul_le_mul_left r (show p ≤ p/N*N+N by
    have := Nat.mod_lt p (show 0 < N by omega)
    have := Nat.div_add_mod p N
    rw [mul_comm N] at this
    omega)
  linarith only [hp,h₄,h₅,h₆,h₇]

lemma grid (n d : ℝ) (hn : 20 ≤ n) (hd : 6*n ≤ d) :
    ∃ s : ℝ, 1/n < s ∧ s ≤ 7/(6*n) ∧ s < 1 ∧
    dist (d*s) ≤ 1/n ∧ dist ((d+1)*s) ≤ 1/n ∧
    dist (-d*s) ≤ 1/n ∧ dist (-(d+1)*s) ≤ 1/n := by
  have hp : 0 < n := by linarith
  have hq : 0 < 2*d+1 := by linarith
  let t := (2*d+1)/(2*n)
  let k := ⌊t⌋ + 1
  let s := 2*(k:ℝ)/(2*d+1)
  have hk : t < (k:ℝ) := by simp [k]
  have hl : (k:ℝ) ≤ t+1 := by unfold k;push_cast; linarith [Int.floor_le t]
  unfold t at hk hl
  rw [div_lt_iff₀ (by positivity)] at hk
  have hh := (le_div_iff₀ (by positivity : 0 < 2*n)).mp
    (show (k:ℝ)-1 ≤ (2*d+1)/(2*n) by linarith only [hl])
  have h1 : 1/n < s := by unfold s; rw [div_lt_div_iff₀ hp hq];linarith
  have h2 : s ≤ 7/(6*n) := by unfold s;rw [div_le_div_iff₀ hq (by positivity)];linarith
  have h3 : s < 1 := h2.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have h4 : 0 < s/2 := by linarith [show 0 < 1/n by positivity]
  have h5 : s/2 < 1 := by linarith
  have h6 : s/2 ≤ 1/n := by rw [div_le_div_iff₀ (by norm_num) hp];rw [le_div_iff₀ (by positivity)] at h2;linarith
  have he : s * (2*d+1) = 2*k := div_mul_cancel₀ _ hq.ne'
  refine ⟨s,h1,h2,h3,(near k h4 h5 (Or.inr ?_)).trans h6,
    (near k h4 h5 (Or.inl ?_)).trans h6,(near (-k) h4 h5 (Or.inl ?_)).trans h6,
    (near (-k) h4 h5 (Or.inr ?_)).trans h6⟩ <;> push_cast <;> linarith

end
end DriftSeed
open DriftSeed

theorem Conjectures.LonelyRunner.ConsecutiveDriftsAdmitASafeSeed : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    let c := 2 * N / 5
    let m := N - 1 - c
    ∀ (D : ℕ) (u : Fin c → ℕ) (v : Fin m → ℕ), 6 * N ≤ D →
    (∀ i, 0 < u i ∧ 5 * u i ≤ 4 * N) → (∀ i, ¬ p ∣ v i) →
    (∃ E : Finset (Fin m), m ≤ c + E.card ∧
      ∀ i ∈ E, ∃ j : Fin m, j < i ∧
        (v i = 2 * v j + p * D ∨ v i = 2 * v j + p * (D + 1))) →
    ∃ s : ℝ, 1 / (N : ℝ) < s ∧ s ≤ 7 / (6 * (N : ℝ)) ∧
      ρ ((D : ℝ) * s) ≤ 1 / (N : ℝ) ∧ ρ (((D : ℝ) + 1) * s) ≤ 1 / (N : ℝ) ∧
      ∃ x : Fin p, let t := ((x.val : ℝ) + s) / p
                   0 < t ∧ (∀ i, 1 / (N : ℝ) < ρ ((p : ℝ) * u i * t)) ∧
                   ∀ i, 1 / (N : ℝ) < ρ ((v i : ℝ) * t)) := by
  intro ρ N p hn hp hpn c m D u v hD hu hv hE
  obtain ⟨E,he,hedges⟩ := hE
  have hN : (20:ℝ) ≤ N := by exact_mod_cast hn
  have hN0 : (0:ℝ) < N := by linarith
  have hp2 : 2 < p := by nlinarith
  obtain ⟨s,h1,h2,h3,h4,h5,h6,h7⟩ := grid N D hN (by exact_mod_cast hD)
  have hs : 0 < s := lt_trans (by positivity) h1
  have hcore (i : Fin c) : 1/(N:ℝ) < ρ ((u i:ℝ)*s) := by
    have hl : (1:ℝ) ≤ u i := by exact_mod_cast (hu i).1
    have hu' : (5:ℝ)*(u i:ℝ) ≤ 4*N := by exact_mod_cast (hu i).2
    have hb : (u i:ℝ)*s ≤ 14/15 := by
      have ht := (le_div_iff₀ (by positivity)).mp h2
      nlinarith only [ht,mul_le_mul_of_nonneg_right hu' hs.le]
    have ha := h1.trans_le (le_mul_of_one_le_left hs.le hl)
    have hε : 1/(N:ℝ) ≤ 1/20 := (div_le_div_iff₀ hN0 (by norm_num)).mpr (by linarith)
    unfold ρ
    rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩]
    exact lt_min ha (by linarith)
  refine ⟨s,h1,h2,h4,h5,?_⟩
  refine Conjectures.LonelyRunner.WeightedRatioForestSafeShift N p hn hp hpn s u v hs h3 hcore hv E (fun _ => 2) (fun _ => 1) ?_ ?_
  · intro i hi
    obtain ⟨j,hj,hv'⟩ := hedges i hi
    refine ⟨j,hj,by decide,by decide,hp2,by decide,?_⟩
    rcases hv' with h|h
    · refine ⟨1,-(D:ℤ),Or.inl rfl,?_,?_⟩
      · rw [h]; push_cast;ring
      · simpa [ρ,DriftSeed.dist,show (2:ℝ) - 1 = 1 by norm_num] using h6
    · refine ⟨1,-((D:ℤ)+1),Or.inl rfl,?_,?_⟩
      · rw [h]; push_cast;ring
      · simpa [ρ,DriftSeed.dist,show (2:ℝ) - 1 = 1 by norm_num] using h7
  · rw [Finset.sum_const,smul_eq_mul]
    exact budget hn hpn rfl rfl he
