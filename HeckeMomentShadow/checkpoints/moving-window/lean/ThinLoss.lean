import ThinMatch

/-!
Quantitative dyadic bound for all separated node systems, including
systems with repeated nodes. No estimates for primes are required.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}


def lost (x : ℕ → ℝ) (X r : ℕ) :=
  (Icc X (2*X)).filter (fun n => ¬exactMoments x n r)

def cost (J u v r : ℕ) :=
  60*(J*u)*(60*(u*r)+60*(v*r)) + 60*(u*r)*(60*(J*u)+60*(J*v)) +
    (60*(J*u)+60*(J*v))

lemma loss_raw (hr : 0 < r) (hs : mesh x c W (sites X))
    (hu : 1080*r ≤ u) (hv : 32*(60*(u*r)+1) ≤ v) :
    (lost x X r).card ≤ cost (r+W*r*r) u v r := by
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  obtain ⟨H,hh,hb⟩ := families hs r hu'
  obtain ⟨K,hk,hc⟩ := families hs r hv'
  let G := fun i => H i ∪ K i
  let Bad := hazards H G X
  have hf : lost x X r ⊆ Bad := by
    intro n hn
    obtain ⟨hg,hn'⟩ := mem_filter.mp hn
    obtain ⟨hx,hy⟩ := mem_Icc.mp hg
    obtain ⟨i,hi,rfl⟩ : ∃ i ≤ X, n = X+i := ⟨n-X,by omega,by omega⟩
    by_contra he
    apply hn'
    apply matched.exact
    apply match_two (H:=H i) (K:=K i) _ (hh i hi).1 (hk i hi).1 hu'
    · simp [Vec]
      omega
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hh i hi).2 1)).trans hv
    · intro p hp
      refine ⟨fun hz => he (mem_union_right _ (mem_image.mpr ⟨p,
        seen_iff.mpr ⟨i,hi,hp⟩,hz⟩)),?_⟩
      exact fun q hq hz => he (mem_union_left _
        (seen_iff.mpr ⟨i,hi,pairs_iff.mpr ⟨q,hq,p,hp,hz⟩⟩))
    intro p hp
    have := central_le hp
    omega
  have hu₀ (i) (hi : i ≤ X) := (hh i hi).2
  have hv₀ (i) (hi : i ≤ X) : (G i).card ≤ 60*(u*r)+60*(v*r) :=
    (card_union_le ..).trans (Nat.add_le_add (hh i hi).2 (hk i hi).2)
  have hf' := (flux_union H K X).trans (Nat.add_le_add hb hc)
  exact (card_le_card hf).trans ((hazards_bound hu₀ hv₀).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ hf')) hf'))

lemma cost_bound (r W : ℕ) (hr : 0 < r) :
    cost (r + W*r*r) (1080*r) (2100000*r^2) r ≤ 17000000000000 * (1+W) * r^6 := by
  have hr' : r ≤ r^2 := by nlinarith
  have h₀ : r+W*r*r ≤ (1+W)*r^2 := by
    rw [add_mul,one_mul,pow_two,← mul_assoc]
    rw [pow_two] at hr'
    exact Nat.add_le_add_right hr' _
  have h₁ : 60*(1080*r*r)+60*(2100000*r^2*r) ≤ 126064800*r^3 := by
    calc
      _ ≤ 60*(1080*r^2*r)+60*(2100000*r^2*r) := by gcongr
      _ = _ := by ring
  have h₂ : 60*((r+W*r*r)*(1080*r))+60*((r+W*r*r)*(2100000*r^2)) ≤ 126064800*(1+W)*r^4 := by
    calc
      _ ≤ 60*(((1+W)*r^2)*(1080*r^2))+60*(((1+W)*r^2)*(2100000*r^2)) := by
        gcongr
      _ = _ := by ring
  have h₃ : r^4 ≤ r^6 := Nat.pow_le_pow_right hr (by decide)
  unfold cost
  calc
    _ ≤ 60*(((1+W)*r^2)*(1080*r))*(126064800*r^3) +
        60*(1080*r*r)*(126064800*(1+W)*r^4) + 126064800*(1+W)*r^6 := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ?_ h₁)
        (Nat.mul_le_mul_left _ h₂)) (h₂.trans (Nat.mul_le_mul_left _ h₃))
      gcongr
    _ = 16338124144800*(1+W)*r^6 := by ring
    _ ≤ _ := by gcongr;norm_num

theorem loss (hr : 0 < r) (hs : mesh x c W (sites X)) :
    (lost x X r).card ≤ 17000000000000*(1+W)*r^6 := by
  have hr' : 1 ≤ r^2 := by nlinarith
  have hv : 32*(60*(1080*r*r)+1) ≤ 2100000*r^2 := by nlinarith
  exact (loss_raw hr hs le_rfl hv).trans (cost_bound _ _ hr)

#print axioms G018Thin.loss_raw
#print axioms G018Thin.cost_bound
#print axioms G018Thin.loss

end
end G018Thin
