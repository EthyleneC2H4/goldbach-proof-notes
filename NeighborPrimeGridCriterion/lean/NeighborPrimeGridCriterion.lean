import Mathlib

/- Among the six pairs, the two opposite corners give the tight
   inequalities. For the three filtered points the complementary
   integer is always q, so the largest sum gives the only sieve bound
   needed. The proof includes h = 0.
   Original proof for the Goldbach desk with OpenAI GPT-6 via Codex. -/
theorem Conjectures.Goldbach.NeighborPrimeGridCriterion : (by
  classical
  exact ∀ (n p q h : ℕ), p+q = n → h ≤ p → 2*h ≤ q →
    let pair := fun N x y : ℕ => x.Prime ∧ y.Prime ∧ x+y=N ∧ N < 3*x ∧ 3*x < 2*N
    let keep := fun N : ℕ => (Finset.range N).filter fun x =>
      x.Prime ∧ N < 3*x ∧ 3*x < 2*N ∧ 1 < N-x ∧ N < (N-x).minFac^5
    ((pair (n-3*h) (p-h) (q-2*h) ∧ pair (n-2*h) p (q-2*h) ∧
      pair (n-h) (p+h) (q-2*h) ∧ pair (n+h) (p-h) (q+2*h) ∧
      pair (n+2*h) p (q+2*h) ∧ pair (n+3*h) (p+h) (q+2*h)) ∧
      (p ∈ keep n ∧ p-h ∈ keep (n-h) ∧ p+h ∈ keep (n+h))) ↔
      ((p-h).Prime ∧ p.Prime ∧ (p+h).Prime ∧ (q-2*h).Prime ∧ (q+2*h).Prime ∧
      q+4*h < 2*p ∧ p+5*h < 2*q) ∧ n+h < q.minFac^5) := by
  intro n p q h hsum hp hq
  have e₀ : n - p = q := by omega
  have e₁ : n - h - (p - h) = q := by omega
  have e₂ : n + h - (p + h) = q := by omega
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_range, e₀, e₁, e₂]
  constructor
  · rintro ⟨⟨a,b,c,d,_,_⟩,_,_,g⟩
    exact ⟨⟨a.1,b.1,c.1,a.2.1,d.2.1,by have := d.2.2.2.1; omega,
      by have := c.2.2.2.2; omega⟩,g.2.2.2.2.2⟩
  · rintro ⟨⟨hm,hm₀,hm₁,hl,hu,hleft,hright⟩,hbound⟩
    have hprime := hl.one_lt
    repeat' first | exact hm | exact hm₀ | exact hm₁ | exact hl | exact hu | apply And.intro | omega
