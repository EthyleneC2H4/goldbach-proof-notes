import Conjectures.Goldbach.BmorPsiPerQSmall.HighBand

/-! Separate checks of the actual odd moduli and the real upper ranges.
The first theorem uses no external arithmetic-progression estimates.
OpenAI GPT-6 and Codex. -/
namespace G018High
open G018AP G018Concat

theorem odd_strict (q a : ℕ) (x : ℝ)
    (hl : 53 ≤ q) (hu : q ≤ 105) (ho : Odd q) (ha : a.Coprime q)
    (hx : 100000000001 ≤ x) (hx' : x < 1000000000000) :
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x := by
  have hpos : 0 ≤ x := by linarith
  have hn : 100000000000 < ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hm : ⌊x⌋₊ < 1000000000000 :=
    (Nat.floor_lt hpos).mpr (by norm_num; exact hx')
  have h : a % q < q := Nat.mod_lt _ (by omega)
  have h' : (a % q).Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.mod_modEq a q).gcd_eq.trans ha.gcd_eq_one)
  have he := upper_band q (a % q) ⌊x⌋₊ hl hu ho h h' hn hm
  rw [via_eq,G018AP.representative] at he
  apply lt_of_le_of_lt (floor_loss q _ x (by omega) hpos)
  exact (add_le_add he le_rfl).trans_lt
    (dense_budget hx'.le hn (Nat.floor_le hpos) (Nat.lt_floor_add_one _))

theorem all_from_ten (hg : G018Tail65.Nonvanishing)
    (h0 : Ten) (hp : OddPrime) (hc : OddComposite) (h4 : Four)
    (q a : ℕ) (x : ℝ) (hl : 3 ≤ q) (hu : q ≤ 105) (ha : a.Coprime q)
    (hx : 10000000000 ≤ x) :
    |mass q a ⌊x⌋₊ - x/q.totient| < 9600/10^7*x/Real.log x := by
  by_cases h2 : 1000000000000 ≤ x
  · exact G018Tail65.from_trillion hg q a x hl hu ha h2
  have hn : 10000000000 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hpos : 0 ≤ x := by linarith
  have hm : ⌊x⌋₊ < 1000000000000 := (Nat.floor_lt hpos).mpr (by norm_num;linarith)
  apply lt_of_le_of_lt (floor_loss q _ x (by omega) hpos)
  rcases secondary h0 hp hc h4 upper_band hl hu ha hn hm with h|⟨e,h⟩
  · exact (add_le_add h le_rfl).trans_lt (sqrt_budget hx hn (Nat.floor_le hpos))
  · exact (add_le_add h le_rfl).trans_lt (dense_budget (le_of_not_ge h2) e
      (Nat.floor_le hpos) (Nat.lt_floor_add_one _))

end G018High
#print axioms G018Concat.upper_band
#print axioms G018High.odd_strict
#print axioms G018High.all_from_ten
