import FineStatic
import Flexible

namespace G018Fine
open G018AP G018Tail Conjectures.Goldbach.GmUnsmoothPsiApAux

-- Take width d rather than the earlier cap at 32. This gives uniform
-- control of the sum of the two logarithms in the spectral remainder.
theorem applied (hgrh : HalfPlane) : Tail := by
  intro d a x hl hu ha hx
  have hy := (log_control hx).2.1
  have hd : (d:ℝ) < Real.sqrt x :=
    lt_of_le_of_lt (show (d:ℝ) ≤ 10000 by exact_mod_cast hu) (by linarith)
  have hw : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hbig : 340000 ≤ x := by unfold threshold at hx;linarith
  have hδ : (d:ℝ)/Real.sqrt x ≤ 1/18 := (delta_bound hu hx).trans (by norm_num)
  have hz : 1 ≤ qmaxNat d ∧ qmaxNat d ≤ d := by
    unfold qmaxNat
    split <;> omega
  rw [ap_eq]
  apply normalized_bound hl hu hz.1 hz.2 hx
  exact flex_part2_norm_error_bound hgrh hl ha hbig hd hw hδ

theorem blanket_tail (hgrh : HalfPlane)
    (d a : ℕ) (x : ℝ) (hl : 3 ≤ d) (hu : d ≤ 10^4) (ha : a.Coprime d)
    (hx : 17*10^11 ≤ x) :
    |mass d a ⌊x⌋₊ - x/d.totient| < x/(840*Real.log x) :=
  lt_of_le_of_lt (applied hgrh d a x hl hu ha hx) (at_1700 hx)

theorem conclusions (hgrh : HalfPlane) (h₀ : ReducedCheck (10^6) (Real.sqrt 7/2))
    (hb : Blocks (10^13) (1322875/1000000)) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
      BMOR ∧ Stronger ∧ Earlier ∧ SmallQ ∧ (Blanket ↔ Medium) :=
  consequences (applied hgrh) h₀ hb

end G018Fine
#print axioms G018Fine.applied
#print axioms G018Fine.blanket_tail
#print axioms G018Fine.conclusions
