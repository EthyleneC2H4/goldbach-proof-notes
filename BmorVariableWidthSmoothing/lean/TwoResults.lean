import FineApplied
import Million

namespace G018Fine
open G018AP G018Tail

-- This is the only remaining numerical input in the strengthened variant.
-- The initial real interval is already discharged by the kernel.
def Remaining : Prop := Blocks (10^13) (1322875/1000000)

theorem combine_verified (hg : HalfPlane) (h : Remaining) :
    IsLeast {c : ℝ | APRange (10^13) c} (Real.sqrt 7/2) ∧
    BMOR ∧ Stronger ∧ Earlier ∧ SmallQ ∧ (Blanket ↔ Medium) :=
  conclusions hg G018Packed.checked_million h

end G018Fine
#print axioms G018Fine.combine_verified
