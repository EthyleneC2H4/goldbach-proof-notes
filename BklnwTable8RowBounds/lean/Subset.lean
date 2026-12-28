import MarkedSign
import Outcome
import Disks00
import Disks01
import Disks02
import Disks03

namespace G018Zero
open G018Phase
def sample := rows00 ++ rows01 ++ rows02 ++ rows03

theorem sample_ok : sample.all marked = true := by
  simp only [sample,List.all_append,pass00,pass01,pass02,pass03,Bool.and_true]

set_option maxRecDepth 65536 in
theorem sample_correct (hRH : RiemannHypothesis) :
    ∀ k ∈ G018Mesh.ticks.take 64, xi ((k:ℝ)/2^32)*xi (((k:ℝ)+1)/2^32) < 0 :=
  certify_list hRH checkedOps countOps (by decide +kernel) (by decide +kernel) sample_ok

end G018Zero
#print axioms G018Zero.sample_correct
