import Catalogue
import TestLink
namespace G018Wheel
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem row_verification (h : Early) (c : Cfg)
    (s00 : Final (cached c 0 V00 initial))
    (hc : Sound c) : Valid c 40 0 s00.out := by
  have hd := correctOfEarly h hc
  have v00 := update00 hc hd (Valid.start c) s00
  exact v00

example (h : Early) : Valid c3v1 40 0 H00_3_1.out :=
  row_verification h c3v1 H00_3_1 (sound_of_ok (by decide +kernel))
example (h : Early) : Valid c105v14 40 0 H00_105_14.out :=
  row_verification h c105v14 H00_105_14 (sound_of_ok (by decide +kernel))
end
end G018Wheel
#print axioms G018Wheel.row_verification
