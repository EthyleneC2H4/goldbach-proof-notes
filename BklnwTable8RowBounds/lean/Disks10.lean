import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert160 : marked (1446724731514,336841850428390684794654762) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert161 : marked (1453159204223,338339992850806611886257326) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert162 : marked (1459679926112,339858216725363540192326550) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert163 : marked (1464765358025,341042261111046560482597784) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert164 : marked (1469114512344,342054877510363585451403825) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert165 : marked (1480310742312,344661702940252337044181188) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert166 : marked (1487552777120,346347870566009947395936459) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert167 : marked (1491524793019,347272677584420484475797094) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert168 : marked (1500301916400,349316260870696144123155555) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert169 : marked (1504992701347,350408419349192099187671953) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert170 : marked (1511307289724,351878649025359280436713393) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert171 : marked (1518223267098,353488900488718806783603768) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert172 : marked (1529083841328,356017574977264947317960361) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert173 : marked (1533953162896,357151302252039624809602928) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert174 : marked (1537395076026,357952685101632273755128918) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert175 : marked (1545087662463,359743754953114448799291985) = true := by decide +kernel
def rows10 : List (Int × Int) := [(1446724731514,336841850428390684794654762),
  (1453159204223,338339992850806611886257326),
  (1459679926112,339858216725363540192326550),
  (1464765358025,341042261111046560482597784),
  (1469114512344,342054877510363585451403825),
  (1480310742312,344661702940252337044181188),
  (1487552777120,346347870566009947395936459),
  (1491524793019,347272677584420484475797094),
  (1500301916400,349316260870696144123155555),
  (1504992701347,350408419349192099187671953),
  (1511307289724,351878649025359280436713393),
  (1518223267098,353488900488718806783603768),
  (1529083841328,356017574977264947317960361),
  (1533953162896,357151302252039624809602928),
  (1537395076026,357952685101632273755128918),
  (1545087662463,359743754953114448799291985)]
theorem pass10 : rows10.all marked = true :=
  marked_cons cert160 <|
  marked_cons cert161 <|
  marked_cons cert162 <|
  marked_cons cert163 <|
  marked_cons cert164 <|
  marked_cons cert165 <|
  marked_cons cert166 <|
  marked_cons cert167 <|
  marked_cons cert168 <|
  marked_cons cert169 <|
  marked_cons cert170 <|
  marked_cons cert171 <|
  marked_cons cert172 <|
  marked_cons cert173 <|
  marked_cons cert174 <|
  marked_cons cert175 <|
  rfl
#print axioms pass10
end G018Zero
