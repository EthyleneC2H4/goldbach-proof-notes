import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert464 : marked (3290320930601,766087540099836205394422464) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert465 : marked (3295178246795,767218472155539514082499410) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert466 : marked (3299743752582,768281461806509230823456665) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert467 : marked (3305808012096,769693407252624424325006654) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert468 : marked (3311724037751,771070839313678316321187221) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert469 : marked (3319844868508,772961617565757024337829165) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert470 : marked (3324810396430,774117744627940507402141909) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert471 : marked (3328805156115,775047847096580508050016992) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert472 : marked (3332893384587,775999711963171442477731582) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert473 : marked (3338476999123,777299748529592564816510977) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert474 : marked (3346454163943,779157076949189004063924537) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert475 : marked (3351573112361,780348925004181670538127783) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert476 : marked (3359255689528,782137664390812094754317687) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert477 : marked (3361232575165,782597943946073539866166505) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert478 : marked (3368494843738,784288822612465501463146099) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert479 : marked (3374723693453,785739089700715051840646187) = true := by decide +kernel
def rows29 : List (Int × Int) := [(3290320930601,766087540099836205394422464),
  (3295178246795,767218472155539514082499410),
  (3299743752582,768281461806509230823456665),
  (3305808012096,769693407252624424325006654),
  (3311724037751,771070839313678316321187221),
  (3319844868508,772961617565757024337829165),
  (3324810396430,774117744627940507402141909),
  (3328805156115,775047847096580508050016992),
  (3332893384587,775999711963171442477731582),
  (3338476999123,777299748529592564816510977),
  (3346454163943,779157076949189004063924537),
  (3351573112361,780348925004181670538127783),
  (3359255689528,782137664390812094754317687),
  (3361232575165,782597943946073539866166505),
  (3368494843738,784288822612465501463146099),
  (3374723693453,785739089700715051840646187)]
theorem pass29 : rows29.all marked = true :=
  marked_cons cert464 <|
  marked_cons cert465 <|
  marked_cons cert466 <|
  marked_cons cert467 <|
  marked_cons cert468 <|
  marked_cons cert469 <|
  marked_cons cert470 <|
  marked_cons cert471 <|
  marked_cons cert472 <|
  marked_cons cert473 <|
  marked_cons cert474 <|
  marked_cons cert475 <|
  marked_cons cert476 <|
  marked_cons cert477 <|
  marked_cons cert478 <|
  marked_cons cert479 <|
  rfl
#print axioms pass29
end G018Zero
