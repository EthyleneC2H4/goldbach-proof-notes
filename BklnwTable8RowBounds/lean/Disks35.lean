import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert560 : marked (3821383991090,889735294294090737097412188) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert561 : marked (3826013269270,890813132112528063686195924) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert562 : marked (3832770546246,892386433260155869341740999) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert563 : marked (3835917401383,893119117567294258336175542) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert564 : marked (3843507359156,894886292320868716142192903) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert565 : marked (3845704781909,895397919674782965055396859) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert566 : marked (3851006196972,896632251556202720033526586) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert567 : marked (3862127031720,899221522668383419390095643) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert568 : marked (3864864480406,899858884607937483444265855) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert569 : marked (3869120171311,900849739860521396117824641) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert570 : marked (3875105069623,902243207586752288461640447) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert571 : marked (3878783566759,903099674442630454946665046) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert572 : marked (3885669379788,904702902722281320774324091) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert573 : marked (3890509971294,905829940758222209404839410) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert574 : marked (3898355969063,907656729468967525311556713) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert575 : marked (3901262863815,908333543645060925280708196) = true := by decide +kernel
def rows35 : List (Int × Int) := [(3821383991090,889735294294090737097412188),
  (3826013269270,890813132112528063686195924),
  (3832770546246,892386433260155869341740999),
  (3835917401383,893119117567294258336175542),
  (3843507359156,894886292320868716142192903),
  (3845704781909,895397919674782965055396859),
  (3851006196972,896632251556202720033526586),
  (3862127031720,899221522668383419390095643),
  (3864864480406,899858884607937483444265855),
  (3869120171311,900849739860521396117824641),
  (3875105069623,902243207586752288461640447),
  (3878783566759,903099674442630454946665046),
  (3885669379788,904702902722281320774324091),
  (3890509971294,905829940758222209404839410),
  (3898355969063,907656729468967525311556713),
  (3901262863815,908333543645060925280708196)]
theorem pass35 : rows35.all marked = true :=
  marked_cons cert560 <|
  marked_cons cert561 <|
  marked_cons cert562 <|
  marked_cons cert563 <|
  marked_cons cert564 <|
  marked_cons cert565 <|
  marked_cons cert566 <|
  marked_cons cert567 <|
  marked_cons cert568 <|
  marked_cons cert569 <|
  marked_cons cert570 <|
  marked_cons cert571 <|
  marked_cons cert572 <|
  marked_cons cert573 <|
  marked_cons cert574 <|
  marked_cons cert575 <|
  rfl
#print axioms pass35
end G018Zero
