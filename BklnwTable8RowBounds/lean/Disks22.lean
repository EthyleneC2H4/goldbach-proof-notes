import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert352 : marked (2643717999098,615538563369407027853474265) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert353 : marked (2654774395956,618112831366442373382540227) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert354 : marked (2659377102948,619184482597953634249028146) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert355 : marked (2664051792917,620272893672227521919085572) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert356 : marked (2670221087616,621709294527948622957298633) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert357 : marked (2673080282615,622375002739779009217881543) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert358 : marked (2681218804455,624269900018177880834772947) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert359 : marked (2688732348987,626019283427654382198336217) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert360 : marked (2694097250288,627268396850783020751997645) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert361 : marked (2698639030064,628325862359460361935943815) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert362 : marked (2707864727529,630473887438292045870606586) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert363 : marked (2709290199210,630805780927197532641871725) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert364 : marked (2715386305021,632225141167115951952154705) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert365 : marked (2721063036676,633546858252251777484197133) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert366 : marked (2729553938163,635523800310605453810525581) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert367 : marked (2737600099183,637397193159837307173748074) = true := by decide +kernel
def rows22 : List (Int × Int) := [(2643717999098,615538563369407027853474265),
  (2654774395956,618112831366442373382540227),
  (2659377102948,619184482597953634249028146),
  (2664051792917,620272893672227521919085572),
  (2670221087616,621709294527948622957298633),
  (2673080282615,622375002739779009217881543),
  (2681218804455,624269900018177880834772947),
  (2688732348987,626019283427654382198336217),
  (2694097250288,627268396850783020751997645),
  (2698639030064,628325862359460361935943815),
  (2707864727529,630473887438292045870606586),
  (2709290199210,630805780927197532641871725),
  (2715386305021,632225141167115951952154705),
  (2721063036676,633546858252251777484197133),
  (2729553938163,635523800310605453810525581),
  (2737600099183,637397193159837307173748074)]
theorem pass22 : rows22.all marked = true :=
  marked_cons cert352 <|
  marked_cons cert353 <|
  marked_cons cert354 <|
  marked_cons cert355 <|
  marked_cons cert356 <|
  marked_cons cert357 <|
  marked_cons cert358 <|
  marked_cons cert359 <|
  marked_cons cert360 <|
  marked_cons cert361 <|
  marked_cons cert362 <|
  marked_cons cert363 <|
  marked_cons cert364 <|
  marked_cons cert365 <|
  marked_cons cert366 <|
  marked_cons cert367 <|
  rfl
#print axioms pass22
end G018Zero
