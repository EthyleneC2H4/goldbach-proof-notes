import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert320 : marked (2458525111425,572419984132452764045276927) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert321 : marked (2463655992720,573614610526758129987246032) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert322 : marked (2470009432561,575093886014494885607457172) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert323 : marked (2473073295270,575807247140928780709429332) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert324 : marked (2478363648429,577039003472098211216637089) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert325 : marked (2487210556068,579098834672036607431284364) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert326 : marked (2491669267662,580136959362384628672716276) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert327 : marked (2499441513081,581946576265901625551506114) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert328 : marked (2504979924748,583236088219167278261960573) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert329 : marked (2510673409349,584561705903465528366945893) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert330 : marked (2516784534926,585984563204988300574187258) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert331 : marked (2520041016437,586742771891250155644771845) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert332 : marked (2526040619208,588139663266247956417554235) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert333 : marked (2536867090376,590660397516765275631032003) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert334 : marked (2541443208586,591725858065048056649222446) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert335 : marked (2545074604445,592571358300225569820772716) = true := by decide +kernel
def rows20 : List (Int × Int) := [(2458525111425,572419984132452764045276927),
  (2463655992720,573614610526758129987246032),
  (2470009432561,575093886014494885607457172),
  (2473073295270,575807247140928780709429332),
  (2478363648429,577039003472098211216637089),
  (2487210556068,579098834672036607431284364),
  (2491669267662,580136959362384628672716276),
  (2499441513081,581946576265901625551506114),
  (2504979924748,583236088219167278261960573),
  (2510673409349,584561705903465528366945893),
  (2516784534926,585984563204988300574187258),
  (2520041016437,586742771891250155644771845),
  (2526040619208,588139663266247956417554235),
  (2536867090376,590660397516765275631032003),
  (2541443208586,591725858065048056649222446),
  (2545074604445,592571358300225569820772716)]
theorem pass20 : rows20.all marked = true :=
  marked_cons cert320 <|
  marked_cons cert321 <|
  marked_cons cert322 <|
  marked_cons cert323 <|
  marked_cons cert324 <|
  marked_cons cert325 <|
  marked_cons cert326 <|
  marked_cons cert327 <|
  marked_cons cert328 <|
  marked_cons cert329 <|
  marked_cons cert330 <|
  marked_cons cert331 <|
  marked_cons cert332 <|
  marked_cons cert333 <|
  marked_cons cert334 <|
  marked_cons cert335 <|
  rfl
#print axioms pass20
end G018Zero
