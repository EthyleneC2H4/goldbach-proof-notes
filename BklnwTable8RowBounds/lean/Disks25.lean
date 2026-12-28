import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert400 : marked (2928716687941,681894991533151889109452411) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert401 : marked (2931756423069,682602735019750545487540836) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert402 : marked (2937815826471,684013549813869505236194127) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert403 : marked (2941935043912,684972629862098452545736661) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert404 : marked (2947048605027,686163223587727949603473006) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert405 : marked (2954772328883,687961543184703648482796337) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert406 : marked (2960817058029,689368941362272368423255192) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert407 : marked (2965566405678,690474735032350397693943089) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert408 : marked (2974057338624,692451684415520848849846652) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert409 : marked (2977172416750,693176970060601824845623097) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert410 : marked (2983000423829,694533908699873140015630704) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert411 : marked (2988121859746,695726335920926730167801428) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert412 : marked (2991986187762,696626069900345614970902818) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert413 : marked (3002749485653,699132095476013506710816169) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert414 : marked (3007751592067,700296739132143494568012149) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert415 : marked (3012068050618,701301742954646155685173914) = true := by decide +kernel
def rows25 : List (Int × Int) := [(2928716687941,681894991533151889109452411),
  (2931756423069,682602735019750545487540836),
  (2937815826471,684013549813869505236194127),
  (2941935043912,684972629862098452545736661),
  (2947048605027,686163223587727949603473006),
  (2954772328883,687961543184703648482796337),
  (2960817058029,689368941362272368423255192),
  (2965566405678,690474735032350397693943089),
  (2974057338624,692451684415520848849846652),
  (2977172416750,693176970060601824845623097),
  (2983000423829,694533908699873140015630704),
  (2988121859746,695726335920926730167801428),
  (2991986187762,696626069900345614970902818),
  (3002749485653,699132095476013506710816169),
  (3007751592067,700296739132143494568012149),
  (3012068050618,701301742954646155685173914)]
theorem pass25 : rows25.all marked = true :=
  marked_cons cert400 <|
  marked_cons cert401 <|
  marked_cons cert402 <|
  marked_cons cert403 <|
  marked_cons cert404 <|
  marked_cons cert405 <|
  marked_cons cert406 <|
  marked_cons cert407 <|
  marked_cons cert408 <|
  marked_cons cert409 <|
  marked_cons cert410 <|
  marked_cons cert411 <|
  marked_cons cert412 <|
  marked_cons cert413 <|
  marked_cons cert414 <|
  marked_cons cert415 <|
  rfl
#print axioms pass25
end G018Zero
