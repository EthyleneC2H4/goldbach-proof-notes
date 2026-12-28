import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert528 : marked (3644233713678,848489281180943523824886730) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert529 : marked (3650130674431,849862274348697826264344714) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert530 : marked (3653494381652,850645448466004092378242048) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert531 : marked (3664307666699,853163112583389155325839472) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert532 : marked (3668312290497,854095511719869058620018221) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert533 : marked (3673428449203,855286710244404936348228437) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert534 : marked (3678571274166,856484117490791662854034924) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert535 : marked (3682121593397,857310740602603826032964229) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert536 : marked (3688964704076,858904026466475694412829573) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert537 : marked (3695435692627,860410670896014670751594140) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert538 : marked (3698701703084,861171098212715337605975110) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert539 : marked (3707371616663,863189719771908934236110130) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert540 : marked (3712315571377,864340823930069540855687499) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert541 : marked (3717700774874,865594664326515965395106877) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert542 : marked (3721261627365,866423739904042641462979588) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert543 : marked (3726713584581,867693122611785006238768527) = true := by decide +kernel
def rows33 : List (Int × Int) := [(3644233713678,848489281180943523824886730),
  (3650130674431,849862274348697826264344714),
  (3653494381652,850645448466004092378242048),
  (3664307666699,853163112583389155325839472),
  (3668312290497,854095511719869058620018221),
  (3673428449203,855286710244404936348228437),
  (3678571274166,856484117490791662854034924),
  (3682121593397,857310740602603826032964229),
  (3688964704076,858904026466475694412829573),
  (3695435692627,860410670896014670751594140),
  (3698701703084,861171098212715337605975110),
  (3707371616663,863189719771908934236110130),
  (3712315571377,864340823930069540855687499),
  (3717700774874,865594664326515965395106877),
  (3721261627365,866423739904042641462979588),
  (3726713584581,867693122611785006238768527)]
theorem pass33 : rows33.all marked = true :=
  marked_cons cert528 <|
  marked_cons cert529 <|
  marked_cons cert530 <|
  marked_cons cert531 <|
  marked_cons cert532 <|
  marked_cons cert533 <|
  marked_cons cert534 <|
  marked_cons cert535 <|
  marked_cons cert536 <|
  marked_cons cert537 <|
  marked_cons cert538 <|
  marked_cons cert539 <|
  marked_cons cert540 <|
  marked_cons cert541 <|
  marked_cons cert542 <|
  marked_cons cert543 <|
  rfl
#print axioms pass33
end G018Zero
