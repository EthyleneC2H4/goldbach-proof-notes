import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert432 : marked (3108894128735,723845821045128415511671922) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert433 : marked (3111972730563,724562613890379079592246216) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert434 : marked (3122683474220,727056403230049381617648405) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert435 : marked (3128477721651,728405481588934060034744355) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert436 : marked (3129994997046,728758749795614268566130632) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert437 : marked (3137114903176,730416482122756434709944039) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert438 : marked (3141413619102,731417354918598525080749356) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert439 : marked (3147429570327,732818052714499849208567526) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert440 : marked (3155897487208,734789643252377994252312510) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert441 : marked (3160088584827,735765459208578321076932188) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert442 : marked (3165618225099,737052928912265308042310540) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert443 : marked (3172178754396,738580421171373822521705448) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert444 : marked (3177887206178,739909523674041944029700959) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert445 : marked (3180740283260,740573807447295010515035971) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert446 : marked (3185823497853,741757335572941673275861162) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert447 : marked (3195004753104,743895013142473659381550149) = true := by decide +kernel
def rows27 : List (Int × Int) := [(3108894128735,723845821045128415511671922),
  (3111972730563,724562613890379079592246216),
  (3122683474220,727056403230049381617648405),
  (3128477721651,728405481588934060034744355),
  (3129994997046,728758749795614268566130632),
  (3137114903176,730416482122756434709944039),
  (3141413619102,731417354918598525080749356),
  (3147429570327,732818052714499849208567526),
  (3155897487208,734789643252377994252312510),
  (3160088584827,735765459208578321076932188),
  (3165618225099,737052928912265308042310540),
  (3172178754396,738580421171373822521705448),
  (3177887206178,739909523674041944029700959),
  (3180740283260,740573807447295010515035971),
  (3185823497853,741757335572941673275861162),
  (3195004753104,743895013142473659381550149)]
theorem pass27 : rows27.all marked = true :=
  marked_cons cert432 <|
  marked_cons cert433 <|
  marked_cons cert434 <|
  marked_cons cert435 <|
  marked_cons cert436 <|
  marked_cons cert437 <|
  marked_cons cert438 <|
  marked_cons cert439 <|
  marked_cons cert440 <|
  marked_cons cert441 <|
  marked_cons cert442 <|
  marked_cons cert443 <|
  marked_cons cert444 <|
  marked_cons cert445 <|
  marked_cons cert446 <|
  marked_cons cert447 <|
  rfl
#print axioms pass27
end G018Zero
