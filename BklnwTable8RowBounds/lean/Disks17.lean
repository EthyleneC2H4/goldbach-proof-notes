import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert272 : marked (2166810027220,504499773313427737183791262) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert273 : marked (2170741891233,505415231742244442029552166) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert274 : marked (2175246972483,506464152709523531221526074) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert275 : marked (2185282368127,508800700336467820809469672) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert276 : marked (2191568171336,510264227943672834420779517) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert277 : marked (2197143304129,511562289700374595460454904) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert278 : marked (2201699640935,512623144531407418667101254) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert279 : marked (2206191493930,513668985555473683436244146) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert280 : marked (2213776713745,515435057167299377249676893) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert281 : marked (2223030699266,517589668572467425341357965) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert282 : marked (2225799040086,518234223147550143573858274) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert283 : marked (2233839593661,520106310411723255903196146) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert284 : marked (2239933649905,521525193449492040967732398) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert285 : marked (2243934423659,522456696177730210430144413) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert286 : marked (2250393344576,523960530892015840487007509) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert287 : marked (2255190199396,525077385687279622180591217) = true := by decide +kernel
def rows17 : List (Int × Int) := [(2166810027220,504499773313427737183791262),
  (2170741891233,505415231742244442029552166),
  (2175246972483,506464152709523531221526074),
  (2185282368127,508800700336467820809469672),
  (2191568171336,510264227943672834420779517),
  (2197143304129,511562289700374595460454904),
  (2201699640935,512623144531407418667101254),
  (2206191493930,513668985555473683436244146),
  (2213776713745,515435057167299377249676893),
  (2223030699266,517589668572467425341357965),
  (2225799040086,518234223147550143573858274),
  (2233839593661,520106310411723255903196146),
  (2239933649905,521525193449492040967732398),
  (2243934423659,522456696177730210430144413),
  (2250393344576,523960530892015840487007509),
  (2255190199396,525077385687279622180591217)]
theorem pass17 : rows17.all marked = true :=
  marked_cons cert272 <|
  marked_cons cert273 <|
  marked_cons cert274 <|
  marked_cons cert275 <|
  marked_cons cert276 <|
  marked_cons cert277 <|
  marked_cons cert278 <|
  marked_cons cert279 <|
  marked_cons cert280 <|
  marked_cons cert281 <|
  marked_cons cert282 <|
  marked_cons cert283 <|
  marked_cons cert284 <|
  marked_cons cert285 <|
  marked_cons cert286 <|
  marked_cons cert287 <|
  rfl
#print axioms pass17
end G018Zero
