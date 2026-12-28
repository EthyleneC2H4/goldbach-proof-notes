import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert512 : marked (3557693958583,828340174300489900370504215) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert513 : marked (3562404836200,829437010968309333623047591) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert514 : marked (3568670648390,830895884053317400730078617) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert515 : marked (3572552841865,831799777659070583074324608) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert516 : marked (3577723395153,833003640909154199538311254) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert517 : marked (3584802679103,834651915147825575807345339) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert518 : marked (3593571546498,836693576187591867168870340) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert519 : marked (3596379419473,837347335059531514767486416) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert520 : marked (3600252135362,838249021992732145836547095) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert521 : marked (3605476416833,839465394810282475550310302) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert522 : marked (3612223789061,841036389829013423724411484) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert523 : marked (3616540078196,842041354206526371333367699) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert524 : marked (3625666206817,844166196607350768821346101) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert525 : marked (3628414115590,844805993975763726881284776) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert526 : marked (3634378862885,846194769927693997763662518) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert527 : marked (3642010795194,847971717639512006636327584) = true := by decide +kernel
def rows32 : List (Int × Int) := [(3557693958583,828340174300489900370504215),
  (3562404836200,829437010968309333623047591),
  (3568670648390,830895884053317400730078617),
  (3572552841865,831799777659070583074324608),
  (3577723395153,833003640909154199538311254),
  (3584802679103,834651915147825575807345339),
  (3593571546498,836693576187591867168870340),
  (3596379419473,837347335059531514767486416),
  (3600252135362,838249021992732145836547095),
  (3605476416833,839465394810282475550310302),
  (3612223789061,841036389829013423724411484),
  (3616540078196,842041354206526371333367699),
  (3625666206817,844166196607350768821346101),
  (3628414115590,844805993975763726881284776),
  (3634378862885,846194769927693997763662518),
  (3642010795194,847971717639512006636327584)]
theorem pass32 : rows32.all marked = true :=
  marked_cons cert512 <|
  marked_cons cert513 <|
  marked_cons cert514 <|
  marked_cons cert515 <|
  marked_cons cert516 <|
  marked_cons cert517 <|
  marked_cons cert518 <|
  marked_cons cert519 <|
  marked_cons cert520 <|
  marked_cons cert521 <|
  marked_cons cert522 <|
  marked_cons cert523 <|
  marked_cons cert524 <|
  marked_cons cert525 <|
  marked_cons cert526 <|
  marked_cons cert527 <|
  rfl
#print axioms pass32
end G018Zero
