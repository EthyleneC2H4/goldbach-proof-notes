import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert336 : marked (2551101974211,593974714682231029243805174) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert337 : marked (2558632937436,595728153697388949177020920) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert338 : marked (2561358586522,596362768328393684089579097) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert339 : marked (2570508194084,598493077346164754401063582) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert340 : marked (2575028917824,599545640364364853997515395) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert341 : marked (2583861502484,601602136735932636051738107) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert342 : marked (2588057819322,602579167886387354298822724) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert343 : marked (2592552292218,603625618903579160672243966) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert344 : marked (2596806885061,604616218493753232914639602) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert345 : marked (2604397131348,606383460422109041088674311) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert346 : marked (2613114870805,608413217311187325175126723) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert347 : marked (2617308295812,609389575154720080527323879) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert348 : marked (2623534227933,610839162937739406926702537) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert349 : marked (2627550222857,611774209620887204635168361) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert350 : marked (2635390982244,613599778675637119405186456) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert351 : marked (2639885490270,614646237872232621525553083) = true := by decide +kernel
def rows21 : List (Int × Int) := [(2551101974211,593974714682231029243805174),
  (2558632937436,595728153697388949177020920),
  (2561358586522,596362768328393684089579097),
  (2570508194084,598493077346164754401063582),
  (2575028917824,599545640364364853997515395),
  (2583861502484,601602136735932636051738107),
  (2588057819322,602579167886387354298822724),
  (2592552292218,603625618903579160672243966),
  (2596806885061,604616218493753232914639602),
  (2604397131348,606383460422109041088674311),
  (2613114870805,608413217311187325175126723),
  (2617308295812,609389575154720080527323879),
  (2623534227933,610839162937739406926702537),
  (2627550222857,611774209620887204635168361),
  (2635390982244,613599778675637119405186456),
  (2639885490270,614646237872232621525553083)]
theorem pass21 : rows21.all marked = true :=
  marked_cons cert336 <|
  marked_cons cert337 <|
  marked_cons cert338 <|
  marked_cons cert339 <|
  marked_cons cert340 <|
  marked_cons cert341 <|
  marked_cons cert342 <|
  marked_cons cert343 <|
  marked_cons cert344 <|
  marked_cons cert345 <|
  marked_cons cert346 <|
  marked_cons cert347 <|
  marked_cons cert348 <|
  marked_cons cert349 <|
  marked_cons cert350 <|
  marked_cons cert351 <|
  rfl
#print axioms pass21
end G018Zero
