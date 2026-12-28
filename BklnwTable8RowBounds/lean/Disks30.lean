import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert480 : marked (3377824907874,786461147450506277459896787) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert481 : marked (3382151298720,787468463815910038381473499) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert482 : marked (3393277963611,790059092364119564294946003) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert483 : marked (3396595946552,790831620467921035019082931) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert484 : marked (3403451088623,792427707608604526866391070) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert485 : marked (3405430832125,792888652562622588042242753) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert486 : marked (3412281903283,794483791869893164481318375) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert487 : marked (3417104310972,795606596156162412627912558) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert488 : marked (3424220530108,797263470038035584916191704) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert489 : marked (3430422892931,798707570166296211309691953) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert490 : marked (3434489222130,799654336210897632772826890) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert491 : marked (3442864022893,801604246462982055966676616) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert492 : marked (3446891578719,802541984878418149662417141) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert493 : marked (3449902828935,803243096204270194190226229) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert494 : marked (3456427498044,804762239112661763951595783) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert495 : marked (3461149370291,805861635667094802836803191) = true := by decide +kernel
def rows30 : List (Int × Int) := [(3377824907874,786461147450506277459896787),
  (3382151298720,787468463815910038381473499),
  (3393277963611,790059092364119564294946003),
  (3396595946552,790831620467921035019082931),
  (3403451088623,792427707608604526866391070),
  (3405430832125,792888652562622588042242753),
  (3412281903283,794483791869893164481318375),
  (3417104310972,795606596156162412627912558),
  (3424220530108,797263470038035584916191704),
  (3430422892931,798707570166296211309691953),
  (3434489222130,799654336210897632772826890),
  (3442864022893,801604246462982055966676616),
  (3446891578719,802541984878418149662417141),
  (3449902828935,803243096204270194190226229),
  (3456427498044,804762239112661763951595783),
  (3461149370291,805861635667094802836803191)]
theorem pass30 : rows30.all marked = true :=
  marked_cons cert480 <|
  marked_cons cert481 <|
  marked_cons cert482 <|
  marked_cons cert483 <|
  marked_cons cert484 <|
  marked_cons cert485 <|
  marked_cons cert486 <|
  marked_cons cert487 <|
  marked_cons cert488 <|
  marked_cons cert489 <|
  marked_cons cert490 <|
  marked_cons cert491 <|
  marked_cons cert492 <|
  marked_cons cert493 <|
  marked_cons cert494 <|
  marked_cons cert495 <|
  rfl
#print axioms pass30
end G018Zero
