import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert608 : marked (4080870102722,950151612684643840864746810) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert609 : marked (4084656700720,951033248733823509974499410) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert610 : marked (4091935553106,952727988619850626084667521) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert611 : marked (4097955940404,954129719269551415336758009) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert612 : marked (4100960655151,954829308938216637119513762) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert613 : marked (4108889896664,956675479343289796023142032) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert614 : marked (4112474361492,957510052596423722467728769) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert615 : marked (4116359334619,958414593390136180970003999) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert616 : marked (4120845751873,959459168807068112560999609) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert617 : marked (4130339363334,961669572474192753342668657) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert618 : marked (4136835562346,963182086671311446997132189) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert619 : marked (4138488925126,963567040191612270671862099) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert620 : marked (4144882153306,965055579623751116224926694) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert621 : marked (4149414096258,966110754818410204018724621) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert622 : marked (4154827468519,967371153766262854315164778) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert623 : marked (4160261238405,968636301906087326408089905) = true := by decide +kernel
def rows38 : List (Int × Int) := [(4080870102722,950151612684643840864746810),
  (4084656700720,951033248733823509974499410),
  (4091935553106,952727988619850626084667521),
  (4097955940404,954129719269551415336758009),
  (4100960655151,954829308938216637119513762),
  (4108889896664,956675479343289796023142032),
  (4112474361492,957510052596423722467728769),
  (4116359334619,958414593390136180970003999),
  (4120845751873,959459168807068112560999609),
  (4130339363334,961669572474192753342668657),
  (4136835562346,963182086671311446997132189),
  (4138488925126,963567040191612270671862099),
  (4144882153306,965055579623751116224926694),
  (4149414096258,966110754818410204018724621),
  (4154827468519,967371153766262854315164778),
  (4160261238405,968636301906087326408089905)]
theorem pass38 : rows38.all marked = true :=
  marked_cons cert608 <|
  marked_cons cert609 <|
  marked_cons cert610 <|
  marked_cons cert611 <|
  marked_cons cert612 <|
  marked_cons cert613 <|
  marked_cons cert614 <|
  marked_cons cert615 <|
  marked_cons cert616 <|
  marked_cons cert617 <|
  marked_cons cert618 <|
  marked_cons cert619 <|
  marked_cons cert620 <|
  marked_cons cert621 <|
  marked_cons cert622 <|
  marked_cons cert623 <|
  rfl
#print axioms pass38
end G018Zero
