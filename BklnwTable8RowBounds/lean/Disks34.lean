import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert544 : marked (3730911363714,868670494229131596667838274) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert545 : marked (3740258965312,870846902325754016205795275) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert546 : marked (3746022160717,872188750821613207755873228) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert547 : marked (3749931560852,873098978971281981498325402) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert548 : marked (3753407951465,873908389235337530439629985) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert549 : marked (3762328151319,875985285108780322374392441) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert550 : marked (3764971878599,876600825833027442397243130) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert551 : marked (3769498226555,877654698341033475144022093) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert552 : marked (3776912429435,879380951969790982456461800) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert553 : marked (3783156009985,880834648847939390283032287) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert554 : marked (3789822004439,882386696627196461252384650) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert555 : marked (3794304383541,883430331838701645684568337) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert556 : marked (3797604684841,884198743114594726960384279) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert557 : marked (3802215595794,885272304479617127051198086) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert558 : marked (3809003780796,886852801962916298372033329) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert559 : marked (3815973502159,888475566673817194773726388) = true := by decide +kernel
def rows34 : List (Int × Int) := [(3730911363714,868670494229131596667838274),
  (3740258965312,870846902325754016205795275),
  (3746022160717,872188750821613207755873228),
  (3749931560852,873098978971281981498325402),
  (3753407951465,873908389235337530439629985),
  (3762328151319,875985285108780322374392441),
  (3764971878599,876600825833027442397243130),
  (3769498226555,877654698341033475144022093),
  (3776912429435,879380951969790982456461800),
  (3783156009985,880834648847939390283032287),
  (3789822004439,882386696627196461252384650),
  (3794304383541,883430331838701645684568337),
  (3797604684841,884198743114594726960384279),
  (3802215595794,885272304479617127051198086),
  (3809003780796,886852801962916298372033329),
  (3815973502159,888475566673817194773726388)]
theorem pass34 : rows34.all marked = true :=
  marked_cons cert544 <|
  marked_cons cert545 <|
  marked_cons cert546 <|
  marked_cons cert547 <|
  marked_cons cert548 <|
  marked_cons cert549 <|
  marked_cons cert550 <|
  marked_cons cert551 <|
  marked_cons cert552 <|
  marked_cons cert553 <|
  marked_cons cert554 <|
  marked_cons cert555 <|
  marked_cons cert556 <|
  marked_cons cert557 <|
  marked_cons cert558 <|
  marked_cons cert559 <|
  rfl
#print axioms pass34
end G018Zero
