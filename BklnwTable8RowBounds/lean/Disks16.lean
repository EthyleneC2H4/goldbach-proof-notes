import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert256 : marked (2069445549841,481830339376286561366681376) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert257 : marked (2073759601458,482834782790982397306556996) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert258 : marked (2078126056000,483851427212482537560188221) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert259 : marked (2085374762143,485539148129356006930025423) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert260 : marked (2089624933498,486528718261651244352367526) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert261 : marked (2097578563653,488380567090017448527111430) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert262 : marked (2103081252079,489661761577956131512780904) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert263 : marked (2110541868037,491398821593663006569213331) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert264 : marked (2118769393238,493314441581785300936360604) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert265 : marked (2121533446171,493957997805369464909583091) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert266 : marked (2127549969575,495358828822131277496834132) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert267 : marked (2132149310009,496429696215759103483918912) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert268 : marked (2141388154949,498580782429686542016675082) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert269 : marked (2148811157716,500309084941690495539309390) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert270 : marked (2154374695243,501604446965145477663332545) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert271 : marked (2157260154611,502276270327118233175399507) = true := by decide +kernel
def rows16 : List (Int × Int) := [(2069445549841,481830339376286561366681376),
  (2073759601458,482834782790982397306556996),
  (2078126056000,483851427212482537560188221),
  (2085374762143,485539148129356006930025423),
  (2089624933498,486528718261651244352367526),
  (2097578563653,488380567090017448527111430),
  (2103081252079,489661761577956131512780904),
  (2110541868037,491398821593663006569213331),
  (2118769393238,493314441581785300936360604),
  (2121533446171,493957997805369464909583091),
  (2127549969575,495358828822131277496834132),
  (2132149310009,496429696215759103483918912),
  (2141388154949,498580782429686542016675082),
  (2148811157716,500309084941690495539309390),
  (2154374695243,501604446965145477663332545),
  (2157260154611,502276270327118233175399507)]
theorem pass16 : rows16.all marked = true :=
  marked_cons cert256 <|
  marked_cons cert257 <|
  marked_cons cert258 <|
  marked_cons cert259 <|
  marked_cons cert260 <|
  marked_cons cert261 <|
  marked_cons cert262 <|
  marked_cons cert263 <|
  marked_cons cert264 <|
  marked_cons cert265 <|
  marked_cons cert266 <|
  marked_cons cert267 <|
  marked_cons cert268 <|
  marked_cons cert269 <|
  marked_cons cert270 <|
  marked_cons cert271 <|
  rfl
#print axioms pass16
end G018Zero
