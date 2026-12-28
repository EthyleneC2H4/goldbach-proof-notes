import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert048 : marked (606121707990,141123707404021123761940353) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert049 : marked (614660697413,143111845807620632739405123) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert050 : marked (627069444964,146000982486765518547402507) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert051 : marked (633175955832,147422765342559602049521185) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert052 : marked (644474962856,150053520420784880351432467) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert053 : marked (648219045584,150925257612241466761852524) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert054 : marked (657236055399,153024693811198896198256544) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert055 : marked (670499839902,156112909294237867569750189) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert056 : marked (676876502784,157597591817594059887530503) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert057 : marked (682255504166,158849988171420498724174994) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert058 : marked (692301329447,161188964137596027519437344) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert059 : marked (700211566350,163030709687181987243311039) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert060 : marked (710976298437,165537069187900418830038919) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert061 : marked (718051702106,167184439978174513440957756) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert062 : marked (726255413642,169094515415568821489505871) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert063 : marked (729766382177,169911976479411698966699843) = true := by decide +kernel
def rows03 : List (Int × Int) := [(606121707990,141123707404021123761940353),
  (614660697413,143111845807620632739405123),
  (627069444964,146000982486765518547402507),
  (633175955832,147422765342559602049521185),
  (644474962856,150053520420784880351432467),
  (648219045584,150925257612241466761852524),
  (657236055399,153024693811198896198256544),
  (670499839902,156112909294237867569750189),
  (676876502784,157597591817594059887530503),
  (682255504166,158849988171420498724174994),
  (692301329447,161188964137596027519437344),
  (700211566350,163030709687181987243311039),
  (710976298437,165537069187900418830038919),
  (718051702106,167184439978174513440957756),
  (726255413642,169094515415568821489505871),
  (729766382177,169911976479411698966699843)]
theorem pass03 : rows03.all marked = true :=
  marked_cons cert048 <|
  marked_cons cert049 <|
  marked_cons cert050 <|
  marked_cons cert051 <|
  marked_cons cert052 <|
  marked_cons cert053 <|
  marked_cons cert054 <|
  marked_cons cert055 <|
  marked_cons cert056 <|
  marked_cons cert057 <|
  marked_cons cert058 <|
  marked_cons cert059 <|
  marked_cons cert060 <|
  marked_cons cert061 <|
  marked_cons cert062 <|
  marked_cons cert063 <|
  rfl
#print axioms pass03
end G018Zero
