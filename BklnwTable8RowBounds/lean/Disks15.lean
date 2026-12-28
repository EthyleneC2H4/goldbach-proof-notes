import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert240 : marked (1966682245421,457903893064102971574699329) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert241 : marked (1973595090705,459513415281106011754009943) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert242 : marked (1976062674577,460087944422175841255330255) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert243 : marked (1984555641059,462065367274882530963830921) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert244 : marked (1993110870751,464057286910548284576246084) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert245 : marked (2000044031590,465671539211371094552966645) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert246 : marked (2003904123653,466570286930826255167392125) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert247 : marked (2007635416346,467439046210261638856645001) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert248 : marked (2016641783875,469536004559112032191819068) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert249 : marked (2021957454096,470773655478101647690118879) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert250 : marked (2030656992748,472799174661908816658297992) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert251 : marked (2035106826614,473835232345139687073805468) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert252 : marked (2042687903557,475600339369375785605428819) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert253 : marked (2047707328191,476769015237484520852848689) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert254 : marked (2053317622904,478075263766670969199872727) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert255 : marked (2057041006366,478942181534634826538317101) = true := by decide +kernel
def rows15 : List (Int × Int) := [(1966682245421,457903893064102971574699329),
  (1973595090705,459513415281106011754009943),
  (1976062674577,460087944422175841255330255),
  (1984555641059,462065367274882530963830921),
  (1993110870751,464057286910548284576246084),
  (2000044031590,465671539211371094552966645),
  (2003904123653,466570286930826255167392125),
  (2007635416346,467439046210261638856645001),
  (2016641783875,469536004559112032191819068),
  (2021957454096,470773655478101647690118879),
  (2030656992748,472799174661908816658297992),
  (2035106826614,473835232345139687073805468),
  (2042687903557,475600339369375785605428819),
  (2047707328191,476769015237484520852848689),
  (2053317622904,478075263766670969199872727),
  (2057041006366,478942181534634826538317101)]
theorem pass15 : rows15.all marked = true :=
  marked_cons cert240 <|
  marked_cons cert241 <|
  marked_cons cert242 <|
  marked_cons cert243 <|
  marked_cons cert244 <|
  marked_cons cert245 <|
  marked_cons cert246 <|
  marked_cons cert247 <|
  marked_cons cert248 <|
  marked_cons cert249 <|
  marked_cons cert250 <|
  marked_cons cert251 <|
  marked_cons cert252 <|
  marked_cons cert253 <|
  marked_cons cert254 <|
  marked_cons cert255 <|
  rfl
#print axioms pass15
end G018Zero
