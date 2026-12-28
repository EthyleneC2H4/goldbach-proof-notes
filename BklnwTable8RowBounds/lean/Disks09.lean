import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert144 : marked (1336444106528,311165141530356003270942670) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert145 : marked (1341867188431,312427801180600891980485983) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert146 : marked (1348556533640,313985285731158922979048965) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert147 : marked (1354957453789,315475616089475733868596078) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert148 : marked (1364660600323,317734805942370180395645494) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert149 : marked (1369463655008,318853104256316597906689184) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert150 : marked (1379372273636,321160134309113578291921471) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert151 : marked (1383600344082,322144558672482932298837445) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert152 : marked (1389280055585,323466969557512050506212030) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert153 : marked (1395275385377,324862866051739613264980086) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert154 : marked (1406360847194,327443901261905457343469263) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert155 : marked (1413186282170,329033071680480934033614727) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert156 : marked (1417138373842,329953239728233866343892122) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert157 : marked (1423671997726,331474467582663424375661753) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert158 : marked (1432995989225,333645378524869850584961683) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert159 : marked (1435426838960,334211354833244383232403407) = true := by decide +kernel
def rows09 : List (Int × Int) := [(1336444106528,311165141530356003270942670),
  (1341867188431,312427801180600891980485983),
  (1348556533640,313985285731158922979048965),
  (1354957453789,315475616089475733868596078),
  (1364660600323,317734805942370180395645494),
  (1369463655008,318853104256316597906689184),
  (1379372273636,321160134309113578291921471),
  (1383600344082,322144558672482932298837445),
  (1389280055585,323466969557512050506212030),
  (1395275385377,324862866051739613264980086),
  (1406360847194,327443901261905457343469263),
  (1413186282170,329033071680480934033614727),
  (1417138373842,329953239728233866343892122),
  (1423671997726,331474467582663424375661753),
  (1432995989225,333645378524869850584961683),
  (1435426838960,334211354833244383232403407)]
theorem pass09 : rows09.all marked = true :=
  marked_cons cert144 <|
  marked_cons cert145 <|
  marked_cons cert146 <|
  marked_cons cert147 <|
  marked_cons cert148 <|
  marked_cons cert149 <|
  marked_cons cert150 <|
  marked_cons cert151 <|
  marked_cons cert152 <|
  marked_cons cert153 <|
  marked_cons cert154 <|
  marked_cons cert155 <|
  marked_cons cert156 <|
  marked_cons cert157 <|
  marked_cons cert158 <|
  marked_cons cert159 <|
  rfl
#print axioms pass09
end G018Zero
