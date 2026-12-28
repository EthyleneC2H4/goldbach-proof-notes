import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert176 : marked (1551725992876,361289361695804650390291311) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert177 : marked (1560496182448,363331330578973834747334449) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert178 : marked (1566529295243,364736024114088993716262102) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert179 : marked (1572871614067,366212710288331316861077145) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert180 : marked (1580520371832,367993575481740303326183298) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert181 : marked (1584707374877,368968438095734389891576901) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert182 : marked (1589356595870,370050919212106000339651163) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert183 : marked (1602288781740,373061928372112838449119396) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert184 : marked (1605737406570,373864873910908569744756362) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert185 : marked (1614160004322,375825912766739334107907714) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert186 : marked (1616299668827,376324092230668052117190819) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert187 : marked (1625373165280,378436680249965479724090965) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert188 : marked (1631542005747,379872975346532346651024059) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert189 : marked (1638463316642,381484468617186524919662522) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert190 : marked (1646877418848,383443529449536487704345755) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert191 : marked (1653373932114,384956116814863687103751584) = true := by decide +kernel
def rows11 : List (Int × Int) := [(1551725992876,361289361695804650390291311),
  (1560496182448,363331330578973834747334449),
  (1566529295243,364736024114088993716262102),
  (1572871614067,366212710288331316861077145),
  (1580520371832,367993575481740303326183298),
  (1584707374877,368968438095734389891576901),
  (1589356595870,370050919212106000339651163),
  (1602288781740,373061928372112838449119396),
  (1605737406570,373864873910908569744756362),
  (1614160004322,375825912766739334107907714),
  (1616299668827,376324092230668052117190819),
  (1625373165280,378436680249965479724090965),
  (1631542005747,379872975346532346651024059),
  (1638463316642,381484468617186524919662522),
  (1646877418848,383443529449536487704345755),
  (1653373932114,384956116814863687103751584)]
theorem pass11 : rows11.all marked = true :=
  marked_cons cert176 <|
  marked_cons cert177 <|
  marked_cons cert178 <|
  marked_cons cert179 <|
  marked_cons cert180 <|
  marked_cons cert181 <|
  marked_cons cert182 <|
  marked_cons cert183 <|
  marked_cons cert184 <|
  marked_cons cert185 <|
  marked_cons cert186 <|
  marked_cons cert187 <|
  marked_cons cert188 <|
  marked_cons cert189 <|
  marked_cons cert190 <|
  marked_cons cert191 <|
  rfl
#print axioms pass11
end G018Zero
