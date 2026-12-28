import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert128 : marked (1223361150022,284835963980904724133157633) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert129 : marked (1231227302661,286667445363002884292847624) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert130 : marked (1236572282682,287911920501422187155254120) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert131 : marked (1243736006501,289579854929218834152738023) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert132 : marked (1253470276717,291846291329067395835513054) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert133 : marked (1260823874093,293558434139356285356776697) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert134 : marked (1266866615967,294965369619265542175066448) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert135 : marked (1269477463277,295573254878958292388460831) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert136 : marked (1279811249866,297979277061943415209929682) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert137 : marked (1287804394422,299840326053721312960027052) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert138 : marked (1295573987720,301649325462194183623470100) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert139 : marked (1300072640092,302696749589606917051751477) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert140 : marked (1309382504624,304864371340857297700148749) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert141 : marked (1313095681067,305728912602036809289222821) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert142 : marked (1319497688564,307219496128170054789410033) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert143 : marked (1331910002395,310109463146701898804786219) = true := by decide +kernel
def rows08 : List (Int × Int) := [(1223361150022,284835963980904724133157633),
  (1231227302661,286667445363002884292847624),
  (1236572282682,287911920501422187155254120),
  (1243736006501,289579854929218834152738023),
  (1253470276717,291846291329067395835513054),
  (1260823874093,293558434139356285356776697),
  (1266866615967,294965369619265542175066448),
  (1269477463277,295573254878958292388460831),
  (1279811249866,297979277061943415209929682),
  (1287804394422,299840326053721312960027052),
  (1295573987720,301649325462194183623470100),
  (1300072640092,302696749589606917051751477),
  (1309382504624,304864371340857297700148749),
  (1313095681067,305728912602036809289222821),
  (1319497688564,307219496128170054789410033),
  (1331910002395,310109463146701898804786219)]
theorem pass08 : rows08.all marked = true :=
  marked_cons cert128 <|
  marked_cons cert129 <|
  marked_cons cert130 <|
  marked_cons cert131 <|
  marked_cons cert132 <|
  marked_cons cert133 <|
  marked_cons cert134 <|
  marked_cons cert135 <|
  marked_cons cert136 <|
  marked_cons cert137 <|
  marked_cons cert138 <|
  marked_cons cert139 <|
  marked_cons cert140 <|
  marked_cons cert141 <|
  marked_cons cert142 <|
  marked_cons cert143 <|
  rfl
#print axioms pass08
end G018Zero
