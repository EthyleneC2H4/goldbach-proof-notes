import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert576 : marked (3909220538041,910186334057179842565352551) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert577 : marked (3913724315604,911234951485955504092597501) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert578 : marked (3918432003977,912331045600035587248807167) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert579 : marked (3920549223768,912823999246743395377992216) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert580 : marked (3928735851103,914730096958375613338375239) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert581 : marked (3935714759999,916355000808642765891420842) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert582 : marked (3942029980103,917825377570426783026483964) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert583 : marked (3946372869240,918836535243529029571248982) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert584 : marked (3949000569729,919448344439682304781765129) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert585 : marked (3956336593204,921156395507154853367399405) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert586 : marked (3962110033411,922500629306636770266245329) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert587 : marked (3965481971415,923285719802422242673943102) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert588 : marked (3971871869702,924773483933476664416246455) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert589 : marked (3979508617267,926551552784603028941592375) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert590 : marked (3985089094909,927850858985753594147870961) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert591 : marked (3988580045801,928663659328934892288756290) = true := by decide +kernel
def rows36 : List (Int × Int) := [(3909220538041,910186334057179842565352551),
  (3913724315604,911234951485955504092597501),
  (3918432003977,912331045600035587248807167),
  (3920549223768,912823999246743395377992216),
  (3928735851103,914730096958375613338375239),
  (3935714759999,916355000808642765891420842),
  (3942029980103,917825377570426783026483964),
  (3946372869240,918836535243529029571248982),
  (3949000569729,919448344439682304781765129),
  (3956336593204,921156395507154853367399405),
  (3962110033411,922500629306636770266245329),
  (3965481971415,923285719802422242673943102),
  (3971871869702,924773483933476664416246455),
  (3979508617267,926551552784603028941592375),
  (3985089094909,927850858985753594147870961),
  (3988580045801,928663659328934892288756290)]
theorem pass36 : rows36.all marked = true :=
  marked_cons cert576 <|
  marked_cons cert577 <|
  marked_cons cert578 <|
  marked_cons cert579 <|
  marked_cons cert580 <|
  marked_cons cert581 <|
  marked_cons cert582 <|
  marked_cons cert583 <|
  marked_cons cert584 <|
  marked_cons cert585 <|
  marked_cons cert586 <|
  marked_cons cert587 <|
  marked_cons cert588 <|
  marked_cons cert589 <|
  marked_cons cert590 <|
  marked_cons cert591 <|
  rfl
#print axioms pass36
end G018Zero
