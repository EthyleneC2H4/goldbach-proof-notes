import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert592 : marked (3993778818191,929874092850647754777106067) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert593 : marked (3998654114965,931009211336628072954276166) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert594 : marked (4002277046189,931852740745520079921686342) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert595 : marked (4013154334728,934385306837258464754414541) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert596 : marked (4015774771699,934995424863846459617609737) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert597 : marked (4021071430662,936228649379282927213718663) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert598 : marked (4026673254856,937532925711970381272916233) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert599 : marked (4033078662511,939024300899218382184218418) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert600 : marked (4035813009267,939660940614528165985600754) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert601 : marked (4042238533864,941156999642042372607770996) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert602 : marked (4046083998478,942052341643375497874389945) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert603 : marked (4055256735076,944188035809572744511978501) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert604 : marked (4060176734761,945333562503045946141542238) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert605 : marked (4066328329239,946765842204727851156732167) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert606 : marked (4067674118120,947079183096254877965119474) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert607 : marked (4073117830936,948346646255044967166605085) = true := by decide +kernel
def rows37 : List (Int × Int) := [(3993778818191,929874092850647754777106067),
  (3998654114965,931009211336628072954276166),
  (4002277046189,931852740745520079921686342),
  (4013154334728,934385306837258464754414541),
  (4015774771699,934995424863846459617609737),
  (4021071430662,936228649379282927213718663),
  (4026673254856,937532925711970381272916233),
  (4033078662511,939024300899218382184218418),
  (4035813009267,939660940614528165985600754),
  (4042238533864,941156999642042372607770996),
  (4046083998478,942052341643375497874389945),
  (4055256735076,944188035809572744511978501),
  (4060176734761,945333562503045946141542238),
  (4066328329239,946765842204727851156732167),
  (4067674118120,947079183096254877965119474),
  (4073117830936,948346646255044967166605085)]
theorem pass37 : rows37.all marked = true :=
  marked_cons cert592 <|
  marked_cons cert593 <|
  marked_cons cert594 <|
  marked_cons cert595 <|
  marked_cons cert596 <|
  marked_cons cert597 <|
  marked_cons cert598 <|
  marked_cons cert599 <|
  marked_cons cert600 <|
  marked_cons cert601 <|
  marked_cons cert602 <|
  marked_cons cert603 <|
  marked_cons cert604 <|
  marked_cons cert605 <|
  marked_cons cert606 <|
  marked_cons cert607 <|
  rfl
#print axioms pass37
end G018Zero
