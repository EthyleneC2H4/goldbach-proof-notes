import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert208 : marked (1763143642739,410513869193366638646769105) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert209 : marked (1769407417078,411972267804278750664640298) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert210 : marked (1774949936076,413262736070185046886257059) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert211 : marked (1782492215123,415018809755155115646319211) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert212 : marked (1784366561361,415455214996294598857128782) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert213 : marked (1796961513414,418387705789534779226045723) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert214 : marked (1803290830747,419861364818152323687852309) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert215 : marked (1806651482913,420643827625041786267974652) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert216 : marked (1812805666105,422076710058826759629840665) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert217 : marked (1819848852273,423716579627481818610562874) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert218 : marked (1825661243828,425069882494461347614374692) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert219 : marked (1834847932298,427208825084074580528142933) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert220 : marked (1838795389463,428127914076616682110305068) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert221 : marked (1848247888154,430328745430938636669926981) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert222 : marked (1852425007989,431301306930703592019505121) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert223 : marked (1856021333587,432138641734588568306253249) = true := by decide +kernel
def rows13 : List (Int × Int) := [(1763143642739,410513869193366638646769105),
  (1769407417078,411972267804278750664640298),
  (1774949936076,413262736070185046886257059),
  (1782492215123,415018809755155115646319211),
  (1784366561361,415455214996294598857128782),
  (1796961513414,418387705789534779226045723),
  (1803290830747,419861364818152323687852309),
  (1806651482913,420643827625041786267974652),
  (1812805666105,422076710058826759629840665),
  (1819848852273,423716579627481818610562874),
  (1825661243828,425069882494461347614374692),
  (1834847932298,427208825084074580528142933),
  (1838795389463,428127914076616682110305068),
  (1848247888154,430328745430938636669926981),
  (1852425007989,431301306930703592019505121),
  (1856021333587,432138641734588568306253249)]
theorem pass13 : rows13.all marked = true :=
  marked_cons cert208 <|
  marked_cons cert209 <|
  marked_cons cert210 <|
  marked_cons cert211 <|
  marked_cons cert212 <|
  marked_cons cert213 <|
  marked_cons cert214 <|
  marked_cons cert215 <|
  marked_cons cert216 <|
  marked_cons cert217 <|
  marked_cons cert218 <|
  marked_cons cert219 <|
  marked_cons cert220 <|
  marked_cons cert221 <|
  marked_cons cert222 <|
  marked_cons cert223 <|
  rfl
#print axioms pass13
end G018Zero
