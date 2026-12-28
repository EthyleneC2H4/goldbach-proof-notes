import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert064 : marked (744796878100,173411536519591552959846118) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert065 : marked (750563537431,174754191523365725813378762) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert066 : marked (757810189967,176441434297710418888892641) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert067 : marked (766125132743,178377407776099977285830935) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert068 : marked (772735414878,179916484020256996139340036) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert069 : marked (782573443190,182207078484366461915407037) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert070 : marked (794029793274,184874467848387508800960646) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert071 : marked (797140706073,185598783677707471466527704) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert072 : marked (804142099361,187228922583501851991641540) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert073 : marked (813536206761,189416158656016937084852289) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert074 : marked (824748209029,192026656360713786547283631) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert075 : marked (829271111284,193079726603845704047402205) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert076 : marked (838658492779,195265396679529235321463187) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert077 : marked (845578050858,196876481840958316948622263) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert078 : marked (850469279166,198015309676251912424919918) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert079 : marked (864425527435,201264751943703788733016133) = true := by decide +kernel
def rows04 : List (Int × Int) := [(744796878100,173411536519591552959846118),
  (750563537431,174754191523365725813378762),
  (757810189967,176441434297710418888892641),
  (766125132743,178377407776099977285830935),
  (772735414878,179916484020256996139340036),
  (782573443190,182207078484366461915407037),
  (794029793274,184874467848387508800960646),
  (797140706073,185598783677707471466527704),
  (804142099361,187228922583501851991641540),
  (813536206761,189416158656016937084852289),
  (824748209029,192026656360713786547283631),
  (829271111284,193079726603845704047402205),
  (838658492779,195265396679529235321463187),
  (845578050858,196876481840958316948622263),
  (850469279166,198015309676251912424919918),
  (864425527435,201264751943703788733016133)]
theorem pass04 : rows04.all marked = true :=
  marked_cons cert064 <|
  marked_cons cert065 <|
  marked_cons cert066 <|
  marked_cons cert067 <|
  marked_cons cert068 <|
  marked_cons cert069 <|
  marked_cons cert070 <|
  marked_cons cert071 <|
  marked_cons cert072 <|
  marked_cons cert073 <|
  marked_cons cert074 <|
  marked_cons cert075 <|
  marked_cons cert076 <|
  marked_cons cert077 <|
  marked_cons cert078 <|
  marked_cons cert079 <|
  rfl
#print axioms pass04
end G018Zero
