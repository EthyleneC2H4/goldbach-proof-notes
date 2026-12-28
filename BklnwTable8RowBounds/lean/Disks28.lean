import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert448 : marked (3201232354357,745344989550611874325640548) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert449 : marked (3206190105324,746499305899432329509605006) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert450 : marked (3211237798817,747674563624269528359569367) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert451 : marked (3213678159896,748242754465084547868503294) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert452 : marked (3224042757353,750655950362124299866807438) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert453 : marked (3225376047076,750966381066650837268458419) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert454 : marked (3233627712194,752887621567202374749507705) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert455 : marked (3239789911817,754322370471712672685103086) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert456 : marked (3246305113083,755839308976037829872792440) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert457 : marked (3250294877700,756768248439950930720133210) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert458 : marked (3256022134154,758101729246412583411489768) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert459 : marked (3259451704102,758900238224892374767435392) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert460 : marked (3265387901919,760282366983512064531869600) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert461 : marked (3275771699465,762700033249691054728068999) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert462 : marked (3279607246664,763593066172837222996973247) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert463 : marked (3282675814187,764307522724180221736251225) = true := by decide +kernel
def rows28 : List (Int × Int) := [(3201232354357,745344989550611874325640548),
  (3206190105324,746499305899432329509605006),
  (3211237798817,747674563624269528359569367),
  (3213678159896,748242754465084547868503294),
  (3224042757353,750655950362124299866807438),
  (3225376047076,750966381066650837268458419),
  (3233627712194,752887621567202374749507705),
  (3239789911817,754322370471712672685103086),
  (3246305113083,755839308976037829872792440),
  (3250294877700,756768248439950930720133210),
  (3256022134154,758101729246412583411489768),
  (3259451704102,758900238224892374767435392),
  (3265387901919,760282366983512064531869600),
  (3275771699465,762700033249691054728068999),
  (3279607246664,763593066172837222996973247),
  (3282675814187,764307522724180221736251225)]
theorem pass28 : rows28.all marked = true :=
  marked_cons cert448 <|
  marked_cons cert449 <|
  marked_cons cert450 <|
  marked_cons cert451 <|
  marked_cons cert452 <|
  marked_cons cert453 <|
  marked_cons cert454 <|
  marked_cons cert455 <|
  marked_cons cert456 <|
  marked_cons cert457 <|
  marked_cons cert458 <|
  marked_cons cert459 <|
  marked_cons cert460 <|
  marked_cons cert461 <|
  marked_cons cert462 <|
  marked_cons cert463 <|
  rfl
#print axioms pass28
end G018Zero
