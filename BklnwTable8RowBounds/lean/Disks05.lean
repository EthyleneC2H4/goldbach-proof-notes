import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert080 : marked (869703366087,202493594514140534277686660) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert081 : marked (876987962575,204189671803104554330716438) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert082 : marked (882163507255,205394697202163286025212379) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert083 : marked (892950582556,207906258887806209861501967) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert084 : marked (900124255243,209576509716856259852835644) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert085 : marked (909205331709,211690862595365307563907486) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert086 : marked (916322336319,213347919359712666190639122) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert087 : marked (921472540798,214547044783491423222944201) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert088 : marked (928441098284,216169538508263700265869563) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert089 : marked (940888161932,219067596349021378985677256) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert090 : marked (947963358154,220714918839314003369115592) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert091 : marked (951037638687,221430705554693338732097475) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert092 : marked (962102740168,224007000254604335211728875) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert093 : marked (966296021601,224983324669582287503782523) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert094 : marked (976767665590,227421444279679291310461436) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert095 : marked (984996689896,229337413305525348107760083) = true := by decide +kernel
def rows05 : List (Int × Int) := [(869703366087,202493594514140534277686660),
  (876987962575,204189671803104554330716438),
  (882163507255,205394697202163286025212379),
  (892950582556,207906258887806209861501967),
  (900124255243,209576509716856259852835644),
  (909205331709,211690862595365307563907486),
  (916322336319,213347919359712666190639122),
  (921472540798,214547044783491423222944201),
  (928441098284,216169538508263700265869563),
  (940888161932,219067596349021378985677256),
  (947963358154,220714918839314003369115592),
  (951037638687,221430705554693338732097475),
  (962102740168,224007000254604335211728875),
  (966296021601,224983324669582287503782523),
  (976767665590,227421444279679291310461436),
  (984996689896,229337413305525348107760083)]
theorem pass05 : rows05.all marked = true :=
  marked_cons cert080 <|
  marked_cons cert081 <|
  marked_cons cert082 <|
  marked_cons cert083 <|
  marked_cons cert084 <|
  marked_cons cert085 <|
  marked_cons cert086 <|
  marked_cons cert087 <|
  marked_cons cert088 <|
  marked_cons cert089 <|
  marked_cons cert090 <|
  marked_cons cert091 <|
  marked_cons cert092 <|
  marked_cons cert093 <|
  marked_cons cert094 <|
  marked_cons cert095 <|
  rfl
#print axioms pass05
end G018Zero
