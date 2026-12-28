import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert496 : marked (3470985615353,808151814935993747392355858) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert497 : marked (3475478015541,809197783363300710387719604) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert498 : marked (3479274859071,810081804886407099891524729) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert499 : marked (3484010292272,811184358846506260337884327) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert500 : marked (3490825329664,812771108389109342719801288) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert501 : marked (3496300576386,814045913607510993501967600) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert502 : marked (3499842318166,814870539625872567784019686) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert503 : marked (3507818923219,816727737714394716316502574) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert504 : marked (3514918208459,818380668866361676511586775) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert505 : marked (3518457146855,819204642170823862605824038) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert506 : marked (3524973712927,820721898443869287466431021) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert507 : marked (3529232412186,821713454133379401809876034) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert508 : marked (3531312479278,822197757493404277143581855) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert509 : marked (3541313466870,824526293871629748163766484) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert510 : marked (3547811724493,826039287376574383548014163) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert511 : marked (3551533414920,826905810954080771979664450) = true := by decide +kernel
def rows31 : List (Int × Int) := [(3470985615353,808151814935993747392355858),
  (3475478015541,809197783363300710387719604),
  (3479274859071,810081804886407099891524729),
  (3484010292272,811184358846506260337884327),
  (3490825329664,812771108389109342719801288),
  (3496300576386,814045913607510993501967600),
  (3499842318166,814870539625872567784019686),
  (3507818923219,816727737714394716316502574),
  (3514918208459,818380668866361676511586775),
  (3518457146855,819204642170823862605824038),
  (3524973712927,820721898443869287466431021),
  (3529232412186,821713454133379401809876034),
  (3531312479278,822197757493404277143581855),
  (3541313466870,824526293871629748163766484),
  (3547811724493,826039287376574383548014163),
  (3551533414920,826905810954080771979664450)]
theorem pass31 : rows31.all marked = true :=
  marked_cons cert496 <|
  marked_cons cert497 <|
  marked_cons cert498 <|
  marked_cons cert499 <|
  marked_cons cert500 <|
  marked_cons cert501 <|
  marked_cons cert502 <|
  marked_cons cert503 <|
  marked_cons cert504 <|
  marked_cons cert505 <|
  marked_cons cert506 <|
  marked_cons cert507 <|
  marked_cons cert508 <|
  marked_cons cert509 <|
  marked_cons cert510 <|
  marked_cons cert511 <|
  rfl
#print axioms pass31
end G018Zero
