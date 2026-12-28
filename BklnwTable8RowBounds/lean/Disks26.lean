import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert416 : marked (3016043473168,702227343145760500119435319) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert417 : marked (3023802315051,704033839295525309322653072) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert418 : marked (3028492310500,705125813954619227666867479) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert419 : marked (3033039997300,706184654799517919025810985) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert420 : marked (3041992496219,708269070885109899995269028) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert421 : marked (3046117888264,709229588570284300709034693) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert422 : marked (3054281270797,711130274179685431565474856) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert423 : marked (3057588463195,711900289914375312038915079) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert424 : marked (3061235292248,712749383470101290254610574) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert425 : marked (3066962151606,714082771820669393076924527) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert426 : marked (3075679323030,716112396454052110148182026) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert427 : marked (3081564172324,717482569703100190714441897) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert428 : marked (3086976762448,718742786545485893988449182) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert429 : marked (3091075511771,719697100988365665132690960) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert430 : marked (3098179650660,721351162218536417128386158) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert431 : marked (3102158262506,722277504975674237340376143) = true := by decide +kernel
def rows26 : List (Int × Int) := [(3016043473168,702227343145760500119435319),
  (3023802315051,704033839295525309322653072),
  (3028492310500,705125813954619227666867479),
  (3033039997300,706184654799517919025810985),
  (3041992496219,708269070885109899995269028),
  (3046117888264,709229588570284300709034693),
  (3054281270797,711130274179685431565474856),
  (3057588463195,711900289914375312038915079),
  (3061235292248,712749383470101290254610574),
  (3066962151606,714082771820669393076924527),
  (3075679323030,716112396454052110148182026),
  (3081564172324,717482569703100190714441897),
  (3086976762448,718742786545485893988449182),
  (3091075511771,719697100988365665132690960),
  (3098179650660,721351162218536417128386158),
  (3102158262506,722277504975674237340376143)]
theorem pass26 : rows26.all marked = true :=
  marked_cons cert416 <|
  marked_cons cert417 <|
  marked_cons cert418 <|
  marked_cons cert419 <|
  marked_cons cert420 <|
  marked_cons cert421 <|
  marked_cons cert422 <|
  marked_cons cert423 <|
  marked_cons cert424 <|
  marked_cons cert425 <|
  marked_cons cert426 <|
  marked_cons cert427 <|
  marked_cons cert428 <|
  marked_cons cert429 <|
  marked_cons cert430 <|
  marked_cons cert431 <|
  rfl
#print axioms pass26
end G018Zero
