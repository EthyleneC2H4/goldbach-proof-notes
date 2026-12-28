import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert032 : marked (460285680194,107168611184276407515123351) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert033 : marked (476868224047,111029535543169674524656450) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert034 : marked (480498002416,111874659176992637085612078) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert035 : marked (491001610103,114320220915452712765890937) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert036 : marked (499189790900,116226680320857554382160804) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert037 : marked (510202527475,118790782865976217322979139) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert038 : marked (521280717596,121370125002420645918945532) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert039 : marked (528052610962,122946829293552588200817460) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert040 : marked (533678971995,124256818554345767184732007) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert041 : marked (547679986957,127516683879596495124279323) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert042 : marked (556536296796,129578704199956050985768033) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert043 : marked (563017335148,131087688530932656723566372) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert044 : marked (573368415376,133497737202997586450130492) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert045 : marked (578774802313,134756509753373871331326064) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert046 : marked (593203883677,138116042054533443200191555) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert047 : marked (600162447516,139736208952121388950450046) = true := by decide +kernel
def rows02 : List (Int × Int) := [(460285680194,107168611184276407515123351),
  (476868224047,111029535543169674524656450),
  (480498002416,111874659176992637085612078),
  (491001610103,114320220915452712765890937),
  (499189790900,116226680320857554382160804),
  (510202527475,118790782865976217322979139),
  (521280717596,121370125002420645918945532),
  (528052610962,122946829293552588200817460),
  (533678971995,124256818554345767184732007),
  (547679986957,127516683879596495124279323),
  (556536296796,129578704199956050985768033),
  (563017335148,131087688530932656723566372),
  (573368415376,133497737202997586450130492),
  (578774802313,134756509753373871331326064),
  (593203883677,138116042054533443200191555),
  (600162447516,139736208952121388950450046)]
theorem pass02 : rows02.all marked = true :=
  marked_cons cert032 <|
  marked_cons cert033 <|
  marked_cons cert034 <|
  marked_cons cert035 <|
  marked_cons cert036 <|
  marked_cons cert037 <|
  marked_cons cert038 <|
  marked_cons cert039 <|
  marked_cons cert040 <|
  marked_cons cert041 <|
  marked_cons cert042 <|
  marked_cons cert043 <|
  marked_cons cert044 <|
  marked_cons cert045 <|
  marked_cons cert046 <|
  marked_cons cert047 <|
  rfl
#print axioms pass02
end G018Zero
