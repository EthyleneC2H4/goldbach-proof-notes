import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert016 : marked (298699520903,69546401711173979252926857) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert017 : marked (309526085327,72067157674481907582522107) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert018 : marked (325149170706,75704690699083933168326916) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert019 : marked (331334565150,77144840068874805372682664) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert020 : marked (340751431062,79337375020249367922763592) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert021 : marked (356097374267,82910380854086030183164837) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert022 : marked (363936171161,84735492980517050105735311) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert023 : marked (375488695307,87425274613125229406531667) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert024 : marked (381432228223,88809111207634465423682348) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert025 : marked (397249682511,92491899270558484296259725) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert026 : marked (406524427176,94651344040519886966597925) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert027 : marked (411761238657,95870634228245309758741029) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert028 : marked (424476746991,98831194218193692233324420) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert029 : marked (435156856570,101317851005731391228785447) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert030 : marked (445497793643,103725538040478339416398408) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert031 : marked (452889797483,105446623052326094493670832) = true := by decide +kernel
def rows01 : List (Int × Int) := [(298699520903,69546401711173979252926857),
  (309526085327,72067157674481907582522107),
  (325149170706,75704690699083933168326916),
  (331334565150,77144840068874805372682664),
  (340751431062,79337375020249367922763592),
  (356097374267,82910380854086030183164837),
  (363936171161,84735492980517050105735311),
  (375488695307,87425274613125229406531667),
  (381432228223,88809111207634465423682348),
  (397249682511,92491899270558484296259725),
  (406524427176,94651344040519886966597925),
  (411761238657,95870634228245309758741029),
  (424476746991,98831194218193692233324420),
  (435156856570,101317851005731391228785447),
  (445497793643,103725538040478339416398408),
  (452889797483,105446623052326094493670832)]
theorem pass01 : rows01.all marked = true :=
  marked_cons cert016 <|
  marked_cons cert017 <|
  marked_cons cert018 <|
  marked_cons cert019 <|
  marked_cons cert020 <|
  marked_cons cert021 <|
  marked_cons cert022 <|
  marked_cons cert023 <|
  marked_cons cert024 <|
  marked_cons cert025 <|
  marked_cons cert026 <|
  marked_cons cert027 <|
  marked_cons cert028 <|
  marked_cons cert029 <|
  marked_cons cert030 <|
  marked_cons cert031 <|
  rfl
#print axioms pass01
end G018Zero
