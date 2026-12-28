import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert096 : marked (993211997662,231250188700499164773806186) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert097 : marked (996377588501,231987235253180248603771668) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert098 : marked (1003705528239,233693404178908300640704494) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert099 : marked (1015863831126,236524229665816205802475507) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert100 : marked (1021213602941,237769820480925204003236625) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert101 : marked (1028882941755,239555477573327628740268932) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert102 : marked (1035298249463,241049157796216586412837921) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert103 : marked (1042918011665,242823271934222600016826474) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert104 : marked (1048276526950,244070898497078158236816527) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert105 : marked (1061445290003,247136990074897499467550968) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert106 : marked (1065589933380,248101990060148459256762142) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert107 : marked (1071910834966,249573689644707209192329794) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert108 : marked (1078100991586,251014947795016001142954155) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert109 : marked (1086927316681,253069986747999477194599013) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert110 : marked (1096532021938,255306256454914022753086491) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert111 : marked (1101146780642,256380713694434477789358382) = true := by decide +kernel
def rows06 : List (Int × Int) := [(993211997662,231250188700499164773806186),
  (996377588501,231987235253180248603771668),
  (1003705528239,233693404178908300640704494),
  (1015863831126,236524229665816205802475507),
  (1021213602941,237769820480925204003236625),
  (1028882941755,239555477573327628740268932),
  (1035298249463,241049157796216586412837921),
  (1042918011665,242823271934222600016826474),
  (1048276526950,244070898497078158236816527),
  (1061445290003,247136990074897499467550968),
  (1065589933380,248101990060148459256762142),
  (1071910834966,249573689644707209192329794),
  (1078100991586,251014947795016001142954155),
  (1086927316681,253069986747999477194599013),
  (1096532021938,255306256454914022753086491),
  (1101146780642,256380713694434477789358382)]
theorem pass06 : rows06.all marked = true :=
  marked_cons cert096 <|
  marked_cons cert097 <|
  marked_cons cert098 <|
  marked_cons cert099 <|
  marked_cons cert100 <|
  marked_cons cert101 <|
  marked_cons cert102 <|
  marked_cons cert103 <|
  marked_cons cert104 <|
  marked_cons cert105 <|
  marked_cons cert106 <|
  marked_cons cert107 <|
  marked_cons cert108 <|
  marked_cons cert109 <|
  marked_cons cert110 <|
  marked_cons cert111 <|
  rfl
#print axioms pass06
end G018Zero
