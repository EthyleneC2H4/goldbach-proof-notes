import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert112 : marked (1110723380020,258610439491531368208983058) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert113 : marked (1116152079088,259874406989678000350672844) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert114 : marked (1120149308577,260805084504596870185931233) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert115 : marked (1132041254400,263573893904870132233081588) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert116 : marked (1140562288843,265557851838876320292477308) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert117 : marked (1145102593015,266614973781501072495720112) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert118 : marked (1150715863162,267921915082824059440378967) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert119 : marked (1159514249444,269970449023997602594693505) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert120 : marked (1166058090039,271494055641644999018179416) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert121 : marked (1174500078241,273459609188403287045714250) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert122 : marked (1183639268115,275587492649343841248740702) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert123 : marked (1187352511528,276452049503132938679887343) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert124 : marked (1195077843548,278250743529841954492748276) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert125 : marked (1199280500821,279229250927745189228409880) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert126 : marked (1213178430176,282465114765052096233027201) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert127 : marked (1216382780585,283211185733233867420493837) = true := by decide +kernel
def rows07 : List (Int × Int) := [(1110723380020,258610439491531368208983058),
  (1116152079088,259874406989678000350672844),
  (1120149308577,260805084504596870185931233),
  (1132041254400,263573893904870132233081588),
  (1140562288843,265557851838876320292477308),
  (1145102593015,266614973781501072495720112),
  (1150715863162,267921915082824059440378967),
  (1159514249444,269970449023997602594693505),
  (1166058090039,271494055641644999018179416),
  (1174500078241,273459609188403287045714250),
  (1183639268115,275587492649343841248740702),
  (1187352511528,276452049503132938679887343),
  (1195077843548,278250743529841954492748276),
  (1199280500821,279229250927745189228409880),
  (1213178430176,282465114765052096233027201),
  (1216382780585,283211185733233867420493837)]
theorem pass07 : rows07.all marked = true :=
  marked_cons cert112 <|
  marked_cons cert113 <|
  marked_cons cert114 <|
  marked_cons cert115 <|
  marked_cons cert116 <|
  marked_cons cert117 <|
  marked_cons cert118 <|
  marked_cons cert119 <|
  marked_cons cert120 <|
  marked_cons cert121 <|
  marked_cons cert122 <|
  marked_cons cert123 <|
  marked_cons cert124 <|
  marked_cons cert125 <|
  marked_cons cert126 <|
  marked_cons cert127 <|
  rfl
#print axioms pass07
end G018Zero
