import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert000 : marked (60708182221,14134725141734693790457251) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert001 : marked (90288972743,21022039638771554992628479) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert002 : marked (107420815351,25010857580145688763213790) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert003 : marked (130673847945,30424876125859513210311897) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert004 : marked (141455012411,32935061587739189690662368) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert005 : marked (161431405973,37586178158825671257217763) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert006 : marked (175744559951,40918719012147495187398126) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert007 : marked (186088362772,43327073280914999519496122) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert008 : marked (206180553074,48005150881167159727942472) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert009 : marked (213776982688,49773832477672302181916784) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert010 : marked (227505798405,52970321477714460644147296) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert011 : marked (242434787840,56446247697063394804367759) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert012 : marked (254893613105,59347044002602353079653648) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert013 : marked (261270499320,60831778524609809844259901) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert014 : marked (279656247245,65112544048081606660875054) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert015 : marked (288105592446,67079810529494173714478828) = true := by decide +kernel
def rows00 : List (Int × Int) := [(60708182221,14134725141734693790457251),
  (90288972743,21022039638771554992628479),
  (107420815351,25010857580145688763213790),
  (130673847945,30424876125859513210311897),
  (141455012411,32935061587739189690662368),
  (161431405973,37586178158825671257217763),
  (175744559951,40918719012147495187398126),
  (186088362772,43327073280914999519496122),
  (206180553074,48005150881167159727942472),
  (213776982688,49773832477672302181916784),
  (227505798405,52970321477714460644147296),
  (242434787840,56446247697063394804367759),
  (254893613105,59347044002602353079653648),
  (261270499320,60831778524609809844259901),
  (279656247245,65112544048081606660875054),
  (288105592446,67079810529494173714478828)]
theorem pass00 : rows00.all marked = true :=
  marked_cons cert000 <|
  marked_cons cert001 <|
  marked_cons cert002 <|
  marked_cons cert003 <|
  marked_cons cert004 <|
  marked_cons cert005 <|
  marked_cons cert006 <|
  marked_cons cert007 <|
  marked_cons cert008 <|
  marked_cons cert009 <|
  marked_cons cert010 <|
  marked_cons cert011 <|
  marked_cons cert012 <|
  marked_cons cert013 <|
  marked_cons cert014 <|
  marked_cons cert015 <|
  rfl
#print axioms pass00
end G018Zero
