import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert624 : marked (4166657770354,970125610556941175479215119) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert625 : marked (4170720298011,971071491486385727940251034) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert626 : marked (4179799299704,973185361294301194221649096) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert627 : marked (4182753024728,973873078992653597194232563) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert628 : marked (4186625178578,974774635065837429875303154) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert629 : marked (4192654742954,976178502420589609344187798) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert630 : marked (4195827433992,976917202117050622021417267) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert631 : marked (4203770844658,978766671535112974454023006) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert632 : marked (4211550443924,980578000639774418061338952) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert633 : marked (4214602510658,981288615301758969459364434) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert634 : marked (4219360775505,982396485168778978401410221) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert635 : marked (4224422784608,983575076006431328755533113) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert636 : marked (4231345639023,985186928655773435769528565) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert637 : marked (4235398311985,986130515110184526649373988) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert638 : marked (4238084785242,986756008407656035621777839) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert639 : marked (4247690969067,988992622370657406607366183) = true := by decide +kernel
def rows39 : List (Int × Int) := [(4166657770354,970125610556941175479215119),
  (4170720298011,971071491486385727940251034),
  (4179799299704,973185361294301194221649096),
  (4182753024728,973873078992653597194232563),
  (4186625178578,974774635065837429875303154),
  (4192654742954,976178502420589609344187798),
  (4195827433992,976917202117050622021417267),
  (4203770844658,978766671535112974454023006),
  (4211550443924,980578000639774418061338952),
  (4214602510658,981288615301758969459364434),
  (4219360775505,982396485168778978401410221),
  (4224422784608,983575076006431328755533113),
  (4231345639023,985186928655773435769528565),
  (4235398311985,986130515110184526649373988),
  (4238084785242,986756008407656035621777839),
  (4247690969067,988992622370657406607366183)]
theorem pass39 : rows39.all marked = true :=
  marked_cons cert624 <|
  marked_cons cert625 <|
  marked_cons cert626 <|
  marked_cons cert627 <|
  marked_cons cert628 <|
  marked_cons cert629 <|
  marked_cons cert630 <|
  marked_cons cert631 <|
  marked_cons cert632 <|
  marked_cons cert633 <|
  marked_cons cert634 <|
  marked_cons cert635 <|
  marked_cons cert636 <|
  marked_cons cert637 <|
  marked_cons cert638 <|
  marked_cons cert639 <|
  rfl
#print axioms pass39
end G018Zero
