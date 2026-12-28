import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert384 : marked (2833234644807,659663845972964107831165182) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert385 : marked (2837756758416,660716732595279270052158881) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert386 : marked (2844542178974,662296586431100410644378266) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert387 : marked (2852908853525,664244604652273013449890257) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert388 : marked (2857625408125,665342763095599040542788169) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert389 : marked (2862660761678,666515147704172960548775095) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert390 : marked (2865380967147,667148494894555429941069213) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert391 : marked (2873229392496,668975848820235131406192279) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert392 : marked (2879017876196,670323585205862584034429553) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert393 : marked (2888185906421,672458183584169734181365086) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert394 : marked (2890700157521,673043578286147645770131040) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert395 : marked (2896336526959,674355897810123167896156320) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert396 : marked (2903997788919,676139674363626748203178135) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert397 : marked (2908681477836,677230180668763973247854799) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert398 : marked (2911130743399,677800444746221334918938757) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert399 : marked (2919470509616,679742197882528217719525938) = true := by decide +kernel
def rows24 : List (Int × Int) := [(2833234644807,659663845972964107831165182),
  (2837756758416,660716732595279270052158881),
  (2844542178974,662296586431100410644378266),
  (2852908853525,664244604652273013449890257),
  (2857625408125,665342763095599040542788169),
  (2862660761678,666515147704172960548775095),
  (2865380967147,667148494894555429941069213),
  (2873229392496,668975848820235131406192279),
  (2879017876196,670323585205862584034429553),
  (2888185906421,672458183584169734181365086),
  (2890700157521,673043578286147645770131040),
  (2896336526959,674355897810123167896156320),
  (2903997788919,676139674363626748203178135),
  (2908681477836,677230180668763973247854799),
  (2911130743399,677800444746221334918938757),
  (2919470509616,679742197882528217719525938)]
theorem pass24 : rows24.all marked = true :=
  marked_cons cert384 <|
  marked_cons cert385 <|
  marked_cons cert386 <|
  marked_cons cert387 <|
  marked_cons cert388 <|
  marked_cons cert389 <|
  marked_cons cert390 <|
  marked_cons cert391 <|
  marked_cons cert392 <|
  marked_cons cert393 <|
  marked_cons cert394 <|
  marked_cons cert395 <|
  marked_cons cert396 <|
  marked_cons cert397 <|
  marked_cons cert398 <|
  marked_cons cert399 <|
  rfl
#print axioms pass24
end G018Zero
