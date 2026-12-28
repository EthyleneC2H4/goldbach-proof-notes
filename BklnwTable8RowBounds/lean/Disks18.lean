import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert288 : marked (2267328876116,527903641601272345229617268) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert289 : marked (2269487407498,528406213852292658941608896) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert290 : marked (2275500415256,529806226318706900798163983) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert291 : marked (2280056050839,530866917883961089644387434) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert292 : marked (2287878325072,532688183028293730505126445) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert293 : marked (2292566057358,533779630753768732565482546) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert294 : marked (2300660710590,535664314075873224617046123) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert295 : marked (2306697050932,537069759083122327588389737) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert296 : marked (2312532911160,538428526176247962843500955) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert297 : marked (2320197882454,540213166376228133383645668) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert298 : marked (2321994140303,540631390247295117360128077) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert299 : marked (2327217021856,541847437121201281547119113) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert300 : marked (2337853306415,544323890101005262903121308) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert301 : marked (2343492354297,545636833248934818254855439) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert302 : marked (2349393977844,547010912058122292463655881) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert303 : marked (2353348359844,547931613364489338310451159) = true := by decide +kernel
def rows18 : List (Int × Int) := [(2267328876116,527903641601272345229617268),
  (2269487407498,528406213852292658941608896),
  (2275500415256,529806226318706900798163983),
  (2280056050839,530866917883961089644387434),
  (2287878325072,532688183028293730505126445),
  (2292566057358,533779630753768732565482546),
  (2300660710590,535664314075873224617046123),
  (2306697050932,537069759083122327588389737),
  (2312532911160,538428526176247962843500955),
  (2320197882454,540213166376228133383645668),
  (2321994140303,540631390247295117360128077),
  (2327217021856,541847437121201281547119113),
  (2337853306415,544323890101005262903121308),
  (2343492354297,545636833248934818254855439),
  (2349393977844,547010912058122292463655881),
  (2353348359844,547931613364489338310451159)]
theorem pass18 : rows18.all marked = true :=
  marked_cons cert288 <|
  marked_cons cert289 <|
  marked_cons cert290 <|
  marked_cons cert291 <|
  marked_cons cert292 <|
  marked_cons cert293 <|
  marked_cons cert294 <|
  marked_cons cert295 <|
  marked_cons cert296 <|
  marked_cons cert297 <|
  marked_cons cert298 <|
  marked_cons cert299 <|
  marked_cons cert300 <|
  marked_cons cert301 <|
  marked_cons cert302 <|
  marked_cons cert303 <|
  rfl
#print axioms pass18
end G018Zero
