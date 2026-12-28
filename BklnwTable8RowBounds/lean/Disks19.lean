import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert304 : marked (2360074081913,549497567562661378459984733) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert305 : marked (2366398174196,550970010039483889045657234) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert306 : marked (2371034858372,552049572200564892792576702) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert307 : marked (2378402444922,553764972119158814617149782) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert308 : marked (2387108551690,555792020561682508416573221) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert309 : marked (2391865038326,556899476406855351261964218) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert310 : marked (2394721976549,557564659172058528408523989) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert311 : marked (2402244946159,559316237028682163760935142) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert312 : marked (2406215946085,560240807497295668241793276) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert313 : marked (2416173398774,562559207616045851108137916) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert314 : marked (2423052525463,564160879110786117813879533) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert315 : marked (2424535048648,564506055938149835122245968) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert316 : marked (2433952759780,566698787682807956241512280) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert317 : marked (2438389333086,567731757901176937450334730) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert318 : marked (2443509781407,568923955179629368496753487) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert319 : marked (2448350895039,570051114782463592038527016) = true := by decide +kernel
def rows19 : List (Int × Int) := [(2360074081913,549497567562661378459984733),
  (2366398174196,550970010039483889045657234),
  (2371034858372,552049572200564892792576702),
  (2378402444922,553764972119158814617149782),
  (2387108551690,555792020561682508416573221),
  (2391865038326,556899476406855351261964218),
  (2394721976549,557564659172058528408523989),
  (2402244946159,559316237028682163760935142),
  (2406215946085,560240807497295668241793276),
  (2416173398774,562559207616045851108137916),
  (2423052525463,564160879110786117813879533),
  (2424535048648,564506055938149835122245968),
  (2433952759780,566698787682807956241512280),
  (2438389333086,567731757901176937450334730),
  (2443509781407,568923955179629368496753487),
  (2448350895039,570051114782463592038527016)]
theorem pass19 : rows19.all marked = true :=
  marked_cons cert304 <|
  marked_cons cert305 <|
  marked_cons cert306 <|
  marked_cons cert307 <|
  marked_cons cert308 <|
  marked_cons cert309 <|
  marked_cons cert310 <|
  marked_cons cert311 <|
  marked_cons cert312 <|
  marked_cons cert313 <|
  marked_cons cert314 <|
  marked_cons cert315 <|
  marked_cons cert316 <|
  marked_cons cert317 <|
  marked_cons cert318 <|
  marked_cons cert319 <|
  rfl
#print axioms pass19
end G018Zero
