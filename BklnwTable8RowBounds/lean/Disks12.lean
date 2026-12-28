import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert192 : marked (1657261667925,385861300845974229180561959) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert193 : marked (1663109649767,387222890222387980975948514) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert194 : marked (1670081404457,388846128354232254600809420) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert195 : marked (1681291076726,391456083563638045770578228) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert196 : marked (1684679804960,392245083339519096749015184) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert197 : marked (1689759293150,393427743844434025936698952) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert198 : marked (1699015489555,395582870010993720970877711) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert199 : marked (1702447100613,396381854222592186931999454) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert200 : marked (1709047958485,397918736209614243386981179) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert201 : marked (1717923008754,399985119876194899505917299) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert202 : marked (1725886345089,401839228600533216539911304) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert203 : marked (1730278761599,402861917763886114176315443) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert204 : marked (1736182297383,404236441800208004740227799) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert205 : marked (1740038944625,405134387459909927257486268) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert206 : marked (1750549042817,407581460386896182076309001) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert207 : marked (1756415045221,408947245502351112519634039) = true := by decide +kernel
def rows12 : List (Int × Int) := [(1657261667925,385861300845974229180561959),
  (1663109649767,387222890222387980975948514),
  (1670081404457,388846128354232254600809420),
  (1681291076726,391456083563638045770578228),
  (1684679804960,392245083339519096749015184),
  (1689759293150,393427743844434025936698952),
  (1699015489555,395582870010993720970877711),
  (1702447100613,396381854222592186931999454),
  (1709047958485,397918736209614243386981179),
  (1717923008754,399985119876194899505917299),
  (1725886345089,401839228600533216539911304),
  (1730278761599,402861917763886114176315443),
  (1736182297383,404236441800208004740227799),
  (1740038944625,405134387459909927257486268),
  (1750549042817,407581460386896182076309001),
  (1756415045221,408947245502351112519634039)]
theorem pass12 : rows12.all marked = true :=
  marked_cons cert192 <|
  marked_cons cert193 <|
  marked_cons cert194 <|
  marked_cons cert195 <|
  marked_cons cert196 <|
  marked_cons cert197 <|
  marked_cons cert198 <|
  marked_cons cert199 <|
  marked_cons cert200 <|
  marked_cons cert201 <|
  marked_cons cert202 <|
  marked_cons cert203 <|
  marked_cons cert204 <|
  marked_cons cert205 <|
  marked_cons cert206 <|
  marked_cons cert207 <|
  rfl
#print axioms pass12
end G018Zero
