import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert224 : marked (1863540003462,433889218480927225302946611) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert225 : marked (1873297258418,436161006432646984071801518) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert226 : marked (1879399082958,437581698167668581154013167) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert227 : marked (1883866022843,438621738656272196290915010) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert228 : marked (1889435322217,439918442214370656410221790) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert229 : marked (1897014895761,441683199201189023874204436) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert230 : marked (1902260541619,442904546302609449469723102) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert231 : marked (1908337018292,444319336277559155920305743) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert232 : marked (1919251760351,446860622696429522528860875) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert233 : marked (1921747486381,447441704194493290065526925) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert234 : marked (1929078314763,449148545685023304753023503) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert235 : marked (1933280511174,450126945780313524030045762) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert236 : marked (1938762447079,451403308445388795462113224) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert237 : marked (1949858191697,453986737806677916038366810) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert238 : marked (1954101387294,454974683768616788875309438) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert239 : marked (1959915668865,456328426689246051224499830) = true := by decide +kernel
def rows14 : List (Int × Int) := [(1863540003462,433889218480927225302946611),
  (1873297258418,436161006432646984071801518),
  (1879399082958,437581698167668581154013167),
  (1883866022843,438621738656272196290915010),
  (1889435322217,439918442214370656410221790),
  (1897014895761,441683199201189023874204436),
  (1902260541619,442904546302609449469723102),
  (1908337018292,444319336277559155920305743),
  (1919251760351,446860622696429522528860875),
  (1921747486381,447441704194493290065526925),
  (1929078314763,449148545685023304753023503),
  (1933280511174,450126945780313524030045762),
  (1938762447079,451403308445388795462113224),
  (1949858191697,453986737806677916038366810),
  (1954101387294,454974683768616788875309438),
  (1959915668865,456328426689246051224499830)]
theorem pass14 : rows14.all marked = true :=
  marked_cons cert224 <|
  marked_cons cert225 <|
  marked_cons cert226 <|
  marked_cons cert227 <|
  marked_cons cert228 <|
  marked_cons cert229 <|
  marked_cons cert230 <|
  marked_cons cert231 <|
  marked_cons cert232 <|
  marked_cons cert233 <|
  marked_cons cert234 <|
  marked_cons cert235 <|
  marked_cons cert236 <|
  marked_cons cert237 <|
  marked_cons cert238 <|
  marked_cons cert239 <|
  rfl
#print axioms pass14
end G018Zero
