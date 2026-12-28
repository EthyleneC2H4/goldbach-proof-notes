import Verdict
namespace G018Zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert368 : marked (2739869219831,637925513980822581093428839) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert369 : marked (2744174599356,638927938266856770193772690) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert370 : marked (2751763189820,640694794668825667623187538) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert371 : marked (2757134926878,641945499665705294545378538) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert372 : marked (2762861768048,643278883781397889361143362) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert373 : marked (2770213439724,644990578229748002512443712) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert374 : marked (2776044344731,646348191595501592033880941) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert375 : marked (2782115544753,647761753004288883793766808) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert376 : marked (2786516373906,648786400888782440771080133) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert377 : marked (2792577081528,650197519345256459083253897) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert378 : marked (2794600717844,650668683891395982530560633) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert379 : marked (2807403533089,653649571605394691902086864) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert380 : marked (2810205350628,654301920586319342275470616) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert381 : marked (2816250699358,655709463022355636316026742) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert382 : marked (2821639258001,656964084599460617422869896) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cert383 : marked (2826842738952,658175614418605399744879807) = true := by decide +kernel
def rows23 : List (Int × Int) := [(2739869219831,637925513980822581093428839),
  (2744174599356,638927938266856770193772690),
  (2751763189820,640694794668825667623187538),
  (2757134926878,641945499665705294545378538),
  (2762861768048,643278883781397889361143362),
  (2770213439724,644990578229748002512443712),
  (2776044344731,646348191595501592033880941),
  (2782115544753,647761753004288883793766808),
  (2786516373906,648786400888782440771080133),
  (2792577081528,650197519345256459083253897),
  (2794600717844,650668683891395982530560633),
  (2807403533089,653649571605394691902086864),
  (2810205350628,654301920586319342275470616),
  (2816250699358,655709463022355636316026742),
  (2821639258001,656964084599460617422869896),
  (2826842738952,658175614418605399744879807)]
theorem pass23 : rows23.all marked = true :=
  marked_cons cert368 <|
  marked_cons cert369 <|
  marked_cons cert370 <|
  marked_cons cert371 <|
  marked_cons cert372 <|
  marked_cons cert373 <|
  marked_cons cert374 <|
  marked_cons cert375 <|
  marked_cons cert376 <|
  marked_cons cert377 <|
  marked_cons cert378 <|
  marked_cons cert379 <|
  marked_cons cert380 <|
  marked_cons cert381 <|
  marked_cons cert382 <|
  marked_cons cert383 <|
  rfl
#print axioms pass23
end G018Zero
