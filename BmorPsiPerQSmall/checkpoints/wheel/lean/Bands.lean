import Sieve
import Seeds
/- Formal connection of each cached word to all of its prime flags.
   Written with OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def allR : List Nat := [1,7,11,13,17,19,23,29]
def Bands (k : Nat) (xs : List (Nat × Nat)) : Prop :=
  xs.map Prod.fst = allR ∧ ∀ x ∈ xs, PageSpec (offset k) x.1 x.2
abbrev Chart (k : Nat) := {xs : List (Nat × Nat) // Bands k xs}

def chart (k : Nat) {b : Nat} {l : List (List Template)} (hs : Ready 7 b l)
    (hb : 30*(offset k+Width) ≤ b^2)
    (z1 : Subtype (fun z => page (offset k) 1 l = z))
    (z7 : Subtype (fun z => page (offset k) 7 l = z))
    (z11 : Subtype (fun z => page (offset k) 11 l = z))
    (z13 : Subtype (fun z => page (offset k) 13 l = z))
    (z17 : Subtype (fun z => page (offset k) 17 l = z))
    (z19 : Subtype (fun z => page (offset k) 19 l = z))
    (z23 : Subtype (fun z => page (offset k) 23 l = z))
    (z29 : Subtype (fun z => page (offset k) 29 l = z))
    : Chart k := by
  refine ⟨[(1, z1.val),(7, z7.val),(11, z11.val),(13, z13.val),(17, z17.val),(19, z19.val),(23, z23.val),(29, z29.val)], rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change PageSpec _ 1 z1.val
    rw [← z1.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 7 z7.val
    rw [← z7.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 11 z11.val
    rw [← z11.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 13 z13.val
    rw [← z13.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 17 z17.val
    rw [← z17.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 19 z19.val
    rw [← z19.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 23 z23.val
    rw [← z23.property]
    exact page_at hs hb (by unfold wheel; decide)
  · change PageSpec _ 29 z29.val
    rw [← z29.property]
    exact page_at hs hb (by unfold wheel; decide)

theorem seeds1 : Ready 7 740 packs1 :=
  batch00.ready
theorem seeds2 : Ready 7 1638 packs2 :=
  seeds1.append batch01.ready
theorem seeds3 : Ready 7 2672 packs3 :=
  seeds2.append batch02.ready
theorem seeds4 : Ready 7 3692 packs4 :=
  seeds3.append batch03.ready
theorem seeds5 : Ready 7 4788 packs5 :=
  seeds4.append batch04.ready
theorem seeds6 : Ready 7 5862 packs6 :=
  seeds5.append batch05.ready
theorem seeds7 : Ready 7 6992 packs7 :=
  seeds6.append batch06.ready
theorem seeds8 : Ready 7 8180 packs8 :=
  seeds7.append batch07.ready
theorem seeds9 : Ready 7 9338 packs9 :=
  seeds8.append batch08.ready
theorem seeds10 : Ready 7 10488 packs10 :=
  seeds9.append batch09.ready
theorem seeds11 : Ready 7 11780 packs11 :=
  seeds10.append batch10.ready
theorem seeds12 : Ready 7 12920 packs12 :=
  seeds11.append batch11.ready
theorem seeds13 : Ready 7 14160 packs13 :=
  seeds12.append batch12.ready
theorem seeds14 : Ready 7 15362 packs14 :=
  seeds13.append batch13.ready
theorem seeds15 : Ready 7 16632 packs15 :=
  seeds14.append batch14.ready
theorem seeds16 : Ready 7 17904 packs16 :=
  seeds15.append batch15.ready
theorem seeds17 : Ready 7 19214 packs17 :=
  seeds16.append batch16.ready
theorem seeds18 : Ready 7 20412 packs18 :=
  seeds17.append batch17.ready
theorem seeds19 : Ready 7 21702 packs19 :=
  seeds18.append batch18.ready
theorem seeds20 : Ready 7 22974 packs20 :=
  seeds19.append batch19.ready
theorem seeds21 : Ready 7 24180 packs21 :=
  seeds20.append batch20.ready
theorem seeds22 : Ready 7 25602 packs22 :=
  seeds21.append batch21.ready
theorem seeds23 : Ready 7 26864 packs23 :=
  seeds22.append batch22.ready
theorem seeds24 : Ready 7 28212 packs24 :=
  seeds23.append batch23.ready
theorem seeds25 : Ready 7 29484 packs25 :=
  seeds24.append batch24.ready
theorem seeds26 : Ready 7 30882 packs26 :=
  seeds25.append batch25.ready
theorem seeds27 : Ready 7 32252 packs27 :=
  seeds26.append batch26.ready
theorem seeds28 : Ready 7 33504 packs28 :=
  seeds27.append batch27.ready
theorem seeds29 : Ready 7 34782 packs29 :=
  seeds28.append batch28.ready
theorem seeds30 : Ready 7 36210 packs30 :=
  seeds29.append batch29.ready
theorem seeds31 : Ready 7 37512 packs31 :=
  seeds30.append batch30.ready
theorem seeds32 : Ready 7 38918 packs32 :=
  seeds31.append batch31.ready
theorem seeds33 : Ready 7 40242 packs33 :=
  seeds32.append batch32.ready
theorem seeds34 : Ready 7 41628 packs34 :=
  seeds33.append batch33.ready
theorem seeds35 : Ready 7 42864 packs35 :=
  seeds34.append batch34.ready
theorem seeds36 : Ready 7 44282 packs36 :=
  seeds35.append batch35.ready
theorem seeds37 : Ready 7 45752 packs37 :=
  seeds36.append batch36.ready
theorem seeds38 : Ready 7 47162 packs38 :=
  seeds37.append batch37.ready
theorem seeds39 : Ready 7 48542 packs39 :=
  seeds38.append batch38.ready
theorem seeds40 : Ready 7 49892 packs40 :=
  seeds39.append batch39.ready
theorem seeds41 : Ready 7 51342 packs41 :=
  seeds40.append batch40.ready
theorem seeds42 : Ready 7 52698 packs42 :=
  seeds41.append batch41.ready
theorem seeds43 : Ready 7 54084 packs43 :=
  seeds42.append batch42.ready
theorem seeds44 : Ready 7 55530 packs44 :=
  seeds43.append batch43.ready
theorem seeds45 : Ready 7 56828 packs45 :=
  seeds44.append batch44.ready
theorem seeds46 : Ready 7 58172 packs46 :=
  seeds45.append batch45.ready
theorem seeds47 : Ready 7 59540 packs47 :=
  seeds46.append batch46.ready
theorem seeds48 : Ready 7 61008 packs48 :=
  seeds47.append batch47.ready
theorem seeds49 : Ready 7 62498 packs49 :=
  seeds48.append batch48.ready
theorem seeds50 : Ready 7 63842 packs50 :=
  seeds49.append batch49.ready
theorem seeds51 : Ready 7 65394 packs51 :=
  seeds50.append batch50.ready
theorem seeds52 : Ready 7 66822 packs52 :=
  seeds51.append batch51.ready
theorem seeds53 : Ready 7 68172 packs53 :=
  seeds52.append batch52.ready
theorem seeds54 : Ready 7 69762 packs54 :=
  seeds53.append batch53.ready
theorem seeds55 : Ready 7 71144 packs55 :=
  seeds54.append batch54.ready
theorem seeds56 : Ready 7 72494 packs56 :=
  seeds55.append batch55.ready
theorem seeds57 : Ready 7 73962 packs57 :=
  seeds56.append batch56.ready
theorem seeds58 : Ready 7 75378 packs58 :=
  seeds57.append batch57.ready
theorem seeds59 : Ready 7 76838 packs59 :=
  seeds58.append batch58.ready
theorem seeds60 : Ready 7 78234 packs60 :=
  seeds59.append batch59.ready
theorem seeds61 : Ready 7 79758 packs61 :=
  seeds60.append batch60.ready
theorem seeds62 : Ready 7 81098 packs62 :=
  seeds61.append batch61.ready
theorem seeds63 : Ready 7 82530 packs63 :=
  seeds62.append batch62.ready
theorem seeds64 : Ready 7 84060 packs64 :=
  seeds63.append batch63.ready
theorem seeds65 : Ready 7 85518 packs65 :=
  seeds64.append batch64.ready
theorem seeds66 : Ready 7 87012 packs66 :=
  seeds65.append batch65.ready
theorem seeds67 : Ready 7 88524 packs67 :=
  seeds66.append batch66.ready
theorem seeds68 : Ready 7 89924 packs68 :=
  seeds67.append batch67.ready
theorem seeds69 : Ready 7 91374 packs69 :=
  seeds68.append batch68.ready
theorem seeds70 : Ready 7 92780 packs70 :=
  seeds69.append batch69.ready
theorem seeds71 : Ready 7 94262 packs71 :=
  seeds70.append batch70.ready
theorem seeds72 : Ready 7 95630 packs72 :=
  seeds71.append batch71.ready
theorem seeds73 : Ready 7 97152 packs73 :=
  seeds72.append batch72.ready
theorem seeds74 : Ready 7 98712 packs74 :=
  seeds73.append batch73.ready
theorem seeds75 : Ready 7 100101 packs75 :=
  seeds74.append batch74.ready
end
end G018Wheel
#print axioms G018Wheel.chart
#print axioms G018Wheel.seeds75
