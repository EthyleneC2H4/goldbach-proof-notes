import Cases

/- Strict evaluation wrappers. The specification they implement is in Tally. -/
namespace G018Wheel
noncomputable section

def withBank {α : Type} (e : Nat) : Nat → (List (Nat × Nat) → α) → α :=
  Nat.rec (fun f => f []) (fun i r f => force (Nat.pow e i) fun k =>
    force (bars k e) fun m => r (fun ms => f ((k,m)::ms)))

def spread (d e z : Nat) : List (Nat × Nat) → Nat
  | [] => z
  | (k,m)::l => force (spread d e z l) fun v => fragments k d v m e

def sprayed (c : Cfg) (bank : List (Nat × Nat)) (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r,z)::l =>
    Nat.add (sprayed c bank u l)
      (if r%c.g = c.b then spread c.d c.e (Nat.shiftLeft z (c.phase u r)) bank else 0)

def cachedSheets (c : Cfg) (bank : List (Nat × Nat))
    (mask modulus ones heads flag roots : Nat) (k : Nat) : List (List (Nat × Nat)) → State → State
  | [],st => st
  | xs::l,st =>
    force (offset k) fun u =>
    force (sprayed c bank u xs) fun z =>
    force (Nat.mul roots ((Nat.sqrt (30*u))*1000000/c.φ)) fun corr =>
    match series c u z mask modulus ones heads flag corr st c.rows with
    | ⟨lo,hi,ok⟩ => cachedSheets c bank mask modulus ones heads flag roots (k+1) l ⟨lo,hi,ok⟩

def cached (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) : State :=
  force (M c.h) fun mask =>
  force (M c.B) fun modulus =>
  force c.ones fun ones =>
  force c.heads fun heads =>
  force c.flag fun flag =>
  force c.roots fun roots =>
  withBank c.e c.l fun bank => cachedSheets c bank mask modulus ones heads flag roots k xs st

end
end G018Wheel
