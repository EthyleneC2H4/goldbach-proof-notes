import Conjectures.Goldbach.BmorPsiPerQSmall.Clockwork
/-!
Residue counts for a disjoint, variable-width grid on each prime sheet.
A periodic mask keeps one short interval per period before dilation.
After dilation every short interval is still contained in its own period.
At the end, the two guard bits are extracted only for invertible residues.
Uses G018Wheel and G018Packed. OpenAI GPT-6 and Codex.
-/
namespace G018Weave
open G018Wheel
noncomputable section

-- A mask for a contiguous micro-interval in all eight residue streams.
def chopped (c : Cfg) (bank : List (Nat × Nat)) (u i mask : Nat) : List (Nat × Nat) → Nat
 | [] => 0
 | (r,z)::l =>
    Nat.add (chopped c bank u i mask l)
      (if r % c.g = c.b then
          spread c.d c.e (Nat.shiftLeft (Nat.land (Nat.shiftRight z i) mask) (c.phase (u+i) r)) bank
       else 0)

def guess (n : Nat) : Nat → Nat :=
  Nat.rec (Nat.shiftLeft 1 (Nat.log2 n / 2 + 1)) (fun _ g =>
    force g fun x => Nat.min x (Nat.div (Nat.add x (Nat.div n x)) 2))
def root (n : Nat) :=
  force (guess n 7) fun r =>
    if r*r ≤ n ∧ n < (r+1)*(r+1) then r else n.sqrt

def oddCap (x : Nat) :=
 if x ≤ 1300000 then 170 else if x ≤ 2000000 then 210 else
 if x ≤ 4000000 then 255 else if x ≤ 10000000 then 370 else
 if x ≤ 50000000 then 600 else if x ≤ 100000000 then 800 else
 if x ≤ 1000000000 then 1500 else if x ≤ 2000000000 then 2000 else 3300

def both (φ ones heads flag roots A U lo hi : Nat) : Bool :=
  if U < 1048471 then true else
  force (root A) fun sr =>
  force (root U) fun tr =>
  force (sr*1745000-25000000) fun eps =>
  force (Nat.mul roots (((sr-324)*1000000)/φ)) fun bias =>
  force (Nat.mul roots (((4*(root tr+1)+2)/3 + 27)*1000000)) fun fee =>
  let a := (U-first)*1000000/φ + 435000001
  let b := (A-first)*1000000/φ
  let x := ones*(heads+eps)+lo+bias-(ones*a+fee)
  let y := ones*(heads+eps+b)-(hi+bias+fee+ones*((435+oddCap U)*1000000))
  decide (tr ≤ sr+φ+1) && ((Nat.land flag (Nat.land x y)) == flag)

def transition (φ ones heads flag roots A U z : Nat) (st : State) : State :=
  force (Nat.add st.lo (Nat.mul z (lowerLog A))) fun lo =>
  force (Nat.add st.hi (Nat.mul z (Nat.add (lowerLog U) 52))) fun hi =>
  match st.ok && both φ ones heads flag roots A U st.lo hi with
  | true => ⟨lo,hi,true⟩
  | false => ⟨lo,hi,false⟩

def denominator (k q : Nat) : Nat :=
  if k = 0 then
    if q = 96 ∨ q = 60 ∨ q = 72 ∨ q = 24 ∨ q = 52 ∨ q = 80 then 160 else 70
  else if k = 1 then 90 else if k < 6 then 75 else if k < 24 then 65 else 60

def width (c : Cfg) (k : Nat) : Nat :=
  let t := (max 1023 (root (30*offset k))) * c.φ / denominator k c.q
  if c.B ≤ t then t / c.B * c.B else
    Nat.rec c.B (fun _ r => if t < r then r/c.e else r) c.l

def colors (B h : Nat) := 2 * max 1 (B/h)

def withMasks {α : Type} (c : Cfg) (bank : List (Nat × Nat))
    (u h mask : Nat) (xs : List (Nat × Nat)) :
    Nat → (List Nat → α) → α :=
  Nat.rec (fun f => f []) (fun i r f =>
    force (chopped c bank u (i*h) mask xs) fun z => r (fun v => f (z::v)))

def sweep (c : Cfg) (u h m mask modulus ones heads flag roots : Nat)
    (words : List Nat) (start : Nat) (st : State) : Nat → State :=
  Nat.rec st (fun i recs =>
    match recs with
    | ⟨p,q,r⟩ =>
      force (Nat.add start i) fun j =>
      force (counts (m*h) mask modulus (words.getD (m-1-j%m) 0) (j/m)) fun w =>
      force (30*(u+min Width (j*h))) fun A =>
      force (30*(u+min Width ((j+1)*h))) fun U =>
        transition c.φ ones heads flag roots A U w ⟨p,q,r⟩)

def proper (B h m : Nat) : Bool :=
  decide (0 < h ∧ 0 < m ∧ h+B ≤ m*h ∧ (m*h)%B = 0)
def batches (h : Nat) := (Width+h-1)/h

def single (c : Cfg) (bank : List (Nat × Nat)) (u h m modulus ones heads flag roots : Nat)
    (xs : List (Nat × Nat)) (start len : Nat) (st : State) : State :=
  if proper c.B h m then
  force (bars h m) fun pattern =>
  force (M (h*m)) fun mask =>
  withMasks c bank u h pattern xs m fun words =>
    sweep c u h m mask modulus ones heads flag roots words start st len
  else ⟨0,0,false⟩

def firstRun (c : Cfg) (xs : List (Nat × Nat)) (start len : Nat) (st : State) : State :=
  force (width c 0) fun h =>
  force (colors c.B h) fun m =>
  force (M c.B) fun modulus =>
  force c.ones fun ones =>
  force c.heads fun heads =>
  force c.flag fun flag =>
  force c.roots fun roots =>
  withBank c.e c.l fun bank =>
    single c bank (offset 0) h m modulus ones heads flag roots xs start len st

def run (c : Cfg) (bank : List (Nat × Nat)) (modulus ones heads flag roots : Nat) :
    Nat → List (List (Nat × Nat)) → State → State
  | _,[],st => st
  | k,x::xs,st =>
    force (offset k) fun u =>
    force (width c k) fun h =>
    force (colors c.B h) fun m =>
    match single c bank u h m modulus ones heads flag roots x 0 (batches h) st with
    | ⟨l,h,r⟩ => run c bank modulus ones heads flag roots (k+1) xs ⟨l,h,r⟩

def track (c : Cfg) (k : Nat) (xs : List (List (Nat × Nat))) (st : State) : State :=
  force (M c.B) fun modulus =>
  force c.ones fun ones =>
  force c.heads fun heads =>
  force c.flag fun flag =>
  force c.roots fun roots =>
  withBank c.e c.l fun bank => run c bank modulus ones heads flag roots k xs st
end
end G018Weave
