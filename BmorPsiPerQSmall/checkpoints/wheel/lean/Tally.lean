import Atoms
/-!
Fast AP histograms. All evaluation is by kernel reduction of natural numbers.
Each wide lane is one residue class. A dilation by e collects the e positions
which coincide after multiplication by the inverse of e modulo d.
GPT-6 and Codex. Forcing pattern adapted from G018Packed.
-/
namespace G018Wheel
noncomputable section

def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun i _ => f (Nat.succ i)) x

def pow2 (k : Nat) := Nat.shiftLeft 1 k

-- The width of every count vector, including all guard shifts, is < 280000.
def bars (k e : Nat) : Nat :=
  let w := k*e
  let n := 280000/w+1
  Nat.mul (Nat.div (M (w*n)) (M w)) (M k)

def fragments (k d z mask : Nat) : Nat → Nat :=
  Nat.rec 0 (fun j acc =>
    Nat.add acc (Nat.land (Nat.shiftLeft z (Nat.mul (Nat.mul k j) d)) mask))

def widen (d e z : Nat) : Nat → Nat :=
  Nat.rec z (fun j v => force v fun x =>
    let k := e ^ j
    force (bars k e) fun m => fragments k d x m e)

structure Cfg where
  q : Nat
  g : Nat
  d : Nat
  b : Nat
  v : Nat
  e : Nat
  l : Nat
  φ : Nat
  h : Nat

def Cfg.w (c : Cfg) := c.e^c.l
def Cfg.B (c : Cfg) := c.w*c.d
def Cfg.rows (c : Cfg) := (Width+c.B+c.h-1)/c.h
def Cfg.atR (c : Cfg) (j : Nat) := 30*(c.w*j)+c.b
def Cfg.phase (c : Cfg) (u r : Nat) := (u+(r/c.g)*c.v)%c.d

def chartSum (c : Cfg) (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r,z)::l =>
    Nat.add (chartSum c u l)
      (if r%c.g = c.b then
        widen c.d c.e (Nat.shiftLeft z (c.phase u r)) c.l else 0)

def counts (h mask modulus z t : Nat) :=
  Nat.mod (Nat.land (Nat.shiftRight z (Nat.mul t h)) mask) modulus

def Cfg.low (c : Cfg) (u t : Nat) :=
  30*(u+min Width (t*c.h-c.B))
def Cfg.high (c : Cfg) (u t : Nat) :=
  30*(u+min Width (t*c.h))

def lowerLog (p : Nat) : Nat :=
  force (Nat.log2 p) fun k =>
  force (pow2 k) fun x =>
  force (p-x) fun a =>
  force (p+x) fun b =>
    693147*k + 2000000 * a * (315*b^8+105*a^2*b^6+63*a^4*b^4+45*a^6*b^2+35*a^8)/(315*b^9)

def fill (w : Nat) (f : Nat → Nat) : Nat → Nat :=
  Nat.rec 0 (fun i x => Nat.add x (Nat.shiftLeft (f i) (Nat.mul w i)))

def rootsFor (q a : Nat) : Nat → Nat :=
  Nat.rec 0 (fun i x => if (i*i)%q = a%q then x+1 else x)

def Cfg.roots (c : Cfg) := fill c.w (fun i => rootsFor c.q (c.atR i) c.q) c.d
def Cfg.unitFlag (c : Cfg) := fill c.w (fun i => if (c.atR i).gcd c.q = 1 then 1 else 0) c.d
def Cfg.ones (c : Cfg) := Nat.div (M c.B) (M c.w)
def Cfg.heads (c : Cfg) := pow2 (c.w-1)
def Cfg.corr (c : Cfg) (u : Nat) := Nat.mul c.roots ((Nat.sqrt (30*u))*1000000/c.φ)
def Cfg.flag (c : Cfg) := Nat.mul c.heads c.unitFlag

def cover (φ ones heads flag corr A U vLow vHigh : Nat) : Bool :=
  if U < 2000000000 then true else
  let eps := A*125/3
  let lo := (U-first)*1000000/φ + 12000000001
  let hi := (A-first)*1000000/φ
  let check₁ := (ones*(heads+eps)+vLow+corr) - ones*lo
  let check₂ := ones*(heads+eps+hi) - (vHigh+corr+ones*12000000000)
  (Nat.land flag (Nat.land check₁ check₂)) == flag

structure State where
  lo : Nat
  hi : Nat
  ok : Bool

def next (φ ones heads flag corr A U z : Nat) (st : State) : State :=
  force (Nat.add st.lo (Nat.mul z (lowerLog A))) fun lo =>
  force (Nat.add st.hi (Nat.mul z (Nat.add (lowerLog U) 52))) fun hi =>
  match st.ok && cover φ ones heads flag corr A U st.lo hi with
  | true => ⟨lo,hi,true⟩
  | false => ⟨lo,hi,false⟩

def series (c : Cfg) (u z mask modulus ones heads flag corr : Nat) (st : State) : Nat → State :=
  Nat.rec st (fun j recs =>
    match recs with
    | ⟨p,q,r⟩ =>
      force (counts c.h mask modulus z j) fun w =>
      force (c.low u j) fun A =>
      force (c.high u (j+1)) fun U =>
        next c.φ ones heads flag corr A U w ⟨p,q,r⟩)

def applySheet (c : Cfg) (u : Nat) (xs : List (Nat × Nat)) (st : State) : State :=
  force (chartSum c u xs) fun z =>
  force (M c.h) fun mask =>
  force (M c.B) fun modulus =>
  force c.ones fun ones =>
  force c.heads fun heads =>
  force c.flag fun flag =>
  force (c.corr u) fun corr =>
    series c u z mask modulus ones heads flag corr st c.rows

def history (c : Cfg) (k : Nat) : List (List (Nat × Nat)) → State → State
  | [],st => st
  | xs::l,st =>
    match applySheet c (offset k) xs st with
    | ⟨lo,hi,ok⟩ => history c (k+1) l ⟨lo,hi,ok⟩

end
end G018Wheel
