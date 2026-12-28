import Conjectures.Goldbach.BmorPsiPerQSmall.Atoms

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
def Cfg.phase (c : Cfg) (u r : Nat) := (u+(r/c.g)*c.v) % c.d

def chartSum (c : Cfg) (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r,z)::l =>
    Nat.add (chartSum c u l)
      (if r % c.g = c.b then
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
  Nat.rec 0 (fun i x => if (i*i) % q = a % q then x+1 else x)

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

namespace G018Wheel
noncomputable section
def initial : State := ⟨0,0,true⟩
def c3v1 : Cfg := ⟨3,3,1,1,0,2,6,2,1088⟩
def c3v2 : Cfg := ⟨3,3,1,2,0,2,6,2,1088⟩
def c4v1 : Cfg := ⟨4,2,2,1,1,3,4,2,972⟩
def c5v1 : Cfg := ⟨5,5,1,1,0,2,6,4,2240⟩
def c5v2 : Cfg := ⟨5,5,1,2,0,2,6,4,2240⟩
def c5v3 : Cfg := ⟨5,5,1,3,0,2,6,4,2240⟩
def c5v4 : Cfg := ⟨5,5,1,4,0,2,6,4,2240⟩
def c7v0 : Cfg := ⟨7,1,7,0,4,2,6,6,3136⟩
def c8v1 : Cfg := ⟨8,2,4,1,3,3,4,4,1944⟩
def c9v1 : Cfg := ⟨9,3,3,1,1,2,6,6,3264⟩
def c9v2 : Cfg := ⟨9,3,3,2,1,2,6,6,3264⟩
def c11v0 : Cfg := ⟨11,1,11,0,7,2,6,10,4928⟩
def c12v1 : Cfg := ⟨12,6,2,1,1,3,4,4,2106⟩
def c12v5 : Cfg := ⟨12,6,2,5,1,3,4,4,2106⟩
def c13v0 : Cfg := ⟨13,1,13,0,10,2,6,12,6656⟩
def c15v1 : Cfg := ⟨15,15,1,1,0,2,6,8,4480⟩
def c15v2 : Cfg := ⟨15,15,1,2,0,2,6,8,4480⟩
def c15v4 : Cfg := ⟨15,15,1,4,0,2,6,8,4480⟩
def c15v7 : Cfg := ⟨15,15,1,7,0,2,6,8,4480⟩
def c15v8 : Cfg := ⟨15,15,1,8,0,2,6,8,4480⟩
def c15v11 : Cfg := ⟨15,15,1,11,0,2,6,8,4480⟩
def c15v13 : Cfg := ⟨15,15,1,13,0,2,6,8,4480⟩
def c15v14 : Cfg := ⟨15,15,1,14,0,2,6,8,4480⟩
def c16v1 : Cfg := ⟨16,2,8,1,7,3,4,8,3888⟩
def c17v0 : Cfg := ⟨17,1,17,0,4,2,6,16,8704⟩
def c19v0 : Cfg := ⟨19,1,19,0,7,2,6,18,9728⟩
def c20v1 : Cfg := ⟨20,10,2,1,1,3,4,8,4374⟩
def c20v3 : Cfg := ⟨20,10,2,3,1,3,4,8,4374⟩
def c20v7 : Cfg := ⟨20,10,2,7,1,3,4,8,4374⟩
def c20v9 : Cfg := ⟨20,10,2,9,1,3,4,8,4374⟩
def c21v1 : Cfg := ⟨21,3,7,1,5,2,6,12,6720⟩
def c21v2 : Cfg := ⟨21,3,7,2,5,2,6,12,6720⟩
def c23v0 : Cfg := ⟨23,1,23,0,10,2,6,22,11776⟩
def c24v1 : Cfg := ⟨24,6,4,1,1,3,4,8,4212⟩
def c24v5 : Cfg := ⟨24,6,4,5,1,3,4,8,4212⟩
def c25v1 : Cfg := ⟨25,5,5,1,1,2,6,20,11200⟩
def c25v2 : Cfg := ⟨25,5,5,2,1,2,6,20,11200⟩
def c25v3 : Cfg := ⟨25,5,5,3,1,2,6,20,11200⟩
def c25v4 : Cfg := ⟨25,5,5,4,1,2,6,20,11200⟩
def c27v1 : Cfg := ⟨27,3,9,1,1,2,6,18,9792⟩
def c27v2 : Cfg := ⟨27,3,9,2,1,2,6,18,9792⟩
def c28v1 : Cfg := ⟨28,2,14,1,1,3,4,12,5670⟩
def c29v0 : Cfg := ⟨29,1,29,0,1,2,6,28,14848⟩
def c31v0 : Cfg := ⟨31,1,31,0,30,2,6,30,15872⟩
def c32v1 : Cfg := ⟨32,2,16,1,15,3,4,16,7776⟩
def c33v1 : Cfg := ⟨33,3,11,1,10,2,6,20,10560⟩
def c33v2 : Cfg := ⟨33,3,11,2,10,2,6,20,10560⟩
def c35v1 : Cfg := ⟨35,5,7,1,6,2,6,24,13440⟩
def c35v2 : Cfg := ⟨35,5,7,2,6,2,6,24,13440⟩
def c35v3 : Cfg := ⟨35,5,7,3,6,2,6,24,13440⟩
def c35v4 : Cfg := ⟨35,5,7,4,6,2,6,24,13440⟩
def c36v1 : Cfg := ⟨36,6,6,1,5,5,3,12,6000⟩
def c36v5 : Cfg := ⟨36,6,6,5,5,5,3,12,6000⟩
def c37v0 : Cfg := ⟨37,1,37,0,21,2,6,36,18944⟩
def c39v1 : Cfg := ⟨39,3,13,1,4,2,6,24,13312⟩
def c39v2 : Cfg := ⟨39,3,13,2,4,2,6,24,13312⟩
def c40v1 : Cfg := ⟨40,10,4,1,3,3,4,16,8748⟩
def c40v3 : Cfg := ⟨40,10,4,3,3,3,4,16,8748⟩
def c40v7 : Cfg := ⟨40,10,4,7,3,3,4,16,8748⟩
def c40v9 : Cfg := ⟨40,10,4,9,3,3,4,16,8748⟩
def c41v0 : Cfg := ⟨41,1,41,0,26,2,6,40,20992⟩
def c43v0 : Cfg := ⟨43,1,43,0,33,2,6,42,22016⟩
def c44v1 : Cfg := ⟨44,2,22,1,3,3,4,20,10692⟩
def c45v1 : Cfg := ⟨45,15,3,1,2,2,6,24,13440⟩
def c45v2 : Cfg := ⟨45,15,3,2,2,2,6,24,13440⟩
def c45v4 : Cfg := ⟨45,15,3,4,2,2,6,24,13440⟩
def c45v7 : Cfg := ⟨45,15,3,7,2,2,6,24,13440⟩
def c45v8 : Cfg := ⟨45,15,3,8,2,2,6,24,13440⟩
def c45v11 : Cfg := ⟨45,15,3,11,2,2,6,24,13440⟩
def c45v13 : Cfg := ⟨45,15,3,13,2,2,6,24,13440⟩
def c45v14 : Cfg := ⟨45,15,3,14,2,2,6,24,13440⟩
def c47v0 : Cfg := ⟨47,1,47,0,11,2,6,46,24064⟩
def c48v1 : Cfg := ⟨48,6,8,1,5,3,4,16,8424⟩
def c48v5 : Cfg := ⟨48,6,8,5,5,3,4,16,8424⟩
def c49v0 : Cfg := ⟨49,1,49,0,18,2,6,42,21952⟩
def c51v1 : Cfg := ⟨51,3,17,1,12,2,6,32,17408⟩
def c51v2 : Cfg := ⟨51,3,17,2,12,2,6,32,17408⟩
def c52v1 : Cfg := ⟨52,2,26,1,7,3,4,24,12636⟩
def c53v0 : Cfg := ⟨53,1,53,0,23,2,6,52,27136⟩
def c55v1 : Cfg := ⟨55,5,11,1,2,2,6,40,21824⟩
def c55v2 : Cfg := ⟨55,5,11,2,2,2,6,40,21824⟩
def c55v3 : Cfg := ⟨55,5,11,3,2,2,6,40,21824⟩
def c55v4 : Cfg := ⟨55,5,11,4,2,2,6,40,21824⟩
def c56v1 : Cfg := ⟨56,2,28,1,15,3,4,24,11340⟩
def c57v1 : Cfg := ⟨57,3,19,1,2,2,6,36,19456⟩
def c57v2 : Cfg := ⟨57,3,19,2,2,2,6,36,19456⟩
def c59v0 : Cfg := ⟨59,1,59,0,2,2,6,58,30208⟩
def c60v1 : Cfg := ⟨60,30,2,1,1,3,4,16,8910⟩
def c60v7 : Cfg := ⟨60,30,2,7,1,3,4,16,8910⟩
def c60v11 : Cfg := ⟨60,30,2,11,1,3,4,16,8910⟩
def c60v13 : Cfg := ⟨60,30,2,13,1,3,4,16,8910⟩
def c60v17 : Cfg := ⟨60,30,2,17,1,3,4,16,8910⟩
def c60v19 : Cfg := ⟨60,30,2,19,1,3,4,16,8910⟩
def c60v23 : Cfg := ⟨60,30,2,23,1,3,4,16,8910⟩
def c60v29 : Cfg := ⟨60,30,2,29,1,3,4,16,8910⟩
def c61v0 : Cfg := ⟨61,1,61,0,59,2,6,60,31232⟩
def c63v1 : Cfg := ⟨63,3,21,1,19,2,6,36,20160⟩
def c63v2 : Cfg := ⟨63,3,21,2,19,2,6,36,20160⟩
def c64v1 : Cfg := ⟨64,2,32,1,15,3,4,32,15552⟩
def c65v1 : Cfg := ⟨65,5,13,1,11,2,6,48,26624⟩
def c65v2 : Cfg := ⟨65,5,13,2,11,2,6,48,26624⟩
def c65v3 : Cfg := ⟨65,5,13,3,11,2,6,48,26624⟩
def c65v4 : Cfg := ⟨65,5,13,4,11,2,6,48,26624⟩
def c67v0 : Cfg := ⟨67,1,67,0,38,2,6,66,34304⟩
def c68v1 : Cfg := ⟨68,2,34,1,25,3,4,32,16524⟩
def c69v1 : Cfg := ⟨69,3,23,1,7,2,6,44,23552⟩
def c69v2 : Cfg := ⟨69,3,23,2,7,2,6,44,23552⟩
def c71v0 : Cfg := ⟨71,1,71,0,45,2,6,70,36352⟩
def c72v1 : Cfg := ⟨72,6,12,1,5,5,3,24,12000⟩
def c72v5 : Cfg := ⟨72,6,12,5,5,5,3,24,12000⟩
def c73v0 : Cfg := ⟨73,1,73,0,56,2,6,72,37376⟩
def c75v1 : Cfg := ⟨75,15,5,1,3,2,6,40,22400⟩
def c75v2 : Cfg := ⟨75,15,5,2,3,2,6,40,22400⟩
def c75v4 : Cfg := ⟨75,15,5,4,3,2,6,40,22400⟩
def c75v7 : Cfg := ⟨75,15,5,7,3,2,6,40,22400⟩
def c75v8 : Cfg := ⟨75,15,5,8,3,2,6,40,22400⟩
def c75v11 : Cfg := ⟨75,15,5,11,3,2,6,40,22400⟩
def c75v13 : Cfg := ⟨75,15,5,13,3,2,6,40,22400⟩
def c75v14 : Cfg := ⟨75,15,5,14,3,2,6,40,22400⟩
def c76v1 : Cfg := ⟨76,2,38,1,33,3,4,36,18468⟩
def c77v0 : Cfg := ⟨77,1,77,0,18,2,6,60,29568⟩
def c79v0 : Cfg := ⟨79,1,79,0,29,2,6,78,40448⟩
def c80v1 : Cfg := ⟨80,10,8,1,3,3,4,32,17496⟩
def c80v3 : Cfg := ⟨80,10,8,3,3,3,4,32,17496⟩
def c80v7 : Cfg := ⟨80,10,8,7,3,3,4,32,17496⟩
def c80v9 : Cfg := ⟨80,10,8,9,3,3,4,32,17496⟩
def c81v1 : Cfg := ⟨81,3,27,1,19,2,6,54,29376⟩
def c81v2 : Cfg := ⟨81,3,27,2,19,2,6,54,29376⟩
def c83v0 : Cfg := ⟨83,1,83,0,36,2,6,82,42496⟩
def c84v1 : Cfg := ⟨84,6,14,1,3,3,4,24,12474⟩
def c84v5 : Cfg := ⟨84,6,14,5,3,3,4,24,12474⟩
def c85v1 : Cfg := ⟨85,5,17,1,3,2,6,64,34816⟩
def c85v2 : Cfg := ⟨85,5,17,2,3,2,6,64,34816⟩
def c85v3 : Cfg := ⟨85,5,17,3,3,2,6,64,34816⟩
def c85v4 : Cfg := ⟨85,5,17,4,3,2,6,64,34816⟩
def c87v1 : Cfg := ⟨87,3,29,1,3,2,6,56,29696⟩
def c87v2 : Cfg := ⟨87,3,29,2,3,2,6,56,29696⟩
def c88v1 : Cfg := ⟨88,2,44,1,3,3,4,40,21384⟩
def c89v0 : Cfg := ⟨89,1,89,0,3,2,6,88,45568⟩
def c91v0 : Cfg := ⟨91,1,91,0,88,2,6,72,34944⟩
def c92v1 : Cfg := ⟨92,2,46,1,43,3,4,44,22356⟩
def c93v1 : Cfg := ⟨93,3,31,1,28,2,6,60,31744⟩
def c93v2 : Cfg := ⟨93,3,31,2,28,2,6,60,31744⟩
def c95v1 : Cfg := ⟨95,5,19,1,16,2,6,72,40128⟩
def c95v2 : Cfg := ⟨95,5,19,2,16,2,6,72,40128⟩
def c95v3 : Cfg := ⟨95,5,19,3,16,2,6,72,40128⟩
def c95v4 : Cfg := ⟨95,5,19,4,16,2,6,72,40128⟩
def c96v1 : Cfg := ⟨96,6,16,1,13,3,4,32,16848⟩
def c96v5 : Cfg := ⟨96,6,16,5,13,3,4,32,16848⟩
def c97v0 : Cfg := ⟨97,1,97,0,55,2,6,96,49664⟩
def c99v1 : Cfg := ⟨99,3,33,1,10,2,6,60,31680⟩
def c99v2 : Cfg := ⟨99,3,33,2,10,2,6,60,31680⟩
def c100v1 : Cfg := ⟨100,10,10,1,7,3,4,40,21870⟩
def c100v3 : Cfg := ⟨100,10,10,3,7,3,4,40,21870⟩
def c100v7 : Cfg := ⟨100,10,10,7,7,3,4,40,21870⟩
def c100v9 : Cfg := ⟨100,10,10,9,7,3,4,40,21870⟩
def c101v0 : Cfg := ⟨101,1,101,0,64,2,6,100,51712⟩
def c103v0 : Cfg := ⟨103,1,103,0,79,2,6,102,52736⟩
def c104v1 : Cfg := ⟨104,2,52,1,7,3,4,48,25272⟩
def c105v1 : Cfg := ⟨105,15,7,1,4,2,6,48,26880⟩
def c105v2 : Cfg := ⟨105,15,7,2,4,2,6,48,26880⟩
def c105v4 : Cfg := ⟨105,15,7,4,4,2,6,48,26880⟩
def c105v7 : Cfg := ⟨105,15,7,7,4,2,6,48,26880⟩
def c105v8 : Cfg := ⟨105,15,7,8,4,2,6,48,26880⟩
def c105v11 : Cfg := ⟨105,15,7,11,4,2,6,48,26880⟩
def c105v13 : Cfg := ⟨105,15,7,13,4,2,6,48,26880⟩
def c105v14 : Cfg := ⟨105,15,7,14,4,2,6,48,26880⟩
end
end G018Wheel

namespace G018Wheel
def verify (s : State) (a b : Nat) : Bool :=
  match s with
  | ⟨lo,hi,ok⟩ => ok && (lo == a) && (hi == b)

structure Final (s : State) where
  lo : Nat
  hi : Nat
  proof : verify s lo hi = true

def Final.out {s : State} (x : Final s) : State := ⟨x.lo, x.hi, true⟩

theorem Final.eq {s : State} (x : Final s) : s = x.out := by
  obtain ⟨l,h,v⟩ := x
  cases s with
  | mk a b ok =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at v
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := v
    rfl

end G018Wheel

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
      (if r % c.g = c.b then spread c.d c.e (Nat.shiftLeft z (c.phase u r)) bank else 0)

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
