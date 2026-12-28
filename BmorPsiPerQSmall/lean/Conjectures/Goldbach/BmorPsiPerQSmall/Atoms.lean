/-!
Natural-number sieve for the first ten billion integers.

Periodic strike words use the representation of CentralRamp.Tile.FastSieve
by xiao-qiu-qiu (b7456ec48e, Apache 2.0) with a wheel of modulus 30.
Prime coverage, phase alignment and the mass estimates are separate checks.
Written with OpenAI GPT-6 and Codex.
-/
namespace G018Wheel
noncomputable section

def Width : Nat := 262144
def bound : Nat := 100100
def offset (k : Nat) := 3500+k*Width
def first : Nat := 105000
def last : Nat := 10003520040
def M (n : Nat) := (1 <<< n) - 1

def repeatWord (p k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p i))) k

def pattern (p n : Nat) : Nat :=
  let k := Nat.log2 n
  let z := repeatWord p k
  Nat.lor z (Nat.shiftLeft z (Nat.mul p (Nat.sub n (Nat.shiftLeft 1 k))))

def stripe (p : Nat) := pattern p (Width / p + 2)

structure Template where
  p : Nat
  inv : Nat
  bits : Nat
  stored : stripe p = bits

def product : Nat → Nat := Nat.rec 1 (fun n r => (n+1)*r)
def skip (n : Nat) : Bool :=
  decide (1 < n.gcd (product (min 320 (n-1))))

def skips (a : Nat) : Nat → Bool :=
  Nat.rec true (fun i z => z && skip (a+i))

def tag (s : Template) : Bool :=
  decide (7 ≤ s.p ∧ s.p ≤ bound ∧ (30*s.inv) % s.p = 1)

def check (b : Nat) : List Template → Nat → Bool
  | [], a => skips a (b-a)
  | s::xs,a => tag s && skips a (s.p-a) && check b xs (s.p+1)

def scan (u r : Nat) : List Template → Nat
  | [] => 0
  | s::xs =>
    Nat.lor (Nat.shiftRight s.bits (Nat.mod (Nat.add u (Nat.mul r s.inv)) s.p)) (scan u r xs)

structure Batch (a b : Nat) where
  entries : List Template
  verified : check b entries a = true

def scanAll (u r : Nat) : List (List Template) → Nat
  | [] => 0
  | a::t => Nat.lor (scan u r a) (scanAll u r t)

def page (u r : Nat) (s : List (List Template)) : Nat :=
  M Width ^^^ (M Width &&& scanAll u r s)

def basePrime (p i x : Nat) (h : stripe p = x) : Template := ⟨p,i,x,h⟩

end
end G018Wheel
