/-!
AP verification over natural numbers only. No computer-algebra oracle
is used. The two independent checks certify the input stream and the
packed inequalities separately. OpenAI GPT-6 with Codex.
-/
namespace G018Packed
noncomputable section
-- Force the operand before using it more than once in a natural number reduction.
def bindN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun i _ => k (Nat.succ i)) x

def radix (n : Nat) := Nat.shiftLeft 1 (Nat.mul 64 n)
def push (n x : Nat) := Nat.shiftLeft x (Nat.mul 64 n)
def numer (a b : Nat) : Nat :=
  2000000 * a * (315*b^8 + 105*a^2*b^6 + 63*a^4*b^4 + 45*a^6*b^2 + 35*a^8)

def denom (b : Nat) := 315*b^9

def logK (p : Nat) : Nat :=
  if p = 1 then 0 else
    let k := Nat.log2 p
    let a := p - 2^k
    let b := p + 2^k
    693147*k + numer a b / denom b

def stepBase (n r : Nat) := Nat.div n (Nat.gcd n r)

def binary (d : Nat) := Nat.shiftLeft 1 d
-- Return the lcm and the packed vector for a+1 through a+2^d.
def build (d : Nat) : Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun a r => bindN (stepBase (Nat.succ a) r) fun w =>
      bindN (Nat.mul r w) fun s => bindN (logK w) fun x => (s,x))
    (fun j prev a r =>
      let h := binary j
      match prev a r with
      | (s,x) =>
        match prev (Nat.add a h) s with
        | (u,y) => bindN (Nat.add x (push h y)) fun z => (u,z))
    d

def packed (d : Nat) := push 1 (build d 0 1).2

def B : Nat := 2^64
def G : Nat := 2^63

def gate (N x y : Nat) := radix N + x - (y % radix N)

-- Guard bits certify every selected inequality at once. No borrow is
-- permitted between adjacent columns, even at indices outside the mask.
def fits (N mask left right : Nat) : Bool :=
  (mask &&& gate N right left) == mask

-- Multiply by a finite geometric progression and retain the low N columns.
def rawSeries (N q x : Nat) :=
    (push (q * (N / q + 1)) x - x) / (radix q - 1)
def accumulate (N q x : Nat) := rawSeries N q x % radix N

def ones (N : Nat) := (radix N-1) / (B-1)

def ramp (N : Nat) := accumulate N 1 (push 1 (ones N))

def unitAt (q i : Nat) := if q.gcd i = 1 then 1 else 0
def coprimeBits (q i : Nat) := G * unitAt q i

def countAt (q : Nat) : Nat → Nat := Nat.rec 0 (fun i n => n + unitAt q i)
def flagAt (q : Nat) : Nat → Nat := Nat.rec 0 (fun i n => n + push i (coprimeBits q i))
def mask (N q : Nat) := accumulate N q (flagAt q q)

-- Threshold k first contributes at ceil(k^2/28).
def start (k : Nat) := (k*k+27)/28

def sparks (d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun a => radix (start (a+1) - start a))
    (fun j prev a =>
      let b := a + binary j
      prev a + push (start b - start a) (prev b)) d

def rootVec (N d : Nat) := accumulate N 1 (sparks d 0)

def compareOne (N q w r u s : Nat) : Bool :=
  bindN (countAt q q) fun m =>
  bindN (mask N q) fun z =>
  bindN (accumulate N q w) fun y =>
    fits N z (1000000 * r) (G * u + m * (push q y + 250000*s)) &&
    fits N z (m * (y + 36 * (r+u))) (G * u + (1000000 * r + m * (250000*s)))

def runTests (N w r u s q : Nat) : Nat → Bool :=
  Nat.rec true (fun i seen => seen && compareOne N (q+i) w r u s)

def verify (d h q t : Nat) : Bool :=
  bindN (binary d + 1) fun N =>
  bindN (packed d) fun w =>
  bindN (ramp N) fun r =>
  bindN (ones N) fun u =>
  bindN (rootVec N h) fun s =>
    runTests N w r u s q t

-- Store one packet per nonzero column. Low 24 bits carry its value,
-- high 8 the distance from the preceding column within that word.
def unpack : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun _ => 0)
    (fun _ prev x =>
      let u := x % 4294967296
      push (u / 16777216) (u % 16777216 + prev (x / 4294967296)))

def appendVec (d x y : Nat) := x + push (binary d) y

def prodSpan (d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => a+1)
    (fun j prev a => prev a * prev (a + binary j)) d

-- Replacing the incoming lcm by this positive representative preserves
-- every gcd required by the interval, including all composite arguments.
def proxy (d a x : Nat) : Nat :=
  bindN (prodSpan d a) fun w => x % w + w

def confirms (d a x k v : Nat) : Bool :=
  bindN (proxy d a x) fun r =>
  match build d a r with
  | (s,y) => s == r*k && y == v

def testVec (N h q t w : Nat) : Bool :=
  bindN w fun v =>
  bindN (ramp N) fun r =>
  bindN (ones N) fun u =>
  bindN (rootVec N h) fun s =>
    runTests N v r u s q t

end
end G018Packed
