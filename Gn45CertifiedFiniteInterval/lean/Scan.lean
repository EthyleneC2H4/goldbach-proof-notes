import Code

/-! A finite checker on base 2^18 digits. Center x is the even number
2*x+2. The first digit in a local packet is at x - 3*k, where k is
the bit length of the center. OpenAI GPT-6 and Codex. -/
namespace G018Packed

def value (y i : ℕ) : ℕ := (y >>> (18*i)) % rad
def initial (y t : ℕ) : ℕ := y % (1 <<< (18*t))
def clip (y b t : ℕ) : ℕ := initial (y >>> (18*b)) t
def peak (y i : ℕ) := value y (3*i)
def floorAt (y k i : ℕ) := peak y i - 6*(i-k)
def cost (y k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => cost y k i * (peak y (k-(i+1))*peak y (k+(i+1)))
def roots (y k : ℕ) : ℕ → Bool
  | 0 => decide (0 < floorAt y k 0)
  | i+1 => roots y k i &&
    decide (0 < floorAt y k (i+1)) &&
    (if i = 0 then true else
      decide (4*peak y (i-1)*peak y (i+1) < k*floorAt y k i ^ 2))
def pass (k u x y : ℕ) : Bool :=
  let n := 2*x+2
  let a := peak y k
  decide (u^2*k ≤ n^2) &&
  decide (4*u^3*k < 18*n^2*a) &&
  decide (n ≤ k^2*a) &&
  decide (10000 * cost y k k < 2139*2^k*a^(2*k)) &&
  roots y k (2*k)

def run (k u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,x,y => pass k u x y
  | t+1,x,y =>
    let h := 2^t
    run k u t x (initial y (h+6*k)) && run k u t (x+h) (y >>> (18*h))

def verify (M t k x : ℕ) : Bool :=
  let z := (tab 0 M).1
  let u := initial z (x+2^t) % (rad-1)
  run k u t x (clip (z*z) (x-3*k) (2^t+6*k))

end G018Packed
