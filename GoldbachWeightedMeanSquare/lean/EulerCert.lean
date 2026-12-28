import Mathlib.Data.Nat.Prime.Defs

/-! Integer certificates for the two sides of the Euler product at 2.
Each product tree is evaluated by the Lean kernel. No external
integer table is assumed. OpenAI GPT-6, Codex. -/
namespace G018Mean
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def fac64 : ℕ := 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000
def primeTo4096 (p : ℕ) : Bool :=
  if p ≤ 64 then decide p.Prime else decide (p.gcd fac64 = 1)

def fracPt (p : ℕ) : ℕ × ℕ :=
  if p = 2 then (2,1)
  else if primeTo4096 p then ((p-1)^2-1,(p-1)^2)
  else (1,1)


def tree (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => fracPt (b+1)
  | t+1 =>
    let l := tree b t
    let r := tree (b+2^t) t
    (l.1*r.1,l.2*r.2)

def pair := tree 0 12

theorem cert : let z := pair
               1320035 * z.2 * 4096 < 1000000 * z.1 * 4095 ∧
               1000000 * z.1 < 1320359 * z.2 := by decide +kernel

#print axioms cert
end G018Mean
