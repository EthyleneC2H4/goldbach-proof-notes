import Arithmetic
namespace G018Zero

def seriesTerm (a b : Int) (j : Nat) : Int :=
  2*S*a^(2*j+1)/((2*j+1:Int)*b^(2*j+1))

def polynomial (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => polynomial a b n + seriesTerm a b n

def rawLog (n : Nat) : Int :=
  let b : Int := 2^n.log2
  n.log2*polynomial 1 3 42 + polynomial ((n:Int)-b) (n+b) 42

def instruction (n : Nat) : Step → Bool
  | .unit => n == 1
  | .atom L B => decide (1 ≤ n ∧ n ≤ 512 ∧ 0 ≤ L ∧ L = rawLog n ∧ 0 < B ∧
      (n:Int)*B^2 ≤ S^2 ∧ S^2 < (n:Int)*(B+1)^2)
  | .mul i j => decide (i+1 < n ∧ j+1 < n ∧ 2 ≤ n-1-i ∧ 2 ≤ n-1-j ∧
      (n-1-i)*(n-1-j) = n)

def validate : List Step → Bool
  | [] => true
  | q::v => instruction (v.length+1) q && validate v

end G018Zero
namespace G018Zero
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem checkedOps : validate ops = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem countOps : ops.length = 512 := by decide +kernel
#print axioms checkedOps
end G018Zero
