import Packed
namespace G018Ramp
open G018Packed
noncomputable section

-- The finite check below needs only one pair of integer prefix sums.
def iw (d : ℕ) : ℤ := if d.gcd 2 = 1 then
    (1000000 * ArithmeticFunction.moebius d) / (countAt d d:ℤ) else 0

def scaledPair : ℕ → ℤ × ℤ :=
  Nat.rec (0,0) fun k v =>
    let m := k+1
    (v.1 + iw m, v.2 + iw m * logK m)

def passes (m : ℕ) : Bool :=
  decide (1016000000000 + (36000000:ℤ)*m ≤
    (scaledPair m).1 * logK m - (scaledPair m).2)

def allOk : ℕ → Bool :=
  Nat.rec true (fun j previous => previous && passes (4+j))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem little_full : allOk 1277 = true := by decide +kernel
#print axioms little_full
end
end G018Ramp
