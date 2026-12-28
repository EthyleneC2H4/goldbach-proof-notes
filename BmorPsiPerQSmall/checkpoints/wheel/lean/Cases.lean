import Profiles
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
