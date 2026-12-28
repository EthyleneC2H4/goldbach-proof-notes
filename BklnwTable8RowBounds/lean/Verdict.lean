import Arithmetic
namespace G018Zero

def marked (r : Int × Int) : Bool :=
  decide (14*T < r.2 ∧ r.2+10^10 < 1000*T ∧
    r.1*T < (r.2-10^10)*(2^32) ∧ (r.2+10^10)*(2^32) < (r.1+1)*T) &&
  test ops bern r.2

theorem marked_cons {a : Int × Int} {v : List (Int × Int)}
    (h₁ : marked a = true) (h₂ : v.all marked = true) :
    (a::v).all marked = true := by rw [List.all_cons,h₁,h₂];rfl

theorem marked_join {a b : List (Int × Int)}
    (h₁ : a.all marked = true) (h₂ : b.all marked = true) :
    (a++b).all marked = true := by simp [h₁,h₂]

end G018Zero
