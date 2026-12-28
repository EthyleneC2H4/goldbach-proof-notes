import LiS2Geometry

-- Necessary inequalities from (3.9) and the critical interval in §3.2 of
-- arXiv:2612.04863. The selected factor can include arbitrary later primes.
-- This checks that a particular factorization method does not cover
-- the full range. It makes no assertion about the size of the remainder.
namespace LiS2.Geometry
noncomputable section

def take (b : Bool) (x : ℝ) := if b then x else 0
def skipMark (b : Bool) (x : ℝ) := if b then 0 else x

structure Choice (D x y z B : ℝ) (i j k : Bool) : Prop where
  lower : 2*D-1 ≤ B
  upper : 3*B ≤ 2-2*D-7/32
  chosen : take i x + take j y + take k z ≤ B
  total : B + skipMark i x + skipMark j y + skipMark k z ≤ D
  square : k = false → B + skipMark i x + skipMark j y + 2*z ≤ D

-- Two of the first three cannot be selected. If the third is omitted
-- it violates the square constraint. If it alone is selected, the
-- constraint from the second omitted mark is needed as well.
def CanGroup (D x y z : ℝ) : Prop :=
  ∃ (B : ℝ) (i j k : Bool), Choice D x y z B i j k ∧
    (j = false → B + skipMark i x + 2*y ≤ D)

theorem no_group {D x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 < z)
    (hheavy : 1 - D < y + 2*z) :
    ¬ CanGroup D x y z := by
  rintro ⟨B,i,j,k,⟨lo,hi,hc,ht,hs⟩,hj⟩
  cases i <;> cases j <;> cases k <;>
    simp only [take,skipMark,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      forall_true_left,IsEmpty.forall_iff] at hc ht hs hj <;>
    linarith

-- This is an interval of exponents satisfying the initial lower Rosser
-- and complete-square tests, with strict slack in the obstruction.
theorem blocked_box {D x y z : ℝ} (hD : 57728/100000 ≤ D)
    (hx : 1439/10000 ≤ x ∧ x ≤ 1441/10000)
    (hy : 1429/10000 ≤ y ∧ y ≤ 1431/10000)
    (hz : 1400/10000 ≤ z ∧ z ≤ 1401/10000) :
    z < y ∧ y < x ∧ x < top ∧ x+3*y < D ∧ x+y+2*z < D ∧ ¬ CanGroup D x y z := by
  unfold top
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  exact no_group (by linarith) (by linarith) (by linarith) (by linarith)

-- Units are 10^(-4). For the jth coordinate test the product including it,
-- with one extra copy for the complete-square condition and two for the
-- lower Rosser condition at even j.
def admissible (L : ℕ) : ℕ → ℕ → Bool → List ℕ → Prop
  | _, _, _, [] => True
  | sum, prev, even, x :: xs =>
    0 < x ∧ x < prev ∧ sum + 2*x < L ∧
      (even = true → sum + 3*x < L) ∧
      admissible L (sum+x) x (!even) xs

def testList : List ℕ :=
  [1440,1430,1400,490,480,170,160,60,50,30,20,13,12]

theorem concrete_support :
    admissible 5772 0 1618 false testList ∧ testList.sum = 5755 ∧
    cap (1440/10000) (1430/10000) (1400/10000) < 5755/10000 ∧
    ¬ CanGroup (58/100) (1440/10000) (1430/10000) (1400/10000) := by
  refine ⟨?_,by decide,?_,?_⟩
  · norm_num [admissible,testList]
  · norm_num [cap,v,w,greedy,activate,max_def,min_def]
  · exact (blocked_box (D := (58:ℝ)/100) (x := 1440/10000) (y := 1430/10000)
      (z := 1400/10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2.2.2.2

end
end LiS2.Geometry
#print axioms LiS2.Geometry.no_group
#print axioms LiS2.Geometry.blocked_box
#print axioms LiS2.Geometry.concrete_support
