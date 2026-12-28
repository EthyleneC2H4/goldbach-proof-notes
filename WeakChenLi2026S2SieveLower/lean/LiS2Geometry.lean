import Mathlib

/-!
Checks of the limiting exponent geometry in Lichtman (arXiv:2309.08522,
Section 6) and Wang, Zhu, Song (arXiv:2612.04863, Section 3).
Only inequalities between exponents are proved here.
No estimate of a prime progression follows from those inequalities alone.
-/
namespace LiS2.Geometry
noncomputable section

def slack : ℝ := 1/10000
def top : ℝ := 50/309

def v (x : ℝ) := min ((1+x)/2) (min ((32-34*x)/39) (57/64-3*x/2))
def activate (a b : ℝ) := if b ≤ a then a else 0
def greedy (z : ℝ) := min ((66-34*z)/107) (153/256-3*z/8)
def w (x y z : ℝ) := activate (min (greedy z) (1-2*y)) ((1+x)/2)

def cap (x y z : ℝ) :=
  max (max (v x) (v y)) (max (max (v (x+y)) (v (x+y+z)))
    (max (max (w x y z) (w x z y))
      (max (activate (v (x+z)) (x+2*y+z)) (activate (v (y+z)) (2*x+y+z)))))

lemma v_small {x : ℝ} (hx : x ≤ top) : v x = (1+x)/2 := by
  unfold v top at *
  exact min_eq_left (le_min (by linarith) (by linarith))

lemma greedy_anti {s z : ℝ} (h : z ≤ s) : greedy s ≤ greedy z := by
  unfold greedy
  exact min_le_min (by linarith) (by linarith)

lemma use_small {x y z s : ℝ} (hx : x ≤ top) (hy : y ≤ top)
    (hz : 0 ≤ z) (hs : z ≤ s) :
    max (v x) (greedy s) ≤ max (v x) (w x y z) := by
  have hh : greedy z ≤ 1 - 2*y := by
    unfold top at hy
    exact (min_le_right ..).trans (by linarith)
  rw [w,min_eq_left hh,v_small hx]
  apply max_le (le_max_left _ _)
  refine (greedy_anti hs).trans ?_
  unfold activate
  split
  · exact le_max_right _ _
  · exact le_trans (le_of_not_ge (by assumption)) (le_max_left _ _)

lemma basic (x y z : ℝ) : v x ≤ cap x y z :=
  le_trans (le_max_left ..) (le_max_left ..)

lemma pair_cap (x y z : ℝ) : v (x+y) ≤ cap x y z :=
  le_trans (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))

lemma residual_cap {x y z s : ℝ} (hx : x ≤ top) (hy : y ≤ top) (hz : 0 ≤ z) (hs : z ≤ s) :
    max (v x) (greedy s) ≤ cap x y z :=
  (use_small hx hy hz hs).trans (max_le (basic ..)
    ((le_max_left ..).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))))

def one (x : ℝ) := max (v x) (greedy (9/100)) - slack
def two (x y : ℝ) := max (max (v x) (greedy (6/100))) (v (x+y)) - slack
def safe (a b : ℝ) := if b + 2*slack ≤ a then a else 0
def three (x y z : ℝ) := max (max (max (v x) (greedy z)) (v (x+y)))
  (max (safe (v (x+z)) (x+2*y+z)) (safe (v (y+z)) (2*x+y+z))) - slack
def late (x : ℝ) := v x - slack

lemma safe_le (a b : ℝ) (hb : 0 ≤ b) : safe a b ≤ activate a b := by
  unfold safe activate slack
  split_ifs <;> linarith

-- The one- and two-mark levels are valid even with smaller residual
-- coordinates. The last marked primes are not replaced by a cutoff.
theorem one_le {x y z : ℝ} (hx : x ≤ top) (hy : y ≤ 9/100) (hyz : z ≤ y) (hz : 0 ≤ z) :
    one x + slack ≤ cap x y z := by
  rw [one,sub_add_cancel]
  exact residual_cap hx (hy.trans (by norm_num [top])) hz (hyz.trans hy)

theorem two_le {x y z : ℝ} (hx : x ≤ top) (hy : y ≤ x) (hz : 0 ≤ z) (h : z ≤ 6/100) :
    two x y + slack ≤ cap x y z := by
  rw [two,sub_add_cancel]
  exact max_le (residual_cap hx (hy.trans hx) hz h) (pair_cap ..)

theorem three_le {x y z : ℝ} (hx : x ≤ top) (hy : y ≤ x) (hz : 0 ≤ z) (hzy : z ≤ y) :
    three x y z + slack ≤ cap x y z := by
  rw [three,sub_add_cancel]
  refine max_le (max_le (residual_cap hx (hy.trans hx) hz le_rfl) (pair_cap ..)) ?_
  exact (max_le_max (safe_le _ _ (by linarith)) (safe_le _ _ (by linarith))).trans
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

lemma one_floor {x : ℝ} (hx : x ≤ top) : (1+x)/2 - slack ≤ one x := by
  rw [one,v_small hx]
  exact sub_le_sub (le_max_left ..) le_rfl

lemma two_floor {x y : ℝ} (hx : x ≤ top) : (1+x)/2 - slack ≤ two x y := by
  rw [two,v_small hx]
  exact sub_le_sub ((le_max_left ..).trans (le_max_left ..)) le_rfl

lemma three_floor {x y z : ℝ} (hx : x ≤ top) : (1+x)/2 - slack ≤ three x y z := by
  rw [three,v_small hx]
  exact sub_le_sub ((le_max_left ..).trans
    ((le_max_left ..).trans (le_max_left ..))) le_rfl

theorem one_room {x : ℝ} (hx : x ≤ top) :
    2*x + slack < one x ∧ x + 4*(9/100) + slack < one x := by
  have h := one_floor hx
  unfold top at hx
  unfold slack at h ⊢
  constructor <;> linarith

theorem two_room {x y : ℝ} (hx : x ≤ top) (hy : y ≤ 13/100) :
    2*x + slack < two x y ∧ x + 2*y + slack < two x y ∧
      x + y + 2*(6/100) + slack < two x y := by
  have h := two_floor (y := y) hx
  unfold top at hx
  unfold slack at h ⊢
  constructor
  · linarith
  constructor <;> linarith

theorem three_room {x y z : ℝ} (hx : x ≤ top) (hy : y ≤ 13/100) (hz : z ≤ y) :
    2*x + slack < three x y z ∧ x + 2*y + slack < three x y z ∧
      x + y + 2*z + slack < three x y z := by
  have h := three_floor (y := y) (z := z) hx
  unfold top at hx
  unfold slack at h ⊢
  constructor
  · linarith
  constructor <;> linarith

theorem tail_room {x y : ℝ} (hx : x ≤ top) (hy : y ≤ 139/1000) :
    2*x + slack < late x ∧ x + 3*y + slack < late x := by
  rw [late,v_small hx]
  unfold top at hx
  unfold slack
  constructor <;> linarith

theorem old_cut_fails : late top < top + 3*(14/100) := by
  rw [late,v_small le_rfl]
  norm_num [top,slack]

end
end LiS2.Geometry
