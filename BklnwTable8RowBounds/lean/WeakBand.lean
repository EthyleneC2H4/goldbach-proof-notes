import Outcome

/-!
Sharpen the first threshold enough to use exactly the range of Büthe's
published Theorem 2 (1.5), https://arxiv.org/pdf/1511.02032#page=2.
Only a 9*sqrt(x) bound is needed. The interval bound is an input to the
following implications. OpenAI GPT-6 and Codex.
-/
namespace G018Weak
noncomputable section
open G018Bkl G018Phase G018Mesh

def Narrow : Prop := ∀ t : ℝ, 43.6 ≤ t → t ≤ 43.9 → Gain 628299999 t 2.6

theorem sharpen (h : EndSigns) : Narrow := by
  have e := G018Mesh.band data_ok h 43600 300 70 112 628299999 2.6
    verifiedForty (by norm_num) (by decide) (by decide)
    (by norm_num [width]) (by norm_num [width]) (by norm_num) (by norm_num [width])
  intro t ha hb
  exact e t (by norm_num;linarith) (by norm_num;linarith)

def Y : ℝ := 3156000000

theorem top (hRH : RiemannHypothesis) (h : EndSigns) :
    ∀ x : ℝ, Y^2 ≤ x → Relative x (193378/10^13) := by
  intro x hx
  rcases le_total mark40 x with h'|h'
  · exact cut40 hRH x h'
  refine real_bound hRH 628299999 19.114 58.60 Y _ (by norm_num)
    ?_ (by norm_num [Y]) (by norm_num) log_2e8 (by norm_num) 2.6 43.6 43.9 mark40
    (by norm_num) ?_ top40 (sharpen h) (by norm_num [Y]) x hx h'
  · exact_mod_cast odd_param 628299999 (by decide)
  · rw [← le_sub_iff_add_le]
    convert exp_upper (n:=44) (k:=2) (t:=0.2) (x:=Y^2-1)
      (by norm_num) (by norm_num [Y]) using 2
    norm_num

theorem narrow_iff (hRH : RiemannHypothesis) (h : EndSigns) :
    Target ↔ StartOnly Y := by
  rw [reduction hRH]
  refine ⟨fun s x hx hy => s.1 x hx (hy.trans_le (by norm_num [Y,mark40])),fun s => ?_⟩
  refine ⟨?_,fun x hx _ => box45 hRH (phase_tests h).2.1 x hx,
    fun x hx _ => box50 hRH (phase_tests h).2.2 x hx⟩
  intro x hx _
  exact (lt_or_ge x (Y^2)).elim (s x hx) (top hRH h x)

/-- It suffices to improve the absolute error to 9 sqrt x on one interval. -/
def WeakBound :=
  ∀ x : ℝ, Real.exp 40 ≤ x → x < Y^2 → |Chebyshev.psi x - x| ≤ 9*Real.sqrt x

theorem bottom : (480000000:ℝ)^2 ≤ Real.exp 40 := by
  simpa using exp_lower (n:=40) (t:=0) (x:=480000000^2) (by norm_num) (by norm_num)

theorem from_weak (hRH : RiemannHypothesis) (h : EndSigns) (hw : WeakBound) : Target := by
  rw [narrow_iff hRH h]
  intro x hx hy
  have hs := Real.le_sqrt_of_sq_le (bottom.trans hx)
  have hp : 0 < Real.sqrt x := by linarith
  have hc : 9 < (193378/10^13)*Real.sqrt x := by linarith
  apply lt_of_le_of_lt (hw x hx hy)
  have he := mul_lt_mul_of_pos_right hc hp
  rwa [mul_assoc (193378/10^13:ℝ),Real.mul_self_sqrt ((Real.exp_pos _).le.trans hx)] at he

/-- Büthe (2016), Theorem 2, estimate (1.5). -/
def Buthe15 :=
  ∀ x : ℝ, 11 < x → x ≤ 10^19 → |x - Chebyshev.psi x| ≤ 0.94*Real.sqrt x

theorem from_published (hRH : RiemannHypothesis) (h : EndSigns) (hb : Buthe15) : Target := by
  apply from_weak hRH h
  intro x hx hy
  have h0 := bottom.trans hx
  have h1 : x ≤ 10^19 := hy.le.trans (by norm_num [Y])
  rw [abs_sub_comm]
  exact (hb x (by linarith) h1).trans (mul_le_mul_of_nonneg_right
    (by norm_num) (Real.sqrt_nonneg _))

end
end G018Weak
#print axioms G018Weak.narrow_iff
#print axioms G018Weak.from_weak
#print axioms G018Weak.from_published
