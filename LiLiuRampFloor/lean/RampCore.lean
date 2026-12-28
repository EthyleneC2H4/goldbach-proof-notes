import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
Elementary logarithmic Mobius moments with uniform constants.
The quartic weight is 1-4 t^3+3 t^4. The finite alternating sum
uses only a harmonic correction at a finite reference point.
Polynomial identities are verified inside the kernel.
OpenAI GPT-6 with Codex.
-/
namespace G018Ramp
open Finset
noncomputable section
open scoped Classical

def harm (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)
def correction (n : ℕ) : ℝ :=
  harm n - Real.log n - 1/(2*(n:ℝ)) + 1/(12*(n:ℝ)^2)
def tol (n : ℕ) : ℝ := 1/(96*(n:ℝ)^4)

lemma log_window {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    2*(x+x^3/3+x^5/5) ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ 2*(x+x^3/3+x^5/5)+2*(x^7/(1-x^2)) := by
  have g := Real.sum_range_le_log_div hx h 3
  have e := Real.log_div_le_sum_range_add hx h 3
  norm_num [Finset.sum_range_succ] at g e
  constructor <;> linarith only [g,e]

lemma delta_rational {n : ℝ} (hn : 0 < n) :
    let x := 1/(2*n+1)
    let r := 1/(2*n)+1/(2*(n+1))-1/(12*n^2)+1/(12*(n+1)^2)
    r ≤ 2*(x+x^3/3+x^5/5) ∧
      2*(x+x^3/3+x^5/5)+2*(x^7/(1-x^2)) ≤
        r+(1/(96*n^4)-1/(96*(n+1)^4)) := by
  intro x r
  have he : 2*(x+x^3/3+x^5/5) - r =
      (64*n^4+128*n^3+94*n^2+30*n+5)/(60*n^2*(n+1)^2*(2*n+1)^5) := by
    dsimp [x,r]
    field_simp
    ring
  have he' : r+(1/(96*n^4)-1/(96*(n+1)^4)) -
      (2*(x+x^3/3+x^5/5)+2*(x^7/(1-x^2))) =
      (128*n^8+512*n^7+1088*n^6+1472*n^5+1408*n^4+960*n^3+390*n^2+70*n+5)/
      (480*n^4*(n+1)^4*(2*n+1)^5) := by
    have hb : 1-x^2 = 4*n*(n+1)/(2*n+1)^2 := by dsimp [x];field_simp;ring
    rw [hb]
    dsimp [x,r]
    field_simp
    ring
  constructor
  · rw [← sub_nonneg,he]; positivity
  · rw [← sub_nonneg,he'];positivity

theorem correction_step (n : ℕ) (hn : 1 ≤ n) :
    correction (n+1) ≤ correction n ∧ correction n - tol n ≤ correction (n+1) - tol (n+1) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let t : ℝ := 1/(2*n+1)
  have ht : 0 ≤ t := by dsimp [t];positivity
  have ht' : t < 1 := by dsimp [t];rw [div_lt_one (by positivity)];linarith
  have leq : (1+t)/(1-t) = ((n:ℝ)+1)/n := by
    rw [div_eq_div_iff (by linarith:1-t ≠ 0) hn'.ne']
    dsimp [t];field_simp;ring
  have g := log_window ht ht'
  rw [leq,Real.log_div (by positivity) hn'.ne'] at g
  have z := delta_rational hn'
  have x := z.1.trans g.1
  have y := g.2.trans z.2
  have hh : harm (n+1)=harm n+1/((n:ℝ)+1) := sum_range_succ _ _
  have hh' : 1/((n:ℝ)+1)=2*(1/(2*((n:ℝ)+1))) := by field_simp
  unfold correction tol
  rw [hh,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [x,y,hh']

lemma correction_pair {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    correction m ≤ correction n ∧ correction n - tol n ≤ correction m - tol m := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ m hm ih =>
    obtain ⟨h₁,h₂⟩ := correction_step m (by omega)
    exact ⟨h₁.trans ih.1,ih.2.trans h₂⟩

lemma constant_bound {m : ℕ} (hm : 8 ≤ m) :
    |correction m - 7/12| ≤ 0.0062 := by
  obtain ⟨h1,h2⟩ := correction_pair (by decide:1≤8) hm
  have he : correction 8 = 761/280 - 3*Real.log 2 - 1/16 + 1/768 := by
    have hu : Real.log 8 = 3*Real.log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    norm_num [correction, harm, Finset.sum_range_succ,hu]
  have ht : tol 8 = 1/393216 := by norm_num [tol]
  have hp : 0 ≤ tol m := by unfold tol;positivity
  rw [abs_le]
  constructor <;> linarith only [he,ht,h1,h2,hp,Real.log_two_gt_d9,Real.log_two_lt_d9]

-- Integer polynomial certificates for the remainder in the smoothed
-- harmonic sum. The polynomial identities are checked by ring.
def cal (n h : ℝ) : ℝ :=
  1/(2*n)-1/(12*n^2)+7/12 - (2*n*(n+1)*(2*n+1))/(3*(n+h)^3) +
    3*n^2*(n+1)^2/(4*(n+h)^4) -
    2*(h/(2*n+h)+(h/(2*n+h))^3/3)
def rest (n h : ℝ) := h^5/(2*n*(n+h)*(2*n+h)^3)

def polyLo (n h : ℝ) : ℝ :=
  -h^8*n/2 - 43*h^7*n^2/12 + h^7*n/2 - h^7/12 - 43*h^6*n^3/3 + 5*h^6*n^2 - 5*h^6*n/6 - 32*h^5*n^4 + 21*h^5*n^3 - 7*h^5*n^2/2 - 36*h^4*n^5 + 46*h^4*n^4 - 26*h^4*n^3/3 + 7*h^4*n^2/50 - 16*h^3*n^6 + 52*h^3*n^5 - 44*h^3*n^4/3 + 49*h^3*n^3/50 + 24*h^2*n^6 - 16*h^2*n^5 + 63*h^2*n^4/25 - 8*h*n^6 + 14*h*n^5/5 + 28*n^6/25

lemma identityLo {n h : ℝ} (hn : 0 < n) (hh : 0 ≤ h) :
    polyLo n h = (n^2*(n+h)^4*(2*n+h)^3)*(cal n h - rest n h + 7/(50*(n+h)^3)) := by
  unfold polyLo cal rest
  field_simp
  ring

set_option maxHeartbeats 4000000 in
private lemma segmentLo0 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 2*h-0) (hb : 0 ≤ 1-2*h) : 0 ≤ polyLo (u+1) h := by
  have e : 38400 * polyLo (u+1) h =
        (2*h-0)^0*(1-2*h)^8*(43008 + 258048*u^1 + 645120*u^2 + 860160*u^3 + 645120*u^4 + 258048*u^5 + 43008*u^6) +
        (2*h-0)^1*(1-2*h)^7*(244224 + 1411584*u^1 + 3394560*u^2 + 4346880*u^3 + 3125760*u^4 + 1196544*u^5 + 190464*u^6) +
        (2*h-0)^2*(1-2*h)^6*(606336 + 3366912*u^1 + 7763712*u^2 + 9512448*u^3 + 6529152*u^4 + 2379264*u^5 + 359424*u^6) +
        (2*h-0)^3*(1-2*h)^5*(1024864 + 5528608*u^1 + 12358944*u^2 + 14642272*u^3 + 9686272*u^4 + 3387648*u^5 + 488448*u^6) +
        (2*h-0)^4*(1-2*h)^4*(1570096 + 8429312*u^1 + 18726576*u^2 + 22011040*u^3 + 14415680*u^4 + 4978560*u^5 + 706560*u^6) +
        (2*h-0)^5*(1-2*h)^3*(2001672 + 10728256*u^1 + 23749224*u^2 + 27770160*u^3 + 18069760*u^4 + 6194688*u^5 + 872448*u^6) +
        (2*h-0)^6*(1-2*h)^2*(1656420 + 8788916*u^1 + 19221576*u^2 + 22171640*u^3 + 14218240*u^4 + 4802304*u^5 + 666624*u^6) +
        (2*h-0)^7*(1-2*h)^1*(735450 + 3850040*u^1 + 8287301*u^2 + 9393408*u^3 + 5914112*u^4 + 1960704*u^5 + 267264*u^6) +
        (2*h-0)^8*(1-2*h)^0*(130275 + 675225*u^1 + 1433045*u^2 + 1597432*u^3 + 987712*u^4 + 321408*u^5 + 43008*u^6) := by
    unfold polyLo
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<38400)
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma segmentLo1 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 2*h-1) (hb : 0 ≤ 2-2*h) : 0 ≤ polyLo (u+1) h := by
  have e : 38400 * polyLo (u+1) h =
        (2*h-1)^0*(2-2*h)^8*(130275 + 675225*u^1 + 1433045*u^2 + 1597432*u^3 + 987712*u^4 + 321408*u^5 + 43008*u^6) +
        (2*h-1)^1*(2-2*h)^7*(1348950 + 6953560*u^1 + 14641419*u^2 + 16165504*u^3 + 9889280*u^4 + 3181824*u^5 + 420864*u^6) +
        (2*h-1)^2*(2-2*h)^6*(5950920 + 30513556*u^1 + 63700402*u^2 + 69576312*u^3 + 42044416*u^4 + 13350144*u^5 + 1741824*u^6) +
        (2*h-1)^3*(2-2*h)^5*(14460768 + 73836176*u^1 + 152780564*u^2 + 164892784*u^3 + 98258688*u^4 + 30724608*u^5 + 3944448*u^6) +
        (2*h-1)^4*(2-2*h)^4*(20920576 + 106722512*u^1 + 219095016*u^2 + 233577440*u^3 + 137098560*u^4 + 42149760*u^5 + 5314560*u^6) +
        (2*h-1)^5*(2-2*h)^3*(18097024 + 92983008*u^1 + 190064944*u^2 + 200391712*u^3 + 115844352*u^4 + 34990848*u^5 + 4328448*u^6) +
        (2*h-1)^6*(2-2*h)^2*(8776896 + 46354432*u^1 + 95238560*u^2 + 99732544*u^3 + 56881280*u^4 + 16886784*u^5 + 2049024*u^6) +
        (2*h-1)^7*(2-2*h)^1*(1944704 + 11274624*u^1 + 23935296*u^2 + 25214592*u^3 + 14273536*u^4 + 4176384*u^5 + 497664*u^6) +
        (2*h-1)^8*(2-2*h)^0*(72704 + 781568*u^1 + 1955200*u^2 + 2180864*u^3 + 1253888*u^4 + 365568*u^5 + 43008*u^6) := by
    unfold polyLo
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<38400)
  rw [e]
  positivity

theorem nonnegLo {n h : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ h) (hb : h ≤ 1) :
    0 ≤ polyLo n h := by
  have hu : 0 ≤ n-1 := by linarith
  rw [show n = n-1+1 by ring]
  by_cases h0 : 2*h ≤ 1
  · exact segmentLo0 hu (by linarith) (by linarith)
  exact segmentLo1 hu (by linarith) (by linarith)

def polyHi (n h : ℝ) : ℝ :=
  25*h^7*n^4/12 - h^7*n^3/2 + h^7*n^2/12 - h^7/96 + 77*h^6*n^5/6 - 5*h^6*n^4 + 5*h^6*n^3/6 - 5*h^6*n/48 + 63*h^5*n^6/2 - 21*h^5*n^5 + 7*h^5*n^4/2 - 7*h^5*n^2/16 + 36*h^4*n^7 - 46*h^4*n^6 + 26*h^4*n^5/3 + 7*h^4*n^4/50 - h^4*n^3 + 16*h^3*n^8 - 52*h^3*n^7 + 44*h^3*n^6/3 + 49*h^3*n^5/50 - 43*h^3*n^4/32 - 24*h^2*n^8 + 16*h^2*n^7 + 63*h^2*n^6/25 - 17*h^2*n^5/16 + 8*h*n^8 + 14*h*n^7/5 - 11*h*n^6/24 + 28*n^8/25 - n^7/12

lemma identityHi {n h : ℝ} (hn : 0 < n) (hh : 0 ≤ h) :
    polyHi n h = (n^4*(n+h)^4*(2*n+h)^3)*(7/(50*(n+h)^3)-cal n h-1/(96*n^4)) := by
  unfold polyHi cal
  field_simp
  ring

set_option maxHeartbeats 4000000 in
private lemma segmentHi0 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 4*h-0) (hb : 0 ≤ 1-4*h) : 0 ≤ polyHi (u+1) h := by
  have e : 39321600 * polyHi (u+1) h =
        (4*h-0)^0*(1-4*h)^7*(40763392 + 329383936*u^1 + 1164312576*u^2 + 2351562752*u^3 + 2968125440*u^4 + 2397437952*u^5 + 1210187776*u^6 + 349044736*u^7 + 44040192*u^8) +
        (4*h-0)^1*(1-4*h)^6*(387006464 + 3100475392*u^1 + 10862641152*u^2 + 21738225664*u^3 + 27177697280*u^4 + 21737078784*u^5 + 10861494272*u^6 + 3099983872*u^7 + 386924544*u^8) +
        (4*h-0)^2*(1-4*h)^5*(1449928704 + 11513284608*u^1 + 39966314496*u^2 + 79217528832*u^3 + 98062878720*u^4 + 77633562624*u^5 + 38384959488*u^6 + 10837426176*u^7 + 1337720832*u^8) +
        (4*h-0)^3*(1-4*h)^4*(2857934592 + 22496506880*u^1 + 77383457280*u^2 + 151934192640*u^3 + 186240597760*u^4 + 145956206592*u^5 + 71419576320*u^6 + 19950632960*u^7 + 2435973120*u^8) +
        (4*h-0)^4*(1-4*h)^3*(3245524992 + 25336846336*u^1 + 86395684864*u^2 + 168086767616*u^3 + 204097388544*u^4 + 158395506688*u^5 + 76733665280*u^6 + 21216911360*u^7 + 2563768320*u^8) +
        (4*h-0)^5*(1-4*h)^2*(2139709536 + 16578005184*u^1 + 56071272288*u^2 + 108156533760*u^3 + 130156787712*u^4 + 100081373184*u^5 + 48025871616*u^6 + 13151379456*u^7 + 1573650432*u^8) +
        (4*h-0)^6*(1-4*h)^1*(761716184 + 5862687640*u^1 + 19684373504*u^2 + 37671353792*u^3 + 44959280832*u^4 + 34273769792*u^5 + 16301906432*u^6 + 4424015872*u^7 + 524550144*u^8) +
        (4*h-0)^7*(1-4*h)^0*(113286655 + 867231864*u^1 + 2893341320*u^2 + 5498279728*u^3 + 6512595784*u^4 + 4925618496*u^5 + 2323776768*u^6 + 625401856*u^7 + 73531392*u^8) := by
    unfold polyHi
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<39321600)
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma segmentHi1 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 4*h-1) (hb : 0 ≤ 2-4*h) : 0 ≤ polyHi (u+1) h := by
  have e : 39321600 * polyHi (u+1) h =
        (4*h-1)^0*(2-4*h)^7*(113286655 + 867231864*u^1 + 2893341320*u^2 + 5498279728*u^3 + 6512595784*u^4 + 4925618496*u^5 + 2323776768*u^6 + 625401856*u^7 + 73531392*u^8) +
        (4*h-1)^1*(2-4*h)^6*(824296986 + 6278558456*u^1 + 20822404976*u^2 + 39304562400*u^3 + 46217060144*u^4 + 34684889152*u^5 + 16230968320*u^6 + 4331610112*u^7 + 504889344*u^8) +
        (4*h-1)^2*(2-4*h)^5*(2515194348 + 19073230080*u^1 + 62899461120*u^2 + 117955785408*u^3 + 137703463584*u^4 + 102548089344*u^5 + 47600242944*u^6 + 12596944896*u^7 + 1455685632*u^8) +
        (4*h-1)^3*(2-4*h)^4*(4168862728 + 31506869024*u^1 + 103390197376*u^2 + 192715666304*u^3 + 223440458176*u^4 + 165165216512*u^5 + 76068160000*u^6 + 19968450560*u^7 + 2288517120*u^8) +
        (4*h-1)^4*(2-4*h)^3*(4048053456 + 30541764992*u^1 + 99840248448*u^2 + 185121443072*u^3 + 213301703808*u^4 + 156590271488*u^5 + 71595079680*u^6 + 18653020160*u^7 + 2121400320*u^8) +
        (4*h-1)^5*(2-4*h)^2*(2298589920 + 17356638336*u^1 + 56615501568*u^2 + 104546972160*u^3 + 119823366912*u^4 + 87432250368*u^5 + 39714705408*u^6 + 10277093376*u^7 + 1160773632*u^8) +
        (4*h-1)^6*(2-4*h)^1*(705384000 + 5350599680*u^1 + 17455936512*u^2 + 32153949184*u^3 + 36700930560*u^4 + 26644234240*u^5 + 12034969600*u^6 + 3096051712*u^7 + 347602944*u^8) +
        (4*h-1)^7*(2-4*h)^0*(90172800 + 690777600*u^1 + 2260910080*u^2 + 4162275328*u^3 + 4737813504*u^4 + 3425857536*u^5 + 1540235264*u^6 + 394264576*u^7 + 44040192*u^8) := by
    unfold polyHi
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<39321600)
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma segmentHi2 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 4*h-2) (hb : 0 ≤ 3-4*h) : 0 ≤ polyHi (u+1) h := by
  have e : 39321600 * polyHi (u+1) h =
        (4*h-2)^0*(3-4*h)^7*(90172800 + 690777600*u^1 + 2260910080*u^2 + 4162275328*u^3 + 4737813504*u^4 + 3425857536*u^5 + 1540235264*u^6 + 394264576*u^7 + 44040192*u^8) +
        (4*h-2)^1*(3-4*h)^6*(557035200 + 4320286720*u^1 + 14196804608*u^2 + 26117905408*u^3 + 29628458496*u^4 + 21317771264*u^5 + 9528324096*u^6 + 2423652352*u^7 + 268959744*u^8) +
        (4*h-2)^2*(3-4*h)^5*(1408497120 + 11174760576*u^1 + 37060710144*u^2 + 68330709504*u^3 + 77388534528*u^4 + 55473472512*u^5 + 24674832384*u^6 + 6242697216*u^7 + 688914432*u^8) +
        (4*h-2)^3*(3-4*h)^4*(1863189744 + 15406365568*u^1 + 52013398912*u^2 + 96548419328*u^3 + 109463912832*u^4 + 78318287872*u^5 + 34719672320*u^6 + 8748892160*u^7 + 961413120*u^8) +
        (4*h-2)^4*(3-4*h)^3*(1363359880 + 12177789728*u^1 + 42448075392*u^2 + 79865322368*u^3 + 90988176832*u^4 + 65135801088*u^5 + 28832350720*u^6 + 7247912960*u^7 + 794296320*u^8) +
        (4*h-2)^5*(3-4*h)^2*(535854276 + 5555315136*u^1 + 20422696704*u^2 + 39282567744*u^3 + 45155087328*u^4 + 32416770048*u^5 + 14348630784*u^6 + 3602128896*u^7 + 394002432*u^8) +
        (4*h-2)^6*(3-4*h)^1*(103041738 + 1415879800*u^1 + 5607009648*u^2 + 11082114528*u^3 + 12865317296*u^4 + 9257673792*u^5 + 4093034496*u^6 + 1024663552*u^7 + 111673344*u^8) +
        (4*h-2)^7*(3-4*h)^0*(8996293 + 177257080*u^1 + 743831640*u^2 + 1491548048*u^3 + 1732388504*u^4 + 1239975744*u^5 + 543825664*u^6 + 134864896*u^7 + 14548992*u^8) := by
    unfold polyHi
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<39321600)
  rw [e]
  positivity

set_option maxHeartbeats 4000000 in
private lemma segmentHi3 {u h : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ 4*h-3) (hb : 0 ≤ 4-4*h) : 0 ≤ polyHi (u+1) h := by
  have e : 39321600 * polyHi (u+1) h =
        (4*h-3)^0*(4-4*h)^7*(8996293 + 177257080*u^1 + 743831640*u^2 + 1491548048*u^3 + 1732388504*u^4 + 1239975744*u^5 + 543825664*u^6 + 134864896*u^7 + 14548992*u^8) +
        (4*h-3)^1*(4-4*h)^6*(22906364 + 1065719320*u^1 + 4806633312*u^2 + 9799558144*u^3 + 11388121760*u^4 + 8101986624*u^5 + 3520524800*u^6 + 863444992*u^7 + 92012544*u^8) +
        (4*h-3)^2*(4-4*h)^5*(55042032 + 3454352256*u^1 + 15620438688*u^2 + 31587229440*u^3 + 36291914112*u^4 + 25482647040*u^5 + 10913572608*u^6 + 2634817536*u^7 + 276037632*u^8) +
        (4*h-3)^3*(4-4*h)^4*(331640640 + 8054556032*u^1 + 33631171968*u^2 + 65666936832*u^3 + 73712439808*u^4 + 50764680192*u^5 + 21343073280*u^6 + 5055733760*u^7 + 519045120*u^8) +
        (4*h-3)^4*(4-4*h)^3*(941727744 + 12919849984*u^1 + 48760838656*u^2 + 91057132544*u^3 + 99448786176*u^4 + 67061291008*u^5 + 27662950400*u^6 + 6428917760*u^7 + 646840320*u^8) +
        (4*h-3)^5*(4-4*h)^2*(1233838080 + 12727296000*u^1 + 44254156800*u^2 + 79410290688*u^3 + 84574608384*u^4 + 55940622336*u^5 + 22679814144*u^6 + 5181014016*u^7 + 511967232*u^8) +
        (4*h-3)^6*(4-4*h)^1*(768475136 + 6795821056*u^1 + 22282797056*u^2 + 38738739200*u^3 + 40395730944*u^4 + 26275069952*u^5 + 10491576320*u^6 + 2360737792*u^7 + 229638144*u^8) +
        (4*h-3)^7*(4-4*h)^0*(185860096 + 1499725824*u^1 + 4715970560*u^2 + 7997882368*u^3 + 8193654784*u^4 + 5251694592*u^5 + 2068512768*u^6 + 459145216*u^7 + 44040192*u^8) := by
    unfold polyHi
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<39321600)
  rw [e]
  positivity

theorem nonnegHi {n h : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ h) (hb : h ≤ 1) :
    0 ≤ polyHi n h := by
  have hu : 0 ≤ n-1 := by linarith
  rw [show n = n-1+1 by ring]
  by_cases h0 : 4*h ≤ 1
  · exact segmentHi0 hu (by linarith) (by linarith)
  by_cases h1 : 4*h ≤ 2
  · exact segmentHi1 hu (by linarith) (by linarith)
  by_cases h2 : 4*h ≤ 3
  · exact segmentHi2 hu (by linarith) (by linarith)
  exact segmentHi3 hu (by linarith) (by linarith)

def weight (x : ℝ) := 1-4*x^3+3*x^4
def smooth (n : ℕ) (y : ℝ) := ∑ i ∈ Icc 1 n, weight ((i:ℝ)/y) / i

theorem smooth_eq (n : ℕ) {y : ℝ} (hy : 0 < y) :
    smooth n y = harm n - 2*n*((n:ℝ)+1)*(2*n+1)/(3*y^3)
      + 3*(n:ℝ)^2*((n:ℝ)+1)^2/(4*y^4) := by
  induction n with
  | zero => simp [smooth,harm]
  | succ n ih =>
    have he : smooth (n+1) y = weight (((n:ℝ)+1)/y) / ((n:ℝ)+1) + smooth n y := by
      unfold smooth
      rw [← insert_Icc_right_eq_Icc_add_one (by omega),sum_insert (by simp)]
      push_cast
      rfl
    rw [he,ih,show harm (n+1) = harm n + 1/((n:ℝ)+1) from sum_range_succ _ _]
    unfold weight
    push_cast
    field_simp
    ring

theorem log_short {n h : ℝ} (hn : 0 < n) (hh : 0 ≤ h) :
    let u := h/(2*n+h)
    let L := 2*(u+u^3/3)
    L ≤ Real.log (n+h) - Real.log n ∧
    Real.log (n+h) - Real.log n ≤ L + rest n h := by
  intro u L
  have hu : 0 ≤ u := by unfold u;positivity
  have hu' : u < 1 := by unfold u;rw [div_lt_one (by positivity)];linarith
  have h1 := Real.sum_range_le_log_div hu hu' 2
  have h2 := Real.log_div_le_sum_range_add hu hu' 2
  have e : (1+u)/(1-u)=(n+h)/n := by
    rw [div_eq_div_iff (by linarith:1-u ≠ 0) hn.ne']
    dsimp [u];field_simp;ring
  rw [e,Real.log_div (by positivity) hn.ne'] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have he : 2*(u^5/(1-u^2)) = rest n h := by
    have hb : 1-u^2 = 4*n*(n+h)/(2*n+h)^2 := by dsimp [u];field_simp;ring
    rw [hb];unfold rest u
    field_simp
    ring
  unfold L
  constructor <;> linarith only [h1,h2,he]

lemma residual_bounds {n h : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ h) (hu : h ≤ 1) :
    0 ≤ cal n h - rest n h + 7/(50*(n+h)^3) ∧
    0 ≤ 7/(50*(n+h)^3) - cal n h - 1/(96*n^4) := by
  have hp : 0 < n := by linarith
  have l := nonnegLo hn hl hu
  have u := nonnegHi hn hl hu
  rw [identityLo hp hl] at l
  rw [identityHi hp hl] at u
  exact ⟨nonneg_of_mul_nonneg_right l (by positivity),
         nonneg_of_mul_nonneg_right u (by positivity)⟩

def remainder (y : ℝ) (M : ℕ) :=
  smooth ⌊y⌋₊ y - Real.log y - (correction M - 7/12)

theorem remainder_bound {y : ℝ} {M : ℕ} (hl : 1 ≤ y) (hu : ⌊y⌋₊ ≤ M) :
    |remainder y M| ≤ 7/(50*y^3) := by
  let n := ⌊y⌋₊
  let h := y-(n:ℝ)
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hl)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hy : 0 < y := by linarith
  have ha : 0 ≤ h := sub_nonneg.mpr (Nat.floor_le hy.le)
  have hb : h ≤ 1 := by have hh : y < (n:ℝ)+1 := Nat.lt_floor_add_one y; unfold h;linarith
  have ee : (n:ℝ)+h = y := by dsimp [h];ring
  obtain ⟨h₁,h₂⟩ := residual_bounds hn' ha hb
  obtain ⟨h₃,h₄⟩ := log_short hp ha
  obtain ⟨h₅,h₆⟩ := correction_pair hn hu
  have h₇ : 0 ≤ tol M := by unfold tol;positivity
  unfold cal at h₁ h₂
  rw [ee] at h₁ h₂ h₃ h₄
  have he : tol n = 1/(96*(n:ℝ)^4) := rfl
  have hh : correction n = harm n - Real.log n - 1/(2*(n:ℝ)) + 1/(12*(n:ℝ)^2) := rfl
  rw [he] at h₆
  change |smooth n y - Real.log y - (correction M - 7/12)| ≤ _
  rw [smooth_eq n hy,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hh]

def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ)

lemma mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  rcases ArithmeticFunction.moebius_eq_or d with e|e|e <;> norm_num [e]

lemma mu_sum (m : ℕ) : ∑ d ∈ m.divisors, mu d = if m = 1 then 1 else 0 := by
  have h : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
      if m = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  unfold mu
  rw [← Int.cast_sum,h]
  split <;> simp

theorem convolution {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 m, mu d * ∑ k ∈ Icc 1 (m/d), f (d*k)) = f 1 := by
  have h : (∑ d ∈ Icc 1 m, ∑ k ∈ Icc 1 (m/d), mu d * f (d*k)) =
      ∑ n ∈ Icc 1 m, ∑ d ∈ n.divisors, mu d * f n := by
    rw [Finset.sum_sigma' (σ := fun _ => ℕ), Finset.sum_sigma' (σ := fun _ => ℕ)]
    refine Finset.sum_bij' (fun t _ => ⟨t.1*t.2,t.1⟩)
      (fun t _ => ⟨t.2,t.1/t.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,k⟩ h
      simp only [mem_sigma,mem_Icc] at h ⊢
      obtain ⟨⟨hd,_⟩,⟨hk,hle⟩⟩ := h
      have hp : 0 < d*k := Nat.mul_pos hd hk
      exact ⟨⟨hp, (Nat.mul_comm k d) ▸ (Nat.le_div_iff_mul_le hd).mp hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
    · rintro ⟨n,d⟩ h
      simp only [mem_sigma,mem_Icc] at h ⊢
      have hp := Nat.pos_of_mem_divisors h.2
      have hl := Nat.le_of_dvd h.1.1 (Nat.mem_divisors.mp h.2).1
      exact ⟨⟨hp,hl.trans h.1.2⟩,Nat.div_pos hl hp,Nat.div_le_div_right h.1.2⟩
    · rintro ⟨d,k⟩ h
      simp only [mem_sigma,mem_Icc] at h
      simp [Nat.mul_div_cancel_left k h.1.1]
    · rintro ⟨n,d⟩ h
      simp only [mem_sigma] at h
      simp [Nat.mul_div_cancel' (Nat.mem_divisors.mp h.2).1]
    · rintro ⟨d,k⟩ _;rfl
  simp only [Finset.mul_sum]
  rw [h]
  simp only [← Finset.sum_mul,mu_sum,ite_mul,one_mul,zero_mul]
  simp [hm]

def firstMoment (m : ℕ) := ∑ d ∈ Icc 1 m, mu d / d
def logMoment (x : ℝ) := ∑ d ∈ Icc 1 ⌊x⌋₊, mu d / d * Real.log (x/d)

theorem moment_cap {m : ℕ} (hm : 1 ≤ m) : |firstMoment m| ≤ 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : ∑ d ∈ Icc 1 m, mu d * ((m/d:ℕ):ℝ) = 1 := by
    simpa only [sum_const,Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,mul_one]
      using convolution hm (fun _ => 1)
  let rem := fun d : ℕ => mu d * ((m:ℝ) / d - ((m/d:ℕ):ℝ))
  have hf : (m:ℝ)*firstMoment m - 1 = ∑ d ∈ Icc 1 m, rem d := by
    unfold firstMoment
    rw [← he, Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun d _ => by unfold rem;ring)
  have h₁ : (∑ d ∈ Icc 1 m, rem d) = ∑ d ∈ Icc 2 m, rem d := by
    symm
    apply sum_subset (Icc_subset_Icc_left (by decide:1≤2))
    intro i hi hj
    simp only [mem_Icc] at hi hj
    rw [show i=1 by omega]
    simp [rem]
  have h₂ : |∑ d ∈ Icc 2 m, rem d| ≤ (m:ℝ)-1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Icc 2 m, (1:ℝ) := by
        apply sum_le_sum
        intro d hd
        have h0 : 0<d := by have := (mem_Icc.mp hd).1;omega
        have hdd : (0:ℝ)<d := by exact_mod_cast h0
        have hl : ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d := (le_div_iff₀ hdd).mpr (by
          exact_mod_cast Nat.div_mul_le_self m d)
        have hu : (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := by
          rw [div_lt_iff₀ hdd]
          exact_mod_cast (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self (m/d))
        unfold rem
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
        exact (mul_le_mul_of_nonneg_right (mu_le d) (sub_nonneg.mpr hl)).trans (by linarith)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.cast_sub (by omega)]
        push_cast;ring
  rw [← h₁,← hf,abs_le] at h₂
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hm';linarith
  · apply le_of_mul_le_mul_left _ hm';linarith

theorem smooth_inv {x : ℝ} (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, mu d / d * smooth ⌊x/d⌋₊ (x/d)) = weight (1/x) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hx' : 0 < x := by linarith
  have hh := convolution hn (fun n => weight ((n:ℝ)/x)/n)
  simp only [Nat.cast_one,div_one] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_Icc.mp hd).1
  rw [smooth,Nat.floor_div_natCast,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_Icc.mp hk).1
  rw [Nat.cast_mul,show (k:ℝ)/(x/d)=(d:ℝ)*k/x by field_simp]
  ring

lemma squares_le {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, (d:ℝ)^2) ≤ x*(x+1)*(2*x+1)/6 := by
  have h : ∀ n : ℕ, (∑ d ∈ Icc 1 n, (d:ℝ)^2) = n*((n:ℝ)+1)*(2*n+1)/6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← insert_Icc_right_eq_Icc_add_one (by omega),sum_insert (by simp),ih]
      push_cast;ring
  rw [h]
  have := Nat.floor_le hx
  gcongr

lemma bound_remainders {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hm : ⌊x⌋₊ ≤ M) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, mu d/d * remainder (x/d) M| ≤
      (7/(50*x^3))*(x*(x+1)*(2*x+1)/6) := by
  have hx' : 0 < x := by linarith
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le hx'.le) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hu⟩ := mem_Icc.mp hd
  have hp' : (0:ℝ) < d := by exact_mod_cast hp
  have hq : 1 ≤ x/d := (one_le_div hp').mpr ((Nat.le_floor_iff hx'.le).mp hu)
  have hf : ⌊x/d⌋₊ ≤ M := by rw [Nat.floor_div_natCast];exact (Nat.div_le_self _ _).trans hm
  rw [abs_mul,abs_div,abs_of_pos hp']
  have h₁ := div_le_div_of_nonneg_right (mu_le d) hp'.le
  refine (mul_le_mul h₁ (remainder_bound hq hf) (abs_nonneg _) (by positivity)).trans ?_
  apply le_of_eq;field_simp

def allowance (x : ℝ) := 0.0062 + 7/(50*x^3)*(x*(x+1)*(2*x+1)/6)

theorem logMoment_approx {x : ℝ} (hx : 1 ≤ x) :
    |weight (1/x)-logMoment x| ≤ allowance x := by
  let M := max 8 ⌊x⌋₊
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 : ⌊x⌋₊ ≤ M := le_max_right _ _
  have h3 : 8 ≤ M := le_max_left _ _
  have he : weight (1/x) - logMoment x =
      firstMoment ⌊x⌋₊ * (correction M-7/12) +
      ∑ d ∈ Icc 1 ⌊x⌋₊, mu d / d * remainder (x/d) M := by
    rw [← smooth_inv hx,logMoment,firstMoment,Finset.sum_mul,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun d _ => by unfold remainder;ring
  rw [he,allowance]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (bound_remainders hx h2)
  rw [abs_mul]
  exact (mul_le_mul (moment_cap h1) (constant_bound h3) (abs_nonneg _) zero_le_one).trans
    (by norm_num)

lemma upper_easy {x : ℝ} (hx : 1 ≤ x) : weight (1/x) + allowance x ≤ 1.07 := by
  have hp : 0 < x := by linarith
  have he : weight (1/x) + allowance x ≤
      1 - 1/x^3 + allowance x := by
    rw [weight,add_le_add_iff_right]
    field_simp
    linarith
  refine he.trans ?_
  unfold allowance
  field_simp
  have ha := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-3))
  have hb := sq_nonneg (x-4)
  have hc := mul_nonneg hp.le (sq_nonneg (x-4))
  nlinarith only [ha,hb,hc,hx,hp,sq_nonneg x]

lemma lower_twenty {x : ℝ} (hx : 20 ≤ x) : 0.94 ≤ weight (1/x)-allowance x := by
  have hp : 0 < x := by linarith
  have he : 1-4/x^3 ≤ weight (1/x) := by
    unfold weight
    field_simp
    linarith
  refine le_trans ?_ (sub_le_sub he (le_refl (allowance x)))
  unfold allowance
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),
    mul_le_mul_of_nonneg_right hx hp.le,hx]

lemma lower_three {x : ℝ} (hx : 3 ≤ x) : 0.7 ≤ weight (1/x)-allowance x := by
  have hp : 0 < x := by linarith
  have he : 1-4/x^3 ≤ weight (1/x) := by
    unfold weight
    field_simp
    linarith
  refine le_trans ?_ (sub_le_sub he (le_refl (allowance x)))
  unfold allowance
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),
    mul_le_mul_of_nonneg_right hx hp.le,hx]

theorem logMoment_upper {x : ℝ} (hx : 1 ≤ x) : logMoment x ≤ 1.07 := by
  linarith only [(abs_le.mp (logMoment_approx hx)).1,upper_easy hx]

theorem logMoment_lower {x : ℝ} (hx : 20 ≤ x) : 0.94 ≤ logMoment x := by
  linarith only [(abs_le.mp (logMoment_approx (by linarith : 1 ≤ x))).2,lower_twenty hx]

theorem logMoment_basic {x : ℝ} (hx : 3 ≤ x) : 0.7 ≤ logMoment x := by
  linarith only [(abs_le.mp (logMoment_approx (by linarith : 1 ≤ x))).2,lower_three hx]

lemma mu_one : mu 1 = 1 := by
  simpa using mu_sum 1

theorem logMoment_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logMoment x := by
  rcases lt_or_ge x 3 with h|h
  · have h1 := Nat.le_floor (by exact_mod_cast hx : (↑(1:ℕ):ℝ) ≤ x)
    have h2 : ⌊x⌋₊ < 3 := Nat.floor_lt (by linarith) |>.mpr (by exact_mod_cast h)
    unfold logMoment
    interval_cases hh : ⌊x⌋₊
    · simp [mu_one, Real.log_nonneg hx]
    · have ht : mu 2 = -1 := by
        unfold mu;rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two];norm_num
      rw [show Icc 1 (2:ℕ) = {1,2} by decide]
      have hl := Real.log_nonneg hx
      have hu : Real.log (x/2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
      norm_num [mu_one,ht]
      linarith
  · exact le_trans (by norm_num) (logMoment_basic h)

def coef (w : ℕ → ℝ) (n : ℕ) := mu n / n * ∏ p ∈ n.primeFactors, w p
def moment (w : ℕ → ℝ) (x : ℝ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, coef w d * Real.log (x/d)
def remove (w : ℕ → ℝ) (p : ℕ) := fun r => if r = p then 0 else w r

lemma moment_empty (w : ℕ → ℝ) {x : ℝ} (h : x < 1) : moment w x = 0 := by
  rw [moment,Nat.floor_eq_zero.mpr h]
  simp

lemma same_coef {p n : ℕ} (w : ℕ → ℝ) (h : ¬ p ∣ n) : coef (remove w p) n = coef w n := by
  unfold coef
  apply congrArg (fun z : ℝ => mu n / n * z)
  refine prod_congr rfl fun q hq => ?_
  have he : q ≠ p := by rintro rfl;exact h (Nat.dvd_of_mem_primeFactors hq)
  exact ite_eq_right he

lemma zero_coef {p n : ℕ} (w : ℕ → ℝ) (hp : p.Prime) (hn : 0 < n) (h : p ∣ n) :
    coef (remove w p) n = 0 := by
  unfold coef
  have ht : ∏ q ∈ n.primeFactors, remove w p q = 0 :=
    prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩) (by simp [remove])
  rw [ht,mul_zero]

lemma mult_coef {p n : ℕ} (w : ℕ → ℝ) (hp : p.Prime) (hn : 0 < n) :
    coef w (p*n) = -(w p / p)*coef (remove w p) n := by
  by_cases h : p ∣ n
  · have hsq : ¬Squarefree (p*n) := by
      intro ht
      exact hp.ne_one (Nat.isUnit_iff.mp (ht p (Nat.mul_dvd_mul_left p h)))
    rw [zero_coef w hp hn h,mul_zero,coef,mu,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp
  · have hj : p ∉ n.primeFactors := fun ht => h (Nat.dvd_of_mem_primeFactors ht)
    have hmu : mu (p*n) = -mu n := by
      rw [mu,mu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one,ArithmeticFunction.moebius_apply_prime hp]
      push_cast;ring
    rw [same_coef w h,coef,coef,hmu,Nat.primeFactors_mul hp.ne_zero hn.ne',
      hp.primeFactors,singleton_union,prod_insert hj,Nat.cast_mul]
    ring

theorem remove_identity {p : ℕ} (w : ℕ → ℝ) (hp : p.Prime) (x : ℝ) :
    moment w x = moment (remove w p) x - w p / p * moment (remove w p) (x/p) := by
  let V := Icc 1 ⌊x⌋₊
  let H := fun d : ℕ => coef w d * Real.log (x/d)
  have hp0 := hp.pos
  have hrs : ∑ d ∈ V.filter (fun d => ¬ p ∣ d), H d = moment (remove w p) x := by
    rw [sum_filter,moment]
    apply sum_congr rfl
    intro n hn
    have hn' := (mem_Icc.mp hn).1
    by_cases e : p ∣ n
    · rw [ite_eq_right (by simpa using e : ¬¬p ∣ n),zero_coef w hp hn' e,zero_mul]
    · rw [ite_eq_left e,same_coef w e]
  have hls : ∑ d ∈ V.filter (p ∣ ·), H d =
      -(w p / p) * moment (remove w p) (x/p) := by
    rw [moment,Finset.mul_sum,Nat.floor_div_natCast]
    symm
    apply Finset.sum_bij' (fun d _ => p*d) (fun i _ => i/p)
    · intro d hd
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 hd1,by
        rw [mul_comm];exact (Nat.le_div_iff_mul_le hp0).mp hd2⟩,dvd_mul_right p d⟩
    · intro n hn
      obtain ⟨h0,hn⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp h0
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hn) hp0,Nat.div_le_div_right hu⟩
    · exact fun d _ => Nat.mul_div_cancel_left d hp0
    · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
    · intro d hd
      dsimp only [H]
      rw [mult_coef w hp (mem_Icc.mp hd).1,Nat.cast_mul,show x/(p:ℝ)/d=x/((p:ℝ)*d) by ring]
      ring
  have ht := Finset.sum_filter_add_sum_filter_not V (p ∣ ·) H
  rw [hrs,hls] at ht
  change (∑ n ∈ V, H n) = _
  rw [← ht]; ring

lemma remove_agree {w v : ℕ → ℝ} {p : ℕ} (e : ∀ i, i ≠ p → w i = v i) :
    remove w p = remove v p := by
  ext i
  by_cases h : i=p <;> simp [remove,h]
  exact e i h

lemma removed_step {w : ℕ → ℝ} {p : ℕ} (hp : p.Prime) (h : w p = 1) (x : ℝ) :
    moment (remove w p) x = moment w x + (1/p) * moment (remove w p) (x/p) := by
  rw [remove_identity w hp x,h]
  ring

lemma removed_positive {w : ℕ → ℝ} {p : ℕ} (hp : p.Prime) (h : w p = 1)
    (h0 : ∀ x : ℝ, 0 ≤ moment w x) (x : ℝ) :
    0 ≤ moment (remove w p) x := by
  suffices ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → 0 ≤ moment (remove w p) y from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases h1 : y < 1
    · rw [moment_empty _ h1]
    have h2 : 0 < n := by rw [← hy];exact Nat.le_floor (by push_cast;linarith)
    have lt := Nat.div_lt_self h2 hp.one_lt
    rw [removed_step hp h y]
    exact add_nonneg (h0 _) (mul_nonneg (by positivity)
      (ih (n/p) lt _ (by rw [Nat.floor_div_natCast,hy])))

lemma removed_upper {w : ℕ → ℝ} {p : ℕ} (hp : p.Prime) (h : w p = 1)
    (h0 : ∀ x : ℝ, moment w x ≤ 1.07) (x : ℝ) :
    moment (remove w p) x ≤ 1.07*p/((p:ℝ)-1) := by
  have hk : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (0:ℝ) < p := by linarith
  have hs : 0 < (p:ℝ)-1 := by linarith
  suffices ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → moment (remove w p) y ≤ 1.07*p/((p:ℝ)-1)
    from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases h1 : y < 1
    · rw [moment_empty _ h1];positivity
    have h2 : 0 < n := by rw [← hy];exact Nat.le_floor (by push_cast;linarith)
    have lt := Nat.div_lt_self h2 hp.one_lt
    rw [removed_step hp h y]
    apply (add_le_add (h0 y) (mul_le_mul_of_nonneg_left
      (ih (n/p) lt (y/p) (by rw [Nat.floor_div_natCast,hy])) (by positivity))).trans
    apply le_of_eq
    field_simp
    ring

def primesThrough (m : ℕ) := (Icc 3 (2*m+1)).filter Nat.Prime
def debit (p : ℕ) : ℝ := (1:ℝ)/((p:ℝ)-1)^2

theorem prime_budget (m : ℕ) (hm : 7 ≤ m) :
    (∑ p ∈ primesThrough m, debit p) ≤ 0.4 - 1/(4*(m:ℝ)) := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [show primesThrough 7 = ({3,5,7,11,13} : Finset ℕ) by decide]
    norm_num [debit]
  | succ m hm ih =>
    have hin : primesThrough (m+1) ⊆ insert (2*m+3) (primesThrough m) := by
      intro p hp
      obtain ⟨hp',h0⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp hp'
      obtain ⟨k,hk⟩ := h0.odd_of_ne_two (by omega)
      rw [mem_insert]
      by_cases h : p = 2*m+3
      · exact .inl h
      exact .inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,by omega⟩,h0⟩)
    have hnot : 2*m+3 ∉ primesThrough m := fun h => by
      have := (mem_Icc.mp (mem_filter.mp h).1).2;omega
    refine (sum_le_sum_of_subset_of_nonneg hin (fun i _ _ => by unfold debit;positivity)).trans ?_
    rw [sum_insert hnot, Nat.cast_add, Nat.cast_one]
    have hs : debit (2*m+3) ≤ 1/(4*(m:ℝ)) - 1/(4*((m:ℝ)+1)) := by
      unfold debit
      push_cast
      have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
      rw [show 2*(m:ℝ)+3-1=2*((m:ℝ)+1) by ring]
      field_simp
      nlinarith
    linarith only [hs,ih]

theorem debit_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∑ p ∈ s, debit p ≤ 0.4 := by
  let m := s.sup id + 7
  have h : s ⊆ primesThrough m := by
    intro p hp
    have hu : p ≤ s.sup id := Finset.le_sup (f:=id) hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).2,by unfold m;omega⟩,(hs p hp).1⟩
  apply (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => by unfold debit;positivity)).trans
  exact (prime_budget m (by unfold m; omega)).trans (sub_le_self _ (by positivity))

def oddFactors (s : Finset ℕ) (p : ℕ) : ℝ := if p ∈ s then p/((p:ℝ)-1) else 1

lemma odd_change {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ s) (x : ℝ) :
    moment (oddFactors (insert p s)) x = moment (oddFactors s) x -
      1/((p:ℝ)*(p-1))*moment (remove (oddFactors s) p) (x/p) := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h : remove (oddFactors (insert p s)) p = remove (oddFactors s) p := by
    apply remove_agree
    intro i hi
    simp [oddFactors,hi]
  rw [remove_identity (oddFactors (insert p s)) hp,remove_identity (oddFactors s) hp x,h,
    show oddFactors s p = 1 by simp [oddFactors,hn],
    show oddFactors (insert p s) p = p/((p:ℝ)-1) by simp [oddFactors]]
  have hv : 0 < (p:ℝ) := by linarith
  have hu : 0 < (p:ℝ)-1 := by linarith
  field_simp
  ring

lemma odd_empty (x : ℝ) : moment (oddFactors ∅) x = logMoment x := by
  simp [moment,coef,oddFactors,logMoment]

theorem odd_bounds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∀ x : ℝ, 0 ≤ moment (oddFactors s) x ∧ moment (oddFactors s) x ≤ 1.07 ∧
      logMoment x - 1.07 * (∑ p ∈ s, debit p) ≤ moment (oddFactors s) x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x
    rw [odd_empty,sum_empty,mul_zero,sub_zero]
    rcases lt_or_ge x 1 with h|h
    · rw [← odd_empty,moment_empty _ h];norm_num
    · exact ⟨logMoment_nonneg h,logMoment_upper h,le_rfl⟩
  | @insert p s hn ih =>
    have hprev := ih (fun q hq => hs q (mem_insert_of_mem hq))
    obtain ⟨hp,h2⟩ := hs p (mem_insert_self _ _)
    have ha : (2:ℝ) < p := by exact_mod_cast h2
    have hb : (0:ℝ) < p := by linarith
    have hc : 0 < (p:ℝ)-1 := by linarith
    have hv : oddFactors s p = 1 := by simp [oddFactors,hn]
    intro x
    let w := moment (remove (oddFactors s) p) (x/p)
    have hl : 0 ≤ w := removed_positive hp hv (fun z => (hprev z).1) _
    have hu : w ≤ 1.07 * p/((p:ℝ)-1) := removed_upper hp hv (fun z => (hprev z).2.1) _
    have hmul : 0 ≤ 1/((p:ℝ)*(p-1)) := by positivity
    have h0 : 0 ≤ 1/((p:ℝ)*(p-1))*w := mul_nonneg hmul hl
    have h1 : 1/((p:ℝ)*(p-1))*w ≤ 1.07 * debit p := by
      refine (mul_le_mul_of_nonneg_left hu hmul).trans ?_
      unfold debit
      exact le_of_eq (by field_simp)
    have he : moment (oddFactors (insert p s)) x =
        moment (oddFactors s) x - 1/((p:ℝ)*(p-1))*w := odd_change hp hn x
    have h3 : logMoment x-1.07*(∑ q ∈ insert p s, debit q) ≤ moment (oddFactors (insert p s)) x := by
      rw [sum_insert hn]
      linarith only [he,h1,(hprev x).2.2]
    refine ⟨?_,by linarith only [he,h0,(hprev x).2.1],h3⟩
    rcases lt_or_ge x 3 with hx|hx
    · have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h2
      have hw : w = 0 := moment_empty _ ((div_lt_one hb).mpr (by linarith))
      rw [he,hw,mul_zero,sub_zero];exact (hprev x).1
    · linarith only [logMoment_basic hx,h3,debit_bound _ hs]

lemma odd_large {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    {x : ℝ} (hx : 20 ≤ x) : 0.512 ≤ moment (oddFactors s) x := by
  linarith only [(odd_bounds hs x).2.2,debit_bound _ hs,logMoment_lower hx]

lemma power_two {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (j : ℕ) {x : ℝ} (hx : 20*2^j ≤ x) :
    0.512*(2-(1/2:ℝ)^j) ≤ moment (remove (oddFactors s) 2) x := by
  have h2 : 2 ∉ s := fun h => (lt_irrefl 2) (hs 2 h).2
  have he : oddFactors s 2 = 1 := by simp [oddFactors,h2]
  induction j generalizing x with
  | zero =>
    norm_num at hx
    rw [pow_zero,show (2:ℝ)-1=1 by norm_num,mul_one]
    rw [removed_step Nat.prime_two he x]
    apply (odd_large hs hx).trans
    apply le_add_of_nonneg_right
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/(↑(2:ℕ):ℝ))
      (removed_positive Nat.prime_two he (fun z => (odd_bounds hs z).1) _)
  | succ j ih =>
    rw [pow_succ] at hx ⊢
    have h1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have h := ih (x:=x/2) (by linarith)
    rw [removed_step Nat.prime_two he x]
    norm_num
    linarith only [h,odd_large hs (show 20 ≤ x by linarith)]

def exclude (w : ℕ → ℝ) (S : Finset ℕ) := fun p => if p ∈ S then 0 else w p

theorem exclude_mono {w : ℕ → ℝ} {S : Finset ℕ}
    (h : ∀ x, 0 ≤ moment w x) (hs : ∀ p ∈ S, p.Prime ∧ w p = 1) :
    ∀ x, moment w x ≤ moment (exclude w S) x := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    rw [show exclude w ∅ = w by ext i;simp [exclude]]
  | @insert p s hn ih =>
    have hl := ih (fun q hq => hs q (mem_insert_of_mem hq))
    obtain ⟨hp,hw⟩ := hs p (mem_insert_self _ _)
    have h₁ : exclude w (insert p s) = remove (exclude w s) p := by
      ext q
      by_cases h' : q=p <;> simp [h',exclude,remove]
    have h₂ : exclude w s p = 1 := by simp [exclude,hn,hw]
    have h₃ : ∀ y, 0 ≤ moment (exclude w s) y := fun y => (h y).trans (hl y)
    intro x
    rw [h₁,removed_step hp h₂ x]
    apply (hl x).trans
    apply le_add_of_nonneg_right
    exact mul_nonneg (by positivity) (removed_positive hp h₂ h₃ _)

lemma product_phi {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (p:ℝ)/(p-1)) = n / (n.totient:ℝ) := by
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  have hc : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    apply prod_pos
    intro i hi
    have hp := (Nat.mem_primeFactors.mp hi).1.one_lt
    exact sub_pos.mpr (by exact_mod_cast hp)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod] at he
  have hsub : ∏ p ∈ n.primeFactors, ((p-1:ℕ):ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    refine prod_congr rfl ?_
    intro p hp
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.pos,Nat.cast_one]
  rw [hsub] at he
  rw [prod_div_distrib,div_eq_div_iff hc.ne' (by positivity),mul_comm _ (n.totient:ℝ)]
  exact he

def selected (N : ℕ) (x : ℝ) := (Icc 3 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬p ∣ N)
def scaledWeights (N : ℕ) (x : ℝ) :=
  exclude (remove (oddFactors (selected N x)) 2) (N.primeFactors.erase 2)
def mainSum (N : ℕ) (x : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊x⌋₊).filter (fun d => d.Coprime N),
    mu d / d.totient * Real.log (x/d)

lemma scaled_coprime {N d : ℕ} {x : ℝ} (he : Even N)
    (hd : 1 ≤ d) (hu : d ≤ ⌊x⌋₊) (hc : d.Coprime N) :
    coef (scaledWeights N x) d = mu d / d.totient := by
  have h : ∏ p ∈ d.primeFactors, scaledWeights N x p =
      ∏ p ∈ d.primeFactors, (p:ℝ)/(p-1) := by
    refine prod_congr rfl ?_
    intro p hp
    obtain ⟨ht,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hn : ¬p ∣ N := fun hn => ht.ne_one (Nat.eq_one_of_dvd_coprimes hc hpd hn)
    have hne : p ≠ 2 := by
      rintro rfl; exact hn (even_iff_two_dvd.mp he)
    have hz : p ∈ selected N x := by
      have hp₂ := ht.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd hd hpd).trans hu⟩,ht,hn⟩
    have no : p ∉ N.primeFactors.erase 2 := fun g =>
      hn (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase g))
    simp [scaledWeights,exclude,no,remove,hne,oddFactors,hz]
  rw [coef,h,product_phi hd]
  have ht := Nat.totient_pos.mpr hd
  field_simp

lemma scaled_not_coprime {N d : ℕ} (x : ℝ) (hp : 0 < N)
    (hd : 0 < d) (hc : ¬d.Coprime N) : coef (scaledWeights N x) d = 0 := by
  obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd (show d.gcd N ≠ 1 from hc)
  have h1 : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr,dvd_trans hpd (Nat.gcd_dvd_left d N),hd.ne'⟩
  have h2 : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr,dvd_trans hpd (Nat.gcd_dvd_right d N),hp.ne'⟩
  have hz : scaledWeights N x p = 0 := by
    by_cases e : p=2
    · subst p;simp [scaledWeights,exclude,remove]
    · simp [scaledWeights,exclude,h2,e]
  rw [coef,prod_eq_zero h1 hz,mul_zero]

theorem main_eq {N : ℕ} (hp : 0 < N) (he : Even N) (x : ℝ) :
    mainSum N x = moment (scaledWeights N x) x := by
  rw [mainSum,sum_filter,moment]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  by_cases hc : d.Coprime N
  · rw [ite_eq_left hc,scaled_coprime he hl hu hc]
  · rw [ite_eq_right hc,scaled_not_coprime x hp hl hc,zero_mul]

theorem universal_main {N : ℕ} (hp : 0 < N) (he : Even N) {x : ℝ} (hx : 1280 ≤ x) :
    (127/125:ℝ) ≤ mainSum N x := by
  let s := selected N x
  have hs : ∀ p ∈ s, p.Prime ∧ 2<p := by
    intro p ht
    exact ⟨(mem_filter.mp ht).2.1,(mem_Icc.mp (mem_filter.mp ht).1).1⟩
  have h₂ : 2 ∉ s := fun h => (lt_irrefl 2) (hs 2 h).2
  have ht : ∀ p ∈ N.primeFactors.erase 2, p.Prime ∧ remove (oddFactors s) 2 p = 1 := by
    intro p hh
    obtain ⟨hne,hin⟩ := mem_erase.mp hh
    have hn : p ∉ s := fun h => (mem_filter.mp h).2.2 (Nat.dvd_of_mem_primeFactors hin)
    exact ⟨(Nat.mem_primeFactors.mp hin).1,by simp [remove,oddFactors,hne,hn]⟩
  have h0 : ∀ y, 0 ≤ moment (remove (oddFactors s) 2) y :=
    removed_positive Nat.prime_two (by simp [oddFactors,h₂]) fun y => (odd_bounds hs y).1
  rw [main_eq hp he]
  apply le_trans _ (exclude_mono h0 ht x)
  have h := power_two hs 6 (x:=x) (by norm_num;exact hx)
  norm_num at h
  exact h



end
end G018Ramp
#print axioms G018Ramp.logMoment_approx
#print axioms G018Ramp.logMoment_lower
#print axioms G018Ramp.logMoment_upper
#print axioms G018Ramp.odd_bounds
#print axioms G018Ramp.universal_main
