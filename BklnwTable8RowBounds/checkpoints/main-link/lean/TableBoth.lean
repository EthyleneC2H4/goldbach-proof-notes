import TableMain
import IntegerSamples

/-!
Integer-only certificates over the initial band, and the direct
implication from six rows of Büthe to all fifty BKLNW rows.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018CompleteGrid
open G018Grid G018Bkl Chebyshev
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def EndRows : List (ℕ × ℤ × ℤ) := [
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)]

def Six := ∀ r ∈ EndRows, ∀ t : ℝ, (r.1 : ℝ) ≤ t → t ≤ 2 * (r.1 : ℝ) →
    (r.2.1 : ℝ) / 100 ≤ (t - psi t) / Real.sqrt t ∧
      (t - psi t) / Real.sqrt t ≤ (r.2.2 : ℝ) / 100

theorem from_rows (h : Buthe) : Six := by
  intro r hr
  have hs : EndRows = ([
    (10000000000, -77, 85),
    (20000000000, -75, 64),
    (40000000000, -73, 80),
    (80000000000, -80, 86),
    (160000000000, -88, 68),
    (320000000000, -88, 78),
    (640000000000, -66, 74),
    (1000000000000, -80, 81),
    (2000000000000, -79, 76),
    (4000000000000, -73, 73),
    (8000000000000, -80, 76),
    (16000000000000, -80, 68),
    (32000000000000, -67, 93),
    (64000000000000, -78, 77),
    (100000000000000, -79, 72),
    (200000000000000, -60, 76),
    (400000000000000, -65, 73),
    (800000000000000, -81, 88),
    (1600000000000000, -66, 86),
    (3200000000000000, -74, 86),
    (6400000000000000, -73, 66),
    (10000000000000000, -88, 74),
    (20000000000000000, -87, 70),
    (40000000000000000, -65, 73),
    (80000000000000000, -82, 77),
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)] : List (ℕ × ℤ × ℤ)).drop 25 := by rfl
  rw [hs] at hr
  exact h r (List.mem_of_mem_drop hr)

lemma restricted (h : Six) (x : ℝ) (hl : 480000000^2 ≤ x)
    (hu : x ≤ 10240000000000000000) : |x - psi x| ≤ 0.94*Real.sqrt x := by
  have hp : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr hp
  have hv : -0.94 ≤ (x-psi x)/Real.sqrt x ∧ (x-psi x)/Real.sqrt x ≤ 0.94 := by
    by_cases h0 : x ≤ 320000000000000000
    · have hg := h (160000000000000000,-71,92) (by decide +kernel) x
        (by norm_num; linarith only [hl]) (by norm_num; linarith only [h0])
      norm_num at hg
      constructor <;> linarith only [hg.1,hg.2]
    by_cases h1 : x ≤ 640000000000000000
    · have hg := h (320000000000000000,-78,71) (by decide +kernel) x
        (by norm_num; linarith only [h0]) (by norm_num; linarith only [h1])
      norm_num at hg
      constructor <;> linarith only [hg.1,hg.2]
    by_cases h2 : x ≤ 1280000000000000000
    · have hg := h (640000000000000000,-94,82) (by decide +kernel) x
        (by norm_num; linarith only [h1]) (by norm_num; linarith only [h2])
      norm_num at hg
      constructor <;> linarith only [hg.1,hg.2]
    by_cases h3 : x ≤ 2560000000000000000
    · have hg := h (1280000000000000000,-94,75) (by decide +kernel) x
        (by norm_num; linarith only [h2]) (by norm_num; linarith only [h3])
      norm_num at hg
      constructor <;> linarith only [hg.1,hg.2]
    by_cases h4 : x ≤ 5120000000000000000
    · have hg := h (2560000000000000000,-82,86) (by decide +kernel) x
        (by norm_num; linarith only [h3]) (by norm_num; linarith only [h4])
      norm_num at hg
      constructor <;> linarith only [hg.1,hg.2]
    have hg := h (5120000000000000000,-83,94) (by decide +kernel) x
      (by norm_num; linarith only [h4]) (by norm_num; linarith only [hu])
    norm_num at hg
    constructor <;> linarith only [hg.1,hg.2]

  have hy := abs_le.mpr hv
  rw [abs_div,abs_of_pos hr] at hy
  exact (div_le_iff₀ hr).mp hy

theorem from_six (h : Six) : NaturalCheck := bit_of_subunit (restricted h)

theorem from_grid (h : Certificate) : Target := by
  apply G018TableMain.reduced.mpr
  intro x hx hy
  exact covered h x (leftmost.trans_le (G018Weak.bottom.trans hx)) (hy.le.trans last_values.1)

theorem from_bits (h : NaturalCheck) : (let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (40, 45, 193378, 13),
    (45, 50, 109073, 13),
    (50, 100, 111990, 14),
    (100, 200, 245299, 17),
    (200, 300, 218154, 17),
    (300, 400, 209022, 17),
    (400, 500, 203981, 17),
    (500, 600, 199986, 17),
    (600, 700, 198894, 17),
    (700, 800, 197643, 17),
    (800, 900, 196710, 17),
    (900, 1000, 195987, 17),
    (1000, 1500, 194751, 17),
    (1500, 2000, 193677, 17),
    (2000, 2500, 192279, 17),
    (2500, 3000, 906304, 18),
    (3000, 3500, 459972, 19),
    (3500, 4000, 248641, 20),
    (4000, 4500, 142633, 21),
    (4500, 5000, 868295, 23),
    (5000, 5500, 563030, 24),
    (5500, 6000, 391348, 25),
    (6000, 6500, 294288, 26),
    (6500, 7000, 238493, 27),
    (7000, 7500, 207655, 28),
    (7500, 8000, 196150, 29),
    (8000, 8500, 197611, 30),
    (8500, 9000, 212970, 31),
    (9000, 9500, 244532, 32),
    (9500, 10000, 297001, 33),
    (10000, 10500, 378493, 34),
    (10500, 11000, 510153, 35),
    (11000, 11500, 714264, 36),
    (11500, 12000, 104329, 36),
    (12000, 12500, 159755, 37),
    (12500, 13000, 253362, 38),
    (13000, 13500, 413554, 39),
    (13500, 14000, 721538, 40),
    (14000, 15000, 122655, 40),
    (15000, 16000, 410696, 42),
    (16000, 17000, 151402, 43),
    (17000, 18000, 620397, 45),
    (18000, 19000, 282833, 46),
    (19000, 20000, 136785, 47),
    (20000, 21000, 716209, 49),
    (21000, 22000, 411842, 50),
    (22000, 23000, 243916, 51),
    (23000, 24000, 156474, 52),
    (24000, 25000, 107022, 53),
    (25000, 26000, 757240, 55)]
  ∀ r ∈ rows, ∀ x : ℝ,
    Real.exp (r.1 : ℝ) ≤ x → x ≤ Real.exp (r.2.1 : ℝ) →
      |Chebyshev.psi x - x| < ((r.2.2.1 : ℝ) / 10 ^ r.2.2.2) * x) :=
  from_grid (natural_suffices h)

theorem six_suffice (h : Six) : Target := from_bits (from_six h)

theorem both (h : (let rows : List (ℕ × ℤ × ℤ) := [
    (10000000000, -77, 85),
    (20000000000, -75, 64),
    (40000000000, -73, 80),
    (80000000000, -80, 86),
    (160000000000, -88, 68),
    (320000000000, -88, 78),
    (640000000000, -66, 74),
    (1000000000000, -80, 81),
    (2000000000000, -79, 76),
    (4000000000000, -73, 73),
    (8000000000000, -80, 76),
    (16000000000000, -80, 68),
    (32000000000000, -67, 93),
    (64000000000000, -78, 77),
    (100000000000000, -79, 72),
    (200000000000000, -60, 76),
    (400000000000000, -65, 73),
    (800000000000000, -81, 88),
    (1600000000000000, -66, 86),
    (3200000000000000, -74, 86),
    (6400000000000000, -73, 66),
    (10000000000000000, -88, 74),
    (20000000000000000, -87, 70),
    (40000000000000000, -65, 73),
    (80000000000000000, -82, 77),
    (160000000000000000, -71, 92),
    (320000000000000000, -78, 71),
    (640000000000000000, -94, 82),
    (1280000000000000000, -94, 75),
    (2560000000000000000, -82, 86),
    (5120000000000000000, -83, 94)]
  ∀ r ∈ rows, ∀ t : ℝ, (r.1 : ℝ) ≤ t → t ≤ 2 * (r.1 : ℝ) →
    (r.2.1 : ℝ) / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ (r.2.2 : ℝ) / 100)) : NaturalCheck ∧ Target :=
  ⟨from_six (from_rows h),six_suffice (from_rows h)⟩

end G018CompleteGrid
#print axioms G018CompleteGrid.from_rows
#print axioms G018CompleteGrid.restricted
#print axioms G018CompleteGrid.from_six
#print axioms G018CompleteGrid.from_grid
#print axioms G018CompleteGrid.from_bits
#print axioms G018CompleteGrid.six_suffice
#print axioms G018CompleteGrid.both
