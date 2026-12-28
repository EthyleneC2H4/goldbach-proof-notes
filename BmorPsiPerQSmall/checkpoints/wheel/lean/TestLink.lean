import Advance
import Range00
namespace G018Wheel
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

theorem full_cons {x : List (Nat × Nat)} {xs : List (List (Nat × Nat))} {k : Nat}
    (hx : Bands k x) (h : FullSheets (k+1) xs) : FullSheets k (x::xs) := by
  rw [FullSheets]
  exact ⟨hx,h⟩

theorem runs00 : FullSheets 0 V00 := by
  unfold V00
  refine full_cons (chart 0 seeds4 (by decide) b0000_1 b0000_7 b0000_11 b0000_13 b0000_17 b0000_19 b0000_23 b0000_29).property ?_
  refine full_cons (chart 1 seeds5 (by decide) b0001_1 b0001_7 b0001_11 b0001_13 b0001_17 b0001_19 b0001_23 b0001_29).property ?_
  refine full_cons (chart 2 seeds6 (by decide) b0002_1 b0002_7 b0002_11 b0002_13 b0002_17 b0002_19 b0002_23 b0002_29).property ?_
  refine full_cons (chart 3 seeds6 (by decide) b0003_1 b0003_7 b0003_11 b0003_13 b0003_17 b0003_19 b0003_23 b0003_29).property ?_
  refine full_cons (chart 4 seeds7 (by decide) b0004_1 b0004_7 b0004_11 b0004_13 b0004_17 b0004_19 b0004_23 b0004_29).property ?_
  refine full_cons (chart 5 seeds7 (by decide) b0005_1 b0005_7 b0005_11 b0005_13 b0005_17 b0005_19 b0005_23 b0005_29).property ?_
  refine full_cons (chart 6 seeds8 (by decide) b0006_1 b0006_7 b0006_11 b0006_13 b0006_17 b0006_19 b0006_23 b0006_29).property ?_
  refine full_cons (chart 7 seeds8 (by decide) b0007_1 b0007_7 b0007_11 b0007_13 b0007_17 b0007_19 b0007_23 b0007_29).property ?_
  refine full_cons (chart 8 seeds9 (by decide) b0008_1 b0008_7 b0008_11 b0008_13 b0008_17 b0008_19 b0008_23 b0008_29).property ?_
  refine full_cons (chart 9 seeds9 (by decide) b0009_1 b0009_7 b0009_11 b0009_13 b0009_17 b0009_19 b0009_23 b0009_29).property ?_
  refine full_cons (chart 10 seeds9 (by decide) b0010_1 b0010_7 b0010_11 b0010_13 b0010_17 b0010_19 b0010_23 b0010_29).property ?_
  refine full_cons (chart 11 seeds10 (by decide) b0011_1 b0011_7 b0011_11 b0011_13 b0011_17 b0011_19 b0011_23 b0011_29).property ?_
  refine full_cons (chart 12 seeds10 (by decide) b0012_1 b0012_7 b0012_11 b0012_13 b0012_17 b0012_19 b0012_23 b0012_29).property ?_
  refine full_cons (chart 13 seeds11 (by decide) b0013_1 b0013_7 b0013_11 b0013_13 b0013_17 b0013_19 b0013_23 b0013_29).property ?_
  refine full_cons (chart 14 seeds11 (by decide) b0014_1 b0014_7 b0014_11 b0014_13 b0014_17 b0014_19 b0014_23 b0014_29).property ?_
  refine full_cons (chart 15 seeds11 (by decide) b0015_1 b0015_7 b0015_11 b0015_13 b0015_17 b0015_19 b0015_23 b0015_29).property ?_
  refine full_cons (chart 16 seeds11 (by decide) b0016_1 b0016_7 b0016_11 b0016_13 b0016_17 b0016_19 b0016_23 b0016_29).property ?_
  refine full_cons (chart 17 seeds12 (by decide) b0017_1 b0017_7 b0017_11 b0017_13 b0017_17 b0017_19 b0017_23 b0017_29).property ?_
  refine full_cons (chart 18 seeds12 (by decide) b0018_1 b0018_7 b0018_11 b0018_13 b0018_17 b0018_19 b0018_23 b0018_29).property ?_
  refine full_cons (chart 19 seeds12 (by decide) b0019_1 b0019_7 b0019_11 b0019_13 b0019_17 b0019_19 b0019_23 b0019_29).property ?_
  refine full_cons (chart 20 seeds12 (by decide) b0020_1 b0020_7 b0020_11 b0020_13 b0020_17 b0020_19 b0020_23 b0020_29).property ?_
  refine full_cons (chart 21 seeds13 (by decide) b0021_1 b0021_7 b0021_11 b0021_13 b0021_17 b0021_19 b0021_23 b0021_29).property ?_
  refine full_cons (chart 22 seeds13 (by decide) b0022_1 b0022_7 b0022_11 b0022_13 b0022_17 b0022_19 b0022_23 b0022_29).property ?_
  refine full_cons (chart 23 seeds13 (by decide) b0023_1 b0023_7 b0023_11 b0023_13 b0023_17 b0023_19 b0023_23 b0023_29).property ?_
  refine full_cons (chart 24 seeds13 (by decide) b0024_1 b0024_7 b0024_11 b0024_13 b0024_17 b0024_19 b0024_23 b0024_29).property ?_
  refine full_cons (chart 25 seeds14 (by decide) b0025_1 b0025_7 b0025_11 b0025_13 b0025_17 b0025_19 b0025_23 b0025_29).property ?_
  refine full_cons (chart 26 seeds14 (by decide) b0026_1 b0026_7 b0026_11 b0026_13 b0026_17 b0026_19 b0026_23 b0026_29).property ?_
  refine full_cons (chart 27 seeds14 (by decide) b0027_1 b0027_7 b0027_11 b0027_13 b0027_17 b0027_19 b0027_23 b0027_29).property ?_
  refine full_cons (chart 28 seeds14 (by decide) b0028_1 b0028_7 b0028_11 b0028_13 b0028_17 b0028_19 b0028_23 b0028_29).property ?_
  refine full_cons (chart 29 seeds15 (by decide) b0029_1 b0029_7 b0029_11 b0029_13 b0029_17 b0029_19 b0029_23 b0029_29).property ?_
  refine full_cons (chart 30 seeds15 (by decide) b0030_1 b0030_7 b0030_11 b0030_13 b0030_17 b0030_19 b0030_23 b0030_29).property ?_
  refine full_cons (chart 31 seeds15 (by decide) b0031_1 b0031_7 b0031_11 b0031_13 b0031_17 b0031_19 b0031_23 b0031_29).property ?_
  refine full_cons (chart 32 seeds15 (by decide) b0032_1 b0032_7 b0032_11 b0032_13 b0032_17 b0032_19 b0032_23 b0032_29).property ?_
  refine full_cons (chart 33 seeds15 (by decide) b0033_1 b0033_7 b0033_11 b0033_13 b0033_17 b0033_19 b0033_23 b0033_29).property ?_
  refine full_cons (chart 34 seeds15 (by decide) b0034_1 b0034_7 b0034_11 b0034_13 b0034_17 b0034_19 b0034_23 b0034_29).property ?_
  refine full_cons (chart 35 seeds16 (by decide) b0035_1 b0035_7 b0035_11 b0035_13 b0035_17 b0035_19 b0035_23 b0035_29).property ?_
  refine full_cons (chart 36 seeds16 (by decide) b0036_1 b0036_7 b0036_11 b0036_13 b0036_17 b0036_19 b0036_23 b0036_29).property ?_
  refine full_cons (chart 37 seeds16 (by decide) b0037_1 b0037_7 b0037_11 b0037_13 b0037_17 b0037_19 b0037_23 b0037_29).property ?_
  refine full_cons (chart 38 seeds16 (by decide) b0038_1 b0038_7 b0038_11 b0038_13 b0038_17 b0038_19 b0038_23 b0038_29).property ?_
  refine full_cons (chart 39 seeds16 (by decide) b0039_1 b0039_7 b0039_11 b0039_13 b0039_17 b0039_19 b0039_23 b0039_29).property ?_
  trivial

theorem update00 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 0 0 st) (h : Final (cached c 0 V00 st)) :
    Valid c 40 0 h.out :=
  run_chunk hc hd runs00 (by decide) hv h

end
end G018Wheel
#print axioms G018Wheel.update00
