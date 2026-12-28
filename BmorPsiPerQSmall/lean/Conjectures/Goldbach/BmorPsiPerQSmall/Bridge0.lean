import Conjectures.Goldbach.BmorPsiPerQSmall.Transport
import Conjectures.Goldbach.BmorPsiPerQSmall.State03
import Conjectures.Goldbach.BmorPsiPerQSmall.State07

namespace G018Wheel
noncomputable section

theorem full_cons {x : List (Nat × Nat)} {xs : List (List (Nat × Nat))} {k : Nat}
    (hx : Bands k x) (h : FullSheets (k+1) xs) : FullSheets k (x::xs) := by
  rw [FullSheets]
  exact ⟨hx,h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update00 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 0 0 st) (h : Final (cached c 0 V00 st)) :
    Valid c 40 0 h.out :=
  run_chunk hc hd runs00 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs01 : FullSheets 40 V01 := by
  unfold V01
  refine full_cons (chart 40 seeds17 (by decide) b0040_1 b0040_7 b0040_11 b0040_13 b0040_17 b0040_19 b0040_23 b0040_29).property ?_
  refine full_cons (chart 41 seeds17 (by decide) b0041_1 b0041_7 b0041_11 b0041_13 b0041_17 b0041_19 b0041_23 b0041_29).property ?_
  refine full_cons (chart 42 seeds17 (by decide) b0042_1 b0042_7 b0042_11 b0042_13 b0042_17 b0042_19 b0042_23 b0042_29).property ?_
  refine full_cons (chart 43 seeds17 (by decide) b0043_1 b0043_7 b0043_11 b0043_13 b0043_17 b0043_19 b0043_23 b0043_29).property ?_
  refine full_cons (chart 44 seeds17 (by decide) b0044_1 b0044_7 b0044_11 b0044_13 b0044_17 b0044_19 b0044_23 b0044_29).property ?_
  refine full_cons (chart 45 seeds17 (by decide) b0045_1 b0045_7 b0045_11 b0045_13 b0045_17 b0045_19 b0045_23 b0045_29).property ?_
  refine full_cons (chart 46 seeds18 (by decide) b0046_1 b0046_7 b0046_11 b0046_13 b0046_17 b0046_19 b0046_23 b0046_29).property ?_
  refine full_cons (chart 47 seeds18 (by decide) b0047_1 b0047_7 b0047_11 b0047_13 b0047_17 b0047_19 b0047_23 b0047_29).property ?_
  refine full_cons (chart 48 seeds18 (by decide) b0048_1 b0048_7 b0048_11 b0048_13 b0048_17 b0048_19 b0048_23 b0048_29).property ?_
  refine full_cons (chart 49 seeds18 (by decide) b0049_1 b0049_7 b0049_11 b0049_13 b0049_17 b0049_19 b0049_23 b0049_29).property ?_
  refine full_cons (chart 50 seeds18 (by decide) b0050_1 b0050_7 b0050_11 b0050_13 b0050_17 b0050_19 b0050_23 b0050_29).property ?_
  refine full_cons (chart 51 seeds18 (by decide) b0051_1 b0051_7 b0051_11 b0051_13 b0051_17 b0051_19 b0051_23 b0051_29).property ?_
  refine full_cons (chart 52 seeds19 (by decide) b0052_1 b0052_7 b0052_11 b0052_13 b0052_17 b0052_19 b0052_23 b0052_29).property ?_
  refine full_cons (chart 53 seeds19 (by decide) b0053_1 b0053_7 b0053_11 b0053_13 b0053_17 b0053_19 b0053_23 b0053_29).property ?_
  refine full_cons (chart 54 seeds19 (by decide) b0054_1 b0054_7 b0054_11 b0054_13 b0054_17 b0054_19 b0054_23 b0054_29).property ?_
  refine full_cons (chart 55 seeds19 (by decide) b0055_1 b0055_7 b0055_11 b0055_13 b0055_17 b0055_19 b0055_23 b0055_29).property ?_
  refine full_cons (chart 56 seeds19 (by decide) b0056_1 b0056_7 b0056_11 b0056_13 b0056_17 b0056_19 b0056_23 b0056_29).property ?_
  refine full_cons (chart 57 seeds19 (by decide) b0057_1 b0057_7 b0057_11 b0057_13 b0057_17 b0057_19 b0057_23 b0057_29).property ?_
  refine full_cons (chart 58 seeds19 (by decide) b0058_1 b0058_7 b0058_11 b0058_13 b0058_17 b0058_19 b0058_23 b0058_29).property ?_
  refine full_cons (chart 59 seeds20 (by decide) b0059_1 b0059_7 b0059_11 b0059_13 b0059_17 b0059_19 b0059_23 b0059_29).property ?_
  refine full_cons (chart 60 seeds20 (by decide) b0060_1 b0060_7 b0060_11 b0060_13 b0060_17 b0060_19 b0060_23 b0060_29).property ?_
  refine full_cons (chart 61 seeds20 (by decide) b0061_1 b0061_7 b0061_11 b0061_13 b0061_17 b0061_19 b0061_23 b0061_29).property ?_
  refine full_cons (chart 62 seeds20 (by decide) b0062_1 b0062_7 b0062_11 b0062_13 b0062_17 b0062_19 b0062_23 b0062_29).property ?_
  refine full_cons (chart 63 seeds20 (by decide) b0063_1 b0063_7 b0063_11 b0063_13 b0063_17 b0063_19 b0063_23 b0063_29).property ?_
  refine full_cons (chart 64 seeds20 (by decide) b0064_1 b0064_7 b0064_11 b0064_13 b0064_17 b0064_19 b0064_23 b0064_29).property ?_
  refine full_cons (chart 65 seeds20 (by decide) b0065_1 b0065_7 b0065_11 b0065_13 b0065_17 b0065_19 b0065_23 b0065_29).property ?_
  refine full_cons (chart 66 seeds20 (by decide) b0066_1 b0066_7 b0066_11 b0066_13 b0066_17 b0066_19 b0066_23 b0066_29).property ?_
  refine full_cons (chart 67 seeds21 (by decide) b0067_1 b0067_7 b0067_11 b0067_13 b0067_17 b0067_19 b0067_23 b0067_29).property ?_
  refine full_cons (chart 68 seeds21 (by decide) b0068_1 b0068_7 b0068_11 b0068_13 b0068_17 b0068_19 b0068_23 b0068_29).property ?_
  refine full_cons (chart 69 seeds21 (by decide) b0069_1 b0069_7 b0069_11 b0069_13 b0069_17 b0069_19 b0069_23 b0069_29).property ?_
  refine full_cons (chart 70 seeds21 (by decide) b0070_1 b0070_7 b0070_11 b0070_13 b0070_17 b0070_19 b0070_23 b0070_29).property ?_
  refine full_cons (chart 71 seeds21 (by decide) b0071_1 b0071_7 b0071_11 b0071_13 b0071_17 b0071_19 b0071_23 b0071_29).property ?_
  refine full_cons (chart 72 seeds21 (by decide) b0072_1 b0072_7 b0072_11 b0072_13 b0072_17 b0072_19 b0072_23 b0072_29).property ?_
  refine full_cons (chart 73 seeds21 (by decide) b0073_1 b0073_7 b0073_11 b0073_13 b0073_17 b0073_19 b0073_23 b0073_29).property ?_
  refine full_cons (chart 74 seeds22 (by decide) b0074_1 b0074_7 b0074_11 b0074_13 b0074_17 b0074_19 b0074_23 b0074_29).property ?_
  refine full_cons (chart 75 seeds22 (by decide) b0075_1 b0075_7 b0075_11 b0075_13 b0075_17 b0075_19 b0075_23 b0075_29).property ?_
  refine full_cons (chart 76 seeds22 (by decide) b0076_1 b0076_7 b0076_11 b0076_13 b0076_17 b0076_19 b0076_23 b0076_29).property ?_
  refine full_cons (chart 77 seeds22 (by decide) b0077_1 b0077_7 b0077_11 b0077_13 b0077_17 b0077_19 b0077_23 b0077_29).property ?_
  refine full_cons (chart 78 seeds22 (by decide) b0078_1 b0078_7 b0078_11 b0078_13 b0078_17 b0078_19 b0078_23 b0078_29).property ?_
  refine full_cons (chart 79 seeds22 (by decide) b0079_1 b0079_7 b0079_11 b0079_13 b0079_17 b0079_19 b0079_23 b0079_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update01 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 40 0 st) (h : Final (cached c 40 V01 st)) :
    Valid c 80 0 h.out :=
  run_chunk hc hd runs01 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs02 : FullSheets 80 V02 := by
  unfold V02
  refine full_cons (chart 80 seeds22 (by decide) b0080_1 b0080_7 b0080_11 b0080_13 b0080_17 b0080_19 b0080_23 b0080_29).property ?_
  refine full_cons (chart 81 seeds22 (by decide) b0081_1 b0081_7 b0081_11 b0081_13 b0081_17 b0081_19 b0081_23 b0081_29).property ?_
  refine full_cons (chart 82 seeds22 (by decide) b0082_1 b0082_7 b0082_11 b0082_13 b0082_17 b0082_19 b0082_23 b0082_29).property ?_
  refine full_cons (chart 83 seeds23 (by decide) b0083_1 b0083_7 b0083_11 b0083_13 b0083_17 b0083_19 b0083_23 b0083_29).property ?_
  refine full_cons (chart 84 seeds23 (by decide) b0084_1 b0084_7 b0084_11 b0084_13 b0084_17 b0084_19 b0084_23 b0084_29).property ?_
  refine full_cons (chart 85 seeds23 (by decide) b0085_1 b0085_7 b0085_11 b0085_13 b0085_17 b0085_19 b0085_23 b0085_29).property ?_
  refine full_cons (chart 86 seeds23 (by decide) b0086_1 b0086_7 b0086_11 b0086_13 b0086_17 b0086_19 b0086_23 b0086_29).property ?_
  refine full_cons (chart 87 seeds23 (by decide) b0087_1 b0087_7 b0087_11 b0087_13 b0087_17 b0087_19 b0087_23 b0087_29).property ?_
  refine full_cons (chart 88 seeds23 (by decide) b0088_1 b0088_7 b0088_11 b0088_13 b0088_17 b0088_19 b0088_23 b0088_29).property ?_
  refine full_cons (chart 89 seeds23 (by decide) b0089_1 b0089_7 b0089_11 b0089_13 b0089_17 b0089_19 b0089_23 b0089_29).property ?_
  refine full_cons (chart 90 seeds23 (by decide) b0090_1 b0090_7 b0090_11 b0090_13 b0090_17 b0090_19 b0090_23 b0090_29).property ?_
  refine full_cons (chart 91 seeds24 (by decide) b0091_1 b0091_7 b0091_11 b0091_13 b0091_17 b0091_19 b0091_23 b0091_29).property ?_
  refine full_cons (chart 92 seeds24 (by decide) b0092_1 b0092_7 b0092_11 b0092_13 b0092_17 b0092_19 b0092_23 b0092_29).property ?_
  refine full_cons (chart 93 seeds24 (by decide) b0093_1 b0093_7 b0093_11 b0093_13 b0093_17 b0093_19 b0093_23 b0093_29).property ?_
  refine full_cons (chart 94 seeds24 (by decide) b0094_1 b0094_7 b0094_11 b0094_13 b0094_17 b0094_19 b0094_23 b0094_29).property ?_
  refine full_cons (chart 95 seeds24 (by decide) b0095_1 b0095_7 b0095_11 b0095_13 b0095_17 b0095_19 b0095_23 b0095_29).property ?_
  refine full_cons (chart 96 seeds24 (by decide) b0096_1 b0096_7 b0096_11 b0096_13 b0096_17 b0096_19 b0096_23 b0096_29).property ?_
  refine full_cons (chart 97 seeds24 (by decide) b0097_1 b0097_7 b0097_11 b0097_13 b0097_17 b0097_19 b0097_23 b0097_29).property ?_
  refine full_cons (chart 98 seeds24 (by decide) b0098_1 b0098_7 b0098_11 b0098_13 b0098_17 b0098_19 b0098_23 b0098_29).property ?_
  refine full_cons (chart 99 seeds24 (by decide) b0099_1 b0099_7 b0099_11 b0099_13 b0099_17 b0099_19 b0099_23 b0099_29).property ?_
  refine full_cons (chart 100 seeds24 (by decide) b0100_1 b0100_7 b0100_11 b0100_13 b0100_17 b0100_19 b0100_23 b0100_29).property ?_
  refine full_cons (chart 101 seeds25 (by decide) b0101_1 b0101_7 b0101_11 b0101_13 b0101_17 b0101_19 b0101_23 b0101_29).property ?_
  refine full_cons (chart 102 seeds25 (by decide) b0102_1 b0102_7 b0102_11 b0102_13 b0102_17 b0102_19 b0102_23 b0102_29).property ?_
  refine full_cons (chart 103 seeds25 (by decide) b0103_1 b0103_7 b0103_11 b0103_13 b0103_17 b0103_19 b0103_23 b0103_29).property ?_
  refine full_cons (chart 104 seeds25 (by decide) b0104_1 b0104_7 b0104_11 b0104_13 b0104_17 b0104_19 b0104_23 b0104_29).property ?_
  refine full_cons (chart 105 seeds25 (by decide) b0105_1 b0105_7 b0105_11 b0105_13 b0105_17 b0105_19 b0105_23 b0105_29).property ?_
  refine full_cons (chart 106 seeds25 (by decide) b0106_1 b0106_7 b0106_11 b0106_13 b0106_17 b0106_19 b0106_23 b0106_29).property ?_
  refine full_cons (chart 107 seeds25 (by decide) b0107_1 b0107_7 b0107_11 b0107_13 b0107_17 b0107_19 b0107_23 b0107_29).property ?_
  refine full_cons (chart 108 seeds25 (by decide) b0108_1 b0108_7 b0108_11 b0108_13 b0108_17 b0108_19 b0108_23 b0108_29).property ?_
  refine full_cons (chart 109 seeds25 (by decide) b0109_1 b0109_7 b0109_11 b0109_13 b0109_17 b0109_19 b0109_23 b0109_29).property ?_
  refine full_cons (chart 110 seeds26 (by decide) b0110_1 b0110_7 b0110_11 b0110_13 b0110_17 b0110_19 b0110_23 b0110_29).property ?_
  refine full_cons (chart 111 seeds26 (by decide) b0111_1 b0111_7 b0111_11 b0111_13 b0111_17 b0111_19 b0111_23 b0111_29).property ?_
  refine full_cons (chart 112 seeds26 (by decide) b0112_1 b0112_7 b0112_11 b0112_13 b0112_17 b0112_19 b0112_23 b0112_29).property ?_
  refine full_cons (chart 113 seeds26 (by decide) b0113_1 b0113_7 b0113_11 b0113_13 b0113_17 b0113_19 b0113_23 b0113_29).property ?_
  refine full_cons (chart 114 seeds26 (by decide) b0114_1 b0114_7 b0114_11 b0114_13 b0114_17 b0114_19 b0114_23 b0114_29).property ?_
  refine full_cons (chart 115 seeds26 (by decide) b0115_1 b0115_7 b0115_11 b0115_13 b0115_17 b0115_19 b0115_23 b0115_29).property ?_
  refine full_cons (chart 116 seeds26 (by decide) b0116_1 b0116_7 b0116_11 b0116_13 b0116_17 b0116_19 b0116_23 b0116_29).property ?_
  refine full_cons (chart 117 seeds26 (by decide) b0117_1 b0117_7 b0117_11 b0117_13 b0117_17 b0117_19 b0117_23 b0117_29).property ?_
  refine full_cons (chart 118 seeds26 (by decide) b0118_1 b0118_7 b0118_11 b0118_13 b0118_17 b0118_19 b0118_23 b0118_29).property ?_
  refine full_cons (chart 119 seeds26 (by decide) b0119_1 b0119_7 b0119_11 b0119_13 b0119_17 b0119_19 b0119_23 b0119_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update02 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 80 0 st) (h : Final (cached c 80 V02 st)) :
    Valid c 120 0 h.out :=
  run_chunk hc hd runs02 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs03 : FullSheets 120 V03 := by
  unfold V03
  refine full_cons (chart 120 seeds26 (by decide) b0120_1 b0120_7 b0120_11 b0120_13 b0120_17 b0120_19 b0120_23 b0120_29).property ?_
  refine full_cons (chart 121 seeds27 (by decide) b0121_1 b0121_7 b0121_11 b0121_13 b0121_17 b0121_19 b0121_23 b0121_29).property ?_
  refine full_cons (chart 122 seeds27 (by decide) b0122_1 b0122_7 b0122_11 b0122_13 b0122_17 b0122_19 b0122_23 b0122_29).property ?_
  refine full_cons (chart 123 seeds27 (by decide) b0123_1 b0123_7 b0123_11 b0123_13 b0123_17 b0123_19 b0123_23 b0123_29).property ?_
  refine full_cons (chart 124 seeds27 (by decide) b0124_1 b0124_7 b0124_11 b0124_13 b0124_17 b0124_19 b0124_23 b0124_29).property ?_
  refine full_cons (chart 125 seeds27 (by decide) b0125_1 b0125_7 b0125_11 b0125_13 b0125_17 b0125_19 b0125_23 b0125_29).property ?_
  refine full_cons (chart 126 seeds27 (by decide) b0126_1 b0126_7 b0126_11 b0126_13 b0126_17 b0126_19 b0126_23 b0126_29).property ?_
  refine full_cons (chart 127 seeds27 (by decide) b0127_1 b0127_7 b0127_11 b0127_13 b0127_17 b0127_19 b0127_23 b0127_29).property ?_
  refine full_cons (chart 128 seeds27 (by decide) b0128_1 b0128_7 b0128_11 b0128_13 b0128_17 b0128_19 b0128_23 b0128_29).property ?_
  refine full_cons (chart 129 seeds27 (by decide) b0129_1 b0129_7 b0129_11 b0129_13 b0129_17 b0129_19 b0129_23 b0129_29).property ?_
  refine full_cons (chart 130 seeds27 (by decide) b0130_1 b0130_7 b0130_11 b0130_13 b0130_17 b0130_19 b0130_23 b0130_29).property ?_
  refine full_cons (chart 131 seeds27 (by decide) b0131_1 b0131_7 b0131_11 b0131_13 b0131_17 b0131_19 b0131_23 b0131_29).property ?_
  refine full_cons (chart 132 seeds28 (by decide) b0132_1 b0132_7 b0132_11 b0132_13 b0132_17 b0132_19 b0132_23 b0132_29).property ?_
  refine full_cons (chart 133 seeds28 (by decide) b0133_1 b0133_7 b0133_11 b0133_13 b0133_17 b0133_19 b0133_23 b0133_29).property ?_
  refine full_cons (chart 134 seeds28 (by decide) b0134_1 b0134_7 b0134_11 b0134_13 b0134_17 b0134_19 b0134_23 b0134_29).property ?_
  refine full_cons (chart 135 seeds28 (by decide) b0135_1 b0135_7 b0135_11 b0135_13 b0135_17 b0135_19 b0135_23 b0135_29).property ?_
  refine full_cons (chart 136 seeds28 (by decide) b0136_1 b0136_7 b0136_11 b0136_13 b0136_17 b0136_19 b0136_23 b0136_29).property ?_
  refine full_cons (chart 137 seeds28 (by decide) b0137_1 b0137_7 b0137_11 b0137_13 b0137_17 b0137_19 b0137_23 b0137_29).property ?_
  refine full_cons (chart 138 seeds28 (by decide) b0138_1 b0138_7 b0138_11 b0138_13 b0138_17 b0138_19 b0138_23 b0138_29).property ?_
  refine full_cons (chart 139 seeds28 (by decide) b0139_1 b0139_7 b0139_11 b0139_13 b0139_17 b0139_19 b0139_23 b0139_29).property ?_
  refine full_cons (chart 140 seeds28 (by decide) b0140_1 b0140_7 b0140_11 b0140_13 b0140_17 b0140_19 b0140_23 b0140_29).property ?_
  refine full_cons (chart 141 seeds28 (by decide) b0141_1 b0141_7 b0141_11 b0141_13 b0141_17 b0141_19 b0141_23 b0141_29).property ?_
  refine full_cons (chart 142 seeds29 (by decide) b0142_1 b0142_7 b0142_11 b0142_13 b0142_17 b0142_19 b0142_23 b0142_29).property ?_
  refine full_cons (chart 143 seeds29 (by decide) b0143_1 b0143_7 b0143_11 b0143_13 b0143_17 b0143_19 b0143_23 b0143_29).property ?_
  refine full_cons (chart 144 seeds29 (by decide) b0144_1 b0144_7 b0144_11 b0144_13 b0144_17 b0144_19 b0144_23 b0144_29).property ?_
  refine full_cons (chart 145 seeds29 (by decide) b0145_1 b0145_7 b0145_11 b0145_13 b0145_17 b0145_19 b0145_23 b0145_29).property ?_
  refine full_cons (chart 146 seeds29 (by decide) b0146_1 b0146_7 b0146_11 b0146_13 b0146_17 b0146_19 b0146_23 b0146_29).property ?_
  refine full_cons (chart 147 seeds29 (by decide) b0147_1 b0147_7 b0147_11 b0147_13 b0147_17 b0147_19 b0147_23 b0147_29).property ?_
  refine full_cons (chart 148 seeds29 (by decide) b0148_1 b0148_7 b0148_11 b0148_13 b0148_17 b0148_19 b0148_23 b0148_29).property ?_
  refine full_cons (chart 149 seeds29 (by decide) b0149_1 b0149_7 b0149_11 b0149_13 b0149_17 b0149_19 b0149_23 b0149_29).property ?_
  refine full_cons (chart 150 seeds29 (by decide) b0150_1 b0150_7 b0150_11 b0150_13 b0150_17 b0150_19 b0150_23 b0150_29).property ?_
  refine full_cons (chart 151 seeds29 (by decide) b0151_1 b0151_7 b0151_11 b0151_13 b0151_17 b0151_19 b0151_23 b0151_29).property ?_
  refine full_cons (chart 152 seeds29 (by decide) b0152_1 b0152_7 b0152_11 b0152_13 b0152_17 b0152_19 b0152_23 b0152_29).property ?_
  refine full_cons (chart 153 seeds30 (by decide) b0153_1 b0153_7 b0153_11 b0153_13 b0153_17 b0153_19 b0153_23 b0153_29).property ?_
  refine full_cons (chart 154 seeds30 (by decide) b0154_1 b0154_7 b0154_11 b0154_13 b0154_17 b0154_19 b0154_23 b0154_29).property ?_
  refine full_cons (chart 155 seeds30 (by decide) b0155_1 b0155_7 b0155_11 b0155_13 b0155_17 b0155_19 b0155_23 b0155_29).property ?_
  refine full_cons (chart 156 seeds30 (by decide) b0156_1 b0156_7 b0156_11 b0156_13 b0156_17 b0156_19 b0156_23 b0156_29).property ?_
  refine full_cons (chart 157 seeds30 (by decide) b0157_1 b0157_7 b0157_11 b0157_13 b0157_17 b0157_19 b0157_23 b0157_29).property ?_
  refine full_cons (chart 158 seeds30 (by decide) b0158_1 b0158_7 b0158_11 b0158_13 b0158_17 b0158_19 b0158_23 b0158_29).property ?_
  refine full_cons (chart 159 seeds30 (by decide) b0159_1 b0159_7 b0159_11 b0159_13 b0159_17 b0159_19 b0159_23 b0159_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update03 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 120 0 st) (h : Final (cached c 120 V03 st)) :
    Valid c 160 0 h.out :=
  run_chunk hc hd runs03 (by decide) hv h

end
end G018Wheel
namespace G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs04 : FullSheets 160 V04 := by
  unfold V04
  refine full_cons (chart 160 seeds30 (by decide) b0160_1 b0160_7 b0160_11 b0160_13 b0160_17 b0160_19 b0160_23 b0160_29).property ?_
  refine full_cons (chart 161 seeds30 (by decide) b0161_1 b0161_7 b0161_11 b0161_13 b0161_17 b0161_19 b0161_23 b0161_29).property ?_
  refine full_cons (chart 162 seeds30 (by decide) b0162_1 b0162_7 b0162_11 b0162_13 b0162_17 b0162_19 b0162_23 b0162_29).property ?_
  refine full_cons (chart 163 seeds30 (by decide) b0163_1 b0163_7 b0163_11 b0163_13 b0163_17 b0163_19 b0163_23 b0163_29).property ?_
  refine full_cons (chart 164 seeds30 (by decide) b0164_1 b0164_7 b0164_11 b0164_13 b0164_17 b0164_19 b0164_23 b0164_29).property ?_
  refine full_cons (chart 165 seeds30 (by decide) b0165_1 b0165_7 b0165_11 b0165_13 b0165_17 b0165_19 b0165_23 b0165_29).property ?_
  refine full_cons (chart 166 seeds31 (by decide) b0166_1 b0166_7 b0166_11 b0166_13 b0166_17 b0166_19 b0166_23 b0166_29).property ?_
  refine full_cons (chart 167 seeds31 (by decide) b0167_1 b0167_7 b0167_11 b0167_13 b0167_17 b0167_19 b0167_23 b0167_29).property ?_
  refine full_cons (chart 168 seeds31 (by decide) b0168_1 b0168_7 b0168_11 b0168_13 b0168_17 b0168_19 b0168_23 b0168_29).property ?_
  refine full_cons (chart 169 seeds31 (by decide) b0169_1 b0169_7 b0169_11 b0169_13 b0169_17 b0169_19 b0169_23 b0169_29).property ?_
  refine full_cons (chart 170 seeds31 (by decide) b0170_1 b0170_7 b0170_11 b0170_13 b0170_17 b0170_19 b0170_23 b0170_29).property ?_
  refine full_cons (chart 171 seeds31 (by decide) b0171_1 b0171_7 b0171_11 b0171_13 b0171_17 b0171_19 b0171_23 b0171_29).property ?_
  refine full_cons (chart 172 seeds31 (by decide) b0172_1 b0172_7 b0172_11 b0172_13 b0172_17 b0172_19 b0172_23 b0172_29).property ?_
  refine full_cons (chart 173 seeds31 (by decide) b0173_1 b0173_7 b0173_11 b0173_13 b0173_17 b0173_19 b0173_23 b0173_29).property ?_
  refine full_cons (chart 174 seeds31 (by decide) b0174_1 b0174_7 b0174_11 b0174_13 b0174_17 b0174_19 b0174_23 b0174_29).property ?_
  refine full_cons (chart 175 seeds31 (by decide) b0175_1 b0175_7 b0175_11 b0175_13 b0175_17 b0175_19 b0175_23 b0175_29).property ?_
  refine full_cons (chart 176 seeds31 (by decide) b0176_1 b0176_7 b0176_11 b0176_13 b0176_17 b0176_19 b0176_23 b0176_29).property ?_
  refine full_cons (chart 177 seeds31 (by decide) b0177_1 b0177_7 b0177_11 b0177_13 b0177_17 b0177_19 b0177_23 b0177_29).property ?_
  refine full_cons (chart 178 seeds32 (by decide) b0178_1 b0178_7 b0178_11 b0178_13 b0178_17 b0178_19 b0178_23 b0178_29).property ?_
  refine full_cons (chart 179 seeds32 (by decide) b0179_1 b0179_7 b0179_11 b0179_13 b0179_17 b0179_19 b0179_23 b0179_29).property ?_
  refine full_cons (chart 180 seeds32 (by decide) b0180_1 b0180_7 b0180_11 b0180_13 b0180_17 b0180_19 b0180_23 b0180_29).property ?_
  refine full_cons (chart 181 seeds32 (by decide) b0181_1 b0181_7 b0181_11 b0181_13 b0181_17 b0181_19 b0181_23 b0181_29).property ?_
  refine full_cons (chart 182 seeds32 (by decide) b0182_1 b0182_7 b0182_11 b0182_13 b0182_17 b0182_19 b0182_23 b0182_29).property ?_
  refine full_cons (chart 183 seeds32 (by decide) b0183_1 b0183_7 b0183_11 b0183_13 b0183_17 b0183_19 b0183_23 b0183_29).property ?_
  refine full_cons (chart 184 seeds32 (by decide) b0184_1 b0184_7 b0184_11 b0184_13 b0184_17 b0184_19 b0184_23 b0184_29).property ?_
  refine full_cons (chart 185 seeds32 (by decide) b0185_1 b0185_7 b0185_11 b0185_13 b0185_17 b0185_19 b0185_23 b0185_29).property ?_
  refine full_cons (chart 186 seeds32 (by decide) b0186_1 b0186_7 b0186_11 b0186_13 b0186_17 b0186_19 b0186_23 b0186_29).property ?_
  refine full_cons (chart 187 seeds32 (by decide) b0187_1 b0187_7 b0187_11 b0187_13 b0187_17 b0187_19 b0187_23 b0187_29).property ?_
  refine full_cons (chart 188 seeds32 (by decide) b0188_1 b0188_7 b0188_11 b0188_13 b0188_17 b0188_19 b0188_23 b0188_29).property ?_
  refine full_cons (chart 189 seeds32 (by decide) b0189_1 b0189_7 b0189_11 b0189_13 b0189_17 b0189_19 b0189_23 b0189_29).property ?_
  refine full_cons (chart 190 seeds32 (by decide) b0190_1 b0190_7 b0190_11 b0190_13 b0190_17 b0190_19 b0190_23 b0190_29).property ?_
  refine full_cons (chart 191 seeds32 (by decide) b0191_1 b0191_7 b0191_11 b0191_13 b0191_17 b0191_19 b0191_23 b0191_29).property ?_
  refine full_cons (chart 192 seeds33 (by decide) b0192_1 b0192_7 b0192_11 b0192_13 b0192_17 b0192_19 b0192_23 b0192_29).property ?_
  refine full_cons (chart 193 seeds33 (by decide) b0193_1 b0193_7 b0193_11 b0193_13 b0193_17 b0193_19 b0193_23 b0193_29).property ?_
  refine full_cons (chart 194 seeds33 (by decide) b0194_1 b0194_7 b0194_11 b0194_13 b0194_17 b0194_19 b0194_23 b0194_29).property ?_
  refine full_cons (chart 195 seeds33 (by decide) b0195_1 b0195_7 b0195_11 b0195_13 b0195_17 b0195_19 b0195_23 b0195_29).property ?_
  refine full_cons (chart 196 seeds33 (by decide) b0196_1 b0196_7 b0196_11 b0196_13 b0196_17 b0196_19 b0196_23 b0196_29).property ?_
  refine full_cons (chart 197 seeds33 (by decide) b0197_1 b0197_7 b0197_11 b0197_13 b0197_17 b0197_19 b0197_23 b0197_29).property ?_
  refine full_cons (chart 198 seeds33 (by decide) b0198_1 b0198_7 b0198_11 b0198_13 b0198_17 b0198_19 b0198_23 b0198_29).property ?_
  refine full_cons (chart 199 seeds33 (by decide) b0199_1 b0199_7 b0199_11 b0199_13 b0199_17 b0199_19 b0199_23 b0199_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update04 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 160 0 st) (h : Final (cached c 160 V04 st)) :
    Valid c 200 0 h.out :=
  run_chunk hc hd runs04 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs05 : FullSheets 200 V05 := by
  unfold V05
  refine full_cons (chart 200 seeds33 (by decide) b0200_1 b0200_7 b0200_11 b0200_13 b0200_17 b0200_19 b0200_23 b0200_29).property ?_
  refine full_cons (chart 201 seeds33 (by decide) b0201_1 b0201_7 b0201_11 b0201_13 b0201_17 b0201_19 b0201_23 b0201_29).property ?_
  refine full_cons (chart 202 seeds33 (by decide) b0202_1 b0202_7 b0202_11 b0202_13 b0202_17 b0202_19 b0202_23 b0202_29).property ?_
  refine full_cons (chart 203 seeds33 (by decide) b0203_1 b0203_7 b0203_11 b0203_13 b0203_17 b0203_19 b0203_23 b0203_29).property ?_
  refine full_cons (chart 204 seeds33 (by decide) b0204_1 b0204_7 b0204_11 b0204_13 b0204_17 b0204_19 b0204_23 b0204_29).property ?_
  refine full_cons (chart 205 seeds34 (by decide) b0205_1 b0205_7 b0205_11 b0205_13 b0205_17 b0205_19 b0205_23 b0205_29).property ?_
  refine full_cons (chart 206 seeds34 (by decide) b0206_1 b0206_7 b0206_11 b0206_13 b0206_17 b0206_19 b0206_23 b0206_29).property ?_
  refine full_cons (chart 207 seeds34 (by decide) b0207_1 b0207_7 b0207_11 b0207_13 b0207_17 b0207_19 b0207_23 b0207_29).property ?_
  refine full_cons (chart 208 seeds34 (by decide) b0208_1 b0208_7 b0208_11 b0208_13 b0208_17 b0208_19 b0208_23 b0208_29).property ?_
  refine full_cons (chart 209 seeds34 (by decide) b0209_1 b0209_7 b0209_11 b0209_13 b0209_17 b0209_19 b0209_23 b0209_29).property ?_
  refine full_cons (chart 210 seeds34 (by decide) b0210_1 b0210_7 b0210_11 b0210_13 b0210_17 b0210_19 b0210_23 b0210_29).property ?_
  refine full_cons (chart 211 seeds34 (by decide) b0211_1 b0211_7 b0211_11 b0211_13 b0211_17 b0211_19 b0211_23 b0211_29).property ?_
  refine full_cons (chart 212 seeds34 (by decide) b0212_1 b0212_7 b0212_11 b0212_13 b0212_17 b0212_19 b0212_23 b0212_29).property ?_
  refine full_cons (chart 213 seeds34 (by decide) b0213_1 b0213_7 b0213_11 b0213_13 b0213_17 b0213_19 b0213_23 b0213_29).property ?_
  refine full_cons (chart 214 seeds34 (by decide) b0214_1 b0214_7 b0214_11 b0214_13 b0214_17 b0214_19 b0214_23 b0214_29).property ?_
  refine full_cons (chart 215 seeds34 (by decide) b0215_1 b0215_7 b0215_11 b0215_13 b0215_17 b0215_19 b0215_23 b0215_29).property ?_
  refine full_cons (chart 216 seeds34 (by decide) b0216_1 b0216_7 b0216_11 b0216_13 b0216_17 b0216_19 b0216_23 b0216_29).property ?_
  refine full_cons (chart 217 seeds34 (by decide) b0217_1 b0217_7 b0217_11 b0217_13 b0217_17 b0217_19 b0217_23 b0217_29).property ?_
  refine full_cons (chart 218 seeds34 (by decide) b0218_1 b0218_7 b0218_11 b0218_13 b0218_17 b0218_19 b0218_23 b0218_29).property ?_
  refine full_cons (chart 219 seeds34 (by decide) b0219_1 b0219_7 b0219_11 b0219_13 b0219_17 b0219_19 b0219_23 b0219_29).property ?_
  refine full_cons (chart 220 seeds35 (by decide) b0220_1 b0220_7 b0220_11 b0220_13 b0220_17 b0220_19 b0220_23 b0220_29).property ?_
  refine full_cons (chart 221 seeds35 (by decide) b0221_1 b0221_7 b0221_11 b0221_13 b0221_17 b0221_19 b0221_23 b0221_29).property ?_
  refine full_cons (chart 222 seeds35 (by decide) b0222_1 b0222_7 b0222_11 b0222_13 b0222_17 b0222_19 b0222_23 b0222_29).property ?_
  refine full_cons (chart 223 seeds35 (by decide) b0223_1 b0223_7 b0223_11 b0223_13 b0223_17 b0223_19 b0223_23 b0223_29).property ?_
  refine full_cons (chart 224 seeds35 (by decide) b0224_1 b0224_7 b0224_11 b0224_13 b0224_17 b0224_19 b0224_23 b0224_29).property ?_
  refine full_cons (chart 225 seeds35 (by decide) b0225_1 b0225_7 b0225_11 b0225_13 b0225_17 b0225_19 b0225_23 b0225_29).property ?_
  refine full_cons (chart 226 seeds35 (by decide) b0226_1 b0226_7 b0226_11 b0226_13 b0226_17 b0226_19 b0226_23 b0226_29).property ?_
  refine full_cons (chart 227 seeds35 (by decide) b0227_1 b0227_7 b0227_11 b0227_13 b0227_17 b0227_19 b0227_23 b0227_29).property ?_
  refine full_cons (chart 228 seeds35 (by decide) b0228_1 b0228_7 b0228_11 b0228_13 b0228_17 b0228_19 b0228_23 b0228_29).property ?_
  refine full_cons (chart 229 seeds35 (by decide) b0229_1 b0229_7 b0229_11 b0229_13 b0229_17 b0229_19 b0229_23 b0229_29).property ?_
  refine full_cons (chart 230 seeds35 (by decide) b0230_1 b0230_7 b0230_11 b0230_13 b0230_17 b0230_19 b0230_23 b0230_29).property ?_
  refine full_cons (chart 231 seeds35 (by decide) b0231_1 b0231_7 b0231_11 b0231_13 b0231_17 b0231_19 b0231_23 b0231_29).property ?_
  refine full_cons (chart 232 seeds35 (by decide) b0232_1 b0232_7 b0232_11 b0232_13 b0232_17 b0232_19 b0232_23 b0232_29).property ?_
  refine full_cons (chart 233 seeds36 (by decide) b0233_1 b0233_7 b0233_11 b0233_13 b0233_17 b0233_19 b0233_23 b0233_29).property ?_
  refine full_cons (chart 234 seeds36 (by decide) b0234_1 b0234_7 b0234_11 b0234_13 b0234_17 b0234_19 b0234_23 b0234_29).property ?_
  refine full_cons (chart 235 seeds36 (by decide) b0235_1 b0235_7 b0235_11 b0235_13 b0235_17 b0235_19 b0235_23 b0235_29).property ?_
  refine full_cons (chart 236 seeds36 (by decide) b0236_1 b0236_7 b0236_11 b0236_13 b0236_17 b0236_19 b0236_23 b0236_29).property ?_
  refine full_cons (chart 237 seeds36 (by decide) b0237_1 b0237_7 b0237_11 b0237_13 b0237_17 b0237_19 b0237_23 b0237_29).property ?_
  refine full_cons (chart 238 seeds36 (by decide) b0238_1 b0238_7 b0238_11 b0238_13 b0238_17 b0238_19 b0238_23 b0238_29).property ?_
  refine full_cons (chart 239 seeds36 (by decide) b0239_1 b0239_7 b0239_11 b0239_13 b0239_17 b0239_19 b0239_23 b0239_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update05 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 200 0 st) (h : Final (cached c 200 V05 st)) :
    Valid c 240 0 h.out :=
  run_chunk hc hd runs05 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs06 : FullSheets 240 V06 := by
  unfold V06
  refine full_cons (chart 240 seeds36 (by decide) b0240_1 b0240_7 b0240_11 b0240_13 b0240_17 b0240_19 b0240_23 b0240_29).property ?_
  refine full_cons (chart 241 seeds36 (by decide) b0241_1 b0241_7 b0241_11 b0241_13 b0241_17 b0241_19 b0241_23 b0241_29).property ?_
  refine full_cons (chart 242 seeds36 (by decide) b0242_1 b0242_7 b0242_11 b0242_13 b0242_17 b0242_19 b0242_23 b0242_29).property ?_
  refine full_cons (chart 243 seeds36 (by decide) b0243_1 b0243_7 b0243_11 b0243_13 b0243_17 b0243_19 b0243_23 b0243_29).property ?_
  refine full_cons (chart 244 seeds36 (by decide) b0244_1 b0244_7 b0244_11 b0244_13 b0244_17 b0244_19 b0244_23 b0244_29).property ?_
  refine full_cons (chart 245 seeds36 (by decide) b0245_1 b0245_7 b0245_11 b0245_13 b0245_17 b0245_19 b0245_23 b0245_29).property ?_
  refine full_cons (chart 246 seeds36 (by decide) b0246_1 b0246_7 b0246_11 b0246_13 b0246_17 b0246_19 b0246_23 b0246_29).property ?_
  refine full_cons (chart 247 seeds36 (by decide) b0247_1 b0247_7 b0247_11 b0247_13 b0247_17 b0247_19 b0247_23 b0247_29).property ?_
  refine full_cons (chart 248 seeds36 (by decide) b0248_1 b0248_7 b0248_11 b0248_13 b0248_17 b0248_19 b0248_23 b0248_29).property ?_
  refine full_cons (chart 249 seeds37 (by decide) b0249_1 b0249_7 b0249_11 b0249_13 b0249_17 b0249_19 b0249_23 b0249_29).property ?_
  refine full_cons (chart 250 seeds37 (by decide) b0250_1 b0250_7 b0250_11 b0250_13 b0250_17 b0250_19 b0250_23 b0250_29).property ?_
  refine full_cons (chart 251 seeds37 (by decide) b0251_1 b0251_7 b0251_11 b0251_13 b0251_17 b0251_19 b0251_23 b0251_29).property ?_
  refine full_cons (chart 252 seeds37 (by decide) b0252_1 b0252_7 b0252_11 b0252_13 b0252_17 b0252_19 b0252_23 b0252_29).property ?_
  refine full_cons (chart 253 seeds37 (by decide) b0253_1 b0253_7 b0253_11 b0253_13 b0253_17 b0253_19 b0253_23 b0253_29).property ?_
  refine full_cons (chart 254 seeds37 (by decide) b0254_1 b0254_7 b0254_11 b0254_13 b0254_17 b0254_19 b0254_23 b0254_29).property ?_
  refine full_cons (chart 255 seeds37 (by decide) b0255_1 b0255_7 b0255_11 b0255_13 b0255_17 b0255_19 b0255_23 b0255_29).property ?_
  refine full_cons (chart 256 seeds37 (by decide) b0256_1 b0256_7 b0256_11 b0256_13 b0256_17 b0256_19 b0256_23 b0256_29).property ?_
  refine full_cons (chart 257 seeds37 (by decide) b0257_1 b0257_7 b0257_11 b0257_13 b0257_17 b0257_19 b0257_23 b0257_29).property ?_
  refine full_cons (chart 258 seeds37 (by decide) b0258_1 b0258_7 b0258_11 b0258_13 b0258_17 b0258_19 b0258_23 b0258_29).property ?_
  refine full_cons (chart 259 seeds37 (by decide) b0259_1 b0259_7 b0259_11 b0259_13 b0259_17 b0259_19 b0259_23 b0259_29).property ?_
  refine full_cons (chart 260 seeds37 (by decide) b0260_1 b0260_7 b0260_11 b0260_13 b0260_17 b0260_19 b0260_23 b0260_29).property ?_
  refine full_cons (chart 261 seeds37 (by decide) b0261_1 b0261_7 b0261_11 b0261_13 b0261_17 b0261_19 b0261_23 b0261_29).property ?_
  refine full_cons (chart 262 seeds37 (by decide) b0262_1 b0262_7 b0262_11 b0262_13 b0262_17 b0262_19 b0262_23 b0262_29).property ?_
  refine full_cons (chart 263 seeds37 (by decide) b0263_1 b0263_7 b0263_11 b0263_13 b0263_17 b0263_19 b0263_23 b0263_29).property ?_
  refine full_cons (chart 264 seeds37 (by decide) b0264_1 b0264_7 b0264_11 b0264_13 b0264_17 b0264_19 b0264_23 b0264_29).property ?_
  refine full_cons (chart 265 seeds37 (by decide) b0265_1 b0265_7 b0265_11 b0265_13 b0265_17 b0265_19 b0265_23 b0265_29).property ?_
  refine full_cons (chart 266 seeds38 (by decide) b0266_1 b0266_7 b0266_11 b0266_13 b0266_17 b0266_19 b0266_23 b0266_29).property ?_
  refine full_cons (chart 267 seeds38 (by decide) b0267_1 b0267_7 b0267_11 b0267_13 b0267_17 b0267_19 b0267_23 b0267_29).property ?_
  refine full_cons (chart 268 seeds38 (by decide) b0268_1 b0268_7 b0268_11 b0268_13 b0268_17 b0268_19 b0268_23 b0268_29).property ?_
  refine full_cons (chart 269 seeds38 (by decide) b0269_1 b0269_7 b0269_11 b0269_13 b0269_17 b0269_19 b0269_23 b0269_29).property ?_
  refine full_cons (chart 270 seeds38 (by decide) b0270_1 b0270_7 b0270_11 b0270_13 b0270_17 b0270_19 b0270_23 b0270_29).property ?_
  refine full_cons (chart 271 seeds38 (by decide) b0271_1 b0271_7 b0271_11 b0271_13 b0271_17 b0271_19 b0271_23 b0271_29).property ?_
  refine full_cons (chart 272 seeds38 (by decide) b0272_1 b0272_7 b0272_11 b0272_13 b0272_17 b0272_19 b0272_23 b0272_29).property ?_
  refine full_cons (chart 273 seeds38 (by decide) b0273_1 b0273_7 b0273_11 b0273_13 b0273_17 b0273_19 b0273_23 b0273_29).property ?_
  refine full_cons (chart 274 seeds38 (by decide) b0274_1 b0274_7 b0274_11 b0274_13 b0274_17 b0274_19 b0274_23 b0274_29).property ?_
  refine full_cons (chart 275 seeds38 (by decide) b0275_1 b0275_7 b0275_11 b0275_13 b0275_17 b0275_19 b0275_23 b0275_29).property ?_
  refine full_cons (chart 276 seeds38 (by decide) b0276_1 b0276_7 b0276_11 b0276_13 b0276_17 b0276_19 b0276_23 b0276_29).property ?_
  refine full_cons (chart 277 seeds38 (by decide) b0277_1 b0277_7 b0277_11 b0277_13 b0277_17 b0277_19 b0277_23 b0277_29).property ?_
  refine full_cons (chart 278 seeds38 (by decide) b0278_1 b0278_7 b0278_11 b0278_13 b0278_17 b0278_19 b0278_23 b0278_29).property ?_
  refine full_cons (chart 279 seeds38 (by decide) b0279_1 b0279_7 b0279_11 b0279_13 b0279_17 b0279_19 b0279_23 b0279_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update06 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 240 0 st) (h : Final (cached c 240 V06 st)) :
    Valid c 280 0 h.out :=
  run_chunk hc hd runs06 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs07 : FullSheets 280 V07 := by
  unfold V07
  refine full_cons (chart 280 seeds38 (by decide) b0280_1 b0280_7 b0280_11 b0280_13 b0280_17 b0280_19 b0280_23 b0280_29).property ?_
  refine full_cons (chart 281 seeds38 (by decide) b0281_1 b0281_7 b0281_11 b0281_13 b0281_17 b0281_19 b0281_23 b0281_29).property ?_
  refine full_cons (chart 282 seeds39 (by decide) b0282_1 b0282_7 b0282_11 b0282_13 b0282_17 b0282_19 b0282_23 b0282_29).property ?_
  refine full_cons (chart 283 seeds39 (by decide) b0283_1 b0283_7 b0283_11 b0283_13 b0283_17 b0283_19 b0283_23 b0283_29).property ?_
  refine full_cons (chart 284 seeds39 (by decide) b0284_1 b0284_7 b0284_11 b0284_13 b0284_17 b0284_19 b0284_23 b0284_29).property ?_
  refine full_cons (chart 285 seeds39 (by decide) b0285_1 b0285_7 b0285_11 b0285_13 b0285_17 b0285_19 b0285_23 b0285_29).property ?_
  refine full_cons (chart 286 seeds39 (by decide) b0286_1 b0286_7 b0286_11 b0286_13 b0286_17 b0286_19 b0286_23 b0286_29).property ?_
  refine full_cons (chart 287 seeds39 (by decide) b0287_1 b0287_7 b0287_11 b0287_13 b0287_17 b0287_19 b0287_23 b0287_29).property ?_
  refine full_cons (chart 288 seeds39 (by decide) b0288_1 b0288_7 b0288_11 b0288_13 b0288_17 b0288_19 b0288_23 b0288_29).property ?_
  refine full_cons (chart 289 seeds39 (by decide) b0289_1 b0289_7 b0289_11 b0289_13 b0289_17 b0289_19 b0289_23 b0289_29).property ?_
  refine full_cons (chart 290 seeds39 (by decide) b0290_1 b0290_7 b0290_11 b0290_13 b0290_17 b0290_19 b0290_23 b0290_29).property ?_
  refine full_cons (chart 291 seeds39 (by decide) b0291_1 b0291_7 b0291_11 b0291_13 b0291_17 b0291_19 b0291_23 b0291_29).property ?_
  refine full_cons (chart 292 seeds39 (by decide) b0292_1 b0292_7 b0292_11 b0292_13 b0292_17 b0292_19 b0292_23 b0292_29).property ?_
  refine full_cons (chart 293 seeds39 (by decide) b0293_1 b0293_7 b0293_11 b0293_13 b0293_17 b0293_19 b0293_23 b0293_29).property ?_
  refine full_cons (chart 294 seeds39 (by decide) b0294_1 b0294_7 b0294_11 b0294_13 b0294_17 b0294_19 b0294_23 b0294_29).property ?_
  refine full_cons (chart 295 seeds39 (by decide) b0295_1 b0295_7 b0295_11 b0295_13 b0295_17 b0295_19 b0295_23 b0295_29).property ?_
  refine full_cons (chart 296 seeds39 (by decide) b0296_1 b0296_7 b0296_11 b0296_13 b0296_17 b0296_19 b0296_23 b0296_29).property ?_
  refine full_cons (chart 297 seeds39 (by decide) b0297_1 b0297_7 b0297_11 b0297_13 b0297_17 b0297_19 b0297_23 b0297_29).property ?_
  refine full_cons (chart 298 seeds39 (by decide) b0298_1 b0298_7 b0298_11 b0298_13 b0298_17 b0298_19 b0298_23 b0298_29).property ?_
  refine full_cons (chart 299 seeds40 (by decide) b0299_1 b0299_7 b0299_11 b0299_13 b0299_17 b0299_19 b0299_23 b0299_29).property ?_
  refine full_cons (chart 300 seeds40 (by decide) b0300_1 b0300_7 b0300_11 b0300_13 b0300_17 b0300_19 b0300_23 b0300_29).property ?_
  refine full_cons (chart 301 seeds40 (by decide) b0301_1 b0301_7 b0301_11 b0301_13 b0301_17 b0301_19 b0301_23 b0301_29).property ?_
  refine full_cons (chart 302 seeds40 (by decide) b0302_1 b0302_7 b0302_11 b0302_13 b0302_17 b0302_19 b0302_23 b0302_29).property ?_
  refine full_cons (chart 303 seeds40 (by decide) b0303_1 b0303_7 b0303_11 b0303_13 b0303_17 b0303_19 b0303_23 b0303_29).property ?_
  refine full_cons (chart 304 seeds40 (by decide) b0304_1 b0304_7 b0304_11 b0304_13 b0304_17 b0304_19 b0304_23 b0304_29).property ?_
  refine full_cons (chart 305 seeds40 (by decide) b0305_1 b0305_7 b0305_11 b0305_13 b0305_17 b0305_19 b0305_23 b0305_29).property ?_
  refine full_cons (chart 306 seeds40 (by decide) b0306_1 b0306_7 b0306_11 b0306_13 b0306_17 b0306_19 b0306_23 b0306_29).property ?_
  refine full_cons (chart 307 seeds40 (by decide) b0307_1 b0307_7 b0307_11 b0307_13 b0307_17 b0307_19 b0307_23 b0307_29).property ?_
  refine full_cons (chart 308 seeds40 (by decide) b0308_1 b0308_7 b0308_11 b0308_13 b0308_17 b0308_19 b0308_23 b0308_29).property ?_
  refine full_cons (chart 309 seeds40 (by decide) b0309_1 b0309_7 b0309_11 b0309_13 b0309_17 b0309_19 b0309_23 b0309_29).property ?_
  refine full_cons (chart 310 seeds40 (by decide) b0310_1 b0310_7 b0310_11 b0310_13 b0310_17 b0310_19 b0310_23 b0310_29).property ?_
  refine full_cons (chart 311 seeds40 (by decide) b0311_1 b0311_7 b0311_11 b0311_13 b0311_17 b0311_19 b0311_23 b0311_29).property ?_
  refine full_cons (chart 312 seeds40 (by decide) b0312_1 b0312_7 b0312_11 b0312_13 b0312_17 b0312_19 b0312_23 b0312_29).property ?_
  refine full_cons (chart 313 seeds40 (by decide) b0313_1 b0313_7 b0313_11 b0313_13 b0313_17 b0313_19 b0313_23 b0313_29).property ?_
  refine full_cons (chart 314 seeds40 (by decide) b0314_1 b0314_7 b0314_11 b0314_13 b0314_17 b0314_19 b0314_23 b0314_29).property ?_
  refine full_cons (chart 315 seeds40 (by decide) b0315_1 b0315_7 b0315_11 b0315_13 b0315_17 b0315_19 b0315_23 b0315_29).property ?_
  refine full_cons (chart 316 seeds41 (by decide) b0316_1 b0316_7 b0316_11 b0316_13 b0316_17 b0316_19 b0316_23 b0316_29).property ?_
  refine full_cons (chart 317 seeds41 (by decide) b0317_1 b0317_7 b0317_11 b0317_13 b0317_17 b0317_19 b0317_23 b0317_29).property ?_
  refine full_cons (chart 318 seeds41 (by decide) b0318_1 b0318_7 b0318_11 b0318_13 b0318_17 b0318_19 b0318_23 b0318_29).property ?_
  refine full_cons (chart 319 seeds41 (by decide) b0319_1 b0319_7 b0319_11 b0319_13 b0319_17 b0319_19 b0319_23 b0319_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update07 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 280 0 st) (h : Final (cached c 280 V07 st)) :
    Valid c 320 0 h.out :=
  run_chunk hc hd runs07 (by decide) hv h

end
end G018Wheel
