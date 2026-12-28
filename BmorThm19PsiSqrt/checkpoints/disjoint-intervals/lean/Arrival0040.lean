import Arrival0001
import Arc0040

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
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

theorem go2 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 1 s)
    (z : Across0002 c s) : Valid c 2 z.out :=
  segment hc (take_full (drop_full runs00 1) 1) (by decide) hs z

theorem go3 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 2 s)
    (z : Across0003 c s) : Valid c 3 z.out :=
  segment hc (take_full (drop_full runs00 2) 1) (by decide) hs z

theorem go4 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 3 s)
    (z : Across0004 c s) : Valid c 4 z.out :=
  segment hc (take_full (drop_full runs00 3) 1) (by decide) hs z

theorem go5 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 4 s)
    (z : Across0005 c s) : Valid c 5 z.out :=
  segment hc (take_full (drop_full runs00 4) 1) (by decide) hs z

theorem go10 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 5 s)
    (z : Across0010 c s) : Valid c 10 z.out :=
  segment hc (take_full (drop_full runs00 5) 5) (by decide) hs z

theorem go20 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 10 s)
    (z : Across0020 c s) : Valid c 20 z.out :=
  segment hc (take_full (drop_full runs00 10) 10) (by decide) hs z

theorem go30 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 20 s)
    (z : Across0030 c s) : Valid c 30 z.out :=
  segment hc (take_full (drop_full runs00 20) 10) (by decide) hs z

theorem go40 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 30 s)
    (z : Across0040 c s) : Valid c 40 z.out :=
  segment hc (take_full (drop_full runs00 30) 10) (by decide) hs z

theorem page40q3v1 (hc : Sound c3v1) : Valid c3v1 40 end40q3v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q3v1 hc) end2q3v1) end3q3v1) end4q3v1) end5q3v1) end10q3v1) end20q3v1) end30q3v1) end40q3v1
theorem page40q3v2 (hc : Sound c3v2) : Valid c3v2 40 end40q3v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q3v2 hc) end2q3v2) end3q3v2) end4q3v2) end5q3v2) end10q3v2) end20q3v2) end30q3v2) end40q3v2
theorem page40q4v1 (hc : Sound c4v1) : Valid c4v1 40 end40q4v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q4v1 hc) end2q4v1) end3q4v1) end4q4v1) end5q4v1) end10q4v1) end20q4v1) end30q4v1) end40q4v1
theorem page40q5v1 (hc : Sound c5v1) : Valid c5v1 40 end40q5v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q5v1 hc) end2q5v1) end3q5v1) end4q5v1) end5q5v1) end10q5v1) end20q5v1) end30q5v1) end40q5v1
theorem page40q5v2 (hc : Sound c5v2) : Valid c5v2 40 end40q5v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q5v2 hc) end2q5v2) end3q5v2) end4q5v2) end5q5v2) end10q5v2) end20q5v2) end30q5v2) end40q5v2
theorem page40q5v3 (hc : Sound c5v3) : Valid c5v3 40 end40q5v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q5v3 hc) end2q5v3) end3q5v3) end4q5v3) end5q5v3) end10q5v3) end20q5v3) end30q5v3) end40q5v3
theorem page40q5v4 (hc : Sound c5v4) : Valid c5v4 40 end40q5v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q5v4 hc) end2q5v4) end3q5v4) end4q5v4) end5q5v4) end10q5v4) end20q5v4) end30q5v4) end40q5v4
theorem page40q7v0 (hc : Sound c7v0) : Valid c7v0 40 end40q7v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q7v0 hc) end2q7v0) end3q7v0) end4q7v0) end5q7v0) end10q7v0) end20q7v0) end30q7v0) end40q7v0
theorem page40q8v1 (hc : Sound c8v1) : Valid c8v1 40 end40q8v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q8v1 hc) end2q8v1) end3q8v1) end4q8v1) end5q8v1) end10q8v1) end20q8v1) end30q8v1) end40q8v1
theorem page40q9v1 (hc : Sound c9v1) : Valid c9v1 40 end40q9v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q9v1 hc) end2q9v1) end3q9v1) end4q9v1) end5q9v1) end10q9v1) end20q9v1) end30q9v1) end40q9v1
theorem page40q9v2 (hc : Sound c9v2) : Valid c9v2 40 end40q9v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q9v2 hc) end2q9v2) end3q9v2) end4q9v2) end5q9v2) end10q9v2) end20q9v2) end30q9v2) end40q9v2
theorem page40q11v0 (hc : Sound c11v0) : Valid c11v0 40 end40q11v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q11v0 hc) end2q11v0) end3q11v0) end4q11v0) end5q11v0) end10q11v0) end20q11v0) end30q11v0) end40q11v0
theorem page40q12v1 (hc : Sound c12v1) : Valid c12v1 40 end40q12v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q12v1 hc) end2q12v1) end3q12v1) end4q12v1) end5q12v1) end10q12v1) end20q12v1) end30q12v1) end40q12v1
theorem page40q12v5 (hc : Sound c12v5) : Valid c12v5 40 end40q12v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q12v5 hc) end2q12v5) end3q12v5) end4q12v5) end5q12v5) end10q12v5) end20q12v5) end30q12v5) end40q12v5
theorem page40q13v0 (hc : Sound c13v0) : Valid c13v0 40 end40q13v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q13v0 hc) end2q13v0) end3q13v0) end4q13v0) end5q13v0) end10q13v0) end20q13v0) end30q13v0) end40q13v0
theorem page40q15v1 (hc : Sound c15v1) : Valid c15v1 40 end40q15v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v1 hc) end2q15v1) end3q15v1) end4q15v1) end5q15v1) end10q15v1) end20q15v1) end30q15v1) end40q15v1
theorem page40q15v2 (hc : Sound c15v2) : Valid c15v2 40 end40q15v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v2 hc) end2q15v2) end3q15v2) end4q15v2) end5q15v2) end10q15v2) end20q15v2) end30q15v2) end40q15v2
theorem page40q15v4 (hc : Sound c15v4) : Valid c15v4 40 end40q15v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v4 hc) end2q15v4) end3q15v4) end4q15v4) end5q15v4) end10q15v4) end20q15v4) end30q15v4) end40q15v4
theorem page40q15v7 (hc : Sound c15v7) : Valid c15v7 40 end40q15v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v7 hc) end2q15v7) end3q15v7) end4q15v7) end5q15v7) end10q15v7) end20q15v7) end30q15v7) end40q15v7
theorem page40q15v8 (hc : Sound c15v8) : Valid c15v8 40 end40q15v8.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v8 hc) end2q15v8) end3q15v8) end4q15v8) end5q15v8) end10q15v8) end20q15v8) end30q15v8) end40q15v8
theorem page40q15v11 (hc : Sound c15v11) : Valid c15v11 40 end40q15v11.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v11 hc) end2q15v11) end3q15v11) end4q15v11) end5q15v11) end10q15v11) end20q15v11) end30q15v11) end40q15v11
theorem page40q15v13 (hc : Sound c15v13) : Valid c15v13 40 end40q15v13.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v13 hc) end2q15v13) end3q15v13) end4q15v13) end5q15v13) end10q15v13) end20q15v13) end30q15v13) end40q15v13
theorem page40q15v14 (hc : Sound c15v14) : Valid c15v14 40 end40q15v14.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q15v14 hc) end2q15v14) end3q15v14) end4q15v14) end5q15v14) end10q15v14) end20q15v14) end30q15v14) end40q15v14
theorem page40q16v1 (hc : Sound c16v1) : Valid c16v1 40 end40q16v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q16v1 hc) end2q16v1) end3q16v1) end4q16v1) end5q16v1) end10q16v1) end20q16v1) end30q16v1) end40q16v1
theorem page40q17v0 (hc : Sound c17v0) : Valid c17v0 40 end40q17v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q17v0 hc) end2q17v0) end3q17v0) end4q17v0) end5q17v0) end10q17v0) end20q17v0) end30q17v0) end40q17v0
theorem page40q19v0 (hc : Sound c19v0) : Valid c19v0 40 end40q19v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q19v0 hc) end2q19v0) end3q19v0) end4q19v0) end5q19v0) end10q19v0) end20q19v0) end30q19v0) end40q19v0
theorem page40q20v1 (hc : Sound c20v1) : Valid c20v1 40 end40q20v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q20v1 hc) end2q20v1) end3q20v1) end4q20v1) end5q20v1) end10q20v1) end20q20v1) end30q20v1) end40q20v1
theorem page40q20v3 (hc : Sound c20v3) : Valid c20v3 40 end40q20v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q20v3 hc) end2q20v3) end3q20v3) end4q20v3) end5q20v3) end10q20v3) end20q20v3) end30q20v3) end40q20v3
theorem page40q20v7 (hc : Sound c20v7) : Valid c20v7 40 end40q20v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q20v7 hc) end2q20v7) end3q20v7) end4q20v7) end5q20v7) end10q20v7) end20q20v7) end30q20v7) end40q20v7
theorem page40q20v9 (hc : Sound c20v9) : Valid c20v9 40 end40q20v9.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q20v9 hc) end2q20v9) end3q20v9) end4q20v9) end5q20v9) end10q20v9) end20q20v9) end30q20v9) end40q20v9
theorem page40q21v1 (hc : Sound c21v1) : Valid c21v1 40 end40q21v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q21v1 hc) end2q21v1) end3q21v1) end4q21v1) end5q21v1) end10q21v1) end20q21v1) end30q21v1) end40q21v1
theorem page40q21v2 (hc : Sound c21v2) : Valid c21v2 40 end40q21v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q21v2 hc) end2q21v2) end3q21v2) end4q21v2) end5q21v2) end10q21v2) end20q21v2) end30q21v2) end40q21v2
theorem page40q23v0 (hc : Sound c23v0) : Valid c23v0 40 end40q23v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q23v0 hc) end2q23v0) end3q23v0) end4q23v0) end5q23v0) end10q23v0) end20q23v0) end30q23v0) end40q23v0
theorem page40q24v1 (hc : Sound c24v1) : Valid c24v1 40 end40q24v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q24v1 hc) end2q24v1) end3q24v1) end4q24v1) end5q24v1) end10q24v1) end20q24v1) end30q24v1) end40q24v1
theorem page40q24v5 (hc : Sound c24v5) : Valid c24v5 40 end40q24v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q24v5 hc) end2q24v5) end3q24v5) end4q24v5) end5q24v5) end10q24v5) end20q24v5) end30q24v5) end40q24v5
theorem page40q25v1 (hc : Sound c25v1) : Valid c25v1 40 end40q25v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q25v1 hc) end2q25v1) end3q25v1) end4q25v1) end5q25v1) end10q25v1) end20q25v1) end30q25v1) end40q25v1
theorem page40q25v2 (hc : Sound c25v2) : Valid c25v2 40 end40q25v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q25v2 hc) end2q25v2) end3q25v2) end4q25v2) end5q25v2) end10q25v2) end20q25v2) end30q25v2) end40q25v2
theorem page40q25v3 (hc : Sound c25v3) : Valid c25v3 40 end40q25v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q25v3 hc) end2q25v3) end3q25v3) end4q25v3) end5q25v3) end10q25v3) end20q25v3) end30q25v3) end40q25v3
theorem page40q25v4 (hc : Sound c25v4) : Valid c25v4 40 end40q25v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q25v4 hc) end2q25v4) end3q25v4) end4q25v4) end5q25v4) end10q25v4) end20q25v4) end30q25v4) end40q25v4
theorem page40q27v1 (hc : Sound c27v1) : Valid c27v1 40 end40q27v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q27v1 hc) end2q27v1) end3q27v1) end4q27v1) end5q27v1) end10q27v1) end20q27v1) end30q27v1) end40q27v1
theorem page40q27v2 (hc : Sound c27v2) : Valid c27v2 40 end40q27v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q27v2 hc) end2q27v2) end3q27v2) end4q27v2) end5q27v2) end10q27v2) end20q27v2) end30q27v2) end40q27v2
theorem page40q28v1 (hc : Sound c28v1) : Valid c28v1 40 end40q28v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q28v1 hc) end2q28v1) end3q28v1) end4q28v1) end5q28v1) end10q28v1) end20q28v1) end30q28v1) end40q28v1
theorem page40q29v0 (hc : Sound c29v0) : Valid c29v0 40 end40q29v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q29v0 hc) end2q29v0) end3q29v0) end4q29v0) end5q29v0) end10q29v0) end20q29v0) end30q29v0) end40q29v0
theorem page40q31v0 (hc : Sound c31v0) : Valid c31v0 40 end40q31v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q31v0 hc) end2q31v0) end3q31v0) end4q31v0) end5q31v0) end10q31v0) end20q31v0) end30q31v0) end40q31v0
theorem page40q32v1 (hc : Sound c32v1) : Valid c32v1 40 end40q32v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q32v1 hc) end2q32v1) end3q32v1) end4q32v1) end5q32v1) end10q32v1) end20q32v1) end30q32v1) end40q32v1
theorem page40q33v1 (hc : Sound c33v1) : Valid c33v1 40 end40q33v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q33v1 hc) end2q33v1) end3q33v1) end4q33v1) end5q33v1) end10q33v1) end20q33v1) end30q33v1) end40q33v1
theorem page40q33v2 (hc : Sound c33v2) : Valid c33v2 40 end40q33v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q33v2 hc) end2q33v2) end3q33v2) end4q33v2) end5q33v2) end10q33v2) end20q33v2) end30q33v2) end40q33v2
theorem page40q35v1 (hc : Sound c35v1) : Valid c35v1 40 end40q35v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q35v1 hc) end2q35v1) end3q35v1) end4q35v1) end5q35v1) end10q35v1) end20q35v1) end30q35v1) end40q35v1
theorem page40q35v2 (hc : Sound c35v2) : Valid c35v2 40 end40q35v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q35v2 hc) end2q35v2) end3q35v2) end4q35v2) end5q35v2) end10q35v2) end20q35v2) end30q35v2) end40q35v2
theorem page40q35v3 (hc : Sound c35v3) : Valid c35v3 40 end40q35v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q35v3 hc) end2q35v3) end3q35v3) end4q35v3) end5q35v3) end10q35v3) end20q35v3) end30q35v3) end40q35v3
theorem page40q35v4 (hc : Sound c35v4) : Valid c35v4 40 end40q35v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q35v4 hc) end2q35v4) end3q35v4) end4q35v4) end5q35v4) end10q35v4) end20q35v4) end30q35v4) end40q35v4
theorem page40q36v1 (hc : Sound c36v1) : Valid c36v1 40 end40q36v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q36v1 hc) end2q36v1) end3q36v1) end4q36v1) end5q36v1) end10q36v1) end20q36v1) end30q36v1) end40q36v1
theorem page40q36v5 (hc : Sound c36v5) : Valid c36v5 40 end40q36v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q36v5 hc) end2q36v5) end3q36v5) end4q36v5) end5q36v5) end10q36v5) end20q36v5) end30q36v5) end40q36v5
theorem page40q37v0 (hc : Sound c37v0) : Valid c37v0 40 end40q37v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q37v0 hc) end2q37v0) end3q37v0) end4q37v0) end5q37v0) end10q37v0) end20q37v0) end30q37v0) end40q37v0
theorem page40q39v1 (hc : Sound c39v1) : Valid c39v1 40 end40q39v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q39v1 hc) end2q39v1) end3q39v1) end4q39v1) end5q39v1) end10q39v1) end20q39v1) end30q39v1) end40q39v1
theorem page40q39v2 (hc : Sound c39v2) : Valid c39v2 40 end40q39v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q39v2 hc) end2q39v2) end3q39v2) end4q39v2) end5q39v2) end10q39v2) end20q39v2) end30q39v2) end40q39v2
theorem page40q40v1 (hc : Sound c40v1) : Valid c40v1 40 end40q40v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q40v1 hc) end2q40v1) end3q40v1) end4q40v1) end5q40v1) end10q40v1) end20q40v1) end30q40v1) end40q40v1
theorem page40q40v3 (hc : Sound c40v3) : Valid c40v3 40 end40q40v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q40v3 hc) end2q40v3) end3q40v3) end4q40v3) end5q40v3) end10q40v3) end20q40v3) end30q40v3) end40q40v3
theorem page40q40v7 (hc : Sound c40v7) : Valid c40v7 40 end40q40v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q40v7 hc) end2q40v7) end3q40v7) end4q40v7) end5q40v7) end10q40v7) end20q40v7) end30q40v7) end40q40v7
theorem page40q40v9 (hc : Sound c40v9) : Valid c40v9 40 end40q40v9.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q40v9 hc) end2q40v9) end3q40v9) end4q40v9) end5q40v9) end10q40v9) end20q40v9) end30q40v9) end40q40v9
theorem page40q41v0 (hc : Sound c41v0) : Valid c41v0 40 end40q41v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q41v0 hc) end2q41v0) end3q41v0) end4q41v0) end5q41v0) end10q41v0) end20q41v0) end30q41v0) end40q41v0
theorem page40q43v0 (hc : Sound c43v0) : Valid c43v0 40 end40q43v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q43v0 hc) end2q43v0) end3q43v0) end4q43v0) end5q43v0) end10q43v0) end20q43v0) end30q43v0) end40q43v0
theorem page40q44v1 (hc : Sound c44v1) : Valid c44v1 40 end40q44v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q44v1 hc) end2q44v1) end3q44v1) end4q44v1) end5q44v1) end10q44v1) end20q44v1) end30q44v1) end40q44v1
theorem page40q45v1 (hc : Sound c45v1) : Valid c45v1 40 end40q45v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v1 hc) end2q45v1) end3q45v1) end4q45v1) end5q45v1) end10q45v1) end20q45v1) end30q45v1) end40q45v1
theorem page40q45v2 (hc : Sound c45v2) : Valid c45v2 40 end40q45v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v2 hc) end2q45v2) end3q45v2) end4q45v2) end5q45v2) end10q45v2) end20q45v2) end30q45v2) end40q45v2
theorem page40q45v4 (hc : Sound c45v4) : Valid c45v4 40 end40q45v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v4 hc) end2q45v4) end3q45v4) end4q45v4) end5q45v4) end10q45v4) end20q45v4) end30q45v4) end40q45v4
theorem page40q45v7 (hc : Sound c45v7) : Valid c45v7 40 end40q45v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v7 hc) end2q45v7) end3q45v7) end4q45v7) end5q45v7) end10q45v7) end20q45v7) end30q45v7) end40q45v7
theorem page40q45v8 (hc : Sound c45v8) : Valid c45v8 40 end40q45v8.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v8 hc) end2q45v8) end3q45v8) end4q45v8) end5q45v8) end10q45v8) end20q45v8) end30q45v8) end40q45v8
theorem page40q45v11 (hc : Sound c45v11) : Valid c45v11 40 end40q45v11.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v11 hc) end2q45v11) end3q45v11) end4q45v11) end5q45v11) end10q45v11) end20q45v11) end30q45v11) end40q45v11
theorem page40q45v13 (hc : Sound c45v13) : Valid c45v13 40 end40q45v13.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v13 hc) end2q45v13) end3q45v13) end4q45v13) end5q45v13) end10q45v13) end20q45v13) end30q45v13) end40q45v13
theorem page40q45v14 (hc : Sound c45v14) : Valid c45v14 40 end40q45v14.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q45v14 hc) end2q45v14) end3q45v14) end4q45v14) end5q45v14) end10q45v14) end20q45v14) end30q45v14) end40q45v14
theorem page40q47v0 (hc : Sound c47v0) : Valid c47v0 40 end40q47v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q47v0 hc) end2q47v0) end3q47v0) end4q47v0) end5q47v0) end10q47v0) end20q47v0) end30q47v0) end40q47v0
theorem page40q48v1 (hc : Sound c48v1) : Valid c48v1 40 end40q48v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q48v1 hc) end2q48v1) end3q48v1) end4q48v1) end5q48v1) end10q48v1) end20q48v1) end30q48v1) end40q48v1
theorem page40q48v5 (hc : Sound c48v5) : Valid c48v5 40 end40q48v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q48v5 hc) end2q48v5) end3q48v5) end4q48v5) end5q48v5) end10q48v5) end20q48v5) end30q48v5) end40q48v5
theorem page40q49v0 (hc : Sound c49v0) : Valid c49v0 40 end40q49v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q49v0 hc) end2q49v0) end3q49v0) end4q49v0) end5q49v0) end10q49v0) end20q49v0) end30q49v0) end40q49v0
theorem page40q51v1 (hc : Sound c51v1) : Valid c51v1 40 end40q51v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q51v1 hc) end2q51v1) end3q51v1) end4q51v1) end5q51v1) end10q51v1) end20q51v1) end30q51v1) end40q51v1
theorem page40q51v2 (hc : Sound c51v2) : Valid c51v2 40 end40q51v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q51v2 hc) end2q51v2) end3q51v2) end4q51v2) end5q51v2) end10q51v2) end20q51v2) end30q51v2) end40q51v2
theorem page40q52v1 (hc : Sound c52v1) : Valid c52v1 40 end40q52v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q52v1 hc) end2q52v1) end3q52v1) end4q52v1) end5q52v1) end10q52v1) end20q52v1) end30q52v1) end40q52v1
theorem page40q53v0 (hc : Sound c53v0) : Valid c53v0 40 end40q53v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q53v0 hc) end2q53v0) end3q53v0) end4q53v0) end5q53v0) end10q53v0) end20q53v0) end30q53v0) end40q53v0
theorem page40q55v1 (hc : Sound c55v1) : Valid c55v1 40 end40q55v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q55v1 hc) end2q55v1) end3q55v1) end4q55v1) end5q55v1) end10q55v1) end20q55v1) end30q55v1) end40q55v1
theorem page40q55v2 (hc : Sound c55v2) : Valid c55v2 40 end40q55v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q55v2 hc) end2q55v2) end3q55v2) end4q55v2) end5q55v2) end10q55v2) end20q55v2) end30q55v2) end40q55v2
theorem page40q55v3 (hc : Sound c55v3) : Valid c55v3 40 end40q55v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q55v3 hc) end2q55v3) end3q55v3) end4q55v3) end5q55v3) end10q55v3) end20q55v3) end30q55v3) end40q55v3
theorem page40q55v4 (hc : Sound c55v4) : Valid c55v4 40 end40q55v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q55v4 hc) end2q55v4) end3q55v4) end4q55v4) end5q55v4) end10q55v4) end20q55v4) end30q55v4) end40q55v4
theorem page40q56v1 (hc : Sound c56v1) : Valid c56v1 40 end40q56v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q56v1 hc) end2q56v1) end3q56v1) end4q56v1) end5q56v1) end10q56v1) end20q56v1) end30q56v1) end40q56v1
theorem page40q57v1 (hc : Sound c57v1) : Valid c57v1 40 end40q57v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q57v1 hc) end2q57v1) end3q57v1) end4q57v1) end5q57v1) end10q57v1) end20q57v1) end30q57v1) end40q57v1
theorem page40q57v2 (hc : Sound c57v2) : Valid c57v2 40 end40q57v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q57v2 hc) end2q57v2) end3q57v2) end4q57v2) end5q57v2) end10q57v2) end20q57v2) end30q57v2) end40q57v2
theorem page40q59v0 (hc : Sound c59v0) : Valid c59v0 40 end40q59v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q59v0 hc) end2q59v0) end3q59v0) end4q59v0) end5q59v0) end10q59v0) end20q59v0) end30q59v0) end40q59v0
theorem page40q60v1 (hc : Sound c60v1) : Valid c60v1 40 end40q60v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v1 hc) end2q60v1) end3q60v1) end4q60v1) end5q60v1) end10q60v1) end20q60v1) end30q60v1) end40q60v1
theorem page40q60v7 (hc : Sound c60v7) : Valid c60v7 40 end40q60v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v7 hc) end2q60v7) end3q60v7) end4q60v7) end5q60v7) end10q60v7) end20q60v7) end30q60v7) end40q60v7
theorem page40q60v11 (hc : Sound c60v11) : Valid c60v11 40 end40q60v11.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v11 hc) end2q60v11) end3q60v11) end4q60v11) end5q60v11) end10q60v11) end20q60v11) end30q60v11) end40q60v11
theorem page40q60v13 (hc : Sound c60v13) : Valid c60v13 40 end40q60v13.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v13 hc) end2q60v13) end3q60v13) end4q60v13) end5q60v13) end10q60v13) end20q60v13) end30q60v13) end40q60v13
theorem page40q60v17 (hc : Sound c60v17) : Valid c60v17 40 end40q60v17.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v17 hc) end2q60v17) end3q60v17) end4q60v17) end5q60v17) end10q60v17) end20q60v17) end30q60v17) end40q60v17
theorem page40q60v19 (hc : Sound c60v19) : Valid c60v19 40 end40q60v19.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v19 hc) end2q60v19) end3q60v19) end4q60v19) end5q60v19) end10q60v19) end20q60v19) end30q60v19) end40q60v19
theorem page40q60v23 (hc : Sound c60v23) : Valid c60v23 40 end40q60v23.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v23 hc) end2q60v23) end3q60v23) end4q60v23) end5q60v23) end10q60v23) end20q60v23) end30q60v23) end40q60v23
theorem page40q60v29 (hc : Sound c60v29) : Valid c60v29 40 end40q60v29.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q60v29 hc) end2q60v29) end3q60v29) end4q60v29) end5q60v29) end10q60v29) end20q60v29) end30q60v29) end40q60v29
theorem page40q61v0 (hc : Sound c61v0) : Valid c61v0 40 end40q61v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q61v0 hc) end2q61v0) end3q61v0) end4q61v0) end5q61v0) end10q61v0) end20q61v0) end30q61v0) end40q61v0
theorem page40q63v1 (hc : Sound c63v1) : Valid c63v1 40 end40q63v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q63v1 hc) end2q63v1) end3q63v1) end4q63v1) end5q63v1) end10q63v1) end20q63v1) end30q63v1) end40q63v1
theorem page40q63v2 (hc : Sound c63v2) : Valid c63v2 40 end40q63v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q63v2 hc) end2q63v2) end3q63v2) end4q63v2) end5q63v2) end10q63v2) end20q63v2) end30q63v2) end40q63v2
theorem page40q64v1 (hc : Sound c64v1) : Valid c64v1 40 end40q64v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q64v1 hc) end2q64v1) end3q64v1) end4q64v1) end5q64v1) end10q64v1) end20q64v1) end30q64v1) end40q64v1
theorem page40q65v1 (hc : Sound c65v1) : Valid c65v1 40 end40q65v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q65v1 hc) end2q65v1) end3q65v1) end4q65v1) end5q65v1) end10q65v1) end20q65v1) end30q65v1) end40q65v1
theorem page40q65v2 (hc : Sound c65v2) : Valid c65v2 40 end40q65v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q65v2 hc) end2q65v2) end3q65v2) end4q65v2) end5q65v2) end10q65v2) end20q65v2) end30q65v2) end40q65v2
theorem page40q65v3 (hc : Sound c65v3) : Valid c65v3 40 end40q65v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q65v3 hc) end2q65v3) end3q65v3) end4q65v3) end5q65v3) end10q65v3) end20q65v3) end30q65v3) end40q65v3
theorem page40q65v4 (hc : Sound c65v4) : Valid c65v4 40 end40q65v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q65v4 hc) end2q65v4) end3q65v4) end4q65v4) end5q65v4) end10q65v4) end20q65v4) end30q65v4) end40q65v4
theorem page40q67v0 (hc : Sound c67v0) : Valid c67v0 40 end40q67v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q67v0 hc) end2q67v0) end3q67v0) end4q67v0) end5q67v0) end10q67v0) end20q67v0) end30q67v0) end40q67v0
theorem page40q68v1 (hc : Sound c68v1) : Valid c68v1 40 end40q68v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q68v1 hc) end2q68v1) end3q68v1) end4q68v1) end5q68v1) end10q68v1) end20q68v1) end30q68v1) end40q68v1
theorem page40q69v1 (hc : Sound c69v1) : Valid c69v1 40 end40q69v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q69v1 hc) end2q69v1) end3q69v1) end4q69v1) end5q69v1) end10q69v1) end20q69v1) end30q69v1) end40q69v1
theorem page40q69v2 (hc : Sound c69v2) : Valid c69v2 40 end40q69v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q69v2 hc) end2q69v2) end3q69v2) end4q69v2) end5q69v2) end10q69v2) end20q69v2) end30q69v2) end40q69v2
theorem page40q71v0 (hc : Sound c71v0) : Valid c71v0 40 end40q71v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q71v0 hc) end2q71v0) end3q71v0) end4q71v0) end5q71v0) end10q71v0) end20q71v0) end30q71v0) end40q71v0
theorem page40q72v1 (hc : Sound c72v1) : Valid c72v1 40 end40q72v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q72v1 hc) end2q72v1) end3q72v1) end4q72v1) end5q72v1) end10q72v1) end20q72v1) end30q72v1) end40q72v1
theorem page40q72v5 (hc : Sound c72v5) : Valid c72v5 40 end40q72v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q72v5 hc) end2q72v5) end3q72v5) end4q72v5) end5q72v5) end10q72v5) end20q72v5) end30q72v5) end40q72v5
theorem page40q73v0 (hc : Sound c73v0) : Valid c73v0 40 end40q73v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q73v0 hc) end2q73v0) end3q73v0) end4q73v0) end5q73v0) end10q73v0) end20q73v0) end30q73v0) end40q73v0
theorem page40q75v1 (hc : Sound c75v1) : Valid c75v1 40 end40q75v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v1 hc) end2q75v1) end3q75v1) end4q75v1) end5q75v1) end10q75v1) end20q75v1) end30q75v1) end40q75v1
theorem page40q75v2 (hc : Sound c75v2) : Valid c75v2 40 end40q75v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v2 hc) end2q75v2) end3q75v2) end4q75v2) end5q75v2) end10q75v2) end20q75v2) end30q75v2) end40q75v2
theorem page40q75v4 (hc : Sound c75v4) : Valid c75v4 40 end40q75v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v4 hc) end2q75v4) end3q75v4) end4q75v4) end5q75v4) end10q75v4) end20q75v4) end30q75v4) end40q75v4
theorem page40q75v7 (hc : Sound c75v7) : Valid c75v7 40 end40q75v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v7 hc) end2q75v7) end3q75v7) end4q75v7) end5q75v7) end10q75v7) end20q75v7) end30q75v7) end40q75v7
theorem page40q75v8 (hc : Sound c75v8) : Valid c75v8 40 end40q75v8.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v8 hc) end2q75v8) end3q75v8) end4q75v8) end5q75v8) end10q75v8) end20q75v8) end30q75v8) end40q75v8
theorem page40q75v11 (hc : Sound c75v11) : Valid c75v11 40 end40q75v11.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v11 hc) end2q75v11) end3q75v11) end4q75v11) end5q75v11) end10q75v11) end20q75v11) end30q75v11) end40q75v11
theorem page40q75v13 (hc : Sound c75v13) : Valid c75v13 40 end40q75v13.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v13 hc) end2q75v13) end3q75v13) end4q75v13) end5q75v13) end10q75v13) end20q75v13) end30q75v13) end40q75v13
theorem page40q75v14 (hc : Sound c75v14) : Valid c75v14 40 end40q75v14.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q75v14 hc) end2q75v14) end3q75v14) end4q75v14) end5q75v14) end10q75v14) end20q75v14) end30q75v14) end40q75v14
theorem page40q76v1 (hc : Sound c76v1) : Valid c76v1 40 end40q76v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q76v1 hc) end2q76v1) end3q76v1) end4q76v1) end5q76v1) end10q76v1) end20q76v1) end30q76v1) end40q76v1
theorem page40q77v0 (hc : Sound c77v0) : Valid c77v0 40 end40q77v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q77v0 hc) end2q77v0) end3q77v0) end4q77v0) end5q77v0) end10q77v0) end20q77v0) end30q77v0) end40q77v0
theorem page40q79v0 (hc : Sound c79v0) : Valid c79v0 40 end40q79v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q79v0 hc) end2q79v0) end3q79v0) end4q79v0) end5q79v0) end10q79v0) end20q79v0) end30q79v0) end40q79v0
theorem page40q80v1 (hc : Sound c80v1) : Valid c80v1 40 end40q80v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q80v1 hc) end2q80v1) end3q80v1) end4q80v1) end5q80v1) end10q80v1) end20q80v1) end30q80v1) end40q80v1
theorem page40q80v3 (hc : Sound c80v3) : Valid c80v3 40 end40q80v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q80v3 hc) end2q80v3) end3q80v3) end4q80v3) end5q80v3) end10q80v3) end20q80v3) end30q80v3) end40q80v3
theorem page40q80v7 (hc : Sound c80v7) : Valid c80v7 40 end40q80v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q80v7 hc) end2q80v7) end3q80v7) end4q80v7) end5q80v7) end10q80v7) end20q80v7) end30q80v7) end40q80v7
theorem page40q80v9 (hc : Sound c80v9) : Valid c80v9 40 end40q80v9.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q80v9 hc) end2q80v9) end3q80v9) end4q80v9) end5q80v9) end10q80v9) end20q80v9) end30q80v9) end40q80v9
theorem page40q81v1 (hc : Sound c81v1) : Valid c81v1 40 end40q81v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q81v1 hc) end2q81v1) end3q81v1) end4q81v1) end5q81v1) end10q81v1) end20q81v1) end30q81v1) end40q81v1
theorem page40q81v2 (hc : Sound c81v2) : Valid c81v2 40 end40q81v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q81v2 hc) end2q81v2) end3q81v2) end4q81v2) end5q81v2) end10q81v2) end20q81v2) end30q81v2) end40q81v2
theorem page40q83v0 (hc : Sound c83v0) : Valid c83v0 40 end40q83v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q83v0 hc) end2q83v0) end3q83v0) end4q83v0) end5q83v0) end10q83v0) end20q83v0) end30q83v0) end40q83v0
theorem page40q84v1 (hc : Sound c84v1) : Valid c84v1 40 end40q84v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q84v1 hc) end2q84v1) end3q84v1) end4q84v1) end5q84v1) end10q84v1) end20q84v1) end30q84v1) end40q84v1
theorem page40q84v5 (hc : Sound c84v5) : Valid c84v5 40 end40q84v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q84v5 hc) end2q84v5) end3q84v5) end4q84v5) end5q84v5) end10q84v5) end20q84v5) end30q84v5) end40q84v5
theorem page40q85v1 (hc : Sound c85v1) : Valid c85v1 40 end40q85v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q85v1 hc) end2q85v1) end3q85v1) end4q85v1) end5q85v1) end10q85v1) end20q85v1) end30q85v1) end40q85v1
theorem page40q85v2 (hc : Sound c85v2) : Valid c85v2 40 end40q85v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q85v2 hc) end2q85v2) end3q85v2) end4q85v2) end5q85v2) end10q85v2) end20q85v2) end30q85v2) end40q85v2
theorem page40q85v3 (hc : Sound c85v3) : Valid c85v3 40 end40q85v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q85v3 hc) end2q85v3) end3q85v3) end4q85v3) end5q85v3) end10q85v3) end20q85v3) end30q85v3) end40q85v3
theorem page40q85v4 (hc : Sound c85v4) : Valid c85v4 40 end40q85v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q85v4 hc) end2q85v4) end3q85v4) end4q85v4) end5q85v4) end10q85v4) end20q85v4) end30q85v4) end40q85v4
theorem page40q87v1 (hc : Sound c87v1) : Valid c87v1 40 end40q87v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q87v1 hc) end2q87v1) end3q87v1) end4q87v1) end5q87v1) end10q87v1) end20q87v1) end30q87v1) end40q87v1
theorem page40q87v2 (hc : Sound c87v2) : Valid c87v2 40 end40q87v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q87v2 hc) end2q87v2) end3q87v2) end4q87v2) end5q87v2) end10q87v2) end20q87v2) end30q87v2) end40q87v2
theorem page40q88v1 (hc : Sound c88v1) : Valid c88v1 40 end40q88v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q88v1 hc) end2q88v1) end3q88v1) end4q88v1) end5q88v1) end10q88v1) end20q88v1) end30q88v1) end40q88v1
theorem page40q89v0 (hc : Sound c89v0) : Valid c89v0 40 end40q89v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q89v0 hc) end2q89v0) end3q89v0) end4q89v0) end5q89v0) end10q89v0) end20q89v0) end30q89v0) end40q89v0
theorem page40q91v0 (hc : Sound c91v0) : Valid c91v0 40 end40q91v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q91v0 hc) end2q91v0) end3q91v0) end4q91v0) end5q91v0) end10q91v0) end20q91v0) end30q91v0) end40q91v0
theorem page40q92v1 (hc : Sound c92v1) : Valid c92v1 40 end40q92v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q92v1 hc) end2q92v1) end3q92v1) end4q92v1) end5q92v1) end10q92v1) end20q92v1) end30q92v1) end40q92v1
theorem page40q93v1 (hc : Sound c93v1) : Valid c93v1 40 end40q93v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q93v1 hc) end2q93v1) end3q93v1) end4q93v1) end5q93v1) end10q93v1) end20q93v1) end30q93v1) end40q93v1
theorem page40q93v2 (hc : Sound c93v2) : Valid c93v2 40 end40q93v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q93v2 hc) end2q93v2) end3q93v2) end4q93v2) end5q93v2) end10q93v2) end20q93v2) end30q93v2) end40q93v2
theorem page40q95v1 (hc : Sound c95v1) : Valid c95v1 40 end40q95v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q95v1 hc) end2q95v1) end3q95v1) end4q95v1) end5q95v1) end10q95v1) end20q95v1) end30q95v1) end40q95v1
theorem page40q95v2 (hc : Sound c95v2) : Valid c95v2 40 end40q95v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q95v2 hc) end2q95v2) end3q95v2) end4q95v2) end5q95v2) end10q95v2) end20q95v2) end30q95v2) end40q95v2
theorem page40q95v3 (hc : Sound c95v3) : Valid c95v3 40 end40q95v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q95v3 hc) end2q95v3) end3q95v3) end4q95v3) end5q95v3) end10q95v3) end20q95v3) end30q95v3) end40q95v3
theorem page40q95v4 (hc : Sound c95v4) : Valid c95v4 40 end40q95v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q95v4 hc) end2q95v4) end3q95v4) end4q95v4) end5q95v4) end10q95v4) end20q95v4) end30q95v4) end40q95v4
theorem page40q96v1 (hc : Sound c96v1) : Valid c96v1 40 end40q96v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q96v1 hc) end2q96v1) end3q96v1) end4q96v1) end5q96v1) end10q96v1) end20q96v1) end30q96v1) end40q96v1
theorem page40q96v5 (hc : Sound c96v5) : Valid c96v5 40 end40q96v5.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q96v5 hc) end2q96v5) end3q96v5) end4q96v5) end5q96v5) end10q96v5) end20q96v5) end30q96v5) end40q96v5
theorem page40q97v0 (hc : Sound c97v0) : Valid c97v0 40 end40q97v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q97v0 hc) end2q97v0) end3q97v0) end4q97v0) end5q97v0) end10q97v0) end20q97v0) end30q97v0) end40q97v0
theorem page40q99v1 (hc : Sound c99v1) : Valid c99v1 40 end40q99v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q99v1 hc) end2q99v1) end3q99v1) end4q99v1) end5q99v1) end10q99v1) end20q99v1) end30q99v1) end40q99v1
theorem page40q99v2 (hc : Sound c99v2) : Valid c99v2 40 end40q99v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q99v2 hc) end2q99v2) end3q99v2) end4q99v2) end5q99v2) end10q99v2) end20q99v2) end30q99v2) end40q99v2
theorem page40q100v1 (hc : Sound c100v1) : Valid c100v1 40 end40q100v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q100v1 hc) end2q100v1) end3q100v1) end4q100v1) end5q100v1) end10q100v1) end20q100v1) end30q100v1) end40q100v1
theorem page40q100v3 (hc : Sound c100v3) : Valid c100v3 40 end40q100v3.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q100v3 hc) end2q100v3) end3q100v3) end4q100v3) end5q100v3) end10q100v3) end20q100v3) end30q100v3) end40q100v3
theorem page40q100v7 (hc : Sound c100v7) : Valid c100v7 40 end40q100v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q100v7 hc) end2q100v7) end3q100v7) end4q100v7) end5q100v7) end10q100v7) end20q100v7) end30q100v7) end40q100v7
theorem page40q100v9 (hc : Sound c100v9) : Valid c100v9 40 end40q100v9.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q100v9 hc) end2q100v9) end3q100v9) end4q100v9) end5q100v9) end10q100v9) end20q100v9) end30q100v9) end40q100v9
theorem page40q101v0 (hc : Sound c101v0) : Valid c101v0 40 end40q101v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q101v0 hc) end2q101v0) end3q101v0) end4q101v0) end5q101v0) end10q101v0) end20q101v0) end30q101v0) end40q101v0
theorem page40q103v0 (hc : Sound c103v0) : Valid c103v0 40 end40q103v0.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q103v0 hc) end2q103v0) end3q103v0) end4q103v0) end5q103v0) end10q103v0) end20q103v0) end30q103v0) end40q103v0
theorem page40q104v1 (hc : Sound c104v1) : Valid c104v1 40 end40q104v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q104v1 hc) end2q104v1) end3q104v1) end4q104v1) end5q104v1) end10q104v1) end20q104v1) end30q104v1) end40q104v1
theorem page40q105v1 (hc : Sound c105v1) : Valid c105v1 40 end40q105v1.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v1 hc) end2q105v1) end3q105v1) end4q105v1) end5q105v1) end10q105v1) end20q105v1) end30q105v1) end40q105v1
theorem page40q105v2 (hc : Sound c105v2) : Valid c105v2 40 end40q105v2.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v2 hc) end2q105v2) end3q105v2) end4q105v2) end5q105v2) end10q105v2) end20q105v2) end30q105v2) end40q105v2
theorem page40q105v4 (hc : Sound c105v4) : Valid c105v4 40 end40q105v4.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v4 hc) end2q105v4) end3q105v4) end4q105v4) end5q105v4) end10q105v4) end20q105v4) end30q105v4) end40q105v4
theorem page40q105v7 (hc : Sound c105v7) : Valid c105v7 40 end40q105v7.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v7 hc) end2q105v7) end3q105v7) end4q105v7) end5q105v7) end10q105v7) end20q105v7) end30q105v7) end40q105v7
theorem page40q105v8 (hc : Sound c105v8) : Valid c105v8 40 end40q105v8.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v8 hc) end2q105v8) end3q105v8) end4q105v8) end5q105v8) end10q105v8) end20q105v8) end30q105v8) end40q105v8
theorem page40q105v11 (hc : Sound c105v11) : Valid c105v11 40 end40q105v11.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v11 hc) end2q105v11) end3q105v11) end4q105v11) end5q105v11) end10q105v11) end20q105v11) end30q105v11) end40q105v11
theorem page40q105v13 (hc : Sound c105v13) : Valid c105v13 40 end40q105v13.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v13 hc) end2q105v13) end3q105v13) end4q105v13) end5q105v13) end10q105v13) end20q105v13) end30q105v13) end40q105v13
theorem page40q105v14 (hc : Sound c105v14) : Valid c105v14 40 end40q105v14.out :=
  go40 hc (go30 hc (go20 hc (go10 hc (go5 hc (go4 hc (go3 hc (go2 hc (page1q105v14 hc) end2q105v14) end3q105v14) end4q105v14) end5q105v14) end10q105v14) end20q105v14) end30q105v14) end40q105v14

end
end G018Weave
