import Bounds
import DayOne

namespace G018Weave
open G018Wheel
noncomputable section

theorem cover_head : Bands 0 (V00.headD []) :=
  (chart 0 seeds4 (by decide) b0000_1 b0000_7 b0000_11 b0000_13 b0000_17 b0000_19 b0000_23 b0000_29).property

set_option maxHeartbeats 4000000 in
theorem page1q3v1 (hc : Sound c3v1) : Valid c3v1 1 start3v1n16384.out := by
  have t0 := start c3v1
  have t1 := start_piece hc cover_head t0 start3v1n2048
  have t2 := start_piece hc cover_head t1 start3v1n4096
  have t3 := start_piece hc cover_head t2 start3v1n6144
  have t4 := start_piece hc cover_head t3 start3v1n8192
  have t5 := start_piece hc cover_head t4 start3v1n10240
  have t6 := start_piece hc cover_head t5 start3v1n12288
  have t7 := start_piece hc cover_head t6 start3v1n14336
  have t8 := start_piece hc cover_head t7 start3v1n16384
  exact start_end t8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q3v2 (hc : Sound c3v2) : Valid c3v2 1 start3v2n16384.out := by
  have t0 := start c3v2
  have t1 := start_piece hc cover_head t0 start3v2n2048
  have t2 := start_piece hc cover_head t1 start3v2n4096
  have t3 := start_piece hc cover_head t2 start3v2n6144
  have t4 := start_piece hc cover_head t3 start3v2n8192
  have t5 := start_piece hc cover_head t4 start3v2n10240
  have t6 := start_piece hc cover_head t5 start3v2n12288
  have t7 := start_piece hc cover_head t6 start3v2n14336
  have t8 := start_piece hc cover_head t7 start3v2n16384
  exact start_end t8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q4v1 (hc : Sound c4v1) : Valid c4v1 1 start4v1n14564.out := by
  have t0 := start c4v1
  have t1 := start_piece hc cover_head t0 start4v1n2048
  have t2 := start_piece hc cover_head t1 start4v1n4096
  have t3 := start_piece hc cover_head t2 start4v1n6144
  have t4 := start_piece hc cover_head t3 start4v1n8192
  have t5 := start_piece hc cover_head t4 start4v1n10240
  have t6 := start_piece hc cover_head t5 start4v1n12288
  have t7 := start_piece hc cover_head t6 start4v1n14336
  have t8 := start_piece hc cover_head t7 start4v1n14564
  exact start_end t8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q5v1 (hc : Sound c5v1) : Valid c5v1 1 start5v1n8192.out := by
  have t0 := start c5v1
  have t1 := start_piece hc cover_head t0 start5v1n2048
  have t2 := start_piece hc cover_head t1 start5v1n4096
  have t3 := start_piece hc cover_head t2 start5v1n6144
  have t4 := start_piece hc cover_head t3 start5v1n8192
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q5v2 (hc : Sound c5v2) : Valid c5v2 1 start5v2n8192.out := by
  have t0 := start c5v2
  have t1 := start_piece hc cover_head t0 start5v2n2048
  have t2 := start_piece hc cover_head t1 start5v2n4096
  have t3 := start_piece hc cover_head t2 start5v2n6144
  have t4 := start_piece hc cover_head t3 start5v2n8192
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q5v3 (hc : Sound c5v3) : Valid c5v3 1 start5v3n8192.out := by
  have t0 := start c5v3
  have t1 := start_piece hc cover_head t0 start5v3n2048
  have t2 := start_piece hc cover_head t1 start5v3n4096
  have t3 := start_piece hc cover_head t2 start5v3n6144
  have t4 := start_piece hc cover_head t3 start5v3n8192
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q5v4 (hc : Sound c5v4) : Valid c5v4 1 start5v4n8192.out := by
  have t0 := start c5v4
  have t1 := start_piece hc cover_head t0 start5v4n2048
  have t2 := start_piece hc cover_head t1 start5v4n4096
  have t3 := start_piece hc cover_head t2 start5v4n6144
  have t4 := start_piece hc cover_head t3 start5v4n8192
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q7v0 (hc : Sound c7v0) : Valid c7v0 1 start7v0n4682.out := by
  have t0 := start c7v0
  have t1 := start_piece hc cover_head t0 start7v0n2048
  have t2 := start_piece hc cover_head t1 start7v0n4096
  have t3 := start_piece hc cover_head t2 start7v0n4682
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q8v1 (hc : Sound c8v1) : Valid c8v1 1 start8v1n7282.out := by
  have t0 := start c8v1
  have t1 := start_piece hc cover_head t0 start8v1n2048
  have t2 := start_piece hc cover_head t1 start8v1n4096
  have t3 := start_piece hc cover_head t2 start8v1n6144
  have t4 := start_piece hc cover_head t3 start8v1n7282
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q9v1 (hc : Sound c9v1) : Valid c9v1 1 start9v1n5462.out := by
  have t0 := start c9v1
  have t1 := start_piece hc cover_head t0 start9v1n2048
  have t2 := start_piece hc cover_head t1 start9v1n4096
  have t3 := start_piece hc cover_head t2 start9v1n5462
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q9v2 (hc : Sound c9v2) : Valid c9v2 1 start9v2n5462.out := by
  have t0 := start c9v2
  have t1 := start_piece hc cover_head t0 start9v2n2048
  have t2 := start_piece hc cover_head t1 start9v2n4096
  have t3 := start_piece hc cover_head t2 start9v2n5462
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q11v0 (hc : Sound c11v0) : Valid c11v0 1 start11v0n2979.out := by
  have t0 := start c11v0
  have t1 := start_piece hc cover_head t0 start11v0n2048
  have t2 := start_piece hc cover_head t1 start11v0n2979
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q12v1 (hc : Sound c12v1) : Valid c12v1 1 start12v1n4855.out := by
  have t0 := start c12v1
  have t1 := start_piece hc cover_head t0 start12v1n2048
  have t2 := start_piece hc cover_head t1 start12v1n4096
  have t3 := start_piece hc cover_head t2 start12v1n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q12v5 (hc : Sound c12v5) : Valid c12v5 1 start12v5n4855.out := by
  have t0 := start c12v5
  have t1 := start_piece hc cover_head t0 start12v5n2048
  have t2 := start_piece hc cover_head t1 start12v5n4096
  have t3 := start_piece hc cover_head t2 start12v5n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q13v0 (hc : Sound c13v0) : Valid c13v0 1 start13v0n2521.out := by
  have t0 := start c13v0
  have t1 := start_piece hc cover_head t0 start13v0n2048
  have t2 := start_piece hc cover_head t1 start13v0n2521
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v1 (hc : Sound c15v1) : Valid c15v1 1 start15v1n4096.out := by
  have t0 := start c15v1
  have t1 := start_piece hc cover_head t0 start15v1n2048
  have t2 := start_piece hc cover_head t1 start15v1n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v2 (hc : Sound c15v2) : Valid c15v2 1 start15v2n4096.out := by
  have t0 := start c15v2
  have t1 := start_piece hc cover_head t0 start15v2n2048
  have t2 := start_piece hc cover_head t1 start15v2n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v4 (hc : Sound c15v4) : Valid c15v4 1 start15v4n4096.out := by
  have t0 := start c15v4
  have t1 := start_piece hc cover_head t0 start15v4n2048
  have t2 := start_piece hc cover_head t1 start15v4n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v7 (hc : Sound c15v7) : Valid c15v7 1 start15v7n4096.out := by
  have t0 := start c15v7
  have t1 := start_piece hc cover_head t0 start15v7n2048
  have t2 := start_piece hc cover_head t1 start15v7n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v8 (hc : Sound c15v8) : Valid c15v8 1 start15v8n4096.out := by
  have t0 := start c15v8
  have t1 := start_piece hc cover_head t0 start15v8n2048
  have t2 := start_piece hc cover_head t1 start15v8n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v11 (hc : Sound c15v11) : Valid c15v11 1 start15v11n4096.out := by
  have t0 := start c15v11
  have t1 := start_piece hc cover_head t0 start15v11n2048
  have t2 := start_piece hc cover_head t1 start15v11n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v13 (hc : Sound c15v13) : Valid c15v13 1 start15v13n4096.out := by
  have t0 := start c15v13
  have t1 := start_piece hc cover_head t0 start15v13n2048
  have t2 := start_piece hc cover_head t1 start15v13n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q15v14 (hc : Sound c15v14) : Valid c15v14 1 start15v14n4096.out := by
  have t0 := start c15v14
  have t1 := start_piece hc cover_head t0 start15v14n2048
  have t2 := start_piece hc cover_head t1 start15v14n4096
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q16v1 (hc : Sound c16v1) : Valid c16v1 1 start16v1n3641.out := by
  have t0 := start c16v1
  have t1 := start_piece hc cover_head t0 start16v1n2048
  have t2 := start_piece hc cover_head t1 start16v1n3641
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q17v0 (hc : Sound c17v0) : Valid c17v0 1 start17v0n1928.out := by
  have t0 := start c17v0
  have t1 := start_piece hc cover_head t0 start17v0n1928
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q19v0 (hc : Sound c19v0) : Valid c19v0 1 start19v0n1725.out := by
  have t0 := start c19v0
  have t1 := start_piece hc cover_head t0 start19v0n1725
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q20v1 (hc : Sound c20v1) : Valid c20v1 1 start20v1n4855.out := by
  have t0 := start c20v1
  have t1 := start_piece hc cover_head t0 start20v1n2048
  have t2 := start_piece hc cover_head t1 start20v1n4096
  have t3 := start_piece hc cover_head t2 start20v1n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q20v3 (hc : Sound c20v3) : Valid c20v3 1 start20v3n4855.out := by
  have t0 := start c20v3
  have t1 := start_piece hc cover_head t0 start20v3n2048
  have t2 := start_piece hc cover_head t1 start20v3n4096
  have t3 := start_piece hc cover_head t2 start20v3n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q20v7 (hc : Sound c20v7) : Valid c20v7 1 start20v7n4855.out := by
  have t0 := start c20v7
  have t1 := start_piece hc cover_head t0 start20v7n2048
  have t2 := start_piece hc cover_head t1 start20v7n4096
  have t3 := start_piece hc cover_head t2 start20v7n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q20v9 (hc : Sound c20v9) : Valid c20v9 1 start20v9n4855.out := by
  have t0 := start c20v9
  have t1 := start_piece hc cover_head t0 start20v9n2048
  have t2 := start_piece hc cover_head t1 start20v9n4096
  have t3 := start_piece hc cover_head t2 start20v9n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q21v1 (hc : Sound c21v1) : Valid c21v1 1 start21v1n2341.out := by
  have t0 := start c21v1
  have t1 := start_piece hc cover_head t0 start21v1n2048
  have t2 := start_piece hc cover_head t1 start21v1n2341
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q21v2 (hc : Sound c21v2) : Valid c21v2 1 start21v2n2341.out := by
  have t0 := start c21v2
  have t1 := start_piece hc cover_head t0 start21v2n2048
  have t2 := start_piece hc cover_head t1 start21v2n2341
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q23v0 (hc : Sound c23v0) : Valid c23v0 1 start23v0n1425.out := by
  have t0 := start c23v0
  have t1 := start_piece hc cover_head t0 start23v0n1425
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q24v1 (hc : Sound c24v1) : Valid c24v1 1 start24v1n7282.out := by
  have t0 := start c24v1
  have t1 := start_piece hc cover_head t0 start24v1n2048
  have t2 := start_piece hc cover_head t1 start24v1n4096
  have t3 := start_piece hc cover_head t2 start24v1n6144
  have t4 := start_piece hc cover_head t3 start24v1n7282
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q24v5 (hc : Sound c24v5) : Valid c24v5 1 start24v5n7282.out := by
  have t0 := start c24v5
  have t1 := start_piece hc cover_head t0 start24v5n2048
  have t2 := start_piece hc cover_head t1 start24v5n4096
  have t3 := start_piece hc cover_head t2 start24v5n6144
  have t4 := start_piece hc cover_head t3 start24v5n7282
  exact start_end t4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q25v1 (hc : Sound c25v1) : Valid c25v1 1 start25v1n1639.out := by
  have t0 := start c25v1
  have t1 := start_piece hc cover_head t0 start25v1n1639
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q25v2 (hc : Sound c25v2) : Valid c25v2 1 start25v2n1639.out := by
  have t0 := start c25v2
  have t1 := start_piece hc cover_head t0 start25v2n1639
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q25v3 (hc : Sound c25v3) : Valid c25v3 1 start25v3n1639.out := by
  have t0 := start c25v3
  have t1 := start_piece hc cover_head t0 start25v3n1639
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q25v4 (hc : Sound c25v4) : Valid c25v4 1 start25v4n1639.out := by
  have t0 := start c25v4
  have t1 := start_piece hc cover_head t0 start25v4n1639
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q27v1 (hc : Sound c27v1) : Valid c27v1 1 start27v1n1821.out := by
  have t0 := start c27v1
  have t1 := start_piece hc cover_head t0 start27v1n1821
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q27v2 (hc : Sound c27v2) : Valid c27v2 1 start27v2n1821.out := by
  have t0 := start c27v2
  have t1 := start_piece hc cover_head t0 start27v2n1821
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q28v1 (hc : Sound c28v1) : Valid c28v1 1 start28v1n2081.out := by
  have t0 := start c28v1
  have t1 := start_piece hc cover_head t0 start28v1n2048
  have t2 := start_piece hc cover_head t1 start28v1n2081
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q29v0 (hc : Sound c29v0) : Valid c29v0 1 start29v0n1130.out := by
  have t0 := start c29v0
  have t1 := start_piece hc cover_head t0 start29v0n1130
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q31v0 (hc : Sound c31v0) : Valid c31v0 1 start31v0n1058.out := by
  have t0 := start c31v0
  have t1 := start_piece hc cover_head t0 start31v0n1058
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q32v1 (hc : Sound c32v1) : Valid c32v1 1 start32v1n1821.out := by
  have t0 := start c32v1
  have t1 := start_piece hc cover_head t0 start32v1n1821
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q33v1 (hc : Sound c33v1) : Valid c33v1 1 start33v1n1490.out := by
  have t0 := start c33v1
  have t1 := start_piece hc cover_head t0 start33v1n1490
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q33v2 (hc : Sound c33v2) : Valid c33v2 1 start33v2n1490.out := by
  have t0 := start c33v2
  have t1 := start_piece hc cover_head t0 start33v2n1490
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q35v1 (hc : Sound c35v1) : Valid c35v1 1 start35v1n1171.out := by
  have t0 := start c35v1
  have t1 := start_piece hc cover_head t0 start35v1n1171
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q35v2 (hc : Sound c35v2) : Valid c35v2 1 start35v2n1171.out := by
  have t0 := start c35v2
  have t1 := start_piece hc cover_head t0 start35v2n1171
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q35v3 (hc : Sound c35v3) : Valid c35v3 1 start35v3n1171.out := by
  have t0 := start c35v3
  have t1 := start_piece hc cover_head t0 start35v3n1171
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q35v4 (hc : Sound c35v4) : Valid c35v4 1 start35v4n1171.out := by
  have t0 := start c35v4
  have t1 := start_piece hc cover_head t0 start35v4n1171
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q36v1 (hc : Sound c36v1) : Valid c36v1 1 start36v1n1748.out := by
  have t0 := start c36v1
  have t1 := start_piece hc cover_head t0 start36v1n1748
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q36v5 (hc : Sound c36v5) : Valid c36v5 1 start36v5n1748.out := by
  have t0 := start c36v5
  have t1 := start_piece hc cover_head t0 start36v5n1748
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q37v0 (hc : Sound c37v0) : Valid c37v0 1 start37v0n886.out := by
  have t0 := start c37v0
  have t1 := start_piece hc cover_head t0 start37v0n886
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q39v1 (hc : Sound c39v1) : Valid c39v1 1 start39v1n1261.out := by
  have t0 := start c39v1
  have t1 := start_piece hc cover_head t0 start39v1n1261
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q39v2 (hc : Sound c39v2) : Valid c39v2 1 start39v2n1261.out := by
  have t0 := start c39v2
  have t1 := start_piece hc cover_head t0 start39v2n1261
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q40v1 (hc : Sound c40v1) : Valid c40v1 1 start40v1n2428.out := by
  have t0 := start c40v1
  have t1 := start_piece hc cover_head t0 start40v1n2048
  have t2 := start_piece hc cover_head t1 start40v1n2428
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q40v3 (hc : Sound c40v3) : Valid c40v3 1 start40v3n2428.out := by
  have t0 := start c40v3
  have t1 := start_piece hc cover_head t0 start40v3n2048
  have t2 := start_piece hc cover_head t1 start40v3n2428
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q40v7 (hc : Sound c40v7) : Valid c40v7 1 start40v7n2428.out := by
  have t0 := start c40v7
  have t1 := start_piece hc cover_head t0 start40v7n2048
  have t2 := start_piece hc cover_head t1 start40v7n2428
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q40v9 (hc : Sound c40v9) : Valid c40v9 1 start40v9n2428.out := by
  have t0 := start c40v9
  have t1 := start_piece hc cover_head t0 start40v9n2048
  have t2 := start_piece hc cover_head t1 start40v9n2428
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q41v0 (hc : Sound c41v0) : Valid c41v0 1 start41v0n800.out := by
  have t0 := start c41v0
  have t1 := start_piece hc cover_head t0 start41v0n800
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q43v0 (hc : Sound c43v0) : Valid c43v0 1 start43v0n763.out := by
  have t0 := start c43v0
  have t1 := start_piece hc cover_head t0 start43v0n763
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q44v1 (hc : Sound c44v1) : Valid c44v1 1 start44v1n1324.out := by
  have t0 := start c44v1
  have t1 := start_piece hc cover_head t0 start44v1n1324
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v1 (hc : Sound c45v1) : Valid c45v1 1 start45v1n1366.out := by
  have t0 := start c45v1
  have t1 := start_piece hc cover_head t0 start45v1n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v2 (hc : Sound c45v2) : Valid c45v2 1 start45v2n1366.out := by
  have t0 := start c45v2
  have t1 := start_piece hc cover_head t0 start45v2n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v4 (hc : Sound c45v4) : Valid c45v4 1 start45v4n1366.out := by
  have t0 := start c45v4
  have t1 := start_piece hc cover_head t0 start45v4n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v7 (hc : Sound c45v7) : Valid c45v7 1 start45v7n1366.out := by
  have t0 := start c45v7
  have t1 := start_piece hc cover_head t0 start45v7n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v8 (hc : Sound c45v8) : Valid c45v8 1 start45v8n1366.out := by
  have t0 := start c45v8
  have t1 := start_piece hc cover_head t0 start45v8n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v11 (hc : Sound c45v11) : Valid c45v11 1 start45v11n1366.out := by
  have t0 := start c45v11
  have t1 := start_piece hc cover_head t0 start45v11n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v13 (hc : Sound c45v13) : Valid c45v13 1 start45v13n1366.out := by
  have t0 := start c45v13
  have t1 := start_piece hc cover_head t0 start45v13n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q45v14 (hc : Sound c45v14) : Valid c45v14 1 start45v14n1366.out := by
  have t0 := start c45v14
  have t1 := start_piece hc cover_head t0 start45v14n1366
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q47v0 (hc : Sound c47v0) : Valid c47v0 1 start47v0n698.out := by
  have t0 := start c47v0
  have t1 := start_piece hc cover_head t0 start47v0n698
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q48v1 (hc : Sound c48v1) : Valid c48v1 1 start48v1n1214.out := by
  have t0 := start c48v1
  have t1 := start_piece hc cover_head t0 start48v1n1214
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q48v5 (hc : Sound c48v5) : Valid c48v5 1 start48v5n1214.out := by
  have t0 := start c48v5
  have t1 := start_piece hc cover_head t0 start48v5n1214
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q49v0 (hc : Sound c49v0) : Valid c49v0 1 start49v0n669.out := by
  have t0 := start c49v0
  have t1 := start_piece hc cover_head t0 start49v0n669
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q51v1 (hc : Sound c51v1) : Valid c51v1 1 start51v1n964.out := by
  have t0 := start c51v1
  have t1 := start_piece hc cover_head t0 start51v1n964
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q51v2 (hc : Sound c51v2) : Valid c51v2 1 start51v2n964.out := by
  have t0 := start c51v2
  have t1 := start_piece hc cover_head t0 start51v2n964
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q52v1 (hc : Sound c52v1) : Valid c52v1 1 start52v1n3361.out := by
  have t0 := start c52v1
  have t1 := start_piece hc cover_head t0 start52v1n2048
  have t2 := start_piece hc cover_head t1 start52v1n3361
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q53v0 (hc : Sound c53v0) : Valid c53v0 1 start53v0n619.out := by
  have t0 := start c53v0
  have t1 := start_piece hc cover_head t0 start53v0n619
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q55v1 (hc : Sound c55v1) : Valid c55v1 1 start55v1n745.out := by
  have t0 := start c55v1
  have t1 := start_piece hc cover_head t0 start55v1n745
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q55v2 (hc : Sound c55v2) : Valid c55v2 1 start55v2n745.out := by
  have t0 := start c55v2
  have t1 := start_piece hc cover_head t0 start55v2n745
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q55v3 (hc : Sound c55v3) : Valid c55v3 1 start55v3n745.out := by
  have t0 := start c55v3
  have t1 := start_piece hc cover_head t0 start55v3n745
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q55v4 (hc : Sound c55v4) : Valid c55v4 1 start55v4n745.out := by
  have t0 := start c55v4
  have t1 := start_piece hc cover_head t0 start55v4n745
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q56v1 (hc : Sound c56v1) : Valid c56v1 1 start56v1n1041.out := by
  have t0 := start c56v1
  have t1 := start_piece hc cover_head t0 start56v1n1041
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q57v1 (hc : Sound c57v1) : Valid c57v1 1 start57v1n863.out := by
  have t0 := start c57v1
  have t1 := start_piece hc cover_head t0 start57v1n863
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q57v2 (hc : Sound c57v2) : Valid c57v2 1 start57v2n863.out := by
  have t0 := start c57v2
  have t1 := start_piece hc cover_head t0 start57v2n863
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q59v0 (hc : Sound c59v0) : Valid c59v0 1 start59v0n556.out := by
  have t0 := start c59v0
  have t1 := start_piece hc cover_head t0 start59v0n556
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v1 (hc : Sound c60v1) : Valid c60v1 1 start60v1n4855.out := by
  have t0 := start c60v1
  have t1 := start_piece hc cover_head t0 start60v1n2048
  have t2 := start_piece hc cover_head t1 start60v1n4096
  have t3 := start_piece hc cover_head t2 start60v1n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v7 (hc : Sound c60v7) : Valid c60v7 1 start60v7n4855.out := by
  have t0 := start c60v7
  have t1 := start_piece hc cover_head t0 start60v7n2048
  have t2 := start_piece hc cover_head t1 start60v7n4096
  have t3 := start_piece hc cover_head t2 start60v7n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v11 (hc : Sound c60v11) : Valid c60v11 1 start60v11n4855.out := by
  have t0 := start c60v11
  have t1 := start_piece hc cover_head t0 start60v11n2048
  have t2 := start_piece hc cover_head t1 start60v11n4096
  have t3 := start_piece hc cover_head t2 start60v11n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v13 (hc : Sound c60v13) : Valid c60v13 1 start60v13n4855.out := by
  have t0 := start c60v13
  have t1 := start_piece hc cover_head t0 start60v13n2048
  have t2 := start_piece hc cover_head t1 start60v13n4096
  have t3 := start_piece hc cover_head t2 start60v13n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v17 (hc : Sound c60v17) : Valid c60v17 1 start60v17n4855.out := by
  have t0 := start c60v17
  have t1 := start_piece hc cover_head t0 start60v17n2048
  have t2 := start_piece hc cover_head t1 start60v17n4096
  have t3 := start_piece hc cover_head t2 start60v17n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v19 (hc : Sound c60v19) : Valid c60v19 1 start60v19n4855.out := by
  have t0 := start c60v19
  have t1 := start_piece hc cover_head t0 start60v19n2048
  have t2 := start_piece hc cover_head t1 start60v19n4096
  have t3 := start_piece hc cover_head t2 start60v19n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v23 (hc : Sound c60v23) : Valid c60v23 1 start60v23n4855.out := by
  have t0 := start c60v23
  have t1 := start_piece hc cover_head t0 start60v23n2048
  have t2 := start_piece hc cover_head t1 start60v23n4096
  have t3 := start_piece hc cover_head t2 start60v23n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q60v29 (hc : Sound c60v29) : Valid c60v29 1 start60v29n4855.out := by
  have t0 := start c60v29
  have t1 := start_piece hc cover_head t0 start60v29n2048
  have t2 := start_piece hc cover_head t1 start60v29n4096
  have t3 := start_piece hc cover_head t2 start60v29n4855
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q61v0 (hc : Sound c61v0) : Valid c61v0 1 start61v0n538.out := by
  have t0 := start c61v0
  have t1 := start_piece hc cover_head t0 start61v0n538
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q63v1 (hc : Sound c63v1) : Valid c63v1 1 start63v1n781.out := by
  have t0 := start c63v1
  have t1 := start_piece hc cover_head t0 start63v1n781
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q63v2 (hc : Sound c63v2) : Valid c63v2 1 start63v2n781.out := by
  have t0 := start c63v2
  have t1 := start_piece hc cover_head t0 start63v2n781
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q64v1 (hc : Sound c64v1) : Valid c64v1 1 start64v1n911.out := by
  have t0 := start c64v1
  have t1 := start_piece hc cover_head t0 start64v1n911
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q65v1 (hc : Sound c65v1) : Valid c65v1 1 start65v1n631.out := by
  have t0 := start c65v1
  have t1 := start_piece hc cover_head t0 start65v1n631
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q65v2 (hc : Sound c65v2) : Valid c65v2 1 start65v2n631.out := by
  have t0 := start c65v2
  have t1 := start_piece hc cover_head t0 start65v2n631
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q65v3 (hc : Sound c65v3) : Valid c65v3 1 start65v3n631.out := by
  have t0 := start c65v3
  have t1 := start_piece hc cover_head t0 start65v3n631
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q65v4 (hc : Sound c65v4) : Valid c65v4 1 start65v4n631.out := by
  have t0 := start c65v4
  have t1 := start_piece hc cover_head t0 start65v4n631
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q67v0 (hc : Sound c67v0) : Valid c67v0 1 start67v0n490.out := by
  have t0 := start c67v0
  have t1 := start_piece hc cover_head t0 start67v0n490
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q68v1 (hc : Sound c68v1) : Valid c68v1 1 start68v1n857.out := by
  have t0 := start c68v1
  have t1 := start_piece hc cover_head t0 start68v1n857
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q69v1 (hc : Sound c69v1) : Valid c69v1 1 start69v1n713.out := by
  have t0 := start c69v1
  have t1 := start_piece hc cover_head t0 start69v1n713
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q69v2 (hc : Sound c69v2) : Valid c69v2 1 start69v2n713.out := by
  have t0 := start c69v2
  have t1 := start_piece hc cover_head t0 start69v2n713
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q71v0 (hc : Sound c71v0) : Valid c71v0 1 start71v0n462.out := by
  have t0 := start c71v0
  have t1 := start_piece hc cover_head t0 start71v0n462
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q72v1 (hc : Sound c72v1) : Valid c72v1 1 start72v1n4370.out := by
  have t0 := start c72v1
  have t1 := start_piece hc cover_head t0 start72v1n2048
  have t2 := start_piece hc cover_head t1 start72v1n4096
  have t3 := start_piece hc cover_head t2 start72v1n4370
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q72v5 (hc : Sound c72v5) : Valid c72v5 1 start72v5n4370.out := by
  have t0 := start c72v5
  have t1 := start_piece hc cover_head t0 start72v5n2048
  have t2 := start_piece hc cover_head t1 start72v5n4096
  have t3 := start_piece hc cover_head t2 start72v5n4370
  exact start_end t3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q73v0 (hc : Sound c73v0) : Valid c73v0 1 start73v0n449.out := by
  have t0 := start c73v0
  have t1 := start_piece hc cover_head t0 start73v0n449
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v1 (hc : Sound c75v1) : Valid c75v1 1 start75v1n820.out := by
  have t0 := start c75v1
  have t1 := start_piece hc cover_head t0 start75v1n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v2 (hc : Sound c75v2) : Valid c75v2 1 start75v2n820.out := by
  have t0 := start c75v2
  have t1 := start_piece hc cover_head t0 start75v2n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v4 (hc : Sound c75v4) : Valid c75v4 1 start75v4n820.out := by
  have t0 := start c75v4
  have t1 := start_piece hc cover_head t0 start75v4n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v7 (hc : Sound c75v7) : Valid c75v7 1 start75v7n820.out := by
  have t0 := start c75v7
  have t1 := start_piece hc cover_head t0 start75v7n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v8 (hc : Sound c75v8) : Valid c75v8 1 start75v8n820.out := by
  have t0 := start c75v8
  have t1 := start_piece hc cover_head t0 start75v8n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v11 (hc : Sound c75v11) : Valid c75v11 1 start75v11n820.out := by
  have t0 := start c75v11
  have t1 := start_piece hc cover_head t0 start75v11n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v13 (hc : Sound c75v13) : Valid c75v13 1 start75v13n820.out := by
  have t0 := start c75v13
  have t1 := start_piece hc cover_head t0 start75v13n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q75v14 (hc : Sound c75v14) : Valid c75v14 1 start75v14n820.out := by
  have t0 := start c75v14
  have t1 := start_piece hc cover_head t0 start75v14n820
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q76v1 (hc : Sound c76v1) : Valid c76v1 1 start76v1n767.out := by
  have t0 := start c76v1
  have t1 := start_piece hc cover_head t0 start76v1n767
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q77v0 (hc : Sound c77v0) : Valid c77v0 1 start77v0n426.out := by
  have t0 := start c77v0
  have t1 := start_piece hc cover_head t0 start77v0n426
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q79v0 (hc : Sound c79v0) : Valid c79v0 1 start79v0n415.out := by
  have t0 := start c79v0
  have t1 := start_piece hc cover_head t0 start79v0n415
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q80v1 (hc : Sound c80v1) : Valid c80v1 1 start80v1n3641.out := by
  have t0 := start c80v1
  have t1 := start_piece hc cover_head t0 start80v1n2048
  have t2 := start_piece hc cover_head t1 start80v1n3641
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q80v3 (hc : Sound c80v3) : Valid c80v3 1 start80v3n3641.out := by
  have t0 := start c80v3
  have t1 := start_piece hc cover_head t0 start80v3n2048
  have t2 := start_piece hc cover_head t1 start80v3n3641
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q80v7 (hc : Sound c80v7) : Valid c80v7 1 start80v7n3641.out := by
  have t0 := start c80v7
  have t1 := start_piece hc cover_head t0 start80v7n2048
  have t2 := start_piece hc cover_head t1 start80v7n3641
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q80v9 (hc : Sound c80v9) : Valid c80v9 1 start80v9n3641.out := by
  have t0 := start c80v9
  have t1 := start_piece hc cover_head t0 start80v9n2048
  have t2 := start_piece hc cover_head t1 start80v9n3641
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q81v1 (hc : Sound c81v1) : Valid c81v1 1 start81v1n607.out := by
  have t0 := start c81v1
  have t1 := start_piece hc cover_head t0 start81v1n607
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q81v2 (hc : Sound c81v2) : Valid c81v2 1 start81v2n607.out := by
  have t0 := start c81v2
  have t1 := start_piece hc cover_head t0 start81v2n607
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q83v0 (hc : Sound c83v0) : Valid c83v0 1 start83v0n395.out := by
  have t0 := start c83v0
  have t1 := start_piece hc cover_head t0 start83v0n395
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q84v1 (hc : Sound c84v1) : Valid c84v1 1 start84v1n2081.out := by
  have t0 := start c84v1
  have t1 := start_piece hc cover_head t0 start84v1n2048
  have t2 := start_piece hc cover_head t1 start84v1n2081
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q84v5 (hc : Sound c84v5) : Valid c84v5 1 start84v5n2081.out := by
  have t0 := start c84v5
  have t1 := start_piece hc cover_head t0 start84v5n2048
  have t2 := start_piece hc cover_head t1 start84v5n2081
  exact start_end t2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q85v1 (hc : Sound c85v1) : Valid c85v1 1 start85v1n482.out := by
  have t0 := start c85v1
  have t1 := start_piece hc cover_head t0 start85v1n482
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q85v2 (hc : Sound c85v2) : Valid c85v2 1 start85v2n482.out := by
  have t0 := start c85v2
  have t1 := start_piece hc cover_head t0 start85v2n482
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q85v3 (hc : Sound c85v3) : Valid c85v3 1 start85v3n482.out := by
  have t0 := start c85v3
  have t1 := start_piece hc cover_head t0 start85v3n482
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q85v4 (hc : Sound c85v4) : Valid c85v4 1 start85v4n482.out := by
  have t0 := start c85v4
  have t1 := start_piece hc cover_head t0 start85v4n482
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q87v1 (hc : Sound c87v1) : Valid c87v1 1 start87v1n565.out := by
  have t0 := start c87v1
  have t1 := start_piece hc cover_head t0 start87v1n565
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q87v2 (hc : Sound c87v2) : Valid c87v2 1 start87v2n565.out := by
  have t0 := start c87v2
  have t1 := start_piece hc cover_head t0 start87v2n565
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q88v1 (hc : Sound c88v1) : Valid c88v1 1 start88v1n662.out := by
  have t0 := start c88v1
  have t1 := start_piece hc cover_head t0 start88v1n662
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q89v0 (hc : Sound c89v0) : Valid c89v0 1 start89v0n369.out := by
  have t0 := start c89v0
  have t1 := start_piece hc cover_head t0 start89v0n369
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q91v0 (hc : Sound c91v0) : Valid c91v0 1 start91v0n361.out := by
  have t0 := start c91v0
  have t1 := start_piece hc cover_head t0 start91v0n361
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q92v1 (hc : Sound c92v1) : Valid c92v1 1 start92v1n634.out := by
  have t0 := start c92v1
  have t1 := start_piece hc cover_head t0 start92v1n634
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q93v1 (hc : Sound c93v1) : Valid c93v1 1 start93v1n529.out := by
  have t0 := start c93v1
  have t1 := start_piece hc cover_head t0 start93v1n529
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q93v2 (hc : Sound c93v2) : Valid c93v2 1 start93v2n529.out := by
  have t0 := start c93v2
  have t1 := start_piece hc cover_head t0 start93v2n529
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q95v1 (hc : Sound c95v1) : Valid c95v1 1 start95v1n432.out := by
  have t0 := start c95v1
  have t1 := start_piece hc cover_head t0 start95v1n432
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q95v2 (hc : Sound c95v2) : Valid c95v2 1 start95v2n432.out := by
  have t0 := start c95v2
  have t1 := start_piece hc cover_head t0 start95v2n432
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q95v3 (hc : Sound c95v3) : Valid c95v3 1 start95v3n432.out := by
  have t0 := start c95v3
  have t1 := start_piece hc cover_head t0 start95v3n432
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q95v4 (hc : Sound c95v4) : Valid c95v4 1 start95v4n432.out := by
  have t0 := start c95v4
  have t1 := start_piece hc cover_head t0 start95v4n432
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q96v1 (hc : Sound c96v1) : Valid c96v1 1 start96v1n1821.out := by
  have t0 := start c96v1
  have t1 := start_piece hc cover_head t0 start96v1n1821
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q96v5 (hc : Sound c96v5) : Valid c96v5 1 start96v5n1821.out := by
  have t0 := start c96v5
  have t1 := start_piece hc cover_head t0 start96v5n1821
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q97v0 (hc : Sound c97v0) : Valid c97v0 1 start97v0n338.out := by
  have t0 := start c97v0
  have t1 := start_piece hc cover_head t0 start97v0n338
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q99v1 (hc : Sound c99v1) : Valid c99v1 1 start99v1n497.out := by
  have t0 := start c99v1
  have t1 := start_piece hc cover_head t0 start99v1n497
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q99v2 (hc : Sound c99v2) : Valid c99v2 1 start99v2n497.out := by
  have t0 := start c99v2
  have t1 := start_piece hc cover_head t0 start99v2n497
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q100v1 (hc : Sound c100v1) : Valid c100v1 1 start100v1n971.out := by
  have t0 := start c100v1
  have t1 := start_piece hc cover_head t0 start100v1n971
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q100v3 (hc : Sound c100v3) : Valid c100v3 1 start100v3n971.out := by
  have t0 := start c100v3
  have t1 := start_piece hc cover_head t0 start100v3n971
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q100v7 (hc : Sound c100v7) : Valid c100v7 1 start100v7n971.out := by
  have t0 := start c100v7
  have t1 := start_piece hc cover_head t0 start100v7n971
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q100v9 (hc : Sound c100v9) : Valid c100v9 1 start100v9n971.out := by
  have t0 := start c100v9
  have t1 := start_piece hc cover_head t0 start100v9n971
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q101v0 (hc : Sound c101v0) : Valid c101v0 1 start101v0n325.out := by
  have t0 := start c101v0
  have t1 := start_piece hc cover_head t0 start101v0n325
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q103v0 (hc : Sound c103v0) : Valid c103v0 1 start103v0n319.out := by
  have t0 := start c103v0
  have t1 := start_piece hc cover_head t0 start103v0n319
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q104v1 (hc : Sound c104v1) : Valid c104v1 1 start104v1n561.out := by
  have t0 := start c104v1
  have t1 := start_piece hc cover_head t0 start104v1n561
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v1 (hc : Sound c105v1) : Valid c105v1 1 start105v1n586.out := by
  have t0 := start c105v1
  have t1 := start_piece hc cover_head t0 start105v1n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v2 (hc : Sound c105v2) : Valid c105v2 1 start105v2n586.out := by
  have t0 := start c105v2
  have t1 := start_piece hc cover_head t0 start105v2n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v4 (hc : Sound c105v4) : Valid c105v4 1 start105v4n586.out := by
  have t0 := start c105v4
  have t1 := start_piece hc cover_head t0 start105v4n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v7 (hc : Sound c105v7) : Valid c105v7 1 start105v7n586.out := by
  have t0 := start c105v7
  have t1 := start_piece hc cover_head t0 start105v7n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v8 (hc : Sound c105v8) : Valid c105v8 1 start105v8n586.out := by
  have t0 := start c105v8
  have t1 := start_piece hc cover_head t0 start105v8n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v11 (hc : Sound c105v11) : Valid c105v11 1 start105v11n586.out := by
  have t0 := start c105v11
  have t1 := start_piece hc cover_head t0 start105v11n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v13 (hc : Sound c105v13) : Valid c105v13 1 start105v13n586.out := by
  have t0 := start c105v13
  have t1 := start_piece hc cover_head t0 start105v13n586
  exact start_end t1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem page1q105v14 (hc : Sound c105v14) : Valid c105v14 1 start105v14n586.out := by
  have t0 := start c105v14
  have t1 := start_piece hc cover_head t0 start105v14n586
  exact start_end t1 (by decide +kernel)


end
end G018Weave
