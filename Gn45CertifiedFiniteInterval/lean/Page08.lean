import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked08_00 : testBlock 18 98303 = true := by decide +kernel
theorem checked08_01 : testBlock 18 98815 = true := by decide +kernel
theorem checked08_02 : testBlock 18 99327 = true := by decide +kernel
theorem checked08_03 : testBlock 18 99839 = true := by decide +kernel
theorem checked08_04 : testBlock 18 100351 = true := by decide +kernel
theorem checked08_05 : testBlock 18 100863 = true := by decide +kernel
theorem checked08_06 : testBlock 18 101375 = true := by decide +kernel
theorem checked08_07 : testBlock 18 101887 = true := by decide +kernel
theorem checked08_08 : testBlock 18 102399 = true := by decide +kernel
theorem checked08_09 : testBlock 18 102911 = true := by decide +kernel
theorem checked08_10 : testBlock 18 103423 = true := by decide +kernel
theorem checked08_11 : testBlock 18 103935 = true := by decide +kernel
theorem checked08_12 : testBlock 18 104447 = true := by decide +kernel
theorem checked08_13 : testBlock 18 104959 = true := by decide +kernel
theorem checked08_14 : testBlock 18 105471 = true := by decide +kernel
theorem checked08_15 : testBlock 18 105983 = true := by decide +kernel
#print axioms checked08_00
#print axioms checked08_01
#print axioms checked08_02
#print axioms checked08_03
#print axioms checked08_04
#print axioms checked08_05
#print axioms checked08_06
#print axioms checked08_07
#print axioms checked08_08
#print axioms checked08_09
#print axioms checked08_10
#print axioms checked08_11
#print axioms checked08_12
#print axioms checked08_13
#print axioms checked08_14
#print axioms checked08_15
end G018Packed
