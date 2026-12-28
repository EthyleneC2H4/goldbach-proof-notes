import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked00_00 : testBlock 17 32767 = true := by decide +kernel
theorem checked00_01 : testBlock 17 33279 = true := by decide +kernel
theorem checked00_02 : testBlock 17 33791 = true := by decide +kernel
theorem checked00_03 : testBlock 17 34303 = true := by decide +kernel
theorem checked00_04 : testBlock 17 34815 = true := by decide +kernel
theorem checked00_05 : testBlock 17 35327 = true := by decide +kernel
theorem checked00_06 : testBlock 17 35839 = true := by decide +kernel
theorem checked00_07 : testBlock 17 36351 = true := by decide +kernel
theorem checked00_08 : testBlock 17 36863 = true := by decide +kernel
theorem checked00_09 : testBlock 17 37375 = true := by decide +kernel
theorem checked00_10 : testBlock 17 37887 = true := by decide +kernel
theorem checked00_11 : testBlock 17 38399 = true := by decide +kernel
theorem checked00_12 : testBlock 17 38911 = true := by decide +kernel
theorem checked00_13 : testBlock 17 39423 = true := by decide +kernel
theorem checked00_14 : testBlock 17 39935 = true := by decide +kernel
theorem checked00_15 : testBlock 17 40447 = true := by decide +kernel
#print axioms checked00_00
#print axioms checked00_01
#print axioms checked00_02
#print axioms checked00_03
#print axioms checked00_04
#print axioms checked00_05
#print axioms checked00_06
#print axioms checked00_07
#print axioms checked00_08
#print axioms checked00_09
#print axioms checked00_10
#print axioms checked00_11
#print axioms checked00_12
#print axioms checked00_13
#print axioms checked00_14
#print axioms checked00_15
end G018Packed
