import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked07_00 : testBlock 18 90111 = true := by decide +kernel
theorem checked07_01 : testBlock 18 90623 = true := by decide +kernel
theorem checked07_02 : testBlock 18 91135 = true := by decide +kernel
theorem checked07_03 : testBlock 18 91647 = true := by decide +kernel
theorem checked07_04 : testBlock 18 92159 = true := by decide +kernel
theorem checked07_05 : testBlock 18 92671 = true := by decide +kernel
theorem checked07_06 : testBlock 18 93183 = true := by decide +kernel
theorem checked07_07 : testBlock 18 93695 = true := by decide +kernel
theorem checked07_08 : testBlock 18 94207 = true := by decide +kernel
theorem checked07_09 : testBlock 18 94719 = true := by decide +kernel
theorem checked07_10 : testBlock 18 95231 = true := by decide +kernel
theorem checked07_11 : testBlock 18 95743 = true := by decide +kernel
theorem checked07_12 : testBlock 18 96255 = true := by decide +kernel
theorem checked07_13 : testBlock 18 96767 = true := by decide +kernel
theorem checked07_14 : testBlock 18 97279 = true := by decide +kernel
theorem checked07_15 : testBlock 18 97791 = true := by decide +kernel
#print axioms checked07_00
#print axioms checked07_01
#print axioms checked07_02
#print axioms checked07_03
#print axioms checked07_04
#print axioms checked07_05
#print axioms checked07_06
#print axioms checked07_07
#print axioms checked07_08
#print axioms checked07_09
#print axioms checked07_10
#print axioms checked07_11
#print axioms checked07_12
#print axioms checked07_13
#print axioms checked07_14
#print axioms checked07_15
end G018Packed
