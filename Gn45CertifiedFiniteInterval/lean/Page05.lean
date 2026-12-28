import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked05_00 : testBlock 18 73727 = true := by decide +kernel
theorem checked05_01 : testBlock 18 74239 = true := by decide +kernel
theorem checked05_02 : testBlock 18 74751 = true := by decide +kernel
theorem checked05_03 : testBlock 18 75263 = true := by decide +kernel
theorem checked05_04 : testBlock 18 75775 = true := by decide +kernel
theorem checked05_05 : testBlock 18 76287 = true := by decide +kernel
theorem checked05_06 : testBlock 18 76799 = true := by decide +kernel
theorem checked05_07 : testBlock 18 77311 = true := by decide +kernel
theorem checked05_08 : testBlock 18 77823 = true := by decide +kernel
theorem checked05_09 : testBlock 18 78335 = true := by decide +kernel
theorem checked05_10 : testBlock 18 78847 = true := by decide +kernel
theorem checked05_11 : testBlock 18 79359 = true := by decide +kernel
theorem checked05_12 : testBlock 18 79871 = true := by decide +kernel
theorem checked05_13 : testBlock 18 80383 = true := by decide +kernel
theorem checked05_14 : testBlock 18 80895 = true := by decide +kernel
theorem checked05_15 : testBlock 18 81407 = true := by decide +kernel
#print axioms checked05_00
#print axioms checked05_01
#print axioms checked05_02
#print axioms checked05_03
#print axioms checked05_04
#print axioms checked05_05
#print axioms checked05_06
#print axioms checked05_07
#print axioms checked05_08
#print axioms checked05_09
#print axioms checked05_10
#print axioms checked05_11
#print axioms checked05_12
#print axioms checked05_13
#print axioms checked05_14
#print axioms checked05_15
end G018Packed
