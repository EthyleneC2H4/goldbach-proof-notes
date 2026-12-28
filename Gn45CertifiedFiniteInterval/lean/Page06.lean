import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked06_00 : testBlock 18 81919 = true := by decide +kernel
theorem checked06_01 : testBlock 18 82431 = true := by decide +kernel
theorem checked06_02 : testBlock 18 82943 = true := by decide +kernel
theorem checked06_03 : testBlock 18 83455 = true := by decide +kernel
theorem checked06_04 : testBlock 18 83967 = true := by decide +kernel
theorem checked06_05 : testBlock 18 84479 = true := by decide +kernel
theorem checked06_06 : testBlock 18 84991 = true := by decide +kernel
theorem checked06_07 : testBlock 18 85503 = true := by decide +kernel
theorem checked06_08 : testBlock 18 86015 = true := by decide +kernel
theorem checked06_09 : testBlock 18 86527 = true := by decide +kernel
theorem checked06_10 : testBlock 18 87039 = true := by decide +kernel
theorem checked06_11 : testBlock 18 87551 = true := by decide +kernel
theorem checked06_12 : testBlock 18 88063 = true := by decide +kernel
theorem checked06_13 : testBlock 18 88575 = true := by decide +kernel
theorem checked06_14 : testBlock 18 89087 = true := by decide +kernel
theorem checked06_15 : testBlock 18 89599 = true := by decide +kernel
#print axioms checked06_00
#print axioms checked06_01
#print axioms checked06_02
#print axioms checked06_03
#print axioms checked06_04
#print axioms checked06_05
#print axioms checked06_06
#print axioms checked06_07
#print axioms checked06_08
#print axioms checked06_09
#print axioms checked06_10
#print axioms checked06_11
#print axioms checked06_12
#print axioms checked06_13
#print axioms checked06_14
#print axioms checked06_15
end G018Packed
