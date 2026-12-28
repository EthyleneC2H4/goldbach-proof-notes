import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked03_00 : testBlock 17 57343 = true := by decide +kernel
theorem checked03_01 : testBlock 17 57855 = true := by decide +kernel
theorem checked03_02 : testBlock 17 58367 = true := by decide +kernel
theorem checked03_03 : testBlock 17 58879 = true := by decide +kernel
theorem checked03_04 : testBlock 17 59391 = true := by decide +kernel
theorem checked03_05 : testBlock 17 59903 = true := by decide +kernel
theorem checked03_06 : testBlock 17 60415 = true := by decide +kernel
theorem checked03_07 : testBlock 17 60927 = true := by decide +kernel
theorem checked03_08 : testBlock 17 61439 = true := by decide +kernel
theorem checked03_09 : testBlock 17 61951 = true := by decide +kernel
theorem checked03_10 : testBlock 17 62463 = true := by decide +kernel
theorem checked03_11 : testBlock 17 62975 = true := by decide +kernel
theorem checked03_12 : testBlock 17 63487 = true := by decide +kernel
theorem checked03_13 : testBlock 17 63999 = true := by decide +kernel
theorem checked03_14 : testBlock 17 64511 = true := by decide +kernel
theorem checked03_15 : testBlock 17 65023 = true := by decide +kernel
#print axioms checked03_00
#print axioms checked03_01
#print axioms checked03_02
#print axioms checked03_03
#print axioms checked03_04
#print axioms checked03_05
#print axioms checked03_06
#print axioms checked03_07
#print axioms checked03_08
#print axioms checked03_09
#print axioms checked03_10
#print axioms checked03_11
#print axioms checked03_12
#print axioms checked03_13
#print axioms checked03_14
#print axioms checked03_15
end G018Packed
