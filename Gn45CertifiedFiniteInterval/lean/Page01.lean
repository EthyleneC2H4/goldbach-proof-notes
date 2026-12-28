import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked01_00 : testBlock 17 40959 = true := by decide +kernel
theorem checked01_01 : testBlock 17 41471 = true := by decide +kernel
theorem checked01_02 : testBlock 17 41983 = true := by decide +kernel
theorem checked01_03 : testBlock 17 42495 = true := by decide +kernel
theorem checked01_04 : testBlock 17 43007 = true := by decide +kernel
theorem checked01_05 : testBlock 17 43519 = true := by decide +kernel
theorem checked01_06 : testBlock 17 44031 = true := by decide +kernel
theorem checked01_07 : testBlock 17 44543 = true := by decide +kernel
theorem checked01_08 : testBlock 17 45055 = true := by decide +kernel
theorem checked01_09 : testBlock 17 45567 = true := by decide +kernel
theorem checked01_10 : testBlock 17 46079 = true := by decide +kernel
theorem checked01_11 : testBlock 17 46591 = true := by decide +kernel
theorem checked01_12 : testBlock 17 47103 = true := by decide +kernel
theorem checked01_13 : testBlock 17 47615 = true := by decide +kernel
theorem checked01_14 : testBlock 17 48127 = true := by decide +kernel
theorem checked01_15 : testBlock 17 48639 = true := by decide +kernel
#print axioms checked01_00
#print axioms checked01_01
#print axioms checked01_02
#print axioms checked01_03
#print axioms checked01_04
#print axioms checked01_05
#print axioms checked01_06
#print axioms checked01_07
#print axioms checked01_08
#print axioms checked01_09
#print axioms checked01_10
#print axioms checked01_11
#print axioms checked01_12
#print axioms checked01_13
#print axioms checked01_14
#print axioms checked01_15
end G018Packed
