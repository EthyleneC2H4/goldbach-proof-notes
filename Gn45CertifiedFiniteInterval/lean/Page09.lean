import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked09_00 : testBlock 18 106495 = true := by decide +kernel
theorem checked09_01 : testBlock 18 107007 = true := by decide +kernel
theorem checked09_02 : testBlock 18 107519 = true := by decide +kernel
theorem checked09_03 : testBlock 18 108031 = true := by decide +kernel
theorem checked09_04 : testBlock 18 108543 = true := by decide +kernel
theorem checked09_05 : testBlock 18 109055 = true := by decide +kernel
theorem checked09_06 : testBlock 18 109567 = true := by decide +kernel
theorem checked09_07 : testBlock 18 110079 = true := by decide +kernel
theorem checked09_08 : testBlock 18 110591 = true := by decide +kernel
theorem checked09_09 : testBlock 18 111103 = true := by decide +kernel
theorem checked09_10 : testBlock 18 111615 = true := by decide +kernel
theorem checked09_11 : testBlock 18 112127 = true := by decide +kernel
theorem checked09_12 : testBlock 18 112639 = true := by decide +kernel
theorem checked09_13 : testBlock 18 113151 = true := by decide +kernel
theorem checked09_14 : testBlock 18 113663 = true := by decide +kernel
theorem checked09_15 : testBlock 18 114175 = true := by decide +kernel
#print axioms checked09_00
#print axioms checked09_01
#print axioms checked09_02
#print axioms checked09_03
#print axioms checked09_04
#print axioms checked09_05
#print axioms checked09_06
#print axioms checked09_07
#print axioms checked09_08
#print axioms checked09_09
#print axioms checked09_10
#print axioms checked09_11
#print axioms checked09_12
#print axioms checked09_13
#print axioms checked09_14
#print axioms checked09_15
end G018Packed
