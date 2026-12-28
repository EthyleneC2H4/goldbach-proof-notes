import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked04_00 : testBlock 18 65535 = true := by decide +kernel
theorem checked04_01 : testBlock 18 66047 = true := by decide +kernel
theorem checked04_02 : testBlock 18 66559 = true := by decide +kernel
theorem checked04_03 : testBlock 18 67071 = true := by decide +kernel
theorem checked04_04 : testBlock 18 67583 = true := by decide +kernel
theorem checked04_05 : testBlock 18 68095 = true := by decide +kernel
theorem checked04_06 : testBlock 18 68607 = true := by decide +kernel
theorem checked04_07 : testBlock 18 69119 = true := by decide +kernel
theorem checked04_08 : testBlock 18 69631 = true := by decide +kernel
theorem checked04_09 : testBlock 18 70143 = true := by decide +kernel
theorem checked04_10 : testBlock 18 70655 = true := by decide +kernel
theorem checked04_11 : testBlock 18 71167 = true := by decide +kernel
theorem checked04_12 : testBlock 18 71679 = true := by decide +kernel
theorem checked04_13 : testBlock 18 72191 = true := by decide +kernel
theorem checked04_14 : testBlock 18 72703 = true := by decide +kernel
theorem checked04_15 : testBlock 18 73215 = true := by decide +kernel
#print axioms checked04_00
#print axioms checked04_01
#print axioms checked04_02
#print axioms checked04_03
#print axioms checked04_04
#print axioms checked04_05
#print axioms checked04_06
#print axioms checked04_07
#print axioms checked04_08
#print axioms checked04_09
#print axioms checked04_10
#print axioms checked04_11
#print axioms checked04_12
#print axioms checked04_13
#print axioms checked04_14
#print axioms checked04_15
end G018Packed
