import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked10_00 : testBlock 18 114687 = true := by decide +kernel
theorem checked10_01 : testBlock 18 115199 = true := by decide +kernel
theorem checked10_02 : testBlock 18 115711 = true := by decide +kernel
theorem checked10_03 : testBlock 18 116223 = true := by decide +kernel
theorem checked10_04 : testBlock 18 116735 = true := by decide +kernel
theorem checked10_05 : testBlock 18 117247 = true := by decide +kernel
theorem checked10_06 : testBlock 18 117759 = true := by decide +kernel
theorem checked10_07 : testBlock 18 118271 = true := by decide +kernel
theorem checked10_08 : testBlock 18 118783 = true := by decide +kernel
theorem checked10_09 : testBlock 18 119295 = true := by decide +kernel
theorem checked10_10 : testBlock 18 119807 = true := by decide +kernel
theorem checked10_11 : testBlock 18 120319 = true := by decide +kernel
theorem checked10_12 : testBlock 18 120831 = true := by decide +kernel
theorem checked10_13 : testBlock 18 121343 = true := by decide +kernel
theorem checked10_14 : testBlock 18 121855 = true := by decide +kernel
theorem checked10_15 : testBlock 18 122367 = true := by decide +kernel
#print axioms checked10_00
#print axioms checked10_01
#print axioms checked10_02
#print axioms checked10_03
#print axioms checked10_04
#print axioms checked10_05
#print axioms checked10_06
#print axioms checked10_07
#print axioms checked10_08
#print axioms checked10_09
#print axioms checked10_10
#print axioms checked10_11
#print axioms checked10_12
#print axioms checked10_13
#print axioms checked10_14
#print axioms checked10_15
end G018Packed
