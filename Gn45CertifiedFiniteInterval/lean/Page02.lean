import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked02_00 : testBlock 17 49151 = true := by decide +kernel
theorem checked02_01 : testBlock 17 49663 = true := by decide +kernel
theorem checked02_02 : testBlock 17 50175 = true := by decide +kernel
theorem checked02_03 : testBlock 17 50687 = true := by decide +kernel
theorem checked02_04 : testBlock 17 51199 = true := by decide +kernel
theorem checked02_05 : testBlock 17 51711 = true := by decide +kernel
theorem checked02_06 : testBlock 17 52223 = true := by decide +kernel
theorem checked02_07 : testBlock 17 52735 = true := by decide +kernel
theorem checked02_08 : testBlock 17 53247 = true := by decide +kernel
theorem checked02_09 : testBlock 17 53759 = true := by decide +kernel
theorem checked02_10 : testBlock 17 54271 = true := by decide +kernel
theorem checked02_11 : testBlock 17 54783 = true := by decide +kernel
theorem checked02_12 : testBlock 17 55295 = true := by decide +kernel
theorem checked02_13 : testBlock 17 55807 = true := by decide +kernel
theorem checked02_14 : testBlock 17 56319 = true := by decide +kernel
theorem checked02_15 : testBlock 17 56831 = true := by decide +kernel
#print axioms checked02_00
#print axioms checked02_01
#print axioms checked02_02
#print axioms checked02_03
#print axioms checked02_04
#print axioms checked02_05
#print axioms checked02_06
#print axioms checked02_07
#print axioms checked02_08
#print axioms checked02_09
#print axioms checked02_10
#print axioms checked02_11
#print axioms checked02_12
#print axioms checked02_13
#print axioms checked02_14
#print axioms checked02_15
end G018Packed
