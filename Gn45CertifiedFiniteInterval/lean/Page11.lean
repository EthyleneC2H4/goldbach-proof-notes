import Seed

/-! Kernel checks for a group of consecutive GN45 centers. The last
group overlaps its predecessor at the right edge of the count table.
OpenAI GPT-6 with Codex. -/
namespace G018Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem checked11_00 : testBlock 18 122879 = true := by decide +kernel
theorem checked11_01 : testBlock 18 123391 = true := by decide +kernel
theorem checked11_02 : testBlock 18 123903 = true := by decide +kernel
theorem checked11_03 : testBlock 18 124415 = true := by decide +kernel
theorem checked11_04 : testBlock 18 124927 = true := by decide +kernel
theorem checked11_05 : testBlock 18 125439 = true := by decide +kernel
theorem checked11_06 : testBlock 18 125951 = true := by decide +kernel
theorem checked11_07 : testBlock 18 126463 = true := by decide +kernel
theorem checked11_08 : testBlock 18 126975 = true := by decide +kernel
theorem checked11_09 : testBlock 18 127487 = true := by decide +kernel
theorem checked11_10 : testBlock 18 127999 = true := by decide +kernel
theorem checked11_11 : testBlock 18 128511 = true := by decide +kernel
theorem checked11_12 : testBlock 18 129023 = true := by decide +kernel
theorem checked11_13 : testBlock 18 129535 = true := by decide +kernel
theorem checked11_14 : testBlock 18 130047 = true := by decide +kernel
theorem checked11_15 : testBlock 18 130506 = true := by decide +kernel
#print axioms checked11_00
#print axioms checked11_01
#print axioms checked11_02
#print axioms checked11_03
#print axioms checked11_04
#print axioms checked11_05
#print axioms checked11_06
#print axioms checked11_07
#print axioms checked11_08
#print axioms checked11_09
#print axioms checked11_10
#print axioms checked11_11
#print axioms checked11_12
#print axioms checked11_13
#print axioms checked11_14
#print axioms checked11_15
end G018Packed
