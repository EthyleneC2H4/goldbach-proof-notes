import LongSeed

/- Arithmetic certificates for the GN45 centers. Verified by the Lean kernel.
OpenAI GPT-6 and Codex. -/
namespace G018Wide
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
theorem grid112_00 : checkAt 21 1048001 = true := by decide +kernel
#print axioms grid112_00
end G018Wide
