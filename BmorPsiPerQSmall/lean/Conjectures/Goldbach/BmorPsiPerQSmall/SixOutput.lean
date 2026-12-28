import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.SixBank

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/
noncomputable section
namespace High1042Glue
open High1042Engine

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok29 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg29 groups29 slots29 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high29 (a n : ℕ) (ha : a < 29) (hc : a.Coprime 29) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 29 a n - (n:ℝ)/(Nat.totient 29:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg29) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 29 510510 92160 2776560 2684400 88019 (by decide) (by decide)
      (by decide) b510510) ok29 a ha hc n h1 h2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok31 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg31 groups31 slots31 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high31 (a n : ℕ) (ha : a < 31) (hc : a.Coprime 31) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 31 a n - (n:ℝ)/(Nat.totient 31:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg31) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 31 510510 92160 2776560 2684400 247021 (by decide) (by decide)
      (by decide) b510510) ok31 a ha hc n h1 h2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok37 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg37 groups37 slots37 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high37 (a n : ℕ) (ha : a < 37) (hc : a.Coprime 37) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 37 a n - (n:ℝ)/(Nat.totient 37:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg37) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 37 510510 92160 2776560 2684400 96583 (by decide) (by decide)
      (by decide) b510510) ok37 a ha hc n h1 h2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok41 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg41 groups41 slots41 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high41 (a n : ℕ) (ha : a < 41) (hc : a.Coprime 41) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 41 a n - (n:ℝ)/(Nat.totient 41:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg41) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 41 510510 92160 2776560 2684400 348641 (by decide) (by decide)
      (by decide) b510510) ok41 a ha hc n h1 h2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok43 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg43 groups43 slots43 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high43 (a n : ℕ) (ha : a < 43) (hc : a.Coprime 43) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 43 a n - (n:ℝ)/(Nat.totient 43:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg43) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 43 510510 92160 2776560 2684400 35617 (by decide) (by decide)
      (by decide) b510510) ok43 a ha hc n h1 h2

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok47 : High1042Six.verifyModFromBank21Q_21 bkt_32768_cfg bkt_32768_dlog bkt_32768_ewin.1 bkt_32768_banks cfg47 groups47 slots47 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high47 (a n : ℕ) (ha : a < 47) (hc : a.Coprime 47) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 47 a n - (n:ℝ)/(Nat.totient 47:ℝ)| + (28:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  High1042Six.verifyModFromBank21Q_21_sound (m:=cfg47) bkt_32768_meta bkt_32768_micro bkt_32768_tileUnit_eq bkt_32768_tiles
    bkt_32768_dlog_eq bkt_32768_ewin.2 bkt_32768_chunks_ok
    (periodOK_of_inv_univ_of_bounds 47 510510 92160 2776560 2684400 130343 (by decide) (by decide)
      (by decide) b510510) ok47 a ha hc n h1 h2

end High1042Glue
end
