import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.H10240Shared

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg89 : ModCfg21 := ⟨89,0,30,[],44,[54],510510,92160,2776560,2684400,424469,17849883621570,17849883621570,[],[19,23,29,31],[(2,45),(3,30),(5,18),(7,51),(11,81),(13,48),(17,21),(19,75),(23,31),(29,43),(31,23)],494227680,13,246,0,1000000000000,256008,282942,256000,8981,14,7816,[(1,8978)]⟩
def groups89 : List ℕ := [0,1,2,3,4,5,6,7]
def slots89 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(7,0),(7,1),(7,2),(7,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok89 : verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks cfg89 groups89 slots89 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high89 (a n : ℕ) (ha : a < 89) (hc : a.Coprime 89) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 89 a n - (n:ℝ)/(Nat.totient 89:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg89) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles
    bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok
    (periodOK_of_inv_univ_of_bounds 89 510510 92160 2776560 2684400 424469 (by decide) (by decide)
      (by decide) b510510) ok89 a ha hc n h1 h2

end High1042Glue
end
/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg97 : ModCfg21 := ⟨97,30,32,[],48,[10],510510,92160,2776560,2684400,5263,19454367542610,19454367542610,[],[19,23,29,31],[(2,49),(3,65),(5,39),(7,14),(11,53),(13,15),(17,40),(19,46),(23,38),(29,87),(31,72)],538652640,16,249,0,1000000000000,256008,282942,256000,8981,14,7816,[(1,8978)]⟩
def groups97 : List ℕ := [8,9,10,11,12,13,14,15]
def slots97 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7),(7,8),(7,9),(7,10),(7,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok97 : verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks cfg97 groups97 slots97 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high97 (a n : ℕ) (ha : a < 97) (hc : a.Coprime 97) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 97 a n - (n:ℝ)/(Nat.totient 97:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg97) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles
    bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok
    (periodOK_of_inv_univ_of_bounds 97 510510 92160 2776560 2684400 5263 (by decide) (by decide)
      (by decide) b510510) ok97 a ha hc n h1 h2

end High1042Glue
end
/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg101 : ModCfg21 := ⟨101,62,34,[],50,[59],510510,92160,2776560,2684400,45491,20256609503130,20256609503130,[],[19,23,29,31],[(2,51),(3,34),(5,81),(7,29),(11,46),(13,70),(17,6),(19,16),(23,22),(29,7),(31,88)],560865120,14,247,0,1000000000000,256008,282942,256000,8981,14,7816,[(1,8978)]⟩
def groups101 : List ℕ := [16,17,18,19,20,21,22,23,24]
def slots101 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7),(7,8),(7,9),(7,10),(7,11),(8,0),(8,1),(8,2),(8,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok101 : verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks cfg101 groups101 slots101 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high101 (a n : ℕ) (ha : a < 101) (hc : a.Coprime 101) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 101 a n - (n:ℝ)/(Nat.totient 101:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg101) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles
    bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok
    (periodOK_of_inv_univ_of_bounds 101 510510 92160 2776560 2684400 45491 (by decide) (by decide)
      (by decide) b510510) ok101 a ha hc n h1 h2

end High1042Glue
end
/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg103 : ModCfg21 := ⟨103,96,34,[],51,[88],510510,92160,2776560,2684400,376687,20657730483390,20657730483390,[],[19,23,29,31],[(2,52),(3,69),(5,62),(7,59),(11,75),(13,8),(17,97),(19,38),(23,9),(29,32),(31,10)],571971360,16,249,0,1000000000000,256008,282942,256000,8981,14,7816,[(1,8978)]⟩
def groups103 : List ℕ := [25,26,27,28,29,30,31,32,33]
def slots103 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7),(7,8),(7,9),(7,10),(7,11),(8,0),(8,1),(8,2),(8,3),(8,4),(8,5)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok103 : verifyModFromBank21Q_21 bkt_10240_cfg bkt_10240_dlog bkt_10240_ewin.1 bkt_10240_banks cfg103 groups103 slots103 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high103 (a n : ℕ) (ha : a < 103) (hc : a.Coprime 103) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 103 a n - (n:ℝ)/(Nat.totient 103:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg103) bkt_10240_meta bkt_10240_micro bkt_10240_tileUnit_eq bkt_10240_tiles
    bkt_10240_dlog_eq bkt_10240_ewin.2 bkt_10240_chunks_ok
    (periodOK_of_inv_univ_of_bounds 103 510510 92160 2776560 2684400 376687 (by decide) (by decide)
      (by decide) b510510) ok103 a ha hc n h1 h2

end High1042Glue
end
