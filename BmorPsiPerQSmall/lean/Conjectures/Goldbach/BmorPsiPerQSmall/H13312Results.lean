import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.H13312Shared

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg73 : ModCfg21 := ⟨73,0,24,[],36,[20],510510,92160,2776560,2684400,461557,14640915779490,14640915779490,[],[19,23,29,31],[(2,37),(3,49),(5,44),(7,21),(11,20),(13,45),(17,43),(19,50),(23,54),(29,68),(31,33)],405377760,11,244,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups73 : List ℕ := [0,1,2,3,4,5]
def slots73 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok73 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg73 groups73 slots73 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high73 (a n : ℕ) (ha : a < 73) (hc : a.Coprime 73) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 73 a n - (n:ℝ)/(Nat.totient 73:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg73) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 73 510510 92160 2776560 2684400 461557 (by decide) (by decide)
      (by decide) b510510) ok73 a ha hc n h1 h2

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

def cfg79 : ModCfg21 := ⟨79,24,26,[],39,[60],510510,92160,2776560,2684400,297259,15844278720270,15844278720270,[],[19,23,29,31],[(2,40),(3,53),(5,16),(7,34),(11,36),(13,73),(17,14),(19,25),(23,55),(29,30),(31,51)],438696480,12,245,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups79 : List ℕ := [6,7,8,9,10,11,12]
def slots79 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok79 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg79 groups79 slots79 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high79 (a n : ℕ) (ha : a < 79) (hc : a.Coprime 79) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 79 a n - (n:ℝ)/(Nat.totient 79:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg79) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 79 510510 92160 2776560 2684400 297259 (by decide) (by decide)
      (by decide) b510510) ok79 a ha hc n h1 h2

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

def cfg83 : ModCfg21 := ⟨83,50,28,[],41,[79],510510,92160,2776560,2684400,399797,16646520680790,16646520680790,[],[19,23,29,31],[(2,42),(3,28),(5,50),(7,12),(11,68),(13,32),(17,44),(19,35),(23,65),(29,63),(31,75)],460908960,15,248,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups83 : List ℕ := [13,14,15,16,17,18,19]
def slots83 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(6,9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok83 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg83 groups83 slots83 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high83 (a n : ℕ) (ha : a < 83) (hc : a.Coprime 83) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 83 a n - (n:ℝ)/(Nat.totient 83:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg83) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 83 510510 92160 2776560 2684400 399797 (by decide) (by decide)
      (by decide) b510510) ok83 a ha hc n h1 h2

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

def cfg85 : ModCfg21 := ⟨85,78,28,[4],8,[52,71],174174,40320,822486,782166,135241,12835871368320,200560490130,[5,17],[19,23,31],[(2,43),(3,57),(7,73),(11,31),(13,72),(19,9),(23,37),(29,44),(31,11)],139822620,10,111,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups85 : List ℕ := [20,21,22,23,24,25]
def slots85 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok85 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg85 groups85 slots85 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high85 (a n : ℕ) (ha : a < 85) (hc : a.Coprime 85) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 85 a n - (n:ℝ)/(Nat.totient 85:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg85) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 85 174174 40320 822486 782166 135241 (by decide) (by decide)
      (by decide) b174174) ok85 a ha hc n h1 h2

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

def cfg91 : ModCfg21 := ⟨91,106,30,[2,3],6,[27,22,86],106590,23040,452610,429570,80821,14440355289360,200560490130,[7,13],[23,29,31],[(2,46),(3,61),(5,73),(11,58),(17,75),(19,24),(23,4),(29,22),(31,47)],82375020,12,103,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups91 : List ℕ := [26,27,28,29,30,31]
def slots91 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok91 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg91 groups91 slots91 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high91 (a n : ℕ) (ha : a < 91) (hc : a.Coprime 91) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 91 a n - (n:ℝ)/(Nat.totient 91:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg91) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 91 106590 23040 452610 429570 80821 (by decide) (by decide)
      (by decide) b106590) ok91 a ha hc n h1 h2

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

def cfg95 : ModCfg21 := ⟨95,136,32,[2],18,[56,42],102102,23040,448782,425742,66635,14440355289360,200560490130,[5,19],[23,29,31],[(2,48),(3,32),(7,68),(11,26),(13,22),(17,28),(23,62),(29,59),(31,46)],85268580,10,104,0,1000000000000,332808,367827,332800,11676,14,7817,[(1,11673)]⟩
def groups95 : List ℕ := [32,33,34,35,36,37]
def slots95 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok95 : verifyModFromBank21Q_21 bkt_13312_cfg bkt_13312_dlog bkt_13312_ewin.1 bkt_13312_banks cfg95 groups95 slots95 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high95 (a n : ℕ) (ha : a < 95) (hc : a.Coprime 95) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 95 a n - (n:ℝ)/(Nat.totient 95:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg95) bkt_13312_meta bkt_13312_micro bkt_13312_tileUnit_eq bkt_13312_tiles
    bkt_13312_dlog_eq bkt_13312_ewin.2 bkt_13312_chunks_ok
    (periodOK_of_inv_univ_of_bounds 95 102102 23040 448782 425742 66635 (by decide) (by decide)
      (by decide) b102102) ok95 a ha hc n h1 h2

end High1042Glue
end
