import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.H14336Shared

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg67 : ModCfg21 := ⟨67,0,22,[],33,[2],510510,92160,2776560,2684400,289543,13437552838710,13437552838710,[],[19,23,29,31],[(2,34),(3,45),(5,27),(7,48),(11,61),(13,31),(17,4),(19,60),(23,35),(29,37),(31,13)],372059040,12,245,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups67 : List ℕ := [0,1,2,3,4,5]
def slots67 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok67 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg67 groups67 slots67 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high67 (a n : ℕ) (ha : a < 67) (hc : a.Coprime 67) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 67 a n - (n:ℝ)/(Nat.totient 67:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg67) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 67 510510 92160 2776560 2684400 289543 (by decide) (by decide)
      (by decide) b510510) ok67 a ha hc n h1 h2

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

def cfg71 : ModCfg21 := ⟨71,22,24,[],35,[55],510510,92160,2776560,2684400,280421,14239794799230,14239794799230,[],[19,23,29,31],[(2,36),(3,24),(5,57),(7,61),(11,13),(13,11),(17,46),(19,15),(23,34),(29,49),(31,55)],394271520,19,252,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups71 : List ℕ := [6,7,8,9,10,11]
def slots71 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok71 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg71 groups71 slots71 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high71 (a n : ℕ) (ha : a < 71) (hc : a.Coprime 71) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 71 a n - (n:ℝ)/(Nat.totient 71:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg71) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 71 510510 92160 2776560 2684400 280421 (by decide) (by decide)
      (by decide) b510510) ok71 a ha hc n h1 h2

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

def cfg77 : ModCfg21 := ⟨77,46,26,[2],15,[43,26],192270,43008,827778,784770,189773,12033629407800,200560490130,[7,11],[19,23,31],[(2,39),(3,26),(5,31),(13,6),(17,68),(19,73),(23,67),(29,8),(31,5)],127477812,10,102,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups77 : List ℕ := [12,13,14,15,16]
def slots77 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok77 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg77 groups77 slots77 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high77 (a n : ℕ) (ha : a < 77) (hc : a.Coprime 77) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 77 a n - (n:ℝ)/(Nat.totient 77:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg77) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 77 192270 43008 827778 784770 189773 (by decide) (by decide)
      (by decide) b192270) ok77 a ha hc n h1 h2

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

def cfg87 : ModCfg21 := ⟨87,72,29,[2],14,[59,76],170170,46080,755880,709800,86063,11231387447280,200560490130,[3,29],[19,23,31],[(2,44),(5,35),(7,25),(11,8),(13,67),(17,41),(19,55),(23,53),(31,73)],131523120,9,104,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups87 : List ℕ := [17,18,19,20,21]
def slots87 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok87 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg87 groups87 slots87 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high87 (a n : ℕ) (ha : a < 87) (hc : a.Coprime 87) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 87 a n - (n:ℝ)/(Nat.totient 87:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg87) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 87 170170 46080 755880 709800 86063 (by decide) (by decide)
      (by decide) b170170) ok87 a ha hc n h1 h2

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

def cfg93 : ModCfg21 := ⟨93,101,31,[2],15,[61,59],190190,51840,830070,778230,75667,12033629407800,200560490130,[3,31],[17,23,29],[(2,47),(5,56),(7,40),(11,17),(13,43),(17,11),(19,49),(23,89),(29,77)],154393020,9,103,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups93 : List ℕ := [22,23,24,25,26]
def slots93 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok93 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg93 groups93 slots93 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high93 (a n : ℕ) (ha : a < 93) (hc : a.Coprime 93) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 93 a n - (n:ℝ)/(Nat.totient 93:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg93) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 93 190190 51840 830070 778230 75667 (by decide) (by decide)
      (by decide) b190190) ok93 a ha hc n h1 h2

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

def cfg99 : ModCfg21 := ⟨99,132,33,[2],15,[10,59],293930,82944,1430848,1347904,2969,12033629407800,200560490130,[3,11],[23,29,31],[(2,50),(5,20),(7,85),(13,61),(17,35),(19,73),(23,56),(29,41),(31,16)],283307904,10,114,0,1000000000000,358408,396121,358400,12574,14,7817,[(1,12571)]⟩
def groups99 : List ℕ := [27,28,29,30,31]
def slots99 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok99 : verifyModFromBank21Q_21 bkt_14336_cfg bkt_14336_dlog bkt_14336_ewin.1 bkt_14336_banks cfg99 groups99 slots99 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high99 (a n : ℕ) (ha : a < 99) (hc : a.Coprime 99) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 99 a n - (n:ℝ)/(Nat.totient 99:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg99) bkt_14336_meta bkt_14336_micro bkt_14336_tileUnit_eq bkt_14336_tiles
    bkt_14336_dlog_eq bkt_14336_ewin.2 bkt_14336_chunks_ok
    (periodOK_of_inv_univ_of_bounds 99 293930 82944 1430848 1347904 2969 (by decide) (by decide)
      (by decide) b293930) ok99 a ha hc n h1 h2

end High1042Glue
end
