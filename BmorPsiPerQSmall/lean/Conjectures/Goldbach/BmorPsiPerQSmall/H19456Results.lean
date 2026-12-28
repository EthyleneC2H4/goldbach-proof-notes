import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.H19456Shared

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg53 : ModCfg21 := ⟨53,0,18,[],26,[2],510510,92160,2776560,2684400,327497,10629705976890,10629705976890,[],[19,23,29,31],[(2,27),(3,18),(5,32),(7,38),(11,29),(13,49),(17,25),(19,14),(23,30),(29,11),(31,12)],294315360,25,258,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups53 : List ℕ := [0,1,2,3,4]
def slots53 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok53 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg53 groups53 slots53 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high53 (a n : ℕ) (ha : a < 53) (hc : a.Coprime 53) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 53 a n - (n:ℝ)/(Nat.totient 53:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg53) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 53 510510 92160 2776560 2684400 327497 (by decide) (by decide)
      (by decide) b510510) ok53 a ha hc n h1 h2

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

def cfg59 : ModCfg21 := ⟨59,18,20,[],29,[2],510510,92160,2776560,2684400,60569,11833068917670,11833068917670,[],[19,23,29,31],[(2,30),(3,20),(5,12),(7,17),(11,43),(13,50),(17,7),(19,28),(23,18),(29,57),(31,40)],327634080,16,249,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups59 : List ℕ := [5,6,7,8,9]
def slots59 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok59 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg59 groups59 slots59 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high59 (a n : ℕ) (ha : a < 59) (hc : a.Coprime 59) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 59 a n - (n:ℝ)/(Nat.totient 59:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg59) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 59 510510 92160 2776560 2684400 60569 (by decide) (by decide)
      (by decide) b510510) ok59 a ha hc n h1 h2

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

def cfg61 : ModCfg21 := ⟨61,38,20,[],30,[2],510510,92160,2776560,2684400,502141,12234189897930,12234189897930,[],[19,23,29,31],[(2,31),(3,41),(5,49),(7,35),(11,50),(13,47),(17,18),(19,45),(23,8),(29,40),(31,2)],338740320,12,245,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups61 : List ℕ := [10,11,12,13,14]
def slots61 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok61 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg61 groups61 slots61 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high61 (a n : ℕ) (ha : a < 61) (hc : a.Coprime 61) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 61 a n - (n:ℝ)/(Nat.totient 61:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg61) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 61 510510 92160 2776560 2684400 502141 (by decide) (by decide)
      (by decide) b510510) ok61 a ha hc n h1 h2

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

def cfg65 : ModCfg21 := ⟨65,58,22,[4],6,[8,3],312018,76032,1671522,1595490,86405,9626903526240,200560490130,[5,13],[11,29,31],[(2,33),(3,22),(7,28),(11,6),(17,23),(19,24),(23,17),(29,9),(31,21)],217297860,12,127,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups65 : List ℕ := [15,16,17,18]
def slots65 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok65 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg65 groups65 slots65 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high65 (a n : ℕ) (ha : a < 65) (hc : a.Coprime 65) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 65 a n - (n:ℝ)/(Nat.totient 65:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg65) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 65 312018 76032 1671522 1595490 86405 (by decide) (by decide)
      (by decide) b312018) ok65 a ha hc n h1 h2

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

def cfg69 : ModCfg21 := ⟨69,80,23,[2],11,[22,2],170170,46080,755880,709800,138109,8824661565720,200560490130,[3,23],[19,29,31],[(2,35),(5,14),(7,10),(11,44),(13,16),(17,65),(19,40),(29,50),(31,49)],104311440,11,106,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups69 : List ℕ := [19,20,21,22]
def slots69 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok69 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg69 groups69 slots69 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high69 (a n : ℕ) (ha : a < 69) (hc : a.Coprime 69) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 69 a n - (n:ℝ)/(Nat.totient 69:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg69) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 69 170170 46080 755880 709800 138109 (by decide) (by decide)
      (by decide) b170170) ok69 a ha hc n h1 h2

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

def cfg81 : ModCfg21 := ⟨81,103,27,[],27,[77],190190,51840,830070,778230,93921,10830266467020,200560490130,[3],[17,23,29,31],[(2,41),(5,65),(7,58),(11,59),(13,25),(17,62),(19,64),(23,74),(29,14),(31,34)],134471340,10,197,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups81 : List ℕ := [23,24,25,26,27]
def slots81 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok81 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg81 groups81 slots81 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high81 (a n : ℕ) (ha : a < 81) (hc : a.Coprime 81) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 81 a n - (n:ℝ)/(Nat.totient 81:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg81) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 81 190190 51840 830070 778230 93921 (by decide) (by decide)
      (by decide) b190190) ok81 a ha hc n h1 h2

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

def cfg105 : ModCfg21 := ⟨105,130,35,[2,2],6,[76,71,37],111826,42240,429044,386804,110761,9626903526240,200560490130,[3,5,7],[19,29,31],[(2,53),(11,86),(13,97),(17,68),(19,94),(23,32),(29,29),(31,61)],90099240,11,93,0,1000000000000,486408,537591,486400,17064,15,7815,[(1,17061)]⟩
def groups105 : List ℕ := [28,29,30,31]
def slots105 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok105 : verifyModFromBank21Q_21 bkt_19456_cfg bkt_19456_dlog bkt_19456_ewin.1 bkt_19456_banks cfg105 groups105 slots105 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high105 (a n : ℕ) (ha : a < 105) (hc : a.Coprime 105) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 105 a n - (n:ℝ)/(Nat.totient 105:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg105) bkt_19456_meta bkt_19456_micro bkt_19456_tileUnit_eq bkt_19456_tiles
    bkt_19456_dlog_eq bkt_19456_ewin.2 bkt_19456_chunks_ok
    (periodOK_of_inv_univ_of_bounds 105 111826 42240 429044 386804 110761 (by decide) (by decide)
      (by decide) b111826) ok105 a ha hc n h1 h2

end High1042Glue
end
