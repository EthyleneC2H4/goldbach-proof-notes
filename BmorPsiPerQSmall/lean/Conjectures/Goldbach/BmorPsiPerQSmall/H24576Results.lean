import Conjectures.Goldbach.BmorPsiPerQSmall.HBase
import Conjectures.Goldbach.BmorPsiPerQSmall.H24576Shared

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/

noncomputable section
namespace High1042Glue
open High1042Engine

def cfg55 : ModCfg21 := ⟨55,0,18,[4],5,[12,6],312018,76032,1671522,1595490,102115,8022419605200,200560490130,[5,11],[13,29,31],[(2,28),(3,37),(7,8),(13,17),(17,13),(19,29),(23,12),(29,19),(31,16)],183867420,16,131,0,1000000000000,614408,679061,614400,21554,15,7815,[(1,21551)]⟩
def groups55 : List ℕ := [0,1,2,3]
def slots55 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok55 : verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks cfg55 groups55 slots55 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high55 (a n : ℕ) (ha : a < 55) (hc : a.Coprime 55) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 55 a n - (n:ℝ)/(Nat.totient 55:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg55) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles
    bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok
    (periodOK_of_inv_univ_of_bounds 55 312018 76032 1671522 1595490 102115 (by decide) (by decide)
      (by decide) b312018) ok55 a ha hc n h1 h2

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

def cfg57 : ModCfg21 := ⟨57,18,19,[2],9,[20,2],170170,46080,755880,709800,122403,7220177644680,200560490130,[3,19],[23,29,31],[(2,29),(5,23),(7,49),(11,26),(13,22),(17,47),(23,5),(29,2),(31,46)],86170320,17,112,0,1000000000000,614408,679061,614400,21554,15,7815,[(1,21551)]⟩
def groups57 : List ℕ := [4,5,6]
def slots57 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok57 : verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks cfg57 groups57 slots57 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high57 (a n : ℕ) (ha : a < 57) (hc : a.Coprime 57) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 57 a n - (n:ℝ)/(Nat.totient 57:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg57) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles
    bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok
    (periodOK_of_inv_univ_of_bounds 57 170170 46080 755880 709800 122403 (by decide) (by decide)
      (by decide) b170170) ok57 a ha hc n h1 h2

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

def cfg63 : ModCfg21 := ⟨63,37,21,[2,3],3,[8,4,5],111826,42240,429044,386804,110051,7220177644680,200560490130,[3,7],[5,19,29,31],[(2,32),(5,38),(11,23),(13,34),(17,26),(19,10),(23,11),(29,50),(31,61)],54059544,10,174,0,1000000000000,614408,679061,614400,21554,15,7815,[(1,21551)]⟩
def groups63 : List ℕ := [7,8,9]
def slots63 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok63 : verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks cfg63 groups63 slots63 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high63 (a n : ℕ) (ha : a < 63) (hc : a.Coprime 63) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 63 a n - (n:ℝ)/(Nat.totient 63:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg63) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles
    bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok
    (periodOK_of_inv_univ_of_bounds 63 111826 42240 429044 386804 110051 (by decide) (by decide)
      (by decide) b111826) ok63 a ha hc n h1 h2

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

def cfg75 : ModCfg21 := ⟨75,58,25,[2],10,[26,37],782782,253440,4164974,3911534,333987,8022419605200,200560490130,[3,5],[19,29,31],[(2,38),(7,43),(11,41),(13,52),(17,53),(19,4),(23,62),(29,44),(31,46)],624746100,10,124,0,1000000000000,614408,679061,614400,21554,15,7815,[(1,21551)]⟩
def groups75 : List ℕ := [10,11,12,13]
def slots75 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,0),(3,1),(3,2),(3,3)]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem ok75 : verifyModFromBank21Q_21 bkt_24576_cfg bkt_24576_dlog bkt_24576_ewin.1 bkt_24576_banks cfg75 groups75 slots75 = true :=
  by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem high75 (a n : ℕ) (ha : a < 75) (hc : a.Coprime 75) (h1 : 100000000000 < n) (h2 : n < 1000000000000) :
    |High1042Core.Grid.psi 75 a n - (n:ℝ)/(Nat.totient 75:ℝ)| + (0:ℝ) ≤ (n:ℝ)/(1042*Real.log (n:ℝ)) :=
  verifyModFromBank21Q_21_sound (m:=cfg75) bkt_24576_meta bkt_24576_micro bkt_24576_tileUnit_eq bkt_24576_tiles
    bkt_24576_dlog_eq bkt_24576_ewin.2 bkt_24576_chunks_ok
    (periodOK_of_inv_univ_of_bounds 75 782782 253440 4164974 3911534 333987 (by decide) (by decide)
      (by decide) b782782) ok75 a ha hc n h1 h2

end High1042Glue
end
