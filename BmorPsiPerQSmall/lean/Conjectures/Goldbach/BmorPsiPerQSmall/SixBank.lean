import Conjectures.Goldbach.BmorPsiPerQSmall.SixCells

/- Adaptation of CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
   lean/Conjectures/Cuts/Task10797a62cd6af1a82d2f6e56 at 9222c56ac1e84a1a0962626ceab6ed5ad2910d86.
   G018 (OpenAI GPT-6, Codex) changed namespace and local imports.
   Integer comparison denominator 1042 and lower endpoint 10^11 for the strengthened estimate.
   All proofs rechecked locally before use. -/
noncomputable section
namespace High1042Glue
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_0_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 462 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_0_isSome : bkt_32768_ch_0_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_1_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 494 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_1_isSome : bkt_32768_ch_1_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_2_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 526 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_2_isSome : bkt_32768_ch_2_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_3_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 558 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_3_isSome : bkt_32768_ch_3_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_4_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 590 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_4_isSome : bkt_32768_ch_4_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_5_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 622 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_5_isSome : bkt_32768_ch_5_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_6_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 654 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_6_isSome : bkt_32768_ch_6_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_7_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 686 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_7_isSome : bkt_32768_ch_7_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_8_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 718 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_8_isSome : bkt_32768_ch_8_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_9_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 750 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_9_isSome : bkt_32768_ch_9_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_10_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 782 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_10_isSome : bkt_32768_ch_10_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_11_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 814 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_11_isSome : bkt_32768_ch_11_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_12_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 846 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_12_isSome : bkt_32768_ch_12_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_13_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 878 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_13_isSome : bkt_32768_ch_13_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_14_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 910 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_14_isSome : bkt_32768_ch_14_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_15_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 942 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_15_isSome : bkt_32768_ch_15_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_16_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 974 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_16_isSome : bkt_32768_ch_16_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_17_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1006 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_17_isSome : bkt_32768_ch_17_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_18_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1038 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_18_isSome : bkt_32768_ch_18_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_19_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1070 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_19_isSome : bkt_32768_ch_19_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_20_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1102 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_20_isSome : bkt_32768_ch_20_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_21_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1134 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_21_isSome : bkt_32768_ch_21_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_22_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1166 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_22_isSome : bkt_32768_ch_22_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_23_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1198 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_23_isSome : bkt_32768_ch_23_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_24_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1230 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_24_isSome : bkt_32768_ch_24_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_25_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1262 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_25_isSome : bkt_32768_ch_25_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_26_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1294 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_26_isSome : bkt_32768_ch_26_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_27_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1326 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_27_isSome : bkt_32768_ch_27_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_28_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1358 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_28_isSome : bkt_32768_ch_28_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_29_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1390 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_29_isSome : bkt_32768_ch_29_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_30_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1422 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_30_isSome : bkt_32768_ch_30_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_31_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1454 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_31_isSome : bkt_32768_ch_31_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_32_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1486 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_32_isSome : bkt_32768_ch_32_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_33_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1518 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_33_isSome : bkt_32768_ch_33_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_34_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1550 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_34_isSome : bkt_32768_ch_34_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_35_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1582 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_35_isSome : bkt_32768_ch_35_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_36_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1614 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_36_isSome : bkt_32768_ch_36_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_37_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1646 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_37_isSome : bkt_32768_ch_37_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_38_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1678 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_38_isSome : bkt_32768_ch_38_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_39_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1710 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_39_isSome : bkt_32768_ch_39_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_40_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1742 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_40_isSome : bkt_32768_ch_40_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_41_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1774 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_41_isSome : bkt_32768_ch_41_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_42_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1806 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_42_isSome : bkt_32768_ch_42_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_43_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1838 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_43_isSome : bkt_32768_ch_43_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_44_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1870 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_44_isSome : bkt_32768_ch_44_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_45_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1902 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_45_isSome : bkt_32768_ch_45_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_46_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1934 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_46_isSome : bkt_32768_ch_46_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_47_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1966 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_47_isSome : bkt_32768_ch_47_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_48_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 1998 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_48_isSome : bkt_32768_ch_48_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_49_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2030 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_49_isSome : bkt_32768_ch_49_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_50_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2062 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_50_isSome : bkt_32768_ch_50_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_51_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2094 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_51_isSome : bkt_32768_ch_51_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_52_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2126 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_52_isSome : bkt_32768_ch_52_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_53_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2158 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_53_isSome : bkt_32768_ch_53_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_54_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2190 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_54_isSome : bkt_32768_ch_54_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_55_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2222 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_55_isSome : bkt_32768_ch_55_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_56_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2254 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_56_isSome : bkt_32768_ch_56_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_57_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2286 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_57_isSome : bkt_32768_ch_57_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_58_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2318 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_58_isSome : bkt_32768_ch_58_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_59_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2350 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_59_isSome : bkt_32768_ch_59_opt.1.isSome = true := rfl
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def bkt_32768_ch_60_opt : Subtype (fun v : Option (List (ℕ × ℕ × ℕ × ℕ)) => v = High1042Engine.evalChunkPack21Q bkt_32768_ps 3908 32 5 bkt_32768_cfg.loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1) ((Nat.sub (Nat.shiftLeft 1 224) 1) * High1042Core.Edges.repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * High1042Core.Edges.repFast) bkt_32768_tileUnit 5 2382 1 bkt_32768_cfg.groups) := by
  refine Subtype.mk ?v ?h; case h => reduce; rfl
theorem bkt_32768_ch_60_isSome : bkt_32768_ch_60_opt.1.isSome = true := rfl
def bkt_32768_banks : List (List (ℕ × ℕ × ℕ × ℕ)) := [bkt_32768_ch_0_opt.1.getD [], bkt_32768_ch_1_opt.1.getD [], bkt_32768_ch_2_opt.1.getD [], bkt_32768_ch_3_opt.1.getD [], bkt_32768_ch_4_opt.1.getD [], bkt_32768_ch_5_opt.1.getD [], bkt_32768_ch_6_opt.1.getD [], bkt_32768_ch_7_opt.1.getD [], bkt_32768_ch_8_opt.1.getD [], bkt_32768_ch_9_opt.1.getD [], bkt_32768_ch_10_opt.1.getD [], bkt_32768_ch_11_opt.1.getD [], bkt_32768_ch_12_opt.1.getD [], bkt_32768_ch_13_opt.1.getD [], bkt_32768_ch_14_opt.1.getD [], bkt_32768_ch_15_opt.1.getD [], bkt_32768_ch_16_opt.1.getD [], bkt_32768_ch_17_opt.1.getD [], bkt_32768_ch_18_opt.1.getD [], bkt_32768_ch_19_opt.1.getD [], bkt_32768_ch_20_opt.1.getD [], bkt_32768_ch_21_opt.1.getD [], bkt_32768_ch_22_opt.1.getD [], bkt_32768_ch_23_opt.1.getD [], bkt_32768_ch_24_opt.1.getD [], bkt_32768_ch_25_opt.1.getD [], bkt_32768_ch_26_opt.1.getD [], bkt_32768_ch_27_opt.1.getD [], bkt_32768_ch_28_opt.1.getD [], bkt_32768_ch_29_opt.1.getD [], bkt_32768_ch_30_opt.1.getD [], bkt_32768_ch_31_opt.1.getD [], bkt_32768_ch_32_opt.1.getD [], bkt_32768_ch_33_opt.1.getD [], bkt_32768_ch_34_opt.1.getD [], bkt_32768_ch_35_opt.1.getD [], bkt_32768_ch_36_opt.1.getD [], bkt_32768_ch_37_opt.1.getD [], bkt_32768_ch_38_opt.1.getD [], bkt_32768_ch_39_opt.1.getD [], bkt_32768_ch_40_opt.1.getD [], bkt_32768_ch_41_opt.1.getD [], bkt_32768_ch_42_opt.1.getD [], bkt_32768_ch_43_opt.1.getD [], bkt_32768_ch_44_opt.1.getD [], bkt_32768_ch_45_opt.1.getD [], bkt_32768_ch_46_opt.1.getD [], bkt_32768_ch_47_opt.1.getD [], bkt_32768_ch_48_opt.1.getD [], bkt_32768_ch_49_opt.1.getD [], bkt_32768_ch_50_opt.1.getD [], bkt_32768_ch_51_opt.1.getD [], bkt_32768_ch_52_opt.1.getD [], bkt_32768_ch_53_opt.1.getD [], bkt_32768_ch_54_opt.1.getD [], bkt_32768_ch_55_opt.1.getD [], bkt_32768_ch_56_opt.1.getD [], bkt_32768_ch_57_opt.1.getD [], bkt_32768_ch_58_opt.1.getD [], bkt_32768_ch_59_opt.1.getD [], bkt_32768_ch_60_opt.1.getD []]
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem bkt_32768_chunks_ok : High1042Six.ChunksEvalOk21Q bkt_32768_ps bkt_32768_cfg.maxSpan (High1042Engine.p72Of bkt_32768_cfg.n72) (High1042Engine.p72Log bkt_32768_cfg.n72) bkt_32768_cfg.loWord bkt_32768_tileUnit bkt_32768_cfg.dTile bkt_32768_cfg.groups bkt_32768_cfg.chunkMeta bkt_32768_banks :=
  (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_0_opt.2 bkt_32768_ch_0_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_1_opt.2 bkt_32768_ch_1_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_2_opt.2 bkt_32768_ch_2_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_3_opt.2 bkt_32768_ch_3_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_4_opt.2 bkt_32768_ch_4_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_5_opt.2 bkt_32768_ch_5_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_6_opt.2 bkt_32768_ch_6_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_7_opt.2 bkt_32768_ch_7_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_8_opt.2 bkt_32768_ch_8_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_9_opt.2 bkt_32768_ch_9_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_10_opt.2 bkt_32768_ch_10_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_11_opt.2 bkt_32768_ch_11_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_12_opt.2 bkt_32768_ch_12_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_13_opt.2 bkt_32768_ch_13_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_14_opt.2 bkt_32768_ch_14_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_15_opt.2 bkt_32768_ch_15_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_16_opt.2 bkt_32768_ch_16_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_17_opt.2 bkt_32768_ch_17_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_18_opt.2 bkt_32768_ch_18_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_19_opt.2 bkt_32768_ch_19_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_20_opt.2 bkt_32768_ch_20_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_21_opt.2 bkt_32768_ch_21_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_22_opt.2 bkt_32768_ch_22_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_23_opt.2 bkt_32768_ch_23_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_24_opt.2 bkt_32768_ch_24_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_25_opt.2 bkt_32768_ch_25_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_26_opt.2 bkt_32768_ch_26_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_27_opt.2 bkt_32768_ch_27_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_28_opt.2 bkt_32768_ch_28_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_29_opt.2 bkt_32768_ch_29_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_30_opt.2 bkt_32768_ch_30_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_31_opt.2 bkt_32768_ch_31_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_32_opt.2 bkt_32768_ch_32_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_33_opt.2 bkt_32768_ch_33_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_34_opt.2 bkt_32768_ch_34_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_35_opt.2 bkt_32768_ch_35_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_36_opt.2 bkt_32768_ch_36_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_37_opt.2 bkt_32768_ch_37_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_38_opt.2 bkt_32768_ch_38_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_39_opt.2 bkt_32768_ch_39_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_40_opt.2 bkt_32768_ch_40_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_41_opt.2 bkt_32768_ch_41_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_42_opt.2 bkt_32768_ch_42_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_43_opt.2 bkt_32768_ch_43_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_44_opt.2 bkt_32768_ch_44_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_45_opt.2 bkt_32768_ch_45_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_46_opt.2 bkt_32768_ch_46_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_47_opt.2 bkt_32768_ch_47_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_48_opt.2 bkt_32768_ch_48_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_49_opt.2 bkt_32768_ch_49_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_50_opt.2 bkt_32768_ch_50_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_51_opt.2 bkt_32768_ch_51_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_52_opt.2 bkt_32768_ch_52_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_53_opt.2 bkt_32768_ch_53_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_54_opt.2 bkt_32768_ch_54_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_55_opt.2 bkt_32768_ch_55_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_56_opt.2 bkt_32768_ch_56_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_57_opt.2 bkt_32768_ch_57_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_58_opt.2 bkt_32768_ch_58_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_59_opt.2 bkt_32768_ch_59_isSome) (High1042Six.ChunksEvalOk21Q.cons rfl (High1042Engine.eq_some_getD_of_opt _ _ [] bkt_32768_ch_60_opt.2 bkt_32768_ch_60_isSome) High1042Six.ChunksEvalOk21Q.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end High1042Glue
end
