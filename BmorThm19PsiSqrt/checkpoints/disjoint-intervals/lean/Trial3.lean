import Weave
import Conjectures.Goldbach.BmorPsiPerQSmall.State00

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n2048 : Final (firstRun c3v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x7234cab746,0x723788d2df,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n4096 : Final (firstRun c3v1 (V00.headD []) 2048 2048 start3v1n2048.out) :=
  ⟨0xe49b61034d,0xe49ee03163,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n6144 : Final (firstRun c3v1 (V00.headD []) 4096 2048 start3v1n4096.out) :=
  ⟨0x156d67c168f,0x156da760658,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n8192 : Final (firstRun c3v1 (V00.headD []) 6144 2048 start3v1n6144.out) :=
  ⟨0x1c9242c06af,0x1c928838b36,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n10240 : Final (firstRun c3v1 (V00.headD []) 8192 2048 start3v1n8192.out) :=
  ⟨0x23be0e5b5cd,0x23be58af9a8,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n12288 : Final (firstRun c3v1 (V00.headD []) 10240 2048 start3v1n10240.out) :=
  ⟨0x2ae16fb46ef,0x2ae1be3bd69,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n14336 : Final (firstRun c3v1 (V00.headD []) 12288 2048 start3v1n12288.out) :=
  ⟨0x320645b7a8e,0x32069802340,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v1n16384 : Final (firstRun c3v1 (V00.headD []) 14336 2048 start3v1n14336.out) :=
  ⟨0x392f1f8e65e,0x392f754b827,by decide +kernel⟩

end
end G018Weave
