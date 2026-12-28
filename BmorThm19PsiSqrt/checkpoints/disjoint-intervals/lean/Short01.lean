import Weave
import Conjectures.Goldbach.BmorPsiPerQSmall.State00

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v5n2048 : Final (firstRun c12v5 (V00.headD []) 0 2048 initial) :=
  ⟨0x18211aa90580000000000c12d98535e,0x1821ec08f8e0000000000c134235a09,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v5n4096 : Final (firstRun c12v5 (V00.headD []) 2048 2048 start12v5n2048.out) :=
  ⟨0x304b176d8e20000000001822a5fc357,0x304c1032fa000000000018232258eb2,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v5n4855 : Final (firstRun c12v5 (V00.headD []) 4096 759 start12v5n4096.out) :=
  ⟨0x393d4948dae0000000001c985aea188,0x393e4c2b7ae0000000001c98dc52191,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start13v0n2048 : Final (firstRun c13v0 (V00.headD []) 0 2048 initial) :=
  ⟨0x7bce00c16e0000007bbf6e745d0000007c12402a7d0000007bc1509c6f0000007bfc437c5e0000007bc0cf2a1d0000007c20d0ac280000007bbe3b54980000007bf4e4e10e0000007bdb8ff7480000007c0edc42620000007bf5139cbc0000000000000000,0x7bd2d349050000007bc449e52b0000007c17153d220000007bc62304e80000007c0119e84c0000007bc5a39f330000007c25aa760e0000007bc3111c490000007bf9baee1f0000007be0662dbc0000007c13b32bb50000007bf9e93db40000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start13v0n2521 : Final (firstRun c13v0 (V00.headD []) 2048 473 start13v0n2048.out) :=
  ⟨0x9866e261ca00000098a94da6e00000009877d089b500000098aa98285b000000986bd4a4f7000000985f992fbe00000098a920411c000000989c53aaf90000009864b98ef9000000984d0cbed500000098bf9a9217000000989960a86f0000000000000000,0x986bee7d6600000098ae634de3000000987cdeb82800000098afa4ba900000009870e44dd70000009864a73c7200000098ae336fd400000098a16381cb0000009869c8d0ff00000098521c358100000098c4ab3566000000989e6fee060000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v1n2048 : Final (firstRun c15v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x725cfa8c34,0x7260ff772a,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v1n4096 : Final (firstRun c15v1 (V00.headD []) 2048 2048 start15v1n2048.out) :=
  ⟨0xe4a0a9d4c5,0xe4a56793f8,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v2n2048 : Final (firstRun c15v2 (V00.headD []) 0 2048 initial) :=
  ⟨0x72831ac980,0x72872206c5,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v2n4096 : Final (firstRun c15v2 (V00.headD []) 2048 2048 start15v2n2048.out) :=
  ⟨0xe4d734c0cd,0xe4dbf4f529,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v4n2048 : Final (firstRun c15v4 (V00.headD []) 0 2048 initial) :=
  ⟨0x7217d31a68,0x721bd5e828,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v4n4096 : Final (firstRun c15v4 (V00.headD []) 2048 2048 start15v4n2048.out) :=
  ⟨0xe49e3dbb1c,0xe4a2f9e63e,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v7n2048 : Final (firstRun c15v7 (V00.headD []) 0 2048 initial) :=
  ⟨0x72425555fe,0x72465dbfc7,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v7n4096 : Final (firstRun c15v7 (V00.headD []) 2048 2048 start15v7n2048.out) :=
  ⟨0xe4e0cd4507,0xe4e58f4c55,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v8n2048 : Final (firstRun c15v8 (V00.headD []) 0 2048 initial) :=
  ⟨0x726e055e76,0x72720d6380,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v8n4096 : Final (firstRun c15v8 (V00.headD []) 2048 2048 start15v8n2048.out) :=
  ⟨0xe4ec5a17dd,0xe4f11b6467,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v11n2048 : Final (firstRun c15v11 (V00.headD []) 0 2048 initial) :=
  ⟨0x72648a26c5,0x726893d89a,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v11n4096 : Final (firstRun c15v11 (V00.headD []) 2048 2048 start15v11n2048.out) :=
  ⟨0xe4ed06779b,0xe4f1c96bde,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v13n2048 : Final (firstRun c15v13 (V00.headD []) 0 2048 initial) :=
  ⟨0x72672aa693,0x726b30d775,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v13n4096 : Final (firstRun c15v13 (V00.headD []) 2048 2048 start15v13n2048.out) :=
  ⟨0xe4cb7556bb,0xe4d034a838,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v14n2048 : Final (firstRun c15v14 (V00.headD []) 0 2048 initial) :=
  ⟨0x728e5bd00a,0x7292645086,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start15v14n4096 : Final (firstRun c15v14 (V00.headD []) 2048 2048 start15v14n2048.out) :=
  ⟨0xe4bdf69114,0xe4c2b7e68f,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start16v1n2048 : Final (firstRun c16v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x404661416f0000000000202ae752e7000000000010174c7534000000000008083c570e40000000000406284cac6800000000020384fa888c0000000001016e79404a00000000008095c74823,0x4048b4dbaa8000000000202c112a9780000000001017e1756080000000000808866761600000000004064d7ce30000000000020397a6e2c000000000010177c9bcfc0000000000809a6b5526,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start16v1n3641 : Final (firstRun c16v1 (V00.headD []) 2048 1593 start16v1n2048.out) :=
  ⟨0x726881053c0000000000393e25a66380000000001c9f75573740000000000e473658f5200000000007286e1465a8000000000393722b08240000000001c98d9b50fe0000000000e46da700e7,0x726b2a423a0000000000393f7a50c800000000001ca01fbd0820000000000e478b159da0000000000728989f1658000000000393878236f00000000001c998418c5e0000000000e472f58846,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start17v0n1928 : Final (firstRun c17v0 (V00.headD []) 0 1928 initial) :=
  ⟨0x7217c2f02c00000072304ada5b00000072774870fa000000728818dad4000000727d77788400000072aca0fe14000000729b7095a0000000721b385bc0000000729687e5f8000000727a0def2d0000007258462366000000723684b99e000000723e7916980000007269160b3e00000072662c7080000000726fde0a4b0000000000000000,0x721cb093a7000000723530b1e7000000727c372e3c000000728d0f2345000000728268daf100000072b19522c100000072a0641a7d00000072202633e4000000729b760ff2000000727f004ff1000000725d31daac000000723b6daa4d0000007243634042000000726e074cae000000726b1a7f310000007274caf8a10000000000000000,by decide +kernel⟩

end
end G018Weave
