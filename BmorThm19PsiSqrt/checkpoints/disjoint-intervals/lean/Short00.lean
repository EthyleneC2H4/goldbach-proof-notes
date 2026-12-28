import Weave
import Conjectures.Goldbach.BmorPsiPerQSmall.State00

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n2048 : Final (firstRun c3v2 (V00.headD []) 0 2048 initial) :=
  ⟨0x7262017a07,0x7264c1e08a,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n4096 : Final (firstRun c3v2 (V00.headD []) 2048 2048 start3v2n2048.out) :=
  ⟨0xe4f2d3d034,0xe4f65596b1,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n6144 : Final (firstRun c3v2 (V00.headD []) 4096 2048 start3v2n4096.out) :=
  ⟨0x157556536c7,0x1575961de71,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n8192 : Final (firstRun c3v2 (V00.headD []) 6144 2048 start3v2n6144.out) :=
  ⟨0x1c9e9ebd335,0x1c9ee464234,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n10240 : Final (firstRun c3v2 (V00.headD []) 8192 2048 start3v2n8192.out) :=
  ⟨0x23c34eb786f,0x23c399356b9,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n12288 : Final (firstRun c3v2 (V00.headD []) 10240 2048 start3v2n10240.out) :=
  ⟨0x2ae8ac21464,0x2ae8fad35fd,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n14336 : Final (firstRun c3v2 (V00.headD []) 12288 2048 start3v2n12288.out) :=
  ⟨0x3214191eedb,0x32146b97b46,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start3v2n16384 : Final (firstRun c3v2 (V00.headD []) 14336 2048 start3v2n14336.out) :=
  ⟨0x3937561e27d,0x3937ac06da6,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n2048 : Final (firstRun c4v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x1016bf4d39800000000008093dfdc85,0x10172637ade0000000000809715d640,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n4096 : Final (firstRun c4v1 (V00.headD []) 2048 2048 start4v1n2048.out) :=
  ⟨0x20313777d34000000000101284063ae,0x2031b9887a60000000001012c4f352f,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n6144 : Final (firstRun c4v1 (V00.headD []) 4096 2048 start4v1n4096.out) :=
  ⟨0x304a01e0f68000000000181ec3e316b,0x304a952b6c8000000000181f0d6cae2,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n8192 : Final (firstRun c4v1 (V00.headD []) 6144 2048 start4v1n6144.out) :=
  ⟨0x405947dcd02000000000202ad37de4b,0x4059e83af82000000000202b2394da7,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n10240 : Final (firstRun c4v1 (V00.headD []) 8192 2048 start4v1n8192.out) :=
  ⟨0x5076a01fa340000000002833120cf06,0x50774b595a40000000002833678d43e,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n12288 : Final (firstRun c4v1 (V00.headD []) 10240 2048 start4v1n10240.out) :=
  ⟨0x608b4ea9d92000000000303e5944364,0x608c034acde000000000303eb378af2,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n14336 : Final (firstRun c4v1 (V00.headD []) 12288 2048 start4v1n12288.out) :=
  ⟨0x70a6a54e2380000000003849b81097a,0x70a7625d24e000000000384a167af1c,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start4v1n14564 : Final (firstRun c4v1 (V00.headD []) 14336 228 start4v1n14336.out) :=
  ⟨0x72751df30ce000000000392bddce22d,0x7275dbe771c000000000392c3ca8af3,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v1n2048 : Final (firstRun c5v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x72498ca864,0x724cf0b6ac,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v1n4096 : Final (firstRun c5v1 (V00.headD []) 2048 2048 start5v1n2048.out) :=
  ⟨0xe4c37a5a4b,0xe4c79cfed2,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v1n6144 : Final (firstRun c5v1 (V00.headD []) 4096 2048 start5v1n4096.out) :=
  ⟨0x156f9ec944f,0x156fe868921,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v1n8192 : Final (firstRun c5v1 (V00.headD []) 6144 2048 start5v1n6144.out) :=
  ⟨0x1c98ff5f01b,0x1c994eaa36e,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v2n2048 : Final (firstRun c5v2 (V00.headD []) 0 2048 initial) :=
  ⟨0x72769ed590,0x727a03bdcb,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v2n4096 : Final (firstRun c5v2 (V00.headD []) 2048 2048 start5v2n2048.out) :=
  ⟨0xe4c767819c,0xe4cb8aaa3a,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v2n6144 : Final (firstRun c5v2 (V00.headD []) 4096 2048 start5v2n4096.out) :=
  ⟨0x15716b044e0,0x1571b4af0ca,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v2n8192 : Final (firstRun c5v2 (V00.headD []) 6144 2048 start5v2n6144.out) :=
  ⟨0x1c9ba498bb1,0x1c9bf3f0612,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v3n2048 : Final (firstRun c5v3 (V00.headD []) 0 2048 initial) :=
  ⟨0x726517a1bb,0x72687b8fd7,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v3n4096 : Final (firstRun c5v3 (V00.headD []) 2048 2048 start5v3n2048.out) :=
  ⟨0xe4d7257adf,0xe4db47ed99,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v3n6144 : Final (firstRun c5v3 (V00.headD []) 4096 2048 start5v3n4096.out) :=
  ⟨0x1575bdbd590,0x1576075f527,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v3n8192 : Final (firstRun c5v3 (V00.headD []) 6144 2048 start5v3n6144.out) :=
  ⟨0x1c9ba154733,0x1c9bf09f347,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v4n2048 : Final (firstRun c5v4 (V00.headD []) 0 2048 initial) :=
  ⟨0x7265aad26d,0x72690db6db,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v4n4096 : Final (firstRun c5v4 (V00.headD []) 2048 2048 start5v4n2048.out) :=
  ⟨0xe4a8257eda,0xe4ac4677af,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v4n6144 : Final (firstRun c5v4 (V00.headD []) 4096 2048 start5v4n4096.out) :=
  ⟨0x15730fb677f,0x15735940be6,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start5v4n8192 : Final (firstRun c5v4 (V00.headD []) 6144 2048 start5v4n6144.out) :=
  ⟨0x1c95e7ac18b,0x1c9636dd4a7,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start7v0n2048 : Final (firstRun c7v0 (V00.headD []) 0 2048 initial) :=
  ⟨0x856b26f1200000008563d2b443000000856c2dbd16000000856c6c0ec2000000855ca64e650000008569dc68ac0000000000000000,0x856fb6e0f30000008568609f3d0000008570bb97750000008570fbc0660000008561331087000000856e6aa6570000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start7v0n4096 : Final (firstRun c7v0 (V00.headD []) 2048 2048 start7v0n2048.out) :=
  ⟨0x10ae7ae257f0000010b3c668e4e0000010abc77f1260000010b32539f210000010ac60766800000010ac1ec86a80000000000000000,0x10aed1783a00000010b41ce4b6f0000010ac1ded4790000010b37bd23a40000010acb6d70b80000010ac753e8520000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start7v0n4682 : Final (firstRun c7v0 (V00.headD []) 4096 586 start7v0n4096.out) :=
  ⟨0x1311fca2454000001314578094f00000130d3d10f0c000001315116515200000130d78b7d1a00000130fa4090d30000000000000000,0x131255f59fb000001314b0b674500000130d963a1a10000013156ab8eaa00000130dd1d31e000000130ffd3c7470000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start8v1n2048 : Final (firstRun c8v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x405df52ad38000000000202f4fc449400000000010197d49bd800000000008069196a9a,0x405fed1ccb000000000020304c559ac0000000001019fb758c40000000000806d051b67,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start8v1n4096 : Final (firstRun c8v1 (V00.headD []) 2048 2048 start8v1n2048.out) :=
  ⟨0x80aa0acf2280000000004063c8fc514000000000202e7cc7a680000000001011bd03953,0x80ac6d5d4780000000004064faecc88000000000202f159c7d600000000010120914024,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start8v1n6144 : Final (firstRun c8v1 (V00.headD []) 4096 2048 start8v1n4096.out) :=
  ⟨0xc127f5c348800000000060915bfed040000000003041023da540000000001819dabae03,0xc12a9b584080000000006092af5dc880000000003041abc696a000000000181a2f2402c,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start8v1n7282 : Final (firstRun c8v1 (V00.headD []) 6144 1138 start8v1n6144.out) :=
  ⟨0xe4f0ac828100000000007275ed0579c0000000003938a11c47a0000000001c8e39a6c70,0xe4f36fa3d0000000000072774f2b3480000000003939520c8260000000001c8e91bd9e9,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v1n2048 : Final (firstRun c9v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x72489640370000007236e0e33e00000072535f89d3,0x724c58297d000000723aa3afbd000000725721cfaa,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v1n4096 : Final (firstRun c9v1 (V00.headD []) 2048 2048 start9v1n2048.out) :=
  ⟨0xe49f759a93000000e4d76c9a21000000e49bd1796d,0xe4a3f311e4000000e4dbeb4a71000000e4a04f0583,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v1n5462 : Final (firstRun c9v1 (V00.headD []) 4096 1366 start9v1n4096.out) :=
  ⟨0x13113660202000001310497772700000130d5721500,0x131183603da0000013109685e2300000130da41ec78,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v2n2048 : Final (firstRun c9v2 (V00.headD []) 0 2048 initial) :=
  ⟨0x726c344c200000007291b7f0950000007253d02554,0x726ff8a54000000072957e33510000007257947371,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v2n4096 : Final (firstRun c9v2 (V00.headD []) 2048 2048 start9v2n2048.out) :=
  ⟨0xe5103acc72000000e4c0c3c532000000e4b57851d9,0xe514bafd71000000e4c54523db000000e4b9f8436c,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start9v2n5462 : Final (firstRun c9v2 (V00.headD []) 4096 1366 start9v2n4096.out) :=
  ⟨0x131457b06ef000001314449071300000130e710a86d,0x1314a4d7b3b00000131491d06ef00000130ebe2e6dd,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start11v0n2048 : Final (firstRun c11v0 (V00.headD []) 0 2048 initial) :=
  ⟨0x7d888c7cce0000007e027e91470000007dbe598d360000007db9bfb9920000007ddefe2ac70000007e08d514960000007dcfc087b30000007dc766a4ab0000007dbce5b2b50000007e1f0ab3cd0000000000000000,0x7d8d4a12e60000007e073aaf8d0000007dc3156adb0000007dbe7d53820000007de3bcbaeb0000007e0d9704df0000007dd483c8ec0000007dcc27e6090000007dc1a70fdf0000007e23c831070000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start11v0n2979 : Final (firstRun c11v0 (V00.headD []) 2048 931 start11v0n2048.out) :=
  ⟨0xb6f103b638000000b712c62841000000b7314cd004000000b6dbe829ae000000b6e5c6e1f5000000b716e19f6b000000b7297235af000000b7022a8820000000b6f03759aa000000b72965fb5d0000000000000000,0xb6f62ca776000000b717ed003e000000b736741649000000b6e110814a000000b6eaf00347000000b71c0e3330000000b72ea0adea000000b70756c86f000000b6f563a673000000b72e8e14d60000000000000000,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v1n2048 : Final (firstRun c12v1 (V00.headD []) 0 2048 initial) :=
  ⟨0x18285f1b3740000000000c0ba68b4b7,0x18293048d660000000000c0c0ed116d,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v1n4096 : Final (firstRun c12v1 (V00.headD []) 2048 2048 start12v1n2048.out) :=
  ⟨0x303f9875220000000000181b642476b,0x304090ecb80000000000181be014ea5,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def start12v1n4855 : Final (firstRun c12v1 (V00.headD []) 4096 759 start12v1n4096.out) :=
  ⟨0x3937306d6dc0000000001c933108691,0x393833087da0000000001c93b2060b6,by decide +kernel⟩

end
end G018Weave
