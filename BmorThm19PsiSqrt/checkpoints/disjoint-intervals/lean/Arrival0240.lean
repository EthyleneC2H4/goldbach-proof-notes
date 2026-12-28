import Arrival0120
import Arc0240

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs03 : FullSheets 120 V03 := by
  unfold V03
  refine full_cons (chart 120 seeds26 (by decide) b0120_1 b0120_7 b0120_11 b0120_13 b0120_17 b0120_19 b0120_23 b0120_29).property ?_
  refine full_cons (chart 121 seeds27 (by decide) b0121_1 b0121_7 b0121_11 b0121_13 b0121_17 b0121_19 b0121_23 b0121_29).property ?_
  refine full_cons (chart 122 seeds27 (by decide) b0122_1 b0122_7 b0122_11 b0122_13 b0122_17 b0122_19 b0122_23 b0122_29).property ?_
  refine full_cons (chart 123 seeds27 (by decide) b0123_1 b0123_7 b0123_11 b0123_13 b0123_17 b0123_19 b0123_23 b0123_29).property ?_
  refine full_cons (chart 124 seeds27 (by decide) b0124_1 b0124_7 b0124_11 b0124_13 b0124_17 b0124_19 b0124_23 b0124_29).property ?_
  refine full_cons (chart 125 seeds27 (by decide) b0125_1 b0125_7 b0125_11 b0125_13 b0125_17 b0125_19 b0125_23 b0125_29).property ?_
  refine full_cons (chart 126 seeds27 (by decide) b0126_1 b0126_7 b0126_11 b0126_13 b0126_17 b0126_19 b0126_23 b0126_29).property ?_
  refine full_cons (chart 127 seeds27 (by decide) b0127_1 b0127_7 b0127_11 b0127_13 b0127_17 b0127_19 b0127_23 b0127_29).property ?_
  refine full_cons (chart 128 seeds27 (by decide) b0128_1 b0128_7 b0128_11 b0128_13 b0128_17 b0128_19 b0128_23 b0128_29).property ?_
  refine full_cons (chart 129 seeds27 (by decide) b0129_1 b0129_7 b0129_11 b0129_13 b0129_17 b0129_19 b0129_23 b0129_29).property ?_
  refine full_cons (chart 130 seeds27 (by decide) b0130_1 b0130_7 b0130_11 b0130_13 b0130_17 b0130_19 b0130_23 b0130_29).property ?_
  refine full_cons (chart 131 seeds27 (by decide) b0131_1 b0131_7 b0131_11 b0131_13 b0131_17 b0131_19 b0131_23 b0131_29).property ?_
  refine full_cons (chart 132 seeds28 (by decide) b0132_1 b0132_7 b0132_11 b0132_13 b0132_17 b0132_19 b0132_23 b0132_29).property ?_
  refine full_cons (chart 133 seeds28 (by decide) b0133_1 b0133_7 b0133_11 b0133_13 b0133_17 b0133_19 b0133_23 b0133_29).property ?_
  refine full_cons (chart 134 seeds28 (by decide) b0134_1 b0134_7 b0134_11 b0134_13 b0134_17 b0134_19 b0134_23 b0134_29).property ?_
  refine full_cons (chart 135 seeds28 (by decide) b0135_1 b0135_7 b0135_11 b0135_13 b0135_17 b0135_19 b0135_23 b0135_29).property ?_
  refine full_cons (chart 136 seeds28 (by decide) b0136_1 b0136_7 b0136_11 b0136_13 b0136_17 b0136_19 b0136_23 b0136_29).property ?_
  refine full_cons (chart 137 seeds28 (by decide) b0137_1 b0137_7 b0137_11 b0137_13 b0137_17 b0137_19 b0137_23 b0137_29).property ?_
  refine full_cons (chart 138 seeds28 (by decide) b0138_1 b0138_7 b0138_11 b0138_13 b0138_17 b0138_19 b0138_23 b0138_29).property ?_
  refine full_cons (chart 139 seeds28 (by decide) b0139_1 b0139_7 b0139_11 b0139_13 b0139_17 b0139_19 b0139_23 b0139_29).property ?_
  refine full_cons (chart 140 seeds28 (by decide) b0140_1 b0140_7 b0140_11 b0140_13 b0140_17 b0140_19 b0140_23 b0140_29).property ?_
  refine full_cons (chart 141 seeds28 (by decide) b0141_1 b0141_7 b0141_11 b0141_13 b0141_17 b0141_19 b0141_23 b0141_29).property ?_
  refine full_cons (chart 142 seeds29 (by decide) b0142_1 b0142_7 b0142_11 b0142_13 b0142_17 b0142_19 b0142_23 b0142_29).property ?_
  refine full_cons (chart 143 seeds29 (by decide) b0143_1 b0143_7 b0143_11 b0143_13 b0143_17 b0143_19 b0143_23 b0143_29).property ?_
  refine full_cons (chart 144 seeds29 (by decide) b0144_1 b0144_7 b0144_11 b0144_13 b0144_17 b0144_19 b0144_23 b0144_29).property ?_
  refine full_cons (chart 145 seeds29 (by decide) b0145_1 b0145_7 b0145_11 b0145_13 b0145_17 b0145_19 b0145_23 b0145_29).property ?_
  refine full_cons (chart 146 seeds29 (by decide) b0146_1 b0146_7 b0146_11 b0146_13 b0146_17 b0146_19 b0146_23 b0146_29).property ?_
  refine full_cons (chart 147 seeds29 (by decide) b0147_1 b0147_7 b0147_11 b0147_13 b0147_17 b0147_19 b0147_23 b0147_29).property ?_
  refine full_cons (chart 148 seeds29 (by decide) b0148_1 b0148_7 b0148_11 b0148_13 b0148_17 b0148_19 b0148_23 b0148_29).property ?_
  refine full_cons (chart 149 seeds29 (by decide) b0149_1 b0149_7 b0149_11 b0149_13 b0149_17 b0149_19 b0149_23 b0149_29).property ?_
  refine full_cons (chart 150 seeds29 (by decide) b0150_1 b0150_7 b0150_11 b0150_13 b0150_17 b0150_19 b0150_23 b0150_29).property ?_
  refine full_cons (chart 151 seeds29 (by decide) b0151_1 b0151_7 b0151_11 b0151_13 b0151_17 b0151_19 b0151_23 b0151_29).property ?_
  refine full_cons (chart 152 seeds29 (by decide) b0152_1 b0152_7 b0152_11 b0152_13 b0152_17 b0152_19 b0152_23 b0152_29).property ?_
  refine full_cons (chart 153 seeds30 (by decide) b0153_1 b0153_7 b0153_11 b0153_13 b0153_17 b0153_19 b0153_23 b0153_29).property ?_
  refine full_cons (chart 154 seeds30 (by decide) b0154_1 b0154_7 b0154_11 b0154_13 b0154_17 b0154_19 b0154_23 b0154_29).property ?_
  refine full_cons (chart 155 seeds30 (by decide) b0155_1 b0155_7 b0155_11 b0155_13 b0155_17 b0155_19 b0155_23 b0155_29).property ?_
  refine full_cons (chart 156 seeds30 (by decide) b0156_1 b0156_7 b0156_11 b0156_13 b0156_17 b0156_19 b0156_23 b0156_29).property ?_
  refine full_cons (chart 157 seeds30 (by decide) b0157_1 b0157_7 b0157_11 b0157_13 b0157_17 b0157_19 b0157_23 b0157_29).property ?_
  refine full_cons (chart 158 seeds30 (by decide) b0158_1 b0158_7 b0158_11 b0158_13 b0158_17 b0158_19 b0158_23 b0158_29).property ?_
  refine full_cons (chart 159 seeds30 (by decide) b0159_1 b0159_7 b0159_11 b0159_13 b0159_17 b0159_19 b0159_23 b0159_29).property ?_
  trivial

theorem go140 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 120 s)
    (z : Across0140 c s) : Valid c 140 z.out :=
  segment hc (take_full (drop_full runs03 0) 20) (by decide) hs z

theorem go160 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 140 s)
    (z : Across0160 c s) : Valid c 160 z.out :=
  segment hc (take_full (drop_full runs03 20) 20) (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs04 : FullSheets 160 V04 := by
  unfold V04
  refine full_cons (chart 160 seeds30 (by decide) b0160_1 b0160_7 b0160_11 b0160_13 b0160_17 b0160_19 b0160_23 b0160_29).property ?_
  refine full_cons (chart 161 seeds30 (by decide) b0161_1 b0161_7 b0161_11 b0161_13 b0161_17 b0161_19 b0161_23 b0161_29).property ?_
  refine full_cons (chart 162 seeds30 (by decide) b0162_1 b0162_7 b0162_11 b0162_13 b0162_17 b0162_19 b0162_23 b0162_29).property ?_
  refine full_cons (chart 163 seeds30 (by decide) b0163_1 b0163_7 b0163_11 b0163_13 b0163_17 b0163_19 b0163_23 b0163_29).property ?_
  refine full_cons (chart 164 seeds30 (by decide) b0164_1 b0164_7 b0164_11 b0164_13 b0164_17 b0164_19 b0164_23 b0164_29).property ?_
  refine full_cons (chart 165 seeds30 (by decide) b0165_1 b0165_7 b0165_11 b0165_13 b0165_17 b0165_19 b0165_23 b0165_29).property ?_
  refine full_cons (chart 166 seeds31 (by decide) b0166_1 b0166_7 b0166_11 b0166_13 b0166_17 b0166_19 b0166_23 b0166_29).property ?_
  refine full_cons (chart 167 seeds31 (by decide) b0167_1 b0167_7 b0167_11 b0167_13 b0167_17 b0167_19 b0167_23 b0167_29).property ?_
  refine full_cons (chart 168 seeds31 (by decide) b0168_1 b0168_7 b0168_11 b0168_13 b0168_17 b0168_19 b0168_23 b0168_29).property ?_
  refine full_cons (chart 169 seeds31 (by decide) b0169_1 b0169_7 b0169_11 b0169_13 b0169_17 b0169_19 b0169_23 b0169_29).property ?_
  refine full_cons (chart 170 seeds31 (by decide) b0170_1 b0170_7 b0170_11 b0170_13 b0170_17 b0170_19 b0170_23 b0170_29).property ?_
  refine full_cons (chart 171 seeds31 (by decide) b0171_1 b0171_7 b0171_11 b0171_13 b0171_17 b0171_19 b0171_23 b0171_29).property ?_
  refine full_cons (chart 172 seeds31 (by decide) b0172_1 b0172_7 b0172_11 b0172_13 b0172_17 b0172_19 b0172_23 b0172_29).property ?_
  refine full_cons (chart 173 seeds31 (by decide) b0173_1 b0173_7 b0173_11 b0173_13 b0173_17 b0173_19 b0173_23 b0173_29).property ?_
  refine full_cons (chart 174 seeds31 (by decide) b0174_1 b0174_7 b0174_11 b0174_13 b0174_17 b0174_19 b0174_23 b0174_29).property ?_
  refine full_cons (chart 175 seeds31 (by decide) b0175_1 b0175_7 b0175_11 b0175_13 b0175_17 b0175_19 b0175_23 b0175_29).property ?_
  refine full_cons (chart 176 seeds31 (by decide) b0176_1 b0176_7 b0176_11 b0176_13 b0176_17 b0176_19 b0176_23 b0176_29).property ?_
  refine full_cons (chart 177 seeds31 (by decide) b0177_1 b0177_7 b0177_11 b0177_13 b0177_17 b0177_19 b0177_23 b0177_29).property ?_
  refine full_cons (chart 178 seeds32 (by decide) b0178_1 b0178_7 b0178_11 b0178_13 b0178_17 b0178_19 b0178_23 b0178_29).property ?_
  refine full_cons (chart 179 seeds32 (by decide) b0179_1 b0179_7 b0179_11 b0179_13 b0179_17 b0179_19 b0179_23 b0179_29).property ?_
  refine full_cons (chart 180 seeds32 (by decide) b0180_1 b0180_7 b0180_11 b0180_13 b0180_17 b0180_19 b0180_23 b0180_29).property ?_
  refine full_cons (chart 181 seeds32 (by decide) b0181_1 b0181_7 b0181_11 b0181_13 b0181_17 b0181_19 b0181_23 b0181_29).property ?_
  refine full_cons (chart 182 seeds32 (by decide) b0182_1 b0182_7 b0182_11 b0182_13 b0182_17 b0182_19 b0182_23 b0182_29).property ?_
  refine full_cons (chart 183 seeds32 (by decide) b0183_1 b0183_7 b0183_11 b0183_13 b0183_17 b0183_19 b0183_23 b0183_29).property ?_
  refine full_cons (chart 184 seeds32 (by decide) b0184_1 b0184_7 b0184_11 b0184_13 b0184_17 b0184_19 b0184_23 b0184_29).property ?_
  refine full_cons (chart 185 seeds32 (by decide) b0185_1 b0185_7 b0185_11 b0185_13 b0185_17 b0185_19 b0185_23 b0185_29).property ?_
  refine full_cons (chart 186 seeds32 (by decide) b0186_1 b0186_7 b0186_11 b0186_13 b0186_17 b0186_19 b0186_23 b0186_29).property ?_
  refine full_cons (chart 187 seeds32 (by decide) b0187_1 b0187_7 b0187_11 b0187_13 b0187_17 b0187_19 b0187_23 b0187_29).property ?_
  refine full_cons (chart 188 seeds32 (by decide) b0188_1 b0188_7 b0188_11 b0188_13 b0188_17 b0188_19 b0188_23 b0188_29).property ?_
  refine full_cons (chart 189 seeds32 (by decide) b0189_1 b0189_7 b0189_11 b0189_13 b0189_17 b0189_19 b0189_23 b0189_29).property ?_
  refine full_cons (chart 190 seeds32 (by decide) b0190_1 b0190_7 b0190_11 b0190_13 b0190_17 b0190_19 b0190_23 b0190_29).property ?_
  refine full_cons (chart 191 seeds32 (by decide) b0191_1 b0191_7 b0191_11 b0191_13 b0191_17 b0191_19 b0191_23 b0191_29).property ?_
  refine full_cons (chart 192 seeds33 (by decide) b0192_1 b0192_7 b0192_11 b0192_13 b0192_17 b0192_19 b0192_23 b0192_29).property ?_
  refine full_cons (chart 193 seeds33 (by decide) b0193_1 b0193_7 b0193_11 b0193_13 b0193_17 b0193_19 b0193_23 b0193_29).property ?_
  refine full_cons (chart 194 seeds33 (by decide) b0194_1 b0194_7 b0194_11 b0194_13 b0194_17 b0194_19 b0194_23 b0194_29).property ?_
  refine full_cons (chart 195 seeds33 (by decide) b0195_1 b0195_7 b0195_11 b0195_13 b0195_17 b0195_19 b0195_23 b0195_29).property ?_
  refine full_cons (chart 196 seeds33 (by decide) b0196_1 b0196_7 b0196_11 b0196_13 b0196_17 b0196_19 b0196_23 b0196_29).property ?_
  refine full_cons (chart 197 seeds33 (by decide) b0197_1 b0197_7 b0197_11 b0197_13 b0197_17 b0197_19 b0197_23 b0197_29).property ?_
  refine full_cons (chart 198 seeds33 (by decide) b0198_1 b0198_7 b0198_11 b0198_13 b0198_17 b0198_19 b0198_23 b0198_29).property ?_
  refine full_cons (chart 199 seeds33 (by decide) b0199_1 b0199_7 b0199_11 b0199_13 b0199_17 b0199_19 b0199_23 b0199_29).property ?_
  trivial

theorem go180 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 160 s)
    (z : Across0180 c s) : Valid c 180 z.out :=
  segment hc (take_full (drop_full runs04 0) 20) (by decide) hs z

theorem go200 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 180 s)
    (z : Across0200 c s) : Valid c 200 z.out :=
  segment hc (take_full (drop_full runs04 20) 20) (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs05 : FullSheets 200 V05 := by
  unfold V05
  refine full_cons (chart 200 seeds33 (by decide) b0200_1 b0200_7 b0200_11 b0200_13 b0200_17 b0200_19 b0200_23 b0200_29).property ?_
  refine full_cons (chart 201 seeds33 (by decide) b0201_1 b0201_7 b0201_11 b0201_13 b0201_17 b0201_19 b0201_23 b0201_29).property ?_
  refine full_cons (chart 202 seeds33 (by decide) b0202_1 b0202_7 b0202_11 b0202_13 b0202_17 b0202_19 b0202_23 b0202_29).property ?_
  refine full_cons (chart 203 seeds33 (by decide) b0203_1 b0203_7 b0203_11 b0203_13 b0203_17 b0203_19 b0203_23 b0203_29).property ?_
  refine full_cons (chart 204 seeds33 (by decide) b0204_1 b0204_7 b0204_11 b0204_13 b0204_17 b0204_19 b0204_23 b0204_29).property ?_
  refine full_cons (chart 205 seeds34 (by decide) b0205_1 b0205_7 b0205_11 b0205_13 b0205_17 b0205_19 b0205_23 b0205_29).property ?_
  refine full_cons (chart 206 seeds34 (by decide) b0206_1 b0206_7 b0206_11 b0206_13 b0206_17 b0206_19 b0206_23 b0206_29).property ?_
  refine full_cons (chart 207 seeds34 (by decide) b0207_1 b0207_7 b0207_11 b0207_13 b0207_17 b0207_19 b0207_23 b0207_29).property ?_
  refine full_cons (chart 208 seeds34 (by decide) b0208_1 b0208_7 b0208_11 b0208_13 b0208_17 b0208_19 b0208_23 b0208_29).property ?_
  refine full_cons (chart 209 seeds34 (by decide) b0209_1 b0209_7 b0209_11 b0209_13 b0209_17 b0209_19 b0209_23 b0209_29).property ?_
  refine full_cons (chart 210 seeds34 (by decide) b0210_1 b0210_7 b0210_11 b0210_13 b0210_17 b0210_19 b0210_23 b0210_29).property ?_
  refine full_cons (chart 211 seeds34 (by decide) b0211_1 b0211_7 b0211_11 b0211_13 b0211_17 b0211_19 b0211_23 b0211_29).property ?_
  refine full_cons (chart 212 seeds34 (by decide) b0212_1 b0212_7 b0212_11 b0212_13 b0212_17 b0212_19 b0212_23 b0212_29).property ?_
  refine full_cons (chart 213 seeds34 (by decide) b0213_1 b0213_7 b0213_11 b0213_13 b0213_17 b0213_19 b0213_23 b0213_29).property ?_
  refine full_cons (chart 214 seeds34 (by decide) b0214_1 b0214_7 b0214_11 b0214_13 b0214_17 b0214_19 b0214_23 b0214_29).property ?_
  refine full_cons (chart 215 seeds34 (by decide) b0215_1 b0215_7 b0215_11 b0215_13 b0215_17 b0215_19 b0215_23 b0215_29).property ?_
  refine full_cons (chart 216 seeds34 (by decide) b0216_1 b0216_7 b0216_11 b0216_13 b0216_17 b0216_19 b0216_23 b0216_29).property ?_
  refine full_cons (chart 217 seeds34 (by decide) b0217_1 b0217_7 b0217_11 b0217_13 b0217_17 b0217_19 b0217_23 b0217_29).property ?_
  refine full_cons (chart 218 seeds34 (by decide) b0218_1 b0218_7 b0218_11 b0218_13 b0218_17 b0218_19 b0218_23 b0218_29).property ?_
  refine full_cons (chart 219 seeds34 (by decide) b0219_1 b0219_7 b0219_11 b0219_13 b0219_17 b0219_19 b0219_23 b0219_29).property ?_
  refine full_cons (chart 220 seeds35 (by decide) b0220_1 b0220_7 b0220_11 b0220_13 b0220_17 b0220_19 b0220_23 b0220_29).property ?_
  refine full_cons (chart 221 seeds35 (by decide) b0221_1 b0221_7 b0221_11 b0221_13 b0221_17 b0221_19 b0221_23 b0221_29).property ?_
  refine full_cons (chart 222 seeds35 (by decide) b0222_1 b0222_7 b0222_11 b0222_13 b0222_17 b0222_19 b0222_23 b0222_29).property ?_
  refine full_cons (chart 223 seeds35 (by decide) b0223_1 b0223_7 b0223_11 b0223_13 b0223_17 b0223_19 b0223_23 b0223_29).property ?_
  refine full_cons (chart 224 seeds35 (by decide) b0224_1 b0224_7 b0224_11 b0224_13 b0224_17 b0224_19 b0224_23 b0224_29).property ?_
  refine full_cons (chart 225 seeds35 (by decide) b0225_1 b0225_7 b0225_11 b0225_13 b0225_17 b0225_19 b0225_23 b0225_29).property ?_
  refine full_cons (chart 226 seeds35 (by decide) b0226_1 b0226_7 b0226_11 b0226_13 b0226_17 b0226_19 b0226_23 b0226_29).property ?_
  refine full_cons (chart 227 seeds35 (by decide) b0227_1 b0227_7 b0227_11 b0227_13 b0227_17 b0227_19 b0227_23 b0227_29).property ?_
  refine full_cons (chart 228 seeds35 (by decide) b0228_1 b0228_7 b0228_11 b0228_13 b0228_17 b0228_19 b0228_23 b0228_29).property ?_
  refine full_cons (chart 229 seeds35 (by decide) b0229_1 b0229_7 b0229_11 b0229_13 b0229_17 b0229_19 b0229_23 b0229_29).property ?_
  refine full_cons (chart 230 seeds35 (by decide) b0230_1 b0230_7 b0230_11 b0230_13 b0230_17 b0230_19 b0230_23 b0230_29).property ?_
  refine full_cons (chart 231 seeds35 (by decide) b0231_1 b0231_7 b0231_11 b0231_13 b0231_17 b0231_19 b0231_23 b0231_29).property ?_
  refine full_cons (chart 232 seeds35 (by decide) b0232_1 b0232_7 b0232_11 b0232_13 b0232_17 b0232_19 b0232_23 b0232_29).property ?_
  refine full_cons (chart 233 seeds36 (by decide) b0233_1 b0233_7 b0233_11 b0233_13 b0233_17 b0233_19 b0233_23 b0233_29).property ?_
  refine full_cons (chart 234 seeds36 (by decide) b0234_1 b0234_7 b0234_11 b0234_13 b0234_17 b0234_19 b0234_23 b0234_29).property ?_
  refine full_cons (chart 235 seeds36 (by decide) b0235_1 b0235_7 b0235_11 b0235_13 b0235_17 b0235_19 b0235_23 b0235_29).property ?_
  refine full_cons (chart 236 seeds36 (by decide) b0236_1 b0236_7 b0236_11 b0236_13 b0236_17 b0236_19 b0236_23 b0236_29).property ?_
  refine full_cons (chart 237 seeds36 (by decide) b0237_1 b0237_7 b0237_11 b0237_13 b0237_17 b0237_19 b0237_23 b0237_29).property ?_
  refine full_cons (chart 238 seeds36 (by decide) b0238_1 b0238_7 b0238_11 b0238_13 b0238_17 b0238_19 b0238_23 b0238_29).property ?_
  refine full_cons (chart 239 seeds36 (by decide) b0239_1 b0239_7 b0239_11 b0239_13 b0239_17 b0239_19 b0239_23 b0239_29).property ?_
  trivial

theorem go220 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 200 s)
    (z : Across0220 c s) : Valid c 220 z.out :=
  segment hc (take_full (drop_full runs05 0) 20) (by decide) hs z

theorem go240 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 220 s)
    (z : Across0240 c s) : Valid c 240 z.out :=
  segment hc (take_full (drop_full runs05 20) 20) (by decide) hs z

theorem page240q3v1 (hc : Sound c3v1) : Valid c3v1 240 end240q3v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q3v1 hc) end140q3v1) end160q3v1) end180q3v1) end200q3v1) end220q3v1) end240q3v1
theorem page240q3v2 (hc : Sound c3v2) : Valid c3v2 240 end240q3v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q3v2 hc) end140q3v2) end160q3v2) end180q3v2) end200q3v2) end220q3v2) end240q3v2
theorem page240q4v1 (hc : Sound c4v1) : Valid c4v1 240 end240q4v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q4v1 hc) end140q4v1) end160q4v1) end180q4v1) end200q4v1) end220q4v1) end240q4v1
theorem page240q5v1 (hc : Sound c5v1) : Valid c5v1 240 end240q5v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q5v1 hc) end140q5v1) end160q5v1) end180q5v1) end200q5v1) end220q5v1) end240q5v1
theorem page240q5v2 (hc : Sound c5v2) : Valid c5v2 240 end240q5v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q5v2 hc) end140q5v2) end160q5v2) end180q5v2) end200q5v2) end220q5v2) end240q5v2
theorem page240q5v3 (hc : Sound c5v3) : Valid c5v3 240 end240q5v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q5v3 hc) end140q5v3) end160q5v3) end180q5v3) end200q5v3) end220q5v3) end240q5v3
theorem page240q5v4 (hc : Sound c5v4) : Valid c5v4 240 end240q5v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q5v4 hc) end140q5v4) end160q5v4) end180q5v4) end200q5v4) end220q5v4) end240q5v4
theorem page240q7v0 (hc : Sound c7v0) : Valid c7v0 240 end240q7v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q7v0 hc) end140q7v0) end160q7v0) end180q7v0) end200q7v0) end220q7v0) end240q7v0
theorem page240q8v1 (hc : Sound c8v1) : Valid c8v1 240 end240q8v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q8v1 hc) end140q8v1) end160q8v1) end180q8v1) end200q8v1) end220q8v1) end240q8v1
theorem page240q9v1 (hc : Sound c9v1) : Valid c9v1 240 end240q9v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q9v1 hc) end140q9v1) end160q9v1) end180q9v1) end200q9v1) end220q9v1) end240q9v1
theorem page240q9v2 (hc : Sound c9v2) : Valid c9v2 240 end240q9v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q9v2 hc) end140q9v2) end160q9v2) end180q9v2) end200q9v2) end220q9v2) end240q9v2
theorem page240q11v0 (hc : Sound c11v0) : Valid c11v0 240 end240q11v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q11v0 hc) end140q11v0) end160q11v0) end180q11v0) end200q11v0) end220q11v0) end240q11v0
theorem page240q12v1 (hc : Sound c12v1) : Valid c12v1 240 end240q12v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q12v1 hc) end140q12v1) end160q12v1) end180q12v1) end200q12v1) end220q12v1) end240q12v1
theorem page240q12v5 (hc : Sound c12v5) : Valid c12v5 240 end240q12v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q12v5 hc) end140q12v5) end160q12v5) end180q12v5) end200q12v5) end220q12v5) end240q12v5
theorem page240q13v0 (hc : Sound c13v0) : Valid c13v0 240 end240q13v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q13v0 hc) end140q13v0) end160q13v0) end180q13v0) end200q13v0) end220q13v0) end240q13v0
theorem page240q15v1 (hc : Sound c15v1) : Valid c15v1 240 end240q15v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v1 hc) end140q15v1) end160q15v1) end180q15v1) end200q15v1) end220q15v1) end240q15v1
theorem page240q15v2 (hc : Sound c15v2) : Valid c15v2 240 end240q15v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v2 hc) end140q15v2) end160q15v2) end180q15v2) end200q15v2) end220q15v2) end240q15v2
theorem page240q15v4 (hc : Sound c15v4) : Valid c15v4 240 end240q15v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v4 hc) end140q15v4) end160q15v4) end180q15v4) end200q15v4) end220q15v4) end240q15v4
theorem page240q15v7 (hc : Sound c15v7) : Valid c15v7 240 end240q15v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v7 hc) end140q15v7) end160q15v7) end180q15v7) end200q15v7) end220q15v7) end240q15v7
theorem page240q15v8 (hc : Sound c15v8) : Valid c15v8 240 end240q15v8.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v8 hc) end140q15v8) end160q15v8) end180q15v8) end200q15v8) end220q15v8) end240q15v8
theorem page240q15v11 (hc : Sound c15v11) : Valid c15v11 240 end240q15v11.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v11 hc) end140q15v11) end160q15v11) end180q15v11) end200q15v11) end220q15v11) end240q15v11
theorem page240q15v13 (hc : Sound c15v13) : Valid c15v13 240 end240q15v13.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v13 hc) end140q15v13) end160q15v13) end180q15v13) end200q15v13) end220q15v13) end240q15v13
theorem page240q15v14 (hc : Sound c15v14) : Valid c15v14 240 end240q15v14.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q15v14 hc) end140q15v14) end160q15v14) end180q15v14) end200q15v14) end220q15v14) end240q15v14
theorem page240q16v1 (hc : Sound c16v1) : Valid c16v1 240 end240q16v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q16v1 hc) end140q16v1) end160q16v1) end180q16v1) end200q16v1) end220q16v1) end240q16v1
theorem page240q17v0 (hc : Sound c17v0) : Valid c17v0 240 end240q17v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q17v0 hc) end140q17v0) end160q17v0) end180q17v0) end200q17v0) end220q17v0) end240q17v0
theorem page240q19v0 (hc : Sound c19v0) : Valid c19v0 240 end240q19v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q19v0 hc) end140q19v0) end160q19v0) end180q19v0) end200q19v0) end220q19v0) end240q19v0
theorem page240q20v1 (hc : Sound c20v1) : Valid c20v1 240 end240q20v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q20v1 hc) end140q20v1) end160q20v1) end180q20v1) end200q20v1) end220q20v1) end240q20v1
theorem page240q20v3 (hc : Sound c20v3) : Valid c20v3 240 end240q20v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q20v3 hc) end140q20v3) end160q20v3) end180q20v3) end200q20v3) end220q20v3) end240q20v3
theorem page240q20v7 (hc : Sound c20v7) : Valid c20v7 240 end240q20v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q20v7 hc) end140q20v7) end160q20v7) end180q20v7) end200q20v7) end220q20v7) end240q20v7
theorem page240q20v9 (hc : Sound c20v9) : Valid c20v9 240 end240q20v9.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q20v9 hc) end140q20v9) end160q20v9) end180q20v9) end200q20v9) end220q20v9) end240q20v9
theorem page240q21v1 (hc : Sound c21v1) : Valid c21v1 240 end240q21v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q21v1 hc) end140q21v1) end160q21v1) end180q21v1) end200q21v1) end220q21v1) end240q21v1
theorem page240q21v2 (hc : Sound c21v2) : Valid c21v2 240 end240q21v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q21v2 hc) end140q21v2) end160q21v2) end180q21v2) end200q21v2) end220q21v2) end240q21v2
theorem page240q23v0 (hc : Sound c23v0) : Valid c23v0 240 end240q23v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q23v0 hc) end140q23v0) end160q23v0) end180q23v0) end200q23v0) end220q23v0) end240q23v0
theorem page240q24v1 (hc : Sound c24v1) : Valid c24v1 240 end240q24v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q24v1 hc) end140q24v1) end160q24v1) end180q24v1) end200q24v1) end220q24v1) end240q24v1
theorem page240q24v5 (hc : Sound c24v5) : Valid c24v5 240 end240q24v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q24v5 hc) end140q24v5) end160q24v5) end180q24v5) end200q24v5) end220q24v5) end240q24v5
theorem page240q25v1 (hc : Sound c25v1) : Valid c25v1 240 end240q25v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q25v1 hc) end140q25v1) end160q25v1) end180q25v1) end200q25v1) end220q25v1) end240q25v1
theorem page240q25v2 (hc : Sound c25v2) : Valid c25v2 240 end240q25v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q25v2 hc) end140q25v2) end160q25v2) end180q25v2) end200q25v2) end220q25v2) end240q25v2
theorem page240q25v3 (hc : Sound c25v3) : Valid c25v3 240 end240q25v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q25v3 hc) end140q25v3) end160q25v3) end180q25v3) end200q25v3) end220q25v3) end240q25v3
theorem page240q25v4 (hc : Sound c25v4) : Valid c25v4 240 end240q25v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q25v4 hc) end140q25v4) end160q25v4) end180q25v4) end200q25v4) end220q25v4) end240q25v4
theorem page240q27v1 (hc : Sound c27v1) : Valid c27v1 240 end240q27v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q27v1 hc) end140q27v1) end160q27v1) end180q27v1) end200q27v1) end220q27v1) end240q27v1
theorem page240q27v2 (hc : Sound c27v2) : Valid c27v2 240 end240q27v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q27v2 hc) end140q27v2) end160q27v2) end180q27v2) end200q27v2) end220q27v2) end240q27v2
theorem page240q28v1 (hc : Sound c28v1) : Valid c28v1 240 end240q28v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q28v1 hc) end140q28v1) end160q28v1) end180q28v1) end200q28v1) end220q28v1) end240q28v1
theorem page240q29v0 (hc : Sound c29v0) : Valid c29v0 240 end240q29v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q29v0 hc) end140q29v0) end160q29v0) end180q29v0) end200q29v0) end220q29v0) end240q29v0
theorem page240q31v0 (hc : Sound c31v0) : Valid c31v0 240 end240q31v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q31v0 hc) end140q31v0) end160q31v0) end180q31v0) end200q31v0) end220q31v0) end240q31v0
theorem page240q32v1 (hc : Sound c32v1) : Valid c32v1 240 end240q32v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q32v1 hc) end140q32v1) end160q32v1) end180q32v1) end200q32v1) end220q32v1) end240q32v1
theorem page240q33v1 (hc : Sound c33v1) : Valid c33v1 240 end240q33v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q33v1 hc) end140q33v1) end160q33v1) end180q33v1) end200q33v1) end220q33v1) end240q33v1
theorem page240q33v2 (hc : Sound c33v2) : Valid c33v2 240 end240q33v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q33v2 hc) end140q33v2) end160q33v2) end180q33v2) end200q33v2) end220q33v2) end240q33v2
theorem page240q35v1 (hc : Sound c35v1) : Valid c35v1 240 end240q35v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q35v1 hc) end140q35v1) end160q35v1) end180q35v1) end200q35v1) end220q35v1) end240q35v1
theorem page240q35v2 (hc : Sound c35v2) : Valid c35v2 240 end240q35v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q35v2 hc) end140q35v2) end160q35v2) end180q35v2) end200q35v2) end220q35v2) end240q35v2
theorem page240q35v3 (hc : Sound c35v3) : Valid c35v3 240 end240q35v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q35v3 hc) end140q35v3) end160q35v3) end180q35v3) end200q35v3) end220q35v3) end240q35v3
theorem page240q35v4 (hc : Sound c35v4) : Valid c35v4 240 end240q35v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q35v4 hc) end140q35v4) end160q35v4) end180q35v4) end200q35v4) end220q35v4) end240q35v4
theorem page240q36v1 (hc : Sound c36v1) : Valid c36v1 240 end240q36v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q36v1 hc) end140q36v1) end160q36v1) end180q36v1) end200q36v1) end220q36v1) end240q36v1
theorem page240q36v5 (hc : Sound c36v5) : Valid c36v5 240 end240q36v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q36v5 hc) end140q36v5) end160q36v5) end180q36v5) end200q36v5) end220q36v5) end240q36v5
theorem page240q37v0 (hc : Sound c37v0) : Valid c37v0 240 end240q37v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q37v0 hc) end140q37v0) end160q37v0) end180q37v0) end200q37v0) end220q37v0) end240q37v0
theorem page240q39v1 (hc : Sound c39v1) : Valid c39v1 240 end240q39v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q39v1 hc) end140q39v1) end160q39v1) end180q39v1) end200q39v1) end220q39v1) end240q39v1
theorem page240q39v2 (hc : Sound c39v2) : Valid c39v2 240 end240q39v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q39v2 hc) end140q39v2) end160q39v2) end180q39v2) end200q39v2) end220q39v2) end240q39v2
theorem page240q40v1 (hc : Sound c40v1) : Valid c40v1 240 end240q40v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q40v1 hc) end140q40v1) end160q40v1) end180q40v1) end200q40v1) end220q40v1) end240q40v1
theorem page240q40v3 (hc : Sound c40v3) : Valid c40v3 240 end240q40v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q40v3 hc) end140q40v3) end160q40v3) end180q40v3) end200q40v3) end220q40v3) end240q40v3
theorem page240q40v7 (hc : Sound c40v7) : Valid c40v7 240 end240q40v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q40v7 hc) end140q40v7) end160q40v7) end180q40v7) end200q40v7) end220q40v7) end240q40v7
theorem page240q40v9 (hc : Sound c40v9) : Valid c40v9 240 end240q40v9.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q40v9 hc) end140q40v9) end160q40v9) end180q40v9) end200q40v9) end220q40v9) end240q40v9
theorem page240q41v0 (hc : Sound c41v0) : Valid c41v0 240 end240q41v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q41v0 hc) end140q41v0) end160q41v0) end180q41v0) end200q41v0) end220q41v0) end240q41v0
theorem page240q43v0 (hc : Sound c43v0) : Valid c43v0 240 end240q43v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q43v0 hc) end140q43v0) end160q43v0) end180q43v0) end200q43v0) end220q43v0) end240q43v0
theorem page240q44v1 (hc : Sound c44v1) : Valid c44v1 240 end240q44v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q44v1 hc) end140q44v1) end160q44v1) end180q44v1) end200q44v1) end220q44v1) end240q44v1
theorem page240q45v1 (hc : Sound c45v1) : Valid c45v1 240 end240q45v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v1 hc) end140q45v1) end160q45v1) end180q45v1) end200q45v1) end220q45v1) end240q45v1
theorem page240q45v2 (hc : Sound c45v2) : Valid c45v2 240 end240q45v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v2 hc) end140q45v2) end160q45v2) end180q45v2) end200q45v2) end220q45v2) end240q45v2
theorem page240q45v4 (hc : Sound c45v4) : Valid c45v4 240 end240q45v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v4 hc) end140q45v4) end160q45v4) end180q45v4) end200q45v4) end220q45v4) end240q45v4
theorem page240q45v7 (hc : Sound c45v7) : Valid c45v7 240 end240q45v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v7 hc) end140q45v7) end160q45v7) end180q45v7) end200q45v7) end220q45v7) end240q45v7
theorem page240q45v8 (hc : Sound c45v8) : Valid c45v8 240 end240q45v8.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v8 hc) end140q45v8) end160q45v8) end180q45v8) end200q45v8) end220q45v8) end240q45v8
theorem page240q45v11 (hc : Sound c45v11) : Valid c45v11 240 end240q45v11.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v11 hc) end140q45v11) end160q45v11) end180q45v11) end200q45v11) end220q45v11) end240q45v11
theorem page240q45v13 (hc : Sound c45v13) : Valid c45v13 240 end240q45v13.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v13 hc) end140q45v13) end160q45v13) end180q45v13) end200q45v13) end220q45v13) end240q45v13
theorem page240q45v14 (hc : Sound c45v14) : Valid c45v14 240 end240q45v14.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q45v14 hc) end140q45v14) end160q45v14) end180q45v14) end200q45v14) end220q45v14) end240q45v14
theorem page240q47v0 (hc : Sound c47v0) : Valid c47v0 240 end240q47v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q47v0 hc) end140q47v0) end160q47v0) end180q47v0) end200q47v0) end220q47v0) end240q47v0
theorem page240q48v1 (hc : Sound c48v1) : Valid c48v1 240 end240q48v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q48v1 hc) end140q48v1) end160q48v1) end180q48v1) end200q48v1) end220q48v1) end240q48v1
theorem page240q48v5 (hc : Sound c48v5) : Valid c48v5 240 end240q48v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q48v5 hc) end140q48v5) end160q48v5) end180q48v5) end200q48v5) end220q48v5) end240q48v5
theorem page240q49v0 (hc : Sound c49v0) : Valid c49v0 240 end240q49v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q49v0 hc) end140q49v0) end160q49v0) end180q49v0) end200q49v0) end220q49v0) end240q49v0
theorem page240q51v1 (hc : Sound c51v1) : Valid c51v1 240 end240q51v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q51v1 hc) end140q51v1) end160q51v1) end180q51v1) end200q51v1) end220q51v1) end240q51v1
theorem page240q51v2 (hc : Sound c51v2) : Valid c51v2 240 end240q51v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q51v2 hc) end140q51v2) end160q51v2) end180q51v2) end200q51v2) end220q51v2) end240q51v2
theorem page240q52v1 (hc : Sound c52v1) : Valid c52v1 240 end240q52v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q52v1 hc) end140q52v1) end160q52v1) end180q52v1) end200q52v1) end220q52v1) end240q52v1
theorem page240q53v0 (hc : Sound c53v0) : Valid c53v0 240 end240q53v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q53v0 hc) end140q53v0) end160q53v0) end180q53v0) end200q53v0) end220q53v0) end240q53v0
theorem page240q55v1 (hc : Sound c55v1) : Valid c55v1 240 end240q55v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q55v1 hc) end140q55v1) end160q55v1) end180q55v1) end200q55v1) end220q55v1) end240q55v1
theorem page240q55v2 (hc : Sound c55v2) : Valid c55v2 240 end240q55v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q55v2 hc) end140q55v2) end160q55v2) end180q55v2) end200q55v2) end220q55v2) end240q55v2
theorem page240q55v3 (hc : Sound c55v3) : Valid c55v3 240 end240q55v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q55v3 hc) end140q55v3) end160q55v3) end180q55v3) end200q55v3) end220q55v3) end240q55v3
theorem page240q55v4 (hc : Sound c55v4) : Valid c55v4 240 end240q55v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q55v4 hc) end140q55v4) end160q55v4) end180q55v4) end200q55v4) end220q55v4) end240q55v4
theorem page240q56v1 (hc : Sound c56v1) : Valid c56v1 240 end240q56v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q56v1 hc) end140q56v1) end160q56v1) end180q56v1) end200q56v1) end220q56v1) end240q56v1
theorem page240q57v1 (hc : Sound c57v1) : Valid c57v1 240 end240q57v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q57v1 hc) end140q57v1) end160q57v1) end180q57v1) end200q57v1) end220q57v1) end240q57v1
theorem page240q57v2 (hc : Sound c57v2) : Valid c57v2 240 end240q57v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q57v2 hc) end140q57v2) end160q57v2) end180q57v2) end200q57v2) end220q57v2) end240q57v2
theorem page240q59v0 (hc : Sound c59v0) : Valid c59v0 240 end240q59v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q59v0 hc) end140q59v0) end160q59v0) end180q59v0) end200q59v0) end220q59v0) end240q59v0
theorem page240q60v1 (hc : Sound c60v1) : Valid c60v1 240 end240q60v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v1 hc) end140q60v1) end160q60v1) end180q60v1) end200q60v1) end220q60v1) end240q60v1
theorem page240q60v7 (hc : Sound c60v7) : Valid c60v7 240 end240q60v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v7 hc) end140q60v7) end160q60v7) end180q60v7) end200q60v7) end220q60v7) end240q60v7
theorem page240q60v11 (hc : Sound c60v11) : Valid c60v11 240 end240q60v11.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v11 hc) end140q60v11) end160q60v11) end180q60v11) end200q60v11) end220q60v11) end240q60v11
theorem page240q60v13 (hc : Sound c60v13) : Valid c60v13 240 end240q60v13.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v13 hc) end140q60v13) end160q60v13) end180q60v13) end200q60v13) end220q60v13) end240q60v13
theorem page240q60v17 (hc : Sound c60v17) : Valid c60v17 240 end240q60v17.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v17 hc) end140q60v17) end160q60v17) end180q60v17) end200q60v17) end220q60v17) end240q60v17
theorem page240q60v19 (hc : Sound c60v19) : Valid c60v19 240 end240q60v19.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v19 hc) end140q60v19) end160q60v19) end180q60v19) end200q60v19) end220q60v19) end240q60v19
theorem page240q60v23 (hc : Sound c60v23) : Valid c60v23 240 end240q60v23.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v23 hc) end140q60v23) end160q60v23) end180q60v23) end200q60v23) end220q60v23) end240q60v23
theorem page240q60v29 (hc : Sound c60v29) : Valid c60v29 240 end240q60v29.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q60v29 hc) end140q60v29) end160q60v29) end180q60v29) end200q60v29) end220q60v29) end240q60v29
theorem page240q61v0 (hc : Sound c61v0) : Valid c61v0 240 end240q61v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q61v0 hc) end140q61v0) end160q61v0) end180q61v0) end200q61v0) end220q61v0) end240q61v0
theorem page240q63v1 (hc : Sound c63v1) : Valid c63v1 240 end240q63v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q63v1 hc) end140q63v1) end160q63v1) end180q63v1) end200q63v1) end220q63v1) end240q63v1
theorem page240q63v2 (hc : Sound c63v2) : Valid c63v2 240 end240q63v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q63v2 hc) end140q63v2) end160q63v2) end180q63v2) end200q63v2) end220q63v2) end240q63v2
theorem page240q64v1 (hc : Sound c64v1) : Valid c64v1 240 end240q64v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q64v1 hc) end140q64v1) end160q64v1) end180q64v1) end200q64v1) end220q64v1) end240q64v1
theorem page240q65v1 (hc : Sound c65v1) : Valid c65v1 240 end240q65v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q65v1 hc) end140q65v1) end160q65v1) end180q65v1) end200q65v1) end220q65v1) end240q65v1
theorem page240q65v2 (hc : Sound c65v2) : Valid c65v2 240 end240q65v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q65v2 hc) end140q65v2) end160q65v2) end180q65v2) end200q65v2) end220q65v2) end240q65v2
theorem page240q65v3 (hc : Sound c65v3) : Valid c65v3 240 end240q65v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q65v3 hc) end140q65v3) end160q65v3) end180q65v3) end200q65v3) end220q65v3) end240q65v3
theorem page240q65v4 (hc : Sound c65v4) : Valid c65v4 240 end240q65v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q65v4 hc) end140q65v4) end160q65v4) end180q65v4) end200q65v4) end220q65v4) end240q65v4
theorem page240q67v0 (hc : Sound c67v0) : Valid c67v0 240 end240q67v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q67v0 hc) end140q67v0) end160q67v0) end180q67v0) end200q67v0) end220q67v0) end240q67v0
theorem page240q68v1 (hc : Sound c68v1) : Valid c68v1 240 end240q68v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q68v1 hc) end140q68v1) end160q68v1) end180q68v1) end200q68v1) end220q68v1) end240q68v1
theorem page240q69v1 (hc : Sound c69v1) : Valid c69v1 240 end240q69v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q69v1 hc) end140q69v1) end160q69v1) end180q69v1) end200q69v1) end220q69v1) end240q69v1
theorem page240q69v2 (hc : Sound c69v2) : Valid c69v2 240 end240q69v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q69v2 hc) end140q69v2) end160q69v2) end180q69v2) end200q69v2) end220q69v2) end240q69v2
theorem page240q71v0 (hc : Sound c71v0) : Valid c71v0 240 end240q71v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q71v0 hc) end140q71v0) end160q71v0) end180q71v0) end200q71v0) end220q71v0) end240q71v0
theorem page240q72v1 (hc : Sound c72v1) : Valid c72v1 240 end240q72v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q72v1 hc) end140q72v1) end160q72v1) end180q72v1) end200q72v1) end220q72v1) end240q72v1
theorem page240q72v5 (hc : Sound c72v5) : Valid c72v5 240 end240q72v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q72v5 hc) end140q72v5) end160q72v5) end180q72v5) end200q72v5) end220q72v5) end240q72v5
theorem page240q73v0 (hc : Sound c73v0) : Valid c73v0 240 end240q73v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q73v0 hc) end140q73v0) end160q73v0) end180q73v0) end200q73v0) end220q73v0) end240q73v0
theorem page240q75v1 (hc : Sound c75v1) : Valid c75v1 240 end240q75v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v1 hc) end140q75v1) end160q75v1) end180q75v1) end200q75v1) end220q75v1) end240q75v1
theorem page240q75v2 (hc : Sound c75v2) : Valid c75v2 240 end240q75v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v2 hc) end140q75v2) end160q75v2) end180q75v2) end200q75v2) end220q75v2) end240q75v2
theorem page240q75v4 (hc : Sound c75v4) : Valid c75v4 240 end240q75v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v4 hc) end140q75v4) end160q75v4) end180q75v4) end200q75v4) end220q75v4) end240q75v4
theorem page240q75v7 (hc : Sound c75v7) : Valid c75v7 240 end240q75v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v7 hc) end140q75v7) end160q75v7) end180q75v7) end200q75v7) end220q75v7) end240q75v7
theorem page240q75v8 (hc : Sound c75v8) : Valid c75v8 240 end240q75v8.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v8 hc) end140q75v8) end160q75v8) end180q75v8) end200q75v8) end220q75v8) end240q75v8
theorem page240q75v11 (hc : Sound c75v11) : Valid c75v11 240 end240q75v11.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v11 hc) end140q75v11) end160q75v11) end180q75v11) end200q75v11) end220q75v11) end240q75v11
theorem page240q75v13 (hc : Sound c75v13) : Valid c75v13 240 end240q75v13.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v13 hc) end140q75v13) end160q75v13) end180q75v13) end200q75v13) end220q75v13) end240q75v13
theorem page240q75v14 (hc : Sound c75v14) : Valid c75v14 240 end240q75v14.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q75v14 hc) end140q75v14) end160q75v14) end180q75v14) end200q75v14) end220q75v14) end240q75v14
theorem page240q76v1 (hc : Sound c76v1) : Valid c76v1 240 end240q76v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q76v1 hc) end140q76v1) end160q76v1) end180q76v1) end200q76v1) end220q76v1) end240q76v1
theorem page240q77v0 (hc : Sound c77v0) : Valid c77v0 240 end240q77v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q77v0 hc) end140q77v0) end160q77v0) end180q77v0) end200q77v0) end220q77v0) end240q77v0
theorem page240q79v0 (hc : Sound c79v0) : Valid c79v0 240 end240q79v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q79v0 hc) end140q79v0) end160q79v0) end180q79v0) end200q79v0) end220q79v0) end240q79v0
theorem page240q80v1 (hc : Sound c80v1) : Valid c80v1 240 end240q80v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q80v1 hc) end140q80v1) end160q80v1) end180q80v1) end200q80v1) end220q80v1) end240q80v1
theorem page240q80v3 (hc : Sound c80v3) : Valid c80v3 240 end240q80v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q80v3 hc) end140q80v3) end160q80v3) end180q80v3) end200q80v3) end220q80v3) end240q80v3
theorem page240q80v7 (hc : Sound c80v7) : Valid c80v7 240 end240q80v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q80v7 hc) end140q80v7) end160q80v7) end180q80v7) end200q80v7) end220q80v7) end240q80v7
theorem page240q80v9 (hc : Sound c80v9) : Valid c80v9 240 end240q80v9.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q80v9 hc) end140q80v9) end160q80v9) end180q80v9) end200q80v9) end220q80v9) end240q80v9
theorem page240q81v1 (hc : Sound c81v1) : Valid c81v1 240 end240q81v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q81v1 hc) end140q81v1) end160q81v1) end180q81v1) end200q81v1) end220q81v1) end240q81v1
theorem page240q81v2 (hc : Sound c81v2) : Valid c81v2 240 end240q81v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q81v2 hc) end140q81v2) end160q81v2) end180q81v2) end200q81v2) end220q81v2) end240q81v2
theorem page240q83v0 (hc : Sound c83v0) : Valid c83v0 240 end240q83v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q83v0 hc) end140q83v0) end160q83v0) end180q83v0) end200q83v0) end220q83v0) end240q83v0
theorem page240q84v1 (hc : Sound c84v1) : Valid c84v1 240 end240q84v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q84v1 hc) end140q84v1) end160q84v1) end180q84v1) end200q84v1) end220q84v1) end240q84v1
theorem page240q84v5 (hc : Sound c84v5) : Valid c84v5 240 end240q84v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q84v5 hc) end140q84v5) end160q84v5) end180q84v5) end200q84v5) end220q84v5) end240q84v5
theorem page240q85v1 (hc : Sound c85v1) : Valid c85v1 240 end240q85v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q85v1 hc) end140q85v1) end160q85v1) end180q85v1) end200q85v1) end220q85v1) end240q85v1
theorem page240q85v2 (hc : Sound c85v2) : Valid c85v2 240 end240q85v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q85v2 hc) end140q85v2) end160q85v2) end180q85v2) end200q85v2) end220q85v2) end240q85v2
theorem page240q85v3 (hc : Sound c85v3) : Valid c85v3 240 end240q85v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q85v3 hc) end140q85v3) end160q85v3) end180q85v3) end200q85v3) end220q85v3) end240q85v3
theorem page240q85v4 (hc : Sound c85v4) : Valid c85v4 240 end240q85v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q85v4 hc) end140q85v4) end160q85v4) end180q85v4) end200q85v4) end220q85v4) end240q85v4
theorem page240q87v1 (hc : Sound c87v1) : Valid c87v1 240 end240q87v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q87v1 hc) end140q87v1) end160q87v1) end180q87v1) end200q87v1) end220q87v1) end240q87v1
theorem page240q87v2 (hc : Sound c87v2) : Valid c87v2 240 end240q87v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q87v2 hc) end140q87v2) end160q87v2) end180q87v2) end200q87v2) end220q87v2) end240q87v2
theorem page240q88v1 (hc : Sound c88v1) : Valid c88v1 240 end240q88v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q88v1 hc) end140q88v1) end160q88v1) end180q88v1) end200q88v1) end220q88v1) end240q88v1
theorem page240q89v0 (hc : Sound c89v0) : Valid c89v0 240 end240q89v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q89v0 hc) end140q89v0) end160q89v0) end180q89v0) end200q89v0) end220q89v0) end240q89v0
theorem page240q91v0 (hc : Sound c91v0) : Valid c91v0 240 end240q91v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q91v0 hc) end140q91v0) end160q91v0) end180q91v0) end200q91v0) end220q91v0) end240q91v0
theorem page240q92v1 (hc : Sound c92v1) : Valid c92v1 240 end240q92v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q92v1 hc) end140q92v1) end160q92v1) end180q92v1) end200q92v1) end220q92v1) end240q92v1
theorem page240q93v1 (hc : Sound c93v1) : Valid c93v1 240 end240q93v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q93v1 hc) end140q93v1) end160q93v1) end180q93v1) end200q93v1) end220q93v1) end240q93v1
theorem page240q93v2 (hc : Sound c93v2) : Valid c93v2 240 end240q93v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q93v2 hc) end140q93v2) end160q93v2) end180q93v2) end200q93v2) end220q93v2) end240q93v2
theorem page240q95v1 (hc : Sound c95v1) : Valid c95v1 240 end240q95v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q95v1 hc) end140q95v1) end160q95v1) end180q95v1) end200q95v1) end220q95v1) end240q95v1
theorem page240q95v2 (hc : Sound c95v2) : Valid c95v2 240 end240q95v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q95v2 hc) end140q95v2) end160q95v2) end180q95v2) end200q95v2) end220q95v2) end240q95v2
theorem page240q95v3 (hc : Sound c95v3) : Valid c95v3 240 end240q95v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q95v3 hc) end140q95v3) end160q95v3) end180q95v3) end200q95v3) end220q95v3) end240q95v3
theorem page240q95v4 (hc : Sound c95v4) : Valid c95v4 240 end240q95v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q95v4 hc) end140q95v4) end160q95v4) end180q95v4) end200q95v4) end220q95v4) end240q95v4
theorem page240q96v1 (hc : Sound c96v1) : Valid c96v1 240 end240q96v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q96v1 hc) end140q96v1) end160q96v1) end180q96v1) end200q96v1) end220q96v1) end240q96v1
theorem page240q96v5 (hc : Sound c96v5) : Valid c96v5 240 end240q96v5.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q96v5 hc) end140q96v5) end160q96v5) end180q96v5) end200q96v5) end220q96v5) end240q96v5
theorem page240q97v0 (hc : Sound c97v0) : Valid c97v0 240 end240q97v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q97v0 hc) end140q97v0) end160q97v0) end180q97v0) end200q97v0) end220q97v0) end240q97v0
theorem page240q99v1 (hc : Sound c99v1) : Valid c99v1 240 end240q99v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q99v1 hc) end140q99v1) end160q99v1) end180q99v1) end200q99v1) end220q99v1) end240q99v1
theorem page240q99v2 (hc : Sound c99v2) : Valid c99v2 240 end240q99v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q99v2 hc) end140q99v2) end160q99v2) end180q99v2) end200q99v2) end220q99v2) end240q99v2
theorem page240q100v1 (hc : Sound c100v1) : Valid c100v1 240 end240q100v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q100v1 hc) end140q100v1) end160q100v1) end180q100v1) end200q100v1) end220q100v1) end240q100v1
theorem page240q100v3 (hc : Sound c100v3) : Valid c100v3 240 end240q100v3.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q100v3 hc) end140q100v3) end160q100v3) end180q100v3) end200q100v3) end220q100v3) end240q100v3
theorem page240q100v7 (hc : Sound c100v7) : Valid c100v7 240 end240q100v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q100v7 hc) end140q100v7) end160q100v7) end180q100v7) end200q100v7) end220q100v7) end240q100v7
theorem page240q100v9 (hc : Sound c100v9) : Valid c100v9 240 end240q100v9.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q100v9 hc) end140q100v9) end160q100v9) end180q100v9) end200q100v9) end220q100v9) end240q100v9
theorem page240q101v0 (hc : Sound c101v0) : Valid c101v0 240 end240q101v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q101v0 hc) end140q101v0) end160q101v0) end180q101v0) end200q101v0) end220q101v0) end240q101v0
theorem page240q103v0 (hc : Sound c103v0) : Valid c103v0 240 end240q103v0.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q103v0 hc) end140q103v0) end160q103v0) end180q103v0) end200q103v0) end220q103v0) end240q103v0
theorem page240q104v1 (hc : Sound c104v1) : Valid c104v1 240 end240q104v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q104v1 hc) end140q104v1) end160q104v1) end180q104v1) end200q104v1) end220q104v1) end240q104v1
theorem page240q105v1 (hc : Sound c105v1) : Valid c105v1 240 end240q105v1.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v1 hc) end140q105v1) end160q105v1) end180q105v1) end200q105v1) end220q105v1) end240q105v1
theorem page240q105v2 (hc : Sound c105v2) : Valid c105v2 240 end240q105v2.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v2 hc) end140q105v2) end160q105v2) end180q105v2) end200q105v2) end220q105v2) end240q105v2
theorem page240q105v4 (hc : Sound c105v4) : Valid c105v4 240 end240q105v4.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v4 hc) end140q105v4) end160q105v4) end180q105v4) end200q105v4) end220q105v4) end240q105v4
theorem page240q105v7 (hc : Sound c105v7) : Valid c105v7 240 end240q105v7.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v7 hc) end140q105v7) end160q105v7) end180q105v7) end200q105v7) end220q105v7) end240q105v7
theorem page240q105v8 (hc : Sound c105v8) : Valid c105v8 240 end240q105v8.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v8 hc) end140q105v8) end160q105v8) end180q105v8) end200q105v8) end220q105v8) end240q105v8
theorem page240q105v11 (hc : Sound c105v11) : Valid c105v11 240 end240q105v11.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v11 hc) end140q105v11) end160q105v11) end180q105v11) end200q105v11) end220q105v11) end240q105v11
theorem page240q105v13 (hc : Sound c105v13) : Valid c105v13 240 end240q105v13.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v13 hc) end140q105v13) end160q105v13) end180q105v13) end200q105v13) end220q105v13) end240q105v13
theorem page240q105v14 (hc : Sound c105v14) : Valid c105v14 240 end240q105v14.out :=
  go240 hc (go220 hc (go200 hc (go180 hc (go160 hc (go140 hc (page120q105v14 hc) end140q105v14) end160q105v14) end180q105v14) end200q105v14) end220q105v14) end240q105v14

end
end G018Weave
