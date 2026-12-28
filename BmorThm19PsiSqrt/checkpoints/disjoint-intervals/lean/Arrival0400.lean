import Arrival0240
import Arc0400

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs06 : FullSheets 240 V06 := by
  unfold V06
  refine full_cons (chart 240 seeds36 (by decide) b0240_1 b0240_7 b0240_11 b0240_13 b0240_17 b0240_19 b0240_23 b0240_29).property ?_
  refine full_cons (chart 241 seeds36 (by decide) b0241_1 b0241_7 b0241_11 b0241_13 b0241_17 b0241_19 b0241_23 b0241_29).property ?_
  refine full_cons (chart 242 seeds36 (by decide) b0242_1 b0242_7 b0242_11 b0242_13 b0242_17 b0242_19 b0242_23 b0242_29).property ?_
  refine full_cons (chart 243 seeds36 (by decide) b0243_1 b0243_7 b0243_11 b0243_13 b0243_17 b0243_19 b0243_23 b0243_29).property ?_
  refine full_cons (chart 244 seeds36 (by decide) b0244_1 b0244_7 b0244_11 b0244_13 b0244_17 b0244_19 b0244_23 b0244_29).property ?_
  refine full_cons (chart 245 seeds36 (by decide) b0245_1 b0245_7 b0245_11 b0245_13 b0245_17 b0245_19 b0245_23 b0245_29).property ?_
  refine full_cons (chart 246 seeds36 (by decide) b0246_1 b0246_7 b0246_11 b0246_13 b0246_17 b0246_19 b0246_23 b0246_29).property ?_
  refine full_cons (chart 247 seeds36 (by decide) b0247_1 b0247_7 b0247_11 b0247_13 b0247_17 b0247_19 b0247_23 b0247_29).property ?_
  refine full_cons (chart 248 seeds36 (by decide) b0248_1 b0248_7 b0248_11 b0248_13 b0248_17 b0248_19 b0248_23 b0248_29).property ?_
  refine full_cons (chart 249 seeds37 (by decide) b0249_1 b0249_7 b0249_11 b0249_13 b0249_17 b0249_19 b0249_23 b0249_29).property ?_
  refine full_cons (chart 250 seeds37 (by decide) b0250_1 b0250_7 b0250_11 b0250_13 b0250_17 b0250_19 b0250_23 b0250_29).property ?_
  refine full_cons (chart 251 seeds37 (by decide) b0251_1 b0251_7 b0251_11 b0251_13 b0251_17 b0251_19 b0251_23 b0251_29).property ?_
  refine full_cons (chart 252 seeds37 (by decide) b0252_1 b0252_7 b0252_11 b0252_13 b0252_17 b0252_19 b0252_23 b0252_29).property ?_
  refine full_cons (chart 253 seeds37 (by decide) b0253_1 b0253_7 b0253_11 b0253_13 b0253_17 b0253_19 b0253_23 b0253_29).property ?_
  refine full_cons (chart 254 seeds37 (by decide) b0254_1 b0254_7 b0254_11 b0254_13 b0254_17 b0254_19 b0254_23 b0254_29).property ?_
  refine full_cons (chart 255 seeds37 (by decide) b0255_1 b0255_7 b0255_11 b0255_13 b0255_17 b0255_19 b0255_23 b0255_29).property ?_
  refine full_cons (chart 256 seeds37 (by decide) b0256_1 b0256_7 b0256_11 b0256_13 b0256_17 b0256_19 b0256_23 b0256_29).property ?_
  refine full_cons (chart 257 seeds37 (by decide) b0257_1 b0257_7 b0257_11 b0257_13 b0257_17 b0257_19 b0257_23 b0257_29).property ?_
  refine full_cons (chart 258 seeds37 (by decide) b0258_1 b0258_7 b0258_11 b0258_13 b0258_17 b0258_19 b0258_23 b0258_29).property ?_
  refine full_cons (chart 259 seeds37 (by decide) b0259_1 b0259_7 b0259_11 b0259_13 b0259_17 b0259_19 b0259_23 b0259_29).property ?_
  refine full_cons (chart 260 seeds37 (by decide) b0260_1 b0260_7 b0260_11 b0260_13 b0260_17 b0260_19 b0260_23 b0260_29).property ?_
  refine full_cons (chart 261 seeds37 (by decide) b0261_1 b0261_7 b0261_11 b0261_13 b0261_17 b0261_19 b0261_23 b0261_29).property ?_
  refine full_cons (chart 262 seeds37 (by decide) b0262_1 b0262_7 b0262_11 b0262_13 b0262_17 b0262_19 b0262_23 b0262_29).property ?_
  refine full_cons (chart 263 seeds37 (by decide) b0263_1 b0263_7 b0263_11 b0263_13 b0263_17 b0263_19 b0263_23 b0263_29).property ?_
  refine full_cons (chart 264 seeds37 (by decide) b0264_1 b0264_7 b0264_11 b0264_13 b0264_17 b0264_19 b0264_23 b0264_29).property ?_
  refine full_cons (chart 265 seeds37 (by decide) b0265_1 b0265_7 b0265_11 b0265_13 b0265_17 b0265_19 b0265_23 b0265_29).property ?_
  refine full_cons (chart 266 seeds38 (by decide) b0266_1 b0266_7 b0266_11 b0266_13 b0266_17 b0266_19 b0266_23 b0266_29).property ?_
  refine full_cons (chart 267 seeds38 (by decide) b0267_1 b0267_7 b0267_11 b0267_13 b0267_17 b0267_19 b0267_23 b0267_29).property ?_
  refine full_cons (chart 268 seeds38 (by decide) b0268_1 b0268_7 b0268_11 b0268_13 b0268_17 b0268_19 b0268_23 b0268_29).property ?_
  refine full_cons (chart 269 seeds38 (by decide) b0269_1 b0269_7 b0269_11 b0269_13 b0269_17 b0269_19 b0269_23 b0269_29).property ?_
  refine full_cons (chart 270 seeds38 (by decide) b0270_1 b0270_7 b0270_11 b0270_13 b0270_17 b0270_19 b0270_23 b0270_29).property ?_
  refine full_cons (chart 271 seeds38 (by decide) b0271_1 b0271_7 b0271_11 b0271_13 b0271_17 b0271_19 b0271_23 b0271_29).property ?_
  refine full_cons (chart 272 seeds38 (by decide) b0272_1 b0272_7 b0272_11 b0272_13 b0272_17 b0272_19 b0272_23 b0272_29).property ?_
  refine full_cons (chart 273 seeds38 (by decide) b0273_1 b0273_7 b0273_11 b0273_13 b0273_17 b0273_19 b0273_23 b0273_29).property ?_
  refine full_cons (chart 274 seeds38 (by decide) b0274_1 b0274_7 b0274_11 b0274_13 b0274_17 b0274_19 b0274_23 b0274_29).property ?_
  refine full_cons (chart 275 seeds38 (by decide) b0275_1 b0275_7 b0275_11 b0275_13 b0275_17 b0275_19 b0275_23 b0275_29).property ?_
  refine full_cons (chart 276 seeds38 (by decide) b0276_1 b0276_7 b0276_11 b0276_13 b0276_17 b0276_19 b0276_23 b0276_29).property ?_
  refine full_cons (chart 277 seeds38 (by decide) b0277_1 b0277_7 b0277_11 b0277_13 b0277_17 b0277_19 b0277_23 b0277_29).property ?_
  refine full_cons (chart 278 seeds38 (by decide) b0278_1 b0278_7 b0278_11 b0278_13 b0278_17 b0278_19 b0278_23 b0278_29).property ?_
  refine full_cons (chart 279 seeds38 (by decide) b0279_1 b0279_7 b0279_11 b0279_13 b0279_17 b0279_19 b0279_23 b0279_29).property ?_
  trivial

theorem go260 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 240 s)
    (z : Across0260 c s) : Valid c 260 z.out :=
  segment hc (take_full (drop_full runs06 0) 20) (by decide) hs z

theorem go280 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 260 s)
    (z : Across0280 c s) : Valid c 280 z.out :=
  segment hc (take_full (drop_full runs06 20) 20) (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs07 : FullSheets 280 V07 := by
  unfold V07
  refine full_cons (chart 280 seeds38 (by decide) b0280_1 b0280_7 b0280_11 b0280_13 b0280_17 b0280_19 b0280_23 b0280_29).property ?_
  refine full_cons (chart 281 seeds38 (by decide) b0281_1 b0281_7 b0281_11 b0281_13 b0281_17 b0281_19 b0281_23 b0281_29).property ?_
  refine full_cons (chart 282 seeds39 (by decide) b0282_1 b0282_7 b0282_11 b0282_13 b0282_17 b0282_19 b0282_23 b0282_29).property ?_
  refine full_cons (chart 283 seeds39 (by decide) b0283_1 b0283_7 b0283_11 b0283_13 b0283_17 b0283_19 b0283_23 b0283_29).property ?_
  refine full_cons (chart 284 seeds39 (by decide) b0284_1 b0284_7 b0284_11 b0284_13 b0284_17 b0284_19 b0284_23 b0284_29).property ?_
  refine full_cons (chart 285 seeds39 (by decide) b0285_1 b0285_7 b0285_11 b0285_13 b0285_17 b0285_19 b0285_23 b0285_29).property ?_
  refine full_cons (chart 286 seeds39 (by decide) b0286_1 b0286_7 b0286_11 b0286_13 b0286_17 b0286_19 b0286_23 b0286_29).property ?_
  refine full_cons (chart 287 seeds39 (by decide) b0287_1 b0287_7 b0287_11 b0287_13 b0287_17 b0287_19 b0287_23 b0287_29).property ?_
  refine full_cons (chart 288 seeds39 (by decide) b0288_1 b0288_7 b0288_11 b0288_13 b0288_17 b0288_19 b0288_23 b0288_29).property ?_
  refine full_cons (chart 289 seeds39 (by decide) b0289_1 b0289_7 b0289_11 b0289_13 b0289_17 b0289_19 b0289_23 b0289_29).property ?_
  refine full_cons (chart 290 seeds39 (by decide) b0290_1 b0290_7 b0290_11 b0290_13 b0290_17 b0290_19 b0290_23 b0290_29).property ?_
  refine full_cons (chart 291 seeds39 (by decide) b0291_1 b0291_7 b0291_11 b0291_13 b0291_17 b0291_19 b0291_23 b0291_29).property ?_
  refine full_cons (chart 292 seeds39 (by decide) b0292_1 b0292_7 b0292_11 b0292_13 b0292_17 b0292_19 b0292_23 b0292_29).property ?_
  refine full_cons (chart 293 seeds39 (by decide) b0293_1 b0293_7 b0293_11 b0293_13 b0293_17 b0293_19 b0293_23 b0293_29).property ?_
  refine full_cons (chart 294 seeds39 (by decide) b0294_1 b0294_7 b0294_11 b0294_13 b0294_17 b0294_19 b0294_23 b0294_29).property ?_
  refine full_cons (chart 295 seeds39 (by decide) b0295_1 b0295_7 b0295_11 b0295_13 b0295_17 b0295_19 b0295_23 b0295_29).property ?_
  refine full_cons (chart 296 seeds39 (by decide) b0296_1 b0296_7 b0296_11 b0296_13 b0296_17 b0296_19 b0296_23 b0296_29).property ?_
  refine full_cons (chart 297 seeds39 (by decide) b0297_1 b0297_7 b0297_11 b0297_13 b0297_17 b0297_19 b0297_23 b0297_29).property ?_
  refine full_cons (chart 298 seeds39 (by decide) b0298_1 b0298_7 b0298_11 b0298_13 b0298_17 b0298_19 b0298_23 b0298_29).property ?_
  refine full_cons (chart 299 seeds40 (by decide) b0299_1 b0299_7 b0299_11 b0299_13 b0299_17 b0299_19 b0299_23 b0299_29).property ?_
  refine full_cons (chart 300 seeds40 (by decide) b0300_1 b0300_7 b0300_11 b0300_13 b0300_17 b0300_19 b0300_23 b0300_29).property ?_
  refine full_cons (chart 301 seeds40 (by decide) b0301_1 b0301_7 b0301_11 b0301_13 b0301_17 b0301_19 b0301_23 b0301_29).property ?_
  refine full_cons (chart 302 seeds40 (by decide) b0302_1 b0302_7 b0302_11 b0302_13 b0302_17 b0302_19 b0302_23 b0302_29).property ?_
  refine full_cons (chart 303 seeds40 (by decide) b0303_1 b0303_7 b0303_11 b0303_13 b0303_17 b0303_19 b0303_23 b0303_29).property ?_
  refine full_cons (chart 304 seeds40 (by decide) b0304_1 b0304_7 b0304_11 b0304_13 b0304_17 b0304_19 b0304_23 b0304_29).property ?_
  refine full_cons (chart 305 seeds40 (by decide) b0305_1 b0305_7 b0305_11 b0305_13 b0305_17 b0305_19 b0305_23 b0305_29).property ?_
  refine full_cons (chart 306 seeds40 (by decide) b0306_1 b0306_7 b0306_11 b0306_13 b0306_17 b0306_19 b0306_23 b0306_29).property ?_
  refine full_cons (chart 307 seeds40 (by decide) b0307_1 b0307_7 b0307_11 b0307_13 b0307_17 b0307_19 b0307_23 b0307_29).property ?_
  refine full_cons (chart 308 seeds40 (by decide) b0308_1 b0308_7 b0308_11 b0308_13 b0308_17 b0308_19 b0308_23 b0308_29).property ?_
  refine full_cons (chart 309 seeds40 (by decide) b0309_1 b0309_7 b0309_11 b0309_13 b0309_17 b0309_19 b0309_23 b0309_29).property ?_
  refine full_cons (chart 310 seeds40 (by decide) b0310_1 b0310_7 b0310_11 b0310_13 b0310_17 b0310_19 b0310_23 b0310_29).property ?_
  refine full_cons (chart 311 seeds40 (by decide) b0311_1 b0311_7 b0311_11 b0311_13 b0311_17 b0311_19 b0311_23 b0311_29).property ?_
  refine full_cons (chart 312 seeds40 (by decide) b0312_1 b0312_7 b0312_11 b0312_13 b0312_17 b0312_19 b0312_23 b0312_29).property ?_
  refine full_cons (chart 313 seeds40 (by decide) b0313_1 b0313_7 b0313_11 b0313_13 b0313_17 b0313_19 b0313_23 b0313_29).property ?_
  refine full_cons (chart 314 seeds40 (by decide) b0314_1 b0314_7 b0314_11 b0314_13 b0314_17 b0314_19 b0314_23 b0314_29).property ?_
  refine full_cons (chart 315 seeds40 (by decide) b0315_1 b0315_7 b0315_11 b0315_13 b0315_17 b0315_19 b0315_23 b0315_29).property ?_
  refine full_cons (chart 316 seeds41 (by decide) b0316_1 b0316_7 b0316_11 b0316_13 b0316_17 b0316_19 b0316_23 b0316_29).property ?_
  refine full_cons (chart 317 seeds41 (by decide) b0317_1 b0317_7 b0317_11 b0317_13 b0317_17 b0317_19 b0317_23 b0317_29).property ?_
  refine full_cons (chart 318 seeds41 (by decide) b0318_1 b0318_7 b0318_11 b0318_13 b0318_17 b0318_19 b0318_23 b0318_29).property ?_
  refine full_cons (chart 319 seeds41 (by decide) b0319_1 b0319_7 b0319_11 b0319_13 b0319_17 b0319_19 b0319_23 b0319_29).property ?_
  trivial

theorem go300 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 280 s)
    (z : Across0300 c s) : Valid c 300 z.out :=
  segment hc (take_full (drop_full runs07 0) 20) (by decide) hs z

theorem go320 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 300 s)
    (z : Across0320 c s) : Valid c 320 z.out :=
  segment hc (take_full (drop_full runs07 20) 20) (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs08 : FullSheets 320 V08 := by
  unfold V08
  refine full_cons (chart 320 seeds41 (by decide) b0320_1 b0320_7 b0320_11 b0320_13 b0320_17 b0320_19 b0320_23 b0320_29).property ?_
  refine full_cons (chart 321 seeds41 (by decide) b0321_1 b0321_7 b0321_11 b0321_13 b0321_17 b0321_19 b0321_23 b0321_29).property ?_
  refine full_cons (chart 322 seeds41 (by decide) b0322_1 b0322_7 b0322_11 b0322_13 b0322_17 b0322_19 b0322_23 b0322_29).property ?_
  refine full_cons (chart 323 seeds41 (by decide) b0323_1 b0323_7 b0323_11 b0323_13 b0323_17 b0323_19 b0323_23 b0323_29).property ?_
  refine full_cons (chart 324 seeds41 (by decide) b0324_1 b0324_7 b0324_11 b0324_13 b0324_17 b0324_19 b0324_23 b0324_29).property ?_
  refine full_cons (chart 325 seeds41 (by decide) b0325_1 b0325_7 b0325_11 b0325_13 b0325_17 b0325_19 b0325_23 b0325_29).property ?_
  refine full_cons (chart 326 seeds41 (by decide) b0326_1 b0326_7 b0326_11 b0326_13 b0326_17 b0326_19 b0326_23 b0326_29).property ?_
  refine full_cons (chart 327 seeds41 (by decide) b0327_1 b0327_7 b0327_11 b0327_13 b0327_17 b0327_19 b0327_23 b0327_29).property ?_
  refine full_cons (chart 328 seeds41 (by decide) b0328_1 b0328_7 b0328_11 b0328_13 b0328_17 b0328_19 b0328_23 b0328_29).property ?_
  refine full_cons (chart 329 seeds41 (by decide) b0329_1 b0329_7 b0329_11 b0329_13 b0329_17 b0329_19 b0329_23 b0329_29).property ?_
  refine full_cons (chart 330 seeds41 (by decide) b0330_1 b0330_7 b0330_11 b0330_13 b0330_17 b0330_19 b0330_23 b0330_29).property ?_
  refine full_cons (chart 331 seeds41 (by decide) b0331_1 b0331_7 b0331_11 b0331_13 b0331_17 b0331_19 b0331_23 b0331_29).property ?_
  refine full_cons (chart 332 seeds41 (by decide) b0332_1 b0332_7 b0332_11 b0332_13 b0332_17 b0332_19 b0332_23 b0332_29).property ?_
  refine full_cons (chart 333 seeds41 (by decide) b0333_1 b0333_7 b0333_11 b0333_13 b0333_17 b0333_19 b0333_23 b0333_29).property ?_
  refine full_cons (chart 334 seeds41 (by decide) b0334_1 b0334_7 b0334_11 b0334_13 b0334_17 b0334_19 b0334_23 b0334_29).property ?_
  refine full_cons (chart 335 seeds42 (by decide) b0335_1 b0335_7 b0335_11 b0335_13 b0335_17 b0335_19 b0335_23 b0335_29).property ?_
  refine full_cons (chart 336 seeds42 (by decide) b0336_1 b0336_7 b0336_11 b0336_13 b0336_17 b0336_19 b0336_23 b0336_29).property ?_
  refine full_cons (chart 337 seeds42 (by decide) b0337_1 b0337_7 b0337_11 b0337_13 b0337_17 b0337_19 b0337_23 b0337_29).property ?_
  refine full_cons (chart 338 seeds42 (by decide) b0338_1 b0338_7 b0338_11 b0338_13 b0338_17 b0338_19 b0338_23 b0338_29).property ?_
  refine full_cons (chart 339 seeds42 (by decide) b0339_1 b0339_7 b0339_11 b0339_13 b0339_17 b0339_19 b0339_23 b0339_29).property ?_
  refine full_cons (chart 340 seeds42 (by decide) b0340_1 b0340_7 b0340_11 b0340_13 b0340_17 b0340_19 b0340_23 b0340_29).property ?_
  refine full_cons (chart 341 seeds42 (by decide) b0341_1 b0341_7 b0341_11 b0341_13 b0341_17 b0341_19 b0341_23 b0341_29).property ?_
  refine full_cons (chart 342 seeds42 (by decide) b0342_1 b0342_7 b0342_11 b0342_13 b0342_17 b0342_19 b0342_23 b0342_29).property ?_
  refine full_cons (chart 343 seeds42 (by decide) b0343_1 b0343_7 b0343_11 b0343_13 b0343_17 b0343_19 b0343_23 b0343_29).property ?_
  refine full_cons (chart 344 seeds42 (by decide) b0344_1 b0344_7 b0344_11 b0344_13 b0344_17 b0344_19 b0344_23 b0344_29).property ?_
  refine full_cons (chart 345 seeds42 (by decide) b0345_1 b0345_7 b0345_11 b0345_13 b0345_17 b0345_19 b0345_23 b0345_29).property ?_
  refine full_cons (chart 346 seeds42 (by decide) b0346_1 b0346_7 b0346_11 b0346_13 b0346_17 b0346_19 b0346_23 b0346_29).property ?_
  refine full_cons (chart 347 seeds42 (by decide) b0347_1 b0347_7 b0347_11 b0347_13 b0347_17 b0347_19 b0347_23 b0347_29).property ?_
  refine full_cons (chart 348 seeds42 (by decide) b0348_1 b0348_7 b0348_11 b0348_13 b0348_17 b0348_19 b0348_23 b0348_29).property ?_
  refine full_cons (chart 349 seeds42 (by decide) b0349_1 b0349_7 b0349_11 b0349_13 b0349_17 b0349_19 b0349_23 b0349_29).property ?_
  refine full_cons (chart 350 seeds42 (by decide) b0350_1 b0350_7 b0350_11 b0350_13 b0350_17 b0350_19 b0350_23 b0350_29).property ?_
  refine full_cons (chart 351 seeds42 (by decide) b0351_1 b0351_7 b0351_11 b0351_13 b0351_17 b0351_19 b0351_23 b0351_29).property ?_
  refine full_cons (chart 352 seeds42 (by decide) b0352_1 b0352_7 b0352_11 b0352_13 b0352_17 b0352_19 b0352_23 b0352_29).property ?_
  refine full_cons (chart 353 seeds43 (by decide) b0353_1 b0353_7 b0353_11 b0353_13 b0353_17 b0353_19 b0353_23 b0353_29).property ?_
  refine full_cons (chart 354 seeds43 (by decide) b0354_1 b0354_7 b0354_11 b0354_13 b0354_17 b0354_19 b0354_23 b0354_29).property ?_
  refine full_cons (chart 355 seeds43 (by decide) b0355_1 b0355_7 b0355_11 b0355_13 b0355_17 b0355_19 b0355_23 b0355_29).property ?_
  refine full_cons (chart 356 seeds43 (by decide) b0356_1 b0356_7 b0356_11 b0356_13 b0356_17 b0356_19 b0356_23 b0356_29).property ?_
  refine full_cons (chart 357 seeds43 (by decide) b0357_1 b0357_7 b0357_11 b0357_13 b0357_17 b0357_19 b0357_23 b0357_29).property ?_
  refine full_cons (chart 358 seeds43 (by decide) b0358_1 b0358_7 b0358_11 b0358_13 b0358_17 b0358_19 b0358_23 b0358_29).property ?_
  refine full_cons (chart 359 seeds43 (by decide) b0359_1 b0359_7 b0359_11 b0359_13 b0359_17 b0359_19 b0359_23 b0359_29).property ?_
  trivial

theorem go340 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 320 s)
    (z : Across0340 c s) : Valid c 340 z.out :=
  segment hc (take_full (drop_full runs08 0) 20) (by decide) hs z

theorem go360 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 340 s)
    (z : Across0360 c s) : Valid c 360 z.out :=
  segment hc (take_full (drop_full runs08 20) 20) (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs09 : FullSheets 360 V09 := by
  unfold V09
  refine full_cons (chart 360 seeds43 (by decide) b0360_1 b0360_7 b0360_11 b0360_13 b0360_17 b0360_19 b0360_23 b0360_29).property ?_
  refine full_cons (chart 361 seeds43 (by decide) b0361_1 b0361_7 b0361_11 b0361_13 b0361_17 b0361_19 b0361_23 b0361_29).property ?_
  refine full_cons (chart 362 seeds43 (by decide) b0362_1 b0362_7 b0362_11 b0362_13 b0362_17 b0362_19 b0362_23 b0362_29).property ?_
  refine full_cons (chart 363 seeds43 (by decide) b0363_1 b0363_7 b0363_11 b0363_13 b0363_17 b0363_19 b0363_23 b0363_29).property ?_
  refine full_cons (chart 364 seeds43 (by decide) b0364_1 b0364_7 b0364_11 b0364_13 b0364_17 b0364_19 b0364_23 b0364_29).property ?_
  refine full_cons (chart 365 seeds43 (by decide) b0365_1 b0365_7 b0365_11 b0365_13 b0365_17 b0365_19 b0365_23 b0365_29).property ?_
  refine full_cons (chart 366 seeds43 (by decide) b0366_1 b0366_7 b0366_11 b0366_13 b0366_17 b0366_19 b0366_23 b0366_29).property ?_
  refine full_cons (chart 367 seeds43 (by decide) b0367_1 b0367_7 b0367_11 b0367_13 b0367_17 b0367_19 b0367_23 b0367_29).property ?_
  refine full_cons (chart 368 seeds43 (by decide) b0368_1 b0368_7 b0368_11 b0368_13 b0368_17 b0368_19 b0368_23 b0368_29).property ?_
  refine full_cons (chart 369 seeds43 (by decide) b0369_1 b0369_7 b0369_11 b0369_13 b0369_17 b0369_19 b0369_23 b0369_29).property ?_
  refine full_cons (chart 370 seeds43 (by decide) b0370_1 b0370_7 b0370_11 b0370_13 b0370_17 b0370_19 b0370_23 b0370_29).property ?_
  refine full_cons (chart 371 seeds44 (by decide) b0371_1 b0371_7 b0371_11 b0371_13 b0371_17 b0371_19 b0371_23 b0371_29).property ?_
  refine full_cons (chart 372 seeds44 (by decide) b0372_1 b0372_7 b0372_11 b0372_13 b0372_17 b0372_19 b0372_23 b0372_29).property ?_
  refine full_cons (chart 373 seeds44 (by decide) b0373_1 b0373_7 b0373_11 b0373_13 b0373_17 b0373_19 b0373_23 b0373_29).property ?_
  refine full_cons (chart 374 seeds44 (by decide) b0374_1 b0374_7 b0374_11 b0374_13 b0374_17 b0374_19 b0374_23 b0374_29).property ?_
  refine full_cons (chart 375 seeds44 (by decide) b0375_1 b0375_7 b0375_11 b0375_13 b0375_17 b0375_19 b0375_23 b0375_29).property ?_
  refine full_cons (chart 376 seeds44 (by decide) b0376_1 b0376_7 b0376_11 b0376_13 b0376_17 b0376_19 b0376_23 b0376_29).property ?_
  refine full_cons (chart 377 seeds44 (by decide) b0377_1 b0377_7 b0377_11 b0377_13 b0377_17 b0377_19 b0377_23 b0377_29).property ?_
  refine full_cons (chart 378 seeds44 (by decide) b0378_1 b0378_7 b0378_11 b0378_13 b0378_17 b0378_19 b0378_23 b0378_29).property ?_
  refine full_cons (chart 379 seeds44 (by decide) b0379_1 b0379_7 b0379_11 b0379_13 b0379_17 b0379_19 b0379_23 b0379_29).property ?_
  refine full_cons (chart 380 seeds44 (by decide) b0380_1 b0380_7 b0380_11 b0380_13 b0380_17 b0380_19 b0380_23 b0380_29).property ?_
  refine full_cons (chart 381 seeds44 (by decide) b0381_1 b0381_7 b0381_11 b0381_13 b0381_17 b0381_19 b0381_23 b0381_29).property ?_
  refine full_cons (chart 382 seeds44 (by decide) b0382_1 b0382_7 b0382_11 b0382_13 b0382_17 b0382_19 b0382_23 b0382_29).property ?_
  refine full_cons (chart 383 seeds44 (by decide) b0383_1 b0383_7 b0383_11 b0383_13 b0383_17 b0383_19 b0383_23 b0383_29).property ?_
  refine full_cons (chart 384 seeds44 (by decide) b0384_1 b0384_7 b0384_11 b0384_13 b0384_17 b0384_19 b0384_23 b0384_29).property ?_
  refine full_cons (chart 385 seeds44 (by decide) b0385_1 b0385_7 b0385_11 b0385_13 b0385_17 b0385_19 b0385_23 b0385_29).property ?_
  refine full_cons (chart 386 seeds44 (by decide) b0386_1 b0386_7 b0386_11 b0386_13 b0386_17 b0386_19 b0386_23 b0386_29).property ?_
  refine full_cons (chart 387 seeds44 (by decide) b0387_1 b0387_7 b0387_11 b0387_13 b0387_17 b0387_19 b0387_23 b0387_29).property ?_
  refine full_cons (chart 388 seeds44 (by decide) b0388_1 b0388_7 b0388_11 b0388_13 b0388_17 b0388_19 b0388_23 b0388_29).property ?_
  refine full_cons (chart 389 seeds44 (by decide) b0389_1 b0389_7 b0389_11 b0389_13 b0389_17 b0389_19 b0389_23 b0389_29).property ?_
  refine full_cons (chart 390 seeds44 (by decide) b0390_1 b0390_7 b0390_11 b0390_13 b0390_17 b0390_19 b0390_23 b0390_29).property ?_
  refine full_cons (chart 391 seeds44 (by decide) b0391_1 b0391_7 b0391_11 b0391_13 b0391_17 b0391_19 b0391_23 b0391_29).property ?_
  refine full_cons (chart 392 seeds45 (by decide) b0392_1 b0392_7 b0392_11 b0392_13 b0392_17 b0392_19 b0392_23 b0392_29).property ?_
  refine full_cons (chart 393 seeds45 (by decide) b0393_1 b0393_7 b0393_11 b0393_13 b0393_17 b0393_19 b0393_23 b0393_29).property ?_
  refine full_cons (chart 394 seeds45 (by decide) b0394_1 b0394_7 b0394_11 b0394_13 b0394_17 b0394_19 b0394_23 b0394_29).property ?_
  refine full_cons (chart 395 seeds45 (by decide) b0395_1 b0395_7 b0395_11 b0395_13 b0395_17 b0395_19 b0395_23 b0395_29).property ?_
  refine full_cons (chart 396 seeds45 (by decide) b0396_1 b0396_7 b0396_11 b0396_13 b0396_17 b0396_19 b0396_23 b0396_29).property ?_
  refine full_cons (chart 397 seeds45 (by decide) b0397_1 b0397_7 b0397_11 b0397_13 b0397_17 b0397_19 b0397_23 b0397_29).property ?_
  refine full_cons (chart 398 seeds45 (by decide) b0398_1 b0398_7 b0398_11 b0398_13 b0398_17 b0398_19 b0398_23 b0398_29).property ?_
  refine full_cons (chart 399 seeds45 (by decide) b0399_1 b0399_7 b0399_11 b0399_13 b0399_17 b0399_19 b0399_23 b0399_29).property ?_
  trivial

theorem go380 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 360 s)
    (z : Across0380 c s) : Valid c 380 z.out :=
  segment hc (take_full (drop_full runs09 0) 20) (by decide) hs z

theorem go400 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 380 s)
    (z : Across0400 c s) : Valid c 400 z.out :=
  segment hc (take_full (drop_full runs09 20) 20) (by decide) hs z

theorem page400q3v1 (hc : Sound c3v1) : Valid c3v1 400 end400q3v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q3v1 hc) end260q3v1) end280q3v1) end300q3v1) end320q3v1) end340q3v1) end360q3v1) end380q3v1) end400q3v1
theorem page400q3v2 (hc : Sound c3v2) : Valid c3v2 400 end400q3v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q3v2 hc) end260q3v2) end280q3v2) end300q3v2) end320q3v2) end340q3v2) end360q3v2) end380q3v2) end400q3v2
theorem page400q4v1 (hc : Sound c4v1) : Valid c4v1 400 end400q4v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q4v1 hc) end260q4v1) end280q4v1) end300q4v1) end320q4v1) end340q4v1) end360q4v1) end380q4v1) end400q4v1
theorem page400q5v1 (hc : Sound c5v1) : Valid c5v1 400 end400q5v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q5v1 hc) end260q5v1) end280q5v1) end300q5v1) end320q5v1) end340q5v1) end360q5v1) end380q5v1) end400q5v1
theorem page400q5v2 (hc : Sound c5v2) : Valid c5v2 400 end400q5v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q5v2 hc) end260q5v2) end280q5v2) end300q5v2) end320q5v2) end340q5v2) end360q5v2) end380q5v2) end400q5v2
theorem page400q5v3 (hc : Sound c5v3) : Valid c5v3 400 end400q5v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q5v3 hc) end260q5v3) end280q5v3) end300q5v3) end320q5v3) end340q5v3) end360q5v3) end380q5v3) end400q5v3
theorem page400q5v4 (hc : Sound c5v4) : Valid c5v4 400 end400q5v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q5v4 hc) end260q5v4) end280q5v4) end300q5v4) end320q5v4) end340q5v4) end360q5v4) end380q5v4) end400q5v4
theorem page400q7v0 (hc : Sound c7v0) : Valid c7v0 400 end400q7v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q7v0 hc) end260q7v0) end280q7v0) end300q7v0) end320q7v0) end340q7v0) end360q7v0) end380q7v0) end400q7v0
theorem page400q8v1 (hc : Sound c8v1) : Valid c8v1 400 end400q8v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q8v1 hc) end260q8v1) end280q8v1) end300q8v1) end320q8v1) end340q8v1) end360q8v1) end380q8v1) end400q8v1
theorem page400q9v1 (hc : Sound c9v1) : Valid c9v1 400 end400q9v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q9v1 hc) end260q9v1) end280q9v1) end300q9v1) end320q9v1) end340q9v1) end360q9v1) end380q9v1) end400q9v1
theorem page400q9v2 (hc : Sound c9v2) : Valid c9v2 400 end400q9v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q9v2 hc) end260q9v2) end280q9v2) end300q9v2) end320q9v2) end340q9v2) end360q9v2) end380q9v2) end400q9v2
theorem page400q11v0 (hc : Sound c11v0) : Valid c11v0 400 end400q11v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q11v0 hc) end260q11v0) end280q11v0) end300q11v0) end320q11v0) end340q11v0) end360q11v0) end380q11v0) end400q11v0
theorem page400q12v1 (hc : Sound c12v1) : Valid c12v1 400 end400q12v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q12v1 hc) end260q12v1) end280q12v1) end300q12v1) end320q12v1) end340q12v1) end360q12v1) end380q12v1) end400q12v1
theorem page400q12v5 (hc : Sound c12v5) : Valid c12v5 400 end400q12v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q12v5 hc) end260q12v5) end280q12v5) end300q12v5) end320q12v5) end340q12v5) end360q12v5) end380q12v5) end400q12v5
theorem page400q13v0 (hc : Sound c13v0) : Valid c13v0 400 end400q13v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q13v0 hc) end260q13v0) end280q13v0) end300q13v0) end320q13v0) end340q13v0) end360q13v0) end380q13v0) end400q13v0
theorem page400q15v1 (hc : Sound c15v1) : Valid c15v1 400 end400q15v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v1 hc) end260q15v1) end280q15v1) end300q15v1) end320q15v1) end340q15v1) end360q15v1) end380q15v1) end400q15v1
theorem page400q15v2 (hc : Sound c15v2) : Valid c15v2 400 end400q15v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v2 hc) end260q15v2) end280q15v2) end300q15v2) end320q15v2) end340q15v2) end360q15v2) end380q15v2) end400q15v2
theorem page400q15v4 (hc : Sound c15v4) : Valid c15v4 400 end400q15v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v4 hc) end260q15v4) end280q15v4) end300q15v4) end320q15v4) end340q15v4) end360q15v4) end380q15v4) end400q15v4
theorem page400q15v7 (hc : Sound c15v7) : Valid c15v7 400 end400q15v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v7 hc) end260q15v7) end280q15v7) end300q15v7) end320q15v7) end340q15v7) end360q15v7) end380q15v7) end400q15v7
theorem page400q15v8 (hc : Sound c15v8) : Valid c15v8 400 end400q15v8.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v8 hc) end260q15v8) end280q15v8) end300q15v8) end320q15v8) end340q15v8) end360q15v8) end380q15v8) end400q15v8
theorem page400q15v11 (hc : Sound c15v11) : Valid c15v11 400 end400q15v11.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v11 hc) end260q15v11) end280q15v11) end300q15v11) end320q15v11) end340q15v11) end360q15v11) end380q15v11) end400q15v11
theorem page400q15v13 (hc : Sound c15v13) : Valid c15v13 400 end400q15v13.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v13 hc) end260q15v13) end280q15v13) end300q15v13) end320q15v13) end340q15v13) end360q15v13) end380q15v13) end400q15v13
theorem page400q15v14 (hc : Sound c15v14) : Valid c15v14 400 end400q15v14.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q15v14 hc) end260q15v14) end280q15v14) end300q15v14) end320q15v14) end340q15v14) end360q15v14) end380q15v14) end400q15v14
theorem page400q16v1 (hc : Sound c16v1) : Valid c16v1 400 end400q16v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q16v1 hc) end260q16v1) end280q16v1) end300q16v1) end320q16v1) end340q16v1) end360q16v1) end380q16v1) end400q16v1
theorem page400q17v0 (hc : Sound c17v0) : Valid c17v0 400 end400q17v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q17v0 hc) end260q17v0) end280q17v0) end300q17v0) end320q17v0) end340q17v0) end360q17v0) end380q17v0) end400q17v0
theorem page400q19v0 (hc : Sound c19v0) : Valid c19v0 400 end400q19v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q19v0 hc) end260q19v0) end280q19v0) end300q19v0) end320q19v0) end340q19v0) end360q19v0) end380q19v0) end400q19v0
theorem page400q20v1 (hc : Sound c20v1) : Valid c20v1 400 end400q20v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q20v1 hc) end260q20v1) end280q20v1) end300q20v1) end320q20v1) end340q20v1) end360q20v1) end380q20v1) end400q20v1
theorem page400q20v3 (hc : Sound c20v3) : Valid c20v3 400 end400q20v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q20v3 hc) end260q20v3) end280q20v3) end300q20v3) end320q20v3) end340q20v3) end360q20v3) end380q20v3) end400q20v3
theorem page400q20v7 (hc : Sound c20v7) : Valid c20v7 400 end400q20v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q20v7 hc) end260q20v7) end280q20v7) end300q20v7) end320q20v7) end340q20v7) end360q20v7) end380q20v7) end400q20v7
theorem page400q20v9 (hc : Sound c20v9) : Valid c20v9 400 end400q20v9.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q20v9 hc) end260q20v9) end280q20v9) end300q20v9) end320q20v9) end340q20v9) end360q20v9) end380q20v9) end400q20v9
theorem page400q21v1 (hc : Sound c21v1) : Valid c21v1 400 end400q21v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q21v1 hc) end260q21v1) end280q21v1) end300q21v1) end320q21v1) end340q21v1) end360q21v1) end380q21v1) end400q21v1
theorem page400q21v2 (hc : Sound c21v2) : Valid c21v2 400 end400q21v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q21v2 hc) end260q21v2) end280q21v2) end300q21v2) end320q21v2) end340q21v2) end360q21v2) end380q21v2) end400q21v2
theorem page400q23v0 (hc : Sound c23v0) : Valid c23v0 400 end400q23v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q23v0 hc) end260q23v0) end280q23v0) end300q23v0) end320q23v0) end340q23v0) end360q23v0) end380q23v0) end400q23v0
theorem page400q24v1 (hc : Sound c24v1) : Valid c24v1 400 end400q24v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q24v1 hc) end260q24v1) end280q24v1) end300q24v1) end320q24v1) end340q24v1) end360q24v1) end380q24v1) end400q24v1
theorem page400q24v5 (hc : Sound c24v5) : Valid c24v5 400 end400q24v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q24v5 hc) end260q24v5) end280q24v5) end300q24v5) end320q24v5) end340q24v5) end360q24v5) end380q24v5) end400q24v5
theorem page400q25v1 (hc : Sound c25v1) : Valid c25v1 400 end400q25v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q25v1 hc) end260q25v1) end280q25v1) end300q25v1) end320q25v1) end340q25v1) end360q25v1) end380q25v1) end400q25v1
theorem page400q25v2 (hc : Sound c25v2) : Valid c25v2 400 end400q25v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q25v2 hc) end260q25v2) end280q25v2) end300q25v2) end320q25v2) end340q25v2) end360q25v2) end380q25v2) end400q25v2
theorem page400q25v3 (hc : Sound c25v3) : Valid c25v3 400 end400q25v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q25v3 hc) end260q25v3) end280q25v3) end300q25v3) end320q25v3) end340q25v3) end360q25v3) end380q25v3) end400q25v3
theorem page400q25v4 (hc : Sound c25v4) : Valid c25v4 400 end400q25v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q25v4 hc) end260q25v4) end280q25v4) end300q25v4) end320q25v4) end340q25v4) end360q25v4) end380q25v4) end400q25v4
theorem page400q27v1 (hc : Sound c27v1) : Valid c27v1 400 end400q27v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q27v1 hc) end260q27v1) end280q27v1) end300q27v1) end320q27v1) end340q27v1) end360q27v1) end380q27v1) end400q27v1
theorem page400q27v2 (hc : Sound c27v2) : Valid c27v2 400 end400q27v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q27v2 hc) end260q27v2) end280q27v2) end300q27v2) end320q27v2) end340q27v2) end360q27v2) end380q27v2) end400q27v2
theorem page400q28v1 (hc : Sound c28v1) : Valid c28v1 400 end400q28v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q28v1 hc) end260q28v1) end280q28v1) end300q28v1) end320q28v1) end340q28v1) end360q28v1) end380q28v1) end400q28v1
theorem page400q29v0 (hc : Sound c29v0) : Valid c29v0 400 end400q29v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q29v0 hc) end260q29v0) end280q29v0) end300q29v0) end320q29v0) end340q29v0) end360q29v0) end380q29v0) end400q29v0
theorem page400q31v0 (hc : Sound c31v0) : Valid c31v0 400 end400q31v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q31v0 hc) end260q31v0) end280q31v0) end300q31v0) end320q31v0) end340q31v0) end360q31v0) end380q31v0) end400q31v0
theorem page400q32v1 (hc : Sound c32v1) : Valid c32v1 400 end400q32v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q32v1 hc) end260q32v1) end280q32v1) end300q32v1) end320q32v1) end340q32v1) end360q32v1) end380q32v1) end400q32v1
theorem page400q33v1 (hc : Sound c33v1) : Valid c33v1 400 end400q33v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q33v1 hc) end260q33v1) end280q33v1) end300q33v1) end320q33v1) end340q33v1) end360q33v1) end380q33v1) end400q33v1
theorem page400q33v2 (hc : Sound c33v2) : Valid c33v2 400 end400q33v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q33v2 hc) end260q33v2) end280q33v2) end300q33v2) end320q33v2) end340q33v2) end360q33v2) end380q33v2) end400q33v2
theorem page400q35v1 (hc : Sound c35v1) : Valid c35v1 400 end400q35v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q35v1 hc) end260q35v1) end280q35v1) end300q35v1) end320q35v1) end340q35v1) end360q35v1) end380q35v1) end400q35v1
theorem page400q35v2 (hc : Sound c35v2) : Valid c35v2 400 end400q35v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q35v2 hc) end260q35v2) end280q35v2) end300q35v2) end320q35v2) end340q35v2) end360q35v2) end380q35v2) end400q35v2
theorem page400q35v3 (hc : Sound c35v3) : Valid c35v3 400 end400q35v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q35v3 hc) end260q35v3) end280q35v3) end300q35v3) end320q35v3) end340q35v3) end360q35v3) end380q35v3) end400q35v3
theorem page400q35v4 (hc : Sound c35v4) : Valid c35v4 400 end400q35v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q35v4 hc) end260q35v4) end280q35v4) end300q35v4) end320q35v4) end340q35v4) end360q35v4) end380q35v4) end400q35v4
theorem page400q36v1 (hc : Sound c36v1) : Valid c36v1 400 end400q36v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q36v1 hc) end260q36v1) end280q36v1) end300q36v1) end320q36v1) end340q36v1) end360q36v1) end380q36v1) end400q36v1
theorem page400q36v5 (hc : Sound c36v5) : Valid c36v5 400 end400q36v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q36v5 hc) end260q36v5) end280q36v5) end300q36v5) end320q36v5) end340q36v5) end360q36v5) end380q36v5) end400q36v5
theorem page400q37v0 (hc : Sound c37v0) : Valid c37v0 400 end400q37v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q37v0 hc) end260q37v0) end280q37v0) end300q37v0) end320q37v0) end340q37v0) end360q37v0) end380q37v0) end400q37v0
theorem page400q39v1 (hc : Sound c39v1) : Valid c39v1 400 end400q39v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q39v1 hc) end260q39v1) end280q39v1) end300q39v1) end320q39v1) end340q39v1) end360q39v1) end380q39v1) end400q39v1
theorem page400q39v2 (hc : Sound c39v2) : Valid c39v2 400 end400q39v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q39v2 hc) end260q39v2) end280q39v2) end300q39v2) end320q39v2) end340q39v2) end360q39v2) end380q39v2) end400q39v2
theorem page400q40v1 (hc : Sound c40v1) : Valid c40v1 400 end400q40v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q40v1 hc) end260q40v1) end280q40v1) end300q40v1) end320q40v1) end340q40v1) end360q40v1) end380q40v1) end400q40v1
theorem page400q40v3 (hc : Sound c40v3) : Valid c40v3 400 end400q40v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q40v3 hc) end260q40v3) end280q40v3) end300q40v3) end320q40v3) end340q40v3) end360q40v3) end380q40v3) end400q40v3
theorem page400q40v7 (hc : Sound c40v7) : Valid c40v7 400 end400q40v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q40v7 hc) end260q40v7) end280q40v7) end300q40v7) end320q40v7) end340q40v7) end360q40v7) end380q40v7) end400q40v7
theorem page400q40v9 (hc : Sound c40v9) : Valid c40v9 400 end400q40v9.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q40v9 hc) end260q40v9) end280q40v9) end300q40v9) end320q40v9) end340q40v9) end360q40v9) end380q40v9) end400q40v9
theorem page400q41v0 (hc : Sound c41v0) : Valid c41v0 400 end400q41v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q41v0 hc) end260q41v0) end280q41v0) end300q41v0) end320q41v0) end340q41v0) end360q41v0) end380q41v0) end400q41v0
theorem page400q43v0 (hc : Sound c43v0) : Valid c43v0 400 end400q43v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q43v0 hc) end260q43v0) end280q43v0) end300q43v0) end320q43v0) end340q43v0) end360q43v0) end380q43v0) end400q43v0
theorem page400q44v1 (hc : Sound c44v1) : Valid c44v1 400 end400q44v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q44v1 hc) end260q44v1) end280q44v1) end300q44v1) end320q44v1) end340q44v1) end360q44v1) end380q44v1) end400q44v1
theorem page400q45v1 (hc : Sound c45v1) : Valid c45v1 400 end400q45v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v1 hc) end260q45v1) end280q45v1) end300q45v1) end320q45v1) end340q45v1) end360q45v1) end380q45v1) end400q45v1
theorem page400q45v2 (hc : Sound c45v2) : Valid c45v2 400 end400q45v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v2 hc) end260q45v2) end280q45v2) end300q45v2) end320q45v2) end340q45v2) end360q45v2) end380q45v2) end400q45v2
theorem page400q45v4 (hc : Sound c45v4) : Valid c45v4 400 end400q45v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v4 hc) end260q45v4) end280q45v4) end300q45v4) end320q45v4) end340q45v4) end360q45v4) end380q45v4) end400q45v4
theorem page400q45v7 (hc : Sound c45v7) : Valid c45v7 400 end400q45v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v7 hc) end260q45v7) end280q45v7) end300q45v7) end320q45v7) end340q45v7) end360q45v7) end380q45v7) end400q45v7
theorem page400q45v8 (hc : Sound c45v8) : Valid c45v8 400 end400q45v8.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v8 hc) end260q45v8) end280q45v8) end300q45v8) end320q45v8) end340q45v8) end360q45v8) end380q45v8) end400q45v8
theorem page400q45v11 (hc : Sound c45v11) : Valid c45v11 400 end400q45v11.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v11 hc) end260q45v11) end280q45v11) end300q45v11) end320q45v11) end340q45v11) end360q45v11) end380q45v11) end400q45v11
theorem page400q45v13 (hc : Sound c45v13) : Valid c45v13 400 end400q45v13.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v13 hc) end260q45v13) end280q45v13) end300q45v13) end320q45v13) end340q45v13) end360q45v13) end380q45v13) end400q45v13
theorem page400q45v14 (hc : Sound c45v14) : Valid c45v14 400 end400q45v14.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q45v14 hc) end260q45v14) end280q45v14) end300q45v14) end320q45v14) end340q45v14) end360q45v14) end380q45v14) end400q45v14
theorem page400q47v0 (hc : Sound c47v0) : Valid c47v0 400 end400q47v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q47v0 hc) end260q47v0) end280q47v0) end300q47v0) end320q47v0) end340q47v0) end360q47v0) end380q47v0) end400q47v0
theorem page400q48v1 (hc : Sound c48v1) : Valid c48v1 400 end400q48v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q48v1 hc) end260q48v1) end280q48v1) end300q48v1) end320q48v1) end340q48v1) end360q48v1) end380q48v1) end400q48v1
theorem page400q48v5 (hc : Sound c48v5) : Valid c48v5 400 end400q48v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q48v5 hc) end260q48v5) end280q48v5) end300q48v5) end320q48v5) end340q48v5) end360q48v5) end380q48v5) end400q48v5
theorem page400q49v0 (hc : Sound c49v0) : Valid c49v0 400 end400q49v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q49v0 hc) end260q49v0) end280q49v0) end300q49v0) end320q49v0) end340q49v0) end360q49v0) end380q49v0) end400q49v0
theorem page400q51v1 (hc : Sound c51v1) : Valid c51v1 400 end400q51v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q51v1 hc) end260q51v1) end280q51v1) end300q51v1) end320q51v1) end340q51v1) end360q51v1) end380q51v1) end400q51v1
theorem page400q51v2 (hc : Sound c51v2) : Valid c51v2 400 end400q51v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q51v2 hc) end260q51v2) end280q51v2) end300q51v2) end320q51v2) end340q51v2) end360q51v2) end380q51v2) end400q51v2
theorem page400q52v1 (hc : Sound c52v1) : Valid c52v1 400 end400q52v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q52v1 hc) end260q52v1) end280q52v1) end300q52v1) end320q52v1) end340q52v1) end360q52v1) end380q52v1) end400q52v1
theorem page400q53v0 (hc : Sound c53v0) : Valid c53v0 400 end400q53v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q53v0 hc) end260q53v0) end280q53v0) end300q53v0) end320q53v0) end340q53v0) end360q53v0) end380q53v0) end400q53v0
theorem page400q55v1 (hc : Sound c55v1) : Valid c55v1 400 end400q55v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q55v1 hc) end260q55v1) end280q55v1) end300q55v1) end320q55v1) end340q55v1) end360q55v1) end380q55v1) end400q55v1
theorem page400q55v2 (hc : Sound c55v2) : Valid c55v2 400 end400q55v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q55v2 hc) end260q55v2) end280q55v2) end300q55v2) end320q55v2) end340q55v2) end360q55v2) end380q55v2) end400q55v2
theorem page400q55v3 (hc : Sound c55v3) : Valid c55v3 400 end400q55v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q55v3 hc) end260q55v3) end280q55v3) end300q55v3) end320q55v3) end340q55v3) end360q55v3) end380q55v3) end400q55v3
theorem page400q55v4 (hc : Sound c55v4) : Valid c55v4 400 end400q55v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q55v4 hc) end260q55v4) end280q55v4) end300q55v4) end320q55v4) end340q55v4) end360q55v4) end380q55v4) end400q55v4
theorem page400q56v1 (hc : Sound c56v1) : Valid c56v1 400 end400q56v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q56v1 hc) end260q56v1) end280q56v1) end300q56v1) end320q56v1) end340q56v1) end360q56v1) end380q56v1) end400q56v1
theorem page400q57v1 (hc : Sound c57v1) : Valid c57v1 400 end400q57v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q57v1 hc) end260q57v1) end280q57v1) end300q57v1) end320q57v1) end340q57v1) end360q57v1) end380q57v1) end400q57v1
theorem page400q57v2 (hc : Sound c57v2) : Valid c57v2 400 end400q57v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q57v2 hc) end260q57v2) end280q57v2) end300q57v2) end320q57v2) end340q57v2) end360q57v2) end380q57v2) end400q57v2
theorem page400q59v0 (hc : Sound c59v0) : Valid c59v0 400 end400q59v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q59v0 hc) end260q59v0) end280q59v0) end300q59v0) end320q59v0) end340q59v0) end360q59v0) end380q59v0) end400q59v0
theorem page400q60v1 (hc : Sound c60v1) : Valid c60v1 400 end400q60v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v1 hc) end260q60v1) end280q60v1) end300q60v1) end320q60v1) end340q60v1) end360q60v1) end380q60v1) end400q60v1
theorem page400q60v7 (hc : Sound c60v7) : Valid c60v7 400 end400q60v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v7 hc) end260q60v7) end280q60v7) end300q60v7) end320q60v7) end340q60v7) end360q60v7) end380q60v7) end400q60v7
theorem page400q60v11 (hc : Sound c60v11) : Valid c60v11 400 end400q60v11.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v11 hc) end260q60v11) end280q60v11) end300q60v11) end320q60v11) end340q60v11) end360q60v11) end380q60v11) end400q60v11
theorem page400q60v13 (hc : Sound c60v13) : Valid c60v13 400 end400q60v13.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v13 hc) end260q60v13) end280q60v13) end300q60v13) end320q60v13) end340q60v13) end360q60v13) end380q60v13) end400q60v13
theorem page400q60v17 (hc : Sound c60v17) : Valid c60v17 400 end400q60v17.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v17 hc) end260q60v17) end280q60v17) end300q60v17) end320q60v17) end340q60v17) end360q60v17) end380q60v17) end400q60v17
theorem page400q60v19 (hc : Sound c60v19) : Valid c60v19 400 end400q60v19.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v19 hc) end260q60v19) end280q60v19) end300q60v19) end320q60v19) end340q60v19) end360q60v19) end380q60v19) end400q60v19
theorem page400q60v23 (hc : Sound c60v23) : Valid c60v23 400 end400q60v23.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v23 hc) end260q60v23) end280q60v23) end300q60v23) end320q60v23) end340q60v23) end360q60v23) end380q60v23) end400q60v23
theorem page400q60v29 (hc : Sound c60v29) : Valid c60v29 400 end400q60v29.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q60v29 hc) end260q60v29) end280q60v29) end300q60v29) end320q60v29) end340q60v29) end360q60v29) end380q60v29) end400q60v29
theorem page400q61v0 (hc : Sound c61v0) : Valid c61v0 400 end400q61v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q61v0 hc) end260q61v0) end280q61v0) end300q61v0) end320q61v0) end340q61v0) end360q61v0) end380q61v0) end400q61v0
theorem page400q63v1 (hc : Sound c63v1) : Valid c63v1 400 end400q63v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q63v1 hc) end260q63v1) end280q63v1) end300q63v1) end320q63v1) end340q63v1) end360q63v1) end380q63v1) end400q63v1
theorem page400q63v2 (hc : Sound c63v2) : Valid c63v2 400 end400q63v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q63v2 hc) end260q63v2) end280q63v2) end300q63v2) end320q63v2) end340q63v2) end360q63v2) end380q63v2) end400q63v2
theorem page400q64v1 (hc : Sound c64v1) : Valid c64v1 400 end400q64v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q64v1 hc) end260q64v1) end280q64v1) end300q64v1) end320q64v1) end340q64v1) end360q64v1) end380q64v1) end400q64v1
theorem page400q65v1 (hc : Sound c65v1) : Valid c65v1 400 end400q65v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q65v1 hc) end260q65v1) end280q65v1) end300q65v1) end320q65v1) end340q65v1) end360q65v1) end380q65v1) end400q65v1
theorem page400q65v2 (hc : Sound c65v2) : Valid c65v2 400 end400q65v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q65v2 hc) end260q65v2) end280q65v2) end300q65v2) end320q65v2) end340q65v2) end360q65v2) end380q65v2) end400q65v2
theorem page400q65v3 (hc : Sound c65v3) : Valid c65v3 400 end400q65v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q65v3 hc) end260q65v3) end280q65v3) end300q65v3) end320q65v3) end340q65v3) end360q65v3) end380q65v3) end400q65v3
theorem page400q65v4 (hc : Sound c65v4) : Valid c65v4 400 end400q65v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q65v4 hc) end260q65v4) end280q65v4) end300q65v4) end320q65v4) end340q65v4) end360q65v4) end380q65v4) end400q65v4
theorem page400q67v0 (hc : Sound c67v0) : Valid c67v0 400 end400q67v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q67v0 hc) end260q67v0) end280q67v0) end300q67v0) end320q67v0) end340q67v0) end360q67v0) end380q67v0) end400q67v0
theorem page400q68v1 (hc : Sound c68v1) : Valid c68v1 400 end400q68v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q68v1 hc) end260q68v1) end280q68v1) end300q68v1) end320q68v1) end340q68v1) end360q68v1) end380q68v1) end400q68v1
theorem page400q69v1 (hc : Sound c69v1) : Valid c69v1 400 end400q69v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q69v1 hc) end260q69v1) end280q69v1) end300q69v1) end320q69v1) end340q69v1) end360q69v1) end380q69v1) end400q69v1
theorem page400q69v2 (hc : Sound c69v2) : Valid c69v2 400 end400q69v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q69v2 hc) end260q69v2) end280q69v2) end300q69v2) end320q69v2) end340q69v2) end360q69v2) end380q69v2) end400q69v2
theorem page400q71v0 (hc : Sound c71v0) : Valid c71v0 400 end400q71v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q71v0 hc) end260q71v0) end280q71v0) end300q71v0) end320q71v0) end340q71v0) end360q71v0) end380q71v0) end400q71v0
theorem page400q72v1 (hc : Sound c72v1) : Valid c72v1 400 end400q72v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q72v1 hc) end260q72v1) end280q72v1) end300q72v1) end320q72v1) end340q72v1) end360q72v1) end380q72v1) end400q72v1
theorem page400q72v5 (hc : Sound c72v5) : Valid c72v5 400 end400q72v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q72v5 hc) end260q72v5) end280q72v5) end300q72v5) end320q72v5) end340q72v5) end360q72v5) end380q72v5) end400q72v5
theorem page400q73v0 (hc : Sound c73v0) : Valid c73v0 400 end400q73v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q73v0 hc) end260q73v0) end280q73v0) end300q73v0) end320q73v0) end340q73v0) end360q73v0) end380q73v0) end400q73v0
theorem page400q75v1 (hc : Sound c75v1) : Valid c75v1 400 end400q75v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v1 hc) end260q75v1) end280q75v1) end300q75v1) end320q75v1) end340q75v1) end360q75v1) end380q75v1) end400q75v1
theorem page400q75v2 (hc : Sound c75v2) : Valid c75v2 400 end400q75v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v2 hc) end260q75v2) end280q75v2) end300q75v2) end320q75v2) end340q75v2) end360q75v2) end380q75v2) end400q75v2
theorem page400q75v4 (hc : Sound c75v4) : Valid c75v4 400 end400q75v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v4 hc) end260q75v4) end280q75v4) end300q75v4) end320q75v4) end340q75v4) end360q75v4) end380q75v4) end400q75v4
theorem page400q75v7 (hc : Sound c75v7) : Valid c75v7 400 end400q75v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v7 hc) end260q75v7) end280q75v7) end300q75v7) end320q75v7) end340q75v7) end360q75v7) end380q75v7) end400q75v7
theorem page400q75v8 (hc : Sound c75v8) : Valid c75v8 400 end400q75v8.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v8 hc) end260q75v8) end280q75v8) end300q75v8) end320q75v8) end340q75v8) end360q75v8) end380q75v8) end400q75v8
theorem page400q75v11 (hc : Sound c75v11) : Valid c75v11 400 end400q75v11.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v11 hc) end260q75v11) end280q75v11) end300q75v11) end320q75v11) end340q75v11) end360q75v11) end380q75v11) end400q75v11
theorem page400q75v13 (hc : Sound c75v13) : Valid c75v13 400 end400q75v13.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v13 hc) end260q75v13) end280q75v13) end300q75v13) end320q75v13) end340q75v13) end360q75v13) end380q75v13) end400q75v13
theorem page400q75v14 (hc : Sound c75v14) : Valid c75v14 400 end400q75v14.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q75v14 hc) end260q75v14) end280q75v14) end300q75v14) end320q75v14) end340q75v14) end360q75v14) end380q75v14) end400q75v14
theorem page400q76v1 (hc : Sound c76v1) : Valid c76v1 400 end400q76v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q76v1 hc) end260q76v1) end280q76v1) end300q76v1) end320q76v1) end340q76v1) end360q76v1) end380q76v1) end400q76v1
theorem page400q77v0 (hc : Sound c77v0) : Valid c77v0 400 end400q77v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q77v0 hc) end260q77v0) end280q77v0) end300q77v0) end320q77v0) end340q77v0) end360q77v0) end380q77v0) end400q77v0
theorem page400q79v0 (hc : Sound c79v0) : Valid c79v0 400 end400q79v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q79v0 hc) end260q79v0) end280q79v0) end300q79v0) end320q79v0) end340q79v0) end360q79v0) end380q79v0) end400q79v0
theorem page400q80v1 (hc : Sound c80v1) : Valid c80v1 400 end400q80v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q80v1 hc) end260q80v1) end280q80v1) end300q80v1) end320q80v1) end340q80v1) end360q80v1) end380q80v1) end400q80v1
theorem page400q80v3 (hc : Sound c80v3) : Valid c80v3 400 end400q80v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q80v3 hc) end260q80v3) end280q80v3) end300q80v3) end320q80v3) end340q80v3) end360q80v3) end380q80v3) end400q80v3
theorem page400q80v7 (hc : Sound c80v7) : Valid c80v7 400 end400q80v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q80v7 hc) end260q80v7) end280q80v7) end300q80v7) end320q80v7) end340q80v7) end360q80v7) end380q80v7) end400q80v7
theorem page400q80v9 (hc : Sound c80v9) : Valid c80v9 400 end400q80v9.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q80v9 hc) end260q80v9) end280q80v9) end300q80v9) end320q80v9) end340q80v9) end360q80v9) end380q80v9) end400q80v9
theorem page400q81v1 (hc : Sound c81v1) : Valid c81v1 400 end400q81v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q81v1 hc) end260q81v1) end280q81v1) end300q81v1) end320q81v1) end340q81v1) end360q81v1) end380q81v1) end400q81v1
theorem page400q81v2 (hc : Sound c81v2) : Valid c81v2 400 end400q81v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q81v2 hc) end260q81v2) end280q81v2) end300q81v2) end320q81v2) end340q81v2) end360q81v2) end380q81v2) end400q81v2
theorem page400q83v0 (hc : Sound c83v0) : Valid c83v0 400 end400q83v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q83v0 hc) end260q83v0) end280q83v0) end300q83v0) end320q83v0) end340q83v0) end360q83v0) end380q83v0) end400q83v0
theorem page400q84v1 (hc : Sound c84v1) : Valid c84v1 400 end400q84v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q84v1 hc) end260q84v1) end280q84v1) end300q84v1) end320q84v1) end340q84v1) end360q84v1) end380q84v1) end400q84v1
theorem page400q84v5 (hc : Sound c84v5) : Valid c84v5 400 end400q84v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q84v5 hc) end260q84v5) end280q84v5) end300q84v5) end320q84v5) end340q84v5) end360q84v5) end380q84v5) end400q84v5
theorem page400q85v1 (hc : Sound c85v1) : Valid c85v1 400 end400q85v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q85v1 hc) end260q85v1) end280q85v1) end300q85v1) end320q85v1) end340q85v1) end360q85v1) end380q85v1) end400q85v1
theorem page400q85v2 (hc : Sound c85v2) : Valid c85v2 400 end400q85v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q85v2 hc) end260q85v2) end280q85v2) end300q85v2) end320q85v2) end340q85v2) end360q85v2) end380q85v2) end400q85v2
theorem page400q85v3 (hc : Sound c85v3) : Valid c85v3 400 end400q85v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q85v3 hc) end260q85v3) end280q85v3) end300q85v3) end320q85v3) end340q85v3) end360q85v3) end380q85v3) end400q85v3
theorem page400q85v4 (hc : Sound c85v4) : Valid c85v4 400 end400q85v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q85v4 hc) end260q85v4) end280q85v4) end300q85v4) end320q85v4) end340q85v4) end360q85v4) end380q85v4) end400q85v4
theorem page400q87v1 (hc : Sound c87v1) : Valid c87v1 400 end400q87v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q87v1 hc) end260q87v1) end280q87v1) end300q87v1) end320q87v1) end340q87v1) end360q87v1) end380q87v1) end400q87v1
theorem page400q87v2 (hc : Sound c87v2) : Valid c87v2 400 end400q87v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q87v2 hc) end260q87v2) end280q87v2) end300q87v2) end320q87v2) end340q87v2) end360q87v2) end380q87v2) end400q87v2
theorem page400q88v1 (hc : Sound c88v1) : Valid c88v1 400 end400q88v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q88v1 hc) end260q88v1) end280q88v1) end300q88v1) end320q88v1) end340q88v1) end360q88v1) end380q88v1) end400q88v1
theorem page400q89v0 (hc : Sound c89v0) : Valid c89v0 400 end400q89v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q89v0 hc) end260q89v0) end280q89v0) end300q89v0) end320q89v0) end340q89v0) end360q89v0) end380q89v0) end400q89v0
theorem page400q91v0 (hc : Sound c91v0) : Valid c91v0 400 end400q91v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q91v0 hc) end260q91v0) end280q91v0) end300q91v0) end320q91v0) end340q91v0) end360q91v0) end380q91v0) end400q91v0
theorem page400q92v1 (hc : Sound c92v1) : Valid c92v1 400 end400q92v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q92v1 hc) end260q92v1) end280q92v1) end300q92v1) end320q92v1) end340q92v1) end360q92v1) end380q92v1) end400q92v1
theorem page400q93v1 (hc : Sound c93v1) : Valid c93v1 400 end400q93v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q93v1 hc) end260q93v1) end280q93v1) end300q93v1) end320q93v1) end340q93v1) end360q93v1) end380q93v1) end400q93v1
theorem page400q93v2 (hc : Sound c93v2) : Valid c93v2 400 end400q93v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q93v2 hc) end260q93v2) end280q93v2) end300q93v2) end320q93v2) end340q93v2) end360q93v2) end380q93v2) end400q93v2
theorem page400q95v1 (hc : Sound c95v1) : Valid c95v1 400 end400q95v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q95v1 hc) end260q95v1) end280q95v1) end300q95v1) end320q95v1) end340q95v1) end360q95v1) end380q95v1) end400q95v1
theorem page400q95v2 (hc : Sound c95v2) : Valid c95v2 400 end400q95v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q95v2 hc) end260q95v2) end280q95v2) end300q95v2) end320q95v2) end340q95v2) end360q95v2) end380q95v2) end400q95v2
theorem page400q95v3 (hc : Sound c95v3) : Valid c95v3 400 end400q95v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q95v3 hc) end260q95v3) end280q95v3) end300q95v3) end320q95v3) end340q95v3) end360q95v3) end380q95v3) end400q95v3
theorem page400q95v4 (hc : Sound c95v4) : Valid c95v4 400 end400q95v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q95v4 hc) end260q95v4) end280q95v4) end300q95v4) end320q95v4) end340q95v4) end360q95v4) end380q95v4) end400q95v4
theorem page400q96v1 (hc : Sound c96v1) : Valid c96v1 400 end400q96v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q96v1 hc) end260q96v1) end280q96v1) end300q96v1) end320q96v1) end340q96v1) end360q96v1) end380q96v1) end400q96v1
theorem page400q96v5 (hc : Sound c96v5) : Valid c96v5 400 end400q96v5.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q96v5 hc) end260q96v5) end280q96v5) end300q96v5) end320q96v5) end340q96v5) end360q96v5) end380q96v5) end400q96v5
theorem page400q97v0 (hc : Sound c97v0) : Valid c97v0 400 end400q97v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q97v0 hc) end260q97v0) end280q97v0) end300q97v0) end320q97v0) end340q97v0) end360q97v0) end380q97v0) end400q97v0
theorem page400q99v1 (hc : Sound c99v1) : Valid c99v1 400 end400q99v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q99v1 hc) end260q99v1) end280q99v1) end300q99v1) end320q99v1) end340q99v1) end360q99v1) end380q99v1) end400q99v1
theorem page400q99v2 (hc : Sound c99v2) : Valid c99v2 400 end400q99v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q99v2 hc) end260q99v2) end280q99v2) end300q99v2) end320q99v2) end340q99v2) end360q99v2) end380q99v2) end400q99v2
theorem page400q100v1 (hc : Sound c100v1) : Valid c100v1 400 end400q100v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q100v1 hc) end260q100v1) end280q100v1) end300q100v1) end320q100v1) end340q100v1) end360q100v1) end380q100v1) end400q100v1
theorem page400q100v3 (hc : Sound c100v3) : Valid c100v3 400 end400q100v3.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q100v3 hc) end260q100v3) end280q100v3) end300q100v3) end320q100v3) end340q100v3) end360q100v3) end380q100v3) end400q100v3
theorem page400q100v7 (hc : Sound c100v7) : Valid c100v7 400 end400q100v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q100v7 hc) end260q100v7) end280q100v7) end300q100v7) end320q100v7) end340q100v7) end360q100v7) end380q100v7) end400q100v7
theorem page400q100v9 (hc : Sound c100v9) : Valid c100v9 400 end400q100v9.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q100v9 hc) end260q100v9) end280q100v9) end300q100v9) end320q100v9) end340q100v9) end360q100v9) end380q100v9) end400q100v9
theorem page400q101v0 (hc : Sound c101v0) : Valid c101v0 400 end400q101v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q101v0 hc) end260q101v0) end280q101v0) end300q101v0) end320q101v0) end340q101v0) end360q101v0) end380q101v0) end400q101v0
theorem page400q103v0 (hc : Sound c103v0) : Valid c103v0 400 end400q103v0.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q103v0 hc) end260q103v0) end280q103v0) end300q103v0) end320q103v0) end340q103v0) end360q103v0) end380q103v0) end400q103v0
theorem page400q104v1 (hc : Sound c104v1) : Valid c104v1 400 end400q104v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q104v1 hc) end260q104v1) end280q104v1) end300q104v1) end320q104v1) end340q104v1) end360q104v1) end380q104v1) end400q104v1
theorem page400q105v1 (hc : Sound c105v1) : Valid c105v1 400 end400q105v1.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v1 hc) end260q105v1) end280q105v1) end300q105v1) end320q105v1) end340q105v1) end360q105v1) end380q105v1) end400q105v1
theorem page400q105v2 (hc : Sound c105v2) : Valid c105v2 400 end400q105v2.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v2 hc) end260q105v2) end280q105v2) end300q105v2) end320q105v2) end340q105v2) end360q105v2) end380q105v2) end400q105v2
theorem page400q105v4 (hc : Sound c105v4) : Valid c105v4 400 end400q105v4.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v4 hc) end260q105v4) end280q105v4) end300q105v4) end320q105v4) end340q105v4) end360q105v4) end380q105v4) end400q105v4
theorem page400q105v7 (hc : Sound c105v7) : Valid c105v7 400 end400q105v7.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v7 hc) end260q105v7) end280q105v7) end300q105v7) end320q105v7) end340q105v7) end360q105v7) end380q105v7) end400q105v7
theorem page400q105v8 (hc : Sound c105v8) : Valid c105v8 400 end400q105v8.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v8 hc) end260q105v8) end280q105v8) end300q105v8) end320q105v8) end340q105v8) end360q105v8) end380q105v8) end400q105v8
theorem page400q105v11 (hc : Sound c105v11) : Valid c105v11 400 end400q105v11.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v11 hc) end260q105v11) end280q105v11) end300q105v11) end320q105v11) end340q105v11) end360q105v11) end380q105v11) end400q105v11
theorem page400q105v13 (hc : Sound c105v13) : Valid c105v13 400 end400q105v13.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v13 hc) end260q105v13) end280q105v13) end300q105v13) end320q105v13) end340q105v13) end360q105v13) end380q105v13) end400q105v13
theorem page400q105v14 (hc : Sound c105v14) : Valid c105v14 400 end400q105v14.out :=
  go400 hc (go380 hc (go360 hc (go340 hc (go320 hc (go300 hc (go280 hc (go260 hc (page240q105v14 hc) end260q105v14) end280q105v14) end300q105v14) end320q105v14) end340q105v14) end360q105v14) end380q105v14) end400q105v14

end
end G018Weave
