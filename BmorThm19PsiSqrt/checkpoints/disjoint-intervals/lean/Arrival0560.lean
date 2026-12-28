import Arrival0400
import Arc0560

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs10 : FullSheets 400 V10 := by
  unfold V10
  refine full_cons (chart 400 seeds45 (by decide) b0400_1 b0400_7 b0400_11 b0400_13 b0400_17 b0400_19 b0400_23 b0400_29).property ?_
  refine full_cons (chart 401 seeds45 (by decide) b0401_1 b0401_7 b0401_11 b0401_13 b0401_17 b0401_19 b0401_23 b0401_29).property ?_
  refine full_cons (chart 402 seeds45 (by decide) b0402_1 b0402_7 b0402_11 b0402_13 b0402_17 b0402_19 b0402_23 b0402_29).property ?_
  refine full_cons (chart 403 seeds45 (by decide) b0403_1 b0403_7 b0403_11 b0403_13 b0403_17 b0403_19 b0403_23 b0403_29).property ?_
  refine full_cons (chart 404 seeds45 (by decide) b0404_1 b0404_7 b0404_11 b0404_13 b0404_17 b0404_19 b0404_23 b0404_29).property ?_
  refine full_cons (chart 405 seeds45 (by decide) b0405_1 b0405_7 b0405_11 b0405_13 b0405_17 b0405_19 b0405_23 b0405_29).property ?_
  refine full_cons (chart 406 seeds45 (by decide) b0406_1 b0406_7 b0406_11 b0406_13 b0406_17 b0406_19 b0406_23 b0406_29).property ?_
  refine full_cons (chart 407 seeds45 (by decide) b0407_1 b0407_7 b0407_11 b0407_13 b0407_17 b0407_19 b0407_23 b0407_29).property ?_
  refine full_cons (chart 408 seeds45 (by decide) b0408_1 b0408_7 b0408_11 b0408_13 b0408_17 b0408_19 b0408_23 b0408_29).property ?_
  refine full_cons (chart 409 seeds45 (by decide) b0409_1 b0409_7 b0409_11 b0409_13 b0409_17 b0409_19 b0409_23 b0409_29).property ?_
  refine full_cons (chart 410 seeds46 (by decide) b0410_1 b0410_7 b0410_11 b0410_13 b0410_17 b0410_19 b0410_23 b0410_29).property ?_
  refine full_cons (chart 411 seeds46 (by decide) b0411_1 b0411_7 b0411_11 b0411_13 b0411_17 b0411_19 b0411_23 b0411_29).property ?_
  refine full_cons (chart 412 seeds46 (by decide) b0412_1 b0412_7 b0412_11 b0412_13 b0412_17 b0412_19 b0412_23 b0412_29).property ?_
  refine full_cons (chart 413 seeds46 (by decide) b0413_1 b0413_7 b0413_11 b0413_13 b0413_17 b0413_19 b0413_23 b0413_29).property ?_
  refine full_cons (chart 414 seeds46 (by decide) b0414_1 b0414_7 b0414_11 b0414_13 b0414_17 b0414_19 b0414_23 b0414_29).property ?_
  refine full_cons (chart 415 seeds46 (by decide) b0415_1 b0415_7 b0415_11 b0415_13 b0415_17 b0415_19 b0415_23 b0415_29).property ?_
  refine full_cons (chart 416 seeds46 (by decide) b0416_1 b0416_7 b0416_11 b0416_13 b0416_17 b0416_19 b0416_23 b0416_29).property ?_
  refine full_cons (chart 417 seeds46 (by decide) b0417_1 b0417_7 b0417_11 b0417_13 b0417_17 b0417_19 b0417_23 b0417_29).property ?_
  refine full_cons (chart 418 seeds46 (by decide) b0418_1 b0418_7 b0418_11 b0418_13 b0418_17 b0418_19 b0418_23 b0418_29).property ?_
  refine full_cons (chart 419 seeds46 (by decide) b0419_1 b0419_7 b0419_11 b0419_13 b0419_17 b0419_19 b0419_23 b0419_29).property ?_
  refine full_cons (chart 420 seeds46 (by decide) b0420_1 b0420_7 b0420_11 b0420_13 b0420_17 b0420_19 b0420_23 b0420_29).property ?_
  refine full_cons (chart 421 seeds46 (by decide) b0421_1 b0421_7 b0421_11 b0421_13 b0421_17 b0421_19 b0421_23 b0421_29).property ?_
  refine full_cons (chart 422 seeds46 (by decide) b0422_1 b0422_7 b0422_11 b0422_13 b0422_17 b0422_19 b0422_23 b0422_29).property ?_
  refine full_cons (chart 423 seeds46 (by decide) b0423_1 b0423_7 b0423_11 b0423_13 b0423_17 b0423_19 b0423_23 b0423_29).property ?_
  refine full_cons (chart 424 seeds46 (by decide) b0424_1 b0424_7 b0424_11 b0424_13 b0424_17 b0424_19 b0424_23 b0424_29).property ?_
  refine full_cons (chart 425 seeds46 (by decide) b0425_1 b0425_7 b0425_11 b0425_13 b0425_17 b0425_19 b0425_23 b0425_29).property ?_
  refine full_cons (chart 426 seeds46 (by decide) b0426_1 b0426_7 b0426_11 b0426_13 b0426_17 b0426_19 b0426_23 b0426_29).property ?_
  refine full_cons (chart 427 seeds46 (by decide) b0427_1 b0427_7 b0427_11 b0427_13 b0427_17 b0427_19 b0427_23 b0427_29).property ?_
  refine full_cons (chart 428 seeds46 (by decide) b0428_1 b0428_7 b0428_11 b0428_13 b0428_17 b0428_19 b0428_23 b0428_29).property ?_
  refine full_cons (chart 429 seeds46 (by decide) b0429_1 b0429_7 b0429_11 b0429_13 b0429_17 b0429_19 b0429_23 b0429_29).property ?_
  refine full_cons (chart 430 seeds47 (by decide) b0430_1 b0430_7 b0430_11 b0430_13 b0430_17 b0430_19 b0430_23 b0430_29).property ?_
  refine full_cons (chart 431 seeds47 (by decide) b0431_1 b0431_7 b0431_11 b0431_13 b0431_17 b0431_19 b0431_23 b0431_29).property ?_
  refine full_cons (chart 432 seeds47 (by decide) b0432_1 b0432_7 b0432_11 b0432_13 b0432_17 b0432_19 b0432_23 b0432_29).property ?_
  refine full_cons (chart 433 seeds47 (by decide) b0433_1 b0433_7 b0433_11 b0433_13 b0433_17 b0433_19 b0433_23 b0433_29).property ?_
  refine full_cons (chart 434 seeds47 (by decide) b0434_1 b0434_7 b0434_11 b0434_13 b0434_17 b0434_19 b0434_23 b0434_29).property ?_
  refine full_cons (chart 435 seeds47 (by decide) b0435_1 b0435_7 b0435_11 b0435_13 b0435_17 b0435_19 b0435_23 b0435_29).property ?_
  refine full_cons (chart 436 seeds47 (by decide) b0436_1 b0436_7 b0436_11 b0436_13 b0436_17 b0436_19 b0436_23 b0436_29).property ?_
  refine full_cons (chart 437 seeds47 (by decide) b0437_1 b0437_7 b0437_11 b0437_13 b0437_17 b0437_19 b0437_23 b0437_29).property ?_
  refine full_cons (chart 438 seeds47 (by decide) b0438_1 b0438_7 b0438_11 b0438_13 b0438_17 b0438_19 b0438_23 b0438_29).property ?_
  refine full_cons (chart 439 seeds47 (by decide) b0439_1 b0439_7 b0439_11 b0439_13 b0439_17 b0439_19 b0439_23 b0439_29).property ?_
  trivial

theorem go440 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 400 s)
    (z : Across0440 c s) : Valid c 440 z.out :=
  segment hc runs10 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs11 : FullSheets 440 V11 := by
  unfold V11
  refine full_cons (chart 440 seeds47 (by decide) b0440_1 b0440_7 b0440_11 b0440_13 b0440_17 b0440_19 b0440_23 b0440_29).property ?_
  refine full_cons (chart 441 seeds47 (by decide) b0441_1 b0441_7 b0441_11 b0441_13 b0441_17 b0441_19 b0441_23 b0441_29).property ?_
  refine full_cons (chart 442 seeds47 (by decide) b0442_1 b0442_7 b0442_11 b0442_13 b0442_17 b0442_19 b0442_23 b0442_29).property ?_
  refine full_cons (chart 443 seeds47 (by decide) b0443_1 b0443_7 b0443_11 b0443_13 b0443_17 b0443_19 b0443_23 b0443_29).property ?_
  refine full_cons (chart 444 seeds47 (by decide) b0444_1 b0444_7 b0444_11 b0444_13 b0444_17 b0444_19 b0444_23 b0444_29).property ?_
  refine full_cons (chart 445 seeds47 (by decide) b0445_1 b0445_7 b0445_11 b0445_13 b0445_17 b0445_19 b0445_23 b0445_29).property ?_
  refine full_cons (chart 446 seeds47 (by decide) b0446_1 b0446_7 b0446_11 b0446_13 b0446_17 b0446_19 b0446_23 b0446_29).property ?_
  refine full_cons (chart 447 seeds47 (by decide) b0447_1 b0447_7 b0447_11 b0447_13 b0447_17 b0447_19 b0447_23 b0447_29).property ?_
  refine full_cons (chart 448 seeds47 (by decide) b0448_1 b0448_7 b0448_11 b0448_13 b0448_17 b0448_19 b0448_23 b0448_29).property ?_
  refine full_cons (chart 449 seeds47 (by decide) b0449_1 b0449_7 b0449_11 b0449_13 b0449_17 b0449_19 b0449_23 b0449_29).property ?_
  refine full_cons (chart 450 seeds48 (by decide) b0450_1 b0450_7 b0450_11 b0450_13 b0450_17 b0450_19 b0450_23 b0450_29).property ?_
  refine full_cons (chart 451 seeds48 (by decide) b0451_1 b0451_7 b0451_11 b0451_13 b0451_17 b0451_19 b0451_23 b0451_29).property ?_
  refine full_cons (chart 452 seeds48 (by decide) b0452_1 b0452_7 b0452_11 b0452_13 b0452_17 b0452_19 b0452_23 b0452_29).property ?_
  refine full_cons (chart 453 seeds48 (by decide) b0453_1 b0453_7 b0453_11 b0453_13 b0453_17 b0453_19 b0453_23 b0453_29).property ?_
  refine full_cons (chart 454 seeds48 (by decide) b0454_1 b0454_7 b0454_11 b0454_13 b0454_17 b0454_19 b0454_23 b0454_29).property ?_
  refine full_cons (chart 455 seeds48 (by decide) b0455_1 b0455_7 b0455_11 b0455_13 b0455_17 b0455_19 b0455_23 b0455_29).property ?_
  refine full_cons (chart 456 seeds48 (by decide) b0456_1 b0456_7 b0456_11 b0456_13 b0456_17 b0456_19 b0456_23 b0456_29).property ?_
  refine full_cons (chart 457 seeds48 (by decide) b0457_1 b0457_7 b0457_11 b0457_13 b0457_17 b0457_19 b0457_23 b0457_29).property ?_
  refine full_cons (chart 458 seeds48 (by decide) b0458_1 b0458_7 b0458_11 b0458_13 b0458_17 b0458_19 b0458_23 b0458_29).property ?_
  refine full_cons (chart 459 seeds48 (by decide) b0459_1 b0459_7 b0459_11 b0459_13 b0459_17 b0459_19 b0459_23 b0459_29).property ?_
  refine full_cons (chart 460 seeds48 (by decide) b0460_1 b0460_7 b0460_11 b0460_13 b0460_17 b0460_19 b0460_23 b0460_29).property ?_
  refine full_cons (chart 461 seeds48 (by decide) b0461_1 b0461_7 b0461_11 b0461_13 b0461_17 b0461_19 b0461_23 b0461_29).property ?_
  refine full_cons (chart 462 seeds48 (by decide) b0462_1 b0462_7 b0462_11 b0462_13 b0462_17 b0462_19 b0462_23 b0462_29).property ?_
  refine full_cons (chart 463 seeds48 (by decide) b0463_1 b0463_7 b0463_11 b0463_13 b0463_17 b0463_19 b0463_23 b0463_29).property ?_
  refine full_cons (chart 464 seeds48 (by decide) b0464_1 b0464_7 b0464_11 b0464_13 b0464_17 b0464_19 b0464_23 b0464_29).property ?_
  refine full_cons (chart 465 seeds48 (by decide) b0465_1 b0465_7 b0465_11 b0465_13 b0465_17 b0465_19 b0465_23 b0465_29).property ?_
  refine full_cons (chart 466 seeds48 (by decide) b0466_1 b0466_7 b0466_11 b0466_13 b0466_17 b0466_19 b0466_23 b0466_29).property ?_
  refine full_cons (chart 467 seeds48 (by decide) b0467_1 b0467_7 b0467_11 b0467_13 b0467_17 b0467_19 b0467_23 b0467_29).property ?_
  refine full_cons (chart 468 seeds48 (by decide) b0468_1 b0468_7 b0468_11 b0468_13 b0468_17 b0468_19 b0468_23 b0468_29).property ?_
  refine full_cons (chart 469 seeds48 (by decide) b0469_1 b0469_7 b0469_11 b0469_13 b0469_17 b0469_19 b0469_23 b0469_29).property ?_
  refine full_cons (chart 470 seeds48 (by decide) b0470_1 b0470_7 b0470_11 b0470_13 b0470_17 b0470_19 b0470_23 b0470_29).property ?_
  refine full_cons (chart 471 seeds48 (by decide) b0471_1 b0471_7 b0471_11 b0471_13 b0471_17 b0471_19 b0471_23 b0471_29).property ?_
  refine full_cons (chart 472 seeds48 (by decide) b0472_1 b0472_7 b0472_11 b0472_13 b0472_17 b0472_19 b0472_23 b0472_29).property ?_
  refine full_cons (chart 473 seeds49 (by decide) b0473_1 b0473_7 b0473_11 b0473_13 b0473_17 b0473_19 b0473_23 b0473_29).property ?_
  refine full_cons (chart 474 seeds49 (by decide) b0474_1 b0474_7 b0474_11 b0474_13 b0474_17 b0474_19 b0474_23 b0474_29).property ?_
  refine full_cons (chart 475 seeds49 (by decide) b0475_1 b0475_7 b0475_11 b0475_13 b0475_17 b0475_19 b0475_23 b0475_29).property ?_
  refine full_cons (chart 476 seeds49 (by decide) b0476_1 b0476_7 b0476_11 b0476_13 b0476_17 b0476_19 b0476_23 b0476_29).property ?_
  refine full_cons (chart 477 seeds49 (by decide) b0477_1 b0477_7 b0477_11 b0477_13 b0477_17 b0477_19 b0477_23 b0477_29).property ?_
  refine full_cons (chart 478 seeds49 (by decide) b0478_1 b0478_7 b0478_11 b0478_13 b0478_17 b0478_19 b0478_23 b0478_29).property ?_
  refine full_cons (chart 479 seeds49 (by decide) b0479_1 b0479_7 b0479_11 b0479_13 b0479_17 b0479_19 b0479_23 b0479_29).property ?_
  trivial

theorem go480 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 440 s)
    (z : Across0480 c s) : Valid c 480 z.out :=
  segment hc runs11 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs12 : FullSheets 480 V12 := by
  unfold V12
  refine full_cons (chart 480 seeds49 (by decide) b0480_1 b0480_7 b0480_11 b0480_13 b0480_17 b0480_19 b0480_23 b0480_29).property ?_
  refine full_cons (chart 481 seeds49 (by decide) b0481_1 b0481_7 b0481_11 b0481_13 b0481_17 b0481_19 b0481_23 b0481_29).property ?_
  refine full_cons (chart 482 seeds49 (by decide) b0482_1 b0482_7 b0482_11 b0482_13 b0482_17 b0482_19 b0482_23 b0482_29).property ?_
  refine full_cons (chart 483 seeds49 (by decide) b0483_1 b0483_7 b0483_11 b0483_13 b0483_17 b0483_19 b0483_23 b0483_29).property ?_
  refine full_cons (chart 484 seeds49 (by decide) b0484_1 b0484_7 b0484_11 b0484_13 b0484_17 b0484_19 b0484_23 b0484_29).property ?_
  refine full_cons (chart 485 seeds49 (by decide) b0485_1 b0485_7 b0485_11 b0485_13 b0485_17 b0485_19 b0485_23 b0485_29).property ?_
  refine full_cons (chart 486 seeds49 (by decide) b0486_1 b0486_7 b0486_11 b0486_13 b0486_17 b0486_19 b0486_23 b0486_29).property ?_
  refine full_cons (chart 487 seeds49 (by decide) b0487_1 b0487_7 b0487_11 b0487_13 b0487_17 b0487_19 b0487_23 b0487_29).property ?_
  refine full_cons (chart 488 seeds49 (by decide) b0488_1 b0488_7 b0488_11 b0488_13 b0488_17 b0488_19 b0488_23 b0488_29).property ?_
  refine full_cons (chart 489 seeds49 (by decide) b0489_1 b0489_7 b0489_11 b0489_13 b0489_17 b0489_19 b0489_23 b0489_29).property ?_
  refine full_cons (chart 490 seeds49 (by decide) b0490_1 b0490_7 b0490_11 b0490_13 b0490_17 b0490_19 b0490_23 b0490_29).property ?_
  refine full_cons (chart 491 seeds49 (by decide) b0491_1 b0491_7 b0491_11 b0491_13 b0491_17 b0491_19 b0491_23 b0491_29).property ?_
  refine full_cons (chart 492 seeds49 (by decide) b0492_1 b0492_7 b0492_11 b0492_13 b0492_17 b0492_19 b0492_23 b0492_29).property ?_
  refine full_cons (chart 493 seeds49 (by decide) b0493_1 b0493_7 b0493_11 b0493_13 b0493_17 b0493_19 b0493_23 b0493_29).property ?_
  refine full_cons (chart 494 seeds49 (by decide) b0494_1 b0494_7 b0494_11 b0494_13 b0494_17 b0494_19 b0494_23 b0494_29).property ?_
  refine full_cons (chart 495 seeds49 (by decide) b0495_1 b0495_7 b0495_11 b0495_13 b0495_17 b0495_19 b0495_23 b0495_29).property ?_
  refine full_cons (chart 496 seeds50 (by decide) b0496_1 b0496_7 b0496_11 b0496_13 b0496_17 b0496_19 b0496_23 b0496_29).property ?_
  refine full_cons (chart 497 seeds50 (by decide) b0497_1 b0497_7 b0497_11 b0497_13 b0497_17 b0497_19 b0497_23 b0497_29).property ?_
  refine full_cons (chart 498 seeds50 (by decide) b0498_1 b0498_7 b0498_11 b0498_13 b0498_17 b0498_19 b0498_23 b0498_29).property ?_
  refine full_cons (chart 499 seeds50 (by decide) b0499_1 b0499_7 b0499_11 b0499_13 b0499_17 b0499_19 b0499_23 b0499_29).property ?_
  refine full_cons (chart 500 seeds50 (by decide) b0500_1 b0500_7 b0500_11 b0500_13 b0500_17 b0500_19 b0500_23 b0500_29).property ?_
  refine full_cons (chart 501 seeds50 (by decide) b0501_1 b0501_7 b0501_11 b0501_13 b0501_17 b0501_19 b0501_23 b0501_29).property ?_
  refine full_cons (chart 502 seeds50 (by decide) b0502_1 b0502_7 b0502_11 b0502_13 b0502_17 b0502_19 b0502_23 b0502_29).property ?_
  refine full_cons (chart 503 seeds50 (by decide) b0503_1 b0503_7 b0503_11 b0503_13 b0503_17 b0503_19 b0503_23 b0503_29).property ?_
  refine full_cons (chart 504 seeds50 (by decide) b0504_1 b0504_7 b0504_11 b0504_13 b0504_17 b0504_19 b0504_23 b0504_29).property ?_
  refine full_cons (chart 505 seeds50 (by decide) b0505_1 b0505_7 b0505_11 b0505_13 b0505_17 b0505_19 b0505_23 b0505_29).property ?_
  refine full_cons (chart 506 seeds50 (by decide) b0506_1 b0506_7 b0506_11 b0506_13 b0506_17 b0506_19 b0506_23 b0506_29).property ?_
  refine full_cons (chart 507 seeds50 (by decide) b0507_1 b0507_7 b0507_11 b0507_13 b0507_17 b0507_19 b0507_23 b0507_29).property ?_
  refine full_cons (chart 508 seeds50 (by decide) b0508_1 b0508_7 b0508_11 b0508_13 b0508_17 b0508_19 b0508_23 b0508_29).property ?_
  refine full_cons (chart 509 seeds50 (by decide) b0509_1 b0509_7 b0509_11 b0509_13 b0509_17 b0509_19 b0509_23 b0509_29).property ?_
  refine full_cons (chart 510 seeds50 (by decide) b0510_1 b0510_7 b0510_11 b0510_13 b0510_17 b0510_19 b0510_23 b0510_29).property ?_
  refine full_cons (chart 511 seeds50 (by decide) b0511_1 b0511_7 b0511_11 b0511_13 b0511_17 b0511_19 b0511_23 b0511_29).property ?_
  refine full_cons (chart 512 seeds50 (by decide) b0512_1 b0512_7 b0512_11 b0512_13 b0512_17 b0512_19 b0512_23 b0512_29).property ?_
  refine full_cons (chart 513 seeds50 (by decide) b0513_1 b0513_7 b0513_11 b0513_13 b0513_17 b0513_19 b0513_23 b0513_29).property ?_
  refine full_cons (chart 514 seeds50 (by decide) b0514_1 b0514_7 b0514_11 b0514_13 b0514_17 b0514_19 b0514_23 b0514_29).property ?_
  refine full_cons (chart 515 seeds50 (by decide) b0515_1 b0515_7 b0515_11 b0515_13 b0515_17 b0515_19 b0515_23 b0515_29).property ?_
  refine full_cons (chart 516 seeds50 (by decide) b0516_1 b0516_7 b0516_11 b0516_13 b0516_17 b0516_19 b0516_23 b0516_29).property ?_
  refine full_cons (chart 517 seeds50 (by decide) b0517_1 b0517_7 b0517_11 b0517_13 b0517_17 b0517_19 b0517_23 b0517_29).property ?_
  refine full_cons (chart 518 seeds51 (by decide) b0518_1 b0518_7 b0518_11 b0518_13 b0518_17 b0518_19 b0518_23 b0518_29).property ?_
  refine full_cons (chart 519 seeds51 (by decide) b0519_1 b0519_7 b0519_11 b0519_13 b0519_17 b0519_19 b0519_23 b0519_29).property ?_
  trivial

theorem go520 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 480 s)
    (z : Across0520 c s) : Valid c 520 z.out :=
  segment hc runs12 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs13 : FullSheets 520 V13 := by
  unfold V13
  refine full_cons (chart 520 seeds51 (by decide) b0520_1 b0520_7 b0520_11 b0520_13 b0520_17 b0520_19 b0520_23 b0520_29).property ?_
  refine full_cons (chart 521 seeds51 (by decide) b0521_1 b0521_7 b0521_11 b0521_13 b0521_17 b0521_19 b0521_23 b0521_29).property ?_
  refine full_cons (chart 522 seeds51 (by decide) b0522_1 b0522_7 b0522_11 b0522_13 b0522_17 b0522_19 b0522_23 b0522_29).property ?_
  refine full_cons (chart 523 seeds51 (by decide) b0523_1 b0523_7 b0523_11 b0523_13 b0523_17 b0523_19 b0523_23 b0523_29).property ?_
  refine full_cons (chart 524 seeds51 (by decide) b0524_1 b0524_7 b0524_11 b0524_13 b0524_17 b0524_19 b0524_23 b0524_29).property ?_
  refine full_cons (chart 525 seeds51 (by decide) b0525_1 b0525_7 b0525_11 b0525_13 b0525_17 b0525_19 b0525_23 b0525_29).property ?_
  refine full_cons (chart 526 seeds51 (by decide) b0526_1 b0526_7 b0526_11 b0526_13 b0526_17 b0526_19 b0526_23 b0526_29).property ?_
  refine full_cons (chart 527 seeds51 (by decide) b0527_1 b0527_7 b0527_11 b0527_13 b0527_17 b0527_19 b0527_23 b0527_29).property ?_
  refine full_cons (chart 528 seeds51 (by decide) b0528_1 b0528_7 b0528_11 b0528_13 b0528_17 b0528_19 b0528_23 b0528_29).property ?_
  refine full_cons (chart 529 seeds51 (by decide) b0529_1 b0529_7 b0529_11 b0529_13 b0529_17 b0529_19 b0529_23 b0529_29).property ?_
  refine full_cons (chart 530 seeds51 (by decide) b0530_1 b0530_7 b0530_11 b0530_13 b0530_17 b0530_19 b0530_23 b0530_29).property ?_
  refine full_cons (chart 531 seeds51 (by decide) b0531_1 b0531_7 b0531_11 b0531_13 b0531_17 b0531_19 b0531_23 b0531_29).property ?_
  refine full_cons (chart 532 seeds51 (by decide) b0532_1 b0532_7 b0532_11 b0532_13 b0532_17 b0532_19 b0532_23 b0532_29).property ?_
  refine full_cons (chart 533 seeds51 (by decide) b0533_1 b0533_7 b0533_11 b0533_13 b0533_17 b0533_19 b0533_23 b0533_29).property ?_
  refine full_cons (chart 534 seeds51 (by decide) b0534_1 b0534_7 b0534_11 b0534_13 b0534_17 b0534_19 b0534_23 b0534_29).property ?_
  refine full_cons (chart 535 seeds51 (by decide) b0535_1 b0535_7 b0535_11 b0535_13 b0535_17 b0535_19 b0535_23 b0535_29).property ?_
  refine full_cons (chart 536 seeds51 (by decide) b0536_1 b0536_7 b0536_11 b0536_13 b0536_17 b0536_19 b0536_23 b0536_29).property ?_
  refine full_cons (chart 537 seeds51 (by decide) b0537_1 b0537_7 b0537_11 b0537_13 b0537_17 b0537_19 b0537_23 b0537_29).property ?_
  refine full_cons (chart 538 seeds51 (by decide) b0538_1 b0538_7 b0538_11 b0538_13 b0538_17 b0538_19 b0538_23 b0538_29).property ?_
  refine full_cons (chart 539 seeds51 (by decide) b0539_1 b0539_7 b0539_11 b0539_13 b0539_17 b0539_19 b0539_23 b0539_29).property ?_
  refine full_cons (chart 540 seeds51 (by decide) b0540_1 b0540_7 b0540_11 b0540_13 b0540_17 b0540_19 b0540_23 b0540_29).property ?_
  refine full_cons (chart 541 seeds51 (by decide) b0541_1 b0541_7 b0541_11 b0541_13 b0541_17 b0541_19 b0541_23 b0541_29).property ?_
  refine full_cons (chart 542 seeds51 (by decide) b0542_1 b0542_7 b0542_11 b0542_13 b0542_17 b0542_19 b0542_23 b0542_29).property ?_
  refine full_cons (chart 543 seeds52 (by decide) b0543_1 b0543_7 b0543_11 b0543_13 b0543_17 b0543_19 b0543_23 b0543_29).property ?_
  refine full_cons (chart 544 seeds52 (by decide) b0544_1 b0544_7 b0544_11 b0544_13 b0544_17 b0544_19 b0544_23 b0544_29).property ?_
  refine full_cons (chart 545 seeds52 (by decide) b0545_1 b0545_7 b0545_11 b0545_13 b0545_17 b0545_19 b0545_23 b0545_29).property ?_
  refine full_cons (chart 546 seeds52 (by decide) b0546_1 b0546_7 b0546_11 b0546_13 b0546_17 b0546_19 b0546_23 b0546_29).property ?_
  refine full_cons (chart 547 seeds52 (by decide) b0547_1 b0547_7 b0547_11 b0547_13 b0547_17 b0547_19 b0547_23 b0547_29).property ?_
  refine full_cons (chart 548 seeds52 (by decide) b0548_1 b0548_7 b0548_11 b0548_13 b0548_17 b0548_19 b0548_23 b0548_29).property ?_
  refine full_cons (chart 549 seeds52 (by decide) b0549_1 b0549_7 b0549_11 b0549_13 b0549_17 b0549_19 b0549_23 b0549_29).property ?_
  refine full_cons (chart 550 seeds52 (by decide) b0550_1 b0550_7 b0550_11 b0550_13 b0550_17 b0550_19 b0550_23 b0550_29).property ?_
  refine full_cons (chart 551 seeds52 (by decide) b0551_1 b0551_7 b0551_11 b0551_13 b0551_17 b0551_19 b0551_23 b0551_29).property ?_
  refine full_cons (chart 552 seeds52 (by decide) b0552_1 b0552_7 b0552_11 b0552_13 b0552_17 b0552_19 b0552_23 b0552_29).property ?_
  refine full_cons (chart 553 seeds52 (by decide) b0553_1 b0553_7 b0553_11 b0553_13 b0553_17 b0553_19 b0553_23 b0553_29).property ?_
  refine full_cons (chart 554 seeds52 (by decide) b0554_1 b0554_7 b0554_11 b0554_13 b0554_17 b0554_19 b0554_23 b0554_29).property ?_
  refine full_cons (chart 555 seeds52 (by decide) b0555_1 b0555_7 b0555_11 b0555_13 b0555_17 b0555_19 b0555_23 b0555_29).property ?_
  refine full_cons (chart 556 seeds52 (by decide) b0556_1 b0556_7 b0556_11 b0556_13 b0556_17 b0556_19 b0556_23 b0556_29).property ?_
  refine full_cons (chart 557 seeds52 (by decide) b0557_1 b0557_7 b0557_11 b0557_13 b0557_17 b0557_19 b0557_23 b0557_29).property ?_
  refine full_cons (chart 558 seeds52 (by decide) b0558_1 b0558_7 b0558_11 b0558_13 b0558_17 b0558_19 b0558_23 b0558_29).property ?_
  refine full_cons (chart 559 seeds52 (by decide) b0559_1 b0559_7 b0559_11 b0559_13 b0559_17 b0559_19 b0559_23 b0559_29).property ?_
  trivial

theorem go560 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 520 s)
    (z : Across0560 c s) : Valid c 560 z.out :=
  segment hc runs13 (by decide) hs z

theorem page560q3v1 (hc : Sound c3v1) : Valid c3v1 560 end560q3v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q3v1 hc) end440q3v1) end480q3v1) end520q3v1) end560q3v1
theorem page560q3v2 (hc : Sound c3v2) : Valid c3v2 560 end560q3v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q3v2 hc) end440q3v2) end480q3v2) end520q3v2) end560q3v2
theorem page560q4v1 (hc : Sound c4v1) : Valid c4v1 560 end560q4v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q4v1 hc) end440q4v1) end480q4v1) end520q4v1) end560q4v1
theorem page560q5v1 (hc : Sound c5v1) : Valid c5v1 560 end560q5v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q5v1 hc) end440q5v1) end480q5v1) end520q5v1) end560q5v1
theorem page560q5v2 (hc : Sound c5v2) : Valid c5v2 560 end560q5v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q5v2 hc) end440q5v2) end480q5v2) end520q5v2) end560q5v2
theorem page560q5v3 (hc : Sound c5v3) : Valid c5v3 560 end560q5v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q5v3 hc) end440q5v3) end480q5v3) end520q5v3) end560q5v3
theorem page560q5v4 (hc : Sound c5v4) : Valid c5v4 560 end560q5v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q5v4 hc) end440q5v4) end480q5v4) end520q5v4) end560q5v4
theorem page560q7v0 (hc : Sound c7v0) : Valid c7v0 560 end560q7v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q7v0 hc) end440q7v0) end480q7v0) end520q7v0) end560q7v0
theorem page560q8v1 (hc : Sound c8v1) : Valid c8v1 560 end560q8v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q8v1 hc) end440q8v1) end480q8v1) end520q8v1) end560q8v1
theorem page560q9v1 (hc : Sound c9v1) : Valid c9v1 560 end560q9v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q9v1 hc) end440q9v1) end480q9v1) end520q9v1) end560q9v1
theorem page560q9v2 (hc : Sound c9v2) : Valid c9v2 560 end560q9v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q9v2 hc) end440q9v2) end480q9v2) end520q9v2) end560q9v2
theorem page560q11v0 (hc : Sound c11v0) : Valid c11v0 560 end560q11v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q11v0 hc) end440q11v0) end480q11v0) end520q11v0) end560q11v0
theorem page560q12v1 (hc : Sound c12v1) : Valid c12v1 560 end560q12v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q12v1 hc) end440q12v1) end480q12v1) end520q12v1) end560q12v1
theorem page560q12v5 (hc : Sound c12v5) : Valid c12v5 560 end560q12v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q12v5 hc) end440q12v5) end480q12v5) end520q12v5) end560q12v5
theorem page560q13v0 (hc : Sound c13v0) : Valid c13v0 560 end560q13v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q13v0 hc) end440q13v0) end480q13v0) end520q13v0) end560q13v0
theorem page560q15v1 (hc : Sound c15v1) : Valid c15v1 560 end560q15v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v1 hc) end440q15v1) end480q15v1) end520q15v1) end560q15v1
theorem page560q15v2 (hc : Sound c15v2) : Valid c15v2 560 end560q15v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v2 hc) end440q15v2) end480q15v2) end520q15v2) end560q15v2
theorem page560q15v4 (hc : Sound c15v4) : Valid c15v4 560 end560q15v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v4 hc) end440q15v4) end480q15v4) end520q15v4) end560q15v4
theorem page560q15v7 (hc : Sound c15v7) : Valid c15v7 560 end560q15v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v7 hc) end440q15v7) end480q15v7) end520q15v7) end560q15v7
theorem page560q15v8 (hc : Sound c15v8) : Valid c15v8 560 end560q15v8.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v8 hc) end440q15v8) end480q15v8) end520q15v8) end560q15v8
theorem page560q15v11 (hc : Sound c15v11) : Valid c15v11 560 end560q15v11.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v11 hc) end440q15v11) end480q15v11) end520q15v11) end560q15v11
theorem page560q15v13 (hc : Sound c15v13) : Valid c15v13 560 end560q15v13.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v13 hc) end440q15v13) end480q15v13) end520q15v13) end560q15v13
theorem page560q15v14 (hc : Sound c15v14) : Valid c15v14 560 end560q15v14.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q15v14 hc) end440q15v14) end480q15v14) end520q15v14) end560q15v14
theorem page560q16v1 (hc : Sound c16v1) : Valid c16v1 560 end560q16v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q16v1 hc) end440q16v1) end480q16v1) end520q16v1) end560q16v1
theorem page560q17v0 (hc : Sound c17v0) : Valid c17v0 560 end560q17v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q17v0 hc) end440q17v0) end480q17v0) end520q17v0) end560q17v0
theorem page560q19v0 (hc : Sound c19v0) : Valid c19v0 560 end560q19v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q19v0 hc) end440q19v0) end480q19v0) end520q19v0) end560q19v0
theorem page560q20v1 (hc : Sound c20v1) : Valid c20v1 560 end560q20v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q20v1 hc) end440q20v1) end480q20v1) end520q20v1) end560q20v1
theorem page560q20v3 (hc : Sound c20v3) : Valid c20v3 560 end560q20v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q20v3 hc) end440q20v3) end480q20v3) end520q20v3) end560q20v3
theorem page560q20v7 (hc : Sound c20v7) : Valid c20v7 560 end560q20v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q20v7 hc) end440q20v7) end480q20v7) end520q20v7) end560q20v7
theorem page560q20v9 (hc : Sound c20v9) : Valid c20v9 560 end560q20v9.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q20v9 hc) end440q20v9) end480q20v9) end520q20v9) end560q20v9
theorem page560q21v1 (hc : Sound c21v1) : Valid c21v1 560 end560q21v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q21v1 hc) end440q21v1) end480q21v1) end520q21v1) end560q21v1
theorem page560q21v2 (hc : Sound c21v2) : Valid c21v2 560 end560q21v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q21v2 hc) end440q21v2) end480q21v2) end520q21v2) end560q21v2
theorem page560q23v0 (hc : Sound c23v0) : Valid c23v0 560 end560q23v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q23v0 hc) end440q23v0) end480q23v0) end520q23v0) end560q23v0
theorem page560q24v1 (hc : Sound c24v1) : Valid c24v1 560 end560q24v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q24v1 hc) end440q24v1) end480q24v1) end520q24v1) end560q24v1
theorem page560q24v5 (hc : Sound c24v5) : Valid c24v5 560 end560q24v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q24v5 hc) end440q24v5) end480q24v5) end520q24v5) end560q24v5
theorem page560q25v1 (hc : Sound c25v1) : Valid c25v1 560 end560q25v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q25v1 hc) end440q25v1) end480q25v1) end520q25v1) end560q25v1
theorem page560q25v2 (hc : Sound c25v2) : Valid c25v2 560 end560q25v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q25v2 hc) end440q25v2) end480q25v2) end520q25v2) end560q25v2
theorem page560q25v3 (hc : Sound c25v3) : Valid c25v3 560 end560q25v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q25v3 hc) end440q25v3) end480q25v3) end520q25v3) end560q25v3
theorem page560q25v4 (hc : Sound c25v4) : Valid c25v4 560 end560q25v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q25v4 hc) end440q25v4) end480q25v4) end520q25v4) end560q25v4
theorem page560q27v1 (hc : Sound c27v1) : Valid c27v1 560 end560q27v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q27v1 hc) end440q27v1) end480q27v1) end520q27v1) end560q27v1
theorem page560q27v2 (hc : Sound c27v2) : Valid c27v2 560 end560q27v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q27v2 hc) end440q27v2) end480q27v2) end520q27v2) end560q27v2
theorem page560q28v1 (hc : Sound c28v1) : Valid c28v1 560 end560q28v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q28v1 hc) end440q28v1) end480q28v1) end520q28v1) end560q28v1
theorem page560q29v0 (hc : Sound c29v0) : Valid c29v0 560 end560q29v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q29v0 hc) end440q29v0) end480q29v0) end520q29v0) end560q29v0
theorem page560q31v0 (hc : Sound c31v0) : Valid c31v0 560 end560q31v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q31v0 hc) end440q31v0) end480q31v0) end520q31v0) end560q31v0
theorem page560q32v1 (hc : Sound c32v1) : Valid c32v1 560 end560q32v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q32v1 hc) end440q32v1) end480q32v1) end520q32v1) end560q32v1
theorem page560q33v1 (hc : Sound c33v1) : Valid c33v1 560 end560q33v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q33v1 hc) end440q33v1) end480q33v1) end520q33v1) end560q33v1
theorem page560q33v2 (hc : Sound c33v2) : Valid c33v2 560 end560q33v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q33v2 hc) end440q33v2) end480q33v2) end520q33v2) end560q33v2
theorem page560q35v1 (hc : Sound c35v1) : Valid c35v1 560 end560q35v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q35v1 hc) end440q35v1) end480q35v1) end520q35v1) end560q35v1
theorem page560q35v2 (hc : Sound c35v2) : Valid c35v2 560 end560q35v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q35v2 hc) end440q35v2) end480q35v2) end520q35v2) end560q35v2
theorem page560q35v3 (hc : Sound c35v3) : Valid c35v3 560 end560q35v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q35v3 hc) end440q35v3) end480q35v3) end520q35v3) end560q35v3
theorem page560q35v4 (hc : Sound c35v4) : Valid c35v4 560 end560q35v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q35v4 hc) end440q35v4) end480q35v4) end520q35v4) end560q35v4
theorem page560q36v1 (hc : Sound c36v1) : Valid c36v1 560 end560q36v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q36v1 hc) end440q36v1) end480q36v1) end520q36v1) end560q36v1
theorem page560q36v5 (hc : Sound c36v5) : Valid c36v5 560 end560q36v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q36v5 hc) end440q36v5) end480q36v5) end520q36v5) end560q36v5
theorem page560q37v0 (hc : Sound c37v0) : Valid c37v0 560 end560q37v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q37v0 hc) end440q37v0) end480q37v0) end520q37v0) end560q37v0
theorem page560q39v1 (hc : Sound c39v1) : Valid c39v1 560 end560q39v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q39v1 hc) end440q39v1) end480q39v1) end520q39v1) end560q39v1
theorem page560q39v2 (hc : Sound c39v2) : Valid c39v2 560 end560q39v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q39v2 hc) end440q39v2) end480q39v2) end520q39v2) end560q39v2
theorem page560q40v1 (hc : Sound c40v1) : Valid c40v1 560 end560q40v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q40v1 hc) end440q40v1) end480q40v1) end520q40v1) end560q40v1
theorem page560q40v3 (hc : Sound c40v3) : Valid c40v3 560 end560q40v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q40v3 hc) end440q40v3) end480q40v3) end520q40v3) end560q40v3
theorem page560q40v7 (hc : Sound c40v7) : Valid c40v7 560 end560q40v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q40v7 hc) end440q40v7) end480q40v7) end520q40v7) end560q40v7
theorem page560q40v9 (hc : Sound c40v9) : Valid c40v9 560 end560q40v9.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q40v9 hc) end440q40v9) end480q40v9) end520q40v9) end560q40v9
theorem page560q41v0 (hc : Sound c41v0) : Valid c41v0 560 end560q41v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q41v0 hc) end440q41v0) end480q41v0) end520q41v0) end560q41v0
theorem page560q43v0 (hc : Sound c43v0) : Valid c43v0 560 end560q43v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q43v0 hc) end440q43v0) end480q43v0) end520q43v0) end560q43v0
theorem page560q44v1 (hc : Sound c44v1) : Valid c44v1 560 end560q44v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q44v1 hc) end440q44v1) end480q44v1) end520q44v1) end560q44v1
theorem page560q45v1 (hc : Sound c45v1) : Valid c45v1 560 end560q45v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v1 hc) end440q45v1) end480q45v1) end520q45v1) end560q45v1
theorem page560q45v2 (hc : Sound c45v2) : Valid c45v2 560 end560q45v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v2 hc) end440q45v2) end480q45v2) end520q45v2) end560q45v2
theorem page560q45v4 (hc : Sound c45v4) : Valid c45v4 560 end560q45v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v4 hc) end440q45v4) end480q45v4) end520q45v4) end560q45v4
theorem page560q45v7 (hc : Sound c45v7) : Valid c45v7 560 end560q45v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v7 hc) end440q45v7) end480q45v7) end520q45v7) end560q45v7
theorem page560q45v8 (hc : Sound c45v8) : Valid c45v8 560 end560q45v8.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v8 hc) end440q45v8) end480q45v8) end520q45v8) end560q45v8
theorem page560q45v11 (hc : Sound c45v11) : Valid c45v11 560 end560q45v11.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v11 hc) end440q45v11) end480q45v11) end520q45v11) end560q45v11
theorem page560q45v13 (hc : Sound c45v13) : Valid c45v13 560 end560q45v13.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v13 hc) end440q45v13) end480q45v13) end520q45v13) end560q45v13
theorem page560q45v14 (hc : Sound c45v14) : Valid c45v14 560 end560q45v14.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q45v14 hc) end440q45v14) end480q45v14) end520q45v14) end560q45v14
theorem page560q47v0 (hc : Sound c47v0) : Valid c47v0 560 end560q47v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q47v0 hc) end440q47v0) end480q47v0) end520q47v0) end560q47v0
theorem page560q48v1 (hc : Sound c48v1) : Valid c48v1 560 end560q48v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q48v1 hc) end440q48v1) end480q48v1) end520q48v1) end560q48v1
theorem page560q48v5 (hc : Sound c48v5) : Valid c48v5 560 end560q48v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q48v5 hc) end440q48v5) end480q48v5) end520q48v5) end560q48v5
theorem page560q49v0 (hc : Sound c49v0) : Valid c49v0 560 end560q49v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q49v0 hc) end440q49v0) end480q49v0) end520q49v0) end560q49v0
theorem page560q51v1 (hc : Sound c51v1) : Valid c51v1 560 end560q51v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q51v1 hc) end440q51v1) end480q51v1) end520q51v1) end560q51v1
theorem page560q51v2 (hc : Sound c51v2) : Valid c51v2 560 end560q51v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q51v2 hc) end440q51v2) end480q51v2) end520q51v2) end560q51v2
theorem page560q52v1 (hc : Sound c52v1) : Valid c52v1 560 end560q52v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q52v1 hc) end440q52v1) end480q52v1) end520q52v1) end560q52v1
theorem page560q53v0 (hc : Sound c53v0) : Valid c53v0 560 end560q53v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q53v0 hc) end440q53v0) end480q53v0) end520q53v0) end560q53v0
theorem page560q55v1 (hc : Sound c55v1) : Valid c55v1 560 end560q55v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q55v1 hc) end440q55v1) end480q55v1) end520q55v1) end560q55v1
theorem page560q55v2 (hc : Sound c55v2) : Valid c55v2 560 end560q55v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q55v2 hc) end440q55v2) end480q55v2) end520q55v2) end560q55v2
theorem page560q55v3 (hc : Sound c55v3) : Valid c55v3 560 end560q55v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q55v3 hc) end440q55v3) end480q55v3) end520q55v3) end560q55v3
theorem page560q55v4 (hc : Sound c55v4) : Valid c55v4 560 end560q55v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q55v4 hc) end440q55v4) end480q55v4) end520q55v4) end560q55v4
theorem page560q56v1 (hc : Sound c56v1) : Valid c56v1 560 end560q56v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q56v1 hc) end440q56v1) end480q56v1) end520q56v1) end560q56v1
theorem page560q57v1 (hc : Sound c57v1) : Valid c57v1 560 end560q57v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q57v1 hc) end440q57v1) end480q57v1) end520q57v1) end560q57v1
theorem page560q57v2 (hc : Sound c57v2) : Valid c57v2 560 end560q57v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q57v2 hc) end440q57v2) end480q57v2) end520q57v2) end560q57v2
theorem page560q59v0 (hc : Sound c59v0) : Valid c59v0 560 end560q59v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q59v0 hc) end440q59v0) end480q59v0) end520q59v0) end560q59v0
theorem page560q60v1 (hc : Sound c60v1) : Valid c60v1 560 end560q60v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v1 hc) end440q60v1) end480q60v1) end520q60v1) end560q60v1
theorem page560q60v7 (hc : Sound c60v7) : Valid c60v7 560 end560q60v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v7 hc) end440q60v7) end480q60v7) end520q60v7) end560q60v7
theorem page560q60v11 (hc : Sound c60v11) : Valid c60v11 560 end560q60v11.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v11 hc) end440q60v11) end480q60v11) end520q60v11) end560q60v11
theorem page560q60v13 (hc : Sound c60v13) : Valid c60v13 560 end560q60v13.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v13 hc) end440q60v13) end480q60v13) end520q60v13) end560q60v13
theorem page560q60v17 (hc : Sound c60v17) : Valid c60v17 560 end560q60v17.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v17 hc) end440q60v17) end480q60v17) end520q60v17) end560q60v17
theorem page560q60v19 (hc : Sound c60v19) : Valid c60v19 560 end560q60v19.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v19 hc) end440q60v19) end480q60v19) end520q60v19) end560q60v19
theorem page560q60v23 (hc : Sound c60v23) : Valid c60v23 560 end560q60v23.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v23 hc) end440q60v23) end480q60v23) end520q60v23) end560q60v23
theorem page560q60v29 (hc : Sound c60v29) : Valid c60v29 560 end560q60v29.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q60v29 hc) end440q60v29) end480q60v29) end520q60v29) end560q60v29
theorem page560q61v0 (hc : Sound c61v0) : Valid c61v0 560 end560q61v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q61v0 hc) end440q61v0) end480q61v0) end520q61v0) end560q61v0
theorem page560q63v1 (hc : Sound c63v1) : Valid c63v1 560 end560q63v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q63v1 hc) end440q63v1) end480q63v1) end520q63v1) end560q63v1
theorem page560q63v2 (hc : Sound c63v2) : Valid c63v2 560 end560q63v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q63v2 hc) end440q63v2) end480q63v2) end520q63v2) end560q63v2
theorem page560q64v1 (hc : Sound c64v1) : Valid c64v1 560 end560q64v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q64v1 hc) end440q64v1) end480q64v1) end520q64v1) end560q64v1
theorem page560q65v1 (hc : Sound c65v1) : Valid c65v1 560 end560q65v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q65v1 hc) end440q65v1) end480q65v1) end520q65v1) end560q65v1
theorem page560q65v2 (hc : Sound c65v2) : Valid c65v2 560 end560q65v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q65v2 hc) end440q65v2) end480q65v2) end520q65v2) end560q65v2
theorem page560q65v3 (hc : Sound c65v3) : Valid c65v3 560 end560q65v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q65v3 hc) end440q65v3) end480q65v3) end520q65v3) end560q65v3
theorem page560q65v4 (hc : Sound c65v4) : Valid c65v4 560 end560q65v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q65v4 hc) end440q65v4) end480q65v4) end520q65v4) end560q65v4
theorem page560q67v0 (hc : Sound c67v0) : Valid c67v0 560 end560q67v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q67v0 hc) end440q67v0) end480q67v0) end520q67v0) end560q67v0
theorem page560q68v1 (hc : Sound c68v1) : Valid c68v1 560 end560q68v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q68v1 hc) end440q68v1) end480q68v1) end520q68v1) end560q68v1
theorem page560q69v1 (hc : Sound c69v1) : Valid c69v1 560 end560q69v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q69v1 hc) end440q69v1) end480q69v1) end520q69v1) end560q69v1
theorem page560q69v2 (hc : Sound c69v2) : Valid c69v2 560 end560q69v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q69v2 hc) end440q69v2) end480q69v2) end520q69v2) end560q69v2
theorem page560q71v0 (hc : Sound c71v0) : Valid c71v0 560 end560q71v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q71v0 hc) end440q71v0) end480q71v0) end520q71v0) end560q71v0
theorem page560q72v1 (hc : Sound c72v1) : Valid c72v1 560 end560q72v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q72v1 hc) end440q72v1) end480q72v1) end520q72v1) end560q72v1
theorem page560q72v5 (hc : Sound c72v5) : Valid c72v5 560 end560q72v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q72v5 hc) end440q72v5) end480q72v5) end520q72v5) end560q72v5
theorem page560q73v0 (hc : Sound c73v0) : Valid c73v0 560 end560q73v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q73v0 hc) end440q73v0) end480q73v0) end520q73v0) end560q73v0
theorem page560q75v1 (hc : Sound c75v1) : Valid c75v1 560 end560q75v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v1 hc) end440q75v1) end480q75v1) end520q75v1) end560q75v1
theorem page560q75v2 (hc : Sound c75v2) : Valid c75v2 560 end560q75v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v2 hc) end440q75v2) end480q75v2) end520q75v2) end560q75v2
theorem page560q75v4 (hc : Sound c75v4) : Valid c75v4 560 end560q75v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v4 hc) end440q75v4) end480q75v4) end520q75v4) end560q75v4
theorem page560q75v7 (hc : Sound c75v7) : Valid c75v7 560 end560q75v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v7 hc) end440q75v7) end480q75v7) end520q75v7) end560q75v7
theorem page560q75v8 (hc : Sound c75v8) : Valid c75v8 560 end560q75v8.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v8 hc) end440q75v8) end480q75v8) end520q75v8) end560q75v8
theorem page560q75v11 (hc : Sound c75v11) : Valid c75v11 560 end560q75v11.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v11 hc) end440q75v11) end480q75v11) end520q75v11) end560q75v11
theorem page560q75v13 (hc : Sound c75v13) : Valid c75v13 560 end560q75v13.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v13 hc) end440q75v13) end480q75v13) end520q75v13) end560q75v13
theorem page560q75v14 (hc : Sound c75v14) : Valid c75v14 560 end560q75v14.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q75v14 hc) end440q75v14) end480q75v14) end520q75v14) end560q75v14
theorem page560q76v1 (hc : Sound c76v1) : Valid c76v1 560 end560q76v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q76v1 hc) end440q76v1) end480q76v1) end520q76v1) end560q76v1
theorem page560q77v0 (hc : Sound c77v0) : Valid c77v0 560 end560q77v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q77v0 hc) end440q77v0) end480q77v0) end520q77v0) end560q77v0
theorem page560q79v0 (hc : Sound c79v0) : Valid c79v0 560 end560q79v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q79v0 hc) end440q79v0) end480q79v0) end520q79v0) end560q79v0
theorem page560q80v1 (hc : Sound c80v1) : Valid c80v1 560 end560q80v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q80v1 hc) end440q80v1) end480q80v1) end520q80v1) end560q80v1
theorem page560q80v3 (hc : Sound c80v3) : Valid c80v3 560 end560q80v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q80v3 hc) end440q80v3) end480q80v3) end520q80v3) end560q80v3
theorem page560q80v7 (hc : Sound c80v7) : Valid c80v7 560 end560q80v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q80v7 hc) end440q80v7) end480q80v7) end520q80v7) end560q80v7
theorem page560q80v9 (hc : Sound c80v9) : Valid c80v9 560 end560q80v9.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q80v9 hc) end440q80v9) end480q80v9) end520q80v9) end560q80v9
theorem page560q81v1 (hc : Sound c81v1) : Valid c81v1 560 end560q81v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q81v1 hc) end440q81v1) end480q81v1) end520q81v1) end560q81v1
theorem page560q81v2 (hc : Sound c81v2) : Valid c81v2 560 end560q81v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q81v2 hc) end440q81v2) end480q81v2) end520q81v2) end560q81v2
theorem page560q83v0 (hc : Sound c83v0) : Valid c83v0 560 end560q83v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q83v0 hc) end440q83v0) end480q83v0) end520q83v0) end560q83v0
theorem page560q84v1 (hc : Sound c84v1) : Valid c84v1 560 end560q84v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q84v1 hc) end440q84v1) end480q84v1) end520q84v1) end560q84v1
theorem page560q84v5 (hc : Sound c84v5) : Valid c84v5 560 end560q84v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q84v5 hc) end440q84v5) end480q84v5) end520q84v5) end560q84v5
theorem page560q85v1 (hc : Sound c85v1) : Valid c85v1 560 end560q85v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q85v1 hc) end440q85v1) end480q85v1) end520q85v1) end560q85v1
theorem page560q85v2 (hc : Sound c85v2) : Valid c85v2 560 end560q85v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q85v2 hc) end440q85v2) end480q85v2) end520q85v2) end560q85v2
theorem page560q85v3 (hc : Sound c85v3) : Valid c85v3 560 end560q85v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q85v3 hc) end440q85v3) end480q85v3) end520q85v3) end560q85v3
theorem page560q85v4 (hc : Sound c85v4) : Valid c85v4 560 end560q85v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q85v4 hc) end440q85v4) end480q85v4) end520q85v4) end560q85v4
theorem page560q87v1 (hc : Sound c87v1) : Valid c87v1 560 end560q87v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q87v1 hc) end440q87v1) end480q87v1) end520q87v1) end560q87v1
theorem page560q87v2 (hc : Sound c87v2) : Valid c87v2 560 end560q87v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q87v2 hc) end440q87v2) end480q87v2) end520q87v2) end560q87v2
theorem page560q88v1 (hc : Sound c88v1) : Valid c88v1 560 end560q88v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q88v1 hc) end440q88v1) end480q88v1) end520q88v1) end560q88v1
theorem page560q89v0 (hc : Sound c89v0) : Valid c89v0 560 end560q89v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q89v0 hc) end440q89v0) end480q89v0) end520q89v0) end560q89v0
theorem page560q91v0 (hc : Sound c91v0) : Valid c91v0 560 end560q91v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q91v0 hc) end440q91v0) end480q91v0) end520q91v0) end560q91v0
theorem page560q92v1 (hc : Sound c92v1) : Valid c92v1 560 end560q92v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q92v1 hc) end440q92v1) end480q92v1) end520q92v1) end560q92v1
theorem page560q93v1 (hc : Sound c93v1) : Valid c93v1 560 end560q93v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q93v1 hc) end440q93v1) end480q93v1) end520q93v1) end560q93v1
theorem page560q93v2 (hc : Sound c93v2) : Valid c93v2 560 end560q93v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q93v2 hc) end440q93v2) end480q93v2) end520q93v2) end560q93v2
theorem page560q95v1 (hc : Sound c95v1) : Valid c95v1 560 end560q95v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q95v1 hc) end440q95v1) end480q95v1) end520q95v1) end560q95v1
theorem page560q95v2 (hc : Sound c95v2) : Valid c95v2 560 end560q95v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q95v2 hc) end440q95v2) end480q95v2) end520q95v2) end560q95v2
theorem page560q95v3 (hc : Sound c95v3) : Valid c95v3 560 end560q95v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q95v3 hc) end440q95v3) end480q95v3) end520q95v3) end560q95v3
theorem page560q95v4 (hc : Sound c95v4) : Valid c95v4 560 end560q95v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q95v4 hc) end440q95v4) end480q95v4) end520q95v4) end560q95v4
theorem page560q96v1 (hc : Sound c96v1) : Valid c96v1 560 end560q96v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q96v1 hc) end440q96v1) end480q96v1) end520q96v1) end560q96v1
theorem page560q96v5 (hc : Sound c96v5) : Valid c96v5 560 end560q96v5.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q96v5 hc) end440q96v5) end480q96v5) end520q96v5) end560q96v5
theorem page560q97v0 (hc : Sound c97v0) : Valid c97v0 560 end560q97v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q97v0 hc) end440q97v0) end480q97v0) end520q97v0) end560q97v0
theorem page560q99v1 (hc : Sound c99v1) : Valid c99v1 560 end560q99v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q99v1 hc) end440q99v1) end480q99v1) end520q99v1) end560q99v1
theorem page560q99v2 (hc : Sound c99v2) : Valid c99v2 560 end560q99v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q99v2 hc) end440q99v2) end480q99v2) end520q99v2) end560q99v2
theorem page560q100v1 (hc : Sound c100v1) : Valid c100v1 560 end560q100v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q100v1 hc) end440q100v1) end480q100v1) end520q100v1) end560q100v1
theorem page560q100v3 (hc : Sound c100v3) : Valid c100v3 560 end560q100v3.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q100v3 hc) end440q100v3) end480q100v3) end520q100v3) end560q100v3
theorem page560q100v7 (hc : Sound c100v7) : Valid c100v7 560 end560q100v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q100v7 hc) end440q100v7) end480q100v7) end520q100v7) end560q100v7
theorem page560q100v9 (hc : Sound c100v9) : Valid c100v9 560 end560q100v9.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q100v9 hc) end440q100v9) end480q100v9) end520q100v9) end560q100v9
theorem page560q101v0 (hc : Sound c101v0) : Valid c101v0 560 end560q101v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q101v0 hc) end440q101v0) end480q101v0) end520q101v0) end560q101v0
theorem page560q103v0 (hc : Sound c103v0) : Valid c103v0 560 end560q103v0.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q103v0 hc) end440q103v0) end480q103v0) end520q103v0) end560q103v0
theorem page560q104v1 (hc : Sound c104v1) : Valid c104v1 560 end560q104v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q104v1 hc) end440q104v1) end480q104v1) end520q104v1) end560q104v1
theorem page560q105v1 (hc : Sound c105v1) : Valid c105v1 560 end560q105v1.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v1 hc) end440q105v1) end480q105v1) end520q105v1) end560q105v1
theorem page560q105v2 (hc : Sound c105v2) : Valid c105v2 560 end560q105v2.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v2 hc) end440q105v2) end480q105v2) end520q105v2) end560q105v2
theorem page560q105v4 (hc : Sound c105v4) : Valid c105v4 560 end560q105v4.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v4 hc) end440q105v4) end480q105v4) end520q105v4) end560q105v4
theorem page560q105v7 (hc : Sound c105v7) : Valid c105v7 560 end560q105v7.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v7 hc) end440q105v7) end480q105v7) end520q105v7) end560q105v7
theorem page560q105v8 (hc : Sound c105v8) : Valid c105v8 560 end560q105v8.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v8 hc) end440q105v8) end480q105v8) end520q105v8) end560q105v8
theorem page560q105v11 (hc : Sound c105v11) : Valid c105v11 560 end560q105v11.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v11 hc) end440q105v11) end480q105v11) end520q105v11) end560q105v11
theorem page560q105v13 (hc : Sound c105v13) : Valid c105v13 560 end560q105v13.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v13 hc) end440q105v13) end480q105v13) end520q105v13) end560q105v13
theorem page560q105v14 (hc : Sound c105v14) : Valid c105v14 560 end560q105v14.out :=
  go560 hc (go520 hc (go480 hc (go440 hc (page400q105v14 hc) end440q105v14) end480q105v14) end520q105v14) end560q105v14

end
end G018Weave
