import Soundness
import Page00
import Page01
import Page02
import Page03
import Page04
import Page05
import Page06
import Page07
import Page08
import Page09
import Page10
import Page11

/-! Assemble the kernel-checked count tests, including exact coverage
of every even center through the last tested endpoint.
OpenAI GPT-6 with Codex. -/

namespace G018Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem apply_checked00_00 : TrueOn 65536 66558 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=32767) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_00)

theorem apply_checked00_01 : TrueOn 66560 67582 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=33279) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_01)

theorem apply_checked00_02 : TrueOn 67584 68606 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=33791) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_02)

theorem apply_checked00_03 : TrueOn 68608 69630 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=34303) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_03)

theorem apply_checked00_04 : TrueOn 69632 70654 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=34815) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_04)

theorem apply_checked00_05 : TrueOn 70656 71678 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=35327) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_05)

theorem apply_checked00_06 : TrueOn 71680 72702 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=35839) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_06)

theorem apply_checked00_07 : TrueOn 72704 73726 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=36351) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_07)

theorem apply_checked00_08 : TrueOn 73728 74750 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=36863) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_08)

theorem apply_checked00_09 : TrueOn 74752 75774 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=37375) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_09)

theorem apply_checked00_10 : TrueOn 75776 76798 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=37887) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_10)

theorem apply_checked00_11 : TrueOn 76800 77822 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=38399) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_11)

theorem apply_checked00_12 : TrueOn 77824 78846 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=38911) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_12)

theorem apply_checked00_13 : TrueOn 78848 79870 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=39423) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_13)

theorem apply_checked00_14 : TrueOn 79872 80894 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=39935) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_14)

theorem apply_checked00_15 : TrueOn 80896 81918 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=40447) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked00_15)

theorem apply_checked01_00 : TrueOn 81920 82942 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=40959) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_00)

theorem apply_checked01_01 : TrueOn 82944 83966 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=41471) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_01)

theorem apply_checked01_02 : TrueOn 83968 84990 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=41983) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_02)

theorem apply_checked01_03 : TrueOn 84992 86014 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=42495) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_03)

theorem apply_checked01_04 : TrueOn 86016 87038 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=43007) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_04)

theorem apply_checked01_05 : TrueOn 87040 88062 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=43519) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_05)

theorem apply_checked01_06 : TrueOn 88064 89086 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=44031) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_06)

theorem apply_checked01_07 : TrueOn 89088 90110 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=44543) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_07)

theorem apply_checked01_08 : TrueOn 90112 91134 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=45055) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_08)

theorem apply_checked01_09 : TrueOn 91136 92158 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=45567) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_09)

theorem apply_checked01_10 : TrueOn 92160 93182 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=46079) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_10)

theorem apply_checked01_11 : TrueOn 93184 94206 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=46591) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_11)

theorem apply_checked01_12 : TrueOn 94208 95230 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=47103) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_12)

theorem apply_checked01_13 : TrueOn 95232 96254 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=47615) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_13)

theorem apply_checked01_14 : TrueOn 96256 97278 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=48127) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_14)

theorem apply_checked01_15 : TrueOn 97280 98302 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=48639) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked01_15)

theorem apply_checked02_00 : TrueOn 98304 99326 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=49151) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_00)

theorem apply_checked02_01 : TrueOn 99328 100350 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=49663) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_01)

theorem apply_checked02_02 : TrueOn 100352 101374 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=50175) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_02)

theorem apply_checked02_03 : TrueOn 101376 102398 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=50687) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_03)

theorem apply_checked02_04 : TrueOn 102400 103422 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=51199) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_04)

theorem apply_checked02_05 : TrueOn 103424 104446 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=51711) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_05)

theorem apply_checked02_06 : TrueOn 104448 105470 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=52223) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_06)

theorem apply_checked02_07 : TrueOn 105472 106494 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=52735) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_07)

theorem apply_checked02_08 : TrueOn 106496 107518 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=53247) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_08)

theorem apply_checked02_09 : TrueOn 107520 108542 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=53759) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_09)

theorem apply_checked02_10 : TrueOn 108544 109566 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=54271) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_10)

theorem apply_checked02_11 : TrueOn 109568 110590 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=54783) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_11)

theorem apply_checked02_12 : TrueOn 110592 111614 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=55295) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_12)

theorem apply_checked02_13 : TrueOn 111616 112638 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=55807) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_13)

theorem apply_checked02_14 : TrueOn 112640 113662 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=56319) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_14)

theorem apply_checked02_15 : TrueOn 113664 114686 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=56831) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked02_15)

theorem apply_checked03_00 : TrueOn 114688 115710 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=57343) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_00)

theorem apply_checked03_01 : TrueOn 115712 116734 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=57855) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_01)

theorem apply_checked03_02 : TrueOn 116736 117758 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=58367) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_02)

theorem apply_checked03_03 : TrueOn 117760 118782 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=58879) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_03)

theorem apply_checked03_04 : TrueOn 118784 119806 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=59391) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_04)

theorem apply_checked03_05 : TrueOn 119808 120830 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=59903) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_05)

theorem apply_checked03_06 : TrueOn 120832 121854 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=60415) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_06)

theorem apply_checked03_07 : TrueOn 121856 122878 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=60927) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_07)

theorem apply_checked03_08 : TrueOn 122880 123902 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=61439) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_08)

theorem apply_checked03_09 : TrueOn 123904 124926 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=61951) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_09)

theorem apply_checked03_10 : TrueOn 124928 125950 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=62463) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_10)

theorem apply_checked03_11 : TrueOn 125952 126974 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=62975) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_11)

theorem apply_checked03_12 : TrueOn 126976 127998 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=63487) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_12)

theorem apply_checked03_13 : TrueOn 128000 129022 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=63999) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_13)

theorem apply_checked03_14 : TrueOn 129024 130046 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=64511) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_14)

theorem apply_checked03_15 : TrueOn 130048 131070 :=
  verify_sound (M:=17) (t:=9) (k:=17) (x:=65023) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked03_15)

theorem apply_checked04_00 : TrueOn 131072 132094 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=65535) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_00)

theorem apply_checked04_01 : TrueOn 132096 133118 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=66047) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_01)

theorem apply_checked04_02 : TrueOn 133120 134142 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=66559) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_02)

theorem apply_checked04_03 : TrueOn 134144 135166 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=67071) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_03)

theorem apply_checked04_04 : TrueOn 135168 136190 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=67583) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_04)

theorem apply_checked04_05 : TrueOn 136192 137214 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=68095) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_05)

theorem apply_checked04_06 : TrueOn 137216 138238 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=68607) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_06)

theorem apply_checked04_07 : TrueOn 138240 139262 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=69119) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_07)

theorem apply_checked04_08 : TrueOn 139264 140286 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=69631) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_08)

theorem apply_checked04_09 : TrueOn 140288 141310 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=70143) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_09)

theorem apply_checked04_10 : TrueOn 141312 142334 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=70655) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_10)

theorem apply_checked04_11 : TrueOn 142336 143358 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=71167) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_11)

theorem apply_checked04_12 : TrueOn 143360 144382 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=71679) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_12)

theorem apply_checked04_13 : TrueOn 144384 145406 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=72191) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_13)

theorem apply_checked04_14 : TrueOn 145408 146430 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=72703) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_14)

theorem apply_checked04_15 : TrueOn 146432 147454 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=73215) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked04_15)

theorem apply_checked05_00 : TrueOn 147456 148478 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=73727) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_00)

theorem apply_checked05_01 : TrueOn 148480 149502 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=74239) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_01)

theorem apply_checked05_02 : TrueOn 149504 150526 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=74751) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_02)

theorem apply_checked05_03 : TrueOn 150528 151550 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=75263) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_03)

theorem apply_checked05_04 : TrueOn 151552 152574 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=75775) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_04)

theorem apply_checked05_05 : TrueOn 152576 153598 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=76287) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_05)

theorem apply_checked05_06 : TrueOn 153600 154622 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=76799) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_06)

theorem apply_checked05_07 : TrueOn 154624 155646 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=77311) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_07)

theorem apply_checked05_08 : TrueOn 155648 156670 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=77823) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_08)

theorem apply_checked05_09 : TrueOn 156672 157694 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=78335) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_09)

theorem apply_checked05_10 : TrueOn 157696 158718 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=78847) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_10)

theorem apply_checked05_11 : TrueOn 158720 159742 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=79359) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_11)

theorem apply_checked05_12 : TrueOn 159744 160766 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=79871) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_12)

theorem apply_checked05_13 : TrueOn 160768 161790 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=80383) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_13)

theorem apply_checked05_14 : TrueOn 161792 162814 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=80895) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_14)

theorem apply_checked05_15 : TrueOn 162816 163838 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=81407) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked05_15)

theorem apply_checked06_00 : TrueOn 163840 164862 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=81919) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_00)

theorem apply_checked06_01 : TrueOn 164864 165886 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=82431) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_01)

theorem apply_checked06_02 : TrueOn 165888 166910 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=82943) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_02)

theorem apply_checked06_03 : TrueOn 166912 167934 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=83455) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_03)

theorem apply_checked06_04 : TrueOn 167936 168958 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=83967) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_04)

theorem apply_checked06_05 : TrueOn 168960 169982 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=84479) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_05)

theorem apply_checked06_06 : TrueOn 169984 171006 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=84991) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_06)

theorem apply_checked06_07 : TrueOn 171008 172030 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=85503) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_07)

theorem apply_checked06_08 : TrueOn 172032 173054 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=86015) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_08)

theorem apply_checked06_09 : TrueOn 173056 174078 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=86527) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_09)

theorem apply_checked06_10 : TrueOn 174080 175102 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=87039) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_10)

theorem apply_checked06_11 : TrueOn 175104 176126 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=87551) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_11)

theorem apply_checked06_12 : TrueOn 176128 177150 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=88063) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_12)

theorem apply_checked06_13 : TrueOn 177152 178174 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=88575) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_13)

theorem apply_checked06_14 : TrueOn 178176 179198 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=89087) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_14)

theorem apply_checked06_15 : TrueOn 179200 180222 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=89599) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked06_15)

theorem apply_checked07_00 : TrueOn 180224 181246 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=90111) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_00)

theorem apply_checked07_01 : TrueOn 181248 182270 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=90623) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_01)

theorem apply_checked07_02 : TrueOn 182272 183294 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=91135) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_02)

theorem apply_checked07_03 : TrueOn 183296 184318 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=91647) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_03)

theorem apply_checked07_04 : TrueOn 184320 185342 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=92159) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_04)

theorem apply_checked07_05 : TrueOn 185344 186366 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=92671) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_05)

theorem apply_checked07_06 : TrueOn 186368 187390 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=93183) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_06)

theorem apply_checked07_07 : TrueOn 187392 188414 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=93695) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_07)

theorem apply_checked07_08 : TrueOn 188416 189438 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=94207) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_08)

theorem apply_checked07_09 : TrueOn 189440 190462 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=94719) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_09)

theorem apply_checked07_10 : TrueOn 190464 191486 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=95231) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_10)

theorem apply_checked07_11 : TrueOn 191488 192510 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=95743) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_11)

theorem apply_checked07_12 : TrueOn 192512 193534 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=96255) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_12)

theorem apply_checked07_13 : TrueOn 193536 194558 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=96767) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_13)

theorem apply_checked07_14 : TrueOn 194560 195582 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=97279) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_14)

theorem apply_checked07_15 : TrueOn 195584 196606 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=97791) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked07_15)

theorem apply_checked08_00 : TrueOn 196608 197630 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=98303) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_00)

theorem apply_checked08_01 : TrueOn 197632 198654 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=98815) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_01)

theorem apply_checked08_02 : TrueOn 198656 199678 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=99327) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_02)

theorem apply_checked08_03 : TrueOn 199680 200702 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=99839) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_03)

theorem apply_checked08_04 : TrueOn 200704 201726 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=100351) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_04)

theorem apply_checked08_05 : TrueOn 201728 202750 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=100863) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_05)

theorem apply_checked08_06 : TrueOn 202752 203774 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=101375) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_06)

theorem apply_checked08_07 : TrueOn 203776 204798 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=101887) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_07)

theorem apply_checked08_08 : TrueOn 204800 205822 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=102399) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_08)

theorem apply_checked08_09 : TrueOn 205824 206846 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=102911) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_09)

theorem apply_checked08_10 : TrueOn 206848 207870 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=103423) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_10)

theorem apply_checked08_11 : TrueOn 207872 208894 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=103935) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_11)

theorem apply_checked08_12 : TrueOn 208896 209918 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=104447) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_12)

theorem apply_checked08_13 : TrueOn 209920 210942 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=104959) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_13)

theorem apply_checked08_14 : TrueOn 210944 211966 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=105471) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_14)

theorem apply_checked08_15 : TrueOn 211968 212990 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=105983) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked08_15)

theorem apply_checked09_00 : TrueOn 212992 214014 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=106495) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_00)

theorem apply_checked09_01 : TrueOn 214016 215038 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=107007) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_01)

theorem apply_checked09_02 : TrueOn 215040 216062 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=107519) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_02)

theorem apply_checked09_03 : TrueOn 216064 217086 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=108031) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_03)

theorem apply_checked09_04 : TrueOn 217088 218110 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=108543) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_04)

theorem apply_checked09_05 : TrueOn 218112 219134 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=109055) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_05)

theorem apply_checked09_06 : TrueOn 219136 220158 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=109567) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_06)

theorem apply_checked09_07 : TrueOn 220160 221182 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=110079) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_07)

theorem apply_checked09_08 : TrueOn 221184 222206 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=110591) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_08)

theorem apply_checked09_09 : TrueOn 222208 223230 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=111103) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_09)

theorem apply_checked09_10 : TrueOn 223232 224254 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=111615) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_10)

theorem apply_checked09_11 : TrueOn 224256 225278 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=112127) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_11)

theorem apply_checked09_12 : TrueOn 225280 226302 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=112639) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_12)

theorem apply_checked09_13 : TrueOn 226304 227326 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=113151) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_13)

theorem apply_checked09_14 : TrueOn 227328 228350 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=113663) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_14)

theorem apply_checked09_15 : TrueOn 228352 229374 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=114175) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked09_15)

theorem apply_checked10_00 : TrueOn 229376 230398 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=114687) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_00)

theorem apply_checked10_01 : TrueOn 230400 231422 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=115199) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_01)

theorem apply_checked10_02 : TrueOn 231424 232446 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=115711) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_02)

theorem apply_checked10_03 : TrueOn 232448 233470 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=116223) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_03)

theorem apply_checked10_04 : TrueOn 233472 234494 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=116735) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_04)

theorem apply_checked10_05 : TrueOn 234496 235518 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=117247) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_05)

theorem apply_checked10_06 : TrueOn 235520 236542 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=117759) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_06)

theorem apply_checked10_07 : TrueOn 236544 237566 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=118271) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_07)

theorem apply_checked10_08 : TrueOn 237568 238590 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=118783) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_08)

theorem apply_checked10_09 : TrueOn 238592 239614 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=119295) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_09)

theorem apply_checked10_10 : TrueOn 239616 240638 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=119807) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_10)

theorem apply_checked10_11 : TrueOn 240640 241662 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=120319) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_11)

theorem apply_checked10_12 : TrueOn 241664 242686 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=120831) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_12)

theorem apply_checked10_13 : TrueOn 242688 243710 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=121343) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_13)

theorem apply_checked10_14 : TrueOn 243712 244734 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=121855) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_14)

theorem apply_checked10_15 : TrueOn 244736 245758 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=122367) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked10_15)

theorem apply_checked11_00 : TrueOn 245760 246782 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=122879) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_00)

theorem apply_checked11_01 : TrueOn 246784 247806 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=123391) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_01)

theorem apply_checked11_02 : TrueOn 247808 248830 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=123903) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_02)

theorem apply_checked11_03 : TrueOn 248832 249854 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=124415) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_03)

theorem apply_checked11_04 : TrueOn 249856 250878 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=124927) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_04)

theorem apply_checked11_05 : TrueOn 250880 251902 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=125439) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_05)

theorem apply_checked11_06 : TrueOn 251904 252926 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=125951) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_06)

theorem apply_checked11_07 : TrueOn 252928 253950 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=126463) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_07)

theorem apply_checked11_08 : TrueOn 253952 254974 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=126975) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_08)

theorem apply_checked11_09 : TrueOn 254976 255998 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=127487) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_09)

theorem apply_checked11_10 : TrueOn 256000 257022 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=127999) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_10)

theorem apply_checked11_11 : TrueOn 257024 258046 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=128511) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_11)

theorem apply_checked11_12 : TrueOn 258048 259070 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=129023) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_12)

theorem apply_checked11_13 : TrueOn 259072 260094 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=129535) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_13)

theorem apply_checked11_14 : TrueOn 260096 261118 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=130047) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_14)

theorem apply_checked11_15 : TrueOn 261014 262036 :=
  verify_sound (M:=17) (t:=9) (k:=18) (x:=130506) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (seed_correct checked11_15)
theorem cover_0_0 : TrueOn 65536 67582 :=
  join (by decide : 66560 ≤ 66558+2) (by decide) apply_checked00_00 apply_checked00_01
theorem cover_0_1 : TrueOn 67584 69630 :=
  join (by decide : 68608 ≤ 68606+2) (by decide) apply_checked00_02 apply_checked00_03
theorem cover_0_2 : TrueOn 69632 71678 :=
  join (by decide : 70656 ≤ 70654+2) (by decide) apply_checked00_04 apply_checked00_05
theorem cover_0_3 : TrueOn 71680 73726 :=
  join (by decide : 72704 ≤ 72702+2) (by decide) apply_checked00_06 apply_checked00_07
theorem cover_0_4 : TrueOn 73728 75774 :=
  join (by decide : 74752 ≤ 74750+2) (by decide) apply_checked00_08 apply_checked00_09
theorem cover_0_5 : TrueOn 75776 77822 :=
  join (by decide : 76800 ≤ 76798+2) (by decide) apply_checked00_10 apply_checked00_11
theorem cover_0_6 : TrueOn 77824 79870 :=
  join (by decide : 78848 ≤ 78846+2) (by decide) apply_checked00_12 apply_checked00_13
theorem cover_0_7 : TrueOn 79872 81918 :=
  join (by decide : 80896 ≤ 80894+2) (by decide) apply_checked00_14 apply_checked00_15
theorem cover_0_8 : TrueOn 81920 83966 :=
  join (by decide : 82944 ≤ 82942+2) (by decide) apply_checked01_00 apply_checked01_01
theorem cover_0_9 : TrueOn 83968 86014 :=
  join (by decide : 84992 ≤ 84990+2) (by decide) apply_checked01_02 apply_checked01_03
theorem cover_0_10 : TrueOn 86016 88062 :=
  join (by decide : 87040 ≤ 87038+2) (by decide) apply_checked01_04 apply_checked01_05
theorem cover_0_11 : TrueOn 88064 90110 :=
  join (by decide : 89088 ≤ 89086+2) (by decide) apply_checked01_06 apply_checked01_07
theorem cover_0_12 : TrueOn 90112 92158 :=
  join (by decide : 91136 ≤ 91134+2) (by decide) apply_checked01_08 apply_checked01_09
theorem cover_0_13 : TrueOn 92160 94206 :=
  join (by decide : 93184 ≤ 93182+2) (by decide) apply_checked01_10 apply_checked01_11
theorem cover_0_14 : TrueOn 94208 96254 :=
  join (by decide : 95232 ≤ 95230+2) (by decide) apply_checked01_12 apply_checked01_13
theorem cover_0_15 : TrueOn 96256 98302 :=
  join (by decide : 97280 ≤ 97278+2) (by decide) apply_checked01_14 apply_checked01_15
theorem cover_0_16 : TrueOn 98304 100350 :=
  join (by decide : 99328 ≤ 99326+2) (by decide) apply_checked02_00 apply_checked02_01
theorem cover_0_17 : TrueOn 100352 102398 :=
  join (by decide : 101376 ≤ 101374+2) (by decide) apply_checked02_02 apply_checked02_03
theorem cover_0_18 : TrueOn 102400 104446 :=
  join (by decide : 103424 ≤ 103422+2) (by decide) apply_checked02_04 apply_checked02_05
theorem cover_0_19 : TrueOn 104448 106494 :=
  join (by decide : 105472 ≤ 105470+2) (by decide) apply_checked02_06 apply_checked02_07
theorem cover_0_20 : TrueOn 106496 108542 :=
  join (by decide : 107520 ≤ 107518+2) (by decide) apply_checked02_08 apply_checked02_09
theorem cover_0_21 : TrueOn 108544 110590 :=
  join (by decide : 109568 ≤ 109566+2) (by decide) apply_checked02_10 apply_checked02_11
theorem cover_0_22 : TrueOn 110592 112638 :=
  join (by decide : 111616 ≤ 111614+2) (by decide) apply_checked02_12 apply_checked02_13
theorem cover_0_23 : TrueOn 112640 114686 :=
  join (by decide : 113664 ≤ 113662+2) (by decide) apply_checked02_14 apply_checked02_15
theorem cover_0_24 : TrueOn 114688 116734 :=
  join (by decide : 115712 ≤ 115710+2) (by decide) apply_checked03_00 apply_checked03_01
theorem cover_0_25 : TrueOn 116736 118782 :=
  join (by decide : 117760 ≤ 117758+2) (by decide) apply_checked03_02 apply_checked03_03
theorem cover_0_26 : TrueOn 118784 120830 :=
  join (by decide : 119808 ≤ 119806+2) (by decide) apply_checked03_04 apply_checked03_05
theorem cover_0_27 : TrueOn 120832 122878 :=
  join (by decide : 121856 ≤ 121854+2) (by decide) apply_checked03_06 apply_checked03_07
theorem cover_0_28 : TrueOn 122880 124926 :=
  join (by decide : 123904 ≤ 123902+2) (by decide) apply_checked03_08 apply_checked03_09
theorem cover_0_29 : TrueOn 124928 126974 :=
  join (by decide : 125952 ≤ 125950+2) (by decide) apply_checked03_10 apply_checked03_11
theorem cover_0_30 : TrueOn 126976 129022 :=
  join (by decide : 128000 ≤ 127998+2) (by decide) apply_checked03_12 apply_checked03_13
theorem cover_0_31 : TrueOn 129024 131070 :=
  join (by decide : 130048 ≤ 130046+2) (by decide) apply_checked03_14 apply_checked03_15
theorem cover_0_32 : TrueOn 131072 133118 :=
  join (by decide : 132096 ≤ 132094+2) (by decide) apply_checked04_00 apply_checked04_01
theorem cover_0_33 : TrueOn 133120 135166 :=
  join (by decide : 134144 ≤ 134142+2) (by decide) apply_checked04_02 apply_checked04_03
theorem cover_0_34 : TrueOn 135168 137214 :=
  join (by decide : 136192 ≤ 136190+2) (by decide) apply_checked04_04 apply_checked04_05
theorem cover_0_35 : TrueOn 137216 139262 :=
  join (by decide : 138240 ≤ 138238+2) (by decide) apply_checked04_06 apply_checked04_07
theorem cover_0_36 : TrueOn 139264 141310 :=
  join (by decide : 140288 ≤ 140286+2) (by decide) apply_checked04_08 apply_checked04_09
theorem cover_0_37 : TrueOn 141312 143358 :=
  join (by decide : 142336 ≤ 142334+2) (by decide) apply_checked04_10 apply_checked04_11
theorem cover_0_38 : TrueOn 143360 145406 :=
  join (by decide : 144384 ≤ 144382+2) (by decide) apply_checked04_12 apply_checked04_13
theorem cover_0_39 : TrueOn 145408 147454 :=
  join (by decide : 146432 ≤ 146430+2) (by decide) apply_checked04_14 apply_checked04_15
theorem cover_0_40 : TrueOn 147456 149502 :=
  join (by decide : 148480 ≤ 148478+2) (by decide) apply_checked05_00 apply_checked05_01
theorem cover_0_41 : TrueOn 149504 151550 :=
  join (by decide : 150528 ≤ 150526+2) (by decide) apply_checked05_02 apply_checked05_03
theorem cover_0_42 : TrueOn 151552 153598 :=
  join (by decide : 152576 ≤ 152574+2) (by decide) apply_checked05_04 apply_checked05_05
theorem cover_0_43 : TrueOn 153600 155646 :=
  join (by decide : 154624 ≤ 154622+2) (by decide) apply_checked05_06 apply_checked05_07
theorem cover_0_44 : TrueOn 155648 157694 :=
  join (by decide : 156672 ≤ 156670+2) (by decide) apply_checked05_08 apply_checked05_09
theorem cover_0_45 : TrueOn 157696 159742 :=
  join (by decide : 158720 ≤ 158718+2) (by decide) apply_checked05_10 apply_checked05_11
theorem cover_0_46 : TrueOn 159744 161790 :=
  join (by decide : 160768 ≤ 160766+2) (by decide) apply_checked05_12 apply_checked05_13
theorem cover_0_47 : TrueOn 161792 163838 :=
  join (by decide : 162816 ≤ 162814+2) (by decide) apply_checked05_14 apply_checked05_15
theorem cover_0_48 : TrueOn 163840 165886 :=
  join (by decide : 164864 ≤ 164862+2) (by decide) apply_checked06_00 apply_checked06_01
theorem cover_0_49 : TrueOn 165888 167934 :=
  join (by decide : 166912 ≤ 166910+2) (by decide) apply_checked06_02 apply_checked06_03
theorem cover_0_50 : TrueOn 167936 169982 :=
  join (by decide : 168960 ≤ 168958+2) (by decide) apply_checked06_04 apply_checked06_05
theorem cover_0_51 : TrueOn 169984 172030 :=
  join (by decide : 171008 ≤ 171006+2) (by decide) apply_checked06_06 apply_checked06_07
theorem cover_0_52 : TrueOn 172032 174078 :=
  join (by decide : 173056 ≤ 173054+2) (by decide) apply_checked06_08 apply_checked06_09
theorem cover_0_53 : TrueOn 174080 176126 :=
  join (by decide : 175104 ≤ 175102+2) (by decide) apply_checked06_10 apply_checked06_11
theorem cover_0_54 : TrueOn 176128 178174 :=
  join (by decide : 177152 ≤ 177150+2) (by decide) apply_checked06_12 apply_checked06_13
theorem cover_0_55 : TrueOn 178176 180222 :=
  join (by decide : 179200 ≤ 179198+2) (by decide) apply_checked06_14 apply_checked06_15
theorem cover_0_56 : TrueOn 180224 182270 :=
  join (by decide : 181248 ≤ 181246+2) (by decide) apply_checked07_00 apply_checked07_01
theorem cover_0_57 : TrueOn 182272 184318 :=
  join (by decide : 183296 ≤ 183294+2) (by decide) apply_checked07_02 apply_checked07_03
theorem cover_0_58 : TrueOn 184320 186366 :=
  join (by decide : 185344 ≤ 185342+2) (by decide) apply_checked07_04 apply_checked07_05
theorem cover_0_59 : TrueOn 186368 188414 :=
  join (by decide : 187392 ≤ 187390+2) (by decide) apply_checked07_06 apply_checked07_07
theorem cover_0_60 : TrueOn 188416 190462 :=
  join (by decide : 189440 ≤ 189438+2) (by decide) apply_checked07_08 apply_checked07_09
theorem cover_0_61 : TrueOn 190464 192510 :=
  join (by decide : 191488 ≤ 191486+2) (by decide) apply_checked07_10 apply_checked07_11
theorem cover_0_62 : TrueOn 192512 194558 :=
  join (by decide : 193536 ≤ 193534+2) (by decide) apply_checked07_12 apply_checked07_13
theorem cover_0_63 : TrueOn 194560 196606 :=
  join (by decide : 195584 ≤ 195582+2) (by decide) apply_checked07_14 apply_checked07_15
theorem cover_0_64 : TrueOn 196608 198654 :=
  join (by decide : 197632 ≤ 197630+2) (by decide) apply_checked08_00 apply_checked08_01
theorem cover_0_65 : TrueOn 198656 200702 :=
  join (by decide : 199680 ≤ 199678+2) (by decide) apply_checked08_02 apply_checked08_03
theorem cover_0_66 : TrueOn 200704 202750 :=
  join (by decide : 201728 ≤ 201726+2) (by decide) apply_checked08_04 apply_checked08_05
theorem cover_0_67 : TrueOn 202752 204798 :=
  join (by decide : 203776 ≤ 203774+2) (by decide) apply_checked08_06 apply_checked08_07
theorem cover_0_68 : TrueOn 204800 206846 :=
  join (by decide : 205824 ≤ 205822+2) (by decide) apply_checked08_08 apply_checked08_09
theorem cover_0_69 : TrueOn 206848 208894 :=
  join (by decide : 207872 ≤ 207870+2) (by decide) apply_checked08_10 apply_checked08_11
theorem cover_0_70 : TrueOn 208896 210942 :=
  join (by decide : 209920 ≤ 209918+2) (by decide) apply_checked08_12 apply_checked08_13
theorem cover_0_71 : TrueOn 210944 212990 :=
  join (by decide : 211968 ≤ 211966+2) (by decide) apply_checked08_14 apply_checked08_15
theorem cover_0_72 : TrueOn 212992 215038 :=
  join (by decide : 214016 ≤ 214014+2) (by decide) apply_checked09_00 apply_checked09_01
theorem cover_0_73 : TrueOn 215040 217086 :=
  join (by decide : 216064 ≤ 216062+2) (by decide) apply_checked09_02 apply_checked09_03
theorem cover_0_74 : TrueOn 217088 219134 :=
  join (by decide : 218112 ≤ 218110+2) (by decide) apply_checked09_04 apply_checked09_05
theorem cover_0_75 : TrueOn 219136 221182 :=
  join (by decide : 220160 ≤ 220158+2) (by decide) apply_checked09_06 apply_checked09_07
theorem cover_0_76 : TrueOn 221184 223230 :=
  join (by decide : 222208 ≤ 222206+2) (by decide) apply_checked09_08 apply_checked09_09
theorem cover_0_77 : TrueOn 223232 225278 :=
  join (by decide : 224256 ≤ 224254+2) (by decide) apply_checked09_10 apply_checked09_11
theorem cover_0_78 : TrueOn 225280 227326 :=
  join (by decide : 226304 ≤ 226302+2) (by decide) apply_checked09_12 apply_checked09_13
theorem cover_0_79 : TrueOn 227328 229374 :=
  join (by decide : 228352 ≤ 228350+2) (by decide) apply_checked09_14 apply_checked09_15
theorem cover_0_80 : TrueOn 229376 231422 :=
  join (by decide : 230400 ≤ 230398+2) (by decide) apply_checked10_00 apply_checked10_01
theorem cover_0_81 : TrueOn 231424 233470 :=
  join (by decide : 232448 ≤ 232446+2) (by decide) apply_checked10_02 apply_checked10_03
theorem cover_0_82 : TrueOn 233472 235518 :=
  join (by decide : 234496 ≤ 234494+2) (by decide) apply_checked10_04 apply_checked10_05
theorem cover_0_83 : TrueOn 235520 237566 :=
  join (by decide : 236544 ≤ 236542+2) (by decide) apply_checked10_06 apply_checked10_07
theorem cover_0_84 : TrueOn 237568 239614 :=
  join (by decide : 238592 ≤ 238590+2) (by decide) apply_checked10_08 apply_checked10_09
theorem cover_0_85 : TrueOn 239616 241662 :=
  join (by decide : 240640 ≤ 240638+2) (by decide) apply_checked10_10 apply_checked10_11
theorem cover_0_86 : TrueOn 241664 243710 :=
  join (by decide : 242688 ≤ 242686+2) (by decide) apply_checked10_12 apply_checked10_13
theorem cover_0_87 : TrueOn 243712 245758 :=
  join (by decide : 244736 ≤ 244734+2) (by decide) apply_checked10_14 apply_checked10_15
theorem cover_0_88 : TrueOn 245760 247806 :=
  join (by decide : 246784 ≤ 246782+2) (by decide) apply_checked11_00 apply_checked11_01
theorem cover_0_89 : TrueOn 247808 249854 :=
  join (by decide : 248832 ≤ 248830+2) (by decide) apply_checked11_02 apply_checked11_03
theorem cover_0_90 : TrueOn 249856 251902 :=
  join (by decide : 250880 ≤ 250878+2) (by decide) apply_checked11_04 apply_checked11_05
theorem cover_0_91 : TrueOn 251904 253950 :=
  join (by decide : 252928 ≤ 252926+2) (by decide) apply_checked11_06 apply_checked11_07
theorem cover_0_92 : TrueOn 253952 255998 :=
  join (by decide : 254976 ≤ 254974+2) (by decide) apply_checked11_08 apply_checked11_09
theorem cover_0_93 : TrueOn 256000 258046 :=
  join (by decide : 257024 ≤ 257022+2) (by decide) apply_checked11_10 apply_checked11_11
theorem cover_0_94 : TrueOn 258048 260094 :=
  join (by decide : 259072 ≤ 259070+2) (by decide) apply_checked11_12 apply_checked11_13
theorem cover_0_95 : TrueOn 260096 262036 :=
  join (by decide : 261014 ≤ 261118+2) (by decide) apply_checked11_14 apply_checked11_15
theorem cover_1_0 : TrueOn 65536 69630 :=
  join (by decide : 67584 ≤ 67582+2) (by decide) cover_0_0 cover_0_1
theorem cover_1_1 : TrueOn 69632 73726 :=
  join (by decide : 71680 ≤ 71678+2) (by decide) cover_0_2 cover_0_3
theorem cover_1_2 : TrueOn 73728 77822 :=
  join (by decide : 75776 ≤ 75774+2) (by decide) cover_0_4 cover_0_5
theorem cover_1_3 : TrueOn 77824 81918 :=
  join (by decide : 79872 ≤ 79870+2) (by decide) cover_0_6 cover_0_7
theorem cover_1_4 : TrueOn 81920 86014 :=
  join (by decide : 83968 ≤ 83966+2) (by decide) cover_0_8 cover_0_9
theorem cover_1_5 : TrueOn 86016 90110 :=
  join (by decide : 88064 ≤ 88062+2) (by decide) cover_0_10 cover_0_11
theorem cover_1_6 : TrueOn 90112 94206 :=
  join (by decide : 92160 ≤ 92158+2) (by decide) cover_0_12 cover_0_13
theorem cover_1_7 : TrueOn 94208 98302 :=
  join (by decide : 96256 ≤ 96254+2) (by decide) cover_0_14 cover_0_15
theorem cover_1_8 : TrueOn 98304 102398 :=
  join (by decide : 100352 ≤ 100350+2) (by decide) cover_0_16 cover_0_17
theorem cover_1_9 : TrueOn 102400 106494 :=
  join (by decide : 104448 ≤ 104446+2) (by decide) cover_0_18 cover_0_19
theorem cover_1_10 : TrueOn 106496 110590 :=
  join (by decide : 108544 ≤ 108542+2) (by decide) cover_0_20 cover_0_21
theorem cover_1_11 : TrueOn 110592 114686 :=
  join (by decide : 112640 ≤ 112638+2) (by decide) cover_0_22 cover_0_23
theorem cover_1_12 : TrueOn 114688 118782 :=
  join (by decide : 116736 ≤ 116734+2) (by decide) cover_0_24 cover_0_25
theorem cover_1_13 : TrueOn 118784 122878 :=
  join (by decide : 120832 ≤ 120830+2) (by decide) cover_0_26 cover_0_27
theorem cover_1_14 : TrueOn 122880 126974 :=
  join (by decide : 124928 ≤ 124926+2) (by decide) cover_0_28 cover_0_29
theorem cover_1_15 : TrueOn 126976 131070 :=
  join (by decide : 129024 ≤ 129022+2) (by decide) cover_0_30 cover_0_31
theorem cover_1_16 : TrueOn 131072 135166 :=
  join (by decide : 133120 ≤ 133118+2) (by decide) cover_0_32 cover_0_33
theorem cover_1_17 : TrueOn 135168 139262 :=
  join (by decide : 137216 ≤ 137214+2) (by decide) cover_0_34 cover_0_35
theorem cover_1_18 : TrueOn 139264 143358 :=
  join (by decide : 141312 ≤ 141310+2) (by decide) cover_0_36 cover_0_37
theorem cover_1_19 : TrueOn 143360 147454 :=
  join (by decide : 145408 ≤ 145406+2) (by decide) cover_0_38 cover_0_39
theorem cover_1_20 : TrueOn 147456 151550 :=
  join (by decide : 149504 ≤ 149502+2) (by decide) cover_0_40 cover_0_41
theorem cover_1_21 : TrueOn 151552 155646 :=
  join (by decide : 153600 ≤ 153598+2) (by decide) cover_0_42 cover_0_43
theorem cover_1_22 : TrueOn 155648 159742 :=
  join (by decide : 157696 ≤ 157694+2) (by decide) cover_0_44 cover_0_45
theorem cover_1_23 : TrueOn 159744 163838 :=
  join (by decide : 161792 ≤ 161790+2) (by decide) cover_0_46 cover_0_47
theorem cover_1_24 : TrueOn 163840 167934 :=
  join (by decide : 165888 ≤ 165886+2) (by decide) cover_0_48 cover_0_49
theorem cover_1_25 : TrueOn 167936 172030 :=
  join (by decide : 169984 ≤ 169982+2) (by decide) cover_0_50 cover_0_51
theorem cover_1_26 : TrueOn 172032 176126 :=
  join (by decide : 174080 ≤ 174078+2) (by decide) cover_0_52 cover_0_53
theorem cover_1_27 : TrueOn 176128 180222 :=
  join (by decide : 178176 ≤ 178174+2) (by decide) cover_0_54 cover_0_55
theorem cover_1_28 : TrueOn 180224 184318 :=
  join (by decide : 182272 ≤ 182270+2) (by decide) cover_0_56 cover_0_57
theorem cover_1_29 : TrueOn 184320 188414 :=
  join (by decide : 186368 ≤ 186366+2) (by decide) cover_0_58 cover_0_59
theorem cover_1_30 : TrueOn 188416 192510 :=
  join (by decide : 190464 ≤ 190462+2) (by decide) cover_0_60 cover_0_61
theorem cover_1_31 : TrueOn 192512 196606 :=
  join (by decide : 194560 ≤ 194558+2) (by decide) cover_0_62 cover_0_63
theorem cover_1_32 : TrueOn 196608 200702 :=
  join (by decide : 198656 ≤ 198654+2) (by decide) cover_0_64 cover_0_65
theorem cover_1_33 : TrueOn 200704 204798 :=
  join (by decide : 202752 ≤ 202750+2) (by decide) cover_0_66 cover_0_67
theorem cover_1_34 : TrueOn 204800 208894 :=
  join (by decide : 206848 ≤ 206846+2) (by decide) cover_0_68 cover_0_69
theorem cover_1_35 : TrueOn 208896 212990 :=
  join (by decide : 210944 ≤ 210942+2) (by decide) cover_0_70 cover_0_71
theorem cover_1_36 : TrueOn 212992 217086 :=
  join (by decide : 215040 ≤ 215038+2) (by decide) cover_0_72 cover_0_73
theorem cover_1_37 : TrueOn 217088 221182 :=
  join (by decide : 219136 ≤ 219134+2) (by decide) cover_0_74 cover_0_75
theorem cover_1_38 : TrueOn 221184 225278 :=
  join (by decide : 223232 ≤ 223230+2) (by decide) cover_0_76 cover_0_77
theorem cover_1_39 : TrueOn 225280 229374 :=
  join (by decide : 227328 ≤ 227326+2) (by decide) cover_0_78 cover_0_79
theorem cover_1_40 : TrueOn 229376 233470 :=
  join (by decide : 231424 ≤ 231422+2) (by decide) cover_0_80 cover_0_81
theorem cover_1_41 : TrueOn 233472 237566 :=
  join (by decide : 235520 ≤ 235518+2) (by decide) cover_0_82 cover_0_83
theorem cover_1_42 : TrueOn 237568 241662 :=
  join (by decide : 239616 ≤ 239614+2) (by decide) cover_0_84 cover_0_85
theorem cover_1_43 : TrueOn 241664 245758 :=
  join (by decide : 243712 ≤ 243710+2) (by decide) cover_0_86 cover_0_87
theorem cover_1_44 : TrueOn 245760 249854 :=
  join (by decide : 247808 ≤ 247806+2) (by decide) cover_0_88 cover_0_89
theorem cover_1_45 : TrueOn 249856 253950 :=
  join (by decide : 251904 ≤ 251902+2) (by decide) cover_0_90 cover_0_91
theorem cover_1_46 : TrueOn 253952 258046 :=
  join (by decide : 256000 ≤ 255998+2) (by decide) cover_0_92 cover_0_93
theorem cover_1_47 : TrueOn 258048 262036 :=
  join (by decide : 260096 ≤ 260094+2) (by decide) cover_0_94 cover_0_95
theorem cover_2_0 : TrueOn 65536 73726 :=
  join (by decide : 69632 ≤ 69630+2) (by decide) cover_1_0 cover_1_1
theorem cover_2_1 : TrueOn 73728 81918 :=
  join (by decide : 77824 ≤ 77822+2) (by decide) cover_1_2 cover_1_3
theorem cover_2_2 : TrueOn 81920 90110 :=
  join (by decide : 86016 ≤ 86014+2) (by decide) cover_1_4 cover_1_5
theorem cover_2_3 : TrueOn 90112 98302 :=
  join (by decide : 94208 ≤ 94206+2) (by decide) cover_1_6 cover_1_7
theorem cover_2_4 : TrueOn 98304 106494 :=
  join (by decide : 102400 ≤ 102398+2) (by decide) cover_1_8 cover_1_9
theorem cover_2_5 : TrueOn 106496 114686 :=
  join (by decide : 110592 ≤ 110590+2) (by decide) cover_1_10 cover_1_11
theorem cover_2_6 : TrueOn 114688 122878 :=
  join (by decide : 118784 ≤ 118782+2) (by decide) cover_1_12 cover_1_13
theorem cover_2_7 : TrueOn 122880 131070 :=
  join (by decide : 126976 ≤ 126974+2) (by decide) cover_1_14 cover_1_15
theorem cover_2_8 : TrueOn 131072 139262 :=
  join (by decide : 135168 ≤ 135166+2) (by decide) cover_1_16 cover_1_17
theorem cover_2_9 : TrueOn 139264 147454 :=
  join (by decide : 143360 ≤ 143358+2) (by decide) cover_1_18 cover_1_19
theorem cover_2_10 : TrueOn 147456 155646 :=
  join (by decide : 151552 ≤ 151550+2) (by decide) cover_1_20 cover_1_21
theorem cover_2_11 : TrueOn 155648 163838 :=
  join (by decide : 159744 ≤ 159742+2) (by decide) cover_1_22 cover_1_23
theorem cover_2_12 : TrueOn 163840 172030 :=
  join (by decide : 167936 ≤ 167934+2) (by decide) cover_1_24 cover_1_25
theorem cover_2_13 : TrueOn 172032 180222 :=
  join (by decide : 176128 ≤ 176126+2) (by decide) cover_1_26 cover_1_27
theorem cover_2_14 : TrueOn 180224 188414 :=
  join (by decide : 184320 ≤ 184318+2) (by decide) cover_1_28 cover_1_29
theorem cover_2_15 : TrueOn 188416 196606 :=
  join (by decide : 192512 ≤ 192510+2) (by decide) cover_1_30 cover_1_31
theorem cover_2_16 : TrueOn 196608 204798 :=
  join (by decide : 200704 ≤ 200702+2) (by decide) cover_1_32 cover_1_33
theorem cover_2_17 : TrueOn 204800 212990 :=
  join (by decide : 208896 ≤ 208894+2) (by decide) cover_1_34 cover_1_35
theorem cover_2_18 : TrueOn 212992 221182 :=
  join (by decide : 217088 ≤ 217086+2) (by decide) cover_1_36 cover_1_37
theorem cover_2_19 : TrueOn 221184 229374 :=
  join (by decide : 225280 ≤ 225278+2) (by decide) cover_1_38 cover_1_39
theorem cover_2_20 : TrueOn 229376 237566 :=
  join (by decide : 233472 ≤ 233470+2) (by decide) cover_1_40 cover_1_41
theorem cover_2_21 : TrueOn 237568 245758 :=
  join (by decide : 241664 ≤ 241662+2) (by decide) cover_1_42 cover_1_43
theorem cover_2_22 : TrueOn 245760 253950 :=
  join (by decide : 249856 ≤ 249854+2) (by decide) cover_1_44 cover_1_45
theorem cover_2_23 : TrueOn 253952 262036 :=
  join (by decide : 258048 ≤ 258046+2) (by decide) cover_1_46 cover_1_47
theorem cover_3_0 : TrueOn 65536 81918 :=
  join (by decide : 73728 ≤ 73726+2) (by decide) cover_2_0 cover_2_1
theorem cover_3_1 : TrueOn 81920 98302 :=
  join (by decide : 90112 ≤ 90110+2) (by decide) cover_2_2 cover_2_3
theorem cover_3_2 : TrueOn 98304 114686 :=
  join (by decide : 106496 ≤ 106494+2) (by decide) cover_2_4 cover_2_5
theorem cover_3_3 : TrueOn 114688 131070 :=
  join (by decide : 122880 ≤ 122878+2) (by decide) cover_2_6 cover_2_7
theorem cover_3_4 : TrueOn 131072 147454 :=
  join (by decide : 139264 ≤ 139262+2) (by decide) cover_2_8 cover_2_9
theorem cover_3_5 : TrueOn 147456 163838 :=
  join (by decide : 155648 ≤ 155646+2) (by decide) cover_2_10 cover_2_11
theorem cover_3_6 : TrueOn 163840 180222 :=
  join (by decide : 172032 ≤ 172030+2) (by decide) cover_2_12 cover_2_13
theorem cover_3_7 : TrueOn 180224 196606 :=
  join (by decide : 188416 ≤ 188414+2) (by decide) cover_2_14 cover_2_15
theorem cover_3_8 : TrueOn 196608 212990 :=
  join (by decide : 204800 ≤ 204798+2) (by decide) cover_2_16 cover_2_17
theorem cover_3_9 : TrueOn 212992 229374 :=
  join (by decide : 221184 ≤ 221182+2) (by decide) cover_2_18 cover_2_19
theorem cover_3_10 : TrueOn 229376 245758 :=
  join (by decide : 237568 ≤ 237566+2) (by decide) cover_2_20 cover_2_21
theorem cover_3_11 : TrueOn 245760 262036 :=
  join (by decide : 253952 ≤ 253950+2) (by decide) cover_2_22 cover_2_23
theorem cover_4_0 : TrueOn 65536 98302 :=
  join (by decide : 81920 ≤ 81918+2) (by decide) cover_3_0 cover_3_1
theorem cover_4_1 : TrueOn 98304 131070 :=
  join (by decide : 114688 ≤ 114686+2) (by decide) cover_3_2 cover_3_3
theorem cover_4_2 : TrueOn 131072 163838 :=
  join (by decide : 147456 ≤ 147454+2) (by decide) cover_3_4 cover_3_5
theorem cover_4_3 : TrueOn 163840 196606 :=
  join (by decide : 180224 ≤ 180222+2) (by decide) cover_3_6 cover_3_7
theorem cover_4_4 : TrueOn 196608 229374 :=
  join (by decide : 212992 ≤ 212990+2) (by decide) cover_3_8 cover_3_9
theorem cover_4_5 : TrueOn 229376 262036 :=
  join (by decide : 245760 ≤ 245758+2) (by decide) cover_3_10 cover_3_11
theorem cover_5_0 : TrueOn 65536 131070 :=
  join (by decide : 98304 ≤ 98302+2) (by decide) cover_4_0 cover_4_1
theorem cover_5_1 : TrueOn 131072 196606 :=
  join (by decide : 163840 ≤ 163838+2) (by decide) cover_4_2 cover_4_3
theorem cover_5_2 : TrueOn 196608 262036 :=
  join (by decide : 229376 ≤ 229374+2) (by decide) cover_4_4 cover_4_5
theorem cover_6_0 : TrueOn 65536 196606 :=
  join (by decide : 131072 ≤ 131070+2) (by decide) cover_5_0 cover_5_1
theorem cover_7_0 : TrueOn 65536 262036 :=
  join (by decide : 196608 ≤ 196606+2) (by decide) cover_6_0 cover_5_2

theorem tested : TrueOn 65536 262036 := cover_7_0

theorem complete :
    ∀ n : ℕ, 65536 ≤ n → n ≤ 262036 → Even n →
      G018Transfer.good n ∧ G018Disc.OK n ∧ G018RealRoots.realTest n :=
  all_three (by decide) tested

#print axioms tested
#print axioms complete

theorem Gn45EvenSetDiscThrough262036 : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → n ≤ 262036 → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let A := fun i : ℕ => ((Finset.univ : Finset (Fin (2*i+2) → Fin n)).filter
        (fun f => (∀ j, (f j).val ∈ P) ∧ (∑ j, (f j).val) = n)).card
      let F := fun z : ℂ => ∑ i ∈ Finset.range n,
        (A i : ℂ) * z^i / (Nat.factorial (2*i+2) : ℂ)
      ∀ z : ℂ, (n:ℝ)^2 * ‖z‖ ≤ k → 2*‖F z - F 0‖ < ‖F 0‖) := by
  intro n hn hu he
  exact (complete n hn hu he).2.1

#print axioms Gn45EvenSetDiscThrough262036

theorem Gn45ColoredLadderFreeEnergyThrough262036 : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → n ≤ 262036 → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
      let H := fun j : ℕ => R (n+6*j) * R (n-6*j)
      ∀ Z : ℕ → ℕ, Z 0 = 1 → Z 1 = R n →
        (∀ i : ℕ, Z (i+2) = R n * Z (i+1) + H ((i+2)/2) * Z i) →
        2^k * (∏ j ∈ Finset.Icc 1 k, H j) < Z (2*k)) := by
  intro n hn hu he
  exact (complete n hn hu he).1

#print axioms Gn45ColoredLadderFreeEnergyThrough262036

theorem Gn45DampedRealRootedWindowThrough262036 : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → n ≤ 262036 → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
      let T := fun i : ℕ => i*(i-1)/2
      let F := fun x : ℝ => ∑ i ∈ Finset.range (2*k+1),
        (R (n-6*k+6*i) : ℝ) * (k:ℝ)^(T (2*k)-T i) * x^i
      0 < F 1 ∧ ∃ z : Fin (2*k) → ℝ, Function.Injective z ∧ ∀ i, z i < 0 ∧ F (z i) = 0) := by
  intro n hn hu he
  exact (complete n hn hu he).2.2

#print axioms Gn45DampedRealRootedWindowThrough262036

end G018Packed
