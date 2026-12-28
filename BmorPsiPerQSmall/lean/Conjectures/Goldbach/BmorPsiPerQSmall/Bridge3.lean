import Conjectures.Goldbach.BmorPsiPerQSmall.Bridge2
import Conjectures.Goldbach.BmorPsiPerQSmall.State27
import Conjectures.Goldbach.BmorPsiPerQSmall.State31

namespace G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs24 : FullSheets 960 V24 := by
  unfold V24
  refine full_cons (chart 960 seeds66 (by decide) b0960_1 b0960_7 b0960_11 b0960_13 b0960_17 b0960_19 b0960_23 b0960_29).property ?_
  refine full_cons (chart 961 seeds66 (by decide) b0961_1 b0961_7 b0961_11 b0961_13 b0961_17 b0961_19 b0961_23 b0961_29).property ?_
  refine full_cons (chart 962 seeds67 (by decide) b0962_1 b0962_7 b0962_11 b0962_13 b0962_17 b0962_19 b0962_23 b0962_29).property ?_
  refine full_cons (chart 963 seeds67 (by decide) b0963_1 b0963_7 b0963_11 b0963_13 b0963_17 b0963_19 b0963_23 b0963_29).property ?_
  refine full_cons (chart 964 seeds67 (by decide) b0964_1 b0964_7 b0964_11 b0964_13 b0964_17 b0964_19 b0964_23 b0964_29).property ?_
  refine full_cons (chart 965 seeds67 (by decide) b0965_1 b0965_7 b0965_11 b0965_13 b0965_17 b0965_19 b0965_23 b0965_29).property ?_
  refine full_cons (chart 966 seeds67 (by decide) b0966_1 b0966_7 b0966_11 b0966_13 b0966_17 b0966_19 b0966_23 b0966_29).property ?_
  refine full_cons (chart 967 seeds67 (by decide) b0967_1 b0967_7 b0967_11 b0967_13 b0967_17 b0967_19 b0967_23 b0967_29).property ?_
  refine full_cons (chart 968 seeds67 (by decide) b0968_1 b0968_7 b0968_11 b0968_13 b0968_17 b0968_19 b0968_23 b0968_29).property ?_
  refine full_cons (chart 969 seeds67 (by decide) b0969_1 b0969_7 b0969_11 b0969_13 b0969_17 b0969_19 b0969_23 b0969_29).property ?_
  refine full_cons (chart 970 seeds67 (by decide) b0970_1 b0970_7 b0970_11 b0970_13 b0970_17 b0970_19 b0970_23 b0970_29).property ?_
  refine full_cons (chart 971 seeds67 (by decide) b0971_1 b0971_7 b0971_11 b0971_13 b0971_17 b0971_19 b0971_23 b0971_29).property ?_
  refine full_cons (chart 972 seeds67 (by decide) b0972_1 b0972_7 b0972_11 b0972_13 b0972_17 b0972_19 b0972_23 b0972_29).property ?_
  refine full_cons (chart 973 seeds67 (by decide) b0973_1 b0973_7 b0973_11 b0973_13 b0973_17 b0973_19 b0973_23 b0973_29).property ?_
  refine full_cons (chart 974 seeds67 (by decide) b0974_1 b0974_7 b0974_11 b0974_13 b0974_17 b0974_19 b0974_23 b0974_29).property ?_
  refine full_cons (chart 975 seeds67 (by decide) b0975_1 b0975_7 b0975_11 b0975_13 b0975_17 b0975_19 b0975_23 b0975_29).property ?_
  refine full_cons (chart 976 seeds67 (by decide) b0976_1 b0976_7 b0976_11 b0976_13 b0976_17 b0976_19 b0976_23 b0976_29).property ?_
  refine full_cons (chart 977 seeds67 (by decide) b0977_1 b0977_7 b0977_11 b0977_13 b0977_17 b0977_19 b0977_23 b0977_29).property ?_
  refine full_cons (chart 978 seeds67 (by decide) b0978_1 b0978_7 b0978_11 b0978_13 b0978_17 b0978_19 b0978_23 b0978_29).property ?_
  refine full_cons (chart 979 seeds67 (by decide) b0979_1 b0979_7 b0979_11 b0979_13 b0979_17 b0979_19 b0979_23 b0979_29).property ?_
  refine full_cons (chart 980 seeds67 (by decide) b0980_1 b0980_7 b0980_11 b0980_13 b0980_17 b0980_19 b0980_23 b0980_29).property ?_
  refine full_cons (chart 981 seeds67 (by decide) b0981_1 b0981_7 b0981_11 b0981_13 b0981_17 b0981_19 b0981_23 b0981_29).property ?_
  refine full_cons (chart 982 seeds67 (by decide) b0982_1 b0982_7 b0982_11 b0982_13 b0982_17 b0982_19 b0982_23 b0982_29).property ?_
  refine full_cons (chart 983 seeds67 (by decide) b0983_1 b0983_7 b0983_11 b0983_13 b0983_17 b0983_19 b0983_23 b0983_29).property ?_
  refine full_cons (chart 984 seeds67 (by decide) b0984_1 b0984_7 b0984_11 b0984_13 b0984_17 b0984_19 b0984_23 b0984_29).property ?_
  refine full_cons (chart 985 seeds67 (by decide) b0985_1 b0985_7 b0985_11 b0985_13 b0985_17 b0985_19 b0985_23 b0985_29).property ?_
  refine full_cons (chart 986 seeds67 (by decide) b0986_1 b0986_7 b0986_11 b0986_13 b0986_17 b0986_19 b0986_23 b0986_29).property ?_
  refine full_cons (chart 987 seeds67 (by decide) b0987_1 b0987_7 b0987_11 b0987_13 b0987_17 b0987_19 b0987_23 b0987_29).property ?_
  refine full_cons (chart 988 seeds67 (by decide) b0988_1 b0988_7 b0988_11 b0988_13 b0988_17 b0988_19 b0988_23 b0988_29).property ?_
  refine full_cons (chart 989 seeds67 (by decide) b0989_1 b0989_7 b0989_11 b0989_13 b0989_17 b0989_19 b0989_23 b0989_29).property ?_
  refine full_cons (chart 990 seeds67 (by decide) b0990_1 b0990_7 b0990_11 b0990_13 b0990_17 b0990_19 b0990_23 b0990_29).property ?_
  refine full_cons (chart 991 seeds67 (by decide) b0991_1 b0991_7 b0991_11 b0991_13 b0991_17 b0991_19 b0991_23 b0991_29).property ?_
  refine full_cons (chart 992 seeds67 (by decide) b0992_1 b0992_7 b0992_11 b0992_13 b0992_17 b0992_19 b0992_23 b0992_29).property ?_
  refine full_cons (chart 993 seeds67 (by decide) b0993_1 b0993_7 b0993_11 b0993_13 b0993_17 b0993_19 b0993_23 b0993_29).property ?_
  refine full_cons (chart 994 seeds67 (by decide) b0994_1 b0994_7 b0994_11 b0994_13 b0994_17 b0994_19 b0994_23 b0994_29).property ?_
  refine full_cons (chart 995 seeds67 (by decide) b0995_1 b0995_7 b0995_11 b0995_13 b0995_17 b0995_19 b0995_23 b0995_29).property ?_
  refine full_cons (chart 996 seeds68 (by decide) b0996_1 b0996_7 b0996_11 b0996_13 b0996_17 b0996_19 b0996_23 b0996_29).property ?_
  refine full_cons (chart 997 seeds68 (by decide) b0997_1 b0997_7 b0997_11 b0997_13 b0997_17 b0997_19 b0997_23 b0997_29).property ?_
  refine full_cons (chart 998 seeds68 (by decide) b0998_1 b0998_7 b0998_11 b0998_13 b0998_17 b0998_19 b0998_23 b0998_29).property ?_
  refine full_cons (chart 999 seeds68 (by decide) b0999_1 b0999_7 b0999_11 b0999_13 b0999_17 b0999_19 b0999_23 b0999_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update24 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 960 0 st) (h : Final (cached c 960 V24 st)) :
    Valid c 1000 0 h.out :=
  run_chunk hc hd runs24 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs25 : FullSheets 1000 V25 := by
  unfold V25
  refine full_cons (chart 1000 seeds68 (by decide) b1000_1 b1000_7 b1000_11 b1000_13 b1000_17 b1000_19 b1000_23 b1000_29).property ?_
  refine full_cons (chart 1001 seeds68 (by decide) b1001_1 b1001_7 b1001_11 b1001_13 b1001_17 b1001_19 b1001_23 b1001_29).property ?_
  refine full_cons (chart 1002 seeds68 (by decide) b1002_1 b1002_7 b1002_11 b1002_13 b1002_17 b1002_19 b1002_23 b1002_29).property ?_
  refine full_cons (chart 1003 seeds68 (by decide) b1003_1 b1003_7 b1003_11 b1003_13 b1003_17 b1003_19 b1003_23 b1003_29).property ?_
  refine full_cons (chart 1004 seeds68 (by decide) b1004_1 b1004_7 b1004_11 b1004_13 b1004_17 b1004_19 b1004_23 b1004_29).property ?_
  refine full_cons (chart 1005 seeds68 (by decide) b1005_1 b1005_7 b1005_11 b1005_13 b1005_17 b1005_19 b1005_23 b1005_29).property ?_
  refine full_cons (chart 1006 seeds68 (by decide) b1006_1 b1006_7 b1006_11 b1006_13 b1006_17 b1006_19 b1006_23 b1006_29).property ?_
  refine full_cons (chart 1007 seeds68 (by decide) b1007_1 b1007_7 b1007_11 b1007_13 b1007_17 b1007_19 b1007_23 b1007_29).property ?_
  refine full_cons (chart 1008 seeds68 (by decide) b1008_1 b1008_7 b1008_11 b1008_13 b1008_17 b1008_19 b1008_23 b1008_29).property ?_
  refine full_cons (chart 1009 seeds68 (by decide) b1009_1 b1009_7 b1009_11 b1009_13 b1009_17 b1009_19 b1009_23 b1009_29).property ?_
  refine full_cons (chart 1010 seeds68 (by decide) b1010_1 b1010_7 b1010_11 b1010_13 b1010_17 b1010_19 b1010_23 b1010_29).property ?_
  refine full_cons (chart 1011 seeds68 (by decide) b1011_1 b1011_7 b1011_11 b1011_13 b1011_17 b1011_19 b1011_23 b1011_29).property ?_
  refine full_cons (chart 1012 seeds68 (by decide) b1012_1 b1012_7 b1012_11 b1012_13 b1012_17 b1012_19 b1012_23 b1012_29).property ?_
  refine full_cons (chart 1013 seeds68 (by decide) b1013_1 b1013_7 b1013_11 b1013_13 b1013_17 b1013_19 b1013_23 b1013_29).property ?_
  refine full_cons (chart 1014 seeds68 (by decide) b1014_1 b1014_7 b1014_11 b1014_13 b1014_17 b1014_19 b1014_23 b1014_29).property ?_
  refine full_cons (chart 1015 seeds68 (by decide) b1015_1 b1015_7 b1015_11 b1015_13 b1015_17 b1015_19 b1015_23 b1015_29).property ?_
  refine full_cons (chart 1016 seeds68 (by decide) b1016_1 b1016_7 b1016_11 b1016_13 b1016_17 b1016_19 b1016_23 b1016_29).property ?_
  refine full_cons (chart 1017 seeds68 (by decide) b1017_1 b1017_7 b1017_11 b1017_13 b1017_17 b1017_19 b1017_23 b1017_29).property ?_
  refine full_cons (chart 1018 seeds68 (by decide) b1018_1 b1018_7 b1018_11 b1018_13 b1018_17 b1018_19 b1018_23 b1018_29).property ?_
  refine full_cons (chart 1019 seeds68 (by decide) b1019_1 b1019_7 b1019_11 b1019_13 b1019_17 b1019_19 b1019_23 b1019_29).property ?_
  refine full_cons (chart 1020 seeds68 (by decide) b1020_1 b1020_7 b1020_11 b1020_13 b1020_17 b1020_19 b1020_23 b1020_29).property ?_
  refine full_cons (chart 1021 seeds68 (by decide) b1021_1 b1021_7 b1021_11 b1021_13 b1021_17 b1021_19 b1021_23 b1021_29).property ?_
  refine full_cons (chart 1022 seeds68 (by decide) b1022_1 b1022_7 b1022_11 b1022_13 b1022_17 b1022_19 b1022_23 b1022_29).property ?_
  refine full_cons (chart 1023 seeds68 (by decide) b1023_1 b1023_7 b1023_11 b1023_13 b1023_17 b1023_19 b1023_23 b1023_29).property ?_
  refine full_cons (chart 1024 seeds68 (by decide) b1024_1 b1024_7 b1024_11 b1024_13 b1024_17 b1024_19 b1024_23 b1024_29).property ?_
  refine full_cons (chart 1025 seeds68 (by decide) b1025_1 b1025_7 b1025_11 b1025_13 b1025_17 b1025_19 b1025_23 b1025_29).property ?_
  refine full_cons (chart 1026 seeds68 (by decide) b1026_1 b1026_7 b1026_11 b1026_13 b1026_17 b1026_19 b1026_23 b1026_29).property ?_
  refine full_cons (chart 1027 seeds68 (by decide) b1027_1 b1027_7 b1027_11 b1027_13 b1027_17 b1027_19 b1027_23 b1027_29).property ?_
  refine full_cons (chart 1028 seeds69 (by decide) b1028_1 b1028_7 b1028_11 b1028_13 b1028_17 b1028_19 b1028_23 b1028_29).property ?_
  refine full_cons (chart 1029 seeds69 (by decide) b1029_1 b1029_7 b1029_11 b1029_13 b1029_17 b1029_19 b1029_23 b1029_29).property ?_
  refine full_cons (chart 1030 seeds69 (by decide) b1030_1 b1030_7 b1030_11 b1030_13 b1030_17 b1030_19 b1030_23 b1030_29).property ?_
  refine full_cons (chart 1031 seeds69 (by decide) b1031_1 b1031_7 b1031_11 b1031_13 b1031_17 b1031_19 b1031_23 b1031_29).property ?_
  refine full_cons (chart 1032 seeds69 (by decide) b1032_1 b1032_7 b1032_11 b1032_13 b1032_17 b1032_19 b1032_23 b1032_29).property ?_
  refine full_cons (chart 1033 seeds69 (by decide) b1033_1 b1033_7 b1033_11 b1033_13 b1033_17 b1033_19 b1033_23 b1033_29).property ?_
  refine full_cons (chart 1034 seeds69 (by decide) b1034_1 b1034_7 b1034_11 b1034_13 b1034_17 b1034_19 b1034_23 b1034_29).property ?_
  refine full_cons (chart 1035 seeds69 (by decide) b1035_1 b1035_7 b1035_11 b1035_13 b1035_17 b1035_19 b1035_23 b1035_29).property ?_
  refine full_cons (chart 1036 seeds69 (by decide) b1036_1 b1036_7 b1036_11 b1036_13 b1036_17 b1036_19 b1036_23 b1036_29).property ?_
  refine full_cons (chart 1037 seeds69 (by decide) b1037_1 b1037_7 b1037_11 b1037_13 b1037_17 b1037_19 b1037_23 b1037_29).property ?_
  refine full_cons (chart 1038 seeds69 (by decide) b1038_1 b1038_7 b1038_11 b1038_13 b1038_17 b1038_19 b1038_23 b1038_29).property ?_
  refine full_cons (chart 1039 seeds69 (by decide) b1039_1 b1039_7 b1039_11 b1039_13 b1039_17 b1039_19 b1039_23 b1039_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update25 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1000 0 st) (h : Final (cached c 1000 V25 st)) :
    Valid c 1040 0 h.out :=
  run_chunk hc hd runs25 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs26 : FullSheets 1040 V26 := by
  unfold V26
  refine full_cons (chart 1040 seeds69 (by decide) b1040_1 b1040_7 b1040_11 b1040_13 b1040_17 b1040_19 b1040_23 b1040_29).property ?_
  refine full_cons (chart 1041 seeds69 (by decide) b1041_1 b1041_7 b1041_11 b1041_13 b1041_17 b1041_19 b1041_23 b1041_29).property ?_
  refine full_cons (chart 1042 seeds69 (by decide) b1042_1 b1042_7 b1042_11 b1042_13 b1042_17 b1042_19 b1042_23 b1042_29).property ?_
  refine full_cons (chart 1043 seeds69 (by decide) b1043_1 b1043_7 b1043_11 b1043_13 b1043_17 b1043_19 b1043_23 b1043_29).property ?_
  refine full_cons (chart 1044 seeds69 (by decide) b1044_1 b1044_7 b1044_11 b1044_13 b1044_17 b1044_19 b1044_23 b1044_29).property ?_
  refine full_cons (chart 1045 seeds69 (by decide) b1045_1 b1045_7 b1045_11 b1045_13 b1045_17 b1045_19 b1045_23 b1045_29).property ?_
  refine full_cons (chart 1046 seeds69 (by decide) b1046_1 b1046_7 b1046_11 b1046_13 b1046_17 b1046_19 b1046_23 b1046_29).property ?_
  refine full_cons (chart 1047 seeds69 (by decide) b1047_1 b1047_7 b1047_11 b1047_13 b1047_17 b1047_19 b1047_23 b1047_29).property ?_
  refine full_cons (chart 1048 seeds69 (by decide) b1048_1 b1048_7 b1048_11 b1048_13 b1048_17 b1048_19 b1048_23 b1048_29).property ?_
  refine full_cons (chart 1049 seeds69 (by decide) b1049_1 b1049_7 b1049_11 b1049_13 b1049_17 b1049_19 b1049_23 b1049_29).property ?_
  refine full_cons (chart 1050 seeds69 (by decide) b1050_1 b1050_7 b1050_11 b1050_13 b1050_17 b1050_19 b1050_23 b1050_29).property ?_
  refine full_cons (chart 1051 seeds69 (by decide) b1051_1 b1051_7 b1051_11 b1051_13 b1051_17 b1051_19 b1051_23 b1051_29).property ?_
  refine full_cons (chart 1052 seeds69 (by decide) b1052_1 b1052_7 b1052_11 b1052_13 b1052_17 b1052_19 b1052_23 b1052_29).property ?_
  refine full_cons (chart 1053 seeds69 (by decide) b1053_1 b1053_7 b1053_11 b1053_13 b1053_17 b1053_19 b1053_23 b1053_29).property ?_
  refine full_cons (chart 1054 seeds69 (by decide) b1054_1 b1054_7 b1054_11 b1054_13 b1054_17 b1054_19 b1054_23 b1054_29).property ?_
  refine full_cons (chart 1055 seeds69 (by decide) b1055_1 b1055_7 b1055_11 b1055_13 b1055_17 b1055_19 b1055_23 b1055_29).property ?_
  refine full_cons (chart 1056 seeds69 (by decide) b1056_1 b1056_7 b1056_11 b1056_13 b1056_17 b1056_19 b1056_23 b1056_29).property ?_
  refine full_cons (chart 1057 seeds69 (by decide) b1057_1 b1057_7 b1057_11 b1057_13 b1057_17 b1057_19 b1057_23 b1057_29).property ?_
  refine full_cons (chart 1058 seeds69 (by decide) b1058_1 b1058_7 b1058_11 b1058_13 b1058_17 b1058_19 b1058_23 b1058_29).property ?_
  refine full_cons (chart 1059 seeds69 (by decide) b1059_1 b1059_7 b1059_11 b1059_13 b1059_17 b1059_19 b1059_23 b1059_29).property ?_
  refine full_cons (chart 1060 seeds69 (by decide) b1060_1 b1060_7 b1060_11 b1060_13 b1060_17 b1060_19 b1060_23 b1060_29).property ?_
  refine full_cons (chart 1061 seeds70 (by decide) b1061_1 b1061_7 b1061_11 b1061_13 b1061_17 b1061_19 b1061_23 b1061_29).property ?_
  refine full_cons (chart 1062 seeds70 (by decide) b1062_1 b1062_7 b1062_11 b1062_13 b1062_17 b1062_19 b1062_23 b1062_29).property ?_
  refine full_cons (chart 1063 seeds70 (by decide) b1063_1 b1063_7 b1063_11 b1063_13 b1063_17 b1063_19 b1063_23 b1063_29).property ?_
  refine full_cons (chart 1064 seeds70 (by decide) b1064_1 b1064_7 b1064_11 b1064_13 b1064_17 b1064_19 b1064_23 b1064_29).property ?_
  refine full_cons (chart 1065 seeds70 (by decide) b1065_1 b1065_7 b1065_11 b1065_13 b1065_17 b1065_19 b1065_23 b1065_29).property ?_
  refine full_cons (chart 1066 seeds70 (by decide) b1066_1 b1066_7 b1066_11 b1066_13 b1066_17 b1066_19 b1066_23 b1066_29).property ?_
  refine full_cons (chart 1067 seeds70 (by decide) b1067_1 b1067_7 b1067_11 b1067_13 b1067_17 b1067_19 b1067_23 b1067_29).property ?_
  refine full_cons (chart 1068 seeds70 (by decide) b1068_1 b1068_7 b1068_11 b1068_13 b1068_17 b1068_19 b1068_23 b1068_29).property ?_
  refine full_cons (chart 1069 seeds70 (by decide) b1069_1 b1069_7 b1069_11 b1069_13 b1069_17 b1069_19 b1069_23 b1069_29).property ?_
  refine full_cons (chart 1070 seeds70 (by decide) b1070_1 b1070_7 b1070_11 b1070_13 b1070_17 b1070_19 b1070_23 b1070_29).property ?_
  refine full_cons (chart 1071 seeds70 (by decide) b1071_1 b1071_7 b1071_11 b1071_13 b1071_17 b1071_19 b1071_23 b1071_29).property ?_
  refine full_cons (chart 1072 seeds70 (by decide) b1072_1 b1072_7 b1072_11 b1072_13 b1072_17 b1072_19 b1072_23 b1072_29).property ?_
  refine full_cons (chart 1073 seeds70 (by decide) b1073_1 b1073_7 b1073_11 b1073_13 b1073_17 b1073_19 b1073_23 b1073_29).property ?_
  refine full_cons (chart 1074 seeds70 (by decide) b1074_1 b1074_7 b1074_11 b1074_13 b1074_17 b1074_19 b1074_23 b1074_29).property ?_
  refine full_cons (chart 1075 seeds70 (by decide) b1075_1 b1075_7 b1075_11 b1075_13 b1075_17 b1075_19 b1075_23 b1075_29).property ?_
  refine full_cons (chart 1076 seeds70 (by decide) b1076_1 b1076_7 b1076_11 b1076_13 b1076_17 b1076_19 b1076_23 b1076_29).property ?_
  refine full_cons (chart 1077 seeds70 (by decide) b1077_1 b1077_7 b1077_11 b1077_13 b1077_17 b1077_19 b1077_23 b1077_29).property ?_
  refine full_cons (chart 1078 seeds70 (by decide) b1078_1 b1078_7 b1078_11 b1078_13 b1078_17 b1078_19 b1078_23 b1078_29).property ?_
  refine full_cons (chart 1079 seeds70 (by decide) b1079_1 b1079_7 b1079_11 b1079_13 b1079_17 b1079_19 b1079_23 b1079_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update26 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1040 0 st) (h : Final (cached c 1040 V26 st)) :
    Valid c 1080 0 h.out :=
  run_chunk hc hd runs26 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs27 : FullSheets 1080 V27 := by
  unfold V27
  refine full_cons (chart 1080 seeds70 (by decide) b1080_1 b1080_7 b1080_11 b1080_13 b1080_17 b1080_19 b1080_23 b1080_29).property ?_
  refine full_cons (chart 1081 seeds70 (by decide) b1081_1 b1081_7 b1081_11 b1081_13 b1081_17 b1081_19 b1081_23 b1081_29).property ?_
  refine full_cons (chart 1082 seeds70 (by decide) b1082_1 b1082_7 b1082_11 b1082_13 b1082_17 b1082_19 b1082_23 b1082_29).property ?_
  refine full_cons (chart 1083 seeds70 (by decide) b1083_1 b1083_7 b1083_11 b1083_13 b1083_17 b1083_19 b1083_23 b1083_29).property ?_
  refine full_cons (chart 1084 seeds70 (by decide) b1084_1 b1084_7 b1084_11 b1084_13 b1084_17 b1084_19 b1084_23 b1084_29).property ?_
  refine full_cons (chart 1085 seeds70 (by decide) b1085_1 b1085_7 b1085_11 b1085_13 b1085_17 b1085_19 b1085_23 b1085_29).property ?_
  refine full_cons (chart 1086 seeds70 (by decide) b1086_1 b1086_7 b1086_11 b1086_13 b1086_17 b1086_19 b1086_23 b1086_29).property ?_
  refine full_cons (chart 1087 seeds70 (by decide) b1087_1 b1087_7 b1087_11 b1087_13 b1087_17 b1087_19 b1087_23 b1087_29).property ?_
  refine full_cons (chart 1088 seeds70 (by decide) b1088_1 b1088_7 b1088_11 b1088_13 b1088_17 b1088_19 b1088_23 b1088_29).property ?_
  refine full_cons (chart 1089 seeds70 (by decide) b1089_1 b1089_7 b1089_11 b1089_13 b1089_17 b1089_19 b1089_23 b1089_29).property ?_
  refine full_cons (chart 1090 seeds70 (by decide) b1090_1 b1090_7 b1090_11 b1090_13 b1090_17 b1090_19 b1090_23 b1090_29).property ?_
  refine full_cons (chart 1091 seeds70 (by decide) b1091_1 b1091_7 b1091_11 b1091_13 b1091_17 b1091_19 b1091_23 b1091_29).property ?_
  refine full_cons (chart 1092 seeds70 (by decide) b1092_1 b1092_7 b1092_11 b1092_13 b1092_17 b1092_19 b1092_23 b1092_29).property ?_
  refine full_cons (chart 1093 seeds70 (by decide) b1093_1 b1093_7 b1093_11 b1093_13 b1093_17 b1093_19 b1093_23 b1093_29).property ?_
  refine full_cons (chart 1094 seeds71 (by decide) b1094_1 b1094_7 b1094_11 b1094_13 b1094_17 b1094_19 b1094_23 b1094_29).property ?_
  refine full_cons (chart 1095 seeds71 (by decide) b1095_1 b1095_7 b1095_11 b1095_13 b1095_17 b1095_19 b1095_23 b1095_29).property ?_
  refine full_cons (chart 1096 seeds71 (by decide) b1096_1 b1096_7 b1096_11 b1096_13 b1096_17 b1096_19 b1096_23 b1096_29).property ?_
  refine full_cons (chart 1097 seeds71 (by decide) b1097_1 b1097_7 b1097_11 b1097_13 b1097_17 b1097_19 b1097_23 b1097_29).property ?_
  refine full_cons (chart 1098 seeds71 (by decide) b1098_1 b1098_7 b1098_11 b1098_13 b1098_17 b1098_19 b1098_23 b1098_29).property ?_
  refine full_cons (chart 1099 seeds71 (by decide) b1099_1 b1099_7 b1099_11 b1099_13 b1099_17 b1099_19 b1099_23 b1099_29).property ?_
  refine full_cons (chart 1100 seeds71 (by decide) b1100_1 b1100_7 b1100_11 b1100_13 b1100_17 b1100_19 b1100_23 b1100_29).property ?_
  refine full_cons (chart 1101 seeds71 (by decide) b1101_1 b1101_7 b1101_11 b1101_13 b1101_17 b1101_19 b1101_23 b1101_29).property ?_
  refine full_cons (chart 1102 seeds71 (by decide) b1102_1 b1102_7 b1102_11 b1102_13 b1102_17 b1102_19 b1102_23 b1102_29).property ?_
  refine full_cons (chart 1103 seeds71 (by decide) b1103_1 b1103_7 b1103_11 b1103_13 b1103_17 b1103_19 b1103_23 b1103_29).property ?_
  refine full_cons (chart 1104 seeds71 (by decide) b1104_1 b1104_7 b1104_11 b1104_13 b1104_17 b1104_19 b1104_23 b1104_29).property ?_
  refine full_cons (chart 1105 seeds71 (by decide) b1105_1 b1105_7 b1105_11 b1105_13 b1105_17 b1105_19 b1105_23 b1105_29).property ?_
  refine full_cons (chart 1106 seeds71 (by decide) b1106_1 b1106_7 b1106_11 b1106_13 b1106_17 b1106_19 b1106_23 b1106_29).property ?_
  refine full_cons (chart 1107 seeds71 (by decide) b1107_1 b1107_7 b1107_11 b1107_13 b1107_17 b1107_19 b1107_23 b1107_29).property ?_
  refine full_cons (chart 1108 seeds71 (by decide) b1108_1 b1108_7 b1108_11 b1108_13 b1108_17 b1108_19 b1108_23 b1108_29).property ?_
  refine full_cons (chart 1109 seeds71 (by decide) b1109_1 b1109_7 b1109_11 b1109_13 b1109_17 b1109_19 b1109_23 b1109_29).property ?_
  refine full_cons (chart 1110 seeds71 (by decide) b1110_1 b1110_7 b1110_11 b1110_13 b1110_17 b1110_19 b1110_23 b1110_29).property ?_
  refine full_cons (chart 1111 seeds71 (by decide) b1111_1 b1111_7 b1111_11 b1111_13 b1111_17 b1111_19 b1111_23 b1111_29).property ?_
  refine full_cons (chart 1112 seeds71 (by decide) b1112_1 b1112_7 b1112_11 b1112_13 b1112_17 b1112_19 b1112_23 b1112_29).property ?_
  refine full_cons (chart 1113 seeds71 (by decide) b1113_1 b1113_7 b1113_11 b1113_13 b1113_17 b1113_19 b1113_23 b1113_29).property ?_
  refine full_cons (chart 1114 seeds71 (by decide) b1114_1 b1114_7 b1114_11 b1114_13 b1114_17 b1114_19 b1114_23 b1114_29).property ?_
  refine full_cons (chart 1115 seeds71 (by decide) b1115_1 b1115_7 b1115_11 b1115_13 b1115_17 b1115_19 b1115_23 b1115_29).property ?_
  refine full_cons (chart 1116 seeds71 (by decide) b1116_1 b1116_7 b1116_11 b1116_13 b1116_17 b1116_19 b1116_23 b1116_29).property ?_
  refine full_cons (chart 1117 seeds71 (by decide) b1117_1 b1117_7 b1117_11 b1117_13 b1117_17 b1117_19 b1117_23 b1117_29).property ?_
  refine full_cons (chart 1118 seeds71 (by decide) b1118_1 b1118_7 b1118_11 b1118_13 b1118_17 b1118_19 b1118_23 b1118_29).property ?_
  refine full_cons (chart 1119 seeds71 (by decide) b1119_1 b1119_7 b1119_11 b1119_13 b1119_17 b1119_19 b1119_23 b1119_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update27 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1080 0 st) (h : Final (cached c 1080 V27 st)) :
    Valid c 1120 0 h.out :=
  run_chunk hc hd runs27 (by decide) hv h

end
end G018Wheel
namespace G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs28 : FullSheets 1120 V28 := by
  unfold V28
  refine full_cons (chart 1120 seeds71 (by decide) b1120_1 b1120_7 b1120_11 b1120_13 b1120_17 b1120_19 b1120_23 b1120_29).property ?_
  refine full_cons (chart 1121 seeds71 (by decide) b1121_1 b1121_7 b1121_11 b1121_13 b1121_17 b1121_19 b1121_23 b1121_29).property ?_
  refine full_cons (chart 1122 seeds71 (by decide) b1122_1 b1122_7 b1122_11 b1122_13 b1122_17 b1122_19 b1122_23 b1122_29).property ?_
  refine full_cons (chart 1123 seeds71 (by decide) b1123_1 b1123_7 b1123_11 b1123_13 b1123_17 b1123_19 b1123_23 b1123_29).property ?_
  refine full_cons (chart 1124 seeds71 (by decide) b1124_1 b1124_7 b1124_11 b1124_13 b1124_17 b1124_19 b1124_23 b1124_29).property ?_
  refine full_cons (chart 1125 seeds71 (by decide) b1125_1 b1125_7 b1125_11 b1125_13 b1125_17 b1125_19 b1125_23 b1125_29).property ?_
  refine full_cons (chart 1126 seeds71 (by decide) b1126_1 b1126_7 b1126_11 b1126_13 b1126_17 b1126_19 b1126_23 b1126_29).property ?_
  refine full_cons (chart 1127 seeds71 (by decide) b1127_1 b1127_7 b1127_11 b1127_13 b1127_17 b1127_19 b1127_23 b1127_29).property ?_
  refine full_cons (chart 1128 seeds71 (by decide) b1128_1 b1128_7 b1128_11 b1128_13 b1128_17 b1128_19 b1128_23 b1128_29).property ?_
  refine full_cons (chart 1129 seeds72 (by decide) b1129_1 b1129_7 b1129_11 b1129_13 b1129_17 b1129_19 b1129_23 b1129_29).property ?_
  refine full_cons (chart 1130 seeds72 (by decide) b1130_1 b1130_7 b1130_11 b1130_13 b1130_17 b1130_19 b1130_23 b1130_29).property ?_
  refine full_cons (chart 1131 seeds72 (by decide) b1131_1 b1131_7 b1131_11 b1131_13 b1131_17 b1131_19 b1131_23 b1131_29).property ?_
  refine full_cons (chart 1132 seeds72 (by decide) b1132_1 b1132_7 b1132_11 b1132_13 b1132_17 b1132_19 b1132_23 b1132_29).property ?_
  refine full_cons (chart 1133 seeds72 (by decide) b1133_1 b1133_7 b1133_11 b1133_13 b1133_17 b1133_19 b1133_23 b1133_29).property ?_
  refine full_cons (chart 1134 seeds72 (by decide) b1134_1 b1134_7 b1134_11 b1134_13 b1134_17 b1134_19 b1134_23 b1134_29).property ?_
  refine full_cons (chart 1135 seeds72 (by decide) b1135_1 b1135_7 b1135_11 b1135_13 b1135_17 b1135_19 b1135_23 b1135_29).property ?_
  refine full_cons (chart 1136 seeds72 (by decide) b1136_1 b1136_7 b1136_11 b1136_13 b1136_17 b1136_19 b1136_23 b1136_29).property ?_
  refine full_cons (chart 1137 seeds72 (by decide) b1137_1 b1137_7 b1137_11 b1137_13 b1137_17 b1137_19 b1137_23 b1137_29).property ?_
  refine full_cons (chart 1138 seeds72 (by decide) b1138_1 b1138_7 b1138_11 b1138_13 b1138_17 b1138_19 b1138_23 b1138_29).property ?_
  refine full_cons (chart 1139 seeds72 (by decide) b1139_1 b1139_7 b1139_11 b1139_13 b1139_17 b1139_19 b1139_23 b1139_29).property ?_
  refine full_cons (chart 1140 seeds72 (by decide) b1140_1 b1140_7 b1140_11 b1140_13 b1140_17 b1140_19 b1140_23 b1140_29).property ?_
  refine full_cons (chart 1141 seeds72 (by decide) b1141_1 b1141_7 b1141_11 b1141_13 b1141_17 b1141_19 b1141_23 b1141_29).property ?_
  refine full_cons (chart 1142 seeds72 (by decide) b1142_1 b1142_7 b1142_11 b1142_13 b1142_17 b1142_19 b1142_23 b1142_29).property ?_
  refine full_cons (chart 1143 seeds72 (by decide) b1143_1 b1143_7 b1143_11 b1143_13 b1143_17 b1143_19 b1143_23 b1143_29).property ?_
  refine full_cons (chart 1144 seeds72 (by decide) b1144_1 b1144_7 b1144_11 b1144_13 b1144_17 b1144_19 b1144_23 b1144_29).property ?_
  refine full_cons (chart 1145 seeds72 (by decide) b1145_1 b1145_7 b1145_11 b1145_13 b1145_17 b1145_19 b1145_23 b1145_29).property ?_
  refine full_cons (chart 1146 seeds72 (by decide) b1146_1 b1146_7 b1146_11 b1146_13 b1146_17 b1146_19 b1146_23 b1146_29).property ?_
  refine full_cons (chart 1147 seeds72 (by decide) b1147_1 b1147_7 b1147_11 b1147_13 b1147_17 b1147_19 b1147_23 b1147_29).property ?_
  refine full_cons (chart 1148 seeds72 (by decide) b1148_1 b1148_7 b1148_11 b1148_13 b1148_17 b1148_19 b1148_23 b1148_29).property ?_
  refine full_cons (chart 1149 seeds72 (by decide) b1149_1 b1149_7 b1149_11 b1149_13 b1149_17 b1149_19 b1149_23 b1149_29).property ?_
  refine full_cons (chart 1150 seeds72 (by decide) b1150_1 b1150_7 b1150_11 b1150_13 b1150_17 b1150_19 b1150_23 b1150_29).property ?_
  refine full_cons (chart 1151 seeds72 (by decide) b1151_1 b1151_7 b1151_11 b1151_13 b1151_17 b1151_19 b1151_23 b1151_29).property ?_
  refine full_cons (chart 1152 seeds72 (by decide) b1152_1 b1152_7 b1152_11 b1152_13 b1152_17 b1152_19 b1152_23 b1152_29).property ?_
  refine full_cons (chart 1153 seeds72 (by decide) b1153_1 b1153_7 b1153_11 b1153_13 b1153_17 b1153_19 b1153_23 b1153_29).property ?_
  refine full_cons (chart 1154 seeds72 (by decide) b1154_1 b1154_7 b1154_11 b1154_13 b1154_17 b1154_19 b1154_23 b1154_29).property ?_
  refine full_cons (chart 1155 seeds72 (by decide) b1155_1 b1155_7 b1155_11 b1155_13 b1155_17 b1155_19 b1155_23 b1155_29).property ?_
  refine full_cons (chart 1156 seeds72 (by decide) b1156_1 b1156_7 b1156_11 b1156_13 b1156_17 b1156_19 b1156_23 b1156_29).property ?_
  refine full_cons (chart 1157 seeds72 (by decide) b1157_1 b1157_7 b1157_11 b1157_13 b1157_17 b1157_19 b1157_23 b1157_29).property ?_
  refine full_cons (chart 1158 seeds72 (by decide) b1158_1 b1158_7 b1158_11 b1158_13 b1158_17 b1158_19 b1158_23 b1158_29).property ?_
  refine full_cons (chart 1159 seeds72 (by decide) b1159_1 b1159_7 b1159_11 b1159_13 b1159_17 b1159_19 b1159_23 b1159_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update28 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1120 0 st) (h : Final (cached c 1120 V28 st)) :
    Valid c 1160 0 h.out :=
  run_chunk hc hd runs28 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs29 : FullSheets 1160 V29 := by
  unfold V29
  refine full_cons (chart 1160 seeds72 (by decide) b1160_1 b1160_7 b1160_11 b1160_13 b1160_17 b1160_19 b1160_23 b1160_29).property ?_
  refine full_cons (chart 1161 seeds72 (by decide) b1161_1 b1161_7 b1161_11 b1161_13 b1161_17 b1161_19 b1161_23 b1161_29).property ?_
  refine full_cons (chart 1162 seeds73 (by decide) b1162_1 b1162_7 b1162_11 b1162_13 b1162_17 b1162_19 b1162_23 b1162_29).property ?_
  refine full_cons (chart 1163 seeds73 (by decide) b1163_1 b1163_7 b1163_11 b1163_13 b1163_17 b1163_19 b1163_23 b1163_29).property ?_
  refine full_cons (chart 1164 seeds73 (by decide) b1164_1 b1164_7 b1164_11 b1164_13 b1164_17 b1164_19 b1164_23 b1164_29).property ?_
  refine full_cons (chart 1165 seeds73 (by decide) b1165_1 b1165_7 b1165_11 b1165_13 b1165_17 b1165_19 b1165_23 b1165_29).property ?_
  refine full_cons (chart 1166 seeds73 (by decide) b1166_1 b1166_7 b1166_11 b1166_13 b1166_17 b1166_19 b1166_23 b1166_29).property ?_
  refine full_cons (chart 1167 seeds73 (by decide) b1167_1 b1167_7 b1167_11 b1167_13 b1167_17 b1167_19 b1167_23 b1167_29).property ?_
  refine full_cons (chart 1168 seeds73 (by decide) b1168_1 b1168_7 b1168_11 b1168_13 b1168_17 b1168_19 b1168_23 b1168_29).property ?_
  refine full_cons (chart 1169 seeds73 (by decide) b1169_1 b1169_7 b1169_11 b1169_13 b1169_17 b1169_19 b1169_23 b1169_29).property ?_
  refine full_cons (chart 1170 seeds73 (by decide) b1170_1 b1170_7 b1170_11 b1170_13 b1170_17 b1170_19 b1170_23 b1170_29).property ?_
  refine full_cons (chart 1171 seeds73 (by decide) b1171_1 b1171_7 b1171_11 b1171_13 b1171_17 b1171_19 b1171_23 b1171_29).property ?_
  refine full_cons (chart 1172 seeds73 (by decide) b1172_1 b1172_7 b1172_11 b1172_13 b1172_17 b1172_19 b1172_23 b1172_29).property ?_
  refine full_cons (chart 1173 seeds73 (by decide) b1173_1 b1173_7 b1173_11 b1173_13 b1173_17 b1173_19 b1173_23 b1173_29).property ?_
  refine full_cons (chart 1174 seeds73 (by decide) b1174_1 b1174_7 b1174_11 b1174_13 b1174_17 b1174_19 b1174_23 b1174_29).property ?_
  refine full_cons (chart 1175 seeds73 (by decide) b1175_1 b1175_7 b1175_11 b1175_13 b1175_17 b1175_19 b1175_23 b1175_29).property ?_
  refine full_cons (chart 1176 seeds73 (by decide) b1176_1 b1176_7 b1176_11 b1176_13 b1176_17 b1176_19 b1176_23 b1176_29).property ?_
  refine full_cons (chart 1177 seeds73 (by decide) b1177_1 b1177_7 b1177_11 b1177_13 b1177_17 b1177_19 b1177_23 b1177_29).property ?_
  refine full_cons (chart 1178 seeds73 (by decide) b1178_1 b1178_7 b1178_11 b1178_13 b1178_17 b1178_19 b1178_23 b1178_29).property ?_
  refine full_cons (chart 1179 seeds73 (by decide) b1179_1 b1179_7 b1179_11 b1179_13 b1179_17 b1179_19 b1179_23 b1179_29).property ?_
  refine full_cons (chart 1180 seeds73 (by decide) b1180_1 b1180_7 b1180_11 b1180_13 b1180_17 b1180_19 b1180_23 b1180_29).property ?_
  refine full_cons (chart 1181 seeds73 (by decide) b1181_1 b1181_7 b1181_11 b1181_13 b1181_17 b1181_19 b1181_23 b1181_29).property ?_
  refine full_cons (chart 1182 seeds73 (by decide) b1182_1 b1182_7 b1182_11 b1182_13 b1182_17 b1182_19 b1182_23 b1182_29).property ?_
  refine full_cons (chart 1183 seeds73 (by decide) b1183_1 b1183_7 b1183_11 b1183_13 b1183_17 b1183_19 b1183_23 b1183_29).property ?_
  refine full_cons (chart 1184 seeds73 (by decide) b1184_1 b1184_7 b1184_11 b1184_13 b1184_17 b1184_19 b1184_23 b1184_29).property ?_
  refine full_cons (chart 1185 seeds73 (by decide) b1185_1 b1185_7 b1185_11 b1185_13 b1185_17 b1185_19 b1185_23 b1185_29).property ?_
  refine full_cons (chart 1186 seeds73 (by decide) b1186_1 b1186_7 b1186_11 b1186_13 b1186_17 b1186_19 b1186_23 b1186_29).property ?_
  refine full_cons (chart 1187 seeds73 (by decide) b1187_1 b1187_7 b1187_11 b1187_13 b1187_17 b1187_19 b1187_23 b1187_29).property ?_
  refine full_cons (chart 1188 seeds73 (by decide) b1188_1 b1188_7 b1188_11 b1188_13 b1188_17 b1188_19 b1188_23 b1188_29).property ?_
  refine full_cons (chart 1189 seeds73 (by decide) b1189_1 b1189_7 b1189_11 b1189_13 b1189_17 b1189_19 b1189_23 b1189_29).property ?_
  refine full_cons (chart 1190 seeds73 (by decide) b1190_1 b1190_7 b1190_11 b1190_13 b1190_17 b1190_19 b1190_23 b1190_29).property ?_
  refine full_cons (chart 1191 seeds73 (by decide) b1191_1 b1191_7 b1191_11 b1191_13 b1191_17 b1191_19 b1191_23 b1191_29).property ?_
  refine full_cons (chart 1192 seeds73 (by decide) b1192_1 b1192_7 b1192_11 b1192_13 b1192_17 b1192_19 b1192_23 b1192_29).property ?_
  refine full_cons (chart 1193 seeds73 (by decide) b1193_1 b1193_7 b1193_11 b1193_13 b1193_17 b1193_19 b1193_23 b1193_29).property ?_
  refine full_cons (chart 1194 seeds73 (by decide) b1194_1 b1194_7 b1194_11 b1194_13 b1194_17 b1194_19 b1194_23 b1194_29).property ?_
  refine full_cons (chart 1195 seeds73 (by decide) b1195_1 b1195_7 b1195_11 b1195_13 b1195_17 b1195_19 b1195_23 b1195_29).property ?_
  refine full_cons (chart 1196 seeds73 (by decide) b1196_1 b1196_7 b1196_11 b1196_13 b1196_17 b1196_19 b1196_23 b1196_29).property ?_
  refine full_cons (chart 1197 seeds73 (by decide) b1197_1 b1197_7 b1197_11 b1197_13 b1197_17 b1197_19 b1197_23 b1197_29).property ?_
  refine full_cons (chart 1198 seeds73 (by decide) b1198_1 b1198_7 b1198_11 b1198_13 b1198_17 b1198_19 b1198_23 b1198_29).property ?_
  refine full_cons (chart 1199 seeds73 (by decide) b1199_1 b1199_7 b1199_11 b1199_13 b1199_17 b1199_19 b1199_23 b1199_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update29 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1160 0 st) (h : Final (cached c 1160 V29 st)) :
    Valid c 1200 0 h.out :=
  run_chunk hc hd runs29 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs30 : FullSheets 1200 V30 := by
  unfold V30
  refine full_cons (chart 1200 seeds74 (by decide) b1200_1 b1200_7 b1200_11 b1200_13 b1200_17 b1200_19 b1200_23 b1200_29).property ?_
  refine full_cons (chart 1201 seeds74 (by decide) b1201_1 b1201_7 b1201_11 b1201_13 b1201_17 b1201_19 b1201_23 b1201_29).property ?_
  refine full_cons (chart 1202 seeds74 (by decide) b1202_1 b1202_7 b1202_11 b1202_13 b1202_17 b1202_19 b1202_23 b1202_29).property ?_
  refine full_cons (chart 1203 seeds74 (by decide) b1203_1 b1203_7 b1203_11 b1203_13 b1203_17 b1203_19 b1203_23 b1203_29).property ?_
  refine full_cons (chart 1204 seeds74 (by decide) b1204_1 b1204_7 b1204_11 b1204_13 b1204_17 b1204_19 b1204_23 b1204_29).property ?_
  refine full_cons (chart 1205 seeds74 (by decide) b1205_1 b1205_7 b1205_11 b1205_13 b1205_17 b1205_19 b1205_23 b1205_29).property ?_
  refine full_cons (chart 1206 seeds74 (by decide) b1206_1 b1206_7 b1206_11 b1206_13 b1206_17 b1206_19 b1206_23 b1206_29).property ?_
  refine full_cons (chart 1207 seeds74 (by decide) b1207_1 b1207_7 b1207_11 b1207_13 b1207_17 b1207_19 b1207_23 b1207_29).property ?_
  refine full_cons (chart 1208 seeds74 (by decide) b1208_1 b1208_7 b1208_11 b1208_13 b1208_17 b1208_19 b1208_23 b1208_29).property ?_
  refine full_cons (chart 1209 seeds74 (by decide) b1209_1 b1209_7 b1209_11 b1209_13 b1209_17 b1209_19 b1209_23 b1209_29).property ?_
  refine full_cons (chart 1210 seeds74 (by decide) b1210_1 b1210_7 b1210_11 b1210_13 b1210_17 b1210_19 b1210_23 b1210_29).property ?_
  refine full_cons (chart 1211 seeds74 (by decide) b1211_1 b1211_7 b1211_11 b1211_13 b1211_17 b1211_19 b1211_23 b1211_29).property ?_
  refine full_cons (chart 1212 seeds74 (by decide) b1212_1 b1212_7 b1212_11 b1212_13 b1212_17 b1212_19 b1212_23 b1212_29).property ?_
  refine full_cons (chart 1213 seeds74 (by decide) b1213_1 b1213_7 b1213_11 b1213_13 b1213_17 b1213_19 b1213_23 b1213_29).property ?_
  refine full_cons (chart 1214 seeds74 (by decide) b1214_1 b1214_7 b1214_11 b1214_13 b1214_17 b1214_19 b1214_23 b1214_29).property ?_
  refine full_cons (chart 1215 seeds74 (by decide) b1215_1 b1215_7 b1215_11 b1215_13 b1215_17 b1215_19 b1215_23 b1215_29).property ?_
  refine full_cons (chart 1216 seeds74 (by decide) b1216_1 b1216_7 b1216_11 b1216_13 b1216_17 b1216_19 b1216_23 b1216_29).property ?_
  refine full_cons (chart 1217 seeds74 (by decide) b1217_1 b1217_7 b1217_11 b1217_13 b1217_17 b1217_19 b1217_23 b1217_29).property ?_
  refine full_cons (chart 1218 seeds74 (by decide) b1218_1 b1218_7 b1218_11 b1218_13 b1218_17 b1218_19 b1218_23 b1218_29).property ?_
  refine full_cons (chart 1219 seeds74 (by decide) b1219_1 b1219_7 b1219_11 b1219_13 b1219_17 b1219_19 b1219_23 b1219_29).property ?_
  refine full_cons (chart 1220 seeds74 (by decide) b1220_1 b1220_7 b1220_11 b1220_13 b1220_17 b1220_19 b1220_23 b1220_29).property ?_
  refine full_cons (chart 1221 seeds74 (by decide) b1221_1 b1221_7 b1221_11 b1221_13 b1221_17 b1221_19 b1221_23 b1221_29).property ?_
  refine full_cons (chart 1222 seeds74 (by decide) b1222_1 b1222_7 b1222_11 b1222_13 b1222_17 b1222_19 b1222_23 b1222_29).property ?_
  refine full_cons (chart 1223 seeds74 (by decide) b1223_1 b1223_7 b1223_11 b1223_13 b1223_17 b1223_19 b1223_23 b1223_29).property ?_
  refine full_cons (chart 1224 seeds74 (by decide) b1224_1 b1224_7 b1224_11 b1224_13 b1224_17 b1224_19 b1224_23 b1224_29).property ?_
  refine full_cons (chart 1225 seeds74 (by decide) b1225_1 b1225_7 b1225_11 b1225_13 b1225_17 b1225_19 b1225_23 b1225_29).property ?_
  refine full_cons (chart 1226 seeds74 (by decide) b1226_1 b1226_7 b1226_11 b1226_13 b1226_17 b1226_19 b1226_23 b1226_29).property ?_
  refine full_cons (chart 1227 seeds74 (by decide) b1227_1 b1227_7 b1227_11 b1227_13 b1227_17 b1227_19 b1227_23 b1227_29).property ?_
  refine full_cons (chart 1228 seeds74 (by decide) b1228_1 b1228_7 b1228_11 b1228_13 b1228_17 b1228_19 b1228_23 b1228_29).property ?_
  refine full_cons (chart 1229 seeds74 (by decide) b1229_1 b1229_7 b1229_11 b1229_13 b1229_17 b1229_19 b1229_23 b1229_29).property ?_
  refine full_cons (chart 1230 seeds74 (by decide) b1230_1 b1230_7 b1230_11 b1230_13 b1230_17 b1230_19 b1230_23 b1230_29).property ?_
  refine full_cons (chart 1231 seeds74 (by decide) b1231_1 b1231_7 b1231_11 b1231_13 b1231_17 b1231_19 b1231_23 b1231_29).property ?_
  refine full_cons (chart 1232 seeds74 (by decide) b1232_1 b1232_7 b1232_11 b1232_13 b1232_17 b1232_19 b1232_23 b1232_29).property ?_
  refine full_cons (chart 1233 seeds74 (by decide) b1233_1 b1233_7 b1233_11 b1233_13 b1233_17 b1233_19 b1233_23 b1233_29).property ?_
  refine full_cons (chart 1234 seeds74 (by decide) b1234_1 b1234_7 b1234_11 b1234_13 b1234_17 b1234_19 b1234_23 b1234_29).property ?_
  refine full_cons (chart 1235 seeds74 (by decide) b1235_1 b1235_7 b1235_11 b1235_13 b1235_17 b1235_19 b1235_23 b1235_29).property ?_
  refine full_cons (chart 1236 seeds74 (by decide) b1236_1 b1236_7 b1236_11 b1236_13 b1236_17 b1236_19 b1236_23 b1236_29).property ?_
  refine full_cons (chart 1237 seeds74 (by decide) b1237_1 b1237_7 b1237_11 b1237_13 b1237_17 b1237_19 b1237_23 b1237_29).property ?_
  refine full_cons (chart 1238 seeds74 (by decide) b1238_1 b1238_7 b1238_11 b1238_13 b1238_17 b1238_19 b1238_23 b1238_29).property ?_
  refine full_cons (chart 1239 seeds75 (by decide) b1239_1 b1239_7 b1239_11 b1239_13 b1239_17 b1239_19 b1239_23 b1239_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update30 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1200 0 st) (h : Final (cached c 1200 V30 st)) :
    Valid c 1240 0 h.out :=
  run_chunk hc hd runs30 (by decide) hv h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem runs31 : FullSheets 1240 V31 := by
  unfold V31
  refine full_cons (chart 1240 seeds75 (by decide) b1240_1 b1240_7 b1240_11 b1240_13 b1240_17 b1240_19 b1240_23 b1240_29).property ?_
  refine full_cons (chart 1241 seeds75 (by decide) b1241_1 b1241_7 b1241_11 b1241_13 b1241_17 b1241_19 b1241_23 b1241_29).property ?_
  refine full_cons (chart 1242 seeds75 (by decide) b1242_1 b1242_7 b1242_11 b1242_13 b1242_17 b1242_19 b1242_23 b1242_29).property ?_
  refine full_cons (chart 1243 seeds75 (by decide) b1243_1 b1243_7 b1243_11 b1243_13 b1243_17 b1243_19 b1243_23 b1243_29).property ?_
  refine full_cons (chart 1244 seeds75 (by decide) b1244_1 b1244_7 b1244_11 b1244_13 b1244_17 b1244_19 b1244_23 b1244_29).property ?_
  refine full_cons (chart 1245 seeds75 (by decide) b1245_1 b1245_7 b1245_11 b1245_13 b1245_17 b1245_19 b1245_23 b1245_29).property ?_
  refine full_cons (chart 1246 seeds75 (by decide) b1246_1 b1246_7 b1246_11 b1246_13 b1246_17 b1246_19 b1246_23 b1246_29).property ?_
  refine full_cons (chart 1247 seeds75 (by decide) b1247_1 b1247_7 b1247_11 b1247_13 b1247_17 b1247_19 b1247_23 b1247_29).property ?_
  refine full_cons (chart 1248 seeds75 (by decide) b1248_1 b1248_7 b1248_11 b1248_13 b1248_17 b1248_19 b1248_23 b1248_29).property ?_
  refine full_cons (chart 1249 seeds75 (by decide) b1249_1 b1249_7 b1249_11 b1249_13 b1249_17 b1249_19 b1249_23 b1249_29).property ?_
  refine full_cons (chart 1250 seeds75 (by decide) b1250_1 b1250_7 b1250_11 b1250_13 b1250_17 b1250_19 b1250_23 b1250_29).property ?_
  refine full_cons (chart 1251 seeds75 (by decide) b1251_1 b1251_7 b1251_11 b1251_13 b1251_17 b1251_19 b1251_23 b1251_29).property ?_
  refine full_cons (chart 1252 seeds75 (by decide) b1252_1 b1252_7 b1252_11 b1252_13 b1252_17 b1252_19 b1252_23 b1252_29).property ?_
  refine full_cons (chart 1253 seeds75 (by decide) b1253_1 b1253_7 b1253_11 b1253_13 b1253_17 b1253_19 b1253_23 b1253_29).property ?_
  refine full_cons (chart 1254 seeds75 (by decide) b1254_1 b1254_7 b1254_11 b1254_13 b1254_17 b1254_19 b1254_23 b1254_29).property ?_
  refine full_cons (chart 1255 seeds75 (by decide) b1255_1 b1255_7 b1255_11 b1255_13 b1255_17 b1255_19 b1255_23 b1255_29).property ?_
  refine full_cons (chart 1256 seeds75 (by decide) b1256_1 b1256_7 b1256_11 b1256_13 b1256_17 b1256_19 b1256_23 b1256_29).property ?_
  refine full_cons (chart 1257 seeds75 (by decide) b1257_1 b1257_7 b1257_11 b1257_13 b1257_17 b1257_19 b1257_23 b1257_29).property ?_
  refine full_cons (chart 1258 seeds75 (by decide) b1258_1 b1258_7 b1258_11 b1258_13 b1258_17 b1258_19 b1258_23 b1258_29).property ?_
  refine full_cons (chart 1259 seeds75 (by decide) b1259_1 b1259_7 b1259_11 b1259_13 b1259_17 b1259_19 b1259_23 b1259_29).property ?_
  refine full_cons (chart 1260 seeds75 (by decide) b1260_1 b1260_7 b1260_11 b1260_13 b1260_17 b1260_19 b1260_23 b1260_29).property ?_
  refine full_cons (chart 1261 seeds75 (by decide) b1261_1 b1261_7 b1261_11 b1261_13 b1261_17 b1261_19 b1261_23 b1261_29).property ?_
  refine full_cons (chart 1262 seeds75 (by decide) b1262_1 b1262_7 b1262_11 b1262_13 b1262_17 b1262_19 b1262_23 b1262_29).property ?_
  refine full_cons (chart 1263 seeds75 (by decide) b1263_1 b1263_7 b1263_11 b1263_13 b1263_17 b1263_19 b1263_23 b1263_29).property ?_
  refine full_cons (chart 1264 seeds75 (by decide) b1264_1 b1264_7 b1264_11 b1264_13 b1264_17 b1264_19 b1264_23 b1264_29).property ?_
  refine full_cons (chart 1265 seeds75 (by decide) b1265_1 b1265_7 b1265_11 b1265_13 b1265_17 b1265_19 b1265_23 b1265_29).property ?_
  refine full_cons (chart 1266 seeds75 (by decide) b1266_1 b1266_7 b1266_11 b1266_13 b1266_17 b1266_19 b1266_23 b1266_29).property ?_
  refine full_cons (chart 1267 seeds75 (by decide) b1267_1 b1267_7 b1267_11 b1267_13 b1267_17 b1267_19 b1267_23 b1267_29).property ?_
  refine full_cons (chart 1268 seeds75 (by decide) b1268_1 b1268_7 b1268_11 b1268_13 b1268_17 b1268_19 b1268_23 b1268_29).property ?_
  refine full_cons (chart 1269 seeds75 (by decide) b1269_1 b1269_7 b1269_11 b1269_13 b1269_17 b1269_19 b1269_23 b1269_29).property ?_
  refine full_cons (chart 1270 seeds75 (by decide) b1270_1 b1270_7 b1270_11 b1270_13 b1270_17 b1270_19 b1270_23 b1270_29).property ?_
  refine full_cons (chart 1271 seeds75 (by decide) b1271_1 b1271_7 b1271_11 b1271_13 b1271_17 b1271_19 b1271_23 b1271_29).property ?_
  trivial

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem update31 {c : Cfg} (hc : Sound c) (hd : Correction c) {st : State}
    (hv : Valid c 1240 0 st) (h : Final (cached c 1240 V31 st)) :
    Valid c 1272 0 h.out :=
  run_chunk hc hd runs31 (by decide) hv h

end
end G018Wheel
