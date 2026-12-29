import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1094p0 : slice 1094 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1094p3 : slice 1094 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1094p6 : slice 1094 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1094p9 : slice 1094 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1094 : exam 1094 = true :=
  useSlice 1094 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1094 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1094 14 [16,46,87] [254,255,256] [257,258,259]
    q1094p0 q1094p3) (mergeSlice 1094 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1094p6 q1094p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1095p0 : slice 1095 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1095p3 : slice 1095 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1095p6 : slice 1095 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1095p9 : slice 1095 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1095 : exam 1095 = true :=
  useSlice 1095 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1095 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1095 14 [16,46,87] [254,255,256] [257,258,259]
    q1095p0 q1095p3) (mergeSlice 1095 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1095p6 q1095p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1096p0 : slice 1096 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1096p3 : slice 1096 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1096p6 : slice 1096 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1096p9 : slice 1096 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1096 : exam 1096 = true :=
  useSlice 1096 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1096 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1096 14 [16,46,87] [254,255,256] [257,258,259]
    q1096p0 q1096p3) (mergeSlice 1096 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1096p6 q1096p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1097p0 : slice 1097 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1097p3 : slice 1097 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1097p6 : slice 1097 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1097p9 : slice 1097 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1097 : exam 1097 = true :=
  useSlice 1097 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1097 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1097 14 [16,46,87] [254,255,256] [257,258,259]
    q1097p0 q1097p3) (mergeSlice 1097 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1097p6 q1097p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1098p0 : slice 1098 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1098p3 : slice 1098 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1098p6 : slice 1098 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1098p9 : slice 1098 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1098 : exam 1098 = true :=
  useSlice 1098 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1098 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1098 14 [16,46,87] [254,255,256] [257,258,259]
    q1098p0 q1098p3) (mergeSlice 1098 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1098p6 q1098p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1099p0 : slice 1099 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1099p3 : slice 1099 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1099p6 : slice 1099 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1099p9 : slice 1099 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1099 : exam 1099 = true :=
  useSlice 1099 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1099 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1099 14 [16,46,87] [254,255,256] [257,258,259]
    q1099p0 q1099p3) (mergeSlice 1099 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1099p6 q1099p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1100p0 : slice 1100 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1100p3 : slice 1100 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1100p6 : slice 1100 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1100p9 : slice 1100 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1100 : exam 1100 = true :=
  useSlice 1100 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1100 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1100 14 [16,46,87] [254,255,256] [257,258,259]
    q1100p0 q1100p3) (mergeSlice 1100 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1100p6 q1100p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1101 : exam 1101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1102 : exam 1102 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1103 : exam 1103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1104 : exam 1104 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1105 : exam 1105 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1106 : exam 1106 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1107 : exam 1107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1108 : exam 1108 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1109 : exam 1109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1110 : exam 1110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1111 : exam 1111 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1112 : exam 1112 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1113 : exam 1113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1114 : exam 1114 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1115 : exam 1115 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1116 : exam 1116 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1117 : exam 1117 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1118 : exam 1118 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1119 : exam 1119 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1120 : exam 1120 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1121 : exam 1121 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1122 : exam 1122 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1123 : exam 1123 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1124 : exam 1124 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1125 : exam 1125 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1126 : exam 1126 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1127 : exam 1127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1128 : exam 1128 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1129 : exam 1129 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1130 : exam 1130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1131 : exam 1131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1132 : exam 1132 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1133p0 : slice 1133 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1133p4 : slice 1133 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1133p9 : slice 1133 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1133p14 : slice 1133 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1133 : exam 1133 = true :=
  useSlice 1133 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1133 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1133 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1133p0 q1133p4) (mergeSlice 1133 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1133p9 q1133p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1134p0 : slice 1134 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1134p4 : slice 1134 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1134p9 : slice 1134 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1134p14 : slice 1134 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1134 : exam 1134 = true :=
  useSlice 1134 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1134 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1134 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1134p0 q1134p4) (mergeSlice 1134 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1134p9 q1134p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1135p0 : slice 1135 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1135p4 : slice 1135 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1135p9 : slice 1135 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1135p14 : slice 1135 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1135 : exam 1135 = true :=
  useSlice 1135 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1135 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1135 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1135p0 q1135p4) (mergeSlice 1135 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1135p9 q1135p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1136p0 : slice 1136 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1136p4 : slice 1136 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1136p9 : slice 1136 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1136p14 : slice 1136 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1136 : exam 1136 = true :=
  useSlice 1136 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1136 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1136 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1136p0 q1136p4) (mergeSlice 1136 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1136p9 q1136p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1137p0 : slice 1137 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1137p4 : slice 1137 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1137p9 : slice 1137 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1137p14 : slice 1137 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1137 : exam 1137 = true :=
  useSlice 1137 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1137 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1137 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1137p0 q1137p4) (mergeSlice 1137 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1137p9 q1137p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1138p0 : slice 1138 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1138p4 : slice 1138 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1138p9 : slice 1138 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1138p14 : slice 1138 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1138 : exam 1138 = true :=
  useSlice 1138 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1138 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1138 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1138p0 q1138p4) (mergeSlice 1138 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1138p9 q1138p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1139p0 : slice 1139 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1139p4 : slice 1139 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1139p9 : slice 1139 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1139p14 : slice 1139 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1139 : exam 1139 = true :=
  useSlice 1139 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1139 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1139 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1139p0 q1139p4) (mergeSlice 1139 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1139p9 q1139p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1140p0 : slice 1140 [2,18,23,79] [38,39,40,41] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1140p4 : slice 1140 [2,18,23,79] [42,43,44,45,46] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1140p9 : slice 1140 [2,18,23,79] [47,48,49,50,51] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1140p14 : slice 1140 [2,18,23,79] [52,53,54,55,56] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1140 : exam 1140 = true :=
  useSlice 1140 2 [18,23,79] (by decide +kernel)
    (mergeSlice 1140 2 [18,23,79] [38,39,40,41,42,43,44,45,46] [47,48,49,50,51,52,53,54,55,56]
    (mergeSlice 1140 2 [18,23,79] [38,39,40,41] [42,43,44,45,46]
    q1140p0 q1140p4) (mergeSlice 1140 2 [18,23,79] [47,48,49,50,51] [52,53,54,55,56]
    q1140p9 q1140p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1141 : exam 1141 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1142 : exam 1142 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1143 : exam 1143 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1144 : exam 1144 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1145 : exam 1145 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1146 : exam 1146 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices1094 : Window Fits 1094 1147 :=
  (spanWindow Fits 1094 1120 1147
  (spanWindow Fits 1094 1107 1120
  (spanWindow Fits 1094 1100 1107
  (spanWindow Fits 1094 1097 1100
  (spanWindow Fits 1094 1095 1097
  (single Fits 1094 q1094) (spanWindow Fits 1095 1096 1097
  (single Fits 1095 q1095) (single Fits 1096 q1096))) (spanWindow Fits 1097 1098 1100
  (single Fits 1097 q1097) (spanWindow Fits 1098 1099 1100
  (single Fits 1098 q1098) (single Fits 1099 q1099)))) (spanWindow Fits 1100 1103 1107
  (spanWindow Fits 1100 1101 1103
  (single Fits 1100 q1100) (spanWindow Fits 1101 1102 1103
  (single Fits 1101 q1101) (single Fits 1102 q1102))) (spanWindow Fits 1103 1105 1107
  (spanWindow Fits 1103 1104 1105
  (single Fits 1103 q1103) (single Fits 1104 q1104)) (spanWindow Fits 1105 1106 1107
  (single Fits 1105 q1105) (single Fits 1106 q1106))))) (spanWindow Fits 1107 1113 1120
  (spanWindow Fits 1107 1110 1113
  (spanWindow Fits 1107 1108 1110
  (single Fits 1107 q1107) (spanWindow Fits 1108 1109 1110
  (single Fits 1108 q1108) (single Fits 1109 q1109))) (spanWindow Fits 1110 1111 1113
  (single Fits 1110 q1110) (spanWindow Fits 1111 1112 1113
  (single Fits 1111 q1111) (single Fits 1112 q1112)))) (spanWindow Fits 1113 1116 1120
  (spanWindow Fits 1113 1114 1116
  (single Fits 1113 q1113) (spanWindow Fits 1114 1115 1116
  (single Fits 1114 q1114) (single Fits 1115 q1115))) (spanWindow Fits 1116 1118 1120
  (spanWindow Fits 1116 1117 1118
  (single Fits 1116 q1116) (single Fits 1117 q1117)) (spanWindow Fits 1118 1119 1120
  (single Fits 1118 q1118) (single Fits 1119 q1119)))))) (spanWindow Fits 1120 1133 1147
  (spanWindow Fits 1120 1126 1133
  (spanWindow Fits 1120 1123 1126
  (spanWindow Fits 1120 1121 1123
  (single Fits 1120 q1120) (spanWindow Fits 1121 1122 1123
  (single Fits 1121 q1121) (single Fits 1122 q1122))) (spanWindow Fits 1123 1124 1126
  (single Fits 1123 q1123) (spanWindow Fits 1124 1125 1126
  (single Fits 1124 q1124) (single Fits 1125 q1125)))) (spanWindow Fits 1126 1129 1133
  (spanWindow Fits 1126 1127 1129
  (single Fits 1126 q1126) (spanWindow Fits 1127 1128 1129
  (single Fits 1127 q1127) (single Fits 1128 q1128))) (spanWindow Fits 1129 1131 1133
  (spanWindow Fits 1129 1130 1131
  (single Fits 1129 q1129) (single Fits 1130 q1130)) (spanWindow Fits 1131 1132 1133
  (single Fits 1131 q1131) (single Fits 1132 q1132))))) (spanWindow Fits 1133 1140 1147
  (spanWindow Fits 1133 1136 1140
  (spanWindow Fits 1133 1134 1136
  (single Fits 1133 q1133) (spanWindow Fits 1134 1135 1136
  (single Fits 1134 q1134) (single Fits 1135 q1135))) (spanWindow Fits 1136 1138 1140
  (spanWindow Fits 1136 1137 1138
  (single Fits 1136 q1136) (single Fits 1137 q1137)) (spanWindow Fits 1138 1139 1140
  (single Fits 1138 q1138) (single Fits 1139 q1139)))) (spanWindow Fits 1140 1143 1147
  (spanWindow Fits 1140 1141 1143
  (single Fits 1140 q1140) (spanWindow Fits 1141 1142 1143
  (single Fits 1141 q1141) (single Fits 1142 q1142))) (spanWindow Fits 1143 1145 1147
  (spanWindow Fits 1143 1144 1145
  (single Fits 1143 q1143) (single Fits 1144 q1144)) (spanWindow Fits 1145 1146 1147
  (single Fits 1145 q1145) (single Fits 1146 q1146)))))))
end Crossing
end
