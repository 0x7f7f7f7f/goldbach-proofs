import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1039p0 : slice 1039 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1039p4 : slice 1039 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1039p9 : slice 1039 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1039p14 : slice 1039 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1039 : exam 1039 = true :=
  useSlice 1039 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1039 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1039 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1039p0 q1039p4) (mergeSlice 1039 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1039p9 q1039p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1040p0 : slice 1040 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1040p4 : slice 1040 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1040p9 : slice 1040 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1040p14 : slice 1040 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1040 : exam 1040 = true :=
  useSlice 1040 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1040 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1040 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1040p0 q1040p4) (mergeSlice 1040 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1040p9 q1040p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1041p0 : slice 1041 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1041p4 : slice 1041 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1041p9 : slice 1041 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1041p14 : slice 1041 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1041 : exam 1041 = true :=
  useSlice 1041 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1041 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1041 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1041p0 q1041p4) (mergeSlice 1041 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1041p9 q1041p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1042p0 : slice 1042 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1042p4 : slice 1042 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1042p9 : slice 1042 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1042p14 : slice 1042 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1042 : exam 1042 = true :=
  useSlice 1042 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1042 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1042 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1042p0 q1042p4) (mergeSlice 1042 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1042p9 q1042p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1043p0 : slice 1043 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1043p4 : slice 1043 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1043p9 : slice 1043 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1043p14 : slice 1043 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1043 : exam 1043 = true :=
  useSlice 1043 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1043 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1043 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1043p0 q1043p4) (mergeSlice 1043 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1043p9 q1043p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1044p0 : slice 1044 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1044p4 : slice 1044 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1044p9 : slice 1044 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1044p14 : slice 1044 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1044 : exam 1044 = true :=
  useSlice 1044 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1044 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1044 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1044p0 q1044p4) (mergeSlice 1044 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1044p9 q1044p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1045p0 : slice 1045 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1045p4 : slice 1045 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1045p9 : slice 1045 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1045p14 : slice 1045 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1045 : exam 1045 = true :=
  useSlice 1045 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1045 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1045 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1045p0 q1045p4) (mergeSlice 1045 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1045p9 q1045p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1046p0 : slice 1046 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1046p4 : slice 1046 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1046p9 : slice 1046 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1046p14 : slice 1046 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1046 : exam 1046 = true :=
  useSlice 1046 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1046 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1046 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1046p0 q1046p4) (mergeSlice 1046 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1046p9 q1046p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1047p0 : slice 1047 [35,37,39,88] [611,612,613,614] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1047p4 : slice 1047 [35,37,39,88] [615,616,617,618,619] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1047p9 : slice 1047 [35,37,39,88] [620,621,622,623,624] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1047p14 : slice 1047 [35,37,39,88] [625,626,627,628,629] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1047 : exam 1047 = true :=
  useSlice 1047 35 [37,39,88] (by decide +kernel)
    (mergeSlice 1047 35 [37,39,88] [611,612,613,614,615,616,617,618,619] [620,621,622,623,624,625,626,627,628,629]
    (mergeSlice 1047 35 [37,39,88] [611,612,613,614] [615,616,617,618,619]
    q1047p0 q1047p4) (mergeSlice 1047 35 [37,39,88] [620,621,622,623,624] [625,626,627,628,629]
    q1047p9 q1047p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1048 : exam 1048 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1049 : exam 1049 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1050 : exam 1050 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1051 : exam 1051 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1052 : exam 1052 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1053 : exam 1053 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1054 : exam 1054 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1055 : exam 1055 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1056 : exam 1056 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1057 : exam 1057 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1058 : exam 1058 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1059 : exam 1059 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1060 : exam 1060 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1061 : exam 1061 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1062 : exam 1062 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1063 : exam 1063 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1064 : exam 1064 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1065 : exam 1065 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1066 : exam 1066 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1067 : exam 1067 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1068 : exam 1068 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1069 : exam 1069 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1070 : exam 1070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1071 : exam 1071 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1072 : exam 1072 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1073 : exam 1073 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1074 : exam 1074 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1075 : exam 1075 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1076 : exam 1076 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1077 : exam 1077 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1078 : exam 1078 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1079 : exam 1079 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1080 : exam 1080 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1081 : exam 1081 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1082 : exam 1082 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1083 : exam 1083 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1084 : exam 1084 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1085 : exam 1085 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1086p0 : slice 1086 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1086p3 : slice 1086 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1086p6 : slice 1086 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1086p9 : slice 1086 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1086 : exam 1086 = true :=
  useSlice 1086 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1086 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1086 14 [16,46,87] [254,255,256] [257,258,259]
    q1086p0 q1086p3) (mergeSlice 1086 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1086p6 q1086p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1087p0 : slice 1087 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1087p3 : slice 1087 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1087p6 : slice 1087 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1087p9 : slice 1087 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1087 : exam 1087 = true :=
  useSlice 1087 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1087 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1087 14 [16,46,87] [254,255,256] [257,258,259]
    q1087p0 q1087p3) (mergeSlice 1087 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1087p6 q1087p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1088p0 : slice 1088 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1088p3 : slice 1088 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1088p6 : slice 1088 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1088p9 : slice 1088 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1088 : exam 1088 = true :=
  useSlice 1088 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1088 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1088 14 [16,46,87] [254,255,256] [257,258,259]
    q1088p0 q1088p3) (mergeSlice 1088 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1088p6 q1088p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1089p0 : slice 1089 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1089p3 : slice 1089 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1089p6 : slice 1089 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1089p9 : slice 1089 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1089 : exam 1089 = true :=
  useSlice 1089 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1089 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1089 14 [16,46,87] [254,255,256] [257,258,259]
    q1089p0 q1089p3) (mergeSlice 1089 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1089p6 q1089p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1090p0 : slice 1090 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1090p3 : slice 1090 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1090p6 : slice 1090 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1090p9 : slice 1090 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1090 : exam 1090 = true :=
  useSlice 1090 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1090 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1090 14 [16,46,87] [254,255,256] [257,258,259]
    q1090p0 q1090p3) (mergeSlice 1090 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1090p6 q1090p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1091p0 : slice 1091 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1091p3 : slice 1091 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1091p6 : slice 1091 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1091p9 : slice 1091 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1091 : exam 1091 = true :=
  useSlice 1091 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1091 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1091 14 [16,46,87] [254,255,256] [257,258,259]
    q1091p0 q1091p3) (mergeSlice 1091 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1091p6 q1091p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1092p0 : slice 1092 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1092p3 : slice 1092 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1092p6 : slice 1092 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1092p9 : slice 1092 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1092 : exam 1092 = true :=
  useSlice 1092 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1092 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1092 14 [16,46,87] [254,255,256] [257,258,259]
    q1092p0 q1092p3) (mergeSlice 1092 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1092p6 q1092p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1093p0 : slice 1093 [14,16,46,87] [254,255,256] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1093p3 : slice 1093 [14,16,46,87] [257,258,259] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1093p6 : slice 1093 [14,16,46,87] [260,261,262] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q1093p9 : slice 1093 [14,16,46,87] [263,264,265,266] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q1093 : exam 1093 = true :=
  useSlice 1093 14 [16,46,87] (by decide +kernel)
    (mergeSlice 1093 14 [16,46,87] [254,255,256,257,258,259] [260,261,262,263,264,265,266]
    (mergeSlice 1093 14 [16,46,87] [254,255,256] [257,258,259]
    q1093p0 q1093p3) (mergeSlice 1093 14 [16,46,87] [260,261,262] [263,264,265,266]
    q1093p6 q1093p9))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices1039 : Window Fits 1039 1094 :=
  (spanWindow Fits 1039 1066 1094
  (spanWindow Fits 1039 1052 1066
  (spanWindow Fits 1039 1045 1052
  (spanWindow Fits 1039 1042 1045
  (spanWindow Fits 1039 1040 1042
  (single Fits 1039 q1039) (spanWindow Fits 1040 1041 1042
  (single Fits 1040 q1040) (single Fits 1041 q1041))) (spanWindow Fits 1042 1043 1045
  (single Fits 1042 q1042) (spanWindow Fits 1043 1044 1045
  (single Fits 1043 q1043) (single Fits 1044 q1044)))) (spanWindow Fits 1045 1048 1052
  (spanWindow Fits 1045 1046 1048
  (single Fits 1045 q1045) (spanWindow Fits 1046 1047 1048
  (single Fits 1046 q1046) (single Fits 1047 q1047))) (spanWindow Fits 1048 1050 1052
  (spanWindow Fits 1048 1049 1050
  (single Fits 1048 q1048) (single Fits 1049 q1049)) (spanWindow Fits 1050 1051 1052
  (single Fits 1050 q1050) (single Fits 1051 q1051))))) (spanWindow Fits 1052 1059 1066
  (spanWindow Fits 1052 1055 1059
  (spanWindow Fits 1052 1053 1055
  (single Fits 1052 q1052) (spanWindow Fits 1053 1054 1055
  (single Fits 1053 q1053) (single Fits 1054 q1054))) (spanWindow Fits 1055 1057 1059
  (spanWindow Fits 1055 1056 1057
  (single Fits 1055 q1055) (single Fits 1056 q1056)) (spanWindow Fits 1057 1058 1059
  (single Fits 1057 q1057) (single Fits 1058 q1058)))) (spanWindow Fits 1059 1062 1066
  (spanWindow Fits 1059 1060 1062
  (single Fits 1059 q1059) (spanWindow Fits 1060 1061 1062
  (single Fits 1060 q1060) (single Fits 1061 q1061))) (spanWindow Fits 1062 1064 1066
  (spanWindow Fits 1062 1063 1064
  (single Fits 1062 q1062) (single Fits 1063 q1063)) (spanWindow Fits 1064 1065 1066
  (single Fits 1064 q1064) (single Fits 1065 q1065)))))) (spanWindow Fits 1066 1080 1094
  (spanWindow Fits 1066 1073 1080
  (spanWindow Fits 1066 1069 1073
  (spanWindow Fits 1066 1067 1069
  (single Fits 1066 q1066) (spanWindow Fits 1067 1068 1069
  (single Fits 1067 q1067) (single Fits 1068 q1068))) (spanWindow Fits 1069 1071 1073
  (spanWindow Fits 1069 1070 1071
  (single Fits 1069 q1069) (single Fits 1070 q1070)) (spanWindow Fits 1071 1072 1073
  (single Fits 1071 q1071) (single Fits 1072 q1072)))) (spanWindow Fits 1073 1076 1080
  (spanWindow Fits 1073 1074 1076
  (single Fits 1073 q1073) (spanWindow Fits 1074 1075 1076
  (single Fits 1074 q1074) (single Fits 1075 q1075))) (spanWindow Fits 1076 1078 1080
  (spanWindow Fits 1076 1077 1078
  (single Fits 1076 q1076) (single Fits 1077 q1077)) (spanWindow Fits 1078 1079 1080
  (single Fits 1078 q1078) (single Fits 1079 q1079))))) (spanWindow Fits 1080 1087 1094
  (spanWindow Fits 1080 1083 1087
  (spanWindow Fits 1080 1081 1083
  (single Fits 1080 q1080) (spanWindow Fits 1081 1082 1083
  (single Fits 1081 q1081) (single Fits 1082 q1082))) (spanWindow Fits 1083 1085 1087
  (spanWindow Fits 1083 1084 1085
  (single Fits 1083 q1083) (single Fits 1084 q1084)) (spanWindow Fits 1085 1086 1087
  (single Fits 1085 q1085) (single Fits 1086 q1086)))) (spanWindow Fits 1087 1090 1094
  (spanWindow Fits 1087 1088 1090
  (single Fits 1087 q1087) (spanWindow Fits 1088 1089 1090
  (single Fits 1088 q1088) (single Fits 1089 q1089))) (spanWindow Fits 1090 1092 1094
  (spanWindow Fits 1090 1091 1092
  (single Fits 1090 q1090) (single Fits 1091 q1091)) (spanWindow Fits 1092 1093 1094
  (single Fits 1092 q1092) (single Fits 1093 q1093)))))))
end Crossing
end
