import Mathlib.Tactic.IntervalCases
import Conjectures.TriangleLogSaving.Rq10.Trial0
import Conjectures.TriangleLogSaving.Rq10.Trial1
import Conjectures.TriangleLogSaving.Rq10.Trial2
import Conjectures.TriangleLogSaving.Rq10.Trial3
import Conjectures.TriangleLogSaving.Rq10.Trial4
import Conjectures.TriangleLogSaving.Rq10.Trial5
import Conjectures.TriangleLogSaving.Rq10.Trial6
import Conjectures.TriangleLogSaving.Rq10.Trial7
import Conjectures.TriangleLogSaving.Rq10.Trial8
import Conjectures.TriangleLogSaving.Rq10.Trial9
import Conjectures.TriangleLogSaving.Rq10.Trial10

section
namespace RQTenData
def side (s : Bool) (r : ℕ) := ((if s then 0x1f7f6dbffffbedfdfff else 0x1fbcfbdfff7fbefbfff) : ℕ).testBit r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma complete (s : Bool) (r : ℕ) (hr : r < 73) (hs : side s r = true) : exam s r = true := by
  cases s
  · interval_cases r
    · exact exam0_0
    · exact exam0_1
    · exact exam0_2
    · exact exam0_3
    · exact exam0_4
    · exact exam0_5
    · exact exam0_6
    · exact exam0_7
    · exact exam0_8
    · exact exam0_9
    · exact exam0_10
    · exact exam0_11
    · exact exam0_12
    · exact exam0_13
    · exact ((by decide : side false 14 ≠ true) hs).elim
    · exact exam0_15
    · exact exam0_16
    · exact exam0_17
    · exact exam0_18
    · exact exam0_19
    · exact ((by decide : side false 20 ≠ true) hs).elim
    · exact exam0_21
    · exact exam0_22
    · exact exam0_23
    · exact exam0_24
    · exact exam0_25
    · exact ((by decide : side false 26 ≠ true) hs).elim
    · exact exam0_27
    · exact exam0_28
    · exact exam0_29
    · exact exam0_30
    · exact exam0_31
    · exact exam0_32
    · exact exam0_33
    · exact exam0_34
    · exact ((by decide : side false 35 ≠ true) hs).elim
    · exact exam0_36
    · exact exam0_37
    · exact exam0_38
    · exact exam0_39
    · exact exam0_40
    · exact exam0_41
    · exact exam0_42
    · exact exam0_43
    · exact exam0_44
    · exact exam0_45
    · exact exam0_46
    · exact exam0_47
    · exact exam0_48
    · exact ((by decide : side false 49 ≠ true) hs).elim
    · exact exam0_50
    · exact exam0_51
    · exact exam0_52
    · exact exam0_53
    · exact ((by decide : side false 54 ≠ true) hs).elim
    · exact exam0_55
    · exact exam0_56
    · exact exam0_57
    · exact exam0_58
    · exact exam0_59
    · exact ((by decide : side false 60 ≠ true) hs).elim
    · exact ((by decide : side false 61 ≠ true) hs).elim
    · exact exam0_62
    · exact exam0_63
    · exact exam0_64
    · exact exam0_65
    · exact ((by decide : side false 66 ≠ true) hs).elim
    · exact exam0_67
    · exact exam0_68
    · exact exam0_69
    · exact exam0_70
    · exact exam0_71
    · exact exam0_72
  · interval_cases r
    · exact exam1_0
    · exact exam1_1
    · exact exam1_2
    · exact exam1_3
    · exact exam1_4
    · exact exam1_5
    · exact exam1_6
    · exact exam1_7
    · exact exam1_8
    · exact exam1_9
    · exact exam1_10
    · exact exam1_11
    · exact exam1_12
    · exact ((by decide : side true 13 ≠ true) hs).elim
    · exact exam1_14
    · exact exam1_15
    · exact exam1_16
    · exact exam1_17
    · exact exam1_18
    · exact exam1_19
    · exact exam1_20
    · exact ((by decide : side true 21 ≠ true) hs).elim
    · exact exam1_22
    · exact exam1_23
    · exact ((by decide : side true 24 ≠ true) hs).elim
    · exact exam1_25
    · exact exam1_26
    · exact exam1_27
    · exact exam1_28
    · exact exam1_29
    · exact ((by decide : side true 30 ≠ true) hs).elim
    · exact exam1_31
    · exact exam1_32
    · exact exam1_33
    · exact exam1_34
    · exact exam1_35
    · exact exam1_36
    · exact exam1_37
    · exact exam1_38
    · exact exam1_39
    · exact exam1_40
    · exact exam1_41
    · exact exam1_42
    · exact exam1_43
    · exact exam1_44
    · exact exam1_45
    · exact exam1_46
    · exact exam1_47
    · exact exam1_48
    · exact exam1_49
    · exact ((by decide : side true 50 ≠ true) hs).elim
    · exact exam1_51
    · exact exam1_52
    · exact ((by decide : side true 53 ≠ true) hs).elim
    · exact exam1_54
    · exact exam1_55
    · exact ((by decide : side true 56 ≠ true) hs).elim
    · exact exam1_57
    · exact exam1_58
    · exact ((by decide : side true 59 ≠ true) hs).elim
    · exact exam1_60
    · exact exam1_61
    · exact exam1_62
    · exact exam1_63
    · exact exam1_64
    · exact exam1_65
    · exact exam1_66
    · exact ((by decide : side true 67 ≠ true) hs).elim
    · exact exam1_68
    · exact exam1_69
    · exact exam1_70
    · exact exam1_71
    · exact exam1_72
end RQTenData
end
