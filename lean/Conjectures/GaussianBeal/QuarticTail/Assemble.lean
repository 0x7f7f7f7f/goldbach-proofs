import Conjectures.GaussianBeal.QuarticTail.Part000
import Conjectures.GaussianBeal.QuarticTail.Part001
import Conjectures.GaussianBeal.QuarticTail.Part002
import Conjectures.GaussianBeal.QuarticTail.Part003
import Conjectures.GaussianBeal.QuarticTail.Part004
import Conjectures.GaussianBeal.QuarticTail.Part005
import Conjectures.GaussianBeal.QuarticTail.Part006
import Conjectures.GaussianBeal.QuarticTail.Part007
import Conjectures.GaussianBeal.QuarticTail.Part008
import Conjectures.GaussianBeal.QuarticTail.Part009
import Conjectures.GaussianBeal.QuarticTail.Part010
import Conjectures.GaussianBeal.QuarticTail.Part011
import Conjectures.GaussianBeal.QuarticTail.Part012
import Conjectures.GaussianBeal.QuarticTail.Part013
import Conjectures.GaussianBeal.QuarticTail.Part014
import Conjectures.GaussianBeal.QuarticTail.Part015
import Conjectures.GaussianBeal.QuarticTail.Part016
import Conjectures.GaussianBeal.QuarticTail.Part017
import Conjectures.GaussianBeal.QuarticTail.Part018
import Conjectures.GaussianBeal.QuarticTail.Part019
import Conjectures.GaussianBeal.QuarticTail.Part020
import Conjectures.GaussianBeal.QuarticTail.Part021
import Conjectures.GaussianBeal.QuarticTail.Part022
import Conjectures.GaussianBeal.QuarticTail.Part023
import Conjectures.GaussianBeal.QuarticTail.Part024
import Conjectures.GaussianBeal.QuarticTail.Part025
import Conjectures.GaussianBeal.QuarticTail.Part026
import Conjectures.GaussianBeal.QuarticTail.Part027
import Conjectures.GaussianBeal.QuarticTail.Part028
import Conjectures.GaussianBeal.QuarticTail.Part029
import Conjectures.GaussianBeal.QuarticTail.Part030
import Conjectures.GaussianBeal.QuarticTail.Part031
import Conjectures.GaussianBeal.QuarticTail.Part032
import Conjectures.GaussianBeal.QuarticTail.Part033
import Conjectures.GaussianBeal.QuarticTail.Part034
import Conjectures.GaussianBeal.QuarticTail.Part035
import Conjectures.GaussianBeal.QuarticTail.Part036
import Conjectures.GaussianBeal.QuarticTail.Part037
import Conjectures.GaussianBeal.QuarticTail.Part038
import Conjectures.GaussianBeal.QuarticTail.Part039
import Conjectures.GaussianBeal.QuarticTail.Part040
import Conjectures.GaussianBeal.QuarticTail.Part041
import Conjectures.GaussianBeal.QuarticTail.Part042
import Conjectures.GaussianBeal.QuarticTail.Part043
import Conjectures.GaussianBeal.QuarticTail.Part044
import Conjectures.GaussianBeal.QuarticTail.Part045
import Conjectures.GaussianBeal.QuarticTail.Part046
import Conjectures.GaussianBeal.QuarticTail.Part047
import Conjectures.GaussianBeal.QuarticTail.Part048
import Conjectures.GaussianBeal.QuarticTail.Part049
import Conjectures.GaussianBeal.QuarticTail.Part050
import Conjectures.GaussianBeal.QuarticTail.Part051
import Conjectures.GaussianBeal.QuarticTail.Part052
import Conjectures.GaussianBeal.QuarticTail.Part053
import Conjectures.GaussianBeal.QuarticTail.Part054
import Conjectures.GaussianBeal.QuarticTail.Part055
import Conjectures.GaussianBeal.QuarticTail.Part056
import Conjectures.GaussianBeal.QuarticTail.Part057
import Conjectures.GaussianBeal.QuarticTail.Part058
import Conjectures.GaussianBeal.QuarticTail.Part059
import Conjectures.GaussianBeal.QuarticTail.Part060
import Conjectures.GaussianBeal.QuarticTail.Part061
import Conjectures.GaussianBeal.QuarticTail.Part062
import Conjectures.GaussianBeal.QuarticTail.Part063
import Conjectures.GaussianBeal.QuarticTail.Part064
import Conjectures.GaussianBeal.QuarticTail.Part065
import Conjectures.GaussianBeal.QuarticTail.Part066
import Conjectures.GaussianBeal.QuarticTail.Part067
import Conjectures.GaussianBeal.QuarticTail.Part068
import Conjectures.GaussianBeal.QuarticTail.Part069
import Conjectures.GaussianBeal.QuarticTail.Part070
import Conjectures.GaussianBeal.QuarticTail.Part071
import Conjectures.GaussianBeal.QuarticTail.Part072
import Conjectures.GaussianBeal.QuarticTail.Part073
import Conjectures.GaussianBeal.QuarticTail.Part074
import Conjectures.GaussianBeal.QuarticTail.Part075
import Conjectures.GaussianBeal.QuarticTail.Part076
import Conjectures.GaussianBeal.QuarticTail.Part077
import Conjectures.GaussianBeal.QuarticTail.Part078
import Conjectures.GaussianBeal.QuarticTail.Part079
import Conjectures.GaussianBeal.QuarticTail.Part080
import Conjectures.GaussianBeal.QuarticTail.Part081
import Conjectures.GaussianBeal.QuarticTail.Part082
import Conjectures.GaussianBeal.QuarticTail.Part083
import Conjectures.GaussianBeal.QuarticTail.Part084

namespace GQTail.Rows

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case23 : Target 23 :=
  finish cfg11 289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 140 289 (join _ 0 70 140 (join _ 0 30 70 (join _ 0 10 30 block0 (join _ 10 20 30 block1 block2)) (join _ 30 50 70 (join _ 30 40 50 block3 block4) (join _ 50 60 70 block5 block6))) (join _ 70 100 140 (join _ 70 80 100 block7 (join _ 80 90 100 block8 block9)) (join _ 100 120 140 (join _ 100 110 120 block10 block11) (join _ 120 130 140 block12 block13)))) (join _ 140 210 289 (join _ 140 170 210 (join _ 140 150 170 block14 (join _ 150 160 170 block15 block16)) (join _ 170 190 210 (join _ 170 180 190 block17 block18) (join _ 190 200 210 block19 block20))) (join _ 210 250 289 (join _ 210 230 250 (join _ 210 220 230 block21 block22) (join _ 230 240 250 block23 block24)) (join _ 250 270 289 (join _ 250 260 270 block25 block26) (join _ 270 280 289 block27 block28)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case29 : Target 29 :=
  finish cfg14 89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 40 89 (join _ 0 20 40 (join _ 0 10 20 block29 block30) (join _ 20 30 40 block31 block32)) (join _ 40 60 89 (join _ 40 50 60 block33 block34) (join _ 60 70 89 block35 (join _ 70 80 89 block36 block37))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case31 : Target 31 :=
  finish cfg15 66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 30 66 (join _ 0 10 30 block38 (join _ 10 20 30 block39 block40)) (join _ 30 50 66 (join _ 30 40 50 block41 block42) (join _ 50 60 66 block43 block44)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case37 : Target 37 :=
  finish cfg18 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 20 34 (join _ 0 10 20 block45 block46) (join _ 20 30 34 block47 block48))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case41 : Target 41 :=
  finish cfg20 25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 10 25 block49 (join _ 10 20 25 block50 block51))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case43 : Target 43 :=
  finish cfg21 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 10 19 block52 block53)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case47 : Target 47 :=
  finish cfg23 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (join _ 0 10 16 block54 block55)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case53 : Target 53 :=
  finish cfg26 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block56

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case59 : Target 59 :=
  finish cfg29 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block57

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case61 : Target 61 :=
  finish cfg30 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block58

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case67 : Target 67 :=
  finish cfg33 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block59

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case71 : Target 71 :=
  finish cfg35 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block60

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case73 : Target 73 :=
  finish cfg36 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block61

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case79 : Target 79 :=
  finish cfg39 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block62

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case83 : Target 83 :=
  finish cfg41 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block63

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case89 : Target 89 :=
  finish cfg44 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block64

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case97 : Target 97 :=
  finish cfg48 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block65

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case101 : Target 101 :=
  finish cfg50 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block66

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case103 : Target 103 :=
  finish cfg51 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block67

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case107 : Target 107 :=
  finish cfg53 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block68

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case109 : Target 109 :=
  finish cfg54 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block69

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case113 : Target 113 :=
  finish cfg56 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block70

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case127 : Target 127 :=
  finish cfg63 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block71

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case131 : Target 131 :=
  finish cfg65 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block72

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case137 : Target 137 :=
  finish cfg68 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block73

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case139 : Target 139 :=
  finish cfg69 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block74

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case149 : Target 149 :=
  finish cfg74 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block75

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case151 : Target 151 :=
  finish cfg75 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block76

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case157 : Target 157 :=
  finish cfg78 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block77

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case163 : Target 163 :=
  finish cfg81 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block78

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case167 : Target 167 :=
  finish cfg83 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block79

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case173 : Target 173 :=
  finish cfg86 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block80

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case179 : Target 179 :=
  finish cfg89 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block81

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case181 : Target 181 :=
  finish cfg90 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block82

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case191 : Target 191 :=
  finish cfg95 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block83

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem case193 : Target 193 :=
  finish cfg96 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    block84

set_option maxHeartbeats 8000000 in
theorem table : ∀ n : Fin 194, Nat.Prime n.val → 23 ≤ n.val →
    n.val = 23 ∨ n.val = 29 ∨ n.val = 31 ∨ n.val = 37 ∨ n.val = 41 ∨ n.val = 43 ∨ n.val = 47 ∨ n.val = 53 ∨ n.val = 59 ∨ n.val = 61 ∨ n.val = 67 ∨ n.val = 71 ∨ n.val = 73 ∨ n.val = 79 ∨ n.val = 83 ∨ n.val = 89 ∨ n.val = 97 ∨ n.val = 101 ∨ n.val = 103 ∨ n.val = 107 ∨ n.val = 109 ∨ n.val = 113 ∨ n.val = 127 ∨ n.val = 131 ∨ n.val = 137 ∨ n.val = 139 ∨ n.val = 149 ∨ n.val = 151 ∨ n.val = 157 ∨ n.val = 163 ∨ n.val = 167 ∨ n.val = 173 ∨ n.val = 179 ∨ n.val = 181 ∨ n.val = 191 ∨ n.val = 193 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem all (r : ℕ) (hr : Nat.Prime r) (lo : 23 ≤ r) (hi : r < 194) : Target r := by
  have ht := table ⟨r, hi⟩ hr lo
  change r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 ∨ r = 41 ∨ r = 43 ∨ r = 47 ∨ r = 53 ∨ r = 59 ∨ r = 61 ∨ r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113 ∨ r = 127 ∨ r = 131 ∨ r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167 ∨ r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 at ht
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact case23
  · rw [h]; exact case29
  · rw [h]; exact case31
  · rw [h]; exact case37
  · rw [h]; exact case41
  · rw [h]; exact case43
  · rw [h]; exact case47
  · rw [h]; exact case53
  · rw [h]; exact case59
  · rw [h]; exact case61
  · rw [h]; exact case67
  · rw [h]; exact case71
  · rw [h]; exact case73
  · rw [h]; exact case79
  · rw [h]; exact case83
  · rw [h]; exact case89
  · rw [h]; exact case97
  · rw [h]; exact case101
  · rw [h]; exact case103
  · rw [h]; exact case107
  · rw [h]; exact case109
  · rw [h]; exact case113
  · rw [h]; exact case127
  · rw [h]; exact case131
  · rw [h]; exact case137
  · rw [h]; exact case139
  · rw [h]; exact case149
  · rw [h]; exact case151
  · rw [h]; exact case157
  · rw [h]; exact case163
  · rw [h]; exact case167
  · rw [h]; exact case173
  · rw [h]; exact case179
  · rw [h]; exact case181
  · rw [h]; exact case191
  · rw [h]; exact case193

end GQTail.Rows
