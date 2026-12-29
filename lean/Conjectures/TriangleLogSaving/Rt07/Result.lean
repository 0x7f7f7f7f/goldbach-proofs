import Conjectures.TriangleLogSaving.Rt07.Reduce
import Conjectures.TriangleLogSaving.Rt07.Branch0
import Conjectures.TriangleLogSaving.Rt07.Branch1
import Conjectures.TriangleLogSaving.Rt07.Branch2
import Conjectures.TriangleLogSaving.Rt07.Branch3
import Conjectures.TriangleLogSaving.Rt07.Branch4
import Conjectures.TriangleLogSaving.Rt07.Branch5
import Conjectures.TriangleLogSaving.Rt07.Branch6
import Conjectures.TriangleLogSaving.Rt07.Branch7
import Conjectures.TriangleLogSaving.Rt07.Branch8
import Conjectures.TriangleLogSaving.Rt07.Branch9
import Conjectures.TriangleLogSaving.Rt07.Branch10
import Conjectures.TriangleLogSaving.Rt07.Branch11
import Conjectures.TriangleLogSaving.Rt07.Branch12
import Conjectures.TriangleLogSaving.Rt07.Branch13
import Conjectures.TriangleLogSaving.Rt07.Branch14
import Conjectures.TriangleLogSaving.Rt07.Branch15
import Conjectures.TriangleLogSaving.Rt07.Branch16
import Conjectures.TriangleLogSaving.Rt07.Branch17
import Conjectures.TriangleLogSaving.Rt07.Branch18
import Conjectures.TriangleLogSaving.Rt07.Branch19
import Conjectures.TriangleLogSaving.Rt07.Branch20
import Conjectures.TriangleLogSaving.Rt07.Branch21
import Conjectures.TriangleLogSaving.Rt07.Branch22
import Conjectures.TriangleLogSaving.Rt07.Branch23
import Conjectures.TriangleLogSaving.Rt07.Branch24
import Conjectures.TriangleLogSaving.Rt07.Branch25
import Conjectures.TriangleLogSaving.Rt07.Branch26
import Conjectures.TriangleLogSaving.Rt07.Branch27
import Conjectures.TriangleLogSaving.Rt07.Branch28
import Conjectures.TriangleLogSaving.Rt07.Branch29
import Conjectures.TriangleLogSaving.Rt07.Branch30
import Conjectures.TriangleLogSaving.Rt07.Branch31
import Conjectures.TriangleLogSaving.Rt07.Branch32
import Conjectures.TriangleLogSaving.Rt07.Branch33
import Conjectures.TriangleLogSaving.Rt07.Branch34
import Conjectures.TriangleLogSaving.Rt07.Branch35
import Conjectures.TriangleLogSaving.Rt07.Branch36
import Conjectures.TriangleLogSaving.Rt07.Branch37
import Conjectures.TriangleLogSaving.Rt07.Branch38
import Conjectures.TriangleLogSaving.Rt07.Branch39

noncomputable section
namespace Crossing
open Finset JR11Code RQTenRefine RQTenData
open scoped Classical

def Closed (z : ℕ) := z ≠ 1 → Cleared (board z) 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem closed : Window Closed 0 206 :=
  (spanWindow Closed 0 103 206
  (spanWindow Closed 0 51 103
  (spanWindow Closed 0 25 51
  (spanWindow Closed 0 12 25
  (spanWindow Closed 0 6 12
  (spanWindow Closed 0 3 6
  (spanWindow Closed 0 1 3
  (single Closed 0 (fun _ => done0)) (spanWindow Closed 1 2 3
  (single Closed 1 (fun h => (h rfl).elim)) (single Closed 2 (fun _ => done2)))) (spanWindow Closed 3 4 6
  (single Closed 3 (fun _ => done3)) (spanWindow Closed 4 5 6
  (single Closed 4 (fun _ => done4)) (single Closed 5 (fun _ => done5))))) (spanWindow Closed 6 9 12
  (spanWindow Closed 6 7 9
  (single Closed 6 (fun _ => done6)) (spanWindow Closed 7 8 9
  (single Closed 7 (fun _ => done7)) (single Closed 8 (fun _ => done8)))) (spanWindow Closed 9 10 12
  (single Closed 9 (fun _ => done9)) (spanWindow Closed 10 11 12
  (single Closed 10 (fun _ => done10)) (single Closed 11 (fun _ => done11)))))) (spanWindow Closed 12 18 25
  (spanWindow Closed 12 15 18
  (spanWindow Closed 12 13 15
  (single Closed 12 (fun _ => done12)) (spanWindow Closed 13 14 15
  (single Closed 13 (fun _ => done13)) (single Closed 14 (fun _ => done14)))) (spanWindow Closed 15 16 18
  (single Closed 15 (fun _ => done15)) (spanWindow Closed 16 17 18
  (single Closed 16 (fun _ => done16)) (single Closed 17 (fun _ => done17))))) (spanWindow Closed 18 21 25
  (spanWindow Closed 18 19 21
  (single Closed 18 (fun _ => done18)) (spanWindow Closed 19 20 21
  (single Closed 19 (fun _ => done19)) (single Closed 20 (fun _ => done20)))) (spanWindow Closed 21 23 25
  (spanWindow Closed 21 22 23
  (single Closed 21 (fun _ => done21)) (single Closed 22 (fun _ => done22))) (spanWindow Closed 23 24 25
  (single Closed 23 (fun _ => done23)) (single Closed 24 (fun _ => done24))))))) (spanWindow Closed 25 38 51
  (spanWindow Closed 25 31 38
  (spanWindow Closed 25 28 31
  (spanWindow Closed 25 26 28
  (single Closed 25 (fun _ => done25)) (spanWindow Closed 26 27 28
  (single Closed 26 (fun _ => done26)) (single Closed 27 (fun _ => done27)))) (spanWindow Closed 28 29 31
  (single Closed 28 (fun _ => done28)) (spanWindow Closed 29 30 31
  (single Closed 29 (fun _ => done29)) (single Closed 30 (fun _ => done30))))) (spanWindow Closed 31 34 38
  (spanWindow Closed 31 32 34
  (single Closed 31 (fun _ => done31)) (spanWindow Closed 32 33 34
  (single Closed 32 (fun _ => done32)) (single Closed 33 (fun _ => done33)))) (spanWindow Closed 34 36 38
  (spanWindow Closed 34 35 36
  (single Closed 34 (fun _ => done34)) (single Closed 35 (fun _ => done35))) (spanWindow Closed 36 37 38
  (single Closed 36 (fun _ => done36)) (single Closed 37 (fun _ => done37)))))) (spanWindow Closed 38 44 51
  (spanWindow Closed 38 41 44
  (spanWindow Closed 38 39 41
  (single Closed 38 (fun _ => done38)) (spanWindow Closed 39 40 41
  (single Closed 39 (fun _ => done39)) (single Closed 40 (fun _ => done40)))) (spanWindow Closed 41 42 44
  (single Closed 41 (fun _ => done41)) (spanWindow Closed 42 43 44
  (single Closed 42 (fun _ => done42)) (single Closed 43 (fun _ => done43))))) (spanWindow Closed 44 47 51
  (spanWindow Closed 44 45 47
  (single Closed 44 (fun _ => done44)) (spanWindow Closed 45 46 47
  (single Closed 45 (fun _ => done45)) (single Closed 46 (fun _ => done46)))) (spanWindow Closed 47 49 51
  (spanWindow Closed 47 48 49
  (single Closed 47 (fun _ => done47)) (single Closed 48 (fun _ => done48))) (spanWindow Closed 49 50 51
  (single Closed 49 (fun _ => done49)) (single Closed 50 (fun _ => done50)))))))) (spanWindow Closed 51 77 103
  (spanWindow Closed 51 64 77
  (spanWindow Closed 51 57 64
  (spanWindow Closed 51 54 57
  (spanWindow Closed 51 52 54
  (single Closed 51 (fun _ => done51)) (spanWindow Closed 52 53 54
  (single Closed 52 (fun _ => done52)) (single Closed 53 (fun _ => done53)))) (spanWindow Closed 54 55 57
  (single Closed 54 (fun _ => done54)) (spanWindow Closed 55 56 57
  (single Closed 55 (fun _ => done55)) (single Closed 56 (fun _ => done56))))) (spanWindow Closed 57 60 64
  (spanWindow Closed 57 58 60
  (single Closed 57 (fun _ => done57)) (spanWindow Closed 58 59 60
  (single Closed 58 (fun _ => done58)) (single Closed 59 (fun _ => done59)))) (spanWindow Closed 60 62 64
  (spanWindow Closed 60 61 62
  (single Closed 60 (fun _ => done60)) (single Closed 61 (fun _ => done61))) (spanWindow Closed 62 63 64
  (single Closed 62 (fun _ => done62)) (single Closed 63 (fun _ => done63)))))) (spanWindow Closed 64 70 77
  (spanWindow Closed 64 67 70
  (spanWindow Closed 64 65 67
  (single Closed 64 (fun _ => done64)) (spanWindow Closed 65 66 67
  (single Closed 65 (fun _ => done65)) (single Closed 66 (fun _ => done66)))) (spanWindow Closed 67 68 70
  (single Closed 67 (fun _ => done67)) (spanWindow Closed 68 69 70
  (single Closed 68 (fun _ => done68)) (single Closed 69 (fun _ => done69))))) (spanWindow Closed 70 73 77
  (spanWindow Closed 70 71 73
  (single Closed 70 (fun _ => done70)) (spanWindow Closed 71 72 73
  (single Closed 71 (fun _ => done71)) (single Closed 72 (fun _ => done72)))) (spanWindow Closed 73 75 77
  (spanWindow Closed 73 74 75
  (single Closed 73 (fun _ => done73)) (single Closed 74 (fun _ => done74))) (spanWindow Closed 75 76 77
  (single Closed 75 (fun _ => done75)) (single Closed 76 (fun _ => done76))))))) (spanWindow Closed 77 90 103
  (spanWindow Closed 77 83 90
  (spanWindow Closed 77 80 83
  (spanWindow Closed 77 78 80
  (single Closed 77 (fun _ => done77)) (spanWindow Closed 78 79 80
  (single Closed 78 (fun _ => done78)) (single Closed 79 (fun _ => done79)))) (spanWindow Closed 80 81 83
  (single Closed 80 (fun _ => done80)) (spanWindow Closed 81 82 83
  (single Closed 81 (fun _ => done81)) (single Closed 82 (fun _ => done82))))) (spanWindow Closed 83 86 90
  (spanWindow Closed 83 84 86
  (single Closed 83 (fun _ => done83)) (spanWindow Closed 84 85 86
  (single Closed 84 (fun _ => done84)) (single Closed 85 (fun _ => done85)))) (spanWindow Closed 86 88 90
  (spanWindow Closed 86 87 88
  (single Closed 86 (fun _ => done86)) (single Closed 87 (fun _ => done87))) (spanWindow Closed 88 89 90
  (single Closed 88 (fun _ => done88)) (single Closed 89 (fun _ => done89)))))) (spanWindow Closed 90 96 103
  (spanWindow Closed 90 93 96
  (spanWindow Closed 90 91 93
  (single Closed 90 (fun _ => done90)) (spanWindow Closed 91 92 93
  (single Closed 91 (fun _ => done91)) (single Closed 92 (fun _ => done92)))) (spanWindow Closed 93 94 96
  (single Closed 93 (fun _ => done93)) (spanWindow Closed 94 95 96
  (single Closed 94 (fun _ => done94)) (single Closed 95 (fun _ => done95))))) (spanWindow Closed 96 99 103
  (spanWindow Closed 96 97 99
  (single Closed 96 (fun _ => done96)) (spanWindow Closed 97 98 99
  (single Closed 97 (fun _ => done97)) (single Closed 98 (fun _ => done98)))) (spanWindow Closed 99 101 103
  (spanWindow Closed 99 100 101
  (single Closed 99 (fun _ => done99)) (single Closed 100 (fun _ => done100))) (spanWindow Closed 101 102 103
  (single Closed 101 (fun _ => done101)) (single Closed 102 (fun _ => done102))))))))) (spanWindow Closed 103 154 206
  (spanWindow Closed 103 128 154
  (spanWindow Closed 103 115 128
  (spanWindow Closed 103 109 115
  (spanWindow Closed 103 106 109
  (spanWindow Closed 103 104 106
  (single Closed 103 (fun _ => done103)) (spanWindow Closed 104 105 106
  (single Closed 104 (fun _ => done104)) (single Closed 105 (fun _ => done105)))) (spanWindow Closed 106 107 109
  (single Closed 106 (fun _ => done106)) (spanWindow Closed 107 108 109
  (single Closed 107 (fun _ => done107)) (single Closed 108 (fun _ => done108))))) (spanWindow Closed 109 112 115
  (spanWindow Closed 109 110 112
  (single Closed 109 (fun _ => done109)) (spanWindow Closed 110 111 112
  (single Closed 110 (fun _ => done110)) (single Closed 111 (fun _ => done111)))) (spanWindow Closed 112 113 115
  (single Closed 112 (fun _ => done112)) (spanWindow Closed 113 114 115
  (single Closed 113 (fun _ => done113)) (single Closed 114 (fun _ => done114)))))) (spanWindow Closed 115 121 128
  (spanWindow Closed 115 118 121
  (spanWindow Closed 115 116 118
  (single Closed 115 (fun _ => done115)) (spanWindow Closed 116 117 118
  (single Closed 116 (fun _ => done116)) (single Closed 117 (fun _ => done117)))) (spanWindow Closed 118 119 121
  (single Closed 118 (fun _ => done118)) (spanWindow Closed 119 120 121
  (single Closed 119 (fun _ => done119)) (single Closed 120 (fun _ => done120))))) (spanWindow Closed 121 124 128
  (spanWindow Closed 121 122 124
  (single Closed 121 (fun _ => done121)) (spanWindow Closed 122 123 124
  (single Closed 122 (fun _ => done122)) (single Closed 123 (fun _ => done123)))) (spanWindow Closed 124 126 128
  (spanWindow Closed 124 125 126
  (single Closed 124 (fun _ => done124)) (single Closed 125 (fun _ => done125))) (spanWindow Closed 126 127 128
  (single Closed 126 (fun _ => done126)) (single Closed 127 (fun _ => done127))))))) (spanWindow Closed 128 141 154
  (spanWindow Closed 128 134 141
  (spanWindow Closed 128 131 134
  (spanWindow Closed 128 129 131
  (single Closed 128 (fun _ => done128)) (spanWindow Closed 129 130 131
  (single Closed 129 (fun _ => done129)) (single Closed 130 (fun _ => done130)))) (spanWindow Closed 131 132 134
  (single Closed 131 (fun _ => done131)) (spanWindow Closed 132 133 134
  (single Closed 132 (fun _ => done132)) (single Closed 133 (fun _ => done133))))) (spanWindow Closed 134 137 141
  (spanWindow Closed 134 135 137
  (single Closed 134 (fun _ => done134)) (spanWindow Closed 135 136 137
  (single Closed 135 (fun _ => done135)) (single Closed 136 (fun _ => done136)))) (spanWindow Closed 137 139 141
  (spanWindow Closed 137 138 139
  (single Closed 137 (fun _ => done137)) (single Closed 138 (fun _ => done138))) (spanWindow Closed 139 140 141
  (single Closed 139 (fun _ => done139)) (single Closed 140 (fun _ => done140)))))) (spanWindow Closed 141 147 154
  (spanWindow Closed 141 144 147
  (spanWindow Closed 141 142 144
  (single Closed 141 (fun _ => done141)) (spanWindow Closed 142 143 144
  (single Closed 142 (fun _ => done142)) (single Closed 143 (fun _ => done143)))) (spanWindow Closed 144 145 147
  (single Closed 144 (fun _ => done144)) (spanWindow Closed 145 146 147
  (single Closed 145 (fun _ => done145)) (single Closed 146 (fun _ => done146))))) (spanWindow Closed 147 150 154
  (spanWindow Closed 147 148 150
  (single Closed 147 (fun _ => done147)) (spanWindow Closed 148 149 150
  (single Closed 148 (fun _ => done148)) (single Closed 149 (fun _ => done149)))) (spanWindow Closed 150 152 154
  (spanWindow Closed 150 151 152
  (single Closed 150 (fun _ => done150)) (single Closed 151 (fun _ => done151))) (spanWindow Closed 152 153 154
  (single Closed 152 (fun _ => done152)) (single Closed 153 (fun _ => done153)))))))) (spanWindow Closed 154 180 206
  (spanWindow Closed 154 167 180
  (spanWindow Closed 154 160 167
  (spanWindow Closed 154 157 160
  (spanWindow Closed 154 155 157
  (single Closed 154 (fun _ => done154)) (spanWindow Closed 155 156 157
  (single Closed 155 (fun _ => done155)) (single Closed 156 (fun _ => done156)))) (spanWindow Closed 157 158 160
  (single Closed 157 (fun _ => done157)) (spanWindow Closed 158 159 160
  (single Closed 158 (fun _ => done158)) (single Closed 159 (fun _ => done159))))) (spanWindow Closed 160 163 167
  (spanWindow Closed 160 161 163
  (single Closed 160 (fun _ => done160)) (spanWindow Closed 161 162 163
  (single Closed 161 (fun _ => done161)) (single Closed 162 (fun _ => done162)))) (spanWindow Closed 163 165 167
  (spanWindow Closed 163 164 165
  (single Closed 163 (fun _ => done163)) (single Closed 164 (fun _ => done164))) (spanWindow Closed 165 166 167
  (single Closed 165 (fun _ => done165)) (single Closed 166 (fun _ => done166)))))) (spanWindow Closed 167 173 180
  (spanWindow Closed 167 170 173
  (spanWindow Closed 167 168 170
  (single Closed 167 (fun _ => done167)) (spanWindow Closed 168 169 170
  (single Closed 168 (fun _ => done168)) (single Closed 169 (fun _ => done169)))) (spanWindow Closed 170 171 173
  (single Closed 170 (fun _ => done170)) (spanWindow Closed 171 172 173
  (single Closed 171 (fun _ => done171)) (single Closed 172 (fun _ => done172))))) (spanWindow Closed 173 176 180
  (spanWindow Closed 173 174 176
  (single Closed 173 (fun _ => done173)) (spanWindow Closed 174 175 176
  (single Closed 174 (fun _ => done174)) (single Closed 175 (fun _ => done175)))) (spanWindow Closed 176 178 180
  (spanWindow Closed 176 177 178
  (single Closed 176 (fun _ => done176)) (single Closed 177 (fun _ => done177))) (spanWindow Closed 178 179 180
  (single Closed 178 (fun _ => done178)) (single Closed 179 (fun _ => done179))))))) (spanWindow Closed 180 193 206
  (spanWindow Closed 180 186 193
  (spanWindow Closed 180 183 186
  (spanWindow Closed 180 181 183
  (single Closed 180 (fun _ => done180)) (spanWindow Closed 181 182 183
  (single Closed 181 (fun _ => done181)) (single Closed 182 (fun _ => done182)))) (spanWindow Closed 183 184 186
  (single Closed 183 (fun _ => done183)) (spanWindow Closed 184 185 186
  (single Closed 184 (fun _ => done184)) (single Closed 185 (fun _ => done185))))) (spanWindow Closed 186 189 193
  (spanWindow Closed 186 187 189
  (single Closed 186 (fun _ => done186)) (spanWindow Closed 187 188 189
  (single Closed 187 (fun _ => done187)) (single Closed 188 (fun _ => done188)))) (spanWindow Closed 189 191 193
  (spanWindow Closed 189 190 191
  (single Closed 189 (fun _ => done189)) (single Closed 190 (fun _ => done190))) (spanWindow Closed 191 192 193
  (single Closed 191 (fun _ => done191)) (single Closed 192 (fun _ => done192)))))) (spanWindow Closed 193 199 206
  (spanWindow Closed 193 196 199
  (spanWindow Closed 193 194 196
  (single Closed 193 (fun _ => done193)) (spanWindow Closed 194 195 196
  (single Closed 194 (fun _ => done194)) (single Closed 195 (fun _ => done195)))) (spanWindow Closed 196 197 199
  (single Closed 196 (fun _ => done196)) (spanWindow Closed 197 198 199
  (single Closed 197 (fun _ => done197)) (single Closed 198 (fun _ => done198))))) (spanWindow Closed 199 202 206
  (spanWindow Closed 199 200 202
  (single Closed 199 (fun _ => done199)) (spanWindow Closed 200 201 202
  (single Closed 200 (fun _ => done200)) (single Closed 201 (fun _ => done201)))) (spanWindow Closed 202 204 206
  (spanWindow Closed 202 203 204
  (single Closed 202 (fun _ => done202)) (single Closed 203 (fun _ => done203))) (spanWindow Closed 204 205 206
  (single Closed 204 (fun _ => done204)) (single Closed 205 (fun _ => done205))))))))))

def special : Pair := ((4,7,9),(92,96,101))
def twiceSwap := Equiv.swap (4 : ℕ) 92 * Equiv.swap (7 : ℕ) 96 * Equiv.swap (9 : ℕ) 101 *
  Equiv.swap (25 : ℕ) 98 * Equiv.swap (28 : ℕ) 105 * Equiv.swap (31 : ℕ) 108

def first : ℕ := 0x7d5a1277280c919a6a0715889b8d220a93411e1117971395218e9029616b308b6c9f89a80385a4248a7c0f7486420898065e7e5066168101992056967f8040467933a0093467a2057363605f59252ca70284a17a6f694c9c5200471b6462a9388f54833f875576a557724d6d75943c65689e3e924a2f5d451d518c44103d04535c36a63743182d2b35264982589d710e2731322a233aaa484ba34f5b1a0d4e2e393b6e7b140b701f78191c
def second : ℕ := 0x7d2834885a21419aa40f9656802242859359a01115978430998e465e6a6b958b03070a906c9813248a74507c86a8089f16797e1766128120050189777f09710663829b1e8d679161312960020c252ca75fa2a17a6f69009c524c3f1b646254388fa98347875576a557724d6d7594653c68042f924a3e5d451d518c44103d9e535c36a63743182d2b352649405832330e27739d2a233a4b4faa6e485b1a0d4e2e397ba33b140b701f19781c

def Good (m : ℕ) (h : ℕ → ℕ) (R : Finset ℕ) :=
  RQTenPub.certified m false = true ∧ (∀ i ∈ R, RQTenPub.cheap m i = true) ∧
    twist h (q ∘ RQTenPub.unpack m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 11000000 in
theorem oneSwap : Good first (swapped special) small := by
  unfold Good twist
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 11000000 in
theorem twoSwaps : Good second (fun x => fzero (twiceSwap x)) large := by
  unfold Good twist
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma supply {m : ℕ} {h : ℕ → ℕ} {R : Finset ℕ} (good : Good m h R) :
    ∃ g : ℕ → ℕ, turn h g ∧ RQTenPub.short g R :=
  ⟨_,(turn_iff _ _).mpr good.2.2,RQTenPub.witness good.1 good.2.1⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma excluded {z : ℕ} (hz : z < 206) (hn : z ≠ 1) : ¬ Trial (candidate z) (targetRows z) :=
  impossible z hz hn (closed z (Nat.zero_le _) hz hn)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem uniquePair (p : Pair) (hp : p ∈ pairs) (ht : Trial p small) : p = special := by
  obtain ⟨z,hz,hn,eq⟩ := locate hp ht
  by_cases h : z = 37
  · rw [← eq,h]
    exact (by decide +kernel : candidate 37 = special)
  have hs : targetRows z = small := if_neg h
  exact (excluded hz hn (by rw [eq,hs]; exact ht)).elim

def Goal (A J : Finset ℕ) : Prop :=
  (¬ ∃ g : ℕ → ℕ, turn fzero g ∧ RQTenPub.short g A) ∧
  (pairs.filter fun p => Trial p A) = {special} ∧
  (¬ ∃ p ∈ pairs, Trial p J) ∧
  (∃ g : ℕ → ℕ, turn (fun x => fzero (twiceSwap x)) g ∧ RQTenPub.short g J)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma initialImpossible : ¬ ∃ g : ℕ → ℕ, turn fzero g ∧ RQTenPub.short g small := by
  have ex := excluded (z := 0) (by decide) (by decide)
  have e : candidate 0 = ((0,1,2),(0,1,2)) := by decide +kernel
  have baseEq : swapped (candidate 0) = fzero := by
    rw [e]
    funext x
    simp [swapped,exch]
  unfold Trial at ex
  rw [baseEq] at ex
  exact ex

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma onlyOne : (pairs.filter fun p => Trial p small) = {special} := by
  apply Finset.ext
  intro p
  rw [mem_filter,mem_singleton]
  refine ⟨fun h => uniquePair p h.1 h.2,?_⟩
  rintro rfl
  exact ⟨by decide +kernel,supply oneSwap⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma restrictTrial (p : Pair) (A : Finset ℕ) (h : Trial p (insert 144 A)) : Trial p A := by
  obtain ⟨g,t,m,hv,b⟩ := h
  exact ⟨g,t,m,hv,fun i hi => b i (mem_insert_of_mem hi)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma excludeLarge : ¬ ∃ p ∈ pairs, Trial p large := by
  rintro ⟨p,hp,h⟩
  have he := uniquePair p hp (restrictTrial p small h)
  have sp : candidate 37 = special := by decide +kernel
  rw [he,← sp] at h
  exact excluded (z := 37) (by decide) (by decide) h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem solved : Goal small large :=
  ⟨initialImpossible,onlyOne,excludeLarge,supply twoSwaps⟩

end Crossing
end
