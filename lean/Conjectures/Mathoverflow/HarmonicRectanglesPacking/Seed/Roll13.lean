import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e2150 := tape.bill axis 1008296 228992 (sectionQ pool 6580 12) 317 290840 0xdbeed3db774f6edbadbddd3ddbb5e96d5556aaab5a56b55ddaeed5baf7eddbb76aaf7dd7bf777edebd5fbb7debbbdb7ff5aad55b6d6ab76ddb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2150 : {n : Nat // e2150 = n} := by
  have h : e2150 = e2150 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2151 := tape.bill axis 1008296 290840 (P m2150.1) 313 673521 0xad6f7aab77ffaaab6d6db556eb5b77ab76d76edabf77bbf6d75aebddddeedb5adb6eeeceeed2ebad75d9d9db6eb5ad7b5df77776b55ed6ad6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2151 : {n : Nat // e2151 = n} := by
  have h : e2151 = e2151 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2152 := tape.bill axis 1008296 673521 (P m2151.1) 166 28116 0x16b56b5b5ad55aab55b5ad5ad6ad6ab6b5b5ad55ad55ad6b6b5aab5ad6d56b56dad6d6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2152 : {n : Nat // e2152 = n} := by
  have h : e2152 = e2152 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f385 := Tape.Logged.note
  (Tape.paid_next m2150.2 (by decide +kernel)
  (Tape.paid_next m2151.2 (by decide +kernel)
  (Tape.paid_stop m2152.2 (by decide +kernel))))

def e2153 := tape.bill axis 1008296 28116 (sectionQ pool 6592 1) 198 955610 0xf7e0003fffffffffffffffeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555556aaaaaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2153 : {n : Nat // e2153 = n} := by
  have h : e2153 = e2153 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2154 := tape.bill axis 1008296 955610 (P m2153.1) 246 624667 0x556aaaaaaaaaaaaaaaaaaaaaadaaaaaaaaaaaaaaad555555555555556d55555556aaaaaaab55555555b55555555aaead6db6d6b556b5b6db5aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2154 : {n : Nat // e2154 = n} := by
  have h : e2154 = e2154 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2155 := tape.bill axis 1008296 624667 (P m2154.1) 272 589868 0x55adb6dad6aad6b6dad6aaaab5ad6b55555adb6dad6aad6b6db6b55556db5ad2aaaab5b6d35ad55ad4db5b6d6b556b5b6db5aaaaaad6db6d6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2155 : {n : Nat // e2155 = n} := by
  have h : e2155 = e2155 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2156 := tape.bill axis 1008296 589868 (P m2155.1) 275 560334 0x56b5b6db6dad555ad6db5ad55aab5adb6b5aaaaad6b6dad6aaaab5adb6dad55556b53e96b555b6db5ad6b5aaab5ad6ab5b6dbaad6b5aaab6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2156 : {n : Nat // e2156 = n} := by
  have h : e2156 = e2156 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2157 := tape.bill axis 1008296 560334 (P m2156.1) 275 522868 0x5556db6d6ab534d6ab5adb6b55adb6d555adb5aaab5ad6aad6b6d6aad6dad555ad6daaab5addaaab5b6e9ad6b5b6db5ad6b6db6b555b4db5aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2157 : {n : Nat // e2157 = n} := by
  have h : e2157 = e2157 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2158 := tape.bill axis 1008296 522868 (P m2157.1) 320 296639 0x5adb655f7abdddbbbaebaab5addbb7bdd5bb6b76db5d555ad6edddddd9bb6db6b5a8b5addbb76bbddeef77675d75556b6db6f6f77bbd9d9dddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2158 : {n : Nat // e2158 = n} := by
  have h : e2158 = e2158 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2159 := tape.bill axis 1008296 296639 (P m2158.1) 315 568928 0xb5ad6b5b69d3b57576e95b6db5aaab5bb76eeeeeaddb6ddad6aac6b6dab76aeecf56f6dafd6b5b6addddbb6d556da6ef77bbba6b55ade9edece false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2159 : {n : Nat // e2159 = n} := by
  have h : e2159 = e2159 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2160 := tape.bill axis 1008296 568928 (P m2159.1) 313 573535 0xdb6d5536dbdbb77776d6b5addbbbb3bb6d6b5ad6f6f47a7a6d555ad6f77bbdbddbaeab69b6f6f6addb76eaad6b76adededb6d55ad6f5badab6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2160 : {n : Nat // e2160 = n} := by
  have h : e2160 = e2160 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2161 := tape.bill axis 1008296 573535 (P m2160.1) 291 226345 0xb6adadb56adab6ad2b56d6daed5b5b56adadab6b6adb6d76b6adadadb76b6bb5dadab56ad5aed76b6b4bb6ed6adad6d76b6bb6d6daabb3b3556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2161 : {n : Nat // e2161 = n} := by
  have h : e2161 = e2161 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2162 := tape.bill axis 1008296 226345 (P m2161.1) 336 177367 0xf6eddef7b7b7b6dbb6d555addddd2f7bb9dddd5dbbaeb5add2dbdf76dbedf6da776ed6b6dbbbbddef7bef777bbbbbbb76b6dbb76eeecf77bbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2162 : {n : Nat // e2162 = n} := by
  have h : e2162 = e2162 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2163 := tape.bill axis 1008296 177367 (P m2162.1) 334 198240 0xbdef77bbbb75ad3d6baeef76db5ab76f774f76db5adeefbdef6dbadbb76eef4deecdaddbb7b6ddef76dad6f77b7776eedd6bbbdeeeeeddd75ae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2163 : {n : Nat // e2163 = n} := by
  have h : e2163 = e2163 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2164 := tape.bill axis 1008296 198240 (P m2163.1) 321 249372 0xbbddddb6ebad75ef7756ddbb6bddadbbdb5db5b5dbaebbbadaaed6deeeb6bbb5b77756bdd2d676b6f76edaed5baedee96d7776d76edadbddd76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2164 : {n : Nat // e2164 = n} := by
  have h : e2164 = e2164 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2165 := tape.bill axis 1008296 249372 (P m2164.1) 327 258322 0xb777eeeebdbb6d76d6dddb5edd6deeeebb6db5edb66fbb576ed2dbbdabb5775eddeeaebdbadbbbadaeeeb5ddad7757ab7aabddbb6bd6edabadd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2165 : {n : Nat // e2165 = n} := by
  have h : e2165 = e2165 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2166 := tape.bill axis 1008296 258322 (P m2165.1) 308 988315 0xb6badb6b76ed76dd357b6d776d76db6b776bbb6bdddaf7bb5eeed776d56edbbdaddaaad6b5badb6b6b56d4d6ea756eadab6adda9bb56dbab6ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2166 : {n : Nat // e2166 = n} := by
  have h : e2166 = e2166 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2167 := tape.bill axis 1008296 988315 (P m2166.1) 336 194492 0x6adbbbb554ddddb556b6db57def6d57ddded6deeeedaedf776dbbbdbaedfbddb5dbeef6ad77bbaad77bded1aef7bdddb7b6bdf75bd7b5abdddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2167 : {n : Nat // e2167 = n} := by
  have h : e2167 = e2167 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2168 := tape.bill axis 1008296 194492 (P m2167.1) 325 255359 0x5d777757b56ecb76eb77b5af6f5f776bbdb6fbbabbb6ded6d7b76f76ebddd763dadebbbdfeeeedbb6cdab6b56aaaab5aeeddeeaf7776d56dbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2168 : {n : Nat // e2168 = n} := by
  have h : e2168 = e2168 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2169 := tape.bill axis 1008296 255359 (P m2168.1) 331 719685 0xb6b5da7bdeeb76eedaed375baddb6ddbb6dbb5b76b6ead5bbb6db76755af776eedaad6ededdeef74edf4d6ef77ddef7b6bb7b7bb6eedef7bdba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2169 : {n : Nat // e2169 = n} := by
  have h : e2169 = e2169 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2170 := tape.bill axis 1008296 719685 (P m2169.1) 347 128511 0xdd6f5dafb7bdbddd777bbeeee5edef76f777565af6ef6f77775bbb6aebbd5bdddd776f67736ebbedef775ef776d75ef7a6df6f7beef6f6ededb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2170 : {n : Nat // e2170 = n} := by
  have h : e2170 = e2170 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2171 := tape.bill axis 1008296 128511 (P m2170.1) 340 30243 0xbbaf776f76f5ee7bd7b36dede6dbeef6ddaddbb777bb3befbed7ddbbdaff6eddd75d6eef7bbb6bddb76db775b79bb5bbbbb6bbbab77abbdedb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2171 : {n : Nat // e2171 = n} := by
  have h : e2171 = e2171 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2172 := tape.bill axis 1008296 30243 (P m2171.1) 4 131 0x3d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2172 : {n : Nat // e2172 = n} := by
  have h : e2172 = e2172 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f386 := Tape.Logged.note
  (Tape.paid_next m2153.2 (by decide +kernel)
  (Tape.paid_next m2154.2 (by decide +kernel)
  (Tape.paid_next m2155.2 (by decide +kernel)
  (Tape.paid_next m2156.2 (by decide +kernel)
  (Tape.paid_next m2157.2 (by decide +kernel)
  (Tape.paid_next m2158.2 (by decide +kernel)
  (Tape.paid_next m2159.2 (by decide +kernel)
  (Tape.paid_next m2160.2 (by decide +kernel)
  (Tape.paid_next m2161.2 (by decide +kernel)
  (Tape.paid_next m2162.2 (by decide +kernel)
  (Tape.paid_next m2163.2 (by decide +kernel)
  (Tape.paid_next m2164.2 (by decide +kernel)
  (Tape.paid_next m2165.2 (by decide +kernel)
  (Tape.paid_next m2166.2 (by decide +kernel)
  (Tape.paid_next m2167.2 (by decide +kernel)
  (Tape.paid_next m2168.2 (by decide +kernel)
  (Tape.paid_next m2169.2 (by decide +kernel)
  (Tape.paid_next m2170.2 (by decide +kernel)
  (Tape.paid_next m2171.2 (by decide +kernel)
  (Tape.paid_stop m2172.2 (by decide +kernel)))))))))))))))))))))

def e2173 := tape.bill axis 1008296 131 (sectionQ pool 6593 4) 25 9854 0xff6d6fef9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2173 : {n : Nat // e2173 = n} := by
  have h : e2173 = e2173 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f387 := Tape.Logged.note
  (Tape.paid_stop m2173.2 (by decide +kernel))

def e2174 := tape.bill axis 1008296 9854 (sectionQ pool 6597 1) 141 834455 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffff5b55555b555555556aaad555aaaaadaaad555aaad556d556aaad556aab6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2174 : {n : Nat // e2174 = n} := by
  have h : e2174 = e2174 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2175 := tape.bill axis 1008296 834455 (P m2174.1) 274 492844 0x5aaad555aaad5555aaad556aaab6aab555aaaadaaab55ad6db6d6aaad6db6d75aaa5adb6db6aaad6d36ddb6d6b5adb6eddbad7556b536dbaeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2175 : {n : Nat // e2175 = n} := by
  have h : e2175 = e2175 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2176 := tape.bill axis 1008296 492844 (P m2175.1) 297 431308 0xad6db6db6dad6b536db76ebaeaad6b6da6db5ad6b6db6ef6ddbb75d555ad6dbb76ed6aab69a6eddbaeaad6a6db6edad6aaad6eddbb76b5aad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2176 : {n : Nat // e2176 = n} := by
  have h : e2176 = e2176 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2177 := tape.bill axis 1008296 431308 (P m2176.1) 287 571036 0xb74eddbb76b55adb6e9dbb75d55ad6db76db5ad55ad6dbeadaad6b5ad6b55b6d56dad6b6d6b5ad6b5b6aadb55536ab5ad6b5ad6b5ad6b5ad6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2177 : {n : Nat // e2177 = n} := by
  have h : e2177 = e2177 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2178 := tape.bill axis 1008296 571036 (P m2177.1) 281 6299 0xb6aab6d556daaad6daadb6d6afdad6b6ab5ad6daab5aadaad6b55b55ad6b6daad6b5adb56dad6b5aadad4b5ad6b6ab6d6b5ad6b5b755b6d56af false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2178 : {n : Nat // e2178 = n} := by
  have h : e2178 = e2178 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2179 := tape.bill axis 1008296 6299 (P m2178.1) 288 536090 0xad6adb55ad56db55ad56db5adb5d6db55b6b5adbaadad6b6d6b6ed56d2d6b5aeb5b6adb6d6a5ad6b6eb5b6da96d56dad6ddaadb5adbb52dbad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2179 : {n : Nat // e2179 = n} := by
  have h : e2179 = e2179 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2180 := tape.bill axis 1008296 536090 (P m2179.1) 296 444711 0x6ead6b5d6daab6d6b6d6addb56b6d6b6eb56daad6baeb6eb56db6b56faeb5db56ed75ad356ed75adb5adb6b5b75adbb6addb75adbad6d5b56ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2180 : {n : Nat // e2180 = n} := by
  have h : e2180 = e2180 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2181 := tape.bill axis 1008296 444711 (P m2180.1) 313 447908 0x5ad4bad6d36b5b76d5adbaad7faaab5dddef7bbd5db76b5aab5577bbddeef6db6d6aaaf5d773bddededdb5ad555addbb7ab9bb6db6db5ad6a7a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2181 : {n : Nat // e2181 = n} := by
  have h : e2181 = e2181 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2182 := tape.bill axis 1008296 447908 (P m2181.1) 297 410346 0x5aeb6dadb56badadba9b6b5d6d6dd5bb5aedab5adb6dad75ab6eb69b56dad6db5adbab76dfb75b6ad356dab6eb6dadbb5aeda5ad5375b76daed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2182 : {n : Nat // e2182 = n} := by
  have h : e2182 = e2182 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2183 := tape.bill axis 1008296 410346 (P m2182.1) 284 393146 0xab6eb5dad6dab5ad6dbad76d5b75afad6b556b5aab5ab556ad5ab56ab56adab55b55ab6ab6aadaadaaadb56b5d6dbadb56d2b6d5b754eea4dd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2183 : {n : Nat // e2183 = n} := by
  have h : e2183 = e2183 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2184 := tape.bill axis 1008296 393146 (P m2183.1) 322 221295 0xdd2d75b5b6bdb75b775aeb54dadb75aedb5b75db6e76ed75b7b777bbdd6baebbddddbb6eb5bddf77776b5b76ededeeeeb5adeef7bddbb75adbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2184 : {n : Nat // e2184 = n} := by
  have h : e2184 = e2184 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2185 := tape.bill axis 1008296 221295 (P m2184.1) 336 267601 0xaddedef6f75d75aef7777adeef77bbbbb76bad6b7b7ddeeeeeeeef6f6f6b5ad6eef7bdf7bddddef6f6dadaafb6bb7bdd6d777b56bb76d6dedd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2185 : {n : Nat // e2185 = n} := by
  have h : e2185 = e2185 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2186 := tape.bill axis 1008296 267601 (P m2185.1) 330 259386 0x5dab75b76ef6bb7b776adedbdd5aeeeeb6bbbdbb7b7ad6b7dee9da6d6b7bbbdbb75b777777776d6d5bddcdceedbaededdbdb76eb5dbbef56ebb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2186 : {n : Nat // e2186 = n} := by
  have h : e2186 = e2186 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2187 := tape.bill axis 1008296 259386 (P m2186.1) 334 705074 0xb5b7bdd6d76adaed5dadb3ddddaeecd576edadbbdd9ab776eb5dbbb5a76dab7b6b5abd67bbbbbddef7bdeee5aeef6beeaaef75d6b5bdbbd9f77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2187 : {n : Nat // e2187 = n} := by
  have h : e2187 = e2187 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2188 := tape.bill axis 1008296 705074 (P m2187.1) 336 780394 0xdf7def7bbddddeef6f66eaeeed6aeddb6ef6f76bb76eddbbdb5bbdb5dbbb5a7bdb9a5eddbaedeed76eedeeadabddb55ddaf76adef6eddd55eda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2188 : {n : Nat // e2188 = n} := by
  have h : e2188 = e2188 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2189 := tape.bill axis 1008296 780394 (P m2188.1) 335 949833 0xedbbbaf7776eddbabba36deeeb6d5ddbdb7df7b6ef76baededef777bb6eeeb5d77bbefbdeeeedbb6baeeefbbedeead5b6edef6d6deabb76add5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2189 : {n : Nat // e2189 = n} := by
  have h : e2189 = e2189 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2190 := tape.bill axis 1008296 949833 (P m2189.1) 331 774277 0xdbb6dbabb6b6db7bd5b6aed6daded6daded55bddefbedddb776bb5bbdf7defbbbb6fbddd6deddddeefb577bb6eb5d7bbdf7d6fed6d6b6b6a6b4 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2190 : {n : Nat // e2190 = n} := by
  have h : e2190 = e2190 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2191 := tape.bill axis 1008296 774277 (P m2190.1) 334 660375 0xd6eadd4dab6adbadbbab6eeab6ed5bfbbdadaf77bbbaedef7bdb75b7bdf776ebaeefbdd2daefbddbdb6f77b56fb66d75ed8ddef7efbcef6edbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2191 : {n : Nat // e2191 = n} := by
  have h : e2191 = e2191 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2192 := tape.bill axis 1008296 660375 (P m2191.1) 337 173883 0xdbdb6b6ed8ddfbdf77edf777ddeedbadd6f77bbbb6d6aaab556ad6ad6eedbbd5ddd6d55d5d5daf55dbbbeef7bdfbbef77bbed6bb7b7bef7def6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2192 : {n : Nat // e2192 = n} := by
  have h : e2192 = e2192 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2193 := tape.bill axis 1008296 173883 (P m2192.1) 349 635791 0xfbdddddd75b7b7bdf7efb95ef775ef77babbb6d77abdf7bdfbbdeef7a759dcf77def7bbb6dedb75d55576dd7b7776ededddf6f76d9deeddeedb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2193 : {n : Nat // e2193 = n} := by
  have h : e2193 = e2193 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2194 := tape.bill axis 1008296 635791 (P m2193.1) 351 555008 0xeddf6ed76eef4db5dd6ef6f6f6f77defbbb6ebdbdefbb9b7576edeef77eddef7a6bbddf7d97bef777aed776bdaedbebab7bdf6cf6cdeb6fbbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2194 : {n : Nat // e2194 = n} := by
  have h : e2194 = e2194 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2195 := tape.bill axis 1008296 555008 (P m2194.1) 325 796323 0x1d1ba7776d4fbedef7bdb5defbdeef76b75b7def77ddeedeef5dbddeeef6f6dadfbb7b5aa56edbbabdddad6db77775bb776eedd5baad7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2195 : {n : Nat // e2195 = n} := by
  have h : e2195 = e2195 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f388 := Tape.Logged.note
  (Tape.paid_next m2174.2 (by decide +kernel)
  (Tape.paid_next m2175.2 (by decide +kernel)
  (Tape.paid_next m2176.2 (by decide +kernel)
  (Tape.paid_next m2177.2 (by decide +kernel)
  (Tape.paid_next m2178.2 (by decide +kernel)
  (Tape.paid_next m2179.2 (by decide +kernel)
  (Tape.paid_next m2180.2 (by decide +kernel)
  (Tape.paid_next m2181.2 (by decide +kernel)
  (Tape.paid_next m2182.2 (by decide +kernel)
  (Tape.paid_next m2183.2 (by decide +kernel)
  (Tape.paid_next m2184.2 (by decide +kernel)
  (Tape.paid_next m2185.2 (by decide +kernel)
  (Tape.paid_next m2186.2 (by decide +kernel)
  (Tape.paid_next m2187.2 (by decide +kernel)
  (Tape.paid_next m2188.2 (by decide +kernel)
  (Tape.paid_next m2189.2 (by decide +kernel)
  (Tape.paid_next m2190.2 (by decide +kernel)
  (Tape.paid_next m2191.2 (by decide +kernel)
  (Tape.paid_next m2192.2 (by decide +kernel)
  (Tape.paid_next m2193.2 (by decide +kernel)
  (Tape.paid_next m2194.2 (by decide +kernel)
  (Tape.paid_stop m2195.2 (by decide +kernel)))))))))))))))))))))))

def e2196 := tape.bill axis 1008296 796323 (sectionQ pool 6598 1) 65 38585 0xbb6edbdeeeeedd77aaab7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2196 : {n : Nat // e2196 = n} := by
  have h : e2196 = e2196 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f389 := Tape.Logged.note
  (Tape.paid_stop m2196.2 (by decide +kernel))

def e2197 := tape.bill axis 1008296 38585 (sectionQ pool 6599 1) 277 808032 0x7ddf7dfbf7befb77dfdfddeefefdf7ddef7f7c0000001aaaaaaaaaaaaaaaead5555555555555555555ad6db5b6d6b55555555555555555556b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2197 : {n : Nat // e2197 = n} := by
  have h : e2197 = e2197 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2198 := tape.bill axis 1008296 808032 (P m2197.1) 267 768010 0xb5adb6b5b5aaaaaaaaaaaaaaaafdf5b6db6dad5ad55aaaaaaaaaaaaad55ad6d6db6db6b5ab5aaaaaaaaaaaaaaaaaad6d6b6dadb6b5ab557aad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2198 : {n : Nat // e2198 = n} := by
  have h : e2198 = e2198 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2199 := tape.bill axis 1008296 768010 (P m2198.1) 262 779313 0xb6b6db6b556aaaaaaaaaaaaaaad6b6b5b6d6db5aab5555555555555556b5b5adb6b5b5aab55eff555555555556b6db6b5b5aaaaaaaaaaaaaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2199 : {n : Nat // e2199 = n} := by
  have h : e2199 = e2199 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2200 := tape.bill axis 1008296 779313 (P m2199.1) 249 934799 0xad6db6d6aa955555555555556b6db6db6d6aaeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555555555555555555aaaaaaaabdaaaaaaaaaaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2200 : {n : Nat // e2200 = n} := by
  have h : e2200 = e2200 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2201 := tape.bill axis 1008296 934799 (P m2200.1) 242 807049 0x5aaaaaaaaaaad6d55555555555b5555555555556d55555555555bf0000d56b6db6b5aaaaaaaaaaab5ad6aaaaaaaaaaad6b5aab555555555ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2201 : {n : Nat // e2201 = n} := by
  have h : e2201 = e2201 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2202 := tape.bill axis 1008296 807049 (P m2201.1) 264 661459 0x5b6b555555fdfefbdb5aaaaaaaab55555555aaaaaaab6aaaaaaab55555555aaaaaaaad5557dadad5555555aab5b6db5b5ad55aaaaaaab5b6d6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2202 : {n : Nat // e2202 = n} := by
  have h : e2202 = e2202 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2203 := tape.bill axis 1008296 661459 (P m2202.1) 262 723059 0x5ad6ad6aaaaaad6b6b5b6d7aaaaaad6dad5555555adb6dad6aaaaaaad6b5aaaaaaab5ad6aaaaaaad6eaaaad6b5ab5aaaaad6b6b5adad6aaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2203 : {n : Nat // e2203 = n} := by
  have h : e2203 = e2203 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2204 := tape.bill axis 1008296 723059 (P m2203.1) 212 552987 0xb6d6b5ab55555ad6d6b5aab555aaaaad6b6dad6aaaab5adb6b5aaaaaaab5ad6ad6aaaab5b6db5ad55556fbffffffffffffffffffffffffd5556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2204 : {n : Nat // e2204 = n} := by
  have h : e2204 = e2204 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2205 := tape.bill axis 1008296 552987 (P m2204.1) 264 892497 0x5b6d6db6db6dbb6b556aaaab5ab5ad16db6db6dbb75ad4aaaaa2c6d6b7eaad55556aaaadaaaaaaaaaaaaaaadaaaaaaaaaadaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2205 : {n : Nat // e2205 = n} := by
  have h : e2205 = e2205 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2206 := tape.bill axis 1008296 892497 (P m2205.1) 200 678708 0xaaaadaaaaab555556b555556aaaaad55555ab55555fbfffffffffffffffffffffff5555555555555555aaaaaaaab555555555555555555557ea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2206 : {n : Nat // e2206 = n} := by
  have h : e2206 = e2206 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2207 := tape.bill axis 1008296 678708 (P m2206.1) 270 917387 0x556b5ad55aab5adb6b5aaaaad6b6dad6aaaab5adb5b5aaaaad6fb5ad6aad6b5ad55556b5ad555adb6dad6aad6b5aaaaaad6b5aabfab6aaadaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2207 : {n : Nat // e2207 = n} := by
  have h : e2207 = e2207 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2208 := tape.bill axis 1008296 917387 (P m2207.1) 269 610644 0xaaaaaaaaab6aaad55555aaab6aaaad5556aaeb6db6db6d6aad55556b1b6db6dad6aaaab5adb6db6db6b5d55556db6b5aaab5b6d6db6d6aaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2208 : {n : Nat // e2208 = n} := by
  have h : e2208 = e2208 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2209 := tape.bill axis 1008296 610644 (P m2208.1) 276 826413 0xadb6dad555ad6db6db6b555635b6edb6d6aaad6db6d6b55555adb6dad6aad6b6db6b55555ad6db6df6ab5555ad5556aaaab5555ad555b5556b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2209 : {n : Nat // e2209 = n} := by
  have h : e2209 = e2209 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2210 := tape.bill axis 1008296 826413 (P m2209.1) 287 424921 0x5556aaaab55ed6b6db6dbaeb5556ad6b6db6db5aeaad6b6db6db5ad5aaab58dbeb556aaaab5b6db69b6eddb76eddbb5ab5aab5ab5adb6da6ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2210 : {n : Nat // e2210 = n} := by
  have h : e2210 = e2210 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2211 := tape.bill axis 1008296 424921 (P m2210.1) 248 622571 0x5ddddfe35adad6db76ed5bbb76ed6b55555a96d6db6db6eddbb76ed6aad55bffffffffffffffffffdf6db5ad555ad6b556b5b6b5556b6dad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2211 : {n : Nat // e2211 = n} := by
  have h : e2211 = e2211 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2212 := tape.bill axis 1008296 622571 (P m2211.1) 289 447313 0xad6db6d6b556b7dad6aad6b5ad55ad6db6d6aaad6b5aaab5b6daaaaadb56ebaeaaad6db6ddbaebaaab5b6d4db6d6aaad6db5b6db6dad6eedddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2212 : {n : Nat // e2212 = n} := by
  have h : e2212 = e2212 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2213 := tape.bill axis 1008296 447313 (P m2212.1) 241 807444 0xb75d55aaab5b6db76e93b76eddad555296969b6dd3b76ed7dffffffffffffffffffad5aad555aaad55ad56aab56ab555ab55ad56ad5ead556d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2213 : {n : Nat // e2213 = n} := by
  have h : e2213 = e2213 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2214 := tape.bill axis 1008296 807444 (P m2213.1) 271 584713 0x55aaadaaad556d556aab6aab555aaab5eb6d6aab6d555ad6b55ad6aab6daaad6b5aad6dad5f6b5ad556db6d6aab6db6b555b6d6b55adb6b5aad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2214 : {n : Nat // e2214 = n} := by
  have h : e2214 = e2214 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2215 := tape.bill axis 1008296 584713 (P m2214.1) 303 732156 0xb6dbd6b6d6ab5b6aaad6b5aad6db555ad6b55adb5556afb75576eddbbbbb6dad6aad6b6dadb6eddabb76f77bb76edb6bad5fbb75d555ad4db76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2215 : {n : Nat // e2215 = n} := by
  have h : e2215 = e2215 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2216 := tape.bill axis 1008296 732156 (P m2215.1) 297 369567 0xeddbb5ad555adb76eddb6b5556b6db7fdadb5556b5ad555b6b5aad6db5ad6b6db5556b6d7fdad55ad6db6ddbbbbbbb76b5ab5aab5a9a6eddbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2216 : {n : Nat // e2216 = n} := by
  have h : e2216 = e2216 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2217 := tape.bill axis 1008296 369567 (P m2216.1) 310 467190 0x5bddbb6bd5ad6db56edd9ddbb76eddbaeb556a5b6db6dbb76eddb76ed7eb5adb6dbb76ebaaab5b6db76edd75556b5b6ddbb76ed76d55ad6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2217 : {n : Nat // e2217 = n} := by
  have h : e2217 = e2217 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2218 := tape.bill axis 1008296 467190 (P m2217.1) 299 321795 0x5b5ad6b4db6ddbaaaa5b4ddb6d6b5a97b6b5ad6ab56ab5ad6b555b5aadb5ad6b55ab56d6db7b7b5777176edb6dad555ad6db76eddedeeeeeedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2218 : {n : Nat // e2218 = n} := by
  have h : e2218 = e2218 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2219 := tape.bill axis 1008296 321795 (P m2218.1) 288 832044 0xab6ddb6dad6ab4db6eddbad55529b76edd7556b5b6dbb75fab6b5ad6ab6b5ad6ab6ab5ad56daab6d6b5abab6b6ad5ab6b6b6ad5b555555556ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2219 : {n : Nat // e2219 = n} := by
  have h : e2219 = e2219 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2220 := tape.bill axis 1008296 832044 (P m2219.1) 297 318978 0xadadaf5adb6eddab76ed6aad6a6db6f6ed5adb6db5ad55adbab5ab5ad5ad55ad5ad55ad6d6b556b56b5b556b6ddbbb76eddb6ddad3556b5a6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2220 : {n : Nat // e2220 = n} := by
  have h : e2220 = e2220 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2221 := tape.bill axis 1008296 318978 (P m2220.1) 301 605668 0xbdbddddd5bb6d7b56daad6b5b6d6b5aadad6b5ad6ad54b5adbdbbbaeb556b5b6db76eddbb76e9d75556b76ed5ddcb5aab5ad6d56b5adad56b55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2221 : {n : Nat // e2221 = n} := by
  have h : e2221 = e2221 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2222 := tape.bill axis 1008296 605668 (P m2221.1) 304 533987 0xb5ad6b55b5ad3ed6a74edad556db76edad6aadb6eef6ed6ab5b6f6dbdbdbdd6eddbb5aaab5ad5bbbaabb76ed6aaad6bdaad4b5ad6b5d6b5d56d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2222 : {n : Nat // e2222 = n} := by
  have h : e2222 = e2222 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2223 := tape.bill axis 1008296 533987 (P m2222.1) 300 965119 0xb6adb76aad36ab5daddbb77b7b7bbbb76edb6b5d555adb65bb77bdaf7b7bb5ad6eddb5ad6a76d6b52db76d556b76db557faaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2223 : {n : Nat // e2223 = n} := by
  have h : e2223 = e2223 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2224 := tape.bill axis 1008296 965119 (P m2223.1) 26 955172 0x2aab5aab5ab5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2224 : {n : Nat // e2224 = n} := by
  have h : e2224 = e2224 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f390 := Tape.Logged.note
  (Tape.paid_next m2197.2 (by decide +kernel)
  (Tape.paid_next m2198.2 (by decide +kernel)
  (Tape.paid_next m2199.2 (by decide +kernel)
  (Tape.paid_next m2200.2 (by decide +kernel)
  (Tape.paid_next m2201.2 (by decide +kernel)
  (Tape.paid_next m2202.2 (by decide +kernel)
  (Tape.paid_next m2203.2 (by decide +kernel)
  (Tape.paid_next m2204.2 (by decide +kernel)
  (Tape.paid_next m2205.2 (by decide +kernel)
  (Tape.paid_next m2206.2 (by decide +kernel)
  (Tape.paid_next m2207.2 (by decide +kernel)
  (Tape.paid_next m2208.2 (by decide +kernel)
  (Tape.paid_next m2209.2 (by decide +kernel)
  (Tape.paid_next m2210.2 (by decide +kernel)
  (Tape.paid_next m2211.2 (by decide +kernel)
  (Tape.paid_next m2212.2 (by decide +kernel)
  (Tape.paid_next m2213.2 (by decide +kernel)
  (Tape.paid_next m2214.2 (by decide +kernel)
  (Tape.paid_next m2215.2 (by decide +kernel)
  (Tape.paid_next m2216.2 (by decide +kernel)
  (Tape.paid_next m2217.2 (by decide +kernel)
  (Tape.paid_next m2218.2 (by decide +kernel)
  (Tape.paid_next m2219.2 (by decide +kernel)
  (Tape.paid_next m2220.2 (by decide +kernel)
  (Tape.paid_next m2221.2 (by decide +kernel)
  (Tape.paid_next m2222.2 (by decide +kernel)
  (Tape.paid_next m2223.2 (by decide +kernel)
  (Tape.paid_stop m2224.2 (by decide +kernel)))))))))))))))))))))))))))))

def e2225 := tape.bill axis 1008296 955172 (sectionQ pool 6600 21) 283 586936 0x5b36fef6fbd55ad6b6ab5aab5ad6d56b55b5ad6aad6ab556b5aab55cb5ad556d6ab5aad5aad6b5ad556d6ab5ad6b5aadad55faad6daad6dad56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2225 : {n : Nat // e2225 = n} := by
  have h : e2225 = e2225 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2226 := tape.bill axis 1008296 586936 (P m2225.1) 274 571532 0xb5aad6b5ad6b5ad6b5ad56dad54db6af6ad6ad6aad6ad6aad55ad5ad55ad55aab5ad5a96adfad556b6aadb6aab6d56b6d554dad56dad56a6d56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2226 : {n : Nat // e2226 = n} := by
  have h : e2226 = e2226 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2227 := tape.bill axis 1008296 571532 (P m2226.1) 297 400948 0xa6d7ad6b5adb55b6d55b6d56b5aad6b5ad6b55ad6ab6db57d56b5b6db76eddbdb6d6b5556b6db4f6f6f6f6eddbaeaaad6b576eddbb76b5ad6b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2227 : {n : Nat // e2227 = n} := by
  have h : e2227 = e2227 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2228 := tape.bill axis 1008296 400948 (P m2227.1) 297 382005 0xdba76edaaaa5addbbbdbdbb6dad6b5b6eeedf6ab52d6b6d55ad4b5aab6d56b5ad6daa35aad6b5a6edd3b76b5ad6b7b76eddad56b6db7776b5aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2228 : {n : Nat // e2228 = n} := by
  have h : e2228 = e2228 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2229 := tape.bill axis 1008296 382005 (P m2228.1) 297 715836 0x55add3b7776adfaddb5aad376baaadb75d6b5add35ad6b76daaa9b6dd76bf6baadbb6adb6d46db6ab5b6ab5b6bad6b5d6b6d75aaf6ad5aaad5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2229 : {n : Nat // e2229 = n} := by
  have h : e2229 = e2229 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2230 := tape.bill axis 1008296 715836 (P m2229.1) 339 121364 0xb56ad5ab5b5b556ad5ab5555ab55addf6dbdef7efbeeefbfeef7bddbddf77bdf77bb6dd55ed56dd7bbdeb7df7eef7bf6fbf7d6ef7beddb5eb5b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2230 : {n : Nat // e2230 = n} := by
  have h : e2230 = e2230 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2231 := tape.bill axis 1008296 121364 (P m2230.1) 348 862870 0xbedbef7dedbbdf77dbef6dd5d4db6b7bdf7dddf7bd6fb77bedefdfbf7dcab5ad6afef76f76eeef7b6fbdeeefbbbf7bed5ba7d55b7776df6df6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2231 : {n : Nat // e2231 = n} := by
  have h : e2231 = e2231 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2232 := tape.bill axis 1008296 862870 (P m2231.1) 57 80907 0x37b6fdfbbbb6aaad6b6ed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2232 : {n : Nat // e2232 = n} := by
  have h : e2232 = e2232 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f391 := Tape.Logged.note
  (Tape.paid_next m2225.2 (by decide +kernel)
  (Tape.paid_next m2226.2 (by decide +kernel)
  (Tape.paid_next m2227.2 (by decide +kernel)
  (Tape.paid_next m2228.2 (by decide +kernel)
  (Tape.paid_next m2229.2 (by decide +kernel)
  (Tape.paid_next m2230.2 (by decide +kernel)
  (Tape.paid_next m2231.2 (by decide +kernel)
  (Tape.paid_stop m2232.2 (by decide +kernel)))))))))

def e2233 := tape.bill axis 1008296 80907 (sectionQ pool 6621 11) 360 225713 0x3bbbd77bdf7777bdf7bf6f77b75f7ef7dfbb6defdf77bf7df6fdf77beefdfbdeefdbdeefbbefefbf7aeddfbbbbbddbb7deeedefbdd5ef7bde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2233 : {n : Nat // e2233 = n} := by
  have h : e2233 = e2233 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2234 := tape.bill axis 1008296 225713 (P m2233.1) 329 1005972 0x7bf7edf7bdf7fbf77eeb77e7ef7bf7f77dfeefbdfaeeeefef7f7dfdf7f7efbf5efef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdfbeaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2234 : {n : Nat // e2234 = n} := by
  have h : e2234 = e2234 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2235 := tape.bill axis 1008296 1005972 (P m2234.1) 285 28607 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb6d55577fbfbf77e7bf7bbeefdddfbddfdefb7f7b7bbef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2235 : {n : Nat // e2235 = n} := by
  have h : e2235 = e2235 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2236 := tape.bill axis 1008296 28607 (P m2235.1) 80 857202 0x2eefdef7ef7bdb77ddddfbefdd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2236 : {n : Nat // e2236 = n} := by
  have h : e2236 = e2236 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f392 := Tape.Logged.note
  (Tape.paid_next m2233.2 (by decide +kernel)
  (Tape.paid_next m2234.2 (by decide +kernel)
  (Tape.paid_next m2235.2 (by decide +kernel)
  (Tape.paid_stop m2236.2 (by decide +kernel)))))

def e2237 := tape.bill axis 1008296 857202 (sectionQ pool 6632 7) 348 307659 0xed6d5adbabbbb7bbdddf6eeddbddeefbb6bf7b7bb5ddbb76eaa6ddbf7aaaab5fb7def7bbdf76fbbbef7df7bf77efbdedfbf77dfbef7eefbddf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2237 : {n : Nat // e2237 = n} := by
  have h : e2237 = e2237 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2238 := tape.bill axis 1008296 307659 (P m2237.1) 301 332186 0x1df77efdfbdeefbf7bbef76fbefdd6abdfdb5add5baeef76f6f7776deedeedbbdefbdedb755ebdbbbdc7bbbdbdeedeaaaaaad6ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2238 : {n : Nat // e2238 = n} := by
  have h : e2238 = e2238 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f393 := Tape.Logged.note
  (Tape.paid_next m2237.2 (by decide +kernel)
  (Tape.paid_stop m2238.2 (by decide +kernel)))

def e2239 := tape.bill axis 1008296 332186 (sectionQ pool 6639 1) 239 866153 0xdb59b5eaeeee6dededdeddbbbbddbaef7b775ef6eebdb9db6edbbaeeedbdcf5bd7df777bdddf7bbd5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2239 : {n : Nat // e2239 = n} := by
  have h : e2239 = e2239 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f394 := Tape.Logged.note
  (Tape.paid_stop m2239.2 (by decide +kernel))

def e2240 := tape.bill axis 1008296 866153 (sectionQ pool 6640 2) 272 821248 0x155aad6d6b5d2b6daaddb5aaebab56b5b7baaefaf6aedb52edef576ddadeddbbbb76eddb7bdbddbbddddbb69b7dbf6b5b7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2240 : {n : Nat // e2240 = n} := by
  have h : e2240 = e2240 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f395 := Tape.Logged.note
  (Tape.paid_stop m2240.2 (by decide +kernel))

def e2241 := tape.bill axis 1008296 821248 (sectionQ pool 6642 7) 304 737133 0xb5ab6d5b55b555b6db56d6d6dab56d6dad6b55dddab75aabad776aeba6eaddb7b756daabb6ddb6aeb76ef55db7b76cbafbaf5bddd7776d5b6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2241 : {n : Nat // e2241 = n} := by
  have h : e2241 = e2241 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2242 := tape.bill axis 1008296 737133 (P m2241.1) 327 194615 0xed6dbb75eaddb7bddddb6db77d6f76dbaddbdb6b7b56dd6edab5b6d56eddaeedb75bb75bbb5ee9b7dedb7bb6ddeed76ed7bb6b6eeddeed73bab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2242 : {n : Nat // e2242 = n} := by
  have h : e2242 = e2242 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2243 := tape.bill axis 1008296 194615 (P m2242.1) 336 894753 0xbb5bb76edef6ebdeeeddbb6d776bbb7ddb7bdabb76f6eeefbbb7b7abddeed6bb6ed7bbb76bbbd6ef7bbb76fbbaddef776edaeeb6f7b6db56ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2243 : {n : Nat // e2243 = n} := by
  have h : e2243 = e2243 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2244 := tape.bill axis 1008296 894753 (P m2243.1) 328 830806 0x6bdbbdaddef77db59abb6edaedbacf77bb76bb7b6ef5f7776bb7bb76b3bdb6ebddeedbaef7def6d777ddbb5b7576f76eeb5b6dad56db6f55ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2244 : {n : Nat // e2244 = n} := by
  have h : e2244 = e2244 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2245 := tape.bill axis 1008296 830806 (P m2244.1) 258 234447 0xb55555556b5ad6aaaaaaad6b5aaaaaaab5b6db555555556b5ad6aabad5555555ad6db5ad5555555ad6db5ad5555555adb6b5aaaaaaaaaad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2245 : {n : Nat // e2245 = n} := by
  have h : e2245 = e2245 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2246 := tape.bill axis 1008296 234447 (P m2245.1) 277 554432 0x75555a9b6b6da6b556aaaab5adb6db6d6956aaaaab5b6db6dad6ad6aaaab5b6db6db6b56b55555ad6db6db6b5b5aa8aaad6db6da6eddbad6aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2246 : {n : Nat // e2246 = n} := by
  have h : e2246 = e2246 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2247 := tape.bill axis 1008296 554432 (P m2246.1) 327 160323 0xab5b5adb6db7f76edb6eeeceb5edeeedd6ddbeeeed6ddbbbbadaecf6dd76ed9d36b59bd5eeedadf777b5d76edeedb5af55fb6ddad6b66f6f7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2247 : {n : Nat // e2247 = n} := by
  have h : e2247 = e2247 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2248 := tape.bill axis 1008296 160323 (P m2247.1) 270 31118 0xfbefbdf7b6abddf77b7bbddbb76b5d75deef7bddeefbbddeef76edeeaeedb6eddb6edef77bb557f55adbb76edd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2248 : {n : Nat // e2248 = n} := by
  have h : e2248 = e2248 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f396 := Tape.Logged.note
  (Tape.paid_next m2241.2 (by decide +kernel)
  (Tape.paid_next m2242.2 (by decide +kernel)
  (Tape.paid_next m2243.2 (by decide +kernel)
  (Tape.paid_next m2244.2 (by decide +kernel)
  (Tape.paid_next m2245.2 (by decide +kernel)
  (Tape.paid_next m2246.2 (by decide +kernel)
  (Tape.paid_next m2247.2 (by decide +kernel)
  (Tape.paid_stop m2248.2 (by decide +kernel)))))))))

def e2249 := tape.bill axis 1008296 31118 (sectionQ pool 6649 25) 360 37532 0x3dbf7f7bbf7bd777eef7f3f6f7bdef5bdbbef7bdbf7ef6b5abeaddeefbdddef7bdbef7777afbb7bbef77bbf6dfdbefdd9b7adef7eefbefbbbbf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2249 : {n : Nat // e2249 = n} := by
  have h : e2249 = e2249 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2250 := tape.bill axis 1008296 37532 (P m2249.1) 332 54983 0xbdd5f7d5eaedabeeedaaff7bb5f7adbdfbdeaef6f7bb5badea9eeef77bb76edad55ad6f6eddbbfb7b755557bb5d7bdddbb6ef7b7df7fffddbde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2250 : {n : Nat // e2250 = n} := by
  have h : e2250 = e2250 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2251 := tape.bill axis 1008296 54983 (P m2250.1) 110 781255 0x3fbfbf7def9f7dfeef7efbfdfdfdbebe7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2251 : {n : Nat // e2251 = n} := by
  have h : e2251 = e2251 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f397 := Tape.Logged.note
  (Tape.paid_next m2249.2 (by decide +kernel)
  (Tape.paid_next m2250.2 (by decide +kernel)
  (Tape.paid_stop m2251.2 (by decide +kernel))))

def e2252 := tape.bill axis 1008296 781255 (sectionQ pool 6674 18) 279 901509 0x6ad6d2bbdddbefbdf6f5e7eab5adadb6db6d6b56b55555555555557dfaaaab5adad6db5ad5aaaaaaaaaaaaabf5555555555556b5aaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2252 : {n : Nat // e2252 = n} := by
  have h : e2252 = e2252 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2253 := tape.bill axis 1008296 901509 (P m2252.1) 271 790171 0xaafbf3556b6db6b5ab55555555555555aab7df6b6db6b55555555555555ad6db5ad55bd555555555556b6db6b555555555577efd55555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2253 : {n : Nat // e2253 = n} := by
  have h : e2253 = e2253 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2254 := tape.bill axis 1008296 790171 (P m2253.1) 274 827861 0xb5b5b6db5ad5555555dfaaab5ad6b5555555555555ad6db6afdb6b5ab55555555555555ad5adb6b6fbeaaaaad55adad6db5b6d6b56aaaaaabdc false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2254 : {n : Nat // e2254 = n} := by
  have h : e2254 = e2254 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2255 := tape.bill axis 1008296 827861 (P m2254.1) 258 799066 0x555adb6dad55555555555556b5ad5bbd55aaaaaaaaad5555555556db5ad5555555556f7d55555555555555555555557aaaaaaaab5adb6b5aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2255 : {n : Nat // e2255 = n} := by
  have h : e2255 = e2255 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2256 := tape.bill axis 1008296 799066 (P m2255.1) 269 476958 0xaaaaafbd55555555adaaaaaaaaaadb55d555556b6b5b6db5ab5aaaaaaabf7aaaab6d55555555555b6d6aaadaab5b6d6b6dad55aaaaaaaaad5ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2256 : {n : Nat // e2256 = n} := by
  have h : e2256 = e2256 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2257 := tape.bill axis 1008296 476958 (P m2256.1) 272 695618 0x7aaab5aaaaaaaaaadad555555faaaaaab5adad6db5ad5aaaaaabbdfd5555556b5b6db5aaaaaaaaaaadefd6b555555555ad6b55555555fadb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2257 : {n : Nat // e2257 = n} := by
  have h : e2257 = e2257 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2258 := tape.bill axis 1008296 695618 (P m2257.1) 351 284201 0xab55555556aad6b6b5b6ef5ddef75efeefaf7eef7fbaefbf77bbbf7def7dead6df7d7bef7bbdf6fbb3bb7db7df7dfb9ef56defbefdddeef7dfb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2258 : {n : Nat // e2258 = n} := by
  have h : e2258 = e2258 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2259 := tape.bill axis 1008296 284201 (P m2258.1) 135 782030 0x3eef7bdefdbddef7ab6bf75b5eabb77aaedf7deddaaaa96d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2259 : {n : Nat // e2259 = n} := by
  have h : e2259 = e2259 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f398 := Tape.Logged.note
  (Tape.paid_next m2252.2 (by decide +kernel)
  (Tape.paid_next m2253.2 (by decide +kernel)
  (Tape.paid_next m2254.2 (by decide +kernel)
  (Tape.paid_next m2255.2 (by decide +kernel)
  (Tape.paid_next m2256.2 (by decide +kernel)
  (Tape.paid_next m2257.2 (by decide +kernel)
  (Tape.paid_next m2258.2 (by decide +kernel)
  (Tape.paid_stop m2259.2 (by decide +kernel)))))))))

def e2260 := tape.bill axis 1008296 782030 (sectionQ pool 6692 13) 329 105067 0x75b5daed7b6db77bbdedb6b76fbab76b6dd6ef777bdbbadde55555557ba6def7bbdaf776edbb5efbdfbbefb6bed5adbaed5f776dbbbddd7bbef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2260 : {n : Nat // e2260 = n} := by
  have h : e2260 = e2260 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2261 := tape.bill axis 1008296 105067 (P m2260.1) 240 50505 0x5ef5ed6ddbb75ddbafbded76b7755b6b5addb7eeed5bfbd5b6b76cf76ef6f776deebefbeeebbbbbbd5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2261 : {n : Nat // e2261 = n} := by
  have h : e2261 = e2261 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f399 := Tape.Logged.note
  (Tape.paid_next m2260.2 (by decide +kernel)
  (Tape.paid_stop m2261.2 (by decide +kernel)))

def e2262 := tape.bill axis 1008296 50505 (sectionQ pool 6705 7) 357 113130 0xfdedfbb3bb6bfbddefdbaf9efedf3fbb7bd7def7bb76f7bba6f776f6edb76debb7b5daeaeeb6eeddb7fb7dbdd7bed6fbbbddef7bdd9ed7defbc false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2262 : {n : Nat // e2262 = n} := by
  have h : e2262 = e2262 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2263 := tape.bill axis 1008296 113130 (P m2262.1) 206 43721 0x3bf7ddddbbdbeeeed5efeb77776f6f6edf5ddddbdefbbbadf77dbbbedeeeeedb6dbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2263 : {n : Nat // e2263 = n} := by
  have h : e2263 = e2263 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f400 := Tape.Logged.note
  (Tape.paid_next m2262.2 (by decide +kernel)
  (Tape.paid_stop m2263.2 (by decide +kernel)))

def e2264 := tape.bill axis 1008296 43721 (sectionQ pool 6712 6) 360 158833 0xfbfbbeeef7bef77f7df7bdef6dbdf77ef7beefbf7deff7bdfbdfbefef6eafbddddddfbb76eedbb5b7b7bbbef577bddddefbefbcfdddb7b76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2264 : {n : Nat // e2264 = n} := by
  have h : e2264 = e2264 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2265 := tape.bill axis 1008296 158833 (P m2264.1) 260 766592 0x39f79edd6abb4db76ebdbb6f7bbb5dddedd9eedda6eaeddefbd76dbfdffadad6db6dbb6d2edbab6db6f699eb776d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2265 : {n : Nat // e2265 = n} := by
  have h : e2265 = e2265 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f401 := Tape.Logged.note
  (Tape.paid_next m2264.2 (by decide +kernel)
  (Tape.paid_stop m2265.2 (by decide +kernel)))

def e2266 := tape.bill axis 1008296 766592 (sectionQ pool 6718 2) 277 403098 0x36d55b6d6dab6d6add775bd5abdbbaddedb65dabbb77ab756aad56d4ad5daaedb6ad2eb75edadeddbbb5b7bdbedd6dddab755d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2266 : {n : Nat // e2266 = n} := by
  have h : e2266 = e2266 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f402 := Tape.Logged.note
  (Tape.paid_stop m2266.2 (by decide +kernel))

def e2267 := tape.bill axis 1008296 403098 (sectionQ pool 6720 5) 302 639685 0x5b5dab6eadb6eee9deb6adeedd6b7db75db5b76ddbed5b76edbed7bdbbda9af7dfffff555555b6dadb6d55b6b6d76edb6b6eaeb75dd76dddbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2267 : {n : Nat // e2267 = n} := by
  have h : e2267 = e2267 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2268 := tape.bill axis 1008296 639685 (P m2267.1) 239 938429 0xaad7efbe0000000d55555555555555555555557beaaaaaaaaadb6d6aaaaaaaaaaaaaaaaaab6d6b5555555555555556eb55555555555555556d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2268 : {n : Nat // e2268 = n} := by
  have h : e2268 = e2268 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2269 := tape.bill axis 1008296 938429 (P m2268.1) 263 803184 0xaaaaaaaaaaaaaaaad6b5555555555577f5ab5adad6db6d96db6d96db6d6d6b56b56aaaaaaaaaaaaaaad55ad5adb56db6d6b5555555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2269 : {n : Nat // e2269 = n} := by
  have h : e2269 = e2269 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2270 := tape.bill axis 1008296 803184 (P m2269.1) 198 987955 0x556b6db6b5b5aaaaaaaaaaaaaaab5f55555555ad5adb6b6dadb6b6dad5ad55aaaaaaaaaaaaad6ad6b6b6fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2270 : {n : Nat // e2270 = n} := by
  have h : e2270 = e2270 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f403 := Tape.Logged.note
  (Tape.paid_next m2267.2 (by decide +kernel)
  (Tape.paid_next m2268.2 (by decide +kernel)
  (Tape.paid_next m2269.2 (by decide +kernel)
  (Tape.paid_stop m2270.2 (by decide +kernel)))))

def e2271 := tape.bill axis 1008296 987955 (sectionQ pool 6725 9) 274 161255 0x7fffffaaaaaad6adb6daad5b5aed56dadaaab7b5be7fdffffeaad55aadad55b5adb6d2d55adadaab56f76df7bdfbefbdfded7bdbb7dd6d7beed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2271 : {n : Nat // e2271 = n} := by
  have h : e2271 = e2271 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2272 := tape.bill axis 1008296 161255 (P m2271.1) 340 211586 0x5fb6ed7bdd6ef76d7dff7b36daebbdeacbbeddddd9b6d6b66f6f7bdddd6caddddad6ddbdddddebb77bdbb75ad77bbbb76eb6b76f77bbddbad6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2272 : {n : Nat // e2272 = n} := by
  have h : e2272 = e2272 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2273 := tape.bill axis 1008296 211586 (P m2272.1) 323 349281 0x5af7bbbb6d76bab6db7576db6aedb6d5b6d775b6d76daad57fb6db7b76f6dbb76d6b5deeeddbb5db6edaef77ddbb6ad5d76db5db6daadb6bb5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2273 : {n : Nat // e2273 = n} := by
  have h : e2273 = e2273 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2274 := tape.bill axis 1008296 349281 (P m2273.1) 324 462228 0xb576e975b6ea9b6b7d55b6daaadb6d5555b6d6db6db6dddb6abfbbbdef7bb6b5aebbdef776eeb5af59ef77bbb6daedd6bbb7bbb76b6f6eef76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2274 : {n : Nat // e2274 = n} := by
  have h : e2274 = e2274 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2275 := tape.bill axis 1008296 462228 (P m2274.1) 214 15695 0xda5bddde9bad75dded9aededbdd5b56d76eed6ddedadbb6bb7775daf6eb5db7aaaab555556bebd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2275 : {n : Nat // e2275 = n} := by
  have h : e2275 = e2275 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f404 := Tape.Logged.note
  (Tape.paid_next m2271.2 (by decide +kernel)
  (Tape.paid_next m2272.2 (by decide +kernel)
  (Tape.paid_next m2273.2 (by decide +kernel)
  (Tape.paid_next m2274.2 (by decide +kernel)
  (Tape.paid_stop m2275.2 (by decide +kernel))))))

def e2276 := tape.bill axis 1008296 15695 (sectionQ pool 6734 23) 265 679217 0xf6db5adad6ad55aaaaaaaaaaaaaaab5ab5b6d6db5b6db6dad5ad5ad555555555555555516ad6b6b5b5b6db6db6db5b6d6ad6aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2276 : {n : Nat // e2276 = n} := by
  have h : e2276 = e2276 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2277 := tape.bill axis 1008296 679217 (P m2276.1) 249 890095 0x555ab5adad6f95ad6b5555555555556b5aaaaaaaaaaaaaad6d55555555555556b6d6aaaaaaaaaaaaadb6b55555555555556db6aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2277 : {n : Nat // e2277 = n} := by
  have h : e2277 = e2277 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2278 := tape.bill axis 1008296 890095 (P m2277.1) 253 14749 0x2d6b5baaaab5ad6aaaaaaaaaaaad6b5aaaaaaaaaaab5b6b555555555556b5b6aaaaaaaaaaaaadb6dad55555555555ad6dad55555555557befe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2278 : {n : Nat // e2278 = n} := by
  have h : e2278 = e2278 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2279 := tape.bill axis 1008296 14749 (P m2278.1) 169 749554 0x7fffffffffffffffffffffffffffffffffffffffffd6aaaaaaad6b5aaaaaaab5b6db5ad5555555ad6b55555556b6db6b5aaaaaab5ad6b56aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2279 : {n : Nat // e2279 = n} := by
  have h : e2279 = e2279 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2280 := tape.bill axis 1008296 749554 (P m2279.1) 204 884850 0xb5adb6b5aab55555ac001ffffffffffffffffffffffffffff5555555555555fabb77dbbfbbddefdd6fffffffffefadeef76edd6ddbdb9df77bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2280 : {n : Nat // e2280 = n} := by
  have h : e2280 = e2280 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2281 := tape.bill axis 1008296 884850 (P m2280.1) 337 144954 0xdd6bd77bef774f7776baf6bbdef7b5ef7bddef7bb76dbb76edadb76edd9dcadddb5d6da4ad6d756edaeab6ead35bb5b75d6b5deeeaeef6f6edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2281 : {n : Nat // e2281 = n} := by
  have h : e2281 = e2281 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2282 := tape.bill axis 1008296 144954 (P m2281.1) 331 702717 0xb6ad77bbbef7daf75daeddaaeeadaab7bb5dbbb5b77b5daeedfdbb7dbbdb5ab6bbded5bab5daf7bbbb6adab56dbb6edb6daedb6dbad5adaeeb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2282 : {n : Nat // e2282 = n} := by
  have h : e2282 = e2282 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2283 := tape.bill axis 1008296 702717 (P m2282.1) 338 42265 0x36f775aedddef77774ddb3bad65ddef6d6eeebf76f756bb76aedf6ddb76ee976ed9dd75af7bbddef75ad76ee6deeeeeeeedbabaefbbbbbb75d3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2283 : {n : Nat // e2283 = n} := by
  have h : e2283 = e2283 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2284 := tape.bill axis 1008296 42265 (P m2283.1) 297 291214 0x9fe75d6b5adbaad6edb556db75ad6db6bad6dbb6b5b6dd75d6b76ad56dbb75d6b5bb6daad6db76eaa6ddbad6a5bb76d6b5adb6daabbb5aeaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2284 : {n : Nat // e2284 = n} := by
  have h : e2284 = e2284 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2285 := tape.bill axis 1008296 291214 (P m2284.1) 309 634438 0x5bb777576777776ed6b5ad6edd55dddbb6db75ad6b6db76eddb6db5ad6b76eddddbb76eb5d55b6b74eddbb6edb5ad6b56f756ad5ab5b5b56ad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2285 : {n : Nat // e2285 = n} := by
  have h : e2285 = e2285 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2286 := tape.bill axis 1008296 634438 (P m2285.1) 299 810017 0xaab6b6b6b56ad5adad5ab56b6f5ad6eddbbddeef6f69b6db5ab5ad6eddeef77bbddeeddbb6d5ad6afab555ab5b56b56ad6b56b5ab5aaaaaab6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2286 : {n : Nat // e2286 = n} := by
  have h : e2286 = e2286 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2287 := tape.bill axis 1008296 810017 (P m2286.1) 322 392964 0xb5557ad6f6ef77777776ebaad6dbbddeef6f6f6edad6b5bb76eeeceddbb6bbbaeb5ad6eddddddb6d6b5ad6ededededb6dad6b5bb76f6f6fdad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2287 : {n : Nat // e2287 = n} := by
  have h : e2287 = e2287 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2288 := tape.bill axis 1008296 392964 (P m2287.1) 327 688122 0x7b7abdbdb6d6b5ad6edcef6f6db6ebad6b7b7b7b7b6ddb556fdb7dbfbf7eefbf7bbddfd7bfff5bed6eef7f7bbef7fbdbbbbb5abdb556aad55aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2288 : {n : Nat // e2288 = n} := by
  have h : e2288 = e2288 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2289 := tape.bill axis 1008296 688122 (P m2288.1) 44 4798 0x16ad6ad6b6b5ab5b5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2289 : {n : Nat // e2289 = n} := by
  have h : e2289 = e2289 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f405 := Tape.Logged.note
  (Tape.paid_next m2276.2 (by decide +kernel)
  (Tape.paid_next m2277.2 (by decide +kernel)
  (Tape.paid_next m2278.2 (by decide +kernel)
  (Tape.paid_next m2279.2 (by decide +kernel)
  (Tape.paid_next m2280.2 (by decide +kernel)
  (Tape.paid_next m2281.2 (by decide +kernel)
  (Tape.paid_next m2282.2 (by decide +kernel)
  (Tape.paid_next m2283.2 (by decide +kernel)
  (Tape.paid_next m2284.2 (by decide +kernel)
  (Tape.paid_next m2285.2 (by decide +kernel)
  (Tape.paid_next m2286.2 (by decide +kernel)
  (Tape.paid_next m2287.2 (by decide +kernel)
  (Tape.paid_next m2288.2 (by decide +kernel)
  (Tape.paid_stop m2289.2 (by decide +kernel)))))))))))))))

def e2290 := tape.bill axis 1008296 4798 (sectionQ pool 6757 32) 306 516078 0xdd6ab7696ddb76addb7ad6bdbad6ddbad6dddafaadb55556dadb55555555555555576d35ad76ef7bbb6daeb5adbbbb3b76d75ad77bbedbb7b76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2290 : {n : Nat // e2290 = n} := by
  have h : e2290 = e2290 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2291 := tape.bill axis 1008296 516078 (P m2290.1) 323 19716 0xeb5bb774b5a976ad9d5bb7b76eab5bb7eddbddeeeddbaeab5bdbb7777777776ebaabb76f7bdad6baabbbbbad6b7777b76b5ad5bddddb5b5bb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2291 : {n : Nat // e2291 = n} := by
  have h : e2291 = e2291 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2292 := tape.bill axis 1008296 19716 (P m2291.1) 321 5579 0xbda775b775b76b5d5ad6bb6ebb6eb6d5aeb56feaedd9d9ddddad6b5b7777bbbbab6db6b76eddded7b6b6f6eb5b7b6badbb4b6b5bb7b56f6ddb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2292 : {n : Nat // e2292 = n} := by
  have h : e2292 = e2292 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2293 := tape.bill axis 1008296 5579 (P m2292.1) 342 873764 0xafedb5aebd767777767777776eeed6b5addbbddf776ded2d5bb776addbbb5dadded6ba7776d6d5bb7ab5b7bf7ef7aaf7ef5efefdf7f7de73eee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2293 : {n : Nat // e2293 = n} := by
  have h : e2293 = e2293 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2294 := tape.bill axis 1008296 873764 (P m2293.1) 298 449926 0x6d6b5ef7ed6b55555ad6db4d5ab76eeddad6aaad6d35b6d5bb76edddbb5ad55addbb6b5d55ad6db6db6b5aab5adb6db6d6b5556b6db6edad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2294 : {n : Nat // e2294 = n} := by
  have h : e2294 = e2294 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2295 := tape.bill axis 1008296 449926 (P m2294.1) 290 633284 0xadf6eeddbb5aaab5b69b69b6eddbb76b56b5556b6db6f6f6f77bb76ed6aadf556ab6ab556b55b5ad55ad55ad6ad56aaad56d56b55b2aadb6aad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2295 : {n : Nat // e2295 = n} := by
  have h : e2295 = e2295 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2296 := tape.bill axis 1008296 633284 (P m2295.1) 285 500872 0x5b55b6b55ad6ab5ad6b5ad6ab6d6b5ad6ab5afb6ab5ad6ab5ad6b5b6b55adb5556da6ab5ad6ab5b6b5557f6b536dbaeb5adb76ebad6b6daeb55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2296 : {n : Nat // e2296 = n} := by
  have h : e2296 = e2296 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2297 := tape.bill axis 1008296 500872 (P m2296.1) 293 464160 0x56d3aebaadb6dad7556da77dad569b6ab5ad6b5ad6b5addad6b6d6ab5b6aaadb6aad55f6dbb75d6b536db5d755b6db6daaadb6ddb5aad6b76eb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2297 : {n : Nat // e2297 = n} := by
  have h : e2297 = e2297 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2298 := tape.bill axis 1008296 464160 (P m2297.1) 265 828376 0xaeab6fb5aadb5aadb6aadb6ab5b6ab5b6aab6d6ab6d6ab6d6be0ffffffffaaaaaaaaaaaaaaab7db6dad7556b5bb76eeeeddab5aab5ad6db76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2298 : {n : Nat // e2298 = n} := by
  have h : e2298 = e2298 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2299 := tape.bill axis 1008296 828376 (P m2298.1) 335 960018 0xd5ddddbb6db6b576ddeedd374adb6e9dbb76b5aaaa53a76eeaddb6d6baab7ddf7ddbefdf7f7bbdeeedbdf7bef6deefbf7df7efbf75555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2299 : {n : Nat // e2299 = n} := by
  have h : e2299 = e2299 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2300 := tape.bill axis 1008296 960018 (P m2299.1) 261 954122 0xb6d6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6d555555555555555555555555555555556daaaaaaaaaaaaaaaaaaaaaafbdee8dabfaef7b5776fef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2300 : {n : Nat // e2300 = n} := by
  have h : e2300 = e2300 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2301 := tape.bill axis 1008296 954122 (P m2300.1) 348 20265 0x1bddf6f7e77776cdddef7eef773dfdfbdbbeadd6eddb75bb6edd5567bdf77db7bf7dfbdf7dd6eddb6f777576f7bddeff5efbcf7ad6bf3bbdfd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2301 : {n : Nat // e2301 = n} := by
  have h : e2301 = e2301 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f406 := Tape.Logged.note
  (Tape.paid_next m2290.2 (by decide +kernel)
  (Tape.paid_next m2291.2 (by decide +kernel)
  (Tape.paid_next m2292.2 (by decide +kernel)
  (Tape.paid_next m2293.2 (by decide +kernel)
  (Tape.paid_next m2294.2 (by decide +kernel)
  (Tape.paid_next m2295.2 (by decide +kernel)
  (Tape.paid_next m2296.2 (by decide +kernel)
  (Tape.paid_next m2297.2 (by decide +kernel)
  (Tape.paid_next m2298.2 (by decide +kernel)
  (Tape.paid_next m2299.2 (by decide +kernel)
  (Tape.paid_next m2300.2 (by decide +kernel)
  (Tape.paid_stop m2301.2 (by decide +kernel)))))))))))))

def e2302 := tape.bill axis 1008296 20265 (sectionQ pool 6789 12) 267 952463 0xef7bf3efbfddadb6b5aaaaaaaaaaaaaaaaaaaaaaaaab5b6d6b55555555555555555555555555ad6db555555555557efbfb6aaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2302 : {n : Nat // e2302 = n} := by
  have h : e2302 = e2302 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2303 := tape.bill axis 1008296 952463 (P m2302.1) 242 948174 0xaaab5555555555555555555555b6b55555555555555555556b6aaaadf6f5555555555555b6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2303 : {n : Nat // e2303 = n} := by
  have h : e2303 = e2303 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2304 := tape.bill axis 1008296 948174 (P m2303.1) 301 741908 0xaaaaaaaadafdccb6d6baafe95daeeebb6ebbdf7f7bfbf77dddbbd6b6ab556aad6aad6b556b556b5aab6d6b556a5bb6dad56b6d3a76d6b556db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2304 : {n : Nat // e2304 = n} := by
  have h : e2304 = e2304 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2305 := tape.bill axis 1008296 741908 (P m2304.1) 294 412217 0x76ebf556d6b5ad56d355ad6b5ad56ad56b5aadb6eddbb76ad6aaad69b6ddba76edb6dad55bd6b5ad6ab5aaadad55b5aad6b55ad6bda76eddbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2305 : {n : Nat // e2305 = n} := by
  have h : e2305 = e2305 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2306 := tape.bill axis 1008296 412217 (P m2305.1) 285 676716 0x5556da6ddbb76ed6b5adb6dbb76ed55555555555aaaaaaaaad55557f69b6ddad6b5b6d36db6b5ad6db6dbb5ad57fb55ad5ad6b6ab5aab5adad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2306 : {n : Nat // e2306 = n} := by
  have h : e2306 = e2306 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2307 := tape.bill axis 1008296 676716 (P m2306.1) 297 492265 0xb556b5afbb76dad55ad6db4ddbb76ed6b556b5b6db57ad55aab556ad6b6b5b5adad6d6b56df5ad6b5ad6b6d6ab136aaa6daaadb6d7dadd3b776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2307 : {n : Nat // e2307 = n} := by
  have h : e2307 = e2307 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2308 := tape.bill axis 1008296 492265 (P m2307.1) 295 380850 0x76eddb4ddaeaaad6db6dededddddbb5f5555555ad6aaaaaaaaaaaaaabd56b6db556db75d6a5bb5aada6daaaddeaaad6edd3b76ed6aaadb74edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2308 : {n : Nat // e2308 = n} := by
  have h : e2308 = e2308 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2309 := tape.bill axis 1008296 380850 (P m2308.1) 291 793045 0xb6daeb5adb5555555ab56d6d5ab56d6d5ab5dfaddad56b76aab6db6ab5b6b5ad6dadabe56b6aaad5b75f77cff5555ad5ad6db5adad6aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2309 : {n : Nat // e2309 = n} := by
  have h : e2309 = e2309 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2310 := tape.bill axis 1008296 793045 (P m2309.1) 254 771022 0x55555ad5ad6db5ad5aaaaaaaaaaaaaaaab5b6db5b6d6aaaaaaaaaaaaaaad6b6b5b6d6b56b5555555555555556b5b5b6db5ab5aaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2310 : {n : Nat // e2310 = n} := by
  have h : e2310 = e2310 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2311 := tape.bill axis 1008296 771022 (P m2310.1) 260 749646 0xab5adad6db5ad5aaaaaaaaaaaaaad6ad6db6db6dadad6aaaaaaaaaaaaaaad6b6b6db6b5b5aaaaaaaaaaaaaaaab56b5b6db6dad6d6aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2311 : {n : Nat // e2311 = n} := by
  have h : e2311 = e2311 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2312 := tape.bill axis 1008296 749646 (P m2311.1) 263 730783 0xaaab556b6dadb6b5b5ad5aaaaaaaaaaaaaad6ad6db5b6d6b6b5ab55555555555555aab5b5adb6b6dad6ad55555555555556aad6d6b6dadb6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2312 : {n : Nat // e2312 = n} := by
  have h : e2312 = e2312 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2313 := tape.bill axis 1008296 730783 (P m2312.1) 261 714126 0x56aad55aaaaaaaaaaab56b5b5adb6b6dad5ad55aaaaaaaaaaaaad6b6b5b6db6dadad6ad6aaaaaaaaaaaab556b56b6dadb6db6d6b6b556aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2313 : {n : Nat // e2313 = n} := by
  have h : e2313 = e2313 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2314 := tape.bill axis 1008296 714126 (P m2313.1) 262 697552 0xaaaaaaab56b5b5adb6db6d6d6b56b5555555555555556b56b6dadb6db6d6b6b556aaaaaaaaaaaaaaad6ad6db5b6db6dad6d6b56aaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2314 : {n : Nat // e2314 = n} := by
  have h : e2314 = e2314 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2315 := tape.bill axis 1008296 697552 (P m2314.1) 265 680656 0xaaaad6d6b6b6db6db6d6d6b56aaaaaaaaaaaaaaaad5ad6d6b6db6db6dad6ad6ad5555555515555555adad6db5b6db6db6d6b56b56aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2315 : {n : Nat // e2315 = n} := by
  have h : e2315 = e2315 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2316 := tape.bill axis 1008296 680656 (P m2315.1) 272 666548 0xaaaa556b6b5b6db6db6db6dad6d6aad555554555555555ad5ad6d6db6db6db6d6db5ab5aab5554555555555aab5adadb6b69b6db6db6b6b5ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2316 : {n : Nat // e2316 = n} := by
  have h : e2316 = e2316 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2317 := tape.bill axis 1008296 666548 (P m2316.1) 57 7659 0xaaaaaaaaaaaa2aab56b5b5adbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2317 : {n : Nat // e2317 = n} := by
  have h : e2317 = e2317 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f407 := Tape.Logged.note
  (Tape.paid_next m2302.2 (by decide +kernel)
  (Tape.paid_next m2303.2 (by decide +kernel)
  (Tape.paid_next m2304.2 (by decide +kernel)
  (Tape.paid_next m2305.2 (by decide +kernel)
  (Tape.paid_next m2306.2 (by decide +kernel)
  (Tape.paid_next m2307.2 (by decide +kernel)
  (Tape.paid_next m2308.2 (by decide +kernel)
  (Tape.paid_next m2309.2 (by decide +kernel)
  (Tape.paid_next m2310.2 (by decide +kernel)
  (Tape.paid_next m2311.2 (by decide +kernel)
  (Tape.paid_next m2312.2 (by decide +kernel)
  (Tape.paid_next m2313.2 (by decide +kernel)
  (Tape.paid_next m2314.2 (by decide +kernel)
  (Tape.paid_next m2315.2 (by decide +kernel)
  (Tape.paid_next m2316.2 (by decide +kernel)
  (Tape.paid_stop m2317.2 (by decide +kernel)))))))))))))))))

def a489 := [R m2152.1,R m2151.1,R m2150.1,R m2172.1,R m2171.1]

def b489 := (U a489).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c489 : {n : Nat // b489 = n} := by
  have h : b489 = b489 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g489 := Sparse.Dispatch.restored c489.2 (by decide +kernel)

def a490 := [R m2170.1,R m2169.1,R m2168.1,R m2167.1]

def b490 := (U a490).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c490 : {n : Nat // b490 = n} := by
  have h : b490 = b490 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g490 := Sparse.Dispatch.restored c490.2 (by decide +kernel)

def a491 := [R m2166.1,R m2165.1,R m2164.1,R m2163.1]

def b491 := (U a491).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c491 : {n : Nat // b491 = n} := by
  have h : b491 = b491 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g491 := Sparse.Dispatch.restored c491.2 (by decide +kernel)

def a492 := [R m2162.1,R m2161.1,R m2160.1,R m2159.1]

def b492 := (U a492).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c492 : {n : Nat // b492 = n} := by
  have h : b492 = b492 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g492 := Sparse.Dispatch.restored c492.2 (by decide +kernel)

def a493 := [R m2158.1,R m2157.1,R m2156.1,R m2155.1]

def b493 := (U a493).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c493 : {n : Nat // b493 = n} := by
  have h : b493 = b493 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g493 := Sparse.Dispatch.restored c493.2 (by decide +kernel)

def a494 := [R m2154.1,R m2153.1,R m2173.1,R m2195.1,R m2194.1]

def b494 := (U a494).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c494 : {n : Nat // b494 = n} := by
  have h : b494 = b494 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g494 := Sparse.Dispatch.restored c494.2 (by decide +kernel)

def a495 := [R m2193.1,R m2192.1,R m2191.1,R m2190.1]

def b495 := (U a495).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c495 : {n : Nat // b495 = n} := by
  have h : b495 = b495 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g495 := Sparse.Dispatch.restored c495.2 (by decide +kernel)

def a496 := [R m2189.1,R m2188.1,R m2187.1,R m2186.1]

def b496 := (U a496).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c496 : {n : Nat // b496 = n} := by
  have h : b496 = b496 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g496 := Sparse.Dispatch.restored c496.2 (by decide +kernel)

def a497 := [R m2185.1,R m2184.1,R m2183.1,R m2182.1]

def b497 := (U a497).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c497 : {n : Nat // b497 = n} := by
  have h : b497 = b497 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g497 := Sparse.Dispatch.restored c497.2 (by decide +kernel)

def a498 := [R m2181.1,R m2180.1,R m2179.1,R m2178.1]

def b498 := (U a498).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c498 : {n : Nat // b498 = n} := by
  have h : b498 = b498 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g498 := Sparse.Dispatch.restored c498.2 (by decide +kernel)

def a499 := [R m2177.1,R m2176.1,R m2175.1,R m2174.1,R m2196.1,R m2224.1]

def b499 := (U a499).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c499 : {n : Nat // b499 = n} := by
  have h : b499 = b499 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g499 := Sparse.Dispatch.restored c499.2 (by decide +kernel)

def a500 := [R m2223.1,R m2222.1,R m2221.1,R m2220.1]

def b500 := (U a500).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c500 : {n : Nat // b500 = n} := by
  have h : b500 = b500 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g500 := Sparse.Dispatch.restored c500.2 (by decide +kernel)

def a501 := [R m2219.1,R m2218.1,R m2217.1,R m2216.1]

def b501 := (U a501).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c501 : {n : Nat // b501 = n} := by
  have h : b501 = b501 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g501 := Sparse.Dispatch.restored c501.2 (by decide +kernel)

def a502 := [R m2215.1,R m2214.1,R m2213.1,R m2212.1]

def b502 := (U a502).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c502 : {n : Nat // b502 = n} := by
  have h : b502 = b502 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g502 := Sparse.Dispatch.restored c502.2 (by decide +kernel)

def a503 := [R m2211.1,R m2210.1,R m2209.1,R m2208.1]

def b503 := (U a503).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c503 : {n : Nat // b503 = n} := by
  have h : b503 = b503 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g503 := Sparse.Dispatch.restored c503.2 (by decide +kernel)

def a504 := [R m2207.1,R m2206.1,R m2205.1,R m2204.1]

def b504 := (U a504).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c504 : {n : Nat // b504 = n} := by
  have h : b504 = b504 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g504 := Sparse.Dispatch.restored c504.2 (by decide +kernel)

def a505 := [R m2203.1,R m2202.1,R m2201.1,R m2200.1]

def b505 := (U a505).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c505 : {n : Nat // b505 = n} := by
  have h : b505 = b505 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g505 := Sparse.Dispatch.restored c505.2 (by decide +kernel)

def a506 := [R m2199.1,R m2198.1,R m2197.1,R m2232.1,R m2231.1]

def b506 := (U a506).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c506 : {n : Nat // b506 = n} := by
  have h : b506 = b506 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g506 := Sparse.Dispatch.restored c506.2 (by decide +kernel)

def a507 := [R m2230.1,R m2229.1,R m2228.1,R m2227.1]

def b507 := (U a507).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c507 : {n : Nat // b507 = n} := by
  have h : b507 = b507 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g507 := Sparse.Dispatch.restored c507.2 (by decide +kernel)

def a508 := [R m2226.1,R m2225.1,R m2236.1,R m2235.1,R m2234.1]

def b508 := (U a508).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c508 : {n : Nat // b508 = n} := by
  have h : b508 = b508 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g508 := Sparse.Dispatch.restored c508.2 (by decide +kernel)

def a509 := [R m2233.1,R m2238.1,R m2237.1,R m2239.1,R m2240.1]

def b509 := (U a509).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c509 : {n : Nat // b509 = n} := by
  have h : b509 = b509 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g509 := Sparse.Dispatch.restored c509.2 (by decide +kernel)

def a510 := [R m2248.1,R m2247.1,R m2246.1,R m2245.1]

def b510 := (U a510).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c510 : {n : Nat // b510 = n} := by
  have h : b510 = b510 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g510 := Sparse.Dispatch.restored c510.2 (by decide +kernel)

def a511 := [R m2244.1,R m2243.1,R m2242.1,R m2241.1,R m2251.1]

def b511 := (U a511).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c511 : {n : Nat // b511 = n} := by
  have h : b511 = b511 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g511 := Sparse.Dispatch.restored c511.2 (by decide +kernel)

def a512 := [R m2250.1,R m2249.1,R m2259.1,R m2258.1,R m2257.1]

def b512 := (U a512).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c512 : {n : Nat // b512 = n} := by
  have h : b512 = b512 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g512 := Sparse.Dispatch.restored c512.2 (by decide +kernel)

def a513 := [R m2256.1,R m2255.1,R m2254.1,R m2253.1]

def b513 := (U a513).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c513 : {n : Nat // b513 = n} := by
  have h : b513 = b513 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g513 := Sparse.Dispatch.restored c513.2 (by decide +kernel)

def a514 := [R m2252.1,R m2261.1,R m2260.1,R m2263.1,R m2262.1]

def b514 := (U a514).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c514 : {n : Nat // b514 = n} := by
  have h : b514 = b514 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g514 := Sparse.Dispatch.restored c514.2 (by decide +kernel)

def a515 := [R m2265.1,R m2264.1,R m2266.1,R m2270.1,R m2269.1]

def b515 := (U a515).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c515 : {n : Nat // b515 = n} := by
  have h : b515 = b515 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g515 := Sparse.Dispatch.restored c515.2 (by decide +kernel)

def a516 := [R m2268.1,R m2267.1,R m2275.1,R m2274.1]

def b516 := (U a516).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c516 : {n : Nat // b516 = n} := by
  have h : b516 = b516 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g516 := Sparse.Dispatch.restored c516.2 (by decide +kernel)

def a517 := [R m2273.1,R m2272.1,R m2271.1,R m2289.1,R m2288.1]

def b517 := (U a517).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c517 : {n : Nat // b517 = n} := by
  have h : b517 = b517 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g517 := Sparse.Dispatch.restored c517.2 (by decide +kernel)

def a518 := [R m2287.1,R m2286.1,R m2285.1,R m2284.1]

def b518 := (U a518).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c518 : {n : Nat // b518 = n} := by
  have h : b518 = b518 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g518 := Sparse.Dispatch.restored c518.2 (by decide +kernel)

def a519 := [R m2283.1,R m2282.1,R m2281.1,R m2280.1]

def b519 := (U a519).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c519 : {n : Nat // b519 = n} := by
  have h : b519 = b519 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g519 := Sparse.Dispatch.restored c519.2 (by decide +kernel)

def a520 := [R m2279.1,R m2278.1,R m2277.1,R m2276.1]

def b520 := (U a520).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c520 : {n : Nat // b520 = n} := by
  have h : b520 = b520 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g520 := Sparse.Dispatch.restored c520.2 (by decide +kernel)

def a521 := [R m2301.1,R m2300.1,R m2299.1,R m2298.1]

def b521 := (U a521).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c521 : {n : Nat // b521 = n} := by
  have h : b521 = b521 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g521 := Sparse.Dispatch.restored c521.2 (by decide +kernel)

def a522 := [R m2297.1,R m2296.1,R m2295.1,R m2294.1]

def b522 := (U a522).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c522 : {n : Nat // b522 = n} := by
  have h : b522 = b522 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g522 := Sparse.Dispatch.restored c522.2 (by decide +kernel)

def a523 := [R m2293.1,R m2292.1,R m2291.1,R m2290.1,R m2317.1]

def b523 := (U a523).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c523 : {n : Nat // b523 = n} := by
  have h : b523 = b523 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g523 := Sparse.Dispatch.restored c523.2 (by decide +kernel)

def a524 := [R m2316.1,R m2315.1,R m2314.1,R m2313.1]

def b524 := (U a524).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c524 : {n : Nat // b524 = n} := by
  have h : b524 = b524 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g524 := Sparse.Dispatch.restored c524.2 (by decide +kernel)

def a525 := [R m2312.1,R m2311.1,R m2310.1,R m2309.1]

def b525 := (U a525).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c525 : {n : Nat // b525 = n} := by
  have h : b525 = b525 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g525 := Sparse.Dispatch.restored c525.2 (by decide +kernel)

def a526 := [R m2308.1,R m2307.1,R m2306.1,R m2305.1]

def b526 := (U a526).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c526 : {n : Nat // b526 = n} := by
  have h : b526 = b526 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g526 := Sparse.Dispatch.restored c526.2 (by decide +kernel)

def a527 := [R m2304.1,R m2303.1,R m2302.1]

def b527 := (U a527).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c527 : {n : Nat // b527 = n} := by
  have h : b527 = b527 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g527 := Sparse.Dispatch.restored c527.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg13 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f385 f386) (Tape.Folder.link f387 (Tape.Folder.link f388 f389))) (Tape.Folder.link (Tape.Folder.link f390 (Tape.Folder.link f391 f392)) (Tape.Folder.link f393 (Tape.Folder.link f394 f395)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f396 (Tape.Folder.link f397 f398)) (Tape.Folder.link f399 (Tape.Folder.link f400 f401))) (Tape.Folder.link (Tape.Folder.link f402 (Tape.Folder.link f403 f404)) (Tape.Folder.link f405 (Tape.Folder.link f406 f407)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered13 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g489 g490) (TotalsOf.link g491 g492)) (TotalsOf.link (TotalsOf.link g493 g494) (TotalsOf.link g495 (TotalsOf.link g496 g497)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g498 g499) (TotalsOf.link g500 (TotalsOf.link g501 g502))) (TotalsOf.link (TotalsOf.link g503 g504) (TotalsOf.link g505 (TotalsOf.link g506 g507))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g508 g509) (TotalsOf.link g510 (TotalsOf.link g511 g512))) (TotalsOf.link (TotalsOf.link g513 g514) (TotalsOf.link g515 (TotalsOf.link g516 g517)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g518 g519) (TotalsOf.link g520 (TotalsOf.link g521 g522))) (TotalsOf.link (TotalsOf.link g523 g524) (TotalsOf.link g525 (TotalsOf.link g526 g527))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total13 : TotalsOf leg13.logs := gathered13

def checkpoint13 := total13.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache13 : {n : Nat // checkpoint13 = n} := by
  have h : checkpoint13 = checkpoint13 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net13 := total13.cache cache13.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
