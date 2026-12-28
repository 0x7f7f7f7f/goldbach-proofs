import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e1164 := tape.bill axis 1008296 86034 (sectionQ pool 5466 13) 273 760615 0xf777bdddfafd555555555555556b6dadb6db6d6b56aaaaaaaaaaaaaaaad6d6b6db6b6b5aab5555555555555aab5b6d6db6db6b5ab5aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1164 : {n : Nat // e1164 = n} := by
  have h : e1164 = e1164 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1165 := tape.bill axis 1008296 760615 (P m1164.1) 254 946941 0xaaaad55ad6d6db6d6d6b56b5555555555555556aad6db5b6d6db5ad5aaaaaaabf5b55555555555aaaaaaaaaaadaaaaaaaaaaaaaaaaaaaaaaada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1165 : {n : Nat // e1165 = n} := by
  have h : e1165 = e1165 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1166 := tape.bill axis 1008296 946941 (P m1165.1) 234 995598 0xaaaaaaaaaad6aaaaaaaaaaab55555555555adaaaaaaaaaaadb5aaaaaaaaaaadb55555555555b6aaaaaaaaabf80003555555555555555555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1166 : {n : Nat // e1166 = n} := by
  have h : e1166 = e1166 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1167 := tape.bill axis 1008296 995598 (P m1166.1) 309 801754 0xaaaaaaaaaaaaafd555bf7eeeb76f7b55ad7bdddedddd5adeefbbb76bab76eaf4eeb6bf6efbefddefefd55555555555555555555adb6b6db6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1167 : {n : Nat // e1167 = n} := by
  have h : e1167 = e1167 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1168 := tape.bill axis 1008296 801754 (P m1167.1) 256 783079 0x56aad55555555555555556b5b5adb6db6d6b56aaaaaaaaaaaaaaaaaaaad6d6b6db6db5ad5555555555555555555ad5ad6db6db6b6dad55aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1168 : {n : Nat // e1168 = n} := by
  have h : e1168 = e1168 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1169 := tape.bill axis 1008296 783079 (P m1168.1) 240 553184 0xaaaaaaaaaaaaaab5adade000003555555555555555555555555555555555555555555555555556aaaaaaaaaaaadaaf7fb7af6eed5ab6b56ad5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1169 : {n : Nat // e1169 = n} := by
  have h : e1169 = e1169 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1170 := tape.bill axis 1008296 553184 (P m1169.1) 306 238033 0x5b5b5ab5b56ad76bb5b5b5b76b6bb5aed5adbb56b7fddb56eddd6b6eb5b76d5bb776ad7b75adbad4bb75ab76d6addb75addddd5ed6eddbddedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1170 : {n : Nat // e1170 = n} := by
  have h : e1170 = e1170 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1171 := tape.bill axis 1008296 238033 (P m1170.1) 323 316306 0x5dbad6b5bb76f77bbdd5ddbaeb5b6edef6bdeeeef776ed6a5ad5bdbd3f76ad6eedeeb6dbdb6d6b5dbb76d6eddb5ad76eddb5adeeeed6b6d3dd5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1171 : {n : Nat // e1171 = n} := by
  have h : e1171 = e1171 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1172 := tape.bill axis 1008296 316306 (P m1171.1) 302 244444 0xaadd5556daaaad5b6daaaaaaaaaad5aad5555555555fdddbadbb6b6f6eedadddbad7b75aed5dd5addbdab5eeab5dbb6b6edd76ff6db5aeddbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1172 : {n : Nat // e1172 = n} := by
  have h : e1172 = e1172 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1173 := tape.bill axis 1008296 244444 (P m1172.1) 329 444634 0x5b7aeb5adb777776d75aedef76c9bbaab7b76f6f6eabad557deddbdeedbbdbdb76edb555bdbb7577b7b7b56da69aab76eeef77bbdbdbb6abebb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1173 : {n : Nat // e1173 = n} := by
  have h : e1173 = e1173 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1174 := tape.bill axis 1008296 444634 (P m1173.1) 316 283918 0xab576bb5b5b5b5b5abb5dadadb6d75756d6db5dad36dfd5adddddb6b5d5dbbb75dbb7a656d5adeeedb6b5deeeedb5d6bbabef7bbd5db5d6db76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1174 : {n : Nat // e1174 = n} := by
  have h : e1174 = e1174 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1175 := tape.bill axis 1008296 283918 (P m1174.1) 328 456399 0xeeeef76dd6baedddeae9b75d6baf6aef6f6edd6aab66edeef776f6ae9b6d6f6eddeeedddd5bb775aeddbddddbdbddbbbda9d56b5b6eddbb5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1175 : {n : Nat // e1175 = n} := by
  have h : e1175 = e1175 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1176 := tape.bill axis 1008296 456399 (P m1175.1) 160 1352 0xb6d36db5ad54b6dbb76eb5d5f6aaadb6aad6b5aad6b5aa9b6d556db555b5fbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1176 : {n : Nat // e1176 = n} := by
  have h : e1176 = e1176 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f256 := Tape.Logged.note
  (Tape.paid_next m1164.2 (by decide +kernel)
  (Tape.paid_next m1165.2 (by decide +kernel)
  (Tape.paid_next m1166.2 (by decide +kernel)
  (Tape.paid_next m1167.2 (by decide +kernel)
  (Tape.paid_next m1168.2 (by decide +kernel)
  (Tape.paid_next m1169.2 (by decide +kernel)
  (Tape.paid_next m1170.2 (by decide +kernel)
  (Tape.paid_next m1171.2 (by decide +kernel)
  (Tape.paid_next m1172.2 (by decide +kernel)
  (Tape.paid_next m1173.2 (by decide +kernel)
  (Tape.paid_next m1174.2 (by decide +kernel)
  (Tape.paid_next m1175.2 (by decide +kernel)
  (Tape.paid_stop m1176.2 (by decide +kernel))))))))))))))

def e1177 := tape.bill axis 1008296 1352 (sectionQ pool 5479 16) 335 439971 0xdad76ab776d5b776daadb745bb6b5fdeeb7bdbaedeefddeeee9def7bdeeef6b6bded5b6adddd5bddb55bbdbbb55adbb6eeaebbef6ed99bded7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1177 : {n : Nat // e1177 = n} := by
  have h : e1177 = e1177 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1178 := tape.bill axis 1008296 439971 (P m1177.1) 338 214756 0xadef7badbdeeabeb5ebbdeeefddfb7eefb5eedd5575b7b77bbad75ad5ab6b6d5b76d56d57ef4edb777d3afbbbbd6efbeeeeeb5dabdfddef77bb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1178 : {n : Nat // e1178 = n} := by
  have h : e1178 = e1178 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1179 := tape.bill axis 1008296 214756 (P m1178.1) 358 936297 0xdd7df7f7befbdedbddd17b76eef7bdef6edb7bdbbdbb7bbdaef7537bdbbbbaabeeed777beddedddf6f6f6eddeecedeef6db5f7debbef7edbef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1179 : {n : Nat // e1179 = n} := by
  have h : e1179 = e1179 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1180 := tape.bill axis 1008296 936297 (P m1179.1) 340 201572 0x6efb6eeeededdbbdf7eee7ddf7ddddd775756eddd6d5aaab7b776db7bef7bbdaf6fbdf7addbedf7dbb5b6fe76d6aeef7eeb7b7b777776db5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1180 : {n : Nat // e1180 = n} := by
  have h : e1180 = e1180 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1181 := tape.bill axis 1008296 201572 (P m1180.1) 295 919873 0xb76f6eee9ed9bad6b5bb7bdeef776edad6b5bb6f6bdfbf7ef6aaaaaad6db6d6b555555555ad6db5ad555555556b5b5ad6ad6aaaaaaad5ad6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1181 : {n : Nat // e1181 = n} := by
  have h : e1181 = e1181 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1182 := tape.bill axis 1008296 919873 (P m1181.1) 264 625129 0x6b5555555555adb6b6db6b5555555555adb6dad55aaaaaaab556b6db6b5555555555adad6db6d6aad5555555adad6db6f6db6dad55aaaaaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1182 : {n : Nat // e1182 = n} := by
  have h : e1182 = e1182 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1183 := tape.bill axis 1008296 625129 (P m1182.1) 272 603259 0xb6d6db5adad6aaaaaaad6d6b6db6db5adad5555555ad5adb6db6db5ab5aaaaaaab5b5adb6db6d6db5aaaaaaab5adadb6db6db5ab5aaaaaaaa56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1183 : {n : Nat // e1183 = n} := by
  have h : e1183 = e1183 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1184 := tape.bill axis 1008296 603259 (P m1183.1) 344 557070 0xb5b6d6db5b2d6b56aaaf7ed6b6faeaeebdbef77df7dbf777bf7bdfdef7defdef7bf7dff7ed77afb7bdddbedddf76bdf7ddf76ddddefbbeeff6f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1184 : {n : Nat // e1184 = n} := by
  have h : e1184 = e1184 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1185 := tape.bill axis 1008296 557070 (P m1184.1) 336 696555 0xdd7dfbf7defaaaaaaaaad55adb6b6db6b56b555555555555f77bf7ddedefbdf7bddbef77defedcf7ddeeddfbef7df7bf7bbf77bdef3dfbddbf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1185 : {n : Nat // e1185 = n} := by
  have h : e1185 = e1185 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1186 := tape.bill axis 1008296 696555 (P m1185.1) 17 49553 0x1bbdb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1186 : {n : Nat // e1186 = n} := by
  have h : e1186 = e1186 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f257 := Tape.Logged.note
  (Tape.paid_next m1177.2 (by decide +kernel)
  (Tape.paid_next m1178.2 (by decide +kernel)
  (Tape.paid_next m1179.2 (by decide +kernel)
  (Tape.paid_next m1180.2 (by decide +kernel)
  (Tape.paid_next m1181.2 (by decide +kernel)
  (Tape.paid_next m1182.2 (by decide +kernel)
  (Tape.paid_next m1183.2 (by decide +kernel)
  (Tape.paid_next m1184.2 (by decide +kernel)
  (Tape.paid_next m1185.2 (by decide +kernel)
  (Tape.paid_stop m1186.2 (by decide +kernel)))))))))))

def e1187 := tape.bill axis 1008296 49553 (sectionQ pool 5495 5) 360 321108 0xeb7afbf7f77ef7bdefefbef7df777ef7dfdef7eefbfbbef7bddf6f3afbfbdf7ed6ef7efef7bdefbdfbeef7def7f73bdf7bbb9eef77bbded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1187 : {n : Nat // e1187 = n} := by
  have h : e1187 = e1187 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1188 := tape.bill axis 1008296 321108 (P m1187.1) 360 40083 0xddbbef7bbedf75fbbeddefddebddf73dfbf7bd77befdef6efbedbfbdededddefbf76eef7ef7ddefbeef77ef7df7bbefafdef7bdbdfbdf7df false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1188 : {n : Nat // e1188 = n} := by
  have h : e1188 = e1188 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1189 := tape.bill axis 1008296 40083 (P m1188.1) 73 11350 0x5bf75ab6ebeab5b6abbf55fdad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1189 : {n : Nat // e1189 = n} := by
  have h : e1189 = e1189 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f258 := Tape.Logged.note
  (Tape.paid_next m1187.2 (by decide +kernel)
  (Tape.paid_next m1188.2 (by decide +kernel)
  (Tape.paid_stop m1189.2 (by decide +kernel))))

def e1190 := tape.bill axis 1008296 11350 (sectionQ pool 5500 13) 280 306945 0x7ffffdff6d5aabbfeaaadbabeebeddfbfdebbb6f76ded6bbb5b5b6ffbd6dad6d6b56ffd556db5aaaaaad6b5abadaddd6b5daebb5af5f4df7ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1190 : {n : Nat // e1190 = n} := by
  have h : e1190 = e1190 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1191 := tape.bill axis 1008296 306945 (P m1190.1) 106 319367 0x16b6dd6f75d2b6edeef7aabbd6fbb9a6f6eedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1191 : {n : Nat // e1191 = n} := by
  have h : e1191 = e1191 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f259 := Tape.Logged.note
  (Tape.paid_next m1190.2 (by decide +kernel)
  (Tape.paid_stop m1191.2 (by decide +kernel)))

def e1192 := tape.bill axis 1008296 319367 (sectionQ pool 5513 11) 305 138176 0x6ed75b76db76d76eef5b555f97777b7fb56d55b7d5b55b56d6d6aadbbd69dbb6db6edbddabadadfbf7bfedff5ab5b6b57af7777b6eb5eededdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1192 : {n : Nat // e1192 = n} := by
  have h : e1192 = e1192 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1193 := tape.bill axis 1008296 138176 (P m1192.1) 74 965385 0x1777552dafffaaad69adad5bdadd6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1193 : {n : Nat // e1193 = n} := by
  have h : e1193 = e1193 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f260 := Tape.Logged.note
  (Tape.paid_next m1192.2 (by decide +kernel)
  (Tape.paid_stop m1193.2 (by decide +kernel)))

def e1194 := tape.bill axis 1008296 965385 (sectionQ pool 5524 9) 338 244143 0xfffab5ad5b5bb7bef7ddd777d7a9577bbbdeaaded77edbab757b6ddb5ae9db75efdbbcef6d7efeeefbdefbdef77dfbeeb5b6d7bad5f7dded7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1194 : {n : Nat // e1194 = n} := by
  have h : e1194 = e1194 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1195 := tape.bill axis 1008296 244143 (P m1194.1) 245 966769 0x3bbbddfb3ef6fbd7776fdecddfbededef6fbdbefaed7debeddfbeddabeaedb5b5b74ddb6daeadb6dbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1195 : {n : Nat // e1195 = n} := by
  have h : e1195 = e1195 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f261 := Tape.Logged.note
  (Tape.paid_next m1194.2 (by decide +kernel)
  (Tape.paid_stop m1195.2 (by decide +kernel)))

def e1196 := tape.bill axis 1008296 966769 (sectionQ pool 5533 9) 266 562963 0x7fffd555ab4aaaaabdbb5b4dddd77ba6ef76bbb6bb7bb6dbb56daaaadb6b6f76eaeeab5ad75d77bfffad55ad5abffffab5ad5ab55f5555ab556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1196 : {n : Nat // e1196 = n} := by
  have h : e1196 = e1196 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1197 := tape.bill axis 1008296 562963 (P m1196.1) 21 992372 0xad5b6b575 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1197 : {n : Nat // e1197 = n} := by
  have h : e1197 = e1197 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f262 := Tape.Logged.note
  (Tape.paid_next m1196.2 (by decide +kernel)
  (Tape.paid_stop m1197.2 (by decide +kernel)))

def e1198 := tape.bill axis 1008296 992372 (sectionQ pool 5542 6) 204 997361 0x3ffffd5ad5b6db57d77b5daab6ddadbbadaddb76dd77f6fbff5556ab5b6adadbfffffaab5aaf4eadfffffeab6b5aded true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1198 : {n : Nat // e1198 = n} := by
  have h : e1198 = e1198 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f263 := Tape.Logged.note
  (Tape.paid_stop m1198.2 (by decide +kernel))

def e1199 := tape.bill axis 1008296 997361 (sectionQ pool 5548 9) 176 871353 0x1ffffff555555db5dffffff56b5555ad6d7ffffff55556bd77ffffffd5556eeafbe7dfbddef7bb7efbef7afbbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1199 : {n : Nat // e1199 = n} := by
  have h : e1199 = e1199 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f264 := Tape.Logged.note
  (Tape.paid_stop m1199.2 (by decide +kernel))

def e1200 := tape.bill axis 1008296 871353 (sectionQ pool 5557 11) 300 709134 0xfadb56db6ed6deeeeed6ef77b6ddad6b5ad6b5febaadadd5eebaeebb76edddbdddeebefdf6b55aaab5ad6aaaadad6b5aaab5b5ad6aaad6dad5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1200 : {n : Nat // e1200 = n} := by
  have h : e1200 = e1200 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1201 := tape.bill axis 1008296 709134 (P m1200.1) 267 670338 0x555ad6db5ad555ad6b55555ad6b556aad6b5ad55556b5b6ad6aad6b6db6b5556b5b6d6b556b5b6d6b55555ad6b5aaaaad6b6dad6aad6b6dad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1201 : {n : Nat // e1201 = n} := by
  have h : e1201 = e1201 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1202 := tape.bill axis 1008296 670338 (P m1201.1) 269 638913 0x5555ad6db6d6aaad6b6dad6aaaab5adb6b5aaab5b5ad6aaaaab5b6db5aaaaaad6db6d6b55555adb5b5ad55ad6db5ad55aab5adb6dad55aab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1202 : {n : Nat // e1202 = n} := by
  have h : e1202 = e1202 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1203 := tape.bill axis 1008296 638913 (P m1202.1) 272 607991 0xb6b5aaaaaad6db5ad55aaab5b6d6db5ad555adad6db6d6aaaab5adb6dad555556b6db6b56b5554b6dadb6b5aaaaad6b6db6b56b556b56b5b6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1203 : {n : Nat // e1203 = n} := by
  have h : e1203 = e1203 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1204 := tape.bill axis 1008296 607991 (P m1203.1) 272 580749 0xb55555ad6db6db6b5aaaaad6db6d6b56aaad6ad6db6d6aaaaaa5b5adb6b5aab556b5b6d6db5ad55556b1b5b6db5ad5aaab56b5b6db5ab5aab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1204 : {n : Nat // e1204 = n} := by
  have h : e1204 = e1204 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1205 := tape.bill axis 1008296 580749 (P m1204.1) 279 559334 0x5ad6db6db6b5aaaaad6db6db6dad55556b5b6d6db6db6b5aaaaad6db6db6dad55aaab56b5b4db6dad6aaaab5b6db69b6b6b5aaaaad636db6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1205 : {n : Nat // e1205 = n} := by
  have h : e1205 = e1205 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1206 := tape.bill axis 1008296 559334 (P m1205.1) 279 539257 0x5b6baa8aaad6db6db6b5b5d6aaaab5b6db6db6b56b55555ad6db6db6db6eb55555ad6d6b6dbb76d6b55555ab5adb6db6d6b575aaaaad6db5b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1206 : {n : Nat // e1206 = n} := by
  have h : e1206 = e1206 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1207 := tape.bill axis 1008296 539257 (P m1206.1) 285 520267 0x5b6d6b55555aab5b6db6db6edd75aaaaa96ad6db6db6db6d6baaaaad6b6db6db6dadb6baeaaaab5adadb69b6db6daebaaaaad6db5b6db6db6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1207 : {n : Nat // e1207 = n} := by
  have h : e1207 = e1207 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1208 := tape.bill axis 1008296 520267 (P m1207.1) 284 501820 0x575d5aaaaad6b6db6db76edd2b6b55155ad696b6db6db6dad7556aad55ad6db6db6eddbb6d6baaaaad5a96db6db6db6eb6dad55556b5b5ad96d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1208 : {n : Nat // e1208 = n} := by
  have h : e1208 = e1208 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1209 := tape.bill axis 1008296 501820 (P m1208.1) 341 36714 0x5b6eddbaed6b55555ad5adb6df7db76deddf75abf7bbb77b9bb6defddedbfbefdefadeddafeefbbfbbaf7f7befbefb5ddacfb37d7bdeeeefef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1209 : {n : Nat // e1209 = n} := by
  have h : e1209 = e1209 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1210 := tape.bill axis 1008296 36714 (P m1209.1) 273 900854 0x5bbd5fdedfbbdfbf7aebefbdbef5555555b6dad555555555555555555555555b6daaaaaaaaaaaaaaaaaaaaaaaaab5b6b5aaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1210 : {n : Nat // e1210 = n} := by
  have h : e1210 = e1210 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1211 := tape.bill axis 1008296 900854 (P m1210.1) 250 923293 0x5557baaaad6b6daaaaaaaaaaaaaaaaaaaaaab5b6db5aaaaaaaaaaaaaaaaaaad6db6d6aaaaaaaaaaaaaaaaaaaaab5bbaaaaaaaaaaad6daaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1211 : {n : Nat // e1211 = n} := by
  have h : e1211 = e1211 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1212 := tape.bill axis 1008296 923293 (P m1211.1) 253 940419 0xaaaaaaaaab5ad5555555555555555b6d55555555555555555b6d55555555555555555ad5ad6d6db6d6d6b556aaaaaaaaaaaab556b5b5b6db5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1212 : {n : Nat // e1212 = n} := by
  have h : e1212 = e1212 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1213 := tape.bill axis 1008296 940419 (P m1212.1) 268 698825 0x6b56b5555555555555556b56b6dadb6cfadadb6db6db5ab5aaaaaaaaaaaaad6ad6b6b6db6b6dad5ad5555555555556b56b5a5b6db5b6d6ad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1213 : {n : Nat // e1213 = n} := by
  have h : e1213 = e1213 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1214 := tape.bill axis 1008296 698825 (P m1213.1) 223 29246 0xabdff77aaad5ad6db5b6d6b6b555555555556b5b5adb6b5b5ad555555555552dad6db5b6d6db5aab5555f7ff6eed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1214 : {n : Nat // e1214 = n} := by
  have h : e1214 = e1214 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f265 := Tape.Logged.note
  (Tape.paid_next m1200.2 (by decide +kernel)
  (Tape.paid_next m1201.2 (by decide +kernel)
  (Tape.paid_next m1202.2 (by decide +kernel)
  (Tape.paid_next m1203.2 (by decide +kernel)
  (Tape.paid_next m1204.2 (by decide +kernel)
  (Tape.paid_next m1205.2 (by decide +kernel)
  (Tape.paid_next m1206.2 (by decide +kernel)
  (Tape.paid_next m1207.2 (by decide +kernel)
  (Tape.paid_next m1208.2 (by decide +kernel)
  (Tape.paid_next m1209.2 (by decide +kernel)
  (Tape.paid_next m1210.2 (by decide +kernel)
  (Tape.paid_next m1211.2 (by decide +kernel)
  (Tape.paid_next m1212.2 (by decide +kernel)
  (Tape.paid_next m1213.2 (by decide +kernel)
  (Tape.paid_stop m1214.2 (by decide +kernel))))))))))))))))

def e1215 := tape.bill axis 1008296 29246 (sectionQ pool 5568 4) 291 1000560 0xefdf6feeeddf7efbef7f77f7bf7bdfbcfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb6b5555555555555555555555555555555fbefbdfbcaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1215 : {n : Nat // e1215 = n} := by
  have h : e1215 = e1215 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1216 := tape.bill axis 1008296 1000560 (P m1215.1) 241 984693 0x5555555555555555555555555555555555555b55555555555555555555555fbbfdf555555555555555555555555555555555555555555aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1216 : {n : Nat // e1216 = n} := by
  have h : e1216 = e1216 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1217 := tape.bill axis 1008296 984693 (P m1216.1) 245 817207 0x55555555555fbf68000000fad6db6db6b555555555555555555556b5b6d6b5555555555555555555555d6aaaaaaaaaaaaab5b5adb6b5ab5aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1217 : {n : Nat // e1217 = n} := by
  have h : e1217 = e1217 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1218 := tape.bill axis 1008296 817207 (P m1217.1) 259 768363 0x555555555555556b6b5b6db6dad6aaf555555556b6d55555555555555555b555555555555555555adaaaaaf7df7eb6dadb6b5ab5aaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1218 : {n : Nat // e1218 = n} := by
  have h : e1218 = e1218 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1219 := tape.bill axis 1008296 768363 (P m1218.1) 268 803756 0xaad55adb6b6db6b56b556aaaaaaaaaaaabb6fd55556b6db6b5b5aaaaaaaaaaaaaad6ad6db6d6ad6aaaaaaaaaaaabdfdb6db5aaaaaaaaaaab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1219 : {n : Nat // e1219 = n} := by
  have h : e1219 = e1219 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1220 := tape.bill axis 1008296 803756 (P m1219.1) 267 729370 0xad6db5ad55555555555556b6db6b555557dbdadb6dad55555555555ad5ad6b556aaaaaaaab5adadb6dad6aaaaf6b5555555555556ad6b6dadb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1220 : {n : Nat // e1220 = n} := by
  have h : e1220 = e1220 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1221 := tape.bill axis 1008296 729370 (P m1220.1) 249 993651 0xb5ab555555555556b5b5adb6b5af6d6aaaaaaaaab56b5b6d6db5adad55aaaaaaaaad6b6b5b6d6db5b80000d55555555555555555555555aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1221 : {n : Nat // e1221 = n} := by
  have h : e1221 = e1221 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1222 := tape.bill axis 1008296 993651 (P m1221.1) 266 625571 0xaaaad5eaaaadaaaaaaaaaaab555555555adaaaaaaaaaadaaaaaaf2ad6d6b6dad6d6b555555555aab536d6db6d6aad555555556b6f9b6db6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1222 : {n : Nat // e1222 = n} := by
  have h : e1222 = e1222 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1223 := tape.bill axis 1008296 625571 (P m1222.1) 130 544738 0xb5adad55aaaaaaaaad6ad6db5b6d36db6db5a5ad55aad6fdadf3d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1223 : {n : Nat // e1223 = n} := by
  have h : e1223 = e1223 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f266 := Tape.Logged.note
  (Tape.paid_next m1215.2 (by decide +kernel)
  (Tape.paid_next m1216.2 (by decide +kernel)
  (Tape.paid_next m1217.2 (by decide +kernel)
  (Tape.paid_next m1218.2 (by decide +kernel)
  (Tape.paid_next m1219.2 (by decide +kernel)
  (Tape.paid_next m1220.2 (by decide +kernel)
  (Tape.paid_next m1221.2 (by decide +kernel)
  (Tape.paid_next m1222.2 (by decide +kernel)
  (Tape.paid_stop m1223.2 (by decide +kernel))))))))))

def e1224 := tape.bill axis 1008296 544738 (sectionQ pool 5572 1) 305 893641 0xb7bbb777bb7df77bbbdf7efbeef5f7f6fef7b7dfdf77efef7f7eefaaaaaaaaaaaad6b5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6b6db6daaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1224 : {n : Nat // e1224 = n} := by
  have h : e1224 = e1224 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1225 := tape.bill axis 1008296 893641 (P m1224.1) 268 824046 0xaaaaaaaaaaaaaaaafefbdf7eaaaaaaaaad6b6db6db5ad5555555555555555555556b5b5b6db5aaaaaaaaaaaaaaaaaaabf7bdfeb5b6db5aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1225 : {n : Nat // e1225 = n} := by
  have h : e1225 = e1225 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1226 := tape.bill axis 1008296 824046 (P m1225.1) 258 787171 0xaaaaaaaaaaaad6b6dadb6b5aaaaaaaaaaaaaaaaaad6d6b6db6b556abd56b6dadb6b5ab5aaaaaaaaaaaaaaab5ab5b6db5adad555555555555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1226 : {n : Nat // e1226 = n} := by
  have h : e1226 = e1226 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1227 := tape.bill axis 1008296 787171 (P m1226.1) 264 897500 0x56ad6b6db6ded5adb6b5b5ad5ad555555555555555ad5adb6db6d6b56b5555555555555556b56b6fefaaaaaaaaaad6b5aaaaaaaaaaaaad6daaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1227 : {n : Nat // e1227 = n} := by
  have h : e1227 = e1227 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1228 := tape.bill axis 1008296 897500 (P m1227.1) 265 821759 0xaaaaaaaaaaaadb6aaaaaaaaaaaadfefb7ed5555555556b6b5b6d6b555555555556b5b6d6b555555555556b5b6d6b7f5adb5aaaaaaaaaaab5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1228 : {n : Nat // e1228 = n} := by
  have h : e1228 = e1228 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1229 := tape.bill axis 1008296 821759 (P m1228.1) 266 696231 0xaaaaaaaaaaad6b6dad6aaaaaaaaab5b6db5abbaaaaaaaaaaab5b6d6db5b6d6b56aaaaaaaaab5b5adb6b6dadb6b556aaabbf5aaaaaaaaaad6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1229 : {n : Nat // e1229 = n} := by
  have h : e1229 = e1229 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1230 := tape.bill axis 1008296 696231 (P m1229.1) 252 802129 0x5b6dad55aaaaaaab56b5b6d6db5ad5aaaaaaab5ad7f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55556b6dad6aaaaaaad6b5aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1230 : {n : Nat // e1230 = n} := by
  have h : e1230 = e1230 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1231 := tape.bill axis 1008296 802129 (P m1230.1) 169 605025 0xaaaab5ad6aaaaaaaaab5ad6aafdfffffffffffffffffffffffbffffffffffffffffffffffd5555ad5ad6db6db6b56b555555555ad6db5b6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1231 : {n : Nat // e1231 = n} := by
  have h : e1231 = e1231 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1232 := tape.bill axis 1008296 605025 (P m1231.1) 280 507721 0xad6d6aaaaaabf6dad6aaaaaaad6db6d6aaaaaaad6b6dad6aaaaaaad6b6dad6ab75b5b6db6db6cb76edb6edd756baaaaaaaaa96a96db6db6db4d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1232 : {n : Nat // e1232 = n} := by
  have h : e1232 = e1232 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1233 := tape.bill axis 1008296 507721 (P m1232.1) 253 682621 0xb6db6edb6d8001faaaaaaaaaaaaaaaab55555555555555557b6b5aaaaaaab5b6db5ad5555555adb6dad55aaaaad6b6dad6a6db5aab55555ad5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1233 : {n : Nat // e1233 = n} := by
  have h : e1233 = e1233 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1234 := tape.bill axis 1008296 682621 (P m1233.1) 238 972888 0xdb6db6cb5ab5aaaaad4ad6db6db6dad5ad57d6db6db6b5ab5aaaaad6db5b6db6dad6ad555556b6b5b6db6dad7bffffffffffffffffffffeb5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1234 : {n : Nat // e1234 = n} := by
  have h : e1234 = e1234 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1235 := tape.bill axis 1008296 972888 (P m1234.1) 276 771585 0xd6b55555ad6db5ad55556b5b6d6b55555ad6db5ad55badb6db6d6b6b5aaaaad6db5b6db6dad6ad6aaaab5b5adb6db6d9b6aaaad6b5ad55556b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1235 : {n : Nat // e1235 = n} := by
  have h : e1235 = e1235 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1236 := tape.bill axis 1008296 771585 (P m1235.1) 275 575869 0xad555ad6b55555ad6b555555b6db6dad555556b6b5b6db6dad6aaaab5adb6db6d6aaaaab76db5b4d6b6b42aaa2d6db6db6dad55aaab5b5adb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1236 : {n : Nat // e1236 = n} := by
  have h : e1236 = e1236 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1237 := tape.bill axis 1008296 575869 (P m1236.1) 271 577616 0xb6d6b55eaaaad5556aaaab555555556d55556aaaaaaaad57adb6b5aaaaad6b6dad6aaaab5adb6dad55aaaaad6a6db7b6db6dad555556b6dadb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1237 : {n : Nat // e1237 = n} := by
  have h : e1237 = e1237 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1238 := tape.bill axis 1008296 577616 (P m1237.1) 273 466448 0x5ad55aab5adad6db5adad5552dadb6db6db6dad555556b6dad969bb6b5aaaaad6ad6db2dbfaaaaaaaab6aaadaaaaaaaaaaaaaaadaaab6aaafb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1238 : {n : Nat // e1238 = n} := by
  have h : e1238 = e1238 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1239 := tape.bill axis 1008296 466448 (P m1238.1) 239 714062 0x5b6db6db76eddb6baab55555ad6db6db6eddb6ddbb76b5aabeffffffffffffffffffeaaaaaaaaab6aab6aaaaaab55555555555b55b5ad6aaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1239 : {n : Nat // e1239 = n} := by
  have h : e1239 = e1239 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1240 := tape.bill axis 1008296 714062 (P m1239.1) 285 889695 0xb5aaab5ad6aaad6db6aaaadb6dad555bad6b556b5b6aaad6b6dad6aad6b6d6aaad6db6d6aafb5b5a9b6dbb776eddbb5ad55556b5b6db6dbb76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1240 : {n : Nat // e1240 = n} := by
  have h : e1240 = e1240 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1241 := tape.bill axis 1008296 889695 (P m1240.1) 295 604341 0xddaebb5adf6ed6ad6aad6b6b5b4ddba2eddbb76b5aaaaad6b6db6db7d555556b6db6edd75d55556b5b6db76ebaeaa8aa5adfd6d36d6b556b5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1241 : {n : Nat // e1241 = n} := by
  have h : e1241 = e1241 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1242 := tape.bill axis 1008296 604341 (P m1241.1) 281 619629 0xaaaaadad6b55556db6d6aaad6f6d6aaaab5adb6dad55a8b5adb6dad55555636db7aebaab1adb6b6dad6ad555ad6db4db6b555635b6d7d556b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1242 : {n : Nat // e1242 = n} := by
  have h : e1242 = e1242 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1243 := tape.bill axis 1008296 619629 (P m1242.1) 280 407466 0x5b5ad56db6d6aaad6b6dad6ab5b6d6b55b555555555555556aaaaaaaaaaaaaab55adb6a69bb54eddb76ed6b555552db6d34d376eddb6ddbaa96 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1243 : {n : Nat // e1243 = n} := by
  have h : e1243 = e1243 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1244 := tape.bill axis 1008296 407466 (P m1243.1) 292 827180 0xb6936db76eddbb6dbb5aaaaaad6db6ddbbb3b76eddbd6b6dad6aad6b6db6b55adb6b5aaab5b6db5ad5f6dad555adb6dad6aad6b5ad55ad6db5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1244 : {n : Nat // e1244 = n} := by
  have h : e1244 = e1244 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1245 := tape.bill axis 1008296 827180 (P m1244.1) 276 197972 0x6aaad7b55aaab5aad5555aad6aab6aab5aad5557ed55aaaab555555aab55555555aaaaaafddbb5aaab5b6d6db69dbb76ad6bab5556b6da6edda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1245 : {n : Nat // e1245 = n} := by
  have h : e1245 = e1245 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1246 := tape.bill axis 1008296 197972 (P m1245.1) 290 400340 0x5b75d55552db6dba75d555556b6db6db6d6aaaddaaab5b6edad56b6db695556b5b6d75d56db6ded75d5aaaa536db76eddbb5ad55aab5adb6edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1246 : {n : Nat // e1246 = n} := by
  have h : e1246 = e1246 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1247 := tape.bill axis 1008296 400340 (P m1246.1) 291 8143 0x5d56ab6d6aab6d555b5556b6d56b5aaad6b5f55ad6db76eddbb76ddaeb556b5b49356eeeeddab5b6ab5ad6b5adb6d555ad6b5adb6d555b6b5af false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1247 : {n : Nat // e1247 = n} := by
  have h : e1247 = e1247 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1248 := tape.bill axis 1008296 8143 (P m1247.1) 291 395052 0x5ad555a96db76edddbb76ed6b556b5b6ddab76edbb6baad6db6d6aab6dad6aaad6dad55ad6d3fb556d56aaab556aad55aadaab556aaddb76edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1248 : {n : Nat // e1248 = n} := by
  have h : e1248 = e1248 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1249 := tape.bill axis 1008296 395052 (P m1248.1) 293 587658 0xbb5ad555adb6dbb76eddb6b556b5b6d9baab556b556ab556b556b5aaab5aadafbb76ed6aaad6b69bb76eddd75ad6b6db6db6db6f5b6daad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1249 : {n : Nat // e1249 = n} := by
  have h : e1249 = e1249 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1250 := tape.bill axis 1008296 587658 (P m1249.1) 294 403064 0xad6b5ad6dad56b6d556db5eaad6db69dbb76ed6b556b5b6ddbb76eddad55eb5ad6aab6ddb55ad6b5a8db6daad6b5ad3b76b5aab5adeddbb76b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1250 : {n : Nat // e1250 = n} := by
  have h : e1250 = e1250 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1251 := tape.bill axis 1008296 403064 (P m1250.1) 295 487064 0x555ad4eddbb76b5aab5aadad56b5ad6aadb5ad6b55adaaafd6eddbbbbbbb76b5aab556b5b6ddba56eddb6d7db6edad56b76daab5adb6d55ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1251 : {n : Nat // e1251 = n} := by
  have h : e1251 = e1251 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1252 := tape.bill axis 1008296 487064 (P m1251.1) 309 391906 0xb6aadbeb76eeeeeed5bdbb75d7556b5b6db7b5bbddeeeeeeeedad56dad6b5ad6b6d56db55ad6ab5adbaaadb6eddbb76b5ad6b6ddbdbdad6aad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1252 : {n : Nat // e1252 = n} := by
  have h : e1252 = e1252 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1253 := tape.bill axis 1008296 391906 (P m1252.1) 306 892075 0xb55bb6dd75ab5ad6db6ddabddeef6f6ddbb76db5d5afaad6dad4b6d6ab6d6ab5b6aab6db557eb5b6baaadb6dd7555b6d75aadb76ebaeafaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1253 : {n : Nat // e1253 = n} := by
  have h : e1253 = e1253 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1254 := tape.bill axis 1008296 892075 (P m1253.1) 41 8155 0x156aaaab556aaaaaad551 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1254 : {n : Nat // e1254 = n} := by
  have h : e1254 = e1254 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f267 := Tape.Logged.note
  (Tape.paid_next m1224.2 (by decide +kernel)
  (Tape.paid_next m1225.2 (by decide +kernel)
  (Tape.paid_next m1226.2 (by decide +kernel)
  (Tape.paid_next m1227.2 (by decide +kernel)
  (Tape.paid_next m1228.2 (by decide +kernel)
  (Tape.paid_next m1229.2 (by decide +kernel)
  (Tape.paid_next m1230.2 (by decide +kernel)
  (Tape.paid_next m1231.2 (by decide +kernel)
  (Tape.paid_next m1232.2 (by decide +kernel)
  (Tape.paid_next m1233.2 (by decide +kernel)
  (Tape.paid_next m1234.2 (by decide +kernel)
  (Tape.paid_next m1235.2 (by decide +kernel)
  (Tape.paid_next m1236.2 (by decide +kernel)
  (Tape.paid_next m1237.2 (by decide +kernel)
  (Tape.paid_next m1238.2 (by decide +kernel)
  (Tape.paid_next m1239.2 (by decide +kernel)
  (Tape.paid_next m1240.2 (by decide +kernel)
  (Tape.paid_next m1241.2 (by decide +kernel)
  (Tape.paid_next m1242.2 (by decide +kernel)
  (Tape.paid_next m1243.2 (by decide +kernel)
  (Tape.paid_next m1244.2 (by decide +kernel)
  (Tape.paid_next m1245.2 (by decide +kernel)
  (Tape.paid_next m1246.2 (by decide +kernel)
  (Tape.paid_next m1247.2 (by decide +kernel)
  (Tape.paid_next m1248.2 (by decide +kernel)
  (Tape.paid_next m1249.2 (by decide +kernel)
  (Tape.paid_next m1250.2 (by decide +kernel)
  (Tape.paid_next m1251.2 (by decide +kernel)
  (Tape.paid_next m1252.2 (by decide +kernel)
  (Tape.paid_next m1253.2 (by decide +kernel)
  (Tape.paid_stop m1254.2 (by decide +kernel))))))))))))))))))))))))))))))))

def e1255 := tape.bill axis 1008296 8155 (sectionQ pool 5573 9) 335 129909 0xedbb7effffff77dd5dbabb5eeedb6b76f6f6f6dd77afbddef5fbeedefdf7bddbdfbdef77ddbefdef7bdefbdf7ddbf7db53dbbafbba7edf6dbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1255 : {n : Nat // e1255 = n} := by
  have h : e1255 = e1255 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1256 := tape.bill axis 1008296 129909 (P m1255.1) 51 956860 0xb6eeedbde7edefbbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1256 : {n : Nat // e1256 = n} := by
  have h : e1256 = e1256 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f268 := Tape.Logged.note
  (Tape.paid_next m1255.2 (by decide +kernel)
  (Tape.paid_stop m1256.2 (by decide +kernel)))

def e1257 := tape.bill axis 1008296 956860 (sectionQ pool 5582 8) 321 117104 0xeb56b555ad6b6d6b6d6b756f576dbbadbdb6bbb755b5adb6dedb6b66ef7b5df56b3db69deb7bb7bb6f6f5ab5b77dbdeddeeefbdbbdedbbab6f7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1257 : {n : Nat // e1257 = n} := by
  have h : e1257 = e1257 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1258 := tape.bill axis 1008296 117104 (P m1257.1) 331 264634 0x3ddf7ddefdeef76eef76dcaabf6deddbbb7ff7bbb6b5aef5bdddb75aeddbb777b76dddb6df6daedb4db4ddb76bababb5b5b6db75eeedbad76ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1258 : {n : Nat // e1258 = n} := by
  have h : e1258 = e1258 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1259 := tape.bill axis 1008296 264634 (P m1258.1) 334 46833 0x7bbb776edb6f6ef7abbbabb5aef5756db5daedb55d69b5dd6dbaf75b57eeeed6d6fb77bddeedeef6b6eddbbabbdbb6d5bededaaad6fefbbeedf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1259 : {n : Nat // e1259 = n} := by
  have h : e1259 = e1259 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1260 := tape.bill axis 1008296 46833 (P m1259.1) 328 199604 0x5bdddef7baebeedbb7bd3bb5edddd7777756ef6edaeddb5dbbb6db7bbdabd7776d76f6f537b76d6df76dd6deeded5dddd9dadbb76aebbbbadd7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1260 : {n : Nat // e1260 = n} := by
  have h : e1260 = e1260 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1261 := tape.bill axis 1008296 199604 (P m1260.1) 322 265549 0xbbedd6bdb5db6bbbdddadaedf6b6bbbb765db5e9eededdbddbbd6dddeedd56bd556aaad56db66ed1dddb5aedb7766dadb69bb6b7777b6bb777a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1261 : {n : Nat // e1261 = n} := by
  have h : e1261 = e1261 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1262 := tape.bill axis 1008296 265549 (P m1261.1) 332 167003 0x5b66d76f7b6dbbb6decdbb6ddb7756ef576dbbb6eef56db6d56db6f576dddedbef6ef6eedff77777b6fb6edbddbbd6f57abdaef76ed6eeedddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1262 : {n : Nat // e1262 = n} := by
  have h : e1262 = e1262 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1263 := tape.bill axis 1008296 167003 (P m1262.1) 331 295653 0x5b56f6fbb6f7bdbbb5edbdddb757ab7bbabbdddded7bbb6dd7dddb77dbbdbacfb6def776ef777756afeb6edda5dbab56edef6aeeedaeedadbb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1263 : {n : Nat // e1263 = n} := by
  have h : e1263 = e1263 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1264 := tape.bill axis 1008296 295653 (P m1263.1) 324 347806 0xaedb6da5b77adb577b7775b75756eddbd5ddeaf75b6dbdd576db6eef5babb5bb74dbbb6eeeef6edb7bb775bb6edbb6db76db6eacb7fb6eaeaee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1264 : {n : Nat // e1264 = n} := by
  have h : e1264 = e1264 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1265 := tape.bill axis 1008296 347806 (P m1264.1) 315 303487 0x6ed5b5b75dd5ddadbb5bb6b6edab7bb6d5bba7756aedddeddabbbbab5ab56b575b6dbbb576776b56d5b7bbdabb6b6eb5776b6cef76e9aedddab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1265 : {n : Nat // e1265 = n} := by
  have h : e1265 = e1265 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1266 := tape.bill axis 1008296 303487 (P m1265.1) 335 252457 0xbb5dd6ed56bb6edd6d6baeaaebaf6dd7776eeedd376dd6ed7769efabb6db6b7776b776d6f7776bddedeef77eefbf7dbef7df7b777777bdddef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1266 : {n : Nat // e1266 = n} := by
  have h : e1266 = e1266 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1267 := tape.bill axis 1008296 252457 (P m1266.1) 360 190136 0x1bdf7efbbba96eedbdddeefbefdcfdefdf77efbbb7b7bdce7ef7dfdf7dbd7eef6eef7dbdbbbdebdddf6f7bcfb6edfdadadd777bb6deedf6db75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1267 : {n : Nat // e1267 = n} := by
  have h : e1267 = e1267 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1268 := tape.bill axis 1008296 190136 (P m1267.1) 279 431 0x2ddd5f6dddddddbdb76ef7d776eef777bddf7aa576eedef7b6aef6eedddb76ef7777b6dbab36f6ddaeeef6dbabbeeded true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1268 : {n : Nat // e1268 = n} := by
  have h : e1268 = e1268 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f269 := Tape.Logged.note
  (Tape.paid_next m1257.2 (by decide +kernel)
  (Tape.paid_next m1258.2 (by decide +kernel)
  (Tape.paid_next m1259.2 (by decide +kernel)
  (Tape.paid_next m1260.2 (by decide +kernel)
  (Tape.paid_next m1261.2 (by decide +kernel)
  (Tape.paid_next m1262.2 (by decide +kernel)
  (Tape.paid_next m1263.2 (by decide +kernel)
  (Tape.paid_next m1264.2 (by decide +kernel)
  (Tape.paid_next m1265.2 (by decide +kernel)
  (Tape.paid_next m1266.2 (by decide +kernel)
  (Tape.paid_next m1267.2 (by decide +kernel)
  (Tape.paid_stop m1268.2 (by decide +kernel)))))))))))))

def e1269 := tape.bill axis 1008296 431 (sectionQ pool 5590 5) 293 699868 0xf7ab5bdaddbad6aad6b76db5aaadb6eddbaebaab5add3b6b55bad6b6dad6aab6db6daaaa5b6db5aad6db6d755537d55b555ad56b555b6aadb5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1269 : {n : Nat // e1269 = n} := by
  have h : e1269 = e1269 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1270 := tape.bill axis 1008296 699868 (P m1269.1) 284 553390 0xd6b5ad6b55b5aaf555555555555555ab555555556aaaaabf76eddad5552d6dbb76dbb6b5aad6db7b76eddbdbb4baeedad56b6d6ab5b6eaaa5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1270 : {n : Nat // e1270 = n} := by
  have h : e1270 = e1270 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1271 := tape.bill axis 1008296 553390 (P m1270.1) 268 712333 0xb5ad6ed555b6daeb5f555ad6db76eddbb6dbb5ad55ad6db5bdbddeeeeddad6fdffffeab56ab5aab55ab5b5ad6aaadd5debeb5f3ffffff5555aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1271 : {n : Nat // e1271 = n} := by
  have h : e1271 = e1271 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1272 := tape.bill axis 1008296 712333 (P m1271.1) 57 165015 0x556ab5ab6d5b6b5b5a56b6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1272 : {n : Nat // e1272 = n} := by
  have h : e1272 = e1272 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f270 := Tape.Logged.note
  (Tape.paid_next m1269.2 (by decide +kernel)
  (Tape.paid_next m1270.2 (by decide +kernel)
  (Tape.paid_next m1271.2 (by decide +kernel)
  (Tape.paid_stop m1272.2 (by decide +kernel)))))

def e1273 := tape.bill axis 1008296 165015 (sectionQ pool 5595 5) 301 886120 0xf75f76eed6eeeb77777bdded5eefb75b7bb77bbbb5b6f7af6fbbbdafbbbb6deeed6ee5ddeedcf7b4ddb5efffffffffaaaaaaaad56b5aab56d56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1273 : {n : Nat // e1273 = n} := by
  have h : e1273 = e1273 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1274 := tape.bill axis 1008296 886120 (P m1273.1) 335 808700 0xd5b5aed5b6abbedbad6baf6ef77bdfbbeeeedb6ad5aeef57dbbdeeedaeeeeebbbb55b776edb76f6dbbacdef76ed5bdddddbb6bb577bd9b76db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1274 : {n : Nat // e1274 = n} := by
  have h : e1274 = e1274 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1275 := tape.bill axis 1008296 808700 (P m1274.1) 328 147941 0xdef7d6d77ababb5debdd5d555dad2dd6dbb4db6ebbaef5b6dbb6b566b6ed375ed754def6ef7bdef77deefbbdad75d7beeef777bb5bb76edad6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1275 : {n : Nat // e1275 = n} := by
  have h : e1275 = e1275 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1276 := tape.bill axis 1008296 147941 (P m1275.1) 127 181986 0x6f777defb7bbddddbdeeeb5aef77def77bbadbad6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1276 : {n : Nat // e1276 = n} := by
  have h : e1276 = e1276 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f271 := Tape.Logged.note
  (Tape.paid_next m1273.2 (by decide +kernel)
  (Tape.paid_next m1274.2 (by decide +kernel)
  (Tape.paid_next m1275.2 (by decide +kernel)
  (Tape.paid_stop m1276.2 (by decide +kernel)))))

def e1277 := tape.bill axis 1008296 181986 (sectionQ pool 5600 27) 342 969188 0x7bb3776ddbb3777dce7b5776bdfbdff7eef7df7df7ef7f7ddfbdfbdb7b7baeeefbb77bdf7bedb75df6daeedd76b5ebaed76eadaaaaaaaaaadaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1277 : {n : Nat // e1277 = n} := by
  have h : e1277 = e1277 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1278 := tape.bill axis 1008296 969188 (P m1277.1) 166 538087 0xaaaaaaaaaaaaaaaaad555555555555555555ad5555555555555555555aaaaaaaaaaabbfffffffffffffffffffffffffffffffffffffffb6db5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1278 : {n : Nat // e1278 = n} := by
  have h : e1278 = e1278 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1279 := tape.bill axis 1008296 538087 (P m1278.1) 327 95765 0xd77bb6debbdddeedaeb776d776edb5d6dbabb6d75b6d5eeeaf776dd6edaedeebd5daeeed77bb5eeeb57dbabebadbb3bb6f765bb6d6babeefbde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1279 : {n : Nat // e1279 = n} := by
  have h : e1279 = e1279 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1280 := tape.bill axis 1008296 95765 (P m1279.1) 326 635708 0x7bdcbbeefafdb6ab77bbb76fbedeefef75ab6db77757df7df7ef7d9fb7bd6def7dbdefdfb777aaaaad6db6d6db5aaaaad6ad6b6dad6ad555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1280 : {n : Nat // e1280 = n} := by
  have h : e1280 = e1280 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1281 := tape.bill axis 1008296 635708 (P m1280.1) 271 609873 0xb6dadb6dad5ad55556b5b5b6db5aab55555ad5ad6db5b6d6aaaaaaad6b6db6db5ad5555555adb6db6d6b56b55555ad5adb6db6d6b55555556b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1281 : {n : Nat // e1281 = n} := by
  have h : e1281 = e1281 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1282 := tape.bill axis 1008296 609873 (P m1281.1) 275 589219 0x5b6db6d6ad6aaaaaaad6db6db6dad55aaaaad6b6b69b6db6d6ad6aaaab58b5b6db6db6b56b55555ad5adb6db6db5aab55555556b6db6db5b6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1282 : {n : Nat // e1282 = n} := by
  have h : e1282 = e1282 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1283 := tape.bill axis 1008296 589219 (P m1282.1) 287 458799 0x5aaafb58ab5adb6db6d6b556a5b6db76ebaeaaaaa5adb6db6d6baaa5adb6db6db5ab5556b5b6ddbb75d555ad6d6db6ddbaebaaaaad6b6db6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1283 : {n : Nat // e1283 = n} := by
  have h : e1283 = e1283 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1284 := tape.bill axis 1008296 458799 (P m1283.1) 297 634309 0x57556b5b6d6db6db6b5aab5ad2db6dbb76ebaaaaa94b6db6ecdbb76b5aab5adb6eddbb76ed6aaad6db5ba76eedd75d55aab5a9b6eddbb76ef55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1284 : {n : Nat // e1284 = n} := by
  have h : e1284 = e1284 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1285 := tape.bill axis 1008296 634309 (P m1284.1) 269 567331 0x56aad6b556b55b5ad6d56b55b55ad55ad6b6d5ad6b5b55ad6b5b55ad56d556b5adb56b5ad6b556daad6b55b55ad6b5ad55b6ab5ad6b5ad56daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1285 : {n : Nat // e1285 = n} := by
  have h : e1285 = e1285 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1286 := tape.bill axis 1008296 567331 (P m1285.1) 134 681734 0x16dad6b5ad6dad5b6daa9b5ad6b5ad6b5a96dad56fdbbeeedb5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1286 : {n : Nat // e1286 = n} := by
  have h : e1286 = e1286 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f272 := Tape.Logged.note
  (Tape.paid_next m1277.2 (by decide +kernel)
  (Tape.paid_next m1278.2 (by decide +kernel)
  (Tape.paid_next m1279.2 (by decide +kernel)
  (Tape.paid_next m1280.2 (by decide +kernel)
  (Tape.paid_next m1281.2 (by decide +kernel)
  (Tape.paid_next m1282.2 (by decide +kernel)
  (Tape.paid_next m1283.2 (by decide +kernel)
  (Tape.paid_next m1284.2 (by decide +kernel)
  (Tape.paid_next m1285.2 (by decide +kernel)
  (Tape.paid_stop m1286.2 (by decide +kernel)))))))))))

def e1287 := tape.bill axis 1008296 681734 (sectionQ pool 5627 14) 350 427866 0xdabbbb6ef7beeddbb777db57b56f5b6eedb73676f7bbf6f6f7befb7bedfbbedbb6ef76f779fbdbbdf7bdd9def7f6b7deeeabef7defddf7afedf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1287 : {n : Nat // e1287 = n} := by
  have h : e1287 = e1287 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1288 := tape.bill axis 1008296 427866 (P m1287.1) 303 16237 0x37df7defbbf7efded695db5dddb7bddddef777beef77db7775b76f9dedbdaabf6daedb6ddeeefddbbbabdbdf5dbb5eaaabfbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1288 : {n : Nat // e1288 = n} := by
  have h : e1288 = e1288 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f273 := Tape.Logged.note
  (Tape.paid_next m1287.2 (by decide +kernel)
  (Tape.paid_stop m1288.2 (by decide +kernel)))

def e1289 := tape.bill axis 1008296 16237 (sectionQ pool 5641 8) 277 956539 0xfedb55555555555555555555556db6b55577d6b6b6db6b5ab555555555555555555555dff7eefd5555556b5b5b6db6db6b56b556aaaaaaabf7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1289 : {n : Nat // e1289 = n} := by
  have h : e1289 = e1289 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1290 := tape.bill axis 1008296 956539 (P m1289.1) 244 1003598 0x5555555556d5555555555555555556fdeaaaaaaaaaaaaab6dad6aaaaaaaaaaafdfaaaaaaaaaaaaab5555555555555557bf0000aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1290 : {n : Nat // e1290 = n} := by
  have h : e1290 = e1290 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1291 := tape.bill axis 1008296 1003598 (P m1290.1) 269 978300 0xaaaaaaaafbc003dbedb6dad555555555555555556b5b6aabf7deaaaad6dad55555555555555555b6d6eaad6ad6b6b6dadb6db6db65adad6ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1291 : {n : Nat // e1291 = n} := by
  have h : e1291 = e1291 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1292 := tape.bill axis 1008296 978300 (P m1291.1) 268 741817 0x6aabaaaaaaaaaaaaaaaad6db5b6db5aaaabf7aaaaaab5ab5adb6db6d6db5aab5555555fbd556db6aaaaaaaaaaaaaaad6b5ad55eb5ab5aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1292 : {n : Nat // e1292 = n} := by
  have h : e1292 = e1292 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1293 := tape.bill axis 1008296 741817 (P m1292.1) 296 985172 0xaaaaaaaab5ab5b6d6ded555555ad6d6db6d6aaaaaaaaaaaaaf6db6b5ab5aaaaaaaaaaaaad55ad6d6ded69fdbeefeefbf7f7df37edbef7a77b77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1293 : {n : Nat // e1293 = n} := by
  have h : e1293 = e1293 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1294 := tape.bill axis 1008296 985172 (P m1293.1) 352 336 0x6f7dfdfdfbdfdef7f7efbdefefbeefbb76fb6d6af6b6bedbb77b77dededf7ddeeeecaddef77db7adaaddaddbb75775dddbbdef7a7af5deddb7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1294 : {n : Nat // e1294 = n} := by
  have h : e1294 = e1294 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1295 := tape.bill axis 1008296 336 (P m1294.1) 44 867940 0x176dab5fbf7556c true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1295 : {n : Nat // e1295 = n} := by
  have h : e1295 = e1295 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f274 := Tape.Logged.note
  (Tape.paid_next m1289.2 (by decide +kernel)
  (Tape.paid_next m1290.2 (by decide +kernel)
  (Tape.paid_next m1291.2 (by decide +kernel)
  (Tape.paid_next m1292.2 (by decide +kernel)
  (Tape.paid_next m1293.2 (by decide +kernel)
  (Tape.paid_next m1294.2 (by decide +kernel)
  (Tape.paid_stop m1295.2 (by decide +kernel))))))))

def e1296 := tape.bill axis 1008296 867940 (sectionQ pool 5649 6) 340 554185 0xfaaddbb56bbdd7bb6f76edbb76ebbb6ef6f7beed77bd6baaaedddb7b77baddaddb6eeeed77bbedef6bb776f76f6cfb2fbbdefb77ddf6df775b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1296 : {n : Nat // e1296 = n} := by
  have h : e1296 = e1296 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1297 := tape.bill axis 1008296 554185 (P m1296.1) 286 337019 0x2b5b6bfb37f77ba5ef7777b77dfbddf7bf6eedbbbeef7aefbdef7beefdefd7ad5fbdfb7fddf7677fbbbdf77bdf7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1297 : {n : Nat // e1297 = n} := by
  have h : e1297 = e1297 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f275 := Tape.Logged.note
  (Tape.paid_next m1296.2 (by decide +kernel)
  (Tape.paid_stop m1297.2 (by decide +kernel)))

def e1298 := tape.bill axis 1008296 337019 (sectionQ pool 5655 13) 327 913244 0x5dd56eeedaedad77addb5dddddddbdede9b3b7dedf6edd776ebadeeed67bbdb77db7db76f767dd9ddbb6bb6ed6fdaefefbd555adb6daaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1298 : {n : Nat // e1298 = n} := by
  have h : e1298 = e1298 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1299 := tape.bill axis 1008296 913244 (P m1298.1) 282 929708 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaad6b5ad5555555555555555555555555555555556b5b6db6dad6abf7defdf73d7eef77dfbf777eeef6bdd36a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1299 : {n : Nat // e1299 = n} := by
  have h : e1299 = e1299 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1300 := tape.bill axis 1008296 929708 (P m1299.1) 317 740840 0x1557bf77f7edeeefdef7dfdfddf7bbfb6beef6daaabdf6ebbfbaef6eeef777bbdefbdf75b6dbaebad5775b6ddbdd775dd776eddaad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1300 : {n : Nat // e1300 = n} := by
  have h : e1300 = e1300 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f276 := Tape.Logged.note
  (Tape.paid_next m1298.2 (by decide +kernel)
  (Tape.paid_next m1299.2 (by decide +kernel)
  (Tape.paid_stop m1300.2 (by decide +kernel))))

def e1301 := tape.bill axis 1008296 740840 (sectionQ pool 5668 17) 352 330935 0xfaab5b7bbb7bbbf7bddef76de9fbbf7bbdef7bf77edbdab777afeed7dedddb6af76b76bbad5bb7df7bf5f77b7ddefefdeeefddf7fbfbbf7bdbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1301 : {n : Nat // e1301 = n} := by
  have h : e1301 = e1301 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1302 := tape.bill axis 1008296 330935 (P m1301.1) 239 56332 0x5bb76db6d6bf76dab5b6eeeadb676dadf7daeb776f7b7deddedddbb2bb76def6addb5bbdbed9db76f2dead true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1302 : {n : Nat // e1302 = n} := by
  have h : e1302 = e1302 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f277 := Tape.Logged.note
  (Tape.paid_next m1301.2 (by decide +kernel)
  (Tape.paid_stop m1302.2 (by decide +kernel)))

def e1303 := tape.bill axis 1008296 56332 (sectionQ pool 5685 9) 335 292572 0xbddf7bdeef7eafbf6fdee7af6f6f7aadb5d7b6d7776dbabdf7bbddb76d7aaddaddadedb6edeedf6db6db6ddad6aabf6f75edf75ef6f3b7bbdeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1303 : {n : Nat // e1303 = n} := by
  have h : e1303 = e1303 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1304 := tape.bill axis 1008296 292572 (P m1303.1) 331 264062 0x1bb776cdbab5b77bbdef7bf7bee6f7b77befbddfdfbdf7beefbdfbdadeefcf6b57ef7b6eededddf7bbbbbb9eef6ef7def7776d6fbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1304 : {n : Nat // e1304 = n} := by
  have h : e1304 = e1304 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f278 := Tape.Logged.note
  (Tape.paid_next m1303.2 (by decide +kernel)
  (Tape.paid_stop m1304.2 (by decide +kernel)))

def e1305 := tape.bill axis 1008296 264062 (sectionQ pool 5694 8) 355 795801 0xdb6eb775dbbb6ef76f6f776d57adfb6ef776adeedbb7deef6dbddecee777dbaeef5deff5f7bf7bfbb7def7debbbf4fbbbfbbeedfdfbdfbb77af false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1305 : {n : Nat // e1305 = n} := by
  have h : e1305 = e1305 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1306 := tape.bill axis 1008296 795801 (P m1305.1) 278 68466 0x37efd7eefbf6efb99edfbbf7dbdfddddbbdeef6ddbdd555556aaabf77bdebdb3af6dddf7775b77bbdecfb7bd7b775 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1306 : {n : Nat // e1306 = n} := by
  have h : e1306 = e1306 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f279 := Tape.Logged.note
  (Tape.paid_next m1305.2 (by decide +kernel)
  (Tape.paid_stop m1306.2 (by decide +kernel)))

def e1307 := tape.bill axis 1008296 68466 (sectionQ pool 5702 6) 347 823662 0xfbef7bdf77dddef7f5ef7bf6f77b3af7def7bbbdeeebdf7deed6d555f6ddbd3baf7db7bbbdf6b76f6fbbbdeef7bd3bdbaefbdeb6dfe76b6effe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1307 : {n : Nat // e1307 = n} := by
  have h : e1307 = e1307 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1308 := tape.bill axis 1008296 823662 (P m1307.1) 183 364589 0x2b5ab6dabaedbaeeab6dbbb6db556e95ab4daab76ed7b6b56d7ddb7abaed557b7aab9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1308 : {n : Nat // e1308 = n} := by
  have h : e1308 = e1308 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f280 := Tape.Logged.note
  (Tape.paid_next m1307.2 (by decide +kernel)
  (Tape.paid_stop m1308.2 (by decide +kernel)))

def e1309 := tape.bill axis 1008296 364589 (sectionQ pool 5708 7) 333 762933 0xd6bb76edbbb7aedbdb3766ed6b77776d7b5dbbdbbd675bdeef76ef7bddefbb777bb77df777eeeeebed7bf7bb7776f6efbb6f7bbbbbafbfffeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1309 : {n : Nat // e1309 = n} := by
  have h : e1309 = e1309 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1310 := tape.bill axis 1008296 762933 (P m1309.1) 92 166145 0xad6b55b6b6d76b6add2ebdb56d6957d9f79 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1310 : {n : Nat // e1310 = n} := by
  have h : e1310 = e1310 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f281 := Tape.Logged.note
  (Tape.paid_next m1309.2 (by decide +kernel)
  (Tape.paid_stop m1310.2 (by decide +kernel)))

def e1311 := tape.bill axis 1008296 166145 (sectionQ pool 5715 1) 100 995946 0x7bd57b79fbdfb7efd9fbbdafefefdbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1311 : {n : Nat // e1311 = n} := by
  have h : e1311 = e1311 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f282 := Tape.Logged.note
  (Tape.paid_stop m1311.2 (by decide +kernel))

def e1312 := tape.bill axis 1008296 995946 (sectionQ pool 5716 1) 282 261264 0xffffffffab5ab6b5555ab5aadad6aab56b6ad6add5b6d6dadb74b6adedadd6adddbbdadedb4dbbaadddddbbbbb6deef7bdef6b6ea9b66eb697a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1312 : {n : Nat // e1312 = n} := by
  have h : e1312 = e1312 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1313 := tape.bill axis 1008296 261264 (P m1312.1) 99 5194 0x36ebddb6edbab6f76db6a9df6f5b7b76d7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1313 : {n : Nat // e1313 = n} := by
  have h : e1313 = e1313 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f283 := Tape.Logged.note
  (Tape.paid_next m1312.2 (by decide +kernel)
  (Tape.paid_stop m1313.2 (by decide +kernel)))

def e1314 := tape.bill axis 1008296 5194 (sectionQ pool 5717 20) 287 471910 0xdadad76ad5adaeadadadb6b6b6baed5aeb6ad55ab5d5ab5d5ab5d5aed6adb56bab56dab6d5aeb6baed6bb5adad756b56dab6d69dad6d6b6b5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1314 : {n : Nat // e1314 = n} := by
  have h : e1314 = e1314 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1315 := tape.bill axis 1008296 471910 (P m1314.1) 294 418239 0xad75b6eb6ed6b5b5aeadbadbb5ad6a9b5b76ab5d5bb5d6ddad6b56ed75b756b5adbb6ad75b6db52db56edbad6b56edbad75ab76d5aedd6ddb56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1315 : {n : Nat // e1315 = n} := by
  have h : e1315 = e1315 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1316 := tape.bill axis 1008296 418239 (P m1315.1) 301 377971 0x5b75adbad5bb6ad56eb5b75ab76d5adbaeb6ebab76edab76dd6a776eb5b75adbb75ab6dad5bb6aaddb776b76dd54adbaad76eead6eedd6b776a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1316 : {n : Nat // e1316 = n} := by
  have h : e1316 = e1316 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1317 := tape.bill axis 1008296 377971 (P m1316.1) 303 346229 0xb5bbb75ad6db56a66d6addbb6badbb6b5aeddbad6bb76eb5aeded5addbbb5adbb76d6b6dbb75ad5b76ab6eddb5ad6eadd56b76d6badbb76eaa5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1317 : {n : Nat // e1317 = n} := by
  have h : e1317 = e1317 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1318 := tape.bill axis 1008296 346229 (P m1317.1) 312 679921 0xbb75ad6a6f6ed5addbb6b5ad76f6b5b6ddbb75ad4edb6b5ad76ed6b536ded9aab76eddab56e9cdddad6b7b7775ad6b76eed6b7ebb5febdbeed6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1318 : {n : Nat // e1318 = n} := by
  have h : e1318 = e1318 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1319 := tape.bill axis 1008296 679921 (P m1318.1) 271 576054 0x5b5ad6aaaab5adb6b5aaab5b6db5ad55556b5ad55aab58db6b5aaaaad6b6db6b55555ad6db6d6aaad6b6dad6abb6dad555ad5adb6dad55aa8b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1319 : {n : Nat // e1319 = n} := by
  have h : e1319 = e1319 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1320 := tape.bill axis 1008296 576054 (P m1319.1) 294 681748 0xb6db6db6b55155ad4db6db6b5aaaaad6b6db6db5ad55556b6db6b5b5aaaaaad6db6da5ded76d775756db76aeebbaddb76dbb6db6eddd5dddbba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1320 : {n : Nat // e1320 = n} := by
  have h : e1320 = e1320 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1321 := tape.bill axis 1008296 681748 (P m1320.1) 321 974472 0x776db6db56ddbbb5d5debdebb6eed35d5ddef6adefb7bb6dbbef77bdbb7b6df7aaaab6f77bdf6f7b7edf7deeededfbada95d6ebdaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1321 : {n : Nat // e1321 = n} := by
  have h : e1321 = e1321 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1322 := tape.bill axis 1008296 974472 (P m1321.1) 312 306428 0xaaaaaabbea5fbdef7bbbf7d7bdf6f75beefbfbeb6eeedb5add7aab5b6aaaaaaaaaaaaabbf56ed5b6adb576db5f6b5556b5bb6ededddd5d5bb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1322 : {n : Nat // e1322 = n} := by
  have h : e1322 = e1322 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1323 := tape.bill axis 1008296 306428 (P m1322.1) 306 566403 0xb6b5556b57f6dad56dad6b5ad6b5aeb5a6b55b6babdd6b5ad6db76eddbb5ad5552dedd3b76daed55adb4dbdbdbdbdbb7775d555ad6db5b7b7b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1323 : {n : Nat // e1323 = n} := by
  have h : e1323 = e1323 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1324 := tape.bill axis 1008296 566403 (P m1323.1) 182 43752 0x356aaaaaaaaaaaaab6ad6d5ab57775b6aedadb7bd76aacbbbb76ddbb7b3bbd52daed5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1324 : {n : Nat // e1324 = n} := by
  have h : e1324 = e1324 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f284 := Tape.Logged.note
  (Tape.paid_next m1314.2 (by decide +kernel)
  (Tape.paid_next m1315.2 (by decide +kernel)
  (Tape.paid_next m1316.2 (by decide +kernel)
  (Tape.paid_next m1317.2 (by decide +kernel)
  (Tape.paid_next m1318.2 (by decide +kernel)
  (Tape.paid_next m1319.2 (by decide +kernel)
  (Tape.paid_next m1320.2 (by decide +kernel)
  (Tape.paid_next m1321.2 (by decide +kernel)
  (Tape.paid_next m1322.2 (by decide +kernel)
  (Tape.paid_next m1323.2 (by decide +kernel)
  (Tape.paid_stop m1324.2 (by decide +kernel))))))))))))

def e1325 := tape.bill axis 1008296 43752 (sectionQ pool 5737 11) 360 367719 0x3df7dbbf7dbed7ddfbdfdedfdf73f6f6fb7ef7ef7befbf7df7bdfb7deef5fdf7dfdefbf7bf7ab5ab77bebddef7defddfbefbfbefbbbbdf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1325 : {n : Nat // e1325 = n} := by
  have h : e1325 = e1325 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1326 := tape.bill axis 1008296 367719 (P m1325.1) 297 964400 0x3beefbbe5b76a57eab56dfefbb7b76b2dbdf75ebeeef7bdb76aeeb7dfead52ab56b56d5ef7deeaab5aaaaaaaaaaaefbfbeadddddbffaaad5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1326 : {n : Nat // e1326 = n} := by
  have h : e1326 = e1326 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f285 := Tape.Logged.note
  (Tape.paid_next m1325.2 (by decide +kernel)
  (Tape.paid_stop m1326.2 (by decide +kernel)))

def e1327 := tape.bill axis 1008296 964400 (sectionQ pool 5748 12) 297 86605 0xffad556d6aaaaad6b5d7ff555b6df6f557edafbdeb755bb775f74ef777b56fdffead56afb774bbddb5ddeeef6efffd6aad6b4b6d6eb5766dddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1327 : {n : Nat // e1327 = n} := by
  have h : e1327 = e1327 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1328 := tape.bill axis 1008296 86605 (P m1327.1) 104 191439 0x1f7aef75f67bbb5ddefdf7bbf7c9db73ffead69 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1328 : {n : Nat // e1328 = n} := by
  have h : e1328 = e1328 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f286 := Tape.Logged.note
  (Tape.paid_next m1327.2 (by decide +kernel)
  (Tape.paid_stop m1328.2 (by decide +kernel)))

def a261 := [R m1176.1,R m1175.1,R m1174.1,R m1173.1,R m1172.1]

def b261 := (U a261).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c261 : {n : Nat // b261 = n} := by
  have h : b261 = b261 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g261 := Sparse.Dispatch.restored c261.2 (by decide +kernel)

def a262 := [R m1171.1,R m1170.1,R m1169.1,R m1168.1]

def b262 := (U a262).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c262 : {n : Nat // b262 = n} := by
  have h : b262 = b262 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g262 := Sparse.Dispatch.restored c262.2 (by decide +kernel)

def a263 := [R m1167.1,R m1166.1,R m1165.1,R m1164.1,R m1186.1]

def b263 := (U a263).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c263 : {n : Nat // b263 = n} := by
  have h : b263 = b263 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g263 := Sparse.Dispatch.restored c263.2 (by decide +kernel)

def a264 := [R m1185.1,R m1184.1,R m1183.1,R m1182.1]

def b264 := (U a264).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c264 : {n : Nat // b264 = n} := by
  have h : b264 = b264 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g264 := Sparse.Dispatch.restored c264.2 (by decide +kernel)

def a265 := [R m1181.1,R m1180.1,R m1179.1,R m1178.1]

def b265 := (U a265).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c265 : {n : Nat // b265 = n} := by
  have h : b265 = b265 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g265 := Sparse.Dispatch.restored c265.2 (by decide +kernel)

def a266 := [R m1177.1,R m1189.1,R m1188.1,R m1187.1,R m1191.1,R m1190.1]

def b266 := (U a266).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c266 : {n : Nat // b266 = n} := by
  have h : b266 = b266 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g266 := Sparse.Dispatch.restored c266.2 (by decide +kernel)

def a267 := [R m1193.1,R m1192.1,R m1195.1,R m1194.1,R m1197.1,R m1196.1]

def b267 := (U a267).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c267 : {n : Nat // b267 = n} := by
  have h : b267 = b267 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g267 := Sparse.Dispatch.restored c267.2 (by decide +kernel)

def a268 := [R m1198.1,R m1199.1,R m1214.1,R m1213.1,R m1212.1]

def b268 := (U a268).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c268 : {n : Nat // b268 = n} := by
  have h : b268 = b268 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g268 := Sparse.Dispatch.restored c268.2 (by decide +kernel)

def a269 := [R m1211.1,R m1210.1,R m1209.1,R m1208.1]

def b269 := (U a269).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c269 : {n : Nat // b269 = n} := by
  have h : b269 = b269 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g269 := Sparse.Dispatch.restored c269.2 (by decide +kernel)

def a270 := [R m1207.1,R m1206.1,R m1205.1,R m1204.1]

def b270 := (U a270).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c270 : {n : Nat // b270 = n} := by
  have h : b270 = b270 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g270 := Sparse.Dispatch.restored c270.2 (by decide +kernel)

def a271 := [R m1203.1,R m1202.1,R m1201.1,R m1200.1,R m1223.1]

def b271 := (U a271).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c271 : {n : Nat // b271 = n} := by
  have h : b271 = b271 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g271 := Sparse.Dispatch.restored c271.2 (by decide +kernel)

def a272 := [R m1222.1,R m1221.1,R m1220.1,R m1219.1]

def b272 := (U a272).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c272 : {n : Nat // b272 = n} := by
  have h : b272 = b272 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g272 := Sparse.Dispatch.restored c272.2 (by decide +kernel)

def a273 := [R m1218.1,R m1217.1,R m1216.1,R m1215.1,R m1254.1]

def b273 := (U a273).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c273 : {n : Nat // b273 = n} := by
  have h : b273 = b273 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g273 := Sparse.Dispatch.restored c273.2 (by decide +kernel)

def a274 := [R m1253.1,R m1252.1,R m1251.1,R m1250.1]

def b274 := (U a274).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c274 : {n : Nat // b274 = n} := by
  have h : b274 = b274 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g274 := Sparse.Dispatch.restored c274.2 (by decide +kernel)

def a275 := [R m1249.1,R m1248.1,R m1247.1,R m1246.1]

def b275 := (U a275).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c275 : {n : Nat // b275 = n} := by
  have h : b275 = b275 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g275 := Sparse.Dispatch.restored c275.2 (by decide +kernel)

def a276 := [R m1245.1,R m1244.1,R m1243.1,R m1242.1]

def b276 := (U a276).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c276 : {n : Nat // b276 = n} := by
  have h : b276 = b276 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g276 := Sparse.Dispatch.restored c276.2 (by decide +kernel)

def a277 := [R m1241.1,R m1240.1,R m1239.1,R m1238.1]

def b277 := (U a277).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c277 : {n : Nat // b277 = n} := by
  have h : b277 = b277 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g277 := Sparse.Dispatch.restored c277.2 (by decide +kernel)

def a278 := [R m1237.1,R m1236.1,R m1235.1,R m1234.1]

def b278 := (U a278).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c278 : {n : Nat // b278 = n} := by
  have h : b278 = b278 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g278 := Sparse.Dispatch.restored c278.2 (by decide +kernel)

def a279 := [R m1233.1,R m1232.1,R m1231.1,R m1230.1]

def b279 := (U a279).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c279 : {n : Nat // b279 = n} := by
  have h : b279 = b279 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g279 := Sparse.Dispatch.restored c279.2 (by decide +kernel)

def a280 := [R m1229.1,R m1228.1,R m1227.1,R m1226.1]

def b280 := (U a280).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c280 : {n : Nat // b280 = n} := by
  have h : b280 = b280 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g280 := Sparse.Dispatch.restored c280.2 (by decide +kernel)

def a281 := [R m1225.1,R m1224.1,R m1256.1,R m1255.1,R m1268.1]

def b281 := (U a281).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c281 : {n : Nat // b281 = n} := by
  have h : b281 = b281 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g281 := Sparse.Dispatch.restored c281.2 (by decide +kernel)

def a282 := [R m1267.1,R m1266.1,R m1265.1,R m1264.1]

def b282 := (U a282).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c282 : {n : Nat // b282 = n} := by
  have h : b282 = b282 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g282 := Sparse.Dispatch.restored c282.2 (by decide +kernel)

def a283 := [R m1263.1,R m1262.1,R m1261.1,R m1260.1]

def b283 := (U a283).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c283 : {n : Nat // b283 = n} := by
  have h : b283 = b283 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g283 := Sparse.Dispatch.restored c283.2 (by decide +kernel)

def a284 := [R m1259.1,R m1258.1,R m1257.1,R m1272.1,R m1271.1]

def b284 := (U a284).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c284 : {n : Nat // b284 = n} := by
  have h : b284 = b284 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g284 := Sparse.Dispatch.restored c284.2 (by decide +kernel)

def a285 := [R m1270.1,R m1269.1,R m1276.1,R m1275.1,R m1274.1]

def b285 := (U a285).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c285 : {n : Nat // b285 = n} := by
  have h : b285 = b285 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g285 := Sparse.Dispatch.restored c285.2 (by decide +kernel)

def a286 := [R m1273.1,R m1286.1,R m1285.1,R m1284.1,R m1283.1]

def b286 := (U a286).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c286 : {n : Nat // b286 = n} := by
  have h : b286 = b286 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g286 := Sparse.Dispatch.restored c286.2 (by decide +kernel)

def a287 := [R m1282.1,R m1281.1,R m1280.1,R m1279.1]

def b287 := (U a287).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c287 : {n : Nat // b287 = n} := by
  have h : b287 = b287 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g287 := Sparse.Dispatch.restored c287.2 (by decide +kernel)

def a288 := [R m1278.1,R m1277.1,R m1288.1,R m1287.1,R m1295.1]

def b288 := (U a288).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c288 : {n : Nat // b288 = n} := by
  have h : b288 = b288 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g288 := Sparse.Dispatch.restored c288.2 (by decide +kernel)

def a289 := [R m1294.1,R m1293.1,R m1292.1,R m1291.1]

def b289 := (U a289).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c289 : {n : Nat // b289 = n} := by
  have h : b289 = b289 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g289 := Sparse.Dispatch.restored c289.2 (by decide +kernel)

def a290 := [R m1290.1,R m1289.1,R m1297.1,R m1296.1]

def b290 := (U a290).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c290 : {n : Nat // b290 = n} := by
  have h : b290 = b290 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g290 := Sparse.Dispatch.restored c290.2 (by decide +kernel)

def a291 := [R m1300.1,R m1299.1,R m1298.1,R m1302.1]

def b291 := (U a291).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c291 : {n : Nat // b291 = n} := by
  have h : b291 = b291 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g291 := Sparse.Dispatch.restored c291.2 (by decide +kernel)

def a292 := [R m1301.1,R m1304.1,R m1303.1,R m1306.1]

def b292 := (U a292).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c292 : {n : Nat // b292 = n} := by
  have h : b292 = b292 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g292 := Sparse.Dispatch.restored c292.2 (by decide +kernel)

def a293 := [R m1305.1,R m1308.1,R m1307.1,R m1310.1,R m1309.1,R m1311.1,R m1313.1]

def b293 := (U a293).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c293 : {n : Nat // b293 = n} := by
  have h : b293 = b293 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g293 := Sparse.Dispatch.restored c293.2 (by decide +kernel)

def a294 := [R m1312.1,R m1324.1,R m1323.1,R m1322.1]

def b294 := (U a294).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c294 : {n : Nat // b294 = n} := by
  have h : b294 = b294 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g294 := Sparse.Dispatch.restored c294.2 (by decide +kernel)

def a295 := [R m1321.1,R m1320.1,R m1319.1,R m1318.1]

def b295 := (U a295).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c295 : {n : Nat // b295 = n} := by
  have h : b295 = b295 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g295 := Sparse.Dispatch.restored c295.2 (by decide +kernel)

def a296 := [R m1317.1,R m1316.1,R m1315.1,R m1314.1]

def b296 := (U a296).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c296 : {n : Nat // b296 = n} := by
  have h : b296 = b296 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g296 := Sparse.Dispatch.restored c296.2 (by decide +kernel)

def a297 := [R m1326.1,R m1325.1,R m1328.1,R m1327.1]

def b297 := (U a297).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c297 : {n : Nat // b297 = n} := by
  have h : b297 = b297 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g297 := Sparse.Dispatch.restored c297.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg7 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f256 (Tape.Folder.link f257 f258)) (Tape.Folder.link (Tape.Folder.link f259 f260) (Tape.Folder.link f261 f262))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f263 f264) (Tape.Folder.link f265 f266)) (Tape.Folder.link (Tape.Folder.link f267 f268) (Tape.Folder.link f269 f270)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f271 f272) (Tape.Folder.link f273 f274)) (Tape.Folder.link (Tape.Folder.link f275 f276) (Tape.Folder.link f277 f278))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f279 f280) (Tape.Folder.link f281 f282)) (Tape.Folder.link (Tape.Folder.link f283 f284) (Tape.Folder.link f285 f286)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered7 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g261 g262) (TotalsOf.link g263 g264)) (TotalsOf.link (TotalsOf.link g265 g266) (TotalsOf.link g267 (TotalsOf.link g268 g269)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g270 g271) (TotalsOf.link g272 g273)) (TotalsOf.link (TotalsOf.link g274 g275) (TotalsOf.link g276 (TotalsOf.link g277 g278))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g279 g280) (TotalsOf.link g281 g282)) (TotalsOf.link (TotalsOf.link g283 g284) (TotalsOf.link g285 (TotalsOf.link g286 g287)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g288 g289) (TotalsOf.link g290 (TotalsOf.link g291 g292))) (TotalsOf.link (TotalsOf.link g293 g294) (TotalsOf.link g295 (TotalsOf.link g296 g297))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total7 : TotalsOf leg7.logs := gathered7

def checkpoint7 := total7.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache7 : {n : Nat // checkpoint7 = n} := by
  have h : checkpoint7 = checkpoint7 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net7 := total7.cache cache7.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
