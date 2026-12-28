import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e2318 := tape.bill axis 1008296 7659 (sectionQ pool 6801 18) 272 1008106 0x1ad555b6eddbaeaaa96b6db6db5ad56db6f6db5aaab5b6edddbb76eddb6d75aab5ad36eb6d556db6d75ad6dbb6b5ad6edaaadb6d56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2318 : {n : Nat // e2318 = n} := by
  have h : e2318 = e2318 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2319 := tape.bill axis 1008296 1008106 (P m2318.1) 277 708067 0xffffffffff555d7556b5bb76edd555ad6eddbaeaad6b6ddbbb7b7b6db76ed6b556b5bb776edddddddbb6db36feb56b556aad6ad55ad6d6b6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2319 : {n : Nat // e2319 = n} := by
  have h : e2319 = e2319 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2320 := tape.bill axis 1008296 708067 (P m2319.1) 295 344426 0x5ad6afd6aaa96dbb57776eddd75aadb6b76eddddb4beaaaaaaaab55aaaab555555557eb5ad6b5ad6dad6b6d6ab6d7552d6b5edb4dd5ddbb76b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2320 : {n : Nat // e2320 = n} := by
  have h : e2320 = e2320 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2321 := tape.bill axis 1008296 344426 (P m2320.1) 294 372954 0x555ad6eddbbbbb76edb556f55555aaad555555555555555d5b6d6b5ad6db55b6b5adaab6b5ad77ad6aadb6ddbb76ad6b5adb6dddddddddad6fd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2321 : {n : Nat // e2321 = n} := by
  have h : e2321 = e2321 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2322 := tape.bill axis 1008296 372954 (P m2321.1) 309 213678 0x5b4dbb76d6aaad4eddbb76b5aad6db76af6ee6eeeddb6db5dbb5aaab5bb76eeeeddd5dbb55b6daaadb6aadb76d56b6d6a5b6bdd9dddbb6db6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2322 : {n : Nat // e2322 = n} := by
  have h : e2322 = e2322 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2323 := tape.bill axis 1008296 213678 (P m2322.1) 330 507468 0xb75ad4b76edd9dddd5e53aba95f7b7defbfbeff7df7bf7ebfdef76eef6db77efbfbb756d6aaaab76ad5bbb6b5bbb6b5c9ed5f7f5b5ab6b6db55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2323 : {n : Nat // e2323 = n} := by
  have h : e2323 = e2323 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2324 := tape.bill axis 1008296 507468 (P m2323.1) 346 280253 0xd7775adfdfd56b5ddb6d5dad57df776f77beeef77bddeedef7aef6fddee76efb79def7bddefbaefbefdeeebf7bdf7ddf77f7db76fd6b5ad6db5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2324 : {n : Nat // e2324 = n} := by
  have h : e2324 = e2324 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f408 := Tape.Logged.note
  (Tape.paid_next m2318.2 (by decide +kernel)
  (Tape.paid_next m2319.2 (by decide +kernel)
  (Tape.paid_next m2320.2 (by decide +kernel)
  (Tape.paid_next m2321.2 (by decide +kernel)
  (Tape.paid_next m2322.2 (by decide +kernel)
  (Tape.paid_next m2323.2 (by decide +kernel)
  (Tape.paid_stop m2324.2 (by decide +kernel))))))))

def e2325 := tape.bill axis 1008296 280253 (sectionQ pool 6819 19) 344 412090 0xed2dbb775eeeddbbaeeeef577bef6ef7baef75df5eebfdfdbbbbeeb5edbdeeb6ed6bdb6eef5b5b75b7555adaf3df76f7bef77deef7dbebefefb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2325 : {n : Nat // e2325 = n} := by
  have h : e2325 = e2325 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2326 := tape.bill axis 1008296 412090 (P m2325.1) 297 143339 0xdeb6b6edddbd5b755ad555555555b6b557eeaaaab6dab75bd75b56dd6f5b55eb76f5d75eaaaaaaad6ad6b6b6d6deb57b6ddeef75bddef6ddebb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2326 : {n : Nat // e2326 = n} := by
  have h : e2326 = e2326 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2327 := tape.bill axis 1008296 143339 (P m2326.1) 2 3865 0x15 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2327 : {n : Nat // e2327 = n} := by
  have h : e2327 = e2327 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f409 := Tape.Logged.note
  (Tape.paid_next m2325.2 (by decide +kernel)
  (Tape.paid_next m2326.2 (by decide +kernel)
  (Tape.paid_stop m2327.2 (by decide +kernel))))

def e2328 := tape.bill axis 1008296 3865 (sectionQ pool 6838 14) 341 295482 0xeabef7f6f7beefefddddf7debdfbf7adef6f6df5e7bde9becddd7bbdef7bbddbdddeeeed6af7bf5aa9aadab55a9bb5b6fab75bb55bb6d77769a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2328 : {n : Nat // e2328 = n} := by
  have h : e2328 = e2328 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2329 := tape.bill axis 1008296 295482 (P m2328.1) 137 784916 0x7775edbdeefbfeab5b5abb5b6d5b76ef5abbfb55b56b55b6d6b6eed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2329 : {n : Nat // e2329 = n} := by
  have h : e2329 = e2329 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f410 := Tape.Logged.note
  (Tape.paid_next m2328.2 (by decide +kernel)
  (Tape.paid_stop m2329.2 (by decide +kernel)))

def e2330 := tape.bill axis 1008296 784916 (sectionQ pool 6852 10) 310 466089 0xaab6b5b569d6b6edbb57776f555555557dab5ab6d4b5ab5ad6b6d5b6b5b6dbf7ef7beeedacf6daeef776eeef7bb5dddb6f75babf6feb6d6d56d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2330 : {n : Nat // e2330 = n} := by
  have h : e2330 = e2330 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2331 := tape.bill axis 1008296 466089 (P m2330.1) 170 976472 0x16ead755d5ab6be75a6d35bbb5aedaab5af775b7bbb6dabfafeadab556d6db6daad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2331 : {n : Nat // e2331 = n} := by
  have h : e2331 = e2331 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f411 := Tape.Logged.note
  (Tape.paid_next m2330.2 (by decide +kernel)
  (Tape.paid_stop m2331.2 (by decide +kernel)))

def e2332 := tape.bill axis 1008296 976472 (sectionQ pool 6862 12) 298 256860 0xb55b6aab6da9b5db6dd5aaead6aaaaaaaaaf5576b56dadbbbb6dd755dbadb6b55f6d77dbead6ad6ad6ad5ad5ad5bb5a6d6ddad76a6ead756db7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2332 : {n : Nat // e2332 = n} := by
  have h : e2332 = e2332 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2333 := tape.bill axis 1008296 256860 (P m2332.1) 246 232538 0x779557eaadaab5ab6dab6ad6b76d7f76bef6bddaef7dd77befded76fdf77ddeede777bbddd7bdf757dd5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2333 : {n : Nat // e2333 = n} := by
  have h : e2333 = e2333 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f412 := Tape.Logged.note
  (Tape.paid_next m2332.2 (by decide +kernel)
  (Tape.paid_stop m2333.2 (by decide +kernel)))

def e2334 := tape.bill axis 1008296 232538 (sectionQ pool 6874 15) 326 36452 0xf7db6f7776f7769befb76e5aaaaaaaaaaaaaabf56b6dd76dddb7dbbb776d5555f3f5b5b6d5bb6bb5db5aabdf7defbcfbbf7ddf7df7ef7befbde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2334 : {n : Nat // e2334 = n} := by
  have h : e2334 = e2334 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2335 := tape.bill axis 1008296 36452 (P m2334.1) 339 249076 0xbef5d2f6b5bd76bb6abb3ff76ed59eef6eedbddebbbbbdbbbbb5dbbbdf6abb7577bdb6eeadddf776efbbb6ddad7bd577b77bdddeeddf76efdbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2335 : {n : Nat // e2335 = n} := by
  have h : e2335 = e2335 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2336 := tape.bill axis 1008296 249076 (P m2335.1) 187 7146 0x5bb75ffd7bde6def776f7777bef7bbbddecd5b75b5bb5bbb6bb6f6aaad5555555555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2336 : {n : Nat // e2336 = n} := by
  have h : e2336 = e2336 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f413 := Tape.Logged.note
  (Tape.paid_next m2334.2 (by decide +kernel)
  (Tape.paid_next m2335.2 (by decide +kernel)
  (Tape.paid_stop m2336.2 (by decide +kernel))))

def e2337 := tape.bill axis 1008296 7146 (sectionQ pool 6889 12) 323 995591 0xdad5776dab5d76b76eeedbb7afdcef7df6fbefef7ddfbd3edbdefdd6ebf7bbddaef67edf7bb7edef77f7bef77efdfbbf7dfff707ffffffaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2337 : {n : Nat // e2337 = n} := by
  have h : e2337 = e2337 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2338 := tape.bill axis 1008296 995591 (P m2337.1) 270 508135 0xaaaf54b6dad6b5b6db5ad6b76edad6b5bb6d6d6b55adb4eddba76ed6aaa96db6eeea9dafbfffffffffffeb5ad55b6ab5aab5ad6956b5ad6d6f9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2338 : {n : Nat // e2338 = n} := by
  have h : e2338 = e2338 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2339 := tape.bill axis 1008296 508135 (P m2338.1) 89 976733 0x15a95fffffaaaadad5535b6bfffffd55aab5ad5aad7d6d5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2339 : {n : Nat // e2339 = n} := by
  have h : e2339 = e2339 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f414 := Tape.Logged.note
  (Tape.paid_next m2337.2 (by decide +kernel)
  (Tape.paid_next m2338.2 (by decide +kernel)
  (Tape.paid_stop m2339.2 (by decide +kernel))))

def e2340 := tape.bill axis 1008296 976733 (sectionQ pool 6901 4) 198 1002842 0x1ffad556d6d6ad5b6ab6d6d6d6bb777fbbffffffaab5ad2db5b5ab6d555555adb5aadb6b6d6ab576ad5d5dbb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2340 : {n : Nat // e2340 = n} := by
  have h : e2340 = e2340 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f415 := Tape.Logged.note
  (Tape.paid_stop m2340.2 (by decide +kernel))

def e2341 := tape.bill axis 1008296 1002842 (sectionQ pool 6905 10) 229 964847 0xffffffffaaab5aaaad5b6bfbffdfffffeaaab556aab5af777b7ad7dddb7bfbeaaaaaaaaaaaaaaaaad5555555555556aaaaab5555555aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2341 : {n : Nat // e2341 = n} := by
  have h : e2341 = e2341 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2342 := tape.bill axis 1008296 964847 (P m2341.1) 236 905873 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadaaaaaaad555555555555555555556aaaaaab6aaaaaaaaaaaaab555555556aaaaaab6aaaaaab5aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2342 : {n : Nat // e2342 = n} := by
  have h : e2342 = e2342 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2343 := tape.bill axis 1008296 905873 (P m2342.1) 259 509793 0xadaaaaaaab6aaaaaab6d5555556aaaaaaab55555555b55555556ad5555556b55555556db5555555b6aaaaaf6db6ddbaebaaab5b69b6db6b5556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2343 : {n : Nat // e2343 = n} := by
  have h : e2343 = e2343 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2344 := tape.bill axis 1008296 509793 (P m2343.1) 286 487420 0xb6dadb6db6d6b556b5b6db76ebaeaaad6db5b6d6b556aad6b6db6edd75d555adad6db6db6b555635b4db76eb5aaaaad6db6ddbb75d555556b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2344 : {n : Nat // e2344 = n} := by
  have h : e2344 = e2344 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2345 := tape.bill axis 1008296 487420 (P m2344.1) 297 972718 0xa6edd75d55aab5adb6eddbaebaaaaad6b6dba76eddad6aaad6db6ddbb6db5ad55ad6d35b6db6daeaaaaaa5b7dddddd9db6dbb76eeb5556b76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2345 : {n : Nat // e2345 = n} := by
  have h : e2345 = e2345 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2346 := tape.bill axis 1008296 972718 (P m2345.1) 314 287311 0xdd3b77776eddb0d6b56ba96db5bb76eadeef7776edb6dad7556b5b6d6db76edddd5bb76db6eddaeb556b5bb76d5bbbabbb7b5b3abb776eb5556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2346 : {n : Nat // e2346 = n} := by
  have h : e2346 = e2346 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2347 := tape.bill axis 1008296 287311 (P m2346.1) 320 296207 0xb5b6ddbb75bbdbd5eeddbb76eddb6b5aab5adb6f6f6ef77b7bbd5bb76db6ebaab556a5b7db4db76eddddd75d6b7b56eceeeeddad6b5bb76eddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2347 : {n : Nat // e2347 = n} := by
  have h : e2347 = e2347 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2348 := tape.bill axis 1008296 296207 (P m2347.1) 313 278717 0xb6dad6b5bb56edededb6b5ad6b76f6b6f6db5ad6b5ab76eddb6d6b5ad6f6eeeeeeeeeeebaad6db7bbdddbb77776b5ad6b7b5b7b7b6dad6b5add false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2348 : {n : Nat // e2348 = n} := by
  have h : e2348 = e2348 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2349 := tape.bill axis 1008296 278717 (P m2348.1) 309 339175 0x5ddddddddd75d555575adbbbad6d5b5b76e9ab76ddab76dd56bb75ad76d6b6f76b5b7775adbb6b5b76eb5b6ddbad6ddddb5aaddb5adbdddab5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2349 : {n : Nat // e2349 = n} := by
  have h : e2349 = e2349 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2350 := tape.bill axis 1008296 339175 (P m2349.1) 319 601865 0xbdbad6eeddab5bb6b56edddad6ddbb6b52eded55afdb777b6edd6b5ddddb6eab757bbbbb6eb6eddbdbbb75ad76f776d3bbb5adef7776dd6b6ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2350 : {n : Nat // e2350 = n} := by
  have h : e2350 = e2350 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2351 := tape.bill axis 1008296 601865 (P m2350.1) 323 827146 0xddedeedd6b5deef77776b5b56f7bbbdab6eed6ed9deef76eb5ad6f776adb5d76bdffdef7df7be7efb75ad6b76edad54d34ddaadb6edd6b5b6e9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2351 : {n : Nat // e2351 = n} := by
  have h : e2351 = e2351 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2352 := tape.bill axis 1008296 827146 (P m2351.1) 260 155228 0x35d6b53b76d6b52ddb6d56b6ddb5aa9b6dbb5aadb6dbb5aad6edbb5d56d3b6dad56b76db5ad6b76edad56b76eddb55adb76bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2352 : {n : Nat // e2352 = n} := by
  have h : e2352 = e2352 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f416 := Tape.Logged.note
  (Tape.paid_next m2341.2 (by decide +kernel)
  (Tape.paid_next m2342.2 (by decide +kernel)
  (Tape.paid_next m2343.2 (by decide +kernel)
  (Tape.paid_next m2344.2 (by decide +kernel)
  (Tape.paid_next m2345.2 (by decide +kernel)
  (Tape.paid_next m2346.2 (by decide +kernel)
  (Tape.paid_next m2347.2 (by decide +kernel)
  (Tape.paid_next m2348.2 (by decide +kernel)
  (Tape.paid_next m2349.2 (by decide +kernel)
  (Tape.paid_next m2350.2 (by decide +kernel)
  (Tape.paid_next m2351.2 (by decide +kernel)
  (Tape.paid_stop m2352.2 (by decide +kernel)))))))))))))

def e2353 := tape.bill axis 1008296 155228 (sectionQ pool 6915 11) 130 1008212 0x17f0000035555555555555555555555555555555555555555555555555555555555e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2353 : {n : Nat // e2353 = n} := by
  have h : e2353 = e2353 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2354 := tape.bill axis 1008296 1008212 (P m2353.1) 89 971057 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd555555555555555555555555555555555555555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2354 : {n : Nat // e2354 = n} := by
  have h : e2354 = e2354 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2355 := tape.bill axis 1008296 971057 (P m2354.1) 268 627884 0xaaaaaaaaaaaaafdad556b5aab6b55536aaad6aab5ad56b5ad6b5ad6ab6d6aab6d555ad6b5ad6b555b6b5569b6ab5ad6b55b6b556b5ad6b5ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2355 : {n : Nat // e2355 = n} := by
  have h : e2355 = e2355 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2356 := tape.bill axis 1008296 627884 (P m2355.1) 285 357100 0xaadb5aad6dad556db555ad6b555b6d6b5ad6daaab5ad6ab5b6d556b5b6aaad6b5aaadb6b5ad6db6aadfd6b6db6eddbbbbb76edb6daeaaad6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2356 : {n : Nat // e2356 = n} := by
  have h : e2356 = e2356 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2357 := tape.bill axis 1008296 357100 (P m2356.1) 316 459072 0xdededededb6edb6b5d555addbdbd9d5ba76db76db5d6b5ad36eddbbb7576eceeeeebab5aaab5ab76ef7bdbdbdbbbbbb6d6b5556b6db6eddddde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2357 : {n : Nat // e2357 = n} := by
  have h : e2357 = e2357 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2358 := tape.bill axis 1008296 459072 (P m2357.1) 314 305303 0x56ededdddbb76b5ad6d6b76eaead5bb5b7776db6b5556fdd6b5bb76eeed556b5bbbbbbb5ad6db6eddddbb5ad6b7a74eddd75ad6b66ed9bbaeb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2358 : {n : Nat // e2358 = n} := by
  have h : e2358 = e2358 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2359 := tape.bill axis 1008296 305303 (P m2358.1) 314 432089 0xaddbb76f6d2d56dbb7777776ed6ab5adeddbbbbaeab5bb76eeedb6d56b6dbb74eddd75d56b76eeededb6b5adb55b6eafdeed6b556b5bb76ebaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2359 : {n : Nat // e2359 = n} := by
  have h : e2359 = e2359 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2360 := tape.bill axis 1008296 432089 (P m2359.1) 340 117031 0x55addbb76ebaab5addbb76ed7df77b7ddddf6ed5aef7bbdedf6ddeeeedb6ebbbdf77d5f6fbbbbbdeeeddbdef77bdefbbdbeddbb6dbb7b77bef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2360 : {n : Nat // e2360 = n} := by
  have h : e2360 = e2360 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2361 := tape.bill axis 1008296 117031 (P m2360.1) 336 104276 0x5f6f77776bb6b5db5db6bbb4b76d5eddbbdbb77b6bbdb5f76d7dbb5eeeaeed77455eed6edbbb5f6d7bb55ddaedbbbaddabfd4dedddeeefb5f7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2361 : {n : Nat // e2361 = n} := by
  have h : e2361 = e2361 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2362 := tape.bill axis 1008296 104276 (P m2361.1) 345 313108 0xbdeed6db63bb9f7beeedbbdbad75ef7bef7dbeeef7bddb5dbb76df7bbf6fbdef777b75d7aef76eedded76f6b75ee7b75ddeeedb777da6b6fbdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2362 : {n : Nat // e2362 = n} := by
  have h : e2362 = e2362 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2363 := tape.bill axis 1008296 313108 (P m2362.1) 348 787080 0xef5ddef77dadef6bbbb4eddbddb76ef7b76d7bedeaf4ebdddef6f76dbb7bbecfb7df5b7bdef7efbadbd6f77bcf7b775edbbef7def6f75b5eeef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2363 : {n : Nat // e2363 = n} := by
  have h : e2363 = e2363 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2364 := tape.bill axis 1008296 787080 (P m2363.1) 342 469548 0xddbddbb7af6ef6b5bb777eef76bdef7b6bbbbef7db56ef7eef7b6abbbdedb77b777b7dd76defbbbcd57febb6b6eb7575b5daf5db6ddbd7b6b76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2364 : {n : Nat // e2364 = n} := by
  have h : e2364 = e2364 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2365 := tape.bill axis 1008296 469548 (P m2364.1) 328 555036 0xebdbb6ebb55dbb6ed7b6dbaef7b76f6eddb776db776db6edbaeef7aeeeaaddadbb6eddddcdbddeddead6b5ef56fbdefaebb676edd6b6eeeeeda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2365 : {n : Nat // e2365 = n} := by
  have h : e2365 = e2365 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2366 := tape.bill axis 1008296 555036 (P m2365.1) 94 29544 0x1db7bb4b6d6eadddabbbb6ddeef5dbd6ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2366 : {n : Nat // e2366 = n} := by
  have h : e2366 = e2366 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f417 := Tape.Logged.note
  (Tape.paid_next m2353.2 (by decide +kernel)
  (Tape.paid_next m2354.2 (by decide +kernel)
  (Tape.paid_next m2355.2 (by decide +kernel)
  (Tape.paid_next m2356.2 (by decide +kernel)
  (Tape.paid_next m2357.2 (by decide +kernel)
  (Tape.paid_next m2358.2 (by decide +kernel)
  (Tape.paid_next m2359.2 (by decide +kernel)
  (Tape.paid_next m2360.2 (by decide +kernel)
  (Tape.paid_next m2361.2 (by decide +kernel)
  (Tape.paid_next m2362.2 (by decide +kernel)
  (Tape.paid_next m2363.2 (by decide +kernel)
  (Tape.paid_next m2364.2 (by decide +kernel)
  (Tape.paid_next m2365.2 (by decide +kernel)
  (Tape.paid_stop m2366.2 (by decide +kernel)))))))))))))))

def e2367 := tape.bill axis 1008296 29544 (sectionQ pool 6926 5) 239 934279 0x7aaaaaaaaaaaaaaaaaab6b55555555555555555555555555556b6aaaaaaaaaaaaaaaaaaaaaaaaaaaaab5b6b5aaaaaaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2367 : {n : Nat // e2367 = n} := by
  have h : e2367 = e2367 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2368 := tape.bill axis 1008296 934279 (P m2367.1) 243 913522 0x56db5ad5555555555555555555555555555b6dad55555555555555555555555555555adb6b5aaaaaaaaaaaaaaaaaaaaaaaaaaaab5adb6b5aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2368 : {n : Nat // e2368 = n} := by
  have h : e2368 = e2368 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2369 := tape.bill axis 1008296 913522 (P m2368.1) 243 893821 0xaaaaaaaaaaaaaaaaaaaaaaaab5b6db5ad555555555555555555555555555556b5b6db5aaaaaaaaaaaaaaaaaaaaaaaaaaaab5adb6b5aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2369 : {n : Nat // e2369 = n} := by
  have h : e2369 = e2369 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2370 := tape.bill axis 1008296 893821 (P m2369.1) 246 627968 0x5555555555555555570000355555555555555555555555555555db6d6aaaaab5ad6ad6aad6b6dad6aad55ad6db5ad55556b5b6d35aaaaad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2370 : {n : Nat // e2370 = n} := by
  have h : e2370 = e2370 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2371 := tape.bill axis 1008296 627968 (P m2370.1) 273 596330 0xb6b55555ad6db6d6aaaaab5b6c6b56b5556b6db6db6d6aaaab5adb6dad55556b5b6d35aab5556b6dadb6b5aaaaad636db6b556aa96b6dadb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2371 : {n : Nat // e2371 = n} := by
  have h : e2371 = e2371 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2372 := tape.bill axis 1008296 596330 (P m2371.1) 296 363559 0x555556b5b6d6b56b55555adb6dad6aaaead6db6ddbdbddddbb76b6b5aaaaad6b6db6f6f76eddbb6db6b5aaaaad6b6b56edbb777bbbb76edb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2372 : {n : Nat // e2372 = n} := by
  have h : e2372 = e2372 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2373 := tape.bill axis 1008296 363559 (P m2372.1) 307 765824 0xaab5adad6db7b7b77776addbb776b56b5556b6dadb6eddbbbbbbb76ddbb5ad55556a6db6db6dedddddddbb7b7775adad555ad6d6db6de9ddddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2373 : {n : Nat // e2373 = n} := by
  have h : e2373 = e2373 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2374 := tape.bill axis 1008296 765824 (P m2373.1) 316 291239 0x6ddbdb76db6dddd3db6db5d55ad6b6b76edd6f7b7a7bb76edb6b5d555adb6dbb76ef75b7b774cdb6daebaab5ab5bb76ef77b7bbb376cdb6dad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2374 : {n : Nat // e2374 = n} := by
  have h : e2374 = e2374 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2375 := tape.bill axis 1008296 291239 (P m2374.1) 311 431621 0xad6b6dadb6dbdaddeeeeddb6dddbb6eb5556b5b6ddbb7bddacf75566ddb6eddbbad6aad6b6a76edfd75addb6ab5bb6b54daaeb5adb5d6b5bb6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2375 : {n : Nat // e2375 = n} := by
  have h : e2375 = e2375 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2376 := tape.bill axis 1008296 431621 (P m2375.1) 298 535926 0xab6ddb5a96ddbaeb5bb6dab5b6edad6b76daad6edd6b5addb55553b75d6b5adb6b55b76ebaad6edad6b5bb6ed55b6dbad56b76af56b76eddbb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2376 : {n : Nat // e2376 = n} := by
  have h : e2376 = e2376 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2377 := tape.bill axis 1008296 535926 (P m2376.1) 318 255931 0xdb6b5ad6f77774eeeebaadb76eef77bbbbad6b5addbb3bbb6dad6b5addbddeeb6d35d6b5addbdbdadb6dbad4b5bb7bbd3db6db5ad6b7b5b7b3d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2377 : {n : Nat // e2377 = n} := by
  have h : e2377 = e2377 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2378 := tape.bill axis 1008296 255931 (P m2377.1) 75 7705 0x16db6b55adb6fddb6fbedfbdf75 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2378 : {n : Nat // e2378 = n} := by
  have h : e2378 = e2378 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f418 := Tape.Logged.note
  (Tape.paid_next m2367.2 (by decide +kernel)
  (Tape.paid_next m2368.2 (by decide +kernel)
  (Tape.paid_next m2369.2 (by decide +kernel)
  (Tape.paid_next m2370.2 (by decide +kernel)
  (Tape.paid_next m2371.2 (by decide +kernel)
  (Tape.paid_next m2372.2 (by decide +kernel)
  (Tape.paid_next m2373.2 (by decide +kernel)
  (Tape.paid_next m2374.2 (by decide +kernel)
  (Tape.paid_next m2375.2 (by decide +kernel)
  (Tape.paid_next m2376.2 (by decide +kernel)
  (Tape.paid_next m2377.2 (by decide +kernel)
  (Tape.paid_stop m2378.2 (by decide +kernel)))))))))))))

def e2379 := tape.bill axis 1008296 7705 (sectionQ pool 6931 19) 253 766225 0xaaadaaaaaaaaaaaaaaad5b56aaaaaab6b6aaaab6ad5556adaaab6b6aad6d5556aaab56aad5556aad5aab5555aab5555aab556ad55aab556aad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2379 : {n : Nat // e2379 = n} := by
  have h : e2379 = e2379 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2380 := tape.bill axis 1008296 766225 (P m2379.1) 312 285269 0xad6aad55aab7fb5b6db76eeeddb76dad5ad6b6dadcbb7777777676ed6bad6b65bb76eeeeddbb6db6b5556b5bdbdeef56b7b76eeeddbb5ad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2380 : {n : Nat // e2380 = n} := by
  have h : e2380 = e2380 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2381 := tape.bill axis 1008296 285269 (P m2380.1) 298 645731 0xaddbbbabddadbb6daabaab5adedcf77bbddeef76edb6dad6b5a6d6eddeeaf55aadaad56ab6adaad5b55ab6ad56ab56d5b56adab55ab6b6ad5b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2381 : {n : Nat // e2381 = n} := by
  have h : e2381 = e2381 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2382 := tape.bill axis 1008296 645731 (P m2381.1) 298 308334 0xb56ab56ad5b5b56b6ad5ab6b6b6ad5ab56b6b6ad5ab56b56d6d55f77b5ad6dbbb7b5d6baeddddad6ddbdbbad6bb76f6ed6abb76eddd6b6edddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2382 : {n : Nat // e2382 = n} := by
  have h : e2382 = e2382 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2383 := tape.bill axis 1008296 308334 (P m2382.1) 314 300053 0x5dd6b5b4eeddaeb5aeeeead6b5addbb6edab5bb76f6eeb55dbbbb7b5d75ad6fbbb775b76eed75aeddddb5adbdbb56b7776d6bdbdbb6b5aeded6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2383 : {n : Nat // e2383 = n} := by
  have h : e2383 = e2383 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2384 := tape.bill axis 1008296 300053 (P m2383.1) 319 247801 0x56ed5db75adbb3b776b76edb6b5b777776addbbbb6dad6eedeeb5b76edd5dbedaeb5b76f776dab76f76dd6b6f476f6b5dbb7bb6d6b76eeedad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2384 : {n : Nat // e2384 = n} := by
  have h : e2384 = e2384 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2385 := tape.bill axis 1008296 247801 (P m2384.1) 329 944076 0xb6bbbb5ad76edeb6d6b6ededdd6bb76ededdd6b5eddbbddd756ed7dddeedbadbdbba76eeb5ddeddadb6f7776dad77bbbdb75b7b7a77775dbb7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2385 : {n : Nat // e2385 = n} := by
  have h : e2385 = e2385 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2386 := tape.bill axis 1008296 944076 (P m2385.1) 335 153349 0x6edb6b5bd6ddb75d76f4eddd6bb76f777775b7b7bbeeeab77776dadb6f6eddf63dbb3bbb76edb76f6fbdefb7bbeededb5aebb7777bbededddbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2386 : {n : Nat // e2386 = n} := by
  have h : e2386 = e2386 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2387 := tape.bill axis 1008296 153349 (P m2386.1) 304 26911 0x575af5deeeef77b7bbbbb5b5b6ddddddf7b5bd6d6ab5ad55ab56db6a55b6adb55b56ad5b5b6d6d6b6b52d6b5ad6b5ad6d6d7536b7bdb555b5df false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2387 : {n : Nat // e2387 = n} := by
  have h : e2387 = e2387 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2388 := tape.bill axis 1008296 26911 (P m2387.1) 323 737363 0xbeefbdadb576edbb6eedeedbeb56f777bfaaaab56eef77bd56db6d6b777bef7b9bf7776dedeedfbddd6b6dedbb6eeddddddbabbd5b5b7efaffa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2388 : {n : Nat // e2388 = n} := by
  have h : e2388 = e2388 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2389 := tape.bill axis 1008296 737363 (P m2388.1) 115 997073 0x2adb6dbebaf7fd6b6b5ad5bdb555badeeb6aaaaaaaaaaaaad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2389 : {n : Nat // e2389 = n} := by
  have h : e2389 = e2389 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f419 := Tape.Logged.note
  (Tape.paid_next m2379.2 (by decide +kernel)
  (Tape.paid_next m2380.2 (by decide +kernel)
  (Tape.paid_next m2381.2 (by decide +kernel)
  (Tape.paid_next m2382.2 (by decide +kernel)
  (Tape.paid_next m2383.2 (by decide +kernel)
  (Tape.paid_next m2384.2 (by decide +kernel)
  (Tape.paid_next m2385.2 (by decide +kernel)
  (Tape.paid_next m2386.2 (by decide +kernel)
  (Tape.paid_next m2387.2 (by decide +kernel)
  (Tape.paid_next m2388.2 (by decide +kernel)
  (Tape.paid_stop m2389.2 (by decide +kernel))))))))))))

def e2390 := tape.bill axis 1008296 997073 (sectionQ pool 6950 13) 247 968241 0x7fd5ab6dadeeedabcbdd57dff556db6daaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2390 : {n : Nat // e2390 = n} := by
  have h : e2390 = e2390 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2391 := tape.bill axis 1008296 968241 (P m2390.1) 235 930510 0xaaad55555555555555555555555555b55555555555556aaaaaaaaaaaaadaaaaaaaaaaaaaaaaaaaaaaaaaaad6aaaaaaaaaaaaad5aaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2391 : {n : Nat // e2391 = n} := by
  have h : e2391 = e2391 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2392 := tape.bill axis 1008296 930510 (P m2391.1) 328 273671 0x55b6aaaaaaaaaaaaab6aaefbefdbeeed76ddbdefbf7bdeefbbbdbbbb9dd7bddddef6375aef77df7bd5575775eebbb76dddbab6db76db5d5d5ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2392 : {n : Nat // e2392 = n} := by
  have h : e2392 = e2392 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2393 := tape.bill axis 1008296 273671 (P m2392.1) 345 116404 0xbb76dbaeab7b6db55addbb6aaf6db77af7b6ab7bdedef77b76dbb677bf7bddf776bbdddd76edf6cf7befb9df7ddef776d4baefbbddfbdebbb9b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2393 : {n : Nat // e2393 = n} := by
  have h : e2393 = e2393 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2394 := tape.bill axis 1008296 116404 (P m2393.1) 320 607325 0xbb76ed6bf9b755bbaadb6ab6edb56d2a76eaaa6db77b777776ed5ddbb5577bbb56ddbf66edadbda56eeb6f7b56ddb6edb5ddab575576adb76ea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2394 : {n : Nat // e2394 = n} := by
  have h : e2394 = e2394 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2395 := tape.bill axis 1008296 607325 (P m2394.1) 341 102433 0xe9d5b6edd5f5bd75bdd6d77776edbbdf6fbb66def776dab7bbbdb65dbb9f6ed5d7b7baed76d577777a5bafbef76f7bbdeef6db77ddefbdbef6f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2395 : {n : Nat // e2395 = n} := by
  have h : e2395 = e2395 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2396 := tape.bill axis 1008296 102433 (P m2395.1) 353 87388 0xbbdeddb777befdef7deeedbddedd7aebf6b7bddeef777deedebb7def77eeefab6b7777bbedeeded96bdbdf7bbdedddbb7a8f5efbdeeedfbdfbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2396 : {n : Nat // e2396 = n} := by
  have h : e2396 = e2396 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2397 := tape.bill axis 1008296 87388 (P m2396.1) 346 129472 0xbddbdbbbb76f7ef7bdf7bf76edbdbb6edddf77bb6f7bbddeeeedadf7776eeb6db6dddef777b7bddd6ef6eef7b7bbdedb555db4deaeb5bbf576b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2397 : {n : Nat // e2397 = n} := by
  have h : e2397 = e2397 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2398 := tape.bill axis 1008296 129472 (P m2397.1) 299 832375 0x1bdbb76f77b6f7bdddadef7d3bbb7776f5eef76eedef7deed3775afbd555555555555555ad6d6db6d6b555555555555555555555556b56b5b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2398 : {n : Nat // e2398 = n} := by
  have h : e2398 = e2398 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2399 := tape.bill axis 1008296 832375 (P m2398.1) 327 439561 0x5b6d6b56abbfbdddddd9bb6db6b5aab5addbb77bdeef6f75edd775b57765b6ddbbb7777beeddadedb6eeeeed6d62bdb56ebd95ddd76db4dd9b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2399 : {n : Nat // e2399 = n} := by
  have h : e2399 = e2399 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2400 := tape.bill axis 1008296 439561 (P m2399.1) 99 46727 0x16aeed76eedad6eddadb5b7776b5d7a77777d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2400 : {n : Nat // e2400 = n} := by
  have h : e2400 = e2400 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f420 := Tape.Logged.note
  (Tape.paid_next m2390.2 (by decide +kernel)
  (Tape.paid_next m2391.2 (by decide +kernel)
  (Tape.paid_next m2392.2 (by decide +kernel)
  (Tape.paid_next m2393.2 (by decide +kernel)
  (Tape.paid_next m2394.2 (by decide +kernel)
  (Tape.paid_next m2395.2 (by decide +kernel)
  (Tape.paid_next m2396.2 (by decide +kernel)
  (Tape.paid_next m2397.2 (by decide +kernel)
  (Tape.paid_next m2398.2 (by decide +kernel)
  (Tape.paid_next m2399.2 (by decide +kernel)
  (Tape.paid_stop m2400.2 (by decide +kernel))))))))))))

def e2401 := tape.bill axis 1008296 46727 (sectionQ pool 6963 10) 360 168267 0x7eefbf7ddd6f7efeedd9eef7def75555fedbddf7b7bedef777dd77ecefbeddfbaf77bdf5ed77befbbbdbbddeeeddb9deef77db6cf6ef6ded9db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2401 : {n : Nat // e2401 = n} := by
  have h : e2401 = e2401 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2402 := tape.bill axis 1008296 168267 (P m2401.1) 216 1963 0x5dd7fffaaad6dad6fdb5fdfffeab6db5d5bb76e7badbb5dbb6ed6b6dbef6f7bf77deddded9d5bedbf7c true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2402 : {n : Nat // e2402 = n} := by
  have h : e2402 = e2402 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f421 := Tape.Logged.note
  (Tape.paid_next m2401.2 (by decide +kernel)
  (Tape.paid_stop m2402.2 (by decide +kernel)))

def e2403 := tape.bill axis 1008296 1963 (sectionQ pool 6973 3) 335 80717 0xdddee7b76b6bbddeeedb5baeecf7b4ed6d777bbb7bbadbdef7bdddededaabd75bddab9b76aaf6ed66dead5ddb5f6eadeeaf7badddd77bbaf74a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2403 : {n : Nat // e2403 = n} := by
  have h : e2403 = e2403 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2404 := tape.bill axis 1008296 80717 (P m2403.1) 339 157418 0x6aef77bbbb776dadf6dddb5b55ebbddb6f5ef6ededbbb6af6bdededdaedddf7bbb776edeb6d6f77beef6d777bbddbab5ef7bbdd75eef7bbabdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2404 : {n : Nat // e2404 = n} := by
  have h : e2404 = e2404 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2405 := tape.bill axis 1008296 157418 (P m2404.1) 347 129209 0x3eef5bd7b6daef7576eeef6eeb777b6edbbbddebdb9db75ef7ddb6fd6f7776dbbddef7bbef7bb5b5f7bbdf774edd75edaf7df7777bbdb6ef6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2405 : {n : Nat // e2405 = n} := by
  have h : e2405 = e2405 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2406 := tape.bill axis 1008296 129209 (P m2405.1) 344 82071 0x7baedb6dd6ed76abb6db6eeb6ad776addb5b6776b6eabdef7bf7bf7bef77bbb37b76f6f7def77ddefb3b57db6edadf6defbef77dbadf6dbaf6f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2406 : {n : Nat // e2406 = n} := by
  have h : e2406 = e2406 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2407 := tape.bill axis 1008296 82071 (P m2406.1) 360 125414 0x5ef7bdf7bd7bdcf7bbed776bbb7bdefbdefdded7ddefdbdb6eddb6d6deeedbdd6eeefbbb7def7775dddbbbddf77bdf76fb77bb6ddf7dee5abf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2407 : {n : Nat // e2407 = n} := by
  have h : e2407 = e2407 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2408 := tape.bill axis 1008296 125414 (P m2407.1) 351 75213 0xbddedaedeeeef5eeeddbddedbd76deefbeddd6efbdb65dded6aeeed76f7db776d777bddddbbbb3bdef5dad5efdbdeeef7bbdbefbf7def77bbd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2408 : {n : Nat // e2408 = n} := by
  have h : e2408 = e2408 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2409 := tape.bill axis 1008296 75213 (P m2408.1) 179 59076 0xd6fbdf7dafbdf777b6ef7bd3ab77bbdef7bef3ddbbf3ad57defbdfbdbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2409 : {n : Nat // e2409 = n} := by
  have h : e2409 = e2409 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f422 := Tape.Logged.note
  (Tape.paid_next m2403.2 (by decide +kernel)
  (Tape.paid_next m2404.2 (by decide +kernel)
  (Tape.paid_next m2405.2 (by decide +kernel)
  (Tape.paid_next m2406.2 (by decide +kernel)
  (Tape.paid_next m2407.2 (by decide +kernel)
  (Tape.paid_next m2408.2 (by decide +kernel)
  (Tape.paid_stop m2409.2 (by decide +kernel))))))))

def e2410 := tape.bill axis 1008296 59076 (sectionQ pool 6976 12) 242 974499 0xf77bfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb55555555555555555555555b6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2410 : {n : Nat // e2410 = n} := by
  have h : e2410 = e2410 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2411 := tape.bill axis 1008296 974499 (P m2410.1) 239 765892 0xaaaaaaaaaaaaaaaaaaaaadb555555555555555555555555b6aaaaaaaaaaaaaaaaaaaaaaaab555555555555555555555555adb6d5555aaaaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2411 : {n : Nat // e2411 = n} := by
  have h : e2411 = e2411 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2412 := tape.bill axis 1008296 765892 (P m2411.1) 262 746088 0xb5adb6b6dad6ad55555555555556b56b6dadb6dad5ad5555555555556aad6b6b6db6db6d6ad6aaaaaaaaaaaaab56b5b5b6db5adad55aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2412 : {n : Nat // e2412 = n} := by
  have h : e2412 = e2412 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2413 := tape.bill axis 1008296 746088 (P m2412.1) 263 746506 0x5555556ad6b6db6db5adad55aaaaaaaaaaaaaad5ad6d6db6d6db5ab5aab555555555556ad6b6b6db6db7555555555adb6b5adad5555555556b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2413 : {n : Nat // e2413 = n} := by
  have h : e2413 = e2413 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2414 := tape.bill axis 1008296 746506 (P m2413.1) 261 722053 0xb5adb6b5555555555ab5ad6d6b556aaaaaaad5ad6db5ad5ad555555556b5b5b6db5ad5aaaaaaab556b6dad6b56aaaaaaaaab5b5adb6b5ab5aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2414 : {n : Nat // e2414 = n} := by
  have h : e2414 = e2414 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2415 := tape.bill axis 1008296 722053 (P m2414.1) 272 596262 0xaaaaaad6b6b6db6b5ab55554556bdb6da6b5b5aaaaaaab556b6dadb6db6d6b55555556ad6b6dadb6db6d6aad55556aad6db6db6db6d6b556aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2415 : {n : Nat // e2415 = n} := by
  have h : e2415 = e2415 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2416 := tape.bill axis 1008296 596262 (P m2415.1) 264 969355 0xaaad4b6b5b6db6dadad6aad55556aad6db5b6db6dad6d6aaaaaaad6b6b65b6db6db6b5ab55555faaaaab5555555555555555aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2416 : {n : Nat // e2416 = n} := by
  have h : e2416 = e2416 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2417 := tape.bill axis 1008296 969355 (P m2416.1) 171 1008024 0x2aaaaaaaaaad5555aaaaaaaaaaaaaaaaab55555555555556d5555555555555555555555555555555555e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2417 : {n : Nat // e2417 = n} := by
  have h : e2417 = e2417 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2418 := tape.bill axis 1008296 1008024 (P m2417.1) 185 528650 0xfffffffffffffffffffffffffffffffffd55555555555555555555555555555555aaddaddbb75d555adb6db6db5aaab5b6db5ad55556b5b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2418 : {n : Nat // e2418 = n} := by
  have h : e2418 = e2418 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2419 := tape.bill axis 1008296 528650 (P m2418.1) 270 922594 0x5ad55556b5b6d6b555552d6db5ad55556b5b6db6dad6aad4b69b6dabaeaad6b6db6edd75d552d6db7faaaaaaaaaaab55aaaaaad55555555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2419 : {n : Nat // e2419 = n} := by
  have h : e2419 = e2419 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2420 := tape.bill axis 1008296 922594 (P m2419.1) 260 606694 0x55555555aad5556d555556aaaaaadaaaaaaaab6ab556aaaaaaaaaaaaaaadd6dad6b5ad6b6d6b5ad6ab5ad56b5ad6b5ad6b5ad56b5aad6b5ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2420 : {n : Nat // e2420 = n} := by
  have h : e2420 = e2420 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2421 := tape.bill axis 1008296 606694 (P m2420.1) 267 721101 0xad55b5aaab6d556db556b6d6b5ad6b55b6b55adb6aab5abdad5ab5b5555aaaad5556aad5aab56aad5ad5aab56b56b56aad55aab5b5adad55ada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2421 : {n : Nat // e2421 = n} := by
  have h : e2421 = e2421 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2422 := tape.bill axis 1008296 721101 (P m2421.1) 301 200853 0x5555aab556aad55ad6bf7abed4f6eddbad5abbddbbad5b5a5bb76eb55ead6db775bb6dabb777b6dbeebbfeaad56dab6bad5b576aad7b7eabb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2422 : {n : Nat // e2422 = n} := by
  have h : e2422 = e2422 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2423 := tape.bill axis 1008296 200853 (P m2422.1) 253 699129 0xb7776acfb6efbabef7df7b3b6fbbdef7bdaf7bedeefbed7dfbdfb7fbefdef00000000001efdddaf5dbb7b3df6b5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2423 : {n : Nat // e2423 = n} := by
  have h : e2423 = e2423 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f423 := Tape.Logged.note
  (Tape.paid_next m2410.2 (by decide +kernel)
  (Tape.paid_next m2411.2 (by decide +kernel)
  (Tape.paid_next m2412.2 (by decide +kernel)
  (Tape.paid_next m2413.2 (by decide +kernel)
  (Tape.paid_next m2414.2 (by decide +kernel)
  (Tape.paid_next m2415.2 (by decide +kernel)
  (Tape.paid_next m2416.2 (by decide +kernel)
  (Tape.paid_next m2417.2 (by decide +kernel)
  (Tape.paid_next m2418.2 (by decide +kernel)
  (Tape.paid_next m2419.2 (by decide +kernel)
  (Tape.paid_next m2420.2 (by decide +kernel)
  (Tape.paid_next m2421.2 (by decide +kernel)
  (Tape.paid_next m2422.2 (by decide +kernel)
  (Tape.paid_stop m2423.2 (by decide +kernel)))))))))))))))

def e2424 := tape.bill axis 1008296 699129 (sectionQ pool 6988 33) 353 456064 0xd6eeddddf7bbedf7bf7bbfb2bfdcf5bb6eefbdddeefddaf7777aefb5defb5bbddb77b7bbefbdbb77bb75dbedefbdbbbdddb6eddee7779dbddbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2424 : {n : Nat // e2424 = n} := by
  have h : e2424 = e2424 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2425 := tape.bill axis 1008296 456064 (P m2424.1) 355 408515 0x6db66f77dcd6dceaab7eeeedf7bf77df7b956d5bbb6ab6aadefbdf7b5f77b775f3fbf7b777ddf77f6fdb6f77bdefbdb7f7df6fef7ef7f76dedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2425 : {n : Nat // e2425 = n} := by
  have h : e2425 = e2425 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2426 := tape.bill axis 1008296 408515 (P m2425.1) 255 466830 0xb5efb8000006aaaaaaaaaaaaaaaaaaaaaaaaaaaab55555555555555555555555555575dbef7ddddddbb7667bbd75fffff6edbba6eeeeeed7776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2426 : {n : Nat // e2426 = n} := by
  have h : e2426 = e2426 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2427 := tape.bill axis 1008296 466830 (P m2426.1) 251 13558 0xdd57dbd9addf7ddedf6f7bbedef76fdfbdf7bbed777dfbeefef5bdfaf77bb9d7bdedad6b56dad6db5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2427 : {n : Nat // e2427 = n} := by
  have h : e2427 = e2427 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f424 := Tape.Logged.note
  (Tape.paid_next m2424.2 (by decide +kernel)
  (Tape.paid_next m2425.2 (by decide +kernel)
  (Tape.paid_next m2426.2 (by decide +kernel)
  (Tape.paid_stop m2427.2 (by decide +kernel)))))

def e2428 := tape.bill axis 1008296 13558 (sectionQ pool 7021 7) 288 615847 0xdfd555555adb6b5aaaaaaaaaad6db6f555ad6d6b6db6db6db6b56b5155551fdbdeef5b55b76d6ddeeddbbffadad5ab56d6d5bbbaaed6baedb56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2428 : {n : Nat // e2428 = n} := by
  have h : e2428 = e2428 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2429 := tape.bill axis 1008296 615847 (P m2428.1) 126 81832 0x6ab6db555ab5aadbabb4ab5b5bdb5b6dd7776ed6eebbb5b7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2429 : {n : Nat // e2429 = n} := by
  have h : e2429 = e2429 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f425 := Tape.Logged.note
  (Tape.paid_next m2428.2 (by decide +kernel)
  (Tape.paid_stop m2429.2 (by decide +kernel)))

def e2430 := tape.bill axis 1008296 81832 (sectionQ pool 7028 2) 337 257816 0xeeed6f7765b7b7eeed7df7dbdef7deedf7bebbdf77bcbeef76fb76fbdef7beeebbd6d5b7adad6dadadb5ad4b6adbbbbb6eb6aed5d5b76addbba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2430 : {n : Nat // e2430 = n} := by
  have h : e2430 = e2430 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2431 := tape.bill axis 1008296 257816 (P m2430.1) 22 977890 0x5bb6dddd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2431 : {n : Nat // e2431 = n} := by
  have h : e2431 = e2431 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f426 := Tape.Logged.note
  (Tape.paid_next m2430.2 (by decide +kernel)
  (Tape.paid_stop m2431.2 (by decide +kernel)))

def e2432 := tape.bill axis 1008296 977890 (sectionQ pool 7030 2) 185 991724 0x1fffffaaaaaaad556dab5aead5ad6db6b6bbb6eddaeffffffeaaaaaab5adaaad6adb55756d56db75bb7b5555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2432 : {n : Nat // e2432 = n} := by
  have h : e2432 = e2432 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f427 := Tape.Logged.note
  (Tape.paid_stop m2432.2 (by decide +kernel))

def e2433 := tape.bill axis 1008296 991724 (sectionQ pool 7032 15) 311 704009 0xdfffffffd56b56d6adb55aaab5b6dab6d5bb6dbaab76ddaaaaef7776f7bb7def7dfbefbbef6ddddbbdef7bf7f7bef7df7775ef7bdefddbf777b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2433 : {n : Nat // e2433 = n} := by
  have h : e2433 = e2433 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2434 := tape.bill axis 1008296 704009 (P m2433.1) 354 251491 0x6dedaf77dfbef5fbef7bddcebb57d7df7bf7bfbeef77b5f75bbddef77dfdf5bb7775b76a5fdfbeeed6f6f776e95d755ad9bddeef76edd56eddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2434 : {n : Nat // e2434 = n} := by
  have h : e2434 = e2434 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2435 := tape.bill axis 1008296 251491 (P m2434.1) 324 106516 0x5ba7a6ed6b5eddef577776ed6b5addbbbdbdbbaeab6deddddddb6d6bad6eeeef6f6f76edbb6b5b6daed56f7777b6f5b7d5adab55bef5adddbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2435 : {n : Nat // e2435 = n} := by
  have h : e2435 = e2435 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2436 := tape.bill axis 1008296 106516 (P m2435.1) 122 804367 0x5777cef7db6bb6bbaaebdbadddf4f7b6b6ab6ad6ed6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2436 : {n : Nat // e2436 = n} := by
  have h : e2436 = e2436 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f428 := Tape.Logged.note
  (Tape.paid_next m2433.2 (by decide +kernel)
  (Tape.paid_next m2434.2 (by decide +kernel)
  (Tape.paid_next m2435.2 (by decide +kernel)
  (Tape.paid_stop m2436.2 (by decide +kernel)))))

def e2437 := tape.bill axis 1008296 804367 (sectionQ pool 7047 25) 331 598052 0x6b6dbaf6b676d5557abb75baddeef7bdb555dff6d776ddd777ddb6b555555555bfbdfbbef7fefddfbfbeefbd5f77b5f7ddefbbeefb5f7ddb6b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2437 : {n : Nat // e2437 = n} := by
  have h : e2437 = e2437 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2438 := tape.bill axis 1008296 598052 (P m2437.1) 274 856338 0xabdef6db5ddedbedeeaab555555555556b5b5b6db5ab5aab7f555555ab5adb6b6dad6d6aaaaaaaaf6aaaaaaad6b5aaaaaaaaaaaaaad6f6b6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2438 : {n : Nat // e2438 = n} := by
  have h : e2438 = e2438 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2439 := tape.bill axis 1008296 856338 (P m2438.1) 270 13394 0xaaaaaaaaaaaaadb5ad55556aaaaaad6ad6b6b6db6db5ad5ad5557df555555555ad6db6d6aaaaaaaaaaeab5aaaaaaaaaaab556b6b5b6db6db6b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2439 : {n : Nat // e2439 = n} := by
  have h : e2439 = e2439 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2440 := tape.bill axis 1008296 13394 (P m2439.1) 277 801657 0x555555555555555555556aaaabedb5ab5aab555555555aab5b6d6db7dfd6b6dadb6b5ab5aaaaaaaaad55adb6add35f77edaadb6d6b5555556b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2440 : {n : Nat // e2440 = n} := by
  have h : e2440 = e2440 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2441 := tape.bill axis 1008296 801657 (P m2440.1) 252 979122 0x15ad555555ad6dad555555556b5ad5555555ad6b5555555556d6b5aaaaaaab5adb6b5aaaaaaab5b6db5adf7bb56bad5b5ab6adaad76ad4 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2441 : {n : Nat // e2441 = n} := by
  have h : e2441 = e2441 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f429 := Tape.Logged.note
  (Tape.paid_next m2437.2 (by decide +kernel)
  (Tape.paid_next m2438.2 (by decide +kernel)
  (Tape.paid_next m2439.2 (by decide +kernel)
  (Tape.paid_next m2440.2 (by decide +kernel)
  (Tape.paid_stop m2441.2 (by decide +kernel))))))

def e2442 := tape.bill axis 1008296 979122 (sectionQ pool 7072 8) 262 797147 0x7fffd556d55b757daabfdff5556ab55ad5dbb6badd5b6beaab569bb5b6f7eeb5daeddadb76dddbdebd5d5d5adb6e5dbeffffeaaaab5bffffeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2442 : {n : Nat // e2442 = n} := by
  have h : e2442 = e2442 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2443 := tape.bill axis 1008296 797147 (P m2442.1) 22 1003325 0x5555ef555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2443 : {n : Nat // e2443 = n} := by
  have h : e2443 = e2443 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f430 := Tape.Logged.note
  (Tape.paid_next m2442.2 (by decide +kernel)
  (Tape.paid_stop m2443.2 (by decide +kernel)))

def e2444 := tape.bill axis 1008296 1003325 (sectionQ pool 7080 5) 293 979679 0x6ffffd56aaab5b6b5f77b77776eddd6f7bdbbbeef67dadeeddbbbb5adb6f7effff556aaafbeebfeed76bb6b76dba6eeeb5d6b7aed5abddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2444 : {n : Nat // e2444 = n} := by
  have h : e2444 = e2444 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2445 := tape.bill axis 1008296 979679 (P m2444.1) 32 1002957 0x5ffffff5556daaaabf9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2445 : {n : Nat // e2445 = n} := by
  have h : e2445 = e2445 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f431 := Tape.Logged.note
  (Tape.paid_next m2444.2 (by decide +kernel)
  (Tape.paid_stop m2445.2 (by decide +kernel)))

def e2446 := tape.bill axis 1008296 1002957 (sectionQ pool 7085 4) 118 457989 0x7fffffeab6aaadafcffffffd5555576efffffffd6aaade97dffffead56b6b56b6d5b57d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2446 : {n : Nat // e2446 = n} := by
  have h : e2446 = e2446 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f432 := Tape.Logged.note
  (Tape.paid_stop m2446.2 (by decide +kernel))

def e2447 := tape.bill axis 1008296 457989 (sectionQ pool 7089 4) 153 991571 0xeb6adb55dbadb56b4aedbaeb6adbbb76f9ffffffffaaaafad6efffffffff5556bbffbfffffed56d6da5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2447 : {n : Nat // e2447 = n} := by
  have h : e2447 = e2447 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f433 := Tape.Logged.note
  (Tape.paid_stop m2447.2 (by decide +kernel))

def e2448 := tape.bill axis 1008296 991571 (sectionQ pool 7093 1) 14 10434 0xffffffffffaaabf5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2448 : {n : Nat // e2448 = n} := by
  have h : e2448 = e2448 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f434 := Tape.Logged.note
  (Tape.paid_stop m2448.2 (by decide +kernel))

def e2449 := tape.bill axis 1008296 10434 (sectionQ pool 7094 1) 265 695262 0xd55556b5ad555adb6dad555ad6b555555ad6b55555ad6b5556b5b6d6b556b5b6db5aaab5b6b556aad6b5ad5aaab5ad6aaaab5ad6aaaaab5ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2449 : {n : Nat // e2449 = n} := by
  have h : e2449 = e2449 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2450 := tape.bill axis 1008296 695262 (P m2449.1) 258 924521 0x56aad6b6dad6aaad6db6d6b55555ad6b55555ad6db5ad555adb6dad6aaaab5ad6aaaab5adb6df555555555555555555555555aaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2450 : {n : Nat // e2450 = n} := by
  have h : e2450 = e2450 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2451 := tape.bill axis 1008296 924521 (P m2450.1) 249 350918 0x555555555555555555556aad55555556aad55555556aad55555b55555b555556aaad56d556ab6aab555556aaad556d556ab56adb69ad555ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2451 : {n : Nat // e2451 = n} := by
  have h : e2451 = e2451 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2452 := tape.bill axis 1008296 350918 (P m2451.1) 308 338267 0x5bb76eddadbbb5d7556a5b6db76eeeeeeddb6db5ad55ad6db69dbb7b76ddaebaab5adb6d3b7777556addb6d6baaab5b6db76eeddab76edb6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2452 : {n : Nat // e2452 = n} := by
  have h : e2452 = e2452 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2453 := tape.bill axis 1008296 338267 (P m2452.1) 306 397801 0xaab5b6db76eeeaeedd9db675d6aad6b4daddbbbbababf6db76ed6b5addb6d6b5ad5bb6daaadb76eddad56b76eed6b5adb76eddaaa9b6dbb5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2453 : {n : Nat // e2453 = n} := by
  have h : e2453 = e2453 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2454 := tape.bill axis 1008296 397801 (P m2453.1) 300 423718 0xa6ddbb76ed56b5bb76d6ab5b6eddbb5ad6b6ddab76b5a96b74edddd555b6eddb5aad6dbdb6b56db6d5bb76d5adb6aaddb5ab6ddb56dbb6aaddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2454 : {n : Nat // e2454 = n} := by
  have h : e2454 = e2454 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2455 := tape.bill axis 1008296 423718 (P m2454.1) 304 291499 0xad56ddbad6db76d4b6dbaad6edbaa9b76d55b4edad6a755d6a5bb6aaddbaeb5adbb755addbb6b5ddbb776d56db7bbb7b5ad6b7b7abb775ad6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2455 : {n : Nat // e2455 = n} := by
  have h : e2455 = e2455 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2456 := tape.bill axis 1008296 291499 (P m2455.1) 319 266840 0x5dddbb6dab6ddbb7b6d75ad6edededdb75d6b76ed6ddaebad6b76eddddad6b5ddeeecddad75ad6f5bb77775ab7edba6d6edede9dd6ab6ede9ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2456 : {n : Nat // e2456 = n} := by
  have h : e2456 = e2456 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2457 := tape.bill axis 1008296 266840 (P m2456.1) 321 564280 0xbad6b6eef6db6b5bdbdbbbbb6b5dbdbb76db75ad6b776ee9ad6ddbbbd3db6b5addbdddbbaeb5aef7bb3b6db5aeabfb76ddd6dddbdd76b6ed5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2457 : {n : Nat // e2457 = n} := by
  have h : e2457 = e2457 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2458 := tape.bill axis 1008296 564280 (P m2457.1) 327 863462 0xded5addd3b6b7777756eeef6ad6deeb6b7bb76adeeeed6bb7b76975b7b76eb5aadd6b5dbb5b6d5d3b6f76d7defbbdddda6db5bb7b77d9eef77a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2458 : {n : Nat // e2458 = n} := by
  have h : e2458 = e2458 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2459 := tape.bill axis 1008296 863462 (P m2458.1) 332 195505 0xdbdbbad6baf7bdf77dbddddddaebad6eeeecef6ed36db6b5bb76f7bdf6fb76edbb5ad6b7b7746b6dddeddb76b6ef77bdbb6eb5d76f776eeef6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2459 : {n : Nat // e2459 = n} := by
  have h : e2459 = e2459 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2460 := tape.bill axis 1008296 195505 (P m2459.1) 342 139819 0x6b7bbd3bd9aebb76ed6bdddb7776dbdbbdeddef76cb5dbbeeef776d75b76dbdddbed75b76ef7dddedadf76f4db76db7b76f7bef7bdeeeef7bed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2460 : {n : Nat // e2460 = n} := by
  have h : e2460 = e2460 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2461 := tape.bill axis 1008296 139819 (P m2460.1) 329 294093 0x5aebaf7bbbbbeefbdf777bbb775d75d77bdf7bdd7dbb7b6dbd75dd775bd5775b6d36b76deaeaabaeed6d6ed5db6adadd6eb75aadd5dd76db6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2461 : {n : Nat // e2461 = n} := by
  have h : e2461 = e2461 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2462 := tape.bill axis 1008296 294093 (P m2461.1) 322 294475 0xbabd5db6ddadd7ab7d77575557baef57b5d5badeaf565bdd7bb776dab6aababb6eda5debddddddb65adeddb6d76f6d376db6a577afbd6ebbb6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2462 : {n : Nat // e2462 = n} := by
  have h : e2462 = e2462 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2463 := tape.bill axis 1008296 294475 (P m2462.1) 337 353356 0xddb76bbb7baddbb6d5d77b76dabbdbb6af7b6dbaf76edbb6fbedeef77b6d6b5aedf777defb7dbbdbdaded5aef77bdf7bbbddedbbb5d75dbb7dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2463 : {n : Nat // e2463 = n} := by
  have h : e2463 = e2463 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2464 := tape.bill axis 1008296 353356 (P m2463.1) 344 389317 0xdddededdbdddadabbad5cefbba7756bdbeeeddb75edeed7bdb4bbddefbb776b6fb9db7dddeeeb7b3bdddb7bb6aaef6f6fbb775dbeddb6edaf76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2464 : {n : Nat // e2464 = n} := by
  have h : e2464 = e2464 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2465 := tape.bill axis 1008296 389317 (P m2464.1) 350 458935 0xdbdddeddebaf77776dbddef6db76f77def6ebdef7b76bb76fbbb6edddeefbbaf6f6ebdbdcf7df7df7776cb9fbbef7bbedbb5ef7dddf7bbbb5b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2465 : {n : Nat // e2465 = n} := by
  have h : e2465 = e2465 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2466 := tape.bill axis 1008296 458935 (P m2465.1) 339 116114 0x777bdaedad55ed7bb6f6b76b7b6dbb756eeeadef4eb5dddb5db5db67767b7777755bfbdbdddb37bbb7ddf6d77ddb6bbbeeddd777bb5deed7bef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2466 : {n : Nat // e2466 = n} := by
  have h : e2466 = e2466 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2467 := tape.bill axis 1008296 116114 (P m2466.1) 349 205371 0xbef6ebdef6ef7775eed6b6bdf77bbdaf76deddeeeeb7bbed6eedeeeeedef6eeaf77beded7776f5ddefb76dbdd6eefa76eedddeef777b6d6bb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2467 : {n : Nat // e2467 = n} := by
  have h : e2467 = e2467 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2468 := tape.bill axis 1008296 205371 (P m2467.1) 348 224585 0xbddadd6b6def7bb6db6ef6d77beed5eefbdef7bdcf7dddbdcfbdf77def6ef6eefbbdf777bdded776fbf79f777775b7775776f77b776eb75b5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2468 : {n : Nat // e2468 = n} := by
  have h : e2468 = e2468 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2469 := tape.bill axis 1008296 224585 (P m2468.1) 338 364470 0xdaedddbaa6d6eeef76deceddff7775edcf7bf7ef6f6ddedef7df7bbdddbddd7bdf7bb7f7b7bddd775f7bbddeab6adbadd6ddd6b6baa9addb6d5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2469 : {n : Nat // e2469 = n} := by
  have h : e2469 = e2469 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2470 := tape.bill axis 1008296 364470 (P m2469.1) 178 36125 0x2dbb76dddbeeedb6edeeddedddef6ef5777577777bddf7b7757d5dd6eb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2470 : {n : Nat // e2470 = n} := by
  have h : e2470 = e2470 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f435 := Tape.Logged.note
  (Tape.paid_next m2449.2 (by decide +kernel)
  (Tape.paid_next m2450.2 (by decide +kernel)
  (Tape.paid_next m2451.2 (by decide +kernel)
  (Tape.paid_next m2452.2 (by decide +kernel)
  (Tape.paid_next m2453.2 (by decide +kernel)
  (Tape.paid_next m2454.2 (by decide +kernel)
  (Tape.paid_next m2455.2 (by decide +kernel)
  (Tape.paid_next m2456.2 (by decide +kernel)
  (Tape.paid_next m2457.2 (by decide +kernel)
  (Tape.paid_next m2458.2 (by decide +kernel)
  (Tape.paid_next m2459.2 (by decide +kernel)
  (Tape.paid_next m2460.2 (by decide +kernel)
  (Tape.paid_next m2461.2 (by decide +kernel)
  (Tape.paid_next m2462.2 (by decide +kernel)
  (Tape.paid_next m2463.2 (by decide +kernel)
  (Tape.paid_next m2464.2 (by decide +kernel)
  (Tape.paid_next m2465.2 (by decide +kernel)
  (Tape.paid_next m2466.2 (by decide +kernel)
  (Tape.paid_next m2467.2 (by decide +kernel)
  (Tape.paid_next m2468.2 (by decide +kernel)
  (Tape.paid_next m2469.2 (by decide +kernel)
  (Tape.paid_stop m2470.2 (by decide +kernel)))))))))))))))))))))))

def e2471 := tape.bill axis 1008296 36125 (sectionQ pool 7095 31) 279 345569 0x7bbaf7bbefefbffffffffffffffffd6edddddddbb76edd75d55a96db6dadaeaeeeddbb69ad6aad6b556b4ddbbbb56db5ad6b6d5bbbb76db5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2471 : {n : Nat // e2471 = n} := by
  have h : e2471 = e2471 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2472 := tape.bill axis 1008296 345569 (P m2471.1) 302 654921 0x5bb7b7b7b7b5aaaaf5ad6b6db76ed6b5ad6eddbb76ab5addbb76ed556b5bb6f5addb556d3b755adb6eb5adb6d54dbb6b55b6bad6bed5ad5ab56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2472 : {n : Nat // e2472 = n} := by
  have h : e2472 = e2472 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2473 := tape.bill axis 1008296 654921 (P m2472.1) 291 312327 0xb56ad6d6ad5adad6d6d6b6b56b6b6edb5ad6dd6b5b75adb6eb5b69ad5b6eb54dbb6ab6db6b56ad6d6ad6d6ad6d6ad5aab56b5b56b56b7eedddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2473 : {n : Nat // e2473 = n} := by
  have h : e2473 = e2473 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2474 := tape.bill axis 1008296 312327 (P m2473.1) 321 283783 0xad6b5b6db77777776b5ad6db4ddba76ed75d6b6d7ebddd5d75ad6dbb7777577775ad6b6ddbbbabb3ab5ad6b5b7bdb6aeeeef6d6dbbdb6eef6d5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2474 : {n : Nat // e2474 = n} := by
  have h : e2474 = e2474 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2475 := tape.bill axis 1008296 283783 (P m2474.1) 321 228247 0xb74eb6edb776d76eeb77bb6dd6edd5bbab6d776dbaabbb6dd5ab4eaf56db6adbdebbb534eeeddeb7bd7bb776deaef5dd7bdb76ef6dedbb76ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2475 : {n : Nat // e2475 = n} := by
  have h : e2475 = e2475 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2476 := tape.bill axis 1008296 228247 (P m2475.1) 331 30934 0x5b5bd5eedededb75ef5ddbb6eaf6ddb6badd5db75bdded76ddb55bdb5adeddafb5b5edbdb5bdbadeeebddbaf7756bd6daadad76edaef7eef7f7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2476 : {n : Nat // e2476 = n} := by
  have h : e2476 = e2476 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2477 := tape.bill axis 1008296 30934 (P m2476.1) 269 901586 0x5f7faaf6bfbefefbfef9fdefbeaaaaaaaaaaaaab6d6b55555555555555555555555555ad6db6aaaaaaaaaaaaaaaaaaaaaaaaaaaad6db6d6aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2477 : {n : Nat // e2477 = n} := by
  have h : e2477 = e2477 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2478 := tape.bill axis 1008296 901586 (P m2477.1) 296 746071 0xaaaaaaaaaea6fbad6dad7adb5ad6aadb55ad6adb55ad6b5b6df9bbbef7bbbedeeeabdebbdfbd55555555556b6dadb6dad5ad55555555555aab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2478 : {n : Nat // e2478 = n} := by
  have h : e2478 = e2478 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2479 := tape.bill axis 1008296 746071 (P m2478.1) 271 704200 0xb6d6db5ad5ad5555555555556b5b5adb6db6d6aaefd56b5b5b6db5adad55aaaaaaaaad6ad6b6b6db6b56b556aaaaaaaab5ab5b6d6db6d6ad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2479 : {n : Nat // e2479 = n} := by
  have h : e2479 = e2479 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2480 := tape.bill axis 1008296 704200 (P m2479.1) 247 955035 0xaaaabb5ad55555555555b5aaaaaaaaaaab6daaaaaaaaaaab5ad6aaaaaaaaab5ad6aaaaaaaafaaaaaaaaaaaaaaaaaaaaaaaab6aaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2480 : {n : Nat // e2480 = n} := by
  have h : e2480 = e2480 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2481 := tape.bill axis 1008296 955035 (P m2480.1) 251 894342 0xaaad555555555555555555eadb6d55555555ad6b555555556b5ad555555556d6aaaaaaaab5ad6aaaaaaad6b5f55556b6aaaaaaaad6b55555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2481 : {n : Nat // e2481 = n} := by
  have h : e2481 = e2481 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2482 := tape.bill axis 1008296 894342 (P m2481.1) 215 1008253 0x6b555555556b5aaaaaab52d6aaaaaaaadaaabaadaaaaaaab5ad55555555b5aaaaaaab6d6aaaaaaab6d5555555ad6aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2482 : {n : Nat // e2482 = n} := by
  have h : e2482 = e2482 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2483 := tape.bill axis 1008296 1008253 (P m2482.1) 274 53244 0x7fffffffffffffffffffffaaaaafbef6fbddd6badbdeb777efdedfbbefbf56ddb55b76db5b76d56d575fbbefdfdf7def7efddfdeb77a52ea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2483 : {n : Nat // e2483 = n} := by
  have h : e2483 = e2483 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2484 := tape.bill axis 1008296 53244 (P m2483.1) 241 9060 0x7f7efbeff7def7df7dfbdf6fdffbeb6db7dbdbb9f7efdfbcf7fb9ed6fd56aaaaaaaaaaaaaaaaaaaafbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2484 : {n : Nat // e2484 = n} := by
  have h : e2484 = e2484 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f436 := Tape.Logged.note
  (Tape.paid_next m2471.2 (by decide +kernel)
  (Tape.paid_next m2472.2 (by decide +kernel)
  (Tape.paid_next m2473.2 (by decide +kernel)
  (Tape.paid_next m2474.2 (by decide +kernel)
  (Tape.paid_next m2475.2 (by decide +kernel)
  (Tape.paid_next m2476.2 (by decide +kernel)
  (Tape.paid_next m2477.2 (by decide +kernel)
  (Tape.paid_next m2478.2 (by decide +kernel)
  (Tape.paid_next m2479.2 (by decide +kernel)
  (Tape.paid_next m2480.2 (by decide +kernel)
  (Tape.paid_next m2481.2 (by decide +kernel)
  (Tape.paid_next m2482.2 (by decide +kernel)
  (Tape.paid_next m2483.2 (by decide +kernel)
  (Tape.paid_stop m2484.2 (by decide +kernel)))))))))))))))

def a528 := [R m2324.1,R m2323.1,R m2322.1,R m2321.1]

def b528 := (U a528).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c528 : {n : Nat // b528 = n} := by
  have h : b528 = b528 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g528 := Sparse.Dispatch.restored c528.2 (by decide +kernel)

def a529 := [R m2320.1,R m2319.1,R m2318.1,R m2327.1,R m2326.1]

def b529 := (U a529).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c529 : {n : Nat // b529 = n} := by
  have h : b529 = b529 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g529 := Sparse.Dispatch.restored c529.2 (by decide +kernel)

def a530 := [R m2325.1,R m2329.1,R m2328.1,R m2331.1,R m2330.1]

def b530 := (U a530).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c530 : {n : Nat // b530 = n} := by
  have h : b530 = b530 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g530 := Sparse.Dispatch.restored c530.2 (by decide +kernel)

def a531 := [R m2333.1,R m2332.1,R m2336.1,R m2335.1,R m2334.1]

def b531 := (U a531).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c531 : {n : Nat // b531 = n} := by
  have h : b531 = b531 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g531 := Sparse.Dispatch.restored c531.2 (by decide +kernel)

def a532 := [R m2339.1,R m2338.1,R m2337.1,R m2340.1,R m2352.1]

def b532 := (U a532).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c532 : {n : Nat // b532 = n} := by
  have h : b532 = b532 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g532 := Sparse.Dispatch.restored c532.2 (by decide +kernel)

def a533 := [R m2351.1,R m2350.1,R m2349.1,R m2348.1]

def b533 := (U a533).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c533 : {n : Nat // b533 = n} := by
  have h : b533 = b533 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g533 := Sparse.Dispatch.restored c533.2 (by decide +kernel)

def a534 := [R m2347.1,R m2346.1,R m2345.1,R m2344.1]

def b534 := (U a534).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c534 : {n : Nat // b534 = n} := by
  have h : b534 = b534 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g534 := Sparse.Dispatch.restored c534.2 (by decide +kernel)

def a535 := [R m2343.1,R m2342.1,R m2341.1,R m2366.1,R m2365.1]

def b535 := (U a535).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c535 : {n : Nat // b535 = n} := by
  have h : b535 = b535 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g535 := Sparse.Dispatch.restored c535.2 (by decide +kernel)

def a536 := [R m2364.1,R m2363.1,R m2362.1,R m2361.1]

def b536 := (U a536).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c536 : {n : Nat // b536 = n} := by
  have h : b536 = b536 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g536 := Sparse.Dispatch.restored c536.2 (by decide +kernel)

def a537 := [R m2360.1,R m2359.1,R m2358.1,R m2357.1]

def b537 := (U a537).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c537 : {n : Nat // b537 = n} := by
  have h : b537 = b537 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g537 := Sparse.Dispatch.restored c537.2 (by decide +kernel)

def a538 := [R m2356.1,R m2355.1,R m2354.1,R m2353.1,R m2378.1]

def b538 := (U a538).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c538 : {n : Nat // b538 = n} := by
  have h : b538 = b538 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g538 := Sparse.Dispatch.restored c538.2 (by decide +kernel)

def a539 := [R m2377.1,R m2376.1,R m2375.1,R m2374.1]

def b539 := (U a539).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c539 : {n : Nat // b539 = n} := by
  have h : b539 = b539 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g539 := Sparse.Dispatch.restored c539.2 (by decide +kernel)

def a540 := [R m2373.1,R m2372.1,R m2371.1,R m2370.1]

def b540 := (U a540).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c540 : {n : Nat // b540 = n} := by
  have h : b540 = b540 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g540 := Sparse.Dispatch.restored c540.2 (by decide +kernel)

def a541 := [R m2369.1,R m2368.1,R m2367.1,R m2389.1,R m2388.1]

def b541 := (U a541).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c541 : {n : Nat // b541 = n} := by
  have h : b541 = b541 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g541 := Sparse.Dispatch.restored c541.2 (by decide +kernel)

def a542 := [R m2387.1,R m2386.1,R m2385.1,R m2384.1]

def b542 := (U a542).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c542 : {n : Nat // b542 = n} := by
  have h : b542 = b542 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g542 := Sparse.Dispatch.restored c542.2 (by decide +kernel)

def a543 := [R m2383.1,R m2382.1,R m2381.1,R m2380.1]

def b543 := (U a543).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c543 : {n : Nat // b543 = n} := by
  have h : b543 = b543 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g543 := Sparse.Dispatch.restored c543.2 (by decide +kernel)

def a544 := [R m2379.1,R m2400.1,R m2399.1,R m2398.1,R m2397.1]

def b544 := (U a544).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c544 : {n : Nat // b544 = n} := by
  have h : b544 = b544 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g544 := Sparse.Dispatch.restored c544.2 (by decide +kernel)

def a545 := [R m2396.1,R m2395.1,R m2394.1,R m2393.1]

def b545 := (U a545).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c545 : {n : Nat // b545 = n} := by
  have h : b545 = b545 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g545 := Sparse.Dispatch.restored c545.2 (by decide +kernel)

def a546 := [R m2392.1,R m2391.1,R m2390.1,R m2402.1]

def b546 := (U a546).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c546 : {n : Nat // b546 = n} := by
  have h : b546 = b546 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g546 := Sparse.Dispatch.restored c546.2 (by decide +kernel)

def a547 := [R m2401.1,R m2409.1,R m2408.1,R m2407.1,R m2406.1]

def b547 := (U a547).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c547 : {n : Nat // b547 = n} := by
  have h : b547 = b547 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g547 := Sparse.Dispatch.restored c547.2 (by decide +kernel)

def a548 := [R m2405.1,R m2404.1,R m2403.1,R m2423.1]

def b548 := (U a548).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c548 : {n : Nat // b548 = n} := by
  have h : b548 = b548 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g548 := Sparse.Dispatch.restored c548.2 (by decide +kernel)

def a549 := [R m2422.1,R m2421.1,R m2420.1,R m2419.1]

def b549 := (U a549).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c549 : {n : Nat // b549 = n} := by
  have h : b549 = b549 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g549 := Sparse.Dispatch.restored c549.2 (by decide +kernel)

def a550 := [R m2418.1,R m2417.1,R m2416.1,R m2415.1]

def b550 := (U a550).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c550 : {n : Nat // b550 = n} := by
  have h : b550 = b550 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g550 := Sparse.Dispatch.restored c550.2 (by decide +kernel)

def a551 := [R m2414.1,R m2413.1,R m2412.1,R m2411.1]

def b551 := (U a551).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c551 : {n : Nat // b551 = n} := by
  have h : b551 = b551 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g551 := Sparse.Dispatch.restored c551.2 (by decide +kernel)

def a552 := [R m2410.1,R m2427.1,R m2426.1,R m2425.1]

def b552 := (U a552).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c552 : {n : Nat // b552 = n} := by
  have h : b552 = b552 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g552 := Sparse.Dispatch.restored c552.2 (by decide +kernel)

def a553 := [R m2424.1,R m2429.1,R m2428.1,R m2431.1,R m2430.1,R m2432.1]

def b553 := (U a553).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c553 : {n : Nat // b553 = n} := by
  have h : b553 = b553 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g553 := Sparse.Dispatch.restored c553.2 (by decide +kernel)

def a554 := [R m2436.1,R m2435.1,R m2434.1,R m2433.1,R m2441.1]

def b554 := (U a554).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c554 : {n : Nat // b554 = n} := by
  have h : b554 = b554 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g554 := Sparse.Dispatch.restored c554.2 (by decide +kernel)

def a555 := [R m2440.1,R m2439.1,R m2438.1,R m2437.1,R m2443.1]

def b555 := (U a555).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c555 : {n : Nat // b555 = n} := by
  have h : b555 = b555 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g555 := Sparse.Dispatch.restored c555.2 (by decide +kernel)

def a556 := [R m2442.1,R m2445.1,R m2444.1,R m2446.1,R m2447.1,R m2448.1,R m2470.1]

def b556 := (U a556).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c556 : {n : Nat // b556 = n} := by
  have h : b556 = b556 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g556 := Sparse.Dispatch.restored c556.2 (by decide +kernel)

def a557 := [R m2469.1,R m2468.1,R m2467.1,R m2466.1]

def b557 := (U a557).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c557 : {n : Nat // b557 = n} := by
  have h : b557 = b557 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g557 := Sparse.Dispatch.restored c557.2 (by decide +kernel)

def a558 := [R m2465.1,R m2464.1,R m2463.1,R m2462.1]

def b558 := (U a558).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c558 : {n : Nat // b558 = n} := by
  have h : b558 = b558 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g558 := Sparse.Dispatch.restored c558.2 (by decide +kernel)

def a559 := [R m2461.1,R m2460.1,R m2459.1,R m2458.1]

def b559 := (U a559).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c559 : {n : Nat // b559 = n} := by
  have h : b559 = b559 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g559 := Sparse.Dispatch.restored c559.2 (by decide +kernel)

def a560 := [R m2457.1,R m2456.1,R m2455.1,R m2454.1]

def b560 := (U a560).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c560 : {n : Nat // b560 = n} := by
  have h : b560 = b560 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g560 := Sparse.Dispatch.restored c560.2 (by decide +kernel)

def a561 := [R m2453.1,R m2452.1,R m2451.1,R m2450.1]

def b561 := (U a561).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c561 : {n : Nat // b561 = n} := by
  have h : b561 = b561 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g561 := Sparse.Dispatch.restored c561.2 (by decide +kernel)

def a562 := [R m2449.1,R m2484.1,R m2483.1,R m2482.1]

def b562 := (U a562).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c562 : {n : Nat // b562 = n} := by
  have h : b562 = b562 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g562 := Sparse.Dispatch.restored c562.2 (by decide +kernel)

def a563 := [R m2481.1,R m2480.1,R m2479.1,R m2478.1]

def b563 := (U a563).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c563 : {n : Nat // b563 = n} := by
  have h : b563 = b563 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g563 := Sparse.Dispatch.restored c563.2 (by decide +kernel)

def a564 := [R m2477.1,R m2476.1,R m2475.1,R m2474.1]

def b564 := (U a564).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c564 : {n : Nat // b564 = n} := by
  have h : b564 = b564 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g564 := Sparse.Dispatch.restored c564.2 (by decide +kernel)

def a565 := [R m2473.1,R m2472.1,R m2471.1]

def b565 := (U a565).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c565 : {n : Nat // b565 = n} := by
  have h : b565 = b565 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g565 := Sparse.Dispatch.restored c565.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg14 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f408 (Tape.Folder.link f409 f410)) (Tape.Folder.link (Tape.Folder.link f411 f412) (Tape.Folder.link f413 f414))) (Tape.Folder.link (Tape.Folder.link f415 (Tape.Folder.link f416 f417)) (Tape.Folder.link (Tape.Folder.link f418 f419) (Tape.Folder.link f420 f421)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f422 (Tape.Folder.link f423 f424)) (Tape.Folder.link (Tape.Folder.link f425 f426) (Tape.Folder.link f427 f428))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f429 f430) (Tape.Folder.link f431 f432)) (Tape.Folder.link (Tape.Folder.link f433 f434) (Tape.Folder.link f435 f436)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered14 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g528 g529) (TotalsOf.link g530 g531)) (TotalsOf.link (TotalsOf.link g532 g533) (TotalsOf.link g534 (TotalsOf.link g535 g536)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g537 g538) (TotalsOf.link g539 (TotalsOf.link g540 g541))) (TotalsOf.link (TotalsOf.link g542 g543) (TotalsOf.link g544 (TotalsOf.link g545 g546))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g547 g548) (TotalsOf.link g549 g550)) (TotalsOf.link (TotalsOf.link g551 g552) (TotalsOf.link g553 (TotalsOf.link g554 g555)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g556 g557) (TotalsOf.link g558 (TotalsOf.link g559 g560))) (TotalsOf.link (TotalsOf.link g561 g562) (TotalsOf.link g563 (TotalsOf.link g564 g565))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total14 : TotalsOf leg14.logs := gathered14

def checkpoint14 := total14.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache14 : {n : Nat // checkpoint14 = n} := by
  have h : checkpoint14 = checkpoint14 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net14 := total14.cache cache14.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
