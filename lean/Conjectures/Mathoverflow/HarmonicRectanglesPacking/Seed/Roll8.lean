import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e1329 := tape.bill axis 1008296 191439 (sectionQ pool 5760 10) 360 214298 0xeef7776deddb6ddb7b7db55adf7edbebf7def77bfbf6d77dedddedfdf6ddbbddb777bbbbef7bdfbbbeef5f7dbf7ef7d9f7ef7bdf77ef77defb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1329 : {n : Nat // e1329 = n} := by
  have h : e1329 = e1329 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1330 := tape.bill axis 1008296 214298 (P m1329.1) 230 963290 0xddaf7bbdeb5ad7bbbddf7adf75ef7777beeef5dfd6b6f4b6adb5ab6db5b7bbbd76bef5d56f7bffaaa9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1330 : {n : Nat // e1330 = n} := by
  have h : e1330 = e1330 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f287 := Tape.Logged.note
  (Tape.paid_next m1329.2 (by decide +kernel)
  (Tape.paid_stop m1330.2 (by decide +kernel)))

def e1331 := tape.bill axis 1008296 963290 (sectionQ pool 5770 10) 274 640602 0xffffab6ab34d7d6b55b776ef5b6ed6b5edb7d6b5aafbffff56b5ed7bbdeefbdeeef6deef75ded7abdeffffeaaa9ef56fd79ffffaab6feaaad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1331 : {n : Nat // e1331 = n} := by
  have h : e1331 = e1331 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1332 := tape.bill axis 1008296 640602 (P m1331.1) 40 986179 0x5556dded7f35ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1332 : {n : Nat // e1332 = n} := by
  have h : e1332 = e1332 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f288 := Tape.Logged.note
  (Tape.paid_next m1331.2 (by decide +kernel)
  (Tape.paid_stop m1332.2 (by decide +kernel)))

def e1333 := tape.bill axis 1008296 986179 (sectionQ pool 5780 9) 193 132664 0x7f5ab55adab5b4fffff5555b57bbb6bb6b4d76ddebbddb3bb76defffffd6aadb555557bb5ad6dbfdeefd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1333 : {n : Nat // e1333 = n} := by
  have h : e1333 = e1333 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f289 := Tape.Logged.note
  (Tape.paid_stop m1333.2 (by decide +kernel))

def e1334 := tape.bill axis 1008296 132664 (sectionQ pool 5789 1) 253 909823 0x77bdefd7dd55555555556b5ad555555555555555555555555555556db6dad555555555555555555555555555556db6db6aaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1334 : {n : Nat // e1334 = n} := by
  have h : e1334 = e1334 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1335 := tape.bill axis 1008296 909823 (P m1334.1) 250 774885 0xaaaaaaaaaaab5adb6b5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6db6d6b5555555555577eaaaaaaaaaaaaaaab5adb6b6dad6ad6aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1335 : {n : Nat // e1335 = n} := by
  have h : e1335 = e1335 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1336 := tape.bill axis 1008296 774885 (P m1335.1) 257 974536 0xaaab5adb6b6dad6d6b555555555555555555adad6db5b6d6b56aaaaaaaaaaaaaaaad5ad6d6db6d6b6b556aaaaaaaaaaaaaaad55adb6b2aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1336 : {n : Nat // e1336 = n} := by
  have h : e1336 = e1336 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1337 := tape.bill axis 1008296 974536 (P m1336.1) 236 934822 0x55555555b5555555555555555555555556d555555555556aaaaaaaaaaaab5555555555556d555555555555b5555555555556aaaaaaaaaaaab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1337 : {n : Nat // e1337 = n} := by
  have h : e1337 = e1337 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1338 := tape.bill axis 1008296 934822 (P m1337.1) 165 13069 0x2aaaaf80001aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55555555555555555555555555567e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1338 : {n : Nat // e1338 = n} := by
  have h : e1338 = e1338 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1339 := tape.bill axis 1008296 13069 (P m1338.1) 150 805283 0x7ffffffffffffffffffffffffffffffffffffffffffffffff7aa96aaaaaadb5aaaaad6b5aaaaaad6aaaaaadb5aaaaad6b5aaaaaad6b555555ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1339 : {n : Nat // e1339 = n} := by
  have h : e1339 = e1339 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1340 := tape.bill axis 1008296 805283 (P m1339.1) 256 804324 0xaaaaaab6daaaaaaadb5aaaaaadb6d555556b6bdaaaab5b55555ab55555b5aaaaadaaaaab6d55555ad55556db55555adaaaaad6aaaaad6b55556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1340 : {n : Nat // e1340 = n} := by
  have h : e1340 = e1340 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1341 := tape.bill axis 1008296 804324 (P m1340.1) 273 636845 0xb5ad5555b6b55555b6d5fb5aaaaad6b6dad6aad6b6db6b55556b6b6d6ad555ad6db5ad555adad6b555455adb6dad555556b6db6b5aab5adb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1341 : {n : Nat // e1341 = n} := by
  have h : e1341 = e1341 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1342 := tape.bill axis 1008296 636845 (P m1341.1) 298 9406 0xaab57fbb76eddad6ad555556b6dadb6edb6ed53b76bb76b5aaaaaaa5adb6b69bb76eeddab76db6d6aaaaab5b5adb6db6ddbb776eddbb5aead57 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1342 : {n : Nat // e1342 = n} := by
  have h : e1342 = e1342 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1343 := tape.bill axis 1008296 9406 (P m1342.1) 274 477604 0xad55adaab5ad556b555ad6aab5ad556b5aab6b556b5555ad556b5ad556b5556b555ad6b55ad6b556b6aabaad6db6ddbb76dad6aad6b6db6eddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1343 : {n : Nat // e1343 = n} := by
  have h : e1343 = e1343 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1344 := tape.bill axis 1008296 477604 (P m1343.1) 294 383888 0xaead6aad6b6dbb76ebad55556b6db6dbb6db5ad555adb6db6db6dad7554b5a5aded6a96db6ddba7b76ddbb5aaaaaad6db4db6dbb76ed5b76b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1344 : {n : Nat // e1344 = n} := by
  have h : e1344 = e1344 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1345 := tape.bill axis 1008296 383888 (P m1344.1) 282 781613 0xab556b5b6db6dbb76eddb6ddad6aad55adb49bb76f76edbdaab6d6ab5ad6b555b5aad6b5ad6ab5b556d6aab5aad6b55ad556b555adaab6b555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1345 : {n : Nat // e1345 = n} := by
  have h : e1345 = e1345 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1346 := tape.bill axis 1008296 781613 (P m1345.1) 315 367713 0xd56b5aaaf13b77776f6f76eddb6d6b556aad6b6dbb76eeddbddeeddbb7776edb5ad55554b5b2ddbb77777753bb76edb75d756b54f6b56eddd5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1346 : {n : Nat // e1346 = n} := by
  have h : e1346 = e1346 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1347 := tape.bill axis 1008296 367713 (P m1346.1) 300 595733 0xbb76b5556b5b5ba76eddbdb6d6b556b5b6db7b5b7b7b6db6b5556b6da4eddbb7b76eaebaaab5afb5addb556db6d6b5adb6d55b6daeab5b6edaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1347 : {n : Nat // e1347 = n} := by
  have h : e1347 = e1347 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1348 := tape.bill axis 1008296 595733 (P m1347.1) 290 357907 0xd6b6d6aad36ebad6b6ddb5ad6b6d555adb5aafb75d56b76d556db6b55adb75aad4db6aab6daebad6b76eb55ad6daaab536a55ad36bad6feb556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1348 : {n : Nat // e1348 = n} := by
  have h : e1348 = e1348 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1349 := tape.bill axis 1008296 357907 (P m1348.1) 308 433320 0xb5ab5b76ed6b556b5bb76eddad6aaad6eddbb76db6aad6b76edddddddbb5ad6b6db6e9db76eeeeeed5b6db5ad6b6ddbd9ddbb76db6d6ab5b6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1349 : {n : Nat // e1349 = n} := by
  have h : e1349 = e1349 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1350 := tape.bill axis 1008296 433320 (P m1349.1) 322 267759 0x56aeed5bb6b5d5558ddbb7777777776edb5d577b6cdb6dad6b5bb76ef77b5b3bbbbabb76b5aaab53b76ef77bbddeeeeeeeddad6b5adaddbb777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1350 : {n : Nat // e1350 = n} := by
  have h : e1350 = e1350 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1351 := tape.bill axis 1008296 267759 (P m1350.1) 287 441956 0xbb76fb5ad5aab56aadaad5ad5ad5aab5b6d6d6ad6b6b5b5ad6ad55ad5ad5ad6f6edab536ab5b6ab5b75d6b6eb5adbad6b6eb5ad3aeab6eb5adb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1351 : {n : Nat // e1351 = n} := by
  have h : e1351 = e1351 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1352 := tape.bill axis 1008296 441956 (P m1351.1) 296 281991 0x5bad6db75d6bbedaab6ab6ab6aad56d56aad56d56d5aadaad56ab55aadab56d56b7b5b6addab775d56b6dedddddbbbbad6b5bb76eeeddb6d6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1352 : {n : Nat // e1352 = n} := by
  have h : e1352 = e1352 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1353 := tape.bill axis 1008296 281991 (P m1352.1) 316 358625 0xaddbdbdbd35776b5b6dbdbf56eddb6daadb7b56eddad556eddab76db6b5b6edd1dbb76d5adb76eeedb6daedbb56a76d6d6f6db5adbb76eb5adb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1353 : {n : Nat // e1353 = n} := by
  have h : e1353 = e1353 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1354 := tape.bill axis 1008296 358625 (P m1353.1) 316 644303 0xbbb56eddb5adbb7775ad6eeded5addbb6b7eeadb7776f75ad6babbbdd75ad6f6eddb6d6b74f6ea8d6b6dbbbdbdaeab5bdbdb7b6d556db6aadb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1354 : {n : Nat // e1354 = n} := by
  have h : e1354 = e1354 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1355 := tape.bill axis 1008296 644303 (P m1354.1) 305 366601 0xaab6aab555b6ab6d56daadb55b55b55b5ed9db6ab5adbdbbbb5ad76eceddd6b5aef7776db56b76f4eddd6b5aeeeeed7f56deb5b75adbb76a6eb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1355 : {n : Nat // e1355 = n} := by
  have h : e1355 = e1355 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1356 := tape.bill axis 1008296 366601 (P m1355.1) 309 791713 0xadbb6a96dd6b4edadbdb56b6ed5aedad7bfdeeeeb6dbb7b7b776d6bb7b56f7556b6ddeef6dd6b5bbb36dbadaddbdbbb7eaaaad555aaaaab5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1356 : {n : Nat // e1356 = n} := by
  have h : e1356 = e1356 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1357 := tape.bill axis 1008296 791713 (P m1356.1) 165 869 0x2aaab556aad5ab5ab56aed7b6d5aaed576ad3576adab6d5b56d5aadab56dadab6b7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1357 : {n : Nat // e1357 = n} := by
  have h : e1357 = e1357 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f290 := Tape.Logged.note
  (Tape.paid_next m1334.2 (by decide +kernel)
  (Tape.paid_next m1335.2 (by decide +kernel)
  (Tape.paid_next m1336.2 (by decide +kernel)
  (Tape.paid_next m1337.2 (by decide +kernel)
  (Tape.paid_next m1338.2 (by decide +kernel)
  (Tape.paid_next m1339.2 (by decide +kernel)
  (Tape.paid_next m1340.2 (by decide +kernel)
  (Tape.paid_next m1341.2 (by decide +kernel)
  (Tape.paid_next m1342.2 (by decide +kernel)
  (Tape.paid_next m1343.2 (by decide +kernel)
  (Tape.paid_next m1344.2 (by decide +kernel)
  (Tape.paid_next m1345.2 (by decide +kernel)
  (Tape.paid_next m1346.2 (by decide +kernel)
  (Tape.paid_next m1347.2 (by decide +kernel)
  (Tape.paid_next m1348.2 (by decide +kernel)
  (Tape.paid_next m1349.2 (by decide +kernel)
  (Tape.paid_next m1350.2 (by decide +kernel)
  (Tape.paid_next m1351.2 (by decide +kernel)
  (Tape.paid_next m1352.2 (by decide +kernel)
  (Tape.paid_next m1353.2 (by decide +kernel)
  (Tape.paid_next m1354.2 (by decide +kernel)
  (Tape.paid_next m1355.2 (by decide +kernel)
  (Tape.paid_next m1356.2 (by decide +kernel)
  (Tape.paid_stop m1357.2 (by decide +kernel)))))))))))))))))))))))))

def e1358 := tape.bill axis 1008296 869 (sectionQ pool 5790 14) 295 856823 0xffff6afeeddead6b5d569d6db76dd5d6dbd76b7bdf5af36edbdfadad6adad76b6d556edbb6d555ad6b556b5b6b556b5b6daaab5b6d6b5556b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1358 : {n : Nat // e1358 = n} := by
  have h : e1358 = e1358 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1359 := tape.bill axis 1008296 856823 (P m1358.1) 271 591875 0xd55ad6b5aab5adb6dad56b6dad6aaad6b5aaab5b6db5aaab5ad6aaad6db6d6b556b5ad6aaad4db5ad555adb6daaaab5ad6aaaad6db5ad55ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1359 : {n : Nat // e1359 = n} := by
  have h : e1359 = e1359 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1360 := tape.bill axis 1008296 591875 (P m1359.1) 274 561477 0x5b6b5556b5b6d6b556b5b6daaaaad6dad55556b5ad6aaad4db6d6aaaadb6db6aad555adb6dad6aad6b6dad6aaad6d36d6b556b536db76ebad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1360 : {n : Nat // e1360 = n} := by
  have h : e1360 = e1360 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1361 := tape.bill axis 1008296 561477 (P m1360.1) 277 533797 0xad6db5ad555adb6dad6a2ad6db6db6b4aab58db6dad5555b5adb6dad555adb6db6e9d75556b536d6b555552d6db5ad55556b5b6d6b5556b6dad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1361 : {n : Nat // e1361 = n} := by
  have h : e1361 = e1361 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1362 := tape.bill axis 1008296 533797 (P m1361.1) 282 508181 0xa6b5aaab5b6db6db6b5556b6dadb6dad555a9b6b6db6b555555adb6db6d6b5556b6db6edd75d555adb6b6db2b556aad6b6db6db4aeaaad6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1362 : {n : Nat // e1362 = n} := by
  have h : e1362 = e1362 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1363 := tape.bill axis 1008296 508181 (P m1362.1) 309 118102 0xb6b5ab5aab5ada6cb6d6b555558d6db6db6b5556b5b6db6dad6d6aaad6db69b6dd5556babdb6ddd7ddbbbef6defbdeeebdf7f7def756b6baa5e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1363 : {n : Nat // e1363 = n} := by
  have h : e1363 = e1363 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1364 := tape.bill axis 1008296 118102 (P m1363.1) 143 70552 0x7bb7ddfbdbbefbb9ee77ef7f6fbf7b72f7df6aaab57cb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1364 : {n : Nat // e1364 = n} := by
  have h : e1364 = e1364 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f291 := Tape.Logged.note
  (Tape.paid_next m1358.2 (by decide +kernel)
  (Tape.paid_next m1359.2 (by decide +kernel)
  (Tape.paid_next m1360.2 (by decide +kernel)
  (Tape.paid_next m1361.2 (by decide +kernel)
  (Tape.paid_next m1362.2 (by decide +kernel)
  (Tape.paid_next m1363.2 (by decide +kernel)
  (Tape.paid_stop m1364.2 (by decide +kernel))))))))

def e1365 := tape.bill axis 1008296 70552 (sectionQ pool 5804 9) 350 33731 0x7df476f7dbbbef7ee6f6fbef7efdef7eeef7beef5ad6aaad6b55556aaaaab5f7efefbfb7df7bedeebbddfbf7bfdfbdfbdefbdf7efdfbdf77eb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1365 : {n : Nat // e1365 = n} := by
  have h : e1365 = e1365 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1366 := tape.bill axis 1008296 33731 (P m1365.1) 350 82706 0x5ddddeeb7bbbbeebdf77efdeef76ddd37ddefbefdefbdbbb777b57abbdbdefaeddfbbb5d5bbfaef7ef7bbbdeefbdeef77beefdddcf9955fb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1366 : {n : Nat // e1366 = n} := by
  have h : e1366 = e1366 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f292 := Tape.Logged.note
  (Tape.paid_next m1365.2 (by decide +kernel)
  (Tape.paid_stop m1366.2 (by decide +kernel)))

def e1367 := tape.bill axis 1008296 82706 (sectionQ pool 5813 4) 360 366207 0x3ddbdb7bddf7bbeebeddefdafddeebeef77beddf7bbefb77bee7b7f7bddbf7d6ef77aeb7dbeef7ddb6f7bdddeefbaf6ef77dddddbb7bbf75bbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1367 : {n : Nat // e1367 = n} := by
  have h : e1367 = e1367 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1368 := tape.bill axis 1008296 366207 (P m1367.1) 115 61078 0x3bf77bdfb75ef75eef6bedf7efefeddd6efd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1368 : {n : Nat // e1368 = n} := by
  have h : e1368 = e1368 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f293 := Tape.Logged.note
  (Tape.paid_next m1367.2 (by decide +kernel)
  (Tape.paid_stop m1368.2 (by decide +kernel)))

def e1369 := tape.bill axis 1008296 61078 (sectionQ pool 5817 5) 354 622982 0xeef7ddf7bbdbbdee77edd7b6edbdefbef77efbbf7bdf7def77bf75f7dedf77defbddef9efbdddeddedfbf6fef7cfddeef9d555ad6bb6ed7776e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1369 : {n : Nat // e1369 = n} := by
  have h : e1369 = e1369 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1370 := tape.bill axis 1008296 622982 (P m1369.1) 210 978096 0xd6db6f6d53b6debb5bee6ecdd5bbdddbb7bb76d7d6aef7bdb77abbb5d5ef5dddddbdef75d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1370 : {n : Nat // e1370 = n} := by
  have h : e1370 = e1370 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f294 := Tape.Logged.note
  (Tape.paid_next m1369.2 (by decide +kernel)
  (Tape.paid_stop m1370.2 (by decide +kernel)))

def e1371 := tape.bill axis 1008296 978096 (sectionQ pool 5822 5) 301 294045 0x7ffffaaab5aab56d6daad6db56d6b75d76bb6eb6d6b76db7abab2daaddeeeb6f6ddba76ddded5b6f5bbbdddedab7ab6cdbbaddedb56deeedbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1371 : {n : Nat // e1371 = n} := by
  have h : e1371 = e1371 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1372 := tape.bill axis 1008296 294045 (P m1371.1) 320 216045 0x5bab6eb6eed5d9d5b76d55b6ddb7556ef6ef76ddb6edbb76db6edddbb6edeef6f6b5b75db3ba5ab66eef5addeeed376f7b56dedaddef6eef776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1372 : {n : Nat // e1372 = n} := by
  have h : e1372 = e1372 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1373 := tape.bill axis 1008296 216045 (P m1372.1) 331 175666 0xbbbab77addddb777b6dddb76ddeadbdbbdeb6eedeeb6bb6ddef5bab6db77676ef7b776dedbdb63dbbdba3bbddeeedb7bb775deb76eeeddbabbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1373 : {n : Nat // e1373 = n} := by
  have h : e1373 = e1373 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1374 := tape.bill axis 1008296 175666 (P m1373.1) 339 126765 0x5ddddd9d776fbdb3b6dbdbbbdeaeeeedbb76ad6eab9d6db76db76b76eded7eeeeecf7bddddefb75bbbbd6ededebbbaf7b76bddbdaf7bab6ddf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1374 : {n : Nat // e1374 = n} := by
  have h : e1374 = e1374 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1375 := tape.bill axis 1008296 126765 (P m1374.1) 97 65699 0x5aef6bef7bbdddbb7bdb5f7bb6b6eefd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1375 : {n : Nat // e1375 = n} := by
  have h : e1375 = e1375 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f295 := Tape.Logged.note
  (Tape.paid_next m1371.2 (by decide +kernel)
  (Tape.paid_next m1372.2 (by decide +kernel)
  (Tape.paid_next m1373.2 (by decide +kernel)
  (Tape.paid_next m1374.2 (by decide +kernel)
  (Tape.paid_stop m1375.2 (by decide +kernel))))))

def e1376 := tape.bill axis 1008296 65699 (sectionQ pool 5827 11) 360 140254 0x1ddf7dfbbbbf5ddef773bdef7edefbbb6ddbabedaad7dddfbf6fdeefeefdf7bf3befdefbd7bdfdfbefef77b6cf7deeeeefbbf77bdf7df7bbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1376 : {n : Nat // e1376 = n} := by
  have h : e1376 = e1376 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1377 := tape.bill axis 1008296 140254 (P m1376.1) 325 947630 0xf77db6eeeafa976d5d6ddef6ddded75b4db6dadaf6f7d6ad6d576b36bbbeefb6f6ef7db6b6dd7d7bf7ddbbef7bedfbf7bbdfbb77ef7b9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1377 : {n : Nat // e1377 = n} := by
  have h : e1377 = e1377 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f296 := Tape.Logged.note
  (Tape.paid_next m1376.2 (by decide +kernel)
  (Tape.paid_stop m1377.2 (by decide +kernel)))

def e1378 := tape.bill axis 1008296 947630 (sectionQ pool 5838 12) 325 224793 0xed6db6d6eeaeeaddbb76ef7b76db5ad6dbb6fdf7b6eeb6cf6dbb72ddedbed7757def7eaafbd56b5b76db66db7b5ab576ab6dcdb77baddbdef6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1378 : {n : Nat // e1378 = n} := by
  have h : e1378 = e1378 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1379 := tape.bill axis 1008296 224793 (P m1378.1) 190 89197 0x1efb6dddbddd6af6fdb777ebadef6ddeeeeeeef76fdbef7bb7776dddfbf7d7bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1379 : {n : Nat // e1379 = n} := by
  have h : e1379 = e1379 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f297 := Tape.Logged.note
  (Tape.paid_next m1378.2 (by decide +kernel)
  (Tape.paid_stop m1379.2 (by decide +kernel)))

def e1380 := tape.bill axis 1008296 89197 (sectionQ pool 5850 7) 354 41170 0x5deef7b6f7dddddefefb7dedf7776eededbefbdedefbecefb6abebdd5bb6ed6edb76daedbb76f7bbdd77dabaddc7df6eb7d5fdcfdfbdf7def7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1380 : {n : Nat // e1380 = n} := by
  have h : e1380 = e1380 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1381 := tape.bill axis 1008296 41170 (P m1380.1) 261 197302 0x2f9ef7dd7eddf75fdfaefdbbeef7ed7f777efbdebf7dfed5b6bad556f6dd6eddb5bd6ddb5db6ddb5aa55eeaaedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1381 : {n : Nat // e1381 = n} := by
  have h : e1381 = e1381 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f298 := Tape.Logged.note
  (Tape.paid_next m1380.2 (by decide +kernel)
  (Tape.paid_stop m1381.2 (by decide +kernel)))

def e1382 := tape.bill axis 1008296 197302 (sectionQ pool 5857 4) 310 342569 0x6ddb77bbbdbb6f55bddb6df6dddb7badb6ef6fafb76ddbecf7bffaad5aadaa6b6ea6aaeb4d77adb77b5bb5dd6b5b7bdbad5f5ad56ed6adb5b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1382 : {n : Nat // e1382 = n} := by
  have h : e1382 = e1382 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1383 := tape.bill axis 1008296 342569 (P m1382.1) 88 465955 0xb6b6d95bb6db56db76b7a6edbdadb74dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1383 : {n : Nat // e1383 = n} := by
  have h : e1383 = e1383 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f299 := Tape.Logged.note
  (Tape.paid_next m1382.2 (by decide +kernel)
  (Tape.paid_stop m1383.2 (by decide +kernel)))

def e1384 := tape.bill axis 1008296 465955 (sectionQ pool 5861 2) 323 653393 0xb6b5a76ed76dab77babb76dd5daaed776f5ddedb5df6dadbdba9eeadd367b7777ab75bbb5daeb5dadbbbb56b5eddddd6bbb76eeeeeed775dd6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1384 : {n : Nat // e1384 = n} := by
  have h : e1384 = e1384 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1385 := tape.bill axis 1008296 653393 (P m1384.1) 93 995026 0x76ebded6edbdddbdecf6eddeeeaaaaabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1385 : {n : Nat // e1385 = n} := by
  have h : e1385 = e1385 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f300 := Tape.Logged.note
  (Tape.paid_next m1384.2 (by decide +kernel)
  (Tape.paid_stop m1385.2 (by decide +kernel)))

def e1386 := tape.bill axis 1008296 995026 (sectionQ pool 5863 5) 274 393342 0xfffffffd55555ab56b5aad5b6d6dab6ab55b5b6baadbbbbbb5b6d6b7b6db6db5b5b56adaed76ad5b5b5b5b5b6dadadd775ed5adb6d6aed6d6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1386 : {n : Nat // e1386 = n} := by
  have h : e1386 = e1386 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1387 := tape.bill axis 1008296 393342 (P m1386.1) 303 340145 0xb7756adab5d5b6d756d6babb76dbaedb6dd6dbaaeb6d56ddaed69b5b6a9b6ba5aeb6aab77ab6eadbadb75db56dab6eaddd76eeb4edb5e9b5b6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1387 : {n : Nat // e1387 = n} := by
  have h : e1387 = e1387 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1388 := tape.bill axis 1008296 340145 (P m1387.1) 321 234313 0xb77ad7bbb5d35b6eb5db75b75b5db5b755aedab77ad74dbdbd5d53b6ddd77aeeaedbb6eeeededbbb777776ddb76ddbb6eeddb4edb75ef5dd6ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1388 : {n : Nat // e1388 = n} := by
  have h : e1388 = e1388 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1389 := tape.bill axis 1008296 234313 (P m1388.1) 332 140041 0x376d55bbdbb6db7af76dbb6ef6dddb6eb7abb5db5b757bb7775bbb6bbbbbbb77775deddbddd5bbdbb77bbb75b56f5ddb2dbbb6ddedb6bf5f7b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1389 : {n : Nat // e1389 = n} := by
  have h : e1389 = e1389 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1390 := tape.bill axis 1008296 140041 (P m1389.1) 347 126974 0xeb5ceeebbbd9b6ebddd5aeeeef5bded6ed59efdddddbbbef77777ddbbeddef66eedef7bdbbd677bdef6b6fbbeef77b777bef74dddfbdddb7bbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1390 : {n : Nat // e1390 = n} := by
  have h : e1390 = e1390 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1391 := tape.bill axis 1008296 126974 (P m1390.1) 355 100489 0x7bddb7b77b1dd5db5edf6f7aeebdefbbdb57df7bbdbefb75f7b7bddedeefbdef77773ddf6af7dfbbdb9f6faef6dbb36ddddeeddef7debef76fb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1391 : {n : Nat // e1391 = n} := by
  have h : e1391 = e1391 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1392 := tape.bill axis 1008296 100489 (P m1391.1) 315 918844 0x5de7bafdef6deefbdedbb777b773deef7bf77dddf7ef75ddbef7eeddfb5afbbbbbddfaaab55555555555555555556aaaaaaaabeaaaaaaaab5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1392 : {n : Nat // e1392 = n} := by
  have h : e1392 = e1392 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1393 := tape.bill axis 1008296 918844 (P m1392.1) 131 4896 0x2d55555555555555555557deaaad6aaaaaaaaaaaaaaaaab5b6b555555f7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1393 : {n : Nat // e1393 = n} := by
  have h : e1393 = e1393 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f301 := Tape.Logged.note
  (Tape.paid_next m1386.2 (by decide +kernel)
  (Tape.paid_next m1387.2 (by decide +kernel)
  (Tape.paid_next m1388.2 (by decide +kernel)
  (Tape.paid_next m1389.2 (by decide +kernel)
  (Tape.paid_next m1390.2 (by decide +kernel)
  (Tape.paid_next m1391.2 (by decide +kernel)
  (Tape.paid_next m1392.2 (by decide +kernel)
  (Tape.paid_stop m1393.2 (by decide +kernel)))))))))

def e1394 := tape.bill axis 1008296 4896 (sectionQ pool 5868 4) 309 251814 0x5dadaebb5b5d76b4ed6d76ed5ad6d75daeddadb6b6dadad6d6bab5d53bab6d6db5b76b5dad756badd7bbbbb76d55bb75777bbb5a96edaeeeed6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1394 : {n : Nat // e1394 = n} := by
  have h : e1394 = e1394 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1395 := tape.bill axis 1008296 251814 (P m1394.1) 326 214166 0xbb6dedddeed3bdaab76eddbd6ddab5bb76eddddd75ad6eef6f6aeb5ad5fb55b76aeeef776eb5ad777777b77776eeaadeddbbbdddb6975ad7777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1395 : {n : Nat // e1395 = n} := by
  have h : e1395 = e1395 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1396 := tape.bill axis 1008296 214166 (P m1395.1) 328 175808 0xbbd3ddbdbb5b6ddbdf7bdeeeedb5ad6bdb5adbdeedb776db5bbbdbbbb5ad76eef6f6edb5adddeeeeed6bad77bbbb36db6b76f77b7ddeed2d6b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1396 : {n : Nat // e1396 = n} := by
  have h : e1396 = e1396 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1397 := tape.bill axis 1008296 175808 (P m1396.1) 303 399190 0x6b5b5b6db6d6f5dd6d6d6976babb5b6eab5b5b6eddd6dbabaa6daead6d556dabd6d7d6db5ddabb6ad2ddabb576aeeb6dae96ed5b5dd5daddada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1397 : {n : Nat // e1397 = n} := by
  have h : e1397 = e1397 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1398 := tape.bill axis 1008296 399190 (P m1397.1) 334 925887 0xbb5dd5dada6edb6b6ebb76f76ddb5dadbbbeeeebadbb6b5dddd6ddbb7bbdedd6bb76f77bdddb5aebb3dbadbb6bdeef76b7f77b776b5aeeef6fb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1398 : {n : Nat // e1398 = n} := by
  have h : e1398 = e1398 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1399 := tape.bill axis 1008296 925887 (P m1398.1) 339 181539 0xdf5b7b5b6dedeecf7777b2b6d6baeeee7beddddaddb6d6edef7bdf776db6f6ebd7b7b7bb6b6eeef5dbbadaef77b3576b75d77b6eeedaf5efbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1399 : {n : Nat // e1399 = n} := by
  have h : e1399 = e1399 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1400 := tape.bill axis 1008296 181539 (P m1399.1) 337 244012 0xbdbb6bdbbbddbdbaeb7da6db6b7b7bded6dedeef777adaef77bdddb6b5defbb6daebd77adbb6f5d7b7b7dddadd7bdb6ef6edbb6ddda5db6ddb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1400 : {n : Nat // e1400 = n} := by
  have h : e1400 = e1400 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1401 := tape.bill axis 1008296 244012 (P m1400.1) 326 113124 0x5eeebbd35eeeabbd2bb75b76b6b3b75db6ed7ed56db6d5ddbb6eaad555555aab6ddbb6eeed36d5576ed36efadef7bbefdefbdeb7bed7bbbb75d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1401 : {n : Nat // e1401 = n} := by
  have h : e1401 = e1401 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1402 := tape.bill axis 1008296 113124 (P m1401.1) 344 273242 0x5dbdceefbbbdd6ddb76edadb37b777bdef6fb77bdeefee9bdbf56eddefbb76bdbbbeef775dbddb77755bb575b5eead35b7bbdeeeedab7b6bbab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1402 : {n : Nat // e1402 = n} := by
  have h : e1402 = e1402 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1403 := tape.bill axis 1008296 273242 (P m1402.1) 325 355217 0xbbabb6dddaedaef576ddbd5deb4dddb777af7abd5bb6effdd5aad6df5b5ad76aedbdb6d7bb5b76eebdb7bbded6f7d777af77ebdb77736fbddbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1403 : {n : Nat // e1403 = n} := by
  have h : e1403 = e1403 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1404 := tape.bill axis 1008296 355217 (P m1403.1) 360 225758 0xecf6f7eddeefbddef6df76eeeb7df7bd6ef777ddef73bddddfbdbef777de7eef7bdf7ef77ef6d77befbf7eecebbbeeb7f7efbbfafaf7ddfbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1404 : {n : Nat // e1404 = n} := by
  have h : e1404 = e1404 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1405 := tape.bill axis 1008296 225758 (P m1404.1) 61 255031 0x77edad75aebbbbdddbabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1405 : {n : Nat // e1405 = n} := by
  have h : e1405 = e1405 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f302 := Tape.Logged.note
  (Tape.paid_next m1394.2 (by decide +kernel)
  (Tape.paid_next m1395.2 (by decide +kernel)
  (Tape.paid_next m1396.2 (by decide +kernel)
  (Tape.paid_next m1397.2 (by decide +kernel)
  (Tape.paid_next m1398.2 (by decide +kernel)
  (Tape.paid_next m1399.2 (by decide +kernel)
  (Tape.paid_next m1400.2 (by decide +kernel)
  (Tape.paid_next m1401.2 (by decide +kernel)
  (Tape.paid_next m1402.2 (by decide +kernel)
  (Tape.paid_next m1403.2 (by decide +kernel)
  (Tape.paid_next m1404.2 (by decide +kernel)
  (Tape.paid_stop m1405.2 (by decide +kernel)))))))))))))

def e1406 := tape.bill axis 1008296 255031 (sectionQ pool 5872 5) 281 908817 0xedbbeddf6eef7beef7dfbdfbfbefbddfbaaaaaaaaaaaaaaad6db6aaaaaaaaaaaaaaaaaaaaaaaad6db6aaaaaaaaaaaaaaaaaaaaaaaad6db6aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1406 : {n : Nat // e1406 = n} := by
  have h : e1406 = e1406 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1407 := tape.bill axis 1008296 908817 (P m1406.1) 257 796535 0xaaaaaaaaaaabbf7edaaaaaaaaaaaaaaaaaadb6d55555555555555555ad6aaaaaaaaaaaaaaaaad6daaaaaaaaaaaaaaaaaad6dedb5b6db6db6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1407 : {n : Nat // e1407 = n} := by
  have h : e1407 = e1407 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1408 := tape.bill axis 1008296 796535 (P m1407.1) 263 779413 0x5ad6d6b6b556aaaaaaaaaaaaaaaaab56b5b5adb6db6db6db6db6dadad6ad6ad55555555555555557eaaaaaad6b6dadb6b5aaaaaaaaaaaaaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1408 : {n : Nat // e1408 = n} := by
  have h : e1408 = e1408 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1409 := tape.bill axis 1008296 779413 (P m1408.1) 252 912933 0xadadb6dad6d6aaaaaaaaaaaaaaad6b6b5b6d6db5ad5aaaaaaaabeaaaaaab5aaaaaaaaaaaaab6d6aaaaaaaaaaaaad6aaaaaaaaaaaaad6aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1409 : {n : Nat // e1409 = n} := by
  have h : e1409 = e1409 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1410 := tape.bill axis 1008296 912933 (P m1409.1) 262 733743 0x5555556b6d6aaab7eaaaaaadb555555555555ad6b555555555556b5ad55555555555ad6b555555555556b5ad6abfefefaaaaaad6ad6db6d6b56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1410 : {n : Nat // e1410 = n} := by
  have h : e1410 = e1410 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1411 := tape.bill axis 1008296 733743 (P m1410.1) 305 23705 0x55555556aad6db4d6b56aaaaaaaaab5b6d6b6dad55aaaaaaab56b5b7bef7775555555555575defbddbfbdefb77df7bfbdf7ee7f7bdf7dfbdef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1411 : {n : Nat // e1411 = n} := by
  have h : e1411 = e1411 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1412 := tape.bill axis 1008296 23705 (P m1411.1) 278 888306 0xbf6fdfbfbfdfbbdf7bf7dfef7fbdaaaaaaaad5555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaabef55555555555555adb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1412 : {n : Nat // e1412 = n} := by
  have h : e1412 = e1412 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1413 := tape.bill axis 1008296 888306 (P m1412.1) 249 126022 0x56b555555555555555555555555555555ad6db6d6aaaaaaabbfdfdfaaaaaaaaaaaaaaaaaadb6aaaaaaaaaaaaaaaaaaaaaad6aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1413 : {n : Nat // e1413 = n} := by
  have h : e1413 = e1413 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1414 := tape.bill axis 1008296 126022 (P m1413.1) 249 910101 0xbbeaaadb6aaaaaaaaaaaaaaaaaaaadaaaaaaaaaaaaaaaaaaaab5aaaaaaaaabefeaaaaaaaaaaaaaaaaab5b6b55555555555555555555b6d6aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1414 : {n : Nat // e1414 = n} := by
  have h : e1414 = e1414 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1415 := tape.bill axis 1008296 910101 (P m1414.1) 31 881990 0xaaaaaaab7dd7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1415 : {n : Nat // e1415 = n} := by
  have h : e1415 = e1415 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f303 := Tape.Logged.note
  (Tape.paid_next m1406.2 (by decide +kernel)
  (Tape.paid_next m1407.2 (by decide +kernel)
  (Tape.paid_next m1408.2 (by decide +kernel)
  (Tape.paid_next m1409.2 (by decide +kernel)
  (Tape.paid_next m1410.2 (by decide +kernel)
  (Tape.paid_next m1411.2 (by decide +kernel)
  (Tape.paid_next m1412.2 (by decide +kernel)
  (Tape.paid_next m1413.2 (by decide +kernel)
  (Tape.paid_next m1414.2 (by decide +kernel)
  (Tape.paid_stop m1415.2 (by decide +kernel)))))))))))

def e1416 := tape.bill axis 1008296 881990 (sectionQ pool 5877 3) 360 292409 0x35adb6eedb3bbaef6eebbdebbebaddefdbdfbfbdefdeef777dddfaefefdfdf7defbefb7beefadfbefeef7dedfbbef77bb77bbdfbf77efbeef7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1416 : {n : Nat // e1416 = n} := by
  have h : e1416 = e1416 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1417 := tape.bill axis 1008296 292409 (P m1416.1) 130 63755 0x77ef7dd9eebafbdf79cdefbd7f7d7d6d55555adb77d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1417 : {n : Nat // e1417 = n} := by
  have h : e1417 = e1417 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f304 := Tape.Logged.note
  (Tape.paid_next m1416.2 (by decide +kernel)
  (Tape.paid_stop m1417.2 (by decide +kernel)))

def e1418 := tape.bill axis 1008296 63755 (sectionQ pool 5880 1) 229 907545 0xb9fbef75f00000000000d555555555555555555555555555555555555555555555555555555555555555555f7f555555555555ad6aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1418 : {n : Nat // e1418 = n} := by
  have h : e1418 = e1418 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1419 := tape.bill axis 1008296 907545 (P m1418.1) 242 925002 0xaaaaaaaaaad6b6d6aaaaaaaaaaaaaaaaaaad6b6d55555555555555555555556dad6aaaaaaaaaaaaaaaaaaaaadb6dad55555555555555555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1419 : {n : Nat // e1419 = n} := by
  have h : e1419 = e1419 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1420 := tape.bill axis 1008296 925002 (P m1419.1) 249 890099 0xdb6dad6bfaaaaaaaaaaad6b5555555555555555b6db555555555555555ad6b5555555555555555b6d55555555555555555adb5aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1420 : {n : Nat // e1420 = n} := by
  have h : e1420 = e1420 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1421 := tape.bill axis 1008296 890099 (P m1420.1) 250 904425 0xaad6db5ad555555555555555b6dad6bef7d55555555555b555555555aaaaaaaaaaaaaaaab555555555aaaaaaaaab6aaaaaaad6d55555555aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1421 : {n : Nat // e1421 = n} := by
  have h : e1421 = e1421 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1422 := tape.bill axis 1008296 904425 (P m1421.1) 260 767359 0x555556dad5555555ad6aaaaaabb6aaaaaaad6db6d6b55555adb6dad6aaaab5b6db5ad5555555ad6b55555556b6d6ad555556b6db6b5aaaaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1422 : {n : Nat // e1422 = n} := by
  have h : e1422 = e1422 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1423 := tape.bill axis 1008296 767359 (P m1422.1) 277 564032 0xad6b55555556b6db6b5555eaaaad6ad6b6db6db6db6db5ad5aaaaaaab58d8db6db6db76d6b6baaaaaaab5adad6da6db6cb6ddbad6ad5555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1423 : {n : Nat // e1423 = n} := by
  have h : e1423 = e1423 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1424 := tape.bill axis 1008296 564032 (P m1423.1) 278 913413 0xd6d6db6db6db6db6dad55adaab5b6db6db6b555555adb6b6dad6aaaab556b6db6b6dad555556b6db6db5ad5555555ad6db5ad5aaaaaad4db5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1424 : {n : Nat // e1424 = n} := by
  have h : e1424 = e1424 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1425 := tape.bill axis 1008296 913413 (P m1424.1) 271 454703 0xd6b556aaaafdb5ad6b55555adb6dad6aad6b6dad6aaaab5adb6dad55556b5b6db5aaaab56b5ad55556b5b6d6b556aad6b6dad6aaaab7aaaab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1425 : {n : Nat // e1425 = n} := by
  have h : e1425 = e1425 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1426 := tape.bill axis 1008296 454703 (P m1425.1) 296 455817 0xdadb4db6ddbb76edbaed6b55555ad6d6db6936dbb776ecdbb5ad55aaaaad6b6db4db6dbb76eddb6db5ad55aab556b69b5db6db76eddb6b556aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1426 : {n : Nat // e1426 = n} := by
  have h : e1426 = e1426 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1427 := tape.bill axis 1008296 455817 (P m1426.1) 209 9451 0x15ab5ad36dba6db6dbb5ad55556a5b6db6dbb76edbaebab5aaaaad69b4db6dbb76edb5aed6aaaaa5ade false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1427 : {n : Nat // e1427 = n} := by
  have h : e1427 = e1427 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1428 := tape.bill axis 1008296 9451 (P m1427.1) 211 400831 0x7ffffffffffffffffffffffffffffffffff7ab5ada6db6ddba76ed6bb5aaaaaad6db6ddbbb74eddbb5aaaaaad4db6db4eddbb56edbb5ad55554 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1428 : {n : Nat // e1428 = n} := by
  have h : e1428 = e1428 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1429 := tape.bill axis 1008296 400831 (P m1428.1) 289 550600 0x5adb4db6ddbb76aad6b6db6b5556b6db6b5aab5adb6dad555adb6db6b556b5b6db5aaaab6db6eddbaeaaad6db4db5aab75adb6dd75ad6db6d6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1429 : {n : Nat // e1429 = n} := by
  have h : e1429 = e1429 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1430 := tape.bill axis 1008296 550600 (P m1429.1) 294 347443 0xab6db6b5556db6b5556b6db5556b6db6b5aab6db5aaab5adb75d75adb6dabd6b5b5adb6eddbbabbddbb5ad55556b5b6ddbb7777776eda6daeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1430 : {n : Nat // e1430 = n} := by
  have h : e1430 = e1430 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1431 := tape.bill axis 1008296 347443 (P m1430.1) 301 336694 0xad6b6b76eddededededdbbb6dad6aaa96b5b6db6dad6b5addbaebaadb6db6db5ad6b6daebaaab5b6edd6b55b6db76d6b5ad4d36db6b5ad6eb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1431 : {n : Nat // e1431 = n} := by
  have h : e1431 = e1431 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1432 := tape.bill axis 1008296 336694 (P m1431.1) 311 332074 0x5dbb7677776edb6dad555ad6edddddbb56edbb5ad5ad6b6daddbbbbb76ad5b6d6baab5adb65bdbd9fd55adb6dde9e5e9eddb6d6baab5adb6edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1432 : {n : Nat // e1432 = n} := by
  have h : e1432 = e1432 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1433 := tape.bill axis 1008296 332074 (P m1432.1) 300 10342 0xbb76edb6b5d555addbb776e9dbb76edd75516b6ddabbbab5d4b5bb6d55b6daeba96dbb6b5ad6ed4aa936d6baadb76ebad6b76db5ad6b76d6ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1433 : {n : Nat // e1433 = n} := by
  have h : e1433 = e1433 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1434 := tape.bill axis 1008296 10342 (P m1433.1) 316 857517 0xabdb6dad555ad6eddededdddddddddb6dad5552d6db76edddddbb7b6dab5d55aab5ade9edef77aeef6db6d6b5ad36dba76eeaebaeaadb6ddbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1434 : {n : Nat // e1434 = n} := by
  have h : e1434 = e1434 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1435 := tape.bill axis 1008296 857517 (P m1434.1) 320 6052 0x6dedb6dad6b5bb76eeeeddbbaeaaad6b76eeebedef7bdef476eddbaeb8ab5addbb75776edd2d55ad6b6dbdbdbddeef76edb5d55ad6eddbbbbaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1435 : {n : Nat // e1435 = n} := by
  have h : e1435 = e1435 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1436 := tape.bill axis 1008296 6052 (P m1435.1) 313 365442 0xad6b5addbbbbbb356ed6b5adb6eddbb5b74edad6b1b6edddddddbb6db6b5a96eddbabbbededdbb6b5adb76eb55ad5bb6b55addbb76d56b76edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1436 : {n : Nat // e1436 = n} := by
  have h : e1436 = e1436 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1437 := tape.bill axis 1008296 365442 (P m1436.1) 312 271913 0xbaaadd3b7776aa9a76eddfdab75ad6eeddaab76edad6b5b76ad6edad6b5b76ad5addbb6b5ad767b556beeeeeeddddd755adb76f77bbbbbbaeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1437 : {n : Nat // e1437 = n} := by
  have h : e1437 = e1437 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1438 := tape.bill axis 1008296 271913 (P m1437.1) 315 502628 0xb76edeef76edddbaaab5adeeb6f6f6db6ebadeb5bb7b76ad6b5ad6f6eeeddaaadbbbbbbb7555b6dabba6db5ad6eddddbdb6b7adad5ad5ad5ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1438 : {n : Nat // e1438 = n} := by
  have h : e1438 = e1438 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1439 := tape.bill axis 1008296 502628 (P m1438.1) 300 260324 0xab5ab5dad5b6a9b5b6d6db5b6d6d56db5ad5edd6b6d52d6b6edab5d6b6edab5d6b6edb5bbb75b76d5abb75aedad57b5d56b76edededb5d56edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1439 : {n : Nat // e1439 = n} := by
  have h : e1439 = e1439 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1440 := tape.bill axis 1008296 260324 (P m1439.1) 316 285458 0xbdddddb76badbb7bddddbb6dad6b5bddeddbb6df5b76b6dd6dbadaebb5adadb6b6ead756dd5b756dd69b5b6d6ddaeadb7b76cead6ededdd5aa5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1440 : {n : Nat // e1440 = n} := by
  have h : e1440 = e1440 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1441 := tape.bill axis 1008296 285458 (P m1440.1) 324 665659 0xbb7b7776b6b76cddddb6d6ededdbbab76edfb7b6dddd6b5eddf7777756edb5addbdbbbb76dbad6b5adeef66bbddbb5afd6b4dd5adbbadb756b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1441 : {n : Nat // e1441 = n} := by
  have h : e1441 = e1441 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1442 := tape.bill axis 1008296 665659 (P m1441.1) 318 308433 0x76adbadaebb5db6b6dd6dbaedabb6b7eeeeb53b375aeeb775ad5b76ad56eed6bbbddd6b776ed5adbbab6fdb7b56f76f6d6bb76d6dddb6b6f775 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1442 : {n : Nat // e1442 = n} := by
  have h : e1442 = e1442 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1443 := tape.bill axis 1008296 308433 (P m1442.1) 327 647392 0xadbdbad6bdbaeb6edd6b6eeebad76f6edeedd6b5ef7776edb76dbb7a5dbbad6b6edeceddbbb775d76eef7776dd6b5d7b5ddeedb6eb56bdbbddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1443 : {n : Nat // e1443 = n} := by
  have h : e1443 = e1443 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1444 := tape.bill axis 1008296 647392 (P m1443.1) 344 524315 0xddddad75adddeeedef77dbedf6edeeaeed6db76f77bbddbedededdddbb5adb5deafbdf7bdddd5fedddddeeeeedd555aed77bbbecf77bbdedede false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1444 : {n : Nat // e1444 = n} := by
  have h : e1444 = e1444 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1445 := tape.bill axis 1008296 524315 (P m1444.1) 327 358561 0xddbad6baf5deeefbbaed7eeeeddb6b5d9edddaad6ddddbbdbad6d59db75d6bd7576ddb76d6ddbbdd6d76ed5dbb66eddbb6b6f7b6d6d6ededade false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1445 : {n : Nat // e1445 = n} := by
  have h : e1445 = e1445 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1446 := tape.bill axis 1008296 358561 (P m1445.1) 335 190312 0x76f77ef776d6ddd9b5aedeedb5b7b76b6bddeeb4b7bb775af6f76ddb13ef6d6ddbdb5babbaeddb3beadaeaddbddeeeeb5b7b76bf777ddead2d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1446 : {n : Nat // e1446 = n} := by
  have h : e1446 = e1446 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1447 := tape.bill axis 1008296 190312 (P m1446.1) 333 305954 0x5df7bdddb6bb6ddbbbb7bdbb6b5eeedbddddd75deeedd76eeeed76edecd6bdbddddadbb5ddb6b776f6b6afb6ebdedb775bbbb576edbaedbaf75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1447 : {n : Nat // e1447 = n} := by
  have h : e1447 = e1447 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1448 := tape.bill axis 1008296 305954 (P m1447.1) 345 337941 0xb775b67af6eebbbbbf6db6dad6dbb7b7bdef7bdf7df7df76eefbb76ededf6fbbddbb6d7f6ebadbb76daee6ddd6bb7b7bbddf6ceded76eef776e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1448 : {n : Nat // e1448 = n} := by
  have h : e1448 = e1448 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1449 := tape.bill axis 1008296 337941 (P m1448.1) 327 304567 0xefbbad5ef7bbad76d76ef775dbd5adbddd6d76edb776b5777aafaadbb6aeadb6deaaf6eedb76bbababab7b6edadfdb6b5775bd775557aaed74d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1449 : {n : Nat // e1449 = n} := by
  have h : e1449 = e1449 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1450 := tape.bill axis 1008296 304567 (P m1449.1) 343 765580 0xb6eddd5d5db6ddbbf75def7dbeef7bbb56bbddddeefddbd5f6bb76edee7b9dbb6b7f76f76bbbbbdbbbbdb5d9df7bb775b5deef754dd4db6bedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1450 : {n : Nat // e1450 = n} := by
  have h : e1450 = e1450 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1451 := tape.bill axis 1008296 765580 (P m1450.1) 330 145517 0xeeaeed5d76dbdd9d76eb6bddaddbdb6eed76dbed5aed6b6eceef776db6aabb7776dad6ddddfb3dea6dbb7dfbb77776ed6bdbdbef7bbb6ddb5ae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1451 : {n : Nat // e1451 = n} := by
  have h : e1451 = e1451 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1452 := tape.bill axis 1008296 145517 (P m1451.1) 341 119641 0x6d5bbd75ebeef6fbdb5dbb77bdedd6adeef6bbdbaedb6beddddb5dbbdbbdbb7bb5bddb7b7bdb6bb7bab5dafad75deeedbddf76deed56edddbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1452 : {n : Nat // e1452 = n} := by
  have h : e1452 = e1452 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1453 := tape.bill axis 1008296 119641 (P m1452.1) 336 528818 0x5d73bef6dbbbbb5dbbbf77bdddaaf6eef77dddf775af6fbdeeefb6ed75bb6eb776def6eddf6edb5ef765eeedbbdb6cbb5adeab56ad5b55b6bad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1453 : {n : Nat // e1453 = n} := by
  have h : e1453 = e1453 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1454 := tape.bill axis 1008296 528818 (P m1453.1) 340 647655 0xb5b6edb6db6abeb6bbbdeeef6eb5b777dbdeed6edb7b67beeb7ddfd7bdb6f76dbddb6ebbb75b7bb776eb74fb776ddaebaf5df7bf7bef7b5dedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1454 : {n : Nat // e1454 = n} := by
  have h : e1454 = e1454 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1455 := tape.bill axis 1008296 647655 (P m1454.1) 345 531738 0xddedf75db5dddefbed5a57def77baedddbdd775ddbd5db3dbb5ddeeeddd5f6eadd7b7bddbbb6b6f7bdedddd5af7bedddad6fdb6f5b56ed5b76d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1455 : {n : Nat // e1455 = n} := by
  have h : e1455 = e1455 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1456 := tape.bill axis 1008296 531738 (P m1455.1) 353 227807 0x6daeedb6eb6daeed7f77bd76bdeeefbddd76eef6eeef6ef7defbddded57ef6dd76cef7beeef7defbb6eeeedddf7bdeeeef7bf7b7ddd5f56dbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1456 : {n : Nat // e1456 = n} := by
  have h : e1456 = e1456 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1457 := tape.bill axis 1008296 227807 (P m1456.1) 346 100582 0xb6eeb5eb3ab577b775b6db7dedb575bb9def7beeddd6dfbddef6fb765dbbddddb75f7b6dbd76edb9eeaeefb7775bdeed5eeddbddefbef7b7abb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1457 : {n : Nat // e1457 = n} := by
  have h : e1457 = e1457 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1458 := tape.bill axis 1008296 100582 (P m1457.1) 354 151892 0x36dbbbbefbbbeef7eaf6aaded6ddbbbecf5dbeeceddbdedd9bb9deeaeb5f7ddbbbf7dedddbb7a7dddf7bf7def6f7777bdb2deeeef6ef759dded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1458 : {n : Nat // e1458 = n} := by
  have h : e1458 = e1458 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1459 := tape.bill axis 1008296 151892 (P m1458.1) 356 177848 0xb7bbded59ddbd7bbbeaaafb5dbbde7defedf777ddef5d6bdbb9ddef6f56fdddef7af7f6eeefbddf77af5d7dbbdf77bf77daaff5ef7753bb5ebb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1459 : {n : Nat // e1459 = n} := by
  have h : e1459 = e1459 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1460 := tape.bill axis 1008296 177848 (P m1459.1) 351 136653 0x5dbbbdaf777b76d9677abfbbefbbef7df7bef7bb7736bbbdeef7debbef7b556dea9356db77aa7776f5776eef6d75eededafb6ddb7776f6bddb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1460 : {n : Nat // e1460 = n} := by
  have h : e1460 = e1460 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1461 := tape.bill axis 1008296 136653 (P m1460.1) 360 710297 0xafbdb5d5f777efbbedef7b5bddbad7ddefbddfbef3efbdb57dd9f7aeeddbdeddbb6eedecaedb777beeef75bbef776bbb777d576bf77bb75adf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1461 : {n : Nat // e1461 = n} := by
  have h : e1461 = e1461 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1462 := tape.bill axis 1008296 710297 (P m1461.1) 343 127038 0x2ed76f7beef6debdbdbf76dbadef75beb5b6db6ebbb6add76ddb76ddbedbdeddbbdb5eeedbeb39bdbbb77bdb56d3bbdd776fbddb6f7b57bdf6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1462 : {n : Nat // e1462 = n} := by
  have h : e1462 = e1462 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1463 := tape.bill axis 1008296 127038 (P m1462.1) 21 946924 0x2f7b77d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1463 : {n : Nat // e1463 = n} := by
  have h : e1463 = e1463 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f305 := Tape.Logged.note
  (Tape.paid_next m1418.2 (by decide +kernel)
  (Tape.paid_next m1419.2 (by decide +kernel)
  (Tape.paid_next m1420.2 (by decide +kernel)
  (Tape.paid_next m1421.2 (by decide +kernel)
  (Tape.paid_next m1422.2 (by decide +kernel)
  (Tape.paid_next m1423.2 (by decide +kernel)
  (Tape.paid_next m1424.2 (by decide +kernel)
  (Tape.paid_next m1425.2 (by decide +kernel)
  (Tape.paid_next m1426.2 (by decide +kernel)
  (Tape.paid_next m1427.2 (by decide +kernel)
  (Tape.paid_next m1428.2 (by decide +kernel)
  (Tape.paid_next m1429.2 (by decide +kernel)
  (Tape.paid_next m1430.2 (by decide +kernel)
  (Tape.paid_next m1431.2 (by decide +kernel)
  (Tape.paid_next m1432.2 (by decide +kernel)
  (Tape.paid_next m1433.2 (by decide +kernel)
  (Tape.paid_next m1434.2 (by decide +kernel)
  (Tape.paid_next m1435.2 (by decide +kernel)
  (Tape.paid_next m1436.2 (by decide +kernel)
  (Tape.paid_next m1437.2 (by decide +kernel)
  (Tape.paid_next m1438.2 (by decide +kernel)
  (Tape.paid_next m1439.2 (by decide +kernel)
  (Tape.paid_next m1440.2 (by decide +kernel)
  (Tape.paid_next m1441.2 (by decide +kernel)
  (Tape.paid_next m1442.2 (by decide +kernel)
  (Tape.paid_next m1443.2 (by decide +kernel)
  (Tape.paid_next m1444.2 (by decide +kernel)
  (Tape.paid_next m1445.2 (by decide +kernel)
  (Tape.paid_next m1446.2 (by decide +kernel)
  (Tape.paid_next m1447.2 (by decide +kernel)
  (Tape.paid_next m1448.2 (by decide +kernel)
  (Tape.paid_next m1449.2 (by decide +kernel)
  (Tape.paid_next m1450.2 (by decide +kernel)
  (Tape.paid_next m1451.2 (by decide +kernel)
  (Tape.paid_next m1452.2 (by decide +kernel)
  (Tape.paid_next m1453.2 (by decide +kernel)
  (Tape.paid_next m1454.2 (by decide +kernel)
  (Tape.paid_next m1455.2 (by decide +kernel)
  (Tape.paid_next m1456.2 (by decide +kernel)
  (Tape.paid_next m1457.2 (by decide +kernel)
  (Tape.paid_next m1458.2 (by decide +kernel)
  (Tape.paid_next m1459.2 (by decide +kernel)
  (Tape.paid_next m1460.2 (by decide +kernel)
  (Tape.paid_next m1461.2 (by decide +kernel)
  (Tape.paid_next m1462.2 (by decide +kernel)
  (Tape.paid_stop m1463.2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))

def e1464 := tape.bill axis 1008296 946924 (sectionQ pool 5881 26) 349 601785 0xbdbb76b5ad6addbb75556eabdebbbbadeedd76ecedcdeebbb6fb5aefb7bbb6b7adddbd3efbdefdbefbdefbef7beeeddf7ededeedaeddf7766e9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1464 : {n : Nat // e1464 = n} := by
  have h : e1464 = e1464 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1465 := tape.bill axis 1008296 601785 (P m1464.1) 328 15831 0x6f6555af6efdef5fbdfbceeabbbefb6bd77d1bdf77defddfb7773eaf7def6f7dddeedbf7ba777b56bbbbdd77b76b6edb76eef76aaaaaaab55aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1465 : {n : Nat // e1465 = n} := by
  have h : e1465 = e1465 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1466 := tape.bill axis 1008296 15831 (P m1465.1) 57 53932 0x2afb55aafdd5ab6eaedead true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1466 : {n : Nat // e1466 = n} := by
  have h : e1466 = e1466 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f306 := Tape.Logged.note
  (Tape.paid_next m1464.2 (by decide +kernel)
  (Tape.paid_next m1465.2 (by decide +kernel)
  (Tape.paid_stop m1466.2 (by decide +kernel))))

def e1467 := tape.bill axis 1008296 53932 (sectionQ pool 5907 12) 275 361820 0xf5af6db76eb5ab76db5babbba6a6eddedb5aedd5bdfffffffffbdfffffffffb4f6b5b6db5aaaaad6ad6fdeddd5bdbbd75debb76b559bdfb3edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1467 : {n : Nat // e1467 = n} := by
  have h : e1467 = e1467 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1468 := tape.bill axis 1008296 361820 (P m1467.1) 176 67836 0x3dddef7557b7bbdbbef7bbf7ef7dbbf7ddedefbef7baebd56dbb5dbbaf75 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1468 : {n : Nat // e1468 = n} := by
  have h : e1468 = e1468 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f307 := Tape.Logged.note
  (Tape.paid_next m1467.2 (by decide +kernel)
  (Tape.paid_stop m1468.2 (by decide +kernel)))

def e1469 := tape.bill axis 1008296 67836 (sectionQ pool 5919 17) 315 512963 0xdbbdeeeeedd5def77df6fbeeeaab5b6db76e9dbdbb6d56a76d5addb5ab6ddb55b76eb5b6dd75ad6dd75ad6fbb6dd75d556db6db6aab5b6db5aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1469 : {n : Nat // e1469 = n} := by
  have h : e1469 = e1469 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1470 := tape.bill axis 1008296 512963 (P m1469.1) 288 484070 0x55a96db5d7556b5bb76ebaaab5adb6b5ad6db6db6dad6b5b6db6d555ada6db6db5aad6db6db6b5ad6da6ddb6d6aaad6edd35ad55b6b6ddbaeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1470 : {n : Nat // e1470 = n} := by
  have h : e1470 = e1470 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1471 := tape.bill axis 1008296 484070 (P m1470.1) 293 172016 0x56a6db6db6d6b5adb6eddb5aeaad6b6ddbaeaaa9f77bdf5ad6db5db7777b6b5b55b756d555b6db555555555557e7f6dad6dbda7bddb6db6fb73 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1471 : {n : Nat // e1471 = n} := by
  have h : e1471 = e1471 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1472 := tape.bill axis 1008296 172016 (P m1471.1) 277 71410 0x5d77776d6ef76d76cdbdededf7aed6f76fb76b6ddededd7bdbdf5efbbbbdeefbefbdefdefdf6b5ad6eddfbaefed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1472 : {n : Nat // e1472 = n} := by
  have h : e1472 = e1472 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f308 := Tape.Logged.note
  (Tape.paid_next m1469.2 (by decide +kernel)
  (Tape.paid_next m1470.2 (by decide +kernel)
  (Tape.paid_next m1471.2 (by decide +kernel)
  (Tape.paid_stop m1472.2 (by decide +kernel)))))

def e1473 := tape.bill axis 1008296 71410 (sectionQ pool 5936 12) 340 67850 0xf6edcefb6f7b5eedbbbbdedfb5edef77def5f76f7bdddbbefbb5ab76fdf6ed776b56ad6eb5b75b5dbead6b6eded57b76aefbf7b6df77eef7bee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1473 : {n : Nat // e1473 = n} := by
  have h : e1473 = e1473 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1474 := tape.bill axis 1008296 67850 (P m1473.1) 358 134806 0x1fdb5ddef7bdef7bdefbde6eb5556b57deef5b6f6f7dfd2fbbdfbdbddb7efbdfdf7defdddedaaebeefd97bddfdefddf75dfbdfbeef77aef7dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1474 : {n : Nat // e1474 = n} := by
  have h : e1474 = e1474 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f309 := Tape.Logged.note
  (Tape.paid_next m1473.2 (by decide +kernel)
  (Tape.paid_stop m1474.2 (by decide +kernel)))

def e1475 := tape.bill axis 1008296 134806 (sectionQ pool 5948 5) 227 1002050 0x177badeebdf77bef77777bdef66ded6a7b56ddef7beefde77bdbbbffffffad55556aab6abafbffffffffd56aadad5abd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1475 : {n : Nat // e1475 = n} := by
  have h : e1475 = e1475 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f310 := Tape.Logged.note
  (Tape.paid_stop m1475.2 (by decide +kernel))

def e1476 := tape.bill axis 1008296 1002050 (sectionQ pool 5953 7) 308 189085 0x7ffffffd5aaad6db56b5ad7b7b35d7776bbb77b76eebaedb7757bbdb5bdbabad6b5dddef6bbd3db775d75ad6f6eeeeeddb69b6ddbb76ed3def7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1476 : {n : Nat // e1476 = n} := by
  have h : e1476 = e1476 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1477 := tape.bill axis 1008296 189085 (P m1476.1) 327 595450 0xb7b6eeedb5ad7bddeeceeddb6db6f6b5d7aef77bbdbed37daedbbb6eddbaddaeeeed6ddb5b76ddb5badbad7b76d76eeeb6bb7badaedd6bdbdda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1477 : {n : Nat // e1477 = n} := by
  have h : e1477 = e1477 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1478 := tape.bill axis 1008296 595450 (P m1477.1) 329 234175 0xebb5775dbb76eb6f76f756d76f6ad77775daf6f6b4bb37edeeea95bb5b7bbadbbdb5dbddadbdeeeed76edaf6dddb6ef775af4abd76ef75b7bb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1478 : {n : Nat // e1478 = n} := by
  have h : e1478 = e1478 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1479 := tape.bill axis 1008296 234175 (P m1478.1) 339 222834 0xb6bb7bb5aedb75b73b6d76af75daeeeddb5dbaddb776ed6ddbb777bbee77ddeeeda6edadbdb6ddef7defbefdddd5dbb6dddd75d7bdddf7b77ba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1479 : {n : Nat // e1479 = n} := by
  have h : e1479 = e1479 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1480 := tape.bill axis 1008296 222834 (P m1479.1) 319 140155 0xdef7df7bedb6eed6f6edeeef77bbedededed7b6b555b6db54dab69db56d696db5db6b6b5ad6bad75b6db556aeb6b5b5b56db75bab75bdef7bde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1480 : {n : Nat // e1480 = n} := by
  have h : e1480 = e1480 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1481 := tape.bill axis 1008296 140155 (P m1480.1) 349 247712 0xefbbbeded9eed6baf6f7bdef71f7dcfdbb776dbdbbb5b7bdddef7df7bbef7dddef77a76d6b7b77bbbef7dcf7dddefbbbd74daedef5ddeb6dedb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1481 : {n : Nat // e1481 = n} := by
  have h : e1481 = e1481 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1482 := tape.bill axis 1008296 247712 (P m1481.1) 331 706344 0xb7abbbab77b7b6b7bd5bb77bd5b6ddeedd5bb776dbddaef5baaabb4b76ddbbb777b4f76eeedddeeddedeeeedb6dbd5ab7bb7b76db377aeeeddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1482 : {n : Nat // e1482 = n} := by
  have h : e1482 = e1482 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1483 := tape.bill axis 1008296 706344 (P m1482.1) 336 186127 0x75bb6f6aad6e76dbbdddef777abdb7bb775df6dedaddbb77777b6d5eb7dbbdddb7bb7b5774f77b6ddb77bb5efbdb6dd5bbab7756eedefabdddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1483 : {n : Nat // e1483 = n} := by
  have h : e1483 = e1483 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1484 := tape.bill axis 1008296 186127 (P m1483.1) 332 132567 0x5ea9b577776ab76eeedbbddefabd5ab6bbb6dbebbb6eb76cdb6f6ebd7aebaab6debddb57baf75dd6d766bdd6f6dbddaeb7fd77ddbddddeeed77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1484 : {n : Nat // e1484 = n} := by
  have h : e1484 = e1484 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1485 := tape.bill axis 1008296 132567 (P m1484.1) 348 106409 0x5deeef77bb76ef76bdefabbddaeed5ef6bef7bb77ddebdef56da7ddabddf56eefbdddbedebdeddeebadf5dcf7b777deedbbbeef5fbdef376fbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1485 : {n : Nat // e1485 = n} := by
  have h : e1485 = e1485 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1486 := tape.bill axis 1008296 106409 (P m1485.1) 353 521069 0xb6ddf5dd7beededbbdbdeddeededbbdeeedb7df5f7bbbbbddb57bb7dddddabdfdf7bdeeeef75bdedd73bdcfef7deeddeeddbd7bdeef7df7bf7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1486 : {n : Nat // e1486 = n} := by
  have h : e1486 = e1486 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1487 := tape.bill axis 1008296 521069 (P m1486.1) 231 24086 0x7776b75def7def7d7f9ff6b76edddddddddddddddbba75aaab5bb5b7abddddba6db6db5aeb5addbbd7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1487 : {n : Nat // e1487 = n} := by
  have h : e1487 = e1487 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f311 := Tape.Logged.note
  (Tape.paid_next m1476.2 (by decide +kernel)
  (Tape.paid_next m1477.2 (by decide +kernel)
  (Tape.paid_next m1478.2 (by decide +kernel)
  (Tape.paid_next m1479.2 (by decide +kernel)
  (Tape.paid_next m1480.2 (by decide +kernel)
  (Tape.paid_next m1481.2 (by decide +kernel)
  (Tape.paid_next m1482.2 (by decide +kernel)
  (Tape.paid_next m1483.2 (by decide +kernel)
  (Tape.paid_next m1484.2 (by decide +kernel)
  (Tape.paid_next m1485.2 (by decide +kernel)
  (Tape.paid_next m1486.2 (by decide +kernel)
  (Tape.paid_stop m1487.2 (by decide +kernel)))))))))))))

def a298 := [R m1330.1,R m1329.1,R m1332.1,R m1331.1,R m1333.1,R m1357.1]

def b298 := (U a298).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c298 : {n : Nat // b298 = n} := by
  have h : b298 = b298 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g298 := Sparse.Dispatch.restored c298.2 (by decide +kernel)

def a299 := [R m1356.1,R m1355.1,R m1354.1,R m1353.1]

def b299 := (U a299).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c299 : {n : Nat // b299 = n} := by
  have h : b299 = b299 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g299 := Sparse.Dispatch.restored c299.2 (by decide +kernel)

def a300 := [R m1352.1,R m1351.1,R m1350.1,R m1349.1]

def b300 := (U a300).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c300 : {n : Nat // b300 = n} := by
  have h : b300 = b300 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g300 := Sparse.Dispatch.restored c300.2 (by decide +kernel)

def a301 := [R m1348.1,R m1347.1,R m1346.1,R m1345.1]

def b301 := (U a301).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c301 : {n : Nat // b301 = n} := by
  have h : b301 = b301 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g301 := Sparse.Dispatch.restored c301.2 (by decide +kernel)

def a302 := [R m1344.1,R m1343.1,R m1342.1,R m1341.1]

def b302 := (U a302).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c302 : {n : Nat // b302 = n} := by
  have h : b302 = b302 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g302 := Sparse.Dispatch.restored c302.2 (by decide +kernel)

def a303 := [R m1340.1,R m1339.1,R m1338.1,R m1337.1]

def b303 := (U a303).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c303 : {n : Nat // b303 = n} := by
  have h : b303 = b303 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g303 := Sparse.Dispatch.restored c303.2 (by decide +kernel)

def a304 := [R m1336.1,R m1335.1,R m1334.1,R m1364.1,R m1363.1]

def b304 := (U a304).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c304 : {n : Nat // b304 = n} := by
  have h : b304 = b304 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g304 := Sparse.Dispatch.restored c304.2 (by decide +kernel)

def a305 := [R m1362.1,R m1361.1,R m1360.1,R m1359.1]

def b305 := (U a305).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c305 : {n : Nat // b305 = n} := by
  have h : b305 = b305 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g305 := Sparse.Dispatch.restored c305.2 (by decide +kernel)

def a306 := [R m1358.1,R m1366.1,R m1365.1,R m1368.1,R m1367.1]

def b306 := (U a306).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c306 : {n : Nat // b306 = n} := by
  have h : b306 = b306 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g306 := Sparse.Dispatch.restored c306.2 (by decide +kernel)

def a307 := [R m1370.1,R m1369.1,R m1375.1,R m1374.1,R m1373.1]

def b307 := (U a307).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c307 : {n : Nat // b307 = n} := by
  have h : b307 = b307 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g307 := Sparse.Dispatch.restored c307.2 (by decide +kernel)

def a308 := [R m1372.1,R m1371.1,R m1377.1,R m1376.1,R m1379.1]

def b308 := (U a308).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c308 : {n : Nat // b308 = n} := by
  have h : b308 = b308 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g308 := Sparse.Dispatch.restored c308.2 (by decide +kernel)

def a309 := [R m1378.1,R m1381.1,R m1380.1,R m1383.1,R m1382.1,R m1385.1]

def b309 := (U a309).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c309 : {n : Nat // b309 = n} := by
  have h : b309 = b309 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g309 := Sparse.Dispatch.restored c309.2 (by decide +kernel)

def a310 := [R m1384.1,R m1393.1,R m1392.1,R m1391.1,R m1390.1]

def b310 := (U a310).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c310 : {n : Nat // b310 = n} := by
  have h : b310 = b310 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g310 := Sparse.Dispatch.restored c310.2 (by decide +kernel)

def a311 := [R m1389.1,R m1388.1,R m1387.1,R m1386.1,R m1405.1]

def b311 := (U a311).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c311 : {n : Nat // b311 = n} := by
  have h : b311 = b311 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g311 := Sparse.Dispatch.restored c311.2 (by decide +kernel)

def a312 := [R m1404.1,R m1403.1,R m1402.1,R m1401.1]

def b312 := (U a312).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c312 : {n : Nat // b312 = n} := by
  have h : b312 = b312 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g312 := Sparse.Dispatch.restored c312.2 (by decide +kernel)

def a313 := [R m1400.1,R m1399.1,R m1398.1,R m1397.1]

def b313 := (U a313).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c313 : {n : Nat // b313 = n} := by
  have h : b313 = b313 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g313 := Sparse.Dispatch.restored c313.2 (by decide +kernel)

def a314 := [R m1396.1,R m1395.1,R m1394.1,R m1415.1,R m1414.1]

def b314 := (U a314).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c314 : {n : Nat // b314 = n} := by
  have h : b314 = b314 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g314 := Sparse.Dispatch.restored c314.2 (by decide +kernel)

def a315 := [R m1413.1,R m1412.1,R m1411.1,R m1410.1]

def b315 := (U a315).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c315 : {n : Nat // b315 = n} := by
  have h : b315 = b315 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g315 := Sparse.Dispatch.restored c315.2 (by decide +kernel)

def a316 := [R m1409.1,R m1408.1,R m1407.1,R m1406.1,R m1417.1]

def b316 := (U a316).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c316 : {n : Nat // b316 = n} := by
  have h : b316 = b316 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g316 := Sparse.Dispatch.restored c316.2 (by decide +kernel)

def a317 := [R m1416.1,R m1463.1,R m1462.1,R m1461.1,R m1460.1]

def b317 := (U a317).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c317 : {n : Nat // b317 = n} := by
  have h : b317 = b317 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g317 := Sparse.Dispatch.restored c317.2 (by decide +kernel)

def a318 := [R m1459.1,R m1458.1,R m1457.1,R m1456.1]

def b318 := (U a318).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c318 : {n : Nat // b318 = n} := by
  have h : b318 = b318 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g318 := Sparse.Dispatch.restored c318.2 (by decide +kernel)

def a319 := [R m1455.1,R m1454.1,R m1453.1,R m1452.1]

def b319 := (U a319).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c319 : {n : Nat // b319 = n} := by
  have h : b319 = b319 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g319 := Sparse.Dispatch.restored c319.2 (by decide +kernel)

def a320 := [R m1451.1,R m1450.1,R m1449.1,R m1448.1]

def b320 := (U a320).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c320 : {n : Nat // b320 = n} := by
  have h : b320 = b320 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g320 := Sparse.Dispatch.restored c320.2 (by decide +kernel)

def a321 := [R m1447.1,R m1446.1,R m1445.1,R m1444.1]

def b321 := (U a321).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c321 : {n : Nat // b321 = n} := by
  have h : b321 = b321 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g321 := Sparse.Dispatch.restored c321.2 (by decide +kernel)

def a322 := [R m1443.1,R m1442.1,R m1441.1,R m1440.1]

def b322 := (U a322).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c322 : {n : Nat // b322 = n} := by
  have h : b322 = b322 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g322 := Sparse.Dispatch.restored c322.2 (by decide +kernel)

def a323 := [R m1439.1,R m1438.1,R m1437.1,R m1436.1]

def b323 := (U a323).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c323 : {n : Nat // b323 = n} := by
  have h : b323 = b323 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g323 := Sparse.Dispatch.restored c323.2 (by decide +kernel)

def a324 := [R m1435.1,R m1434.1,R m1433.1,R m1432.1]

def b324 := (U a324).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c324 : {n : Nat // b324 = n} := by
  have h : b324 = b324 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g324 := Sparse.Dispatch.restored c324.2 (by decide +kernel)

def a325 := [R m1431.1,R m1430.1,R m1429.1,R m1428.1]

def b325 := (U a325).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c325 : {n : Nat // b325 = n} := by
  have h : b325 = b325 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g325 := Sparse.Dispatch.restored c325.2 (by decide +kernel)

def a326 := [R m1427.1,R m1426.1,R m1425.1,R m1424.1]

def b326 := (U a326).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c326 : {n : Nat // b326 = n} := by
  have h : b326 = b326 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g326 := Sparse.Dispatch.restored c326.2 (by decide +kernel)

def a327 := [R m1423.1,R m1422.1,R m1421.1,R m1420.1]

def b327 := (U a327).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c327 : {n : Nat // b327 = n} := by
  have h : b327 = b327 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g327 := Sparse.Dispatch.restored c327.2 (by decide +kernel)

def a328 := [R m1419.1,R m1418.1,R m1466.1,R m1465.1,R m1464.1]

def b328 := (U a328).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c328 : {n : Nat // b328 = n} := by
  have h : b328 = b328 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g328 := Sparse.Dispatch.restored c328.2 (by decide +kernel)

def a329 := [R m1468.1,R m1467.1,R m1472.1,R m1471.1,R m1470.1]

def b329 := (U a329).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c329 : {n : Nat // b329 = n} := by
  have h : b329 = b329 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g329 := Sparse.Dispatch.restored c329.2 (by decide +kernel)

def a330 := [R m1469.1,R m1474.1,R m1473.1,R m1475.1,R m1487.1]

def b330 := (U a330).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c330 : {n : Nat // b330 = n} := by
  have h : b330 = b330 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g330 := Sparse.Dispatch.restored c330.2 (by decide +kernel)

def a331 := [R m1486.1,R m1485.1,R m1484.1,R m1483.1]

def b331 := (U a331).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c331 : {n : Nat // b331 = n} := by
  have h : b331 = b331 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g331 := Sparse.Dispatch.restored c331.2 (by decide +kernel)

def a332 := [R m1482.1,R m1481.1,R m1480.1,R m1479.1]

def b332 := (U a332).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c332 : {n : Nat // b332 = n} := by
  have h : b332 = b332 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g332 := Sparse.Dispatch.restored c332.2 (by decide +kernel)

def a333 := [R m1478.1,R m1477.1,R m1476.1]

def b333 := (U a333).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c333 : {n : Nat // b333 = n} := by
  have h : b333 = b333 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g333 := Sparse.Dispatch.restored c333.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg8 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f287 (Tape.Folder.link f288 f289)) (Tape.Folder.link f290 (Tape.Folder.link f291 f292))) (Tape.Folder.link (Tape.Folder.link f293 (Tape.Folder.link f294 f295)) (Tape.Folder.link f296 (Tape.Folder.link f297 f298)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f299 (Tape.Folder.link f300 f301)) (Tape.Folder.link f302 (Tape.Folder.link f303 f304))) (Tape.Folder.link (Tape.Folder.link f305 (Tape.Folder.link f306 f307)) (Tape.Folder.link (Tape.Folder.link f308 f309) (Tape.Folder.link f310 f311)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered8 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g298 g299) (TotalsOf.link g300 g301)) (TotalsOf.link (TotalsOf.link g302 g303) (TotalsOf.link g304 (TotalsOf.link g305 g306)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g307 g308) (TotalsOf.link g309 g310)) (TotalsOf.link (TotalsOf.link g311 g312) (TotalsOf.link g313 (TotalsOf.link g314 g315))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g316 g317) (TotalsOf.link g318 g319)) (TotalsOf.link (TotalsOf.link g320 g321) (TotalsOf.link g322 (TotalsOf.link g323 g324)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g325 g326) (TotalsOf.link g327 g328)) (TotalsOf.link (TotalsOf.link g329 g330) (TotalsOf.link g331 (TotalsOf.link g332 g333))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total8 : TotalsOf leg8.logs := gathered8

def checkpoint8 := total8.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache8 : {n : Nat // checkpoint8 = n} := by
  have h : checkpoint8 = checkpoint8 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net8 := total8.cache cache8.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
