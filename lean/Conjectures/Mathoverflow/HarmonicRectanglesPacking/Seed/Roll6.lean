import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e998 := tape.bill axis 1008296 10975 (sectionQ pool 5242 16) 283 896785 0x5b6db5aaaaad6b5ad555555ad6b5aaaaad6b6b5ad5555d6db6b56b55555ad5adb6db6db5aaaaaaab52db6db6d6db5adddbdcf7df7dd6aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m998 : {n : Nat // e998 = n} := by
  have h : e998 = e998 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e999 := tape.bill axis 1008296 896785 (P m998.1) 246 952225 0xaaaaaaaaaaab6db6aaaaaaaaaaaaaaaaaab5adb5aaaaaaaaaaaaaaaaaaab5adb6dad555555555555555556b5b6d6b55555555555555555555b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m999 : {n : Nat // e999 = n} := by
  have h : e999 = e999 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1000 := tape.bill axis 1008296 952225 (P m999.1) 251 818540 0xdb6d5555555555555555555b555555555556b5b6d6b5555555555555556b56b5ad555555555555555556b5b6d6b55555555555555adad6db6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1000 : {n : Nat // e1000 = n} := by
  have h : e1000 = e1000 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1001 := tape.bill axis 1008296 818540 (P m1000.1) 276 746257 0xaad55555555555556b6db6b556aaaaaaaaaaaaaaad6b6db6afed6aad6b4b6db6db6db6baeaaaab5a35b6db76edbb75d756aaaab5adb6db6db76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1001 : {n : Nat // e1001 = n} := by
  have h : e1001 = e1001 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1002 := tape.bill axis 1008296 746257 (P m1001.1) 316 391096 0x76edb5aaaaad6b65b2db76ef7eedeeef7b76f6f6efdef7bddedb56b5adbcb5bbfaeab5bbddbdabb7bbb76b6ef5b776feaab55b5aa555aedb6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1002 : {n : Nat // e1002 = n} := by
  have h : e1002 = e1002 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1003 := tape.bill axis 1008296 391096 (P m1002.1) 70 637523 0x2d5cd6feffffffaab555b5d7aeb5dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1003 : {n : Nat // e1003 = n} := by
  have h : e1003 = e1003 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f230 := Tape.Logged.note
  (Tape.paid_next m998.2 (by decide +kernel)
  (Tape.paid_next m999.2 (by decide +kernel)
  (Tape.paid_next m1000.2 (by decide +kernel)
  (Tape.paid_next m1001.2 (by decide +kernel)
  (Tape.paid_next m1002.2 (by decide +kernel)
  (Tape.paid_stop m1003.2 (by decide +kernel)))))))

def e1004 := tape.bill axis 1008296 637523 (sectionQ pool 5258 6) 350 969851 0xdb5b6ad6dddeddeeeebdddb5b76b775bddeeef5ddb76d6fdf77defbdef7badf7bddd7df5bedbdefbeedf7bfb7df7df7bb7b9f7ddcefbddfdd56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1004 : {n : Nat // e1004 = n} := by
  have h : e1004 = e1004 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1005 := tape.bill axis 1008296 969851 (P m1004.1) 155 104248 0x6f5ed75dddbdbbbbef6dd75bdb6db6beeecfdedfafbddddddeedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1005 : {n : Nat // e1005 = n} := by
  have h : e1005 = e1005 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f231 := Tape.Logged.note
  (Tape.paid_next m1004.2 (by decide +kernel)
  (Tape.paid_stop m1005.2 (by decide +kernel)))

def e1006 := tape.bill axis 1008296 104248 (sectionQ pool 5264 3) 354 760809 0xbf7dbbb76dddddefdabbbedded77ef77ddbdedddef7ddbeeeedddeeef7afb77dd7d77beeddbb76dfb75dab7bbbb3bb7bdedbbb6edeeb7b9db77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1006 : {n : Nat // e1006 = n} := by
  have h : e1006 = e1006 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1007 := tape.bill axis 1008296 760809 (P m1006.1) 146 981246 0x35eeef7bdbbb7bddbbdbbdd76eeef7bdbbb775ddefbef76dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1007 : {n : Nat // e1007 = n} := by
  have h : e1007 = e1007 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f232 := Tape.Logged.note
  (Tape.paid_next m1006.2 (by decide +kernel)
  (Tape.paid_stop m1007.2 (by decide +kernel)))

def e1008 := tape.bill axis 1008296 981246 (sectionQ pool 5267 1) 142 1000692 0x1ffffaaad6ab5ad555b6db5aeb4ab756dddddad5bb6dbb56edbdaefbadd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1008 : {n : Nat // e1008 = n} := by
  have h : e1008 = e1008 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f233 := Tape.Logged.note
  (Tape.paid_stop m1008.2 (by decide +kernel))

def e1009 := tape.bill axis 1008296 1000692 (sectionQ pool 5268 1) 153 998234 0x1ffffff55555aab55b56db6ab6db76ad76db6d6b4dadadd6db5b6adb4eb76edb5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1009 : {n : Nat // e1009 = n} := by
  have h : e1009 = e1009 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f234 := Tape.Logged.note
  (Tape.paid_stop m1009.2 (by decide +kernel))

def e1010 := tape.bill axis 1008296 998234 (sectionQ pool 5269 6) 268 385421 0x7fffffffff55aaaab6b5aaaab5b6dadadaab5b6adad756ad69576ebad56db5b52edaddd6b6eb5adb4db6d6b556b5bb56eddaeb5ad6adeddbb5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1010 : {n : Nat // e1010 = n} := by
  have h : e1010 = e1010 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1011 := tape.bill axis 1008296 385421 (P m1010.1) 302 748058 0xaab6d376eddbb5ad4b4db6eddbb75556b6d5bb56b5aaab53b76eddad6ab5b6ddbb76ed5ad56b6dba56ed5b35ad4b6db6eddbb76b555b6db76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1011 : {n : Nat // e1011 = n} := by
  have h : e1011 = e1011 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1012 := tape.bill axis 1008296 748058 (P m1011.1) 304 894884 0x5bb5aaaa5addbddededb6d55ad6dbbbb76eddb5ad6b4db6f6eddadad555ad6eddddbb6dad6a5adb6f6addab76b5556b69b75576eddd75aab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1012 : {n : Nat // e1012 = n} := by
  have h : e1012 = e1012 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1013 := tape.bill axis 1008296 894884 (P m1012.1) 308 332897 0x6ddadbb6db6b5aab5adededededdbb75d556db5bb7bbdbb6dad6ab5b5bb7b7abddddbb5aeaad6b74edddddbb76b5556b5b6ddbb76addb6d6b55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1013 : {n : Nat // e1013 = n} := by
  have h : e1013 = e1013 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1014 := tape.bill axis 1008296 332897 (P m1013.1) 327 486126 0xb5addbb7777777775d555ad6db76eddbb7b6dad7556b5bb76eeeeddbb6ddf776debadbdddef7bdb376ab6edef73dbbbb6ebd75eeefbeeeef776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1014 : {n : Nat // e1014 = n} := by
  have h : e1014 = e1014 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1015 := tape.bill axis 1008296 486126 (P m1014.1) 339 741386 0xeb5d77bdf77bbdef76bab77bbbddef6eaf6b5376efdef77776eedeb5d7bbbddf77bb7b36bb76edefbef6f677693ad6f77bbdeaef6dbdb2d6bbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1015 : {n : Nat // e1015 = n} := by
  have h : e1015 = e1015 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1016 := tape.bill axis 1008296 741386 (P m1015.1) 349 152434 0xdddeefbbf6dddbdbaebdef777bbb6fb77776baebdeeef73dedd777776dd6bd777bdf7bdeceedb776ad6eef7df7df7bdefbb5dddb7ddb777addd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1016 : {n : Nat // e1016 = n} := by
  have h : e1016 = e1016 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1017 := tape.bill axis 1008296 152434 (P m1016.1) 337 714080 0xaeeeebdd3aef557bbabbbd5dddbbb776ddedb7ddeaed6b7b76ed77bb6f7776eefb75eeefbbb7bad6f6eef5ddb6dbdd5bbbdeebbdbf6f5eddded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1017 : {n : Nat // e1017 = n} := by
  have h : e1017 = e1017 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1018 := tape.bill axis 1008296 714080 (P m1017.1) 320 1000703 0x376fbdd7bdf7bdbbddef6ed77ba6df7bdd75ddeef6eebeedeeeb7ef77bbddedb776ab6aaad55b556aad6aadaad55aaaaaab55b55b55aa9f6fdd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1018 : {n : Nat // e1018 = n} := by
  have h : e1018 = e1018 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f235 := Tape.Logged.note
  (Tape.paid_next m1010.2 (by decide +kernel)
  (Tape.paid_next m1011.2 (by decide +kernel)
  (Tape.paid_next m1012.2 (by decide +kernel)
  (Tape.paid_next m1013.2 (by decide +kernel)
  (Tape.paid_next m1014.2 (by decide +kernel)
  (Tape.paid_next m1015.2 (by decide +kernel)
  (Tape.paid_next m1016.2 (by decide +kernel)
  (Tape.paid_next m1017.2 (by decide +kernel)
  (Tape.paid_stop m1018.2 (by decide +kernel))))))))))

def e1019 := tape.bill axis 1008296 1000703 (sectionQ pool 5275 8) 294 317363 0xfffffffff55556dad556dad6b56ab556aab6aadad6b5bb6dd77bbdeef76dd6bdbdbbdeee69ed4b6f6f7bb776eebb56f7bdddd6ddddb75b5bddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1019 : {n : Nat // e1019 = n} := by
  have h : e1019 = e1019 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1020 := tape.bill axis 1008296 317363 (P m1019.1) 339 141895 0x7bdbf77777b5b7b76f675ddbbb5aeddbdef576db6f6d76eddef7bddeeeddaad6f7777b7eeddded6bb6b7bdf7ddddbdbb6b5aef7bbef6f76eef6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1020 : {n : Nat // e1020 = n} := by
  have h : e1020 = e1020 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1021 := tape.bill axis 1008296 141895 (P m1020.1) 314 386223 0xbaf5eddef5ddeef7d5af75aeb69d6dbadad5da9b6d6ddab5bb5bbab76b6eeb5eed5b77b55b77bb6eadb76eef776dd5aad56db56b5576ddb776e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1021 : {n : Nat // e1021 = n} := by
  have h : e1021 = e1021 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1022 := tape.bill axis 1008296 386223 (P m1021.1) 349 96735 0x77b5adbb6f7776daed9dedab76b7f7dfbaf77adaefdef7df76bb777bb77baddeefbdedf6adedeeef6eddbbbf77daf6f76eef77eeeebdbeef5ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1022 : {n : Nat // e1022 = n} := by
  have h : e1022 = e1022 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1023 := tape.bill axis 1008296 96735 (P m1022.1) 342 134562 0xb5fbef77baeebdfbeefded5deb3bf7bb7bbbbbb777deedef7bdb5d7bd7eecdbdbb6eebb7bddf76f56eeedeeddeeef6dabdebbaeed6eedb6dbaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1023 : {n : Nat // e1023 = n} := by
  have h : e1023 = e1023 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1024 := tape.bill axis 1008296 134562 (P m1023.1) 339 844715 0xbabdd3df77776eedddd6eddeeedb57badf7b6def7775dbff6eddbbdeefbf7b7daeed7bb5efbde7ddf7bdeef7dbef7df5bedb5bb5aeeb56ab5b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1024 : {n : Nat // e1024 = n} := by
  have h : e1024 = e1024 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1025 := tape.bill axis 1008296 844715 (P m1024.1) 34 456934 0x6b69b6eddabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1025 : {n : Nat // e1025 = n} := by
  have h : e1025 = e1025 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f236 := Tape.Logged.note
  (Tape.paid_next m1019.2 (by decide +kernel)
  (Tape.paid_next m1020.2 (by decide +kernel)
  (Tape.paid_next m1021.2 (by decide +kernel)
  (Tape.paid_next m1022.2 (by decide +kernel)
  (Tape.paid_next m1023.2 (by decide +kernel)
  (Tape.paid_next m1024.2 (by decide +kernel)
  (Tape.paid_stop m1025.2 (by decide +kernel))))))))

def e1026 := tape.bill axis 1008296 456934 (sectionQ pool 5283 7) 262 929717 0x6b756dadb5ba5bded6addbb6db7ab5adb6f6aaaaefffeaaad56b55aaed3ad5555556daad6dd6adb7576dab56aaab555aab6d5adbaab5ffffffa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1026 : {n : Nat // e1026 = n} := by
  have h : e1026 = e1026 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1027 := tape.bill axis 1008296 929717 (P m1026.1) 24 995246 0x155555dded true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1027 : {n : Nat // e1027 = n} := by
  have h : e1027 = e1027 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f237 := Tape.Logged.note
  (Tape.paid_next m1026.2 (by decide +kernel)
  (Tape.paid_stop m1027.2 (by decide +kernel)))

def e1028 := tape.bill axis 1008296 995246 (sectionQ pool 5290 9) 260 379488 0x7fffffff556add6f9fffffffed556ed6fd6ead6ad555ad55ab6aad6a9d6b6dbb6eddbb76b5aab5ada96d376eddbb5ad5ad55ad6db6ded6eeedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1028 : {n : Nat // e1028 = n} := by
  have h : e1028 = e1028 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1029 := tape.bill axis 1008296 379488 (P m1028.1) 294 987103 0xbb5ad55d55ad6db6ddbb76f6d77bb9f77bbdedbededddeefbdef7befbb56dbbbb5db6dbdb6eeef6def6ebb5b6b6edbdfbffffaaaaa9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1029 : {n : Nat // e1029 = n} := by
  have h : e1029 = e1029 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f238 := Tape.Logged.note
  (Tape.paid_next m1028.2 (by decide +kernel)
  (Tape.paid_stop m1029.2 (by decide +kernel)))

def e1030 := tape.bill axis 1008296 987103 (sectionQ pool 5299 6) 120 992073 0x7fffffd5556d5ddffffff555556bf7f7f7fffeab55ffffffd55577baafbffffffad6ab7aabfd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1030 : {n : Nat // e1030 = n} := by
  have h : e1030 = e1030 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f239 := Tape.Logged.note
  (Tape.paid_stop m1030.2 (by decide +kernel))

def e1031 := tape.bill axis 1008296 992073 (sectionQ pool 5305 7) 294 356231 0xfffffffd556dad77def6d9ad35adab6dd777bbbdef7bbb75b7b5f5bbb56d75daaddab6bb5b76ab5b656b555eda92edad56a9536eedb6adadb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1031 : {n : Nat // e1031 = n} := by
  have h : e1031 = e1031 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1032 := tape.bill axis 1008296 356231 (P m1031.1) 110 10297 0x1edeeedd7576dbb7d57baed7badefbddd77775 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1032 : {n : Nat // e1032 = n} := by
  have h : e1032 = e1032 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f240 := Tape.Logged.note
  (Tape.paid_next m1031.2 (by decide +kernel)
  (Tape.paid_stop m1032.2 (by decide +kernel)))

def e1033 := tape.bill axis 1008296 10297 (sectionQ pool 5312 1) 261 712431 0x6b5556b5ad5555b6b55555ad55555ad6b5556b5ad55556b5ad6aad6b5ad555adb6b5aaab5ad6aaaab5ad6aaad6b5aaaaad6b5ad555adb555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1033 : {n : Nat // e1033 = n} := by
  have h : e1033 = e1033 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1034 := tape.bill axis 1008296 712431 (P m1033.1) 278 393167 0xad6b55555ad6b55556b6dad6aaad6db6d6aaad6b6dad6aaad6dad5aaab5adb6b5aab5adb6dad555ad6db5ad55ad6db6d6aaad7ab76eddb6d6ba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1034 : {n : Nat // e1034 = n} := by
  have h : e1034 = e1034 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1035 := tape.bill axis 1008296 393167 (P m1034.1) 302 378576 0x555adb6db4db54eddbb5aab5a96db6db6eddbb76db76b5556b5b6ddbb776addbb5ad55556b5b6ddbb6eddbb76b6dad555adb6dbdbdbdd5dbb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1035 : {n : Nat // e1035 = n} := by
  have h : e1035 = e1035 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1036 := tape.bill axis 1008296 378576 (P m1035.1) 303 609466 0xb5b5d555adb4dbdbdabb76ed5b6dbad555adb6b76eddd3b76adbb5ad55556b5b6d37b7bbddddbb76edd6afdb5569b6aadb6baad6baeb5ad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1036 : {n : Nat // e1036 = n} := by
  have h : e1036 = e1036 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1037 := tape.bill axis 1008296 609466 (P m1036.1) 291 834425 0xda5aadb76aadb6eb5ad6b5d6b76daad6dbad56db75d6b5b6aab6ddbad6b5b6ab5b6edad6b4db5ad6dbb6b5ad6daeab6ddbad56b76db56db6d65 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1037 : {n : Nat // e1037 = n} := by
  have h : e1037 = e1037 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1038 := tape.bill axis 1008296 834425 (P m1037.1) 320 257985 0x6b536edad6b5b6f7dddddbb6edb5ad6b76edd5ddbb55776b5ad6b76eeeaecddaa6dad6b5b6edef7bdbdbcb6db5ad6b69b6f6f67bbd9d9dddbaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1038 : {n : Nat // e1038 = n} := by
  have h : e1038 = e1038 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1039 := tape.bill axis 1008296 257985 (P m1038.1) 325 975240 0xb5addbb77bbddededb6db6db5ad6b76eeeeeedd3bb6eb2d56db5bb7b7abbb77775f7777776b5ad6b76ef7756f6addbb5d75addb3bbbbbb7b76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1039 : {n : Nat // e1039 = n} := by
  have h : e1039 = e1039 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1040 := tape.bill axis 1008296 975240 (P m1039.1) 323 677672 0xdd55ad77bbbbddeef77776ed5ad6b5bb77bbdddba3bb76bad4b76edef7bbbb769b6d6a5addbb77bbddeef7767776ed6b5ad7f5b5b6db6aaadb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1040 : {n : Nat // e1040 = n} := by
  have h : e1040 = e1040 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1041 := tape.bill axis 1008296 677672 (P m1040.1) 297 191053 0x6aaab6db556db555b6abb6d55b6abb6ab6d56daadaadaadb576abb6ad56d5bb576d6d56d5b6bb56dadaedbbddf6d7bbbb5ad7777bbdd376f6cd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1041 : {n : Nat // e1041 = n} := by
  have h : e1041 = e1041 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1042 := tape.bill axis 1008296 191053 (P m1041.1) 327 393235 0xad6edddf6f6ddd6b5dbdbbdeddb6db5adbdd9eebb7b6edeab5bdbb5dbdbbdbb5d6ddbbddf6fbbbdddbbadbb76f7bdf55b6b6dada6b6eaddeadd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1042 : {n : Nat // e1042 = n} := by
  have h : e1042 = e1042 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1043 := tape.bill axis 1008296 393235 (P m1042.1) 316 642854 0xab695db6eed6dabb56d5db6dabb4ddb6eaed6edb696d77576bbadb5db6db6db4db6ebeeef5dbbbadbdeded6df777bb5edeeedacdeed6bb64eb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1043 : {n : Nat // e1043 = n} := by
  have h : e1043 = e1043 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1044 := tape.bill axis 1008296 642854 (P m1043.1) 328 187062 0xeeedadbddb6d6bdddeedaf6ea9badb3b76bb76eeddd76f77776dbdedd6d76f6ebb7b4bb7776eb6f7bbdabbbd9db5dbbb6d76eedb56dedad7bbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1044 : {n : Nat // e1044 = n} := by
  have h : e1044 = e1044 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1045 := tape.bill axis 1008296 187062 (P m1044.1) 326 349319 0x52d7b7775aeeeeddd7bb5db75b777ab6ad3576bdd7bb7bb7776db4baeef6f76dabaef5deedb3ad5b6dd5ceddbabdb76d5dddaeb76d5dbb5d7ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1045 : {n : Nat // e1045 = n} := by
  have h : e1045 = e1045 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1046 := tape.bill axis 1008296 349319 (P m1045.1) 329 732709 0xab55bdad6ddeedd56ddddbb6aadb6dbbbbbbb6eeeeeadddeedb76dad55b756ef6daaef557b4f757ddeeedd6def6f75b5df66eedd76f77bdbbb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1046 : {n : Nat // e1046 = n} := by
  have h : e1046 = e1046 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1047 := tape.bill axis 1008296 732709 (P m1046.1) 318 250829 0xeeefbbbabb6bedddf7b6db7bdeeddeeb6bdf776d7edb6db6b556b6d5ab6ab6b5aab6d6ab5ad56db6b6b6d6dadbbaeaabadbbdedb56dbb6f7777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1047 : {n : Nat // e1047 = n} := by
  have h : e1047 = e1047 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1048 := tape.bill axis 1008296 250829 (P m1047.1) 342 877049 0xb6dbbbb775bb6b6ddddbbbb7b7bbb5b5bb6eef7a576ef6ff7b7bdb7bbafbbeef75bafbbaf696ee3dbdedd7777777bbaf6fb77ddeb7bdedef76d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1048 : {n : Nat // e1048 = n} := by
  have h : e1048 = e1048 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1049 := tape.bill axis 1008296 877049 (P m1048.1) 357 69611 0x77bef6f7dbddbdddb5edd7af79e7bdbbb3a6eef7675eddeed7b6b6f7bbef9ef6eeef6eedddeedadbddefdf7bddddddddf5dbdbdefdfb7bdddef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1049 : {n : Nat // e1049 = n} := by
  have h : e1049 = e1049 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1050 := tape.bill axis 1008296 69611 (P m1049.1) 334 80463 0x2d75bbddfbefbefbdeefbdb7ddb75dcf7775df7bddb7bdef777767bddf7ddeedf7debdddabdbeeedddaf7deeef69df77beeef6f55af9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1050 : {n : Nat // e1050 = n} := by
  have h : e1050 = e1050 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f241 := Tape.Logged.note
  (Tape.paid_next m1033.2 (by decide +kernel)
  (Tape.paid_next m1034.2 (by decide +kernel)
  (Tape.paid_next m1035.2 (by decide +kernel)
  (Tape.paid_next m1036.2 (by decide +kernel)
  (Tape.paid_next m1037.2 (by decide +kernel)
  (Tape.paid_next m1038.2 (by decide +kernel)
  (Tape.paid_next m1039.2 (by decide +kernel)
  (Tape.paid_next m1040.2 (by decide +kernel)
  (Tape.paid_next m1041.2 (by decide +kernel)
  (Tape.paid_next m1042.2 (by decide +kernel)
  (Tape.paid_next m1043.2 (by decide +kernel)
  (Tape.paid_next m1044.2 (by decide +kernel)
  (Tape.paid_next m1045.2 (by decide +kernel)
  (Tape.paid_next m1046.2 (by decide +kernel)
  (Tape.paid_next m1047.2 (by decide +kernel)
  (Tape.paid_next m1048.2 (by decide +kernel)
  (Tape.paid_next m1049.2 (by decide +kernel)
  (Tape.paid_stop m1050.2 (by decide +kernel)))))))))))))))))))

def e1051 := tape.bill axis 1008296 80463 (sectionQ pool 5313 11) 327 239621 0xf776aaad55edbd2adbbbb555a9b77776db76aaaaaaaaaad6edb76eddb6b57fbbddf6deedef775ad6bbdddef7bf7dbbbbef7bb776b5bdbdeefdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1051 : {n : Nat // e1051 = n} := by
  have h : e1051 = e1051 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1052 := tape.bill axis 1008296 239621 (P m1051.1) 351 87378 0xc7bededbbddddddddbf4aaadf5ddd577bdef7ddef7bbbdb77bdf75b7bb6b56d7ad6ddb76fbddeeedbafdeeefbbbbeefb7ddef5bdf77f5ed7dee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1052 : {n : Nat // e1052 = n} := by
  have h : e1052 = e1052 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1053 := tape.bill axis 1008296 87378 (P m1052.1) 333 1008124 0x1efdbdef7bed77ddf5f7bf7def77bbbedeebbddf39ddaef6f7ddef76ededdf7aeef7dddeb7eeb7bedeef6eefbdd7aef6f7dddeef6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1053 : {n : Nat // e1053 = n} := by
  have h : e1053 = e1053 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f242 := Tape.Logged.note
  (Tape.paid_next m1051.2 (by decide +kernel)
  (Tape.paid_next m1052.2 (by decide +kernel)
  (Tape.paid_stop m1053.2 (by decide +kernel))))

def e1054 := tape.bill axis 1008296 1008124 (sectionQ pool 5324 1) 275 257607 0x7ffffffffd5aad55adaad6aaaadadaab56db6dadaab6b6adb5adddb56dad2db76ddaadb5b6eaab36edeb7756b7bdb76ef76bbb5b76dad76eedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1054 : {n : Nat // e1054 = n} := by
  have h : e1054 = e1054 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1055 := tape.bill axis 1008296 257607 (P m1054.1) 51 3572 0xad5db6adedd5add56bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1055 : {n : Nat // e1055 = n} := by
  have h : e1055 = e1055 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f243 := Tape.Logged.note
  (Tape.paid_next m1054.2 (by decide +kernel)
  (Tape.paid_stop m1055.2 (by decide +kernel)))

def e1056 := tape.bill axis 1008296 3572 (sectionQ pool 5325 4) 328 304158 0xb777bb6eb5d7bbdddadbb7bab76d6b7bbbbad4bb76f6bad76ed9dbaed6eef77776d6bbddddb5ad74eef6aab5aaf5bbdedd6b6efbdbddbad76ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1056 : {n : Nat // e1056 = n} := by
  have h : e1056 = e1056 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1057 := tape.bill axis 1008296 304158 (P m1056.1) 327 204653 0xededbad6bb3bbb6ea5aef7776db6b5bbbdeedbadb6ededeead6b5dbdddbded56b5ddeeeedbad76edd9addddbbad77bdf76edad5bb7b747bdddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1057 : {n : Nat // e1057 = n} := by
  have h : e1057 = e1057 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1058 := tape.bill axis 1008296 204653 (P m1057.1) 332 538166 0xad6bb5df776daeb5dbbddddb775d6dedd3ddedded5b5bdbbbd3dbddbbb5aeeef6f6eedb6b5bdaddf77bbdbb6ad773b1b6def776adaddbddeef6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1058 : {n : Nat // e1058 = n} := by
  have h : e1058 = e1058 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1059 := tape.bill axis 1008296 538166 (P m1058.1) 332 283609 0x9ed5aedb76f7777b76dbad6ddbbdafbbbdd9b6d6b777576f6f7b775aebaf7bdeee96e9dbb6b5bdbbbb736eddd6b5dbdeeb7bdbddddb6bb76ede false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1059 : {n : Nat // e1059 = n} := by
  have h : e1059 = e1059 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1060 := tape.bill axis 1008296 283609 (P m1059.1) 57 19717 0xd77bbbbbdbdbbb5bedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1060 : {n : Nat // e1060 = n} := by
  have h : e1060 = e1060 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f244 := Tape.Logged.note
  (Tape.paid_next m1056.2 (by decide +kernel)
  (Tape.paid_next m1057.2 (by decide +kernel)
  (Tape.paid_next m1058.2 (by decide +kernel)
  (Tape.paid_next m1059.2 (by decide +kernel)
  (Tape.paid_stop m1060.2 (by decide +kernel))))))

def e1061 := tape.bill axis 1008296 19717 (sectionQ pool 5329 1) 291 70830 0xcefdf755555555555555555555555555555555555555db6fefdfbbbfdefbeefefefaaaaaaaaa2aaaaaaaaaaaaaaaaad6db5ad555f7f7bf79bfd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1061 : {n : Nat // e1061 = n} := by
  have h : e1061 = e1061 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1062 := tape.bill axis 1008296 70830 (P m1061.1) 274 919809 0x7c00007bfdfd5555555555555555555555555555555553f7ddfbefbf7f7f77efaaaaaaaaaaaaaaaaaaab5adb6db6d6b6b5abd77eaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1062 : {n : Nat // e1062 = n} := by
  have h : e1062 = e1062 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1063 := tape.bill axis 1008296 919809 (P m1062.1) 259 1002203 0x55555556b5ad555555555b7df3fbeefd5555555555555556daaaaaaaaaaaaaf7d5555555555555555555555aaaaaaabbfaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1063 : {n : Nat // e1063 = n} := by
  have h : e1063 = e1063 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1064 := tape.bill axis 1008296 1002203 (P m1063.1) 262 15456 0xaaaaaaaaaaabeaaaaaaaaaaaaaaaaaaaad6db6d6aaaaff7df5aaaaaaaaaaaaaaaaaaab5adb6db6d6b7dfaaaaaab5b6aaaaaaaaaaaaaaaaaaab7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1064 : {n : Nat // e1064 = n} := by
  have h : e1064 = e1064 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1065 := tape.bill axis 1008296 15456 (P m1064.1) 257 787831 0x5fd5555555555555556d5555555555577d556dad555555555555555556b5ad55f7f555555555555555ad6b5555555555fbeaaaaaaaaaaaaaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1065 : {n : Nat // e1065 = n} := by
  have h : e1065 = e1065 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1066 := tape.bill axis 1008296 787831 (P m1065.1) 273 949948 0x56b6db6db5ad55abd7f6b6dadb6b5ab5555555555555556b56eaaaaaad55adad6db5b6db6db6db5b5ad5aff755555555aaaaaaaaaaaaaaaadaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1066 : {n : Nat // e1066 = n} := by
  have h : e1066 = e1066 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1067 := tape.bill axis 1008296 949948 (P m1066.1) 263 824577 0xab5555555555ad6db6db6b556aaaaaaabbd55555556b555555555555555b6b5eaad6db6d6b56aaaaaaaaaaaaab5adaefd555555555adad6b556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1067 : {n : Nat // e1067 = n} := by
  have h : e1067 = e1067 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1068 := tape.bill axis 1008296 824577 (P m1067.1) 257 973132 0x5555555555eaaaaaaaaaaaab5aaaaaaaaaaaabefd55adb5aaaaaaaaaaaaaaab5b6b5abdfd5555555556daaaaaaaaaaaaaab77eaaaab6aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1068 : {n : Nat // e1068 = n} := by
  have h : e1068 = e1068 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1069 := tape.bill axis 1008296 973132 (P m1068.1) 257 864252 0xaaaaaaaaaaaaafbaaaaaaaaaaaaaaaaaaaaaaaaaaeaadb6aaaaaaaaaaaadb55555555dad55555555555556b6dadb6dad557efd55555556b6d6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1069 : {n : Nat // e1069 = n} := by
  have h : e1069 = e1069 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1070 := tape.bill axis 1008296 864252 (P m1069.1) 263 818948 0x5555555555556dedeaaaaaaaaaadb555555555555aaf55555555adad6db5ad5ad5555555f7aaaad6db6d6aaaaaaaaaaaaab5adfbd6aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1070 : {n : Nat // e1070 = n} := by
  have h : e1070 = e1070 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1071 := tape.bill axis 1008296 818948 (P m1070.1) 254 755555 0xaad6d6b5aab5555577eaaaaaaaaaaaaaaaaaaaaaaaabaad6b6b6db6db5ad5ad5555555555f800006aaaaaaaedadb6dad55aaaaaaaaad6ad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1071 : {n : Nat // e1071 = n} := by
  have h : e1071 = e1071 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1072 := tape.bill axis 1008296 755555 (P m1071.1) 274 936586 0xadfb6b5ab555555555556b56b6db6b6db7aaad55adb6b5b5ad55aaaaaaaaafd555ad6d6db6db6dad5ad55555555ff7aab6aaaaaaaaaab6aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1072 : {n : Nat // e1072 = n} := by
  have h : e1072 = e1072 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1073 := tape.bill axis 1008296 936586 (P m1072.1) 271 802397 0xaaaaeb6b5b6d6b56aaaaaaaaab556b6dbaf6db6d6aaaaaaaaaaad6b6db6b557efaaaaaaad6b5aaaaaaaaaad6b566b6db6b5555555555ad6d6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1073 : {n : Nat // e1073 = n} := by
  have h : e1073 = e1073 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1074 := tape.bill axis 1008296 802397 (P m1073.1) 274 671724 0x5557b6b6db6db6db6b5b5aab555555555f7db6b555555555556b5b6db5aaab7efd55555555ad555555555ad6aba2aaaaaab5b5adb6db6d6b56a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1074 : {n : Nat // e1074 = n} := by
  have h : e1074 = e1074 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1075 := tape.bill axis 1008296 671724 (P m1074.1) 276 410298 0xaaef555556b5ad6aaaaaaaab5adb6bead5ad6d6b6db6db6dad6ad6aaaaadfaaaad6b5aaaaaaaaadb6d5555fb6d6aad555555556b5b5adb6db6f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1075 : {n : Nat // e1075 = n} := by
  have h : e1075 = e1075 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1076 := tape.bill axis 1008296 410298 (P m1075.1) 269 729367 0xefaadaaaaaaaaadaaaaaaaaab5eb5aaaaaaab5adad6b56aaaaab6faadaaaaaaaab6daaaaaaaab5f5ad6db5ad5555555adb6b5aaaafb5ab5aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1076 : {n : Nat // e1076 = n} := by
  have h : e1076 = e1076 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1077 := tape.bill axis 1008296 729367 (P m1076.1) 171 13936 0x155555ad6db5ad5ad7df55555555555555ad6aaaaabad5555555ad5adb6dadb6b556abefd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1077 : {n : Nat // e1077 = n} := by
  have h : e1077 = e1077 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f245 := Tape.Logged.note
  (Tape.paid_next m1061.2 (by decide +kernel)
  (Tape.paid_next m1062.2 (by decide +kernel)
  (Tape.paid_next m1063.2 (by decide +kernel)
  (Tape.paid_next m1064.2 (by decide +kernel)
  (Tape.paid_next m1065.2 (by decide +kernel)
  (Tape.paid_next m1066.2 (by decide +kernel)
  (Tape.paid_next m1067.2 (by decide +kernel)
  (Tape.paid_next m1068.2 (by decide +kernel)
  (Tape.paid_next m1069.2 (by decide +kernel)
  (Tape.paid_next m1070.2 (by decide +kernel)
  (Tape.paid_next m1071.2 (by decide +kernel)
  (Tape.paid_next m1072.2 (by decide +kernel)
  (Tape.paid_next m1073.2 (by decide +kernel)
  (Tape.paid_next m1074.2 (by decide +kernel)
  (Tape.paid_next m1075.2 (by decide +kernel)
  (Tape.paid_next m1076.2 (by decide +kernel)
  (Tape.paid_stop m1077.2 (by decide +kernel))))))))))))))))))

def e1078 := tape.bill axis 1008296 13936 (sectionQ pool 5330 37) 332 36183 0xfeaabefaedeed76d757b7dabb76ebb7bbadaf775d776eeaeef7575eeeddbb76eb6f76b6b5fdef55556fefb7eefbedeff7befdd557ddebf7eddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1078 : {n : Nat // e1078 = n} := by
  have h : e1078 = e1078 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1079 := tape.bill axis 1008296 36183 (P m1078.1) 328 7925 0x2efbdf77676ddbafdfbdeefdf7eef7dedefbeefdf7bdef37f7bfffffffffffff7b37baf5af7befbdfeeeedfdfdfbef7755bbb7bde7bbbefd777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1079 : {n : Nat // e1079 = n} := by
  have h : e1079 = e1079 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1080 := tape.bill axis 1008296 7925 (P m1079.1) 303 44926 0xb6d5fbefb5bde9dbdbdefd1bdedfb757bbdd67577dddbdefdefbbed77ab5d6d9557d5ab5adb6db6d5fb9aed777bef6fb73db557d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1080 : {n : Nat // e1080 = n} := by
  have h : e1080 = e1080 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f246 := Tape.Logged.note
  (Tape.paid_next m1078.2 (by decide +kernel)
  (Tape.paid_next m1079.2 (by decide +kernel)
  (Tape.paid_stop m1080.2 (by decide +kernel))))

def e1081 := tape.bill axis 1008296 44926 (sectionQ pool 5367 13) 356 91914 0xf7bdedb6f77bdbdeeebb7ddedef77da76eef77bdef4d7bbdeeecb77b7af7deeeeeedaedf7eedf756bbbb3befbbdef77baf776f56cefbdefbef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1081 : {n : Nat // e1081 = n} := by
  have h : e1081 = e1081 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1082 := tape.bill axis 1008296 91914 (P m1081.1) 360 70950 0x5ddedbbb57aeefbeb7acf7bef7bb6d777beadfb3efbbbba6ddeaf6dedbdbdf7defdfdebedfbef6fbeedfdfdeefdf7f7adbb7b6badbb76d6f7bb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1082 : {n : Nat // e1082 = n} := by
  have h : e1082 = e1082 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1083 := tape.bill axis 1008296 70950 (P m1082.1) 360 119688 0xbefdefbcfbbdddef7b7be6f7bf7dfdf7dfb7bef77def777f775f7ddf7dee7f7b9fdb6eddb6efb33f59ef77df767bbdef777dedeb7ef77eeeed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1083 : {n : Nat // e1083 = n} := by
  have h : e1083 = e1083 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1084 := tape.bill axis 1008296 119688 (P m1083.1) 114 12013 0xfddeeedfbfbb7bbddef6f6dddddeeb775aaf75 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1084 : {n : Nat // e1084 = n} := by
  have h : e1084 = e1084 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f247 := Tape.Logged.note
  (Tape.paid_next m1081.2 (by decide +kernel)
  (Tape.paid_next m1082.2 (by decide +kernel)
  (Tape.paid_next m1083.2 (by decide +kernel)
  (Tape.paid_stop m1084.2 (by decide +kernel)))))

def e1085 := tape.bill axis 1008296 12013 (sectionQ pool 5380 1) 261 643965 0xb5aaaaaaab5b6d6b556aaaab5ab5ad6d6b55555556b6db6b556aaaafeaaab5555555b5555555aaaaaaadad5555556aaaaaab6aaaaab7b6b556a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1085 : {n : Nat // e1085 = n} := by
  have h : e1085 = e1085 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1086 := tape.bill axis 1008296 643965 (P m1085.1) 248 21080 0x5555ad5adb6db6db5aab55555aab5b6cb6dad6aad5555555afad6b5b5ad55556b6b5ad6aaaaaad6b6db6b55555556b5b6d6b55557e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1086 : {n : Nat // e1086 = n} := by
  have h : e1086 = e1086 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1087 := tape.bill axis 1008296 21080 (P m1086.1) 221 608019 0x7fffffffffffffffffffffff55556b5ad55aaaaad6b6dad6aaaab5adad6b55555ad6d6b5ab5af555ad4d6db6db6dad5555555ad6db6db6b5b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1087 : {n : Nat // e1087 = n} := by
  have h : e1087 = e1087 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1088 := tape.bill axis 1008296 608019 (P m1087.1) 224 918270 0x555556b6b5b6db6daddffffffffffffffffffffff5ad55556b6db6db2d6aaaaaaad6b6db6db5ad55556ad6b6db6db5feaab6aaaadaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1088 : {n : Nat // e1088 = n} := by
  have h : e1088 = e1088 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1089 := tape.bill axis 1008296 918270 (P m1088.1) 267 971902 0xaaaaab6aaaaaaaaab6aaaaad57d6b55555ad6d6b6db6db5aabaaaaad6b4dad96db6d6aaea2aaa5feaaab5ad6b55555ad6b55555ad6b556aaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1089 : {n : Nat // e1089 = n} := by
  have h : e1089 = e1089 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1090 := tape.bill axis 1008296 971902 (P m1089.1) 273 569373 0x6db6b5aab5adb6ab5adb6dad555556b6b5b6d6b55555ad4db5b6d6b55555ad6daad6aaaad6aaaaad6d55556b6aaaab6daaaaadaaaaaabd16b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1090 : {n : Nat // e1090 = n} := by
  have h : e1090 = e1090 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1091 := tape.bill axis 1008296 569373 (P m1090.1) 232 648570 0x5b6dad6aad552d6d6b6db6db5aaaaaad6d35b6cb6dad6bbfffffffffffffffffffb76b55555ad6b5aaaaad6b5aaaaad6b5ad55556b5ad555b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1091 : {n : Nat // e1091 = n} := by
  have h : e1091 = e1091 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1092 := tape.bill axis 1008296 648570 (P m1091.1) 274 831049 0xad555adb6dad6aaaab5adb6b5aab5adb6dad555556b5daaaaad6db4ddbb6b6b4aaaaad6b6db6db5ad55556b6b5b7d56ad55adaaab5aaad6aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1092 : {n : Nat // e1092 = n} := by
  have h : e1092 = e1092 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1093 := tape.bill axis 1008296 831049 (P m1092.1) 277 913858 0xb5555ad555b5aab5b55bab5b6db5ad55ad6b5556b5b6d6b556b5b6b55555ad6b5b6db6dad555ad6db5ad55556b5b6d6b56b556b5b6d6b57d556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1093 : {n : Nat // e1093 = n} := by
  have h : e1093 = e1093 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1094 := tape.bill axis 1008296 913858 (P m1093.1) 266 708965 0xdaaaab6db5556b6d6aaad6b5aab5ad6b556b5adfaad5aaad5555556d5555556aab5555b5556d555dad55ad6b5ad6b5aaab5ad6aadb6aaad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1094 : {n : Nat // e1094 = n} := by
  have h : e1094 = e1094 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1095 := tape.bill axis 1008296 708965 (P m1094.1) 283 560443 0x55ad6b76aaad6b5aab5ad6b556b5ad6aadb6d6aaad6b5aab775aaab5b6db6dad6aaad6db6ddbb75d555a9b6db6edd6aeda6b5aab5ada6dad555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1095 : {n : Nat // e1095 = n} := by
  have h : e1095 = e1095 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1096 := tape.bill axis 1008296 560443 (P m1095.1) 274 904295 0xadb6dbb6d5aaa92d6dbaeb557ead6aab5ad556aaab5555adaab5b5556aaab55fd5ad6b555b6aaad6b5aaab5ad6ab536d6ab5ad6b7caaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1096 : {n : Nat // e1096 = n} := by
  have h : e1096 = e1096 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1097 := tape.bill axis 1008296 904295 (P m1096.1) 253 985202 0x55556aad55aaaaaaaad56d555bdad556b5aad6aab5aaad6aaab5aaad6aab5aaeaaab556aaaaaaaaaaad56d56d56aad56d570aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1097 : {n : Nat // e1097 = n} := by
  have h : e1097 = e1097 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1098 := tape.bill axis 1008296 985202 (P m1097.1) 299 589172 0xaaaaaaaaaaaaaaaf6b6db6ed5b76eddbb5adad555ad36dbb76eeddbb76b5576bfb6db76eddbb6eddad555adb6b6db6eddbb76b555555adad55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1098 : {n : Nat // e1098 = n} := by
  have h : e1098 = e1098 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1099 := tape.bill axis 1008296 589172 (P m1098.1) 306 472313 0x6b6ddbaeaab4db6db5ad55b6dbb6d555a9a7edddeeddb6dbb76b5aab556b5b5adb6eddbadbdd6eeedddeebb76ebaeaaad6db6db6d555adb6edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1099 : {n : Nat // e1099 = n} := by
  have h : e1099 = e1099 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1100 := tape.bill axis 1008296 472313 (P m1099.1) 292 541529 0x5d75d55ad6db5b55ad6ab5ad6b5ad6b5ad6b5ad6b5ad6b5ad6beb4db4eddbb76b5aab5adb4eddbb76ed6aaad6d36ddf5ad6aaadb4d6aab6dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1100 : {n : Nat // e1100 = n} := by
  have h : e1100 = e1100 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1101 := tape.bill axis 1008296 541529 (P m1100.1) 293 448124 0x555b6db5aaab6d6b75ad6b5ad6b5b6b55ad6ab5b6b55b6daab5b6fbbbdbb6ed6b5556b6db6eddbb56db6d6aaa96db6ddad6db6db6b5ad6db6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1101 : {n : Nat // e1101 = n} := by
  have h : e1101 = e1101 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1102 := tape.bill axis 1008296 448124 (P m1101.1) 293 544626 0x5dbaeaaad6db6eddbb5ad6ed55ad6b5aab5ad6b556b5ad6aab6b5ad6bf6dbb74ed5ad6aaad6db6dd3b76ed6b556b5b6db7dad56b6d6aad6dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1102 : {n : Nat // e1102 = n} := by
  have h : e1102 = e1102 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1103 := tape.bill axis 1008296 544626 (P m1102.1) 296 777303 0xb5b6daab5b6b5ad6db5ddbdbb7b5ad55ad6db76eddbbbbaeaab6b5bb76edd5d56db6aaadb5aeb5ad6ab5bb6aab4db55aef5aaaadad55b5aab6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1103 : {n : Nat // e1103 = n} := by
  have h : e1103 = e1103 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1104 := tape.bill axis 1008296 777303 (P m1103.1) 292 393264 0xad5aaa5b556aadf56b5b4ddaa56ed6b55adb6f4eddbb76b5556b6eab5ad555ad6b6ab5aad6d56b55b5aadddad6b5addbb76ed6aaad6b56eddbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1104 : {n : Nat // e1104 = n} := by
  have h : e1104 = e1104 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1105 := tape.bill axis 1008296 393264 (P m1104.1) 274 724077 0x56b5adb6df07ffffffff55555557db6dd6b5addb5aad6b6d556db5d6b5add35eea5adb76eddad6b5b6eddbb5aad6b69eddbb5b7d5adab5ab556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1105 : {n : Nat // e1105 = n} := by
  have h : e1105 = e1105 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1106 := tape.bill axis 1008296 724077 (P m1105.1) 44 3527 0x15ab5ab556ad55ab5abd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1106 : {n : Nat // e1106 = n} := by
  have h : e1106 = e1106 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f248 := Tape.Logged.note
  (Tape.paid_next m1085.2 (by decide +kernel)
  (Tape.paid_next m1086.2 (by decide +kernel)
  (Tape.paid_next m1087.2 (by decide +kernel)
  (Tape.paid_next m1088.2 (by decide +kernel)
  (Tape.paid_next m1089.2 (by decide +kernel)
  (Tape.paid_next m1090.2 (by decide +kernel)
  (Tape.paid_next m1091.2 (by decide +kernel)
  (Tape.paid_next m1092.2 (by decide +kernel)
  (Tape.paid_next m1093.2 (by decide +kernel)
  (Tape.paid_next m1094.2 (by decide +kernel)
  (Tape.paid_next m1095.2 (by decide +kernel)
  (Tape.paid_next m1096.2 (by decide +kernel)
  (Tape.paid_next m1097.2 (by decide +kernel)
  (Tape.paid_next m1098.2 (by decide +kernel)
  (Tape.paid_next m1099.2 (by decide +kernel)
  (Tape.paid_next m1100.2 (by decide +kernel)
  (Tape.paid_next m1101.2 (by decide +kernel)
  (Tape.paid_next m1102.2 (by decide +kernel)
  (Tape.paid_next m1103.2 (by decide +kernel)
  (Tape.paid_next m1104.2 (by decide +kernel)
  (Tape.paid_next m1105.2 (by decide +kernel)
  (Tape.paid_stop m1106.2 (by decide +kernel)))))))))))))))))))))))

def e1107 := tape.bill axis 1008296 3527 (sectionQ pool 5381 14) 343 941337 0x73addf7bdf7bf7df7efdfbdbedf7bf7dfbefdefbf7bef7f7dfdfbfbddeefeeff7ef5fdefdefdf7efdef5555555555555555555556b5b6aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1107 : {n : Nat // e1107 = n} := by
  have h : e1107 = e1107 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1108 := tape.bill axis 1008296 941337 (P m1107.1) 286 347347 0xaaaabdfbf7f77f7d7eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabef3f7f7bef7bf001fb7faaaaaaaaadb5555555555555555555556fbcfdfdef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1108 : {n : Nat // e1108 = n} := by
  have h : e1108 = e1108 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1109 := tape.bill axis 1008296 347347 (P m1108.1) 261 901545 0xefdf5555555555556b5aaaaaaaaaaaaaaaabbf7ed6b55555555555555555556b5b6d6aaabdb5555ad5555555555555555555ad5555f7aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1109 : {n : Nat // e1109 = n} := by
  have h : e1109 = e1109 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1110 := tape.bill axis 1008296 901545 (P m1109.1) 252 927219 0x55555556db6d6aaaaaaaaaaaafbf5555556aaaaaaaaaaaaaaaaad55555fbd5555aaaaaaaaaaaaaaaaad55555557be55555555555556b5aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1110 : {n : Nat // e1110 = n} := by
  have h : e1110 = e1110 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1111 := tape.bill axis 1008296 927219 (P m1110.1) 261 963946 0xaaaaaaabefd6db5ad5aaaaaaaaaaaaaaaaaad6b6b5afeaaaaadad5555555555555555ad5557d55555555adad6db6d6ad6aaaaaaaaaaf555aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1111 : {n : Nat // e1111 = n} := by
  have h : e1111 = e1111 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1112 := tape.bill axis 1008296 963946 (P m1111.1) 247 853614 0x5555555555555555555555f6faaaaaaab5adb555555555555555557efe000001aaaaaaaaaabf555555adb6b6db6b555555555555555bf5aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1112 : {n : Nat // e1112 = n} := by
  have h : e1112 = e1112 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1113 := tape.bill axis 1008296 853614 (P m1112.1) 263 875832 0xaaaaaaaaad6db6d6b5555555f96b5b6db6dad55aaaaaaaaaaaaaad6d6fbd555ad6b5555555555555556b5ad55df5555556dad6aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1113 : {n : Nat // e1113 = n} := by
  have h : e1113 = e1113 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1114 := tape.bill axis 1008296 875832 (P m1113.1) 263 737277 0x5adb6df7f55556b6d55555555555555b6b5555defeaaaaaaaaaaaaad6b6dad6aaaaaaaeff55555555555b6b555555555555556ad6aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1114 : {n : Nat // e1114 = n} := by
  have h : e1114 = e1114 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1115 := tape.bill axis 1008296 737277 (P m1114.1) 279 917033 0x5555ab5adb6b6dab7db5b6db5b5ad5555555555556b5b5adfbdab5aaaaaaaaaaaaad6b6db6b556abdfd556b6db6b555555555556b56b5ad7efe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1115 : {n : Nat // e1115 = n} := by
  have h : e1115 = e1115 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1116 := tape.bill axis 1008296 917033 (P m1115.1) 263 789398 0x5adb555555555555b6b5555555575ad5aa8aaaaaaaaaaad6b6b6db6db7ed6aaaaaaaaaaad6b6dad6aaaaaab5ad6db5ad5aaaaaaaaaaab5adb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1116 : {n : Nat // e1116 = n} := by
  have h : e1116 = e1116 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1117 := tape.bill axis 1008296 789398 (P m1116.1) 304 354433 0x57efdb6db6eedb6bdaab556aad55adad6ad6aad55ad5ad5aded6b5addb5ad6b74edad6b5b6edad6b5b6edd6bf6db76edb6d6b5ad6eddddddbb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1117 : {n : Nat // e1117 = n} := by
  have h : e1117 = e1117 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1118 := tape.bill axis 1008296 354433 (P m1117.1) 304 425585 0xb5ad4b6d3b76eddbf5adaad6b5b5ad6b56dad6b556daad6b56fdad55ad6db6dededededb6b5aaab5b6edd5bb76bfbaeb55b6eddbad6b6ddbb6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1118 : {n : Nat // e1118 = n} := by
  have h : e1118 = e1118 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1119 := tape.bill axis 1008296 425585 (P m1118.1) 306 329955 0xb5b6edd7555b6edde9edeef76eddad555ad6edddddddbb6d6aaad6dbbdebb57aeadbb5f776aaafbeff5d555ad6db76eddbdbb7775d6aad6b6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1119 : {n : Nat // e1119 = n} := by
  have h : e1119 = e1119 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1120 := tape.bill axis 1008296 329955 (P m1119.1) 204 174263 0x53b76f6edbbad6aaad6db6dedeef75bbbbbbaeaaad436dbdbdbdd6eddab6db6b5ad6d6efd5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1120 : {n : Nat // e1120 = n} := by
  have h : e1120 = e1120 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f249 := Tape.Logged.note
  (Tape.paid_next m1107.2 (by decide +kernel)
  (Tape.paid_next m1108.2 (by decide +kernel)
  (Tape.paid_next m1109.2 (by decide +kernel)
  (Tape.paid_next m1110.2 (by decide +kernel)
  (Tape.paid_next m1111.2 (by decide +kernel)
  (Tape.paid_next m1112.2 (by decide +kernel)
  (Tape.paid_next m1113.2 (by decide +kernel)
  (Tape.paid_next m1114.2 (by decide +kernel)
  (Tape.paid_next m1115.2 (by decide +kernel)
  (Tape.paid_next m1116.2 (by decide +kernel)
  (Tape.paid_next m1117.2 (by decide +kernel)
  (Tape.paid_next m1118.2 (by decide +kernel)
  (Tape.paid_next m1119.2 (by decide +kernel)
  (Tape.paid_stop m1120.2 (by decide +kernel)))))))))))))))

def e1121 := tape.bill axis 1008296 174263 (sectionQ pool 5395 15) 313 475937 0x777bbbbadbb7bd9ddf75db56fdf6b76fbd6ef77bdedef7ab5aaabaab56deadb76d6b5b6baad6edb556db6bad6b76db55adb5d75adb76d556db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1121 : {n : Nat // e1121 = n} := by
  have h : e1121 = e1121 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1122 := tape.bill axis 1008296 475937 (P m1121.1) 296 442942 0xb5adb76d6b5a9db6aadb6d9aeab6ddbad6b5bb6dad6b6da6d55b4ddbaeab6db75d56b6ddbaeb5add3aeb5ad6edd6b5ad6dbad6b5b6edd75ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1122 : {n : Nat // e1122 = n} := by
  have h : e1122 = e1122 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1123 := tape.bill axis 1008296 442942 (P m1122.1) 295 413403 0xb6ebaaa9b6ddbaaadb6ddbaaadb6edbb555addba6b5ad6dbb75d556db6eddad56b76edd6b5adb6ddbaeab6db6edad6b5ad376ebaab5addb6d6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1123 : {n : Nat // e1123 = n} := by
  have h : e1123 = e1123 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1124 := tape.bill axis 1008296 413403 (P m1123.1) 300 389515 0x55b6db6dad6b5bb76edd7556b5bb6dad56b6dbbb76b5aad366eddad6b5adb76eddad75a9b76ed5ad6a5ada76eddad6b5bb76eddad6b5ad36ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1124 : {n : Nat // e1124 = n} := by
  have h : e1124 = e1124 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1125 := tape.bill axis 1008296 389515 (P m1124.1) 305 892087 0xb5aaab6db76d6b5556b76eddbb5d6b5adb7776ed6ab5b6db76eeedd555adeddbb76b5aad6da76edb6b554b6f5b6dbb6ef7abb6beedb7babd5dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1125 : {n : Nat // e1125 = n} := by
  have h : e1125 = e1125 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1126 := tape.bill axis 1008296 892087 (P m1125.1) 329 211744 0x6dbd5b6ededbbaef5b6ab6ddedbbb7b6eedef5bddbdd7ab77aeeeeeddeddb76ddebbeaf6ddb6babb9deeeedbaf56ecedbbadecf4aaddbb5edbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1126 : {n : Nat // e1126 = n} := by
  have h : e1126 = e1126 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1127 := tape.bill axis 1008296 211744 (P m1126.1) 336 1002271 0xb6bdb56d6f776bbbbbbdb76d6edb7deedbdeeeddadb7bdbaedb6edb6dbbb77b65ceed777abb6ddbbbb6ef6ebdedb6b7db5fd55bbbf77bf77bef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1127 : {n : Nat // e1127 = n} := by
  have h : e1127 = e1127 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1128 := tape.bill axis 1008296 1002271 (P m1127.1) 308 211073 0x37bdf7d7ddf7bb7dbf7dddfdf79beeddf77bb557bb6f5eef6b7bbddceddb5def7bdadbbffeaaaab556adb6db55adad6eeeee9bdaafd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1128 : {n : Nat // e1128 = n} := by
  have h : e1128 = e1128 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f250 := Tape.Logged.note
  (Tape.paid_next m1121.2 (by decide +kernel)
  (Tape.paid_next m1122.2 (by decide +kernel)
  (Tape.paid_next m1123.2 (by decide +kernel)
  (Tape.paid_next m1124.2 (by decide +kernel)
  (Tape.paid_next m1125.2 (by decide +kernel)
  (Tape.paid_next m1126.2 (by decide +kernel)
  (Tape.paid_next m1127.2 (by decide +kernel)
  (Tape.paid_stop m1128.2 (by decide +kernel)))))))))

def e1129 := tape.bill axis 1008296 211073 (sectionQ pool 5410 9) 360 249943 0xef6eeeeeb6bbdeeb76ddddef7777eeefbf5def76eedd75f77b6ef77f77efbeefbb7b6fdbbdeedfbbbf7bddefb5aeefbdb7ddf7bdeddddbdbb5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1129 : {n : Nat // e1129 = n} := by
  have h : e1129 = e1129 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1130 := tape.bill axis 1008296 249943 (P m1129.1) 247 986139 0xfbbdf77b7adeddbbbaceeb7b7b7aeb6d6b7cddb6fd56b56db55badad76b5ef6d5db5adbb5bbddb776aaad5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1130 : {n : Nat // e1130 = n} := by
  have h : e1130 = e1130 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f251 := Tape.Logged.note
  (Tape.paid_next m1129.2 (by decide +kernel)
  (Tape.paid_stop m1130.2 (by decide +kernel)))

def e1131 := tape.bill axis 1008296 986139 (sectionQ pool 5419 17) 305 489376 0x7dffd556db6ef6ab7bbdb5ad6adeeef6b6f6ef6b6dbddb6b6adddaeb6eddb5af6eeeead76eeed5ba77d7dfa95aaaaaaaa5b5adb6db6db6db6eb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1131 : {n : Nat // e1131 = n} := by
  have h : e1131 = e1131 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1132 := tape.bill axis 1008296 489376 (P m1131.1) 288 477143 0x5b6b5d5aaaaaaab5adb6db6d36dbb765b75dad6aad55554aad6db5b6db6dbb76edbaeddad756aaaab5ab5adb6db6db6e9dbb6eddbb5aead6aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1132 : {n : Nat // e1132 = n} := by
  have h : e1132 = e1132 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1133 := tape.bill axis 1008296 477143 (P m1132.1) 290 458771 0x5556b5b5adb6db6ddb76eddbb6d76b5aab555555635b6d6da6db6edd3d5554b5b6da6dbb76eddad755555ad5adb6dbb76db6b5d5aaab5ab5a6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1133 : {n : Nat // e1133 = n} := by
  have h : e1133 = e1133 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1134 := tape.bill axis 1008296 458771 (P m1133.1) 295 835139 0xb6dbb76eddbb58aaaaad6d6b6dbb76edb6eddad6aaaab5adb4db6ddbb76ed75d5aaab5ab5b69b69b6eddbb6d6aad555ab5ada6db6dd3b76ed75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1134 : {n : Nat // e1134 = n} := by
  have h : e1134 = e1134 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1135 := tape.bill axis 1008296 835139 (P m1134.1) 293 462636 0xdaf52db6db6d6b556b5b6db6dad6aad6b69a6db5ad555adb6db6d6b5556a6da2edd75d555adb6dbb76eddad6b5b6db6da6db5ad555adb6dbb6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1135 : {n : Nat // e1135 = n} := by
  have h : e1135 = e1135 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1136 := tape.bill axis 1008296 462636 (P m1135.1) 303 874777 0xaeaad6b6db6eddbb6d6b556b534db76ebaeaaaf7776eddb6db5ad55ad6ed5bab76adedb6b5aaab5b6db76eeeeeeddbb5aab5556b6d36eddbb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1136 : {n : Nat // e1136 = n} := by
  have h : e1136 = e1136 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1137 := tape.bill axis 1008296 874777 (P m1136.1) 303 641902 0xdb76baaaa5adb6eddbbb76eddb6db5aaab5b6db76edddddbb76edddd75554b6db6ed5abedd75ad6dbb6b5ad6eddb55a96db6d6b5adb6aab6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1137 : {n : Nat // e1137 = n} := by
  have h : e1137 = e1137 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1138 := tape.bill axis 1008296 641902 (P m1137.1) 297 398111 0x6aaad6b6daaad6edb5556b76db5a96b76db5ad6b76e9d6a5addbb75d56b6ddbb7554b6ddb6d6bfadb6ddbaad4ed5baeb5b6edd75ad6eddb5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1138 : {n : Nat // e1138 = n} := by
  have h : e1138 = e1138 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1139 := tape.bill axis 1008296 398111 (P m1138.1) 289 997405 0xb76edad6b5bb76eb5ad6edd6b55addbb75a96b76edd75536dbb76eab6db76eddaad6b76db5ad6b7eed76bddf77beebbbdcffffff555dded6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1139 : {n : Nat // e1139 = n} := by
  have h : e1139 = e1139 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1140 := tape.bill axis 1008296 997405 (P m1139.1) 134 995134 0x5ffffffd5ffffffeaeaed5f77dbf7bdcdf777b7bddb7bf6deefbdf7bbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1140 : {n : Nat // e1140 = n} := by
  have h : e1140 = e1140 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f252 := Tape.Logged.note
  (Tape.paid_next m1131.2 (by decide +kernel)
  (Tape.paid_next m1132.2 (by decide +kernel)
  (Tape.paid_next m1133.2 (by decide +kernel)
  (Tape.paid_next m1134.2 (by decide +kernel)
  (Tape.paid_next m1135.2 (by decide +kernel)
  (Tape.paid_next m1136.2 (by decide +kernel)
  (Tape.paid_next m1137.2 (by decide +kernel)
  (Tape.paid_next m1138.2 (by decide +kernel)
  (Tape.paid_next m1139.2 (by decide +kernel)
  (Tape.paid_stop m1140.2 (by decide +kernel)))))))))))

def e1141 := tape.bill axis 1008296 995134 (sectionQ pool 5436 5) 124 1001669 0x3fffffff575efffffffef76eddeffdffffeaed75ad56d6d56ddbb6bb55dad4ffffffffef5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1141 : {n : Nat // e1141 = n} := by
  have h : e1141 = e1141 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f253 := Tape.Logged.note
  (Tape.paid_stop m1141.2 (by decide +kernel))

def e1142 := tape.bill axis 1008296 1001669 (sectionQ pool 5441 12) 257 642282 0x7bfffffaaab75d5b5ab55ad55adab6dbadd5daaad5dab5ab6b6eaab5d5ddbae9bb6eeaafbffffffffeaafb6b56eb5d6b6d76d6d5555ab55ab6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1142 : {n : Nat // e1142 = n} := by
  have h : e1142 = e1142 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1143 := tape.bill axis 1008296 642282 (P m1142.1) 313 650972 0xb56d56d56aadb55b6aad6d5b5b5dbb56ab6b6edaeadded5aedddaedd6adedddb5bbbbaefbbb6d5af7bdddb6b5aeaeae9bad6dddd5b5d6b6eef6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1143 : {n : Nat // e1143 = n} := by
  have h : e1143 = e1143 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1144 := tape.bill axis 1008296 650972 (P m1143.1) 335 715075 0xdaeb5ef7bdd57bbdef6f6d53bb75d6ddddcf5b7db4edb6b5adeddbbddba56db77b6b7bddbb76db56edef77ddededb6daf5ad6edeedbeeeddddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1144 : {n : Nat // e1144 = n} := by
  have h : e1144 = e1144 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1145 := tape.bill axis 1008296 715075 (P m1144.1) 318 374450 0xddd6b5ad6cdf6d6bbeeeedbb6b5bddeecddadaddaddf5bbb6b5eddddbb76d5aabbb76b556aad6a6db6ed6ef7776eddad55aab5adb4dbb774edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1145 : {n : Nat // e1145 = n} := by
  have h : e1145 = e1145 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1146 := tape.bill axis 1008296 374450 (P m1145.1) 304 360973 0xbb6db6b5d55ad6db6da6eddbb76db76bad55ad6d6db69dba76edbb76b5b5aaab5b6d6eddbbb76edd3b776b56b556b5b6db7b7bbbb76edb6dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1146 : {n : Nat // e1146 = n} := by
  have h : e1146 = e1146 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1147 := tape.bill axis 1008296 360973 (P m1146.1) 305 349143 0x55555ad69b76edddbb76edb6dd6aad6b56b6db4f6eeeeddab76ddad6aaaab5ada6db6ddbb577bb76adb6b5d555adb6b6d3dbdbddddab76edb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1147 : {n : Nat // e1147 = n} := by
  have h : e1147 = e1147 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1148 := tape.bill axis 1008296 349143 (P m1147.1) 305 955073 0xb6d6aaad6db6ddb6dedecaeeeddbb74ebadad555ad6db6db6edddeeeeddbb6dad6d6b556b5b6db6dbb76eeeeddbb69bb5b5ad55aab5adb6b4ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1148 : {n : Nat // e1148 = n} := by
  have h : e1148 = e1148 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1149 := tape.bill axis 1008296 955073 (P m1148.1) 311 328387 0x6eeeddbb6eddb6ebaeaad55ad6db6db6f6f6f7776eddbb6db6d6b55555ad6db76db7b7b3bbb366f6eeedb6d6baab556b6db6db2dedddddddbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1149 : {n : Nat // e1149 = n} := by
  have h : e1149 = e1149 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1150 := tape.bill axis 1008296 328387 (P m1149.1) 172 333841 0xb776db6d6aad555adb6b6dbb76eeeeeeef76ed5b6dbb6d6b557f75adf3eeadb6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1150 : {n : Nat // e1150 = n} := by
  have h : e1150 = e1150 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f254 := Tape.Logged.note
  (Tape.paid_next m1142.2 (by decide +kernel)
  (Tape.paid_next m1143.2 (by decide +kernel)
  (Tape.paid_next m1144.2 (by decide +kernel)
  (Tape.paid_next m1145.2 (by decide +kernel)
  (Tape.paid_next m1146.2 (by decide +kernel)
  (Tape.paid_next m1147.2 (by decide +kernel)
  (Tape.paid_next m1148.2 (by decide +kernel)
  (Tape.paid_next m1149.2 (by decide +kernel)
  (Tape.paid_stop m1150.2 (by decide +kernel))))))))))

def e1151 := tape.bill axis 1008296 333841 (sectionQ pool 5453 13) 326 260165 0x6dbb6a775daddbb6a9dabddeef6f6f6edd3b76ed6b5adb6f6f6f77bbbb56d96d6aaad6b76ef77bbdadbdb6db5dad6b5bb76ef77a3ddeaddb6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1151 : {n : Nat // e1151 = n} := by
  have h : e1151 = e1151 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1152 := tape.bill axis 1008296 260165 (P m1151.1) 337 377152 0xad6b536d6eddbbdd6ef77bbbbb56ed6b52db6b7b76f7bdede9edd3b76ed6b55bd3777dbbbb76f7bdef7dbf767576dd6bdbbdf7f7bedef6ef76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1152 : {n : Nat // e1152 = n} := by
  have h : e1152 = e1152 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1153 := tape.bill axis 1008296 377152 (P m1152.1) 358 692990 0xaddb37bdddf7b7deef77dddabdbb6bef7def77ef7bdefbb6deeb77ef6bb3efbef77dbdbddef76ef77bbdf7befbf555df6fdddeaedddf76fadf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1153 : {n : Nat // e1153 = n} := by
  have h : e1153 = e1153 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1154 := tape.bill axis 1008296 692990 (P m1153.1) 360 67350 0xefbbbeeeeeeef7bddb6edf7dfbdde9edeef7377b5bd75f7ddf7b6dddeef7bbdb6bbde75e7b76f6fbbb7ef7776dddf77ddbb6fdef7dfbf7deefb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1154 : {n : Nat // e1154 = n} := by
  have h : e1154 = e1154 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1155 := tape.bill axis 1008296 67350 (P m1154.1) 360 53916 0x176dbef7df7eefbdbeee9d7bddbdef7bdf77afb7bbdf7b7df6fb6badd7bdefdf7daf7b76d777def7ef7bb77bedabb77bf6e56edbfb7efbbef7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1155 : {n : Nat // e1155 = n} := by
  have h : e1155 = e1155 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1156 := tape.bill axis 1008296 53916 (P m1155.1) 267 805192 0xbbdf779f7efbf555555555555556b5b5adb6db6d6aad555555555555555555555555ad6d6db6db6b5b5ad55555555555555555555555556b5b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1156 : {n : Nat // e1156 = n} := by
  have h : e1156 = e1156 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1157 := tape.bill axis 1008296 805192 (P m1156.1) 257 803846 0x5b6db6d6b56b55555555555555555555555555ad6d6db6db6dad5ad555555555555555555555555ab5adadb6db6db5ab5aab55557aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1157 : {n : Nat // e1157 = n} := by
  have h : e1157 = e1157 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1158 := tape.bill axis 1008296 803846 (P m1157.1) 254 781005 0x555556b6db6b6dad5555555555555555ab5adb6b5ab5aaaaaaaaaaaaaaab52b5b6db5ab5aaaaaaaaaaaaaaab5ab5adb6b6dad6aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1158 : {n : Nat // e1158 = n} := by
  have h : e1158 = e1158 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1159 := tape.bill axis 1008296 781005 (P m1158.1) 258 903023 0xaad6d6b6db6db5ad5ad555555555555555adad6db6d6d6b556aaaaafefaaaaaaab555555555b55555556b6aaaaaaadaaaaaaaab5aaaaaaaad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1159 : {n : Nat // e1159 = n} := by
  have h : e1159 = e1159 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1160 := tape.bill axis 1008296 903023 (P m1159.1) 252 704289 0x5555555b6aaaaaaad6d5555555ad555555556b55555556b6d55555556dad5555555ad555555556aaad6d6b5ad555555ad6db6d6aaaaaaad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1160 : {n : Nat // e1160 = n} := by
  have h : e1160 = e1160 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1161 := tape.bill axis 1008296 704289 (P m1160.1) 272 18043 0x15ad55556b5b5ad6d6b55555aab5adb6b555555adb6b5ab5aaaaad6ad6b6dad2aaaab5adadb6dad6aaaaa56b5b6db5aab57ecef56edb7b7be false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1161 : {n : Nat // e1161 = n} := by
  have h : e1161 = e1161 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1162 := tape.bill axis 1008296 18043 (P m1161.1) 205 762537 0xfffffffffffffffffffffffffffffffff6f7bbf77eedf5555555556b6dad6ad6aaaaaaaaaaad6b6dadb6b5aaaaaaaaaaab5b6d6db6d6aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1162 : {n : Nat // e1162 = n} := by
  have h : e1162 = e1162 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1163 := tape.bill axis 1008296 762537 (P m1162.1) 242 86034 0x5555555ad6d6b5b5aaaaaaaaaaab5adb6b6dad6ad6aaaaaaaaaaad6db5b6db5ab5aaaaaaaaad55adb6b5adaf5b6adb77ddbded true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1163 : {n : Nat // e1163 = n} := by
  have h : e1163 = e1163 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f255 := Tape.Logged.note
  (Tape.paid_next m1151.2 (by decide +kernel)
  (Tape.paid_next m1152.2 (by decide +kernel)
  (Tape.paid_next m1153.2 (by decide +kernel)
  (Tape.paid_next m1154.2 (by decide +kernel)
  (Tape.paid_next m1155.2 (by decide +kernel)
  (Tape.paid_next m1156.2 (by decide +kernel)
  (Tape.paid_next m1157.2 (by decide +kernel)
  (Tape.paid_next m1158.2 (by decide +kernel)
  (Tape.paid_next m1159.2 (by decide +kernel)
  (Tape.paid_next m1160.2 (by decide +kernel)
  (Tape.paid_next m1161.2 (by decide +kernel)
  (Tape.paid_next m1162.2 (by decide +kernel)
  (Tape.paid_stop m1163.2 (by decide +kernel))))))))))))))

def a222 := [R m1003.1,R m1002.1,R m1001.1,R m1000.1,R m999.1]

def b222 := (U a222).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c222 : {n : Nat // b222 = n} := by
  have h : b222 = b222 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g222 := Sparse.Dispatch.restored c222.2 (by decide +kernel)

def a223 := [R m998.1,R m1005.1,R m1004.1,R m1007.1,R m1006.1,R m1008.1]

def b223 := (U a223).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c223 : {n : Nat // b223 = n} := by
  have h : b223 = b223 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g223 := Sparse.Dispatch.restored c223.2 (by decide +kernel)

def a224 := [R m1009.1,R m1018.1,R m1017.1,R m1016.1,R m1015.1]

def b224 := (U a224).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c224 : {n : Nat // b224 = n} := by
  have h : b224 = b224 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g224 := Sparse.Dispatch.restored c224.2 (by decide +kernel)

def a225 := [R m1014.1,R m1013.1,R m1012.1,R m1011.1]

def b225 := (U a225).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c225 : {n : Nat // b225 = n} := by
  have h : b225 = b225 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g225 := Sparse.Dispatch.restored c225.2 (by decide +kernel)

def a226 := [R m1010.1,R m1025.1,R m1024.1,R m1023.1,R m1022.1]

def b226 := (U a226).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c226 : {n : Nat // b226 = n} := by
  have h : b226 = b226 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g226 := Sparse.Dispatch.restored c226.2 (by decide +kernel)

def a227 := [R m1021.1,R m1020.1,R m1019.1,R m1027.1,R m1026.1]

def b227 := (U a227).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c227 : {n : Nat // b227 = n} := by
  have h : b227 = b227 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g227 := Sparse.Dispatch.restored c227.2 (by decide +kernel)

def a228 := [R m1029.1,R m1028.1,R m1030.1,R m1032.1,R m1031.1]

def b228 := (U a228).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c228 : {n : Nat // b228 = n} := by
  have h : b228 = b228 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g228 := Sparse.Dispatch.restored c228.2 (by decide +kernel)

def a229 := [R m1050.1,R m1049.1,R m1048.1,R m1047.1]

def b229 := (U a229).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c229 : {n : Nat // b229 = n} := by
  have h : b229 = b229 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g229 := Sparse.Dispatch.restored c229.2 (by decide +kernel)

def a230 := [R m1046.1,R m1045.1,R m1044.1,R m1043.1]

def b230 := (U a230).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c230 : {n : Nat // b230 = n} := by
  have h : b230 = b230 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g230 := Sparse.Dispatch.restored c230.2 (by decide +kernel)

def a231 := [R m1042.1,R m1041.1,R m1040.1,R m1039.1]

def b231 := (U a231).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c231 : {n : Nat // b231 = n} := by
  have h : b231 = b231 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g231 := Sparse.Dispatch.restored c231.2 (by decide +kernel)

def a232 := [R m1038.1,R m1037.1,R m1036.1,R m1035.1]

def b232 := (U a232).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c232 : {n : Nat // b232 = n} := by
  have h : b232 = b232 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g232 := Sparse.Dispatch.restored c232.2 (by decide +kernel)

def a233 := [R m1034.1,R m1033.1,R m1053.1,R m1052.1]

def b233 := (U a233).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c233 : {n : Nat // b233 = n} := by
  have h : b233 = b233 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g233 := Sparse.Dispatch.restored c233.2 (by decide +kernel)

def a234 := [R m1051.1,R m1055.1,R m1054.1,R m1060.1,R m1059.1,R m1058.1]

def b234 := (U a234).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c234 : {n : Nat // b234 = n} := by
  have h : b234 = b234 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g234 := Sparse.Dispatch.restored c234.2 (by decide +kernel)

def a235 := [R m1057.1,R m1056.1,R m1077.1,R m1076.1]

def b235 := (U a235).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c235 : {n : Nat // b235 = n} := by
  have h : b235 = b235 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g235 := Sparse.Dispatch.restored c235.2 (by decide +kernel)

def a236 := [R m1075.1,R m1074.1,R m1073.1,R m1072.1]

def b236 := (U a236).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c236 : {n : Nat // b236 = n} := by
  have h : b236 = b236 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g236 := Sparse.Dispatch.restored c236.2 (by decide +kernel)

def a237 := [R m1071.1,R m1070.1,R m1069.1,R m1068.1]

def b237 := (U a237).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c237 : {n : Nat // b237 = n} := by
  have h : b237 = b237 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g237 := Sparse.Dispatch.restored c237.2 (by decide +kernel)

def a238 := [R m1067.1,R m1066.1,R m1065.1,R m1064.1]

def b238 := (U a238).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c238 : {n : Nat // b238 = n} := by
  have h : b238 = b238 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g238 := Sparse.Dispatch.restored c238.2 (by decide +kernel)

def a239 := [R m1063.1,R m1062.1,R m1061.1,R m1080.1]

def b239 := (U a239).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c239 : {n : Nat // b239 = n} := by
  have h : b239 = b239 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g239 := Sparse.Dispatch.restored c239.2 (by decide +kernel)

def a240 := [R m1079.1,R m1078.1,R m1084.1,R m1083.1,R m1082.1]

def b240 := (U a240).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c240 : {n : Nat // b240 = n} := by
  have h : b240 = b240 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g240 := Sparse.Dispatch.restored c240.2 (by decide +kernel)

def a241 := [R m1081.1,R m1106.1,R m1105.1,R m1104.1,R m1103.1]

def b241 := (U a241).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c241 : {n : Nat // b241 = n} := by
  have h : b241 = b241 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g241 := Sparse.Dispatch.restored c241.2 (by decide +kernel)

def a242 := [R m1102.1,R m1101.1,R m1100.1,R m1099.1]

def b242 := (U a242).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c242 : {n : Nat // b242 = n} := by
  have h : b242 = b242 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g242 := Sparse.Dispatch.restored c242.2 (by decide +kernel)

def a243 := [R m1098.1,R m1097.1,R m1096.1,R m1095.1]

def b243 := (U a243).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c243 : {n : Nat // b243 = n} := by
  have h : b243 = b243 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g243 := Sparse.Dispatch.restored c243.2 (by decide +kernel)

def a244 := [R m1094.1,R m1093.1,R m1092.1,R m1091.1]

def b244 := (U a244).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c244 : {n : Nat // b244 = n} := by
  have h : b244 = b244 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g244 := Sparse.Dispatch.restored c244.2 (by decide +kernel)

def a245 := [R m1090.1,R m1089.1,R m1088.1,R m1087.1]

def b245 := (U a245).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c245 : {n : Nat // b245 = n} := by
  have h : b245 = b245 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g245 := Sparse.Dispatch.restored c245.2 (by decide +kernel)

def a246 := [R m1086.1,R m1085.1,R m1120.1,R m1119.1]

def b246 := (U a246).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c246 : {n : Nat // b246 = n} := by
  have h : b246 = b246 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g246 := Sparse.Dispatch.restored c246.2 (by decide +kernel)

def a247 := [R m1118.1,R m1117.1,R m1116.1,R m1115.1]

def b247 := (U a247).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c247 : {n : Nat // b247 = n} := by
  have h : b247 = b247 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g247 := Sparse.Dispatch.restored c247.2 (by decide +kernel)

def a248 := [R m1114.1,R m1113.1,R m1112.1,R m1111.1]

def b248 := (U a248).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c248 : {n : Nat // b248 = n} := by
  have h : b248 = b248 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g248 := Sparse.Dispatch.restored c248.2 (by decide +kernel)

def a249 := [R m1110.1,R m1109.1,R m1108.1,R m1107.1]

def b249 := (U a249).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c249 : {n : Nat // b249 = n} := by
  have h : b249 = b249 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g249 := Sparse.Dispatch.restored c249.2 (by decide +kernel)

def a250 := [R m1128.1,R m1127.1,R m1126.1,R m1125.1]

def b250 := (U a250).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c250 : {n : Nat // b250 = n} := by
  have h : b250 = b250 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g250 := Sparse.Dispatch.restored c250.2 (by decide +kernel)

def a251 := [R m1124.1,R m1123.1,R m1122.1,R m1121.1]

def b251 := (U a251).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c251 : {n : Nat // b251 = n} := by
  have h : b251 = b251 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g251 := Sparse.Dispatch.restored c251.2 (by decide +kernel)

def a252 := [R m1130.1,R m1129.1,R m1140.1,R m1139.1,R m1138.1]

def b252 := (U a252).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c252 : {n : Nat // b252 = n} := by
  have h : b252 = b252 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g252 := Sparse.Dispatch.restored c252.2 (by decide +kernel)

def a253 := [R m1137.1,R m1136.1,R m1135.1,R m1134.1]

def b253 := (U a253).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c253 : {n : Nat // b253 = n} := by
  have h : b253 = b253 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g253 := Sparse.Dispatch.restored c253.2 (by decide +kernel)

def a254 := [R m1133.1,R m1132.1,R m1131.1,R m1141.1,R m1150.1]

def b254 := (U a254).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c254 : {n : Nat // b254 = n} := by
  have h : b254 = b254 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g254 := Sparse.Dispatch.restored c254.2 (by decide +kernel)

def a255 := [R m1149.1,R m1148.1,R m1147.1,R m1146.1]

def b255 := (U a255).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c255 : {n : Nat // b255 = n} := by
  have h : b255 = b255 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g255 := Sparse.Dispatch.restored c255.2 (by decide +kernel)

def a256 := [R m1145.1,R m1144.1,R m1143.1,R m1142.1]

def b256 := (U a256).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c256 : {n : Nat // b256 = n} := by
  have h : b256 = b256 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g256 := Sparse.Dispatch.restored c256.2 (by decide +kernel)

def a257 := [R m1163.1,R m1162.1,R m1161.1,R m1160.1]

def b257 := (U a257).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c257 : {n : Nat // b257 = n} := by
  have h : b257 = b257 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g257 := Sparse.Dispatch.restored c257.2 (by decide +kernel)

def a258 := [R m1159.1,R m1158.1,R m1157.1,R m1156.1]

def b258 := (U a258).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c258 : {n : Nat // b258 = n} := by
  have h : b258 = b258 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g258 := Sparse.Dispatch.restored c258.2 (by decide +kernel)

def a259 := [R m1155.1,R m1154.1,R m1153.1,R m1152.1]

def b259 := (U a259).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c259 : {n : Nat // b259 = n} := by
  have h : b259 = b259 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g259 := Sparse.Dispatch.restored c259.2 (by decide +kernel)

def a260 := [R m1151.1]

def b260 := (U a260).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c260 : {n : Nat // b260 = n} := by
  have h : b260 = b260 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g260 := Sparse.Dispatch.restored c260.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg6 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f230 (Tape.Folder.link f231 f232)) (Tape.Folder.link f233 (Tape.Folder.link f234 f235))) (Tape.Folder.link (Tape.Folder.link f236 (Tape.Folder.link f237 f238)) (Tape.Folder.link (Tape.Folder.link f239 f240) (Tape.Folder.link f241 f242)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f243 (Tape.Folder.link f244 f245)) (Tape.Folder.link f246 (Tape.Folder.link f247 f248))) (Tape.Folder.link (Tape.Folder.link f249 (Tape.Folder.link f250 f251)) (Tape.Folder.link (Tape.Folder.link f252 f253) (Tape.Folder.link f254 f255)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered6 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g222 g223) (TotalsOf.link g224 g225)) (TotalsOf.link (TotalsOf.link g226 g227) (TotalsOf.link g228 (TotalsOf.link g229 g230)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g231 g232) (TotalsOf.link g233 (TotalsOf.link g234 g235))) (TotalsOf.link (TotalsOf.link g236 g237) (TotalsOf.link g238 (TotalsOf.link g239 g240))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g241 g242) (TotalsOf.link g243 (TotalsOf.link g244 g245))) (TotalsOf.link (TotalsOf.link g246 g247) (TotalsOf.link g248 (TotalsOf.link g249 g250)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g251 g252) (TotalsOf.link g253 (TotalsOf.link g254 g255))) (TotalsOf.link (TotalsOf.link g256 g257) (TotalsOf.link g258 (TotalsOf.link g259 g260))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total6 : TotalsOf leg6.logs := gathered6

def checkpoint6 := total6.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache6 : {n : Nat // checkpoint6 = n} := by
  have h : checkpoint6 = checkpoint6 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net6 := total6.cache cache6.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
