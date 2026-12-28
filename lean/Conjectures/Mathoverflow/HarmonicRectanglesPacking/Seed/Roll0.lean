import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e0 := tape.bill axis 1008296 178577 (sectionQ pool 0 14) 120 92704 0x76aaaaaafbfffffff577bdfffffffbadbffffffeefffffdfd7bddf7dfbf7fffff7fbbbbf7ffffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m0 : {n : Nat // e0 = n} := by
  have h : e0 = e0 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f0 := Tape.Logged.note
  (Tape.paid_stop m0.2 (by decide +kernel))

def e1 := tape.bill axis 1008296 92704 (sectionQ pool 14 13) 205 249262 0xedb7efffffdfd76faaaaaaefffffdfdef76ad6b6dfffffdff7af6ff7fffff7fbbdaaab7bfffff7fef7b555afbfffffbfdf7ddb6dafd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1 : {n : Nat // e1 = n} := by
  have h : e1 = e1 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f1 := Tape.Logged.note
  (Tape.paid_stop m1.2 (by decide +kernel))

def e2 := tape.bill axis 1008296 249262 (sectionQ pool 27 12) 179 731510 0x1fffffbfbdef6b5bdfffffdffdfbbad57beffffeffbbb6ad7deffeffbfdefb555efbffbfdfddedb6fbdffdfdff7bb6d5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2 : {n : Nat // e2 = n} := by
  have h : e2 = e2 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f2 := Tape.Logged.note
  (Tape.paid_stop m2.2 (by decide +kernel))

def e3 := tape.bill axis 1008296 731510 (sectionQ pool 39 12) 199 673664 0x7bffbfefedf7a75fbeffeff7fefbddad7ef7ffbfbfef7bbb5bdf5ffdfeffdceebbef5ffdfeffdbb75bd7ff7fbbf77dd37d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3 : {n : Nat // e3 = n} := by
  have h : e3 = e3 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f3 := Tape.Logged.note
  (Tape.paid_stop m3.2 (by decide +kernel))

def e4 := tape.bill axis 1008296 673664 (sectionQ pool 51 12) 209 924389 0x1ebff7fbbfdf7d5bdbfbdbfe7f77db5b5fbebff7fdefdf77badf5ffdfeeff6f5d6efaffdfddf7ddeabefaffdfeefef76f57d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m4 : {n : Nat // e4 = n} := by
  have h : e4 = e4 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f4 := Tape.Logged.note
  (Tape.paid_stop m4.2 (by decide +kernel))

def e5 := tape.bill axis 1008296 924389 (sectionQ pool 63 12) 215 925194 0x16d7ff7fddf7b777f76bff7eaefef7ed76b5ffbf67bfbef777ed5bff7af77eb7bbb697ff7df7bfbdfbb7fb5affdfdddf7777555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m5 : {n : Nat // e5 = n} := by
  have h : e5 = e5 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f5 := Tape.Logged.note
  (Tape.paid_stop m5.2 (by decide +kernel))

def e6 := tape.bill axis 1008296 925194 (sectionQ pool 75 12) 284 938285 0x696dfdbf5bbfbbed7fdb6d5db5deadb7dfbfdb6aedad6d556abaed55dbb57edbb5aad56aaaf56b7efbf6d5ad55555455555abbdf76dafb56aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m6 : {n : Nat // e6 = n} := by
  have h : e6 = e6 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e7 := tape.bill axis 1008296 938285 (P m6.1) 46 834105 0xab556aab57befb6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m7 : {n : Nat // e7 = n} := by
  have h : e7 = e7 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f6 := Tape.Logged.note
  (Tape.paid_next m6.2 (by decide +kernel)
  (Tape.paid_stop m7.2 (by decide +kernel)))

def e8 := tape.bill axis 1008296 834105 (sectionQ pool 87 12) 298 702821 0x6b5aaaab557ad6abdedeedfda3555556adaaaafdfbfd3b7aad6db5162abd56d5edebdbb56aaab556bd2aabefbf6afb55555b5ad6baeaabeded6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m8 : {n : Nat // e8 = n} := by
  have h : e8 = e8 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e9 := tape.bill axis 1008296 702821 (P m8.1) 68 693656 0x2beeb95556aad5d6aabf7df6dad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m9 : {n : Nat // e9 = n} := by
  have h : e9 = e9 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f7 := Tape.Logged.note
  (Tape.paid_next m8.2 (by decide +kernel)
  (Tape.paid_stop m9.2 (by decide +kernel)))

def e10 := tape.bill axis 1008296 693656 (sectionQ pool 99 12) 295 880073 0xdad55aab555d7aaaf76b5b6fdab755595ad5769add6fbefffb55555ad5abaeadedfdf777175b5a94aaaddb6aef6feead6d6b5756d5d6b5f7df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m10 : {n : Nat // e10 = n} := by
  have h : e10 = e10 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e11 := tape.bill axis 1008296 880073 (P m10.1) 62 729035 0x6eaeb6b5a96aabab5bef3fb9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m11 : {n : Nat // e11 = n} := by
  have h : e11 = e11 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f8 := Tape.Logged.note
  (Tape.paid_next m10.2 (by decide +kernel)
  (Tape.paid_stop m11.2 (by decide +kernel)))

def e12 := tape.bill axis 1008296 729035 (sectionQ pool 111 14) 297 122 0x712d6c6db56ad3ab6bef7efeea5aaad6ad6d7adbaee9f5d6ad55a55d5aad56dd4dadad6ddadbb6d6b7dfb76aaaaad6fdd5b546aadb5b755b7df false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m12 : {n : Nat // e12 = n} := by
  have h : e12 = e12 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e13 := tape.bill axis 1008296 122 (P m12.1) 84 704262 0x17d555b6eeaed6a9db6ab57adaadf3bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m13 : {n : Nat // e13 = n} := by
  have h : e13 = e13 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f9 := Tape.Logged.note
  (Tape.paid_next m12.2 (by decide +kernel)
  (Tape.paid_stop m13.2 (by decide +kernel)))

def e14 := tape.bill axis 1008296 704262 (sectionQ pool 125 12) 308 986846 0xeadaab2ab6adbdab5efb6fba96aa5adb5aaf5b5bdb6db4dbb716aadad56db5d6dd5bb36d6bdd4dadabb6eb6dadb6d77ef6b537dd5aab7ac35b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m14 : {n : Nat // e14 = n} := by
  have h : e14 = e14 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e15 := tape.bill axis 1008296 986846 (P m14.1) 110 646168 0x6b56edf7dd556eaed6d5b6eb6daeaeb7bbddbabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m15 : {n : Nat // e15 = n} := by
  have h : e15 = e15 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f10 := Tape.Logged.note
  (Tape.paid_next m14.2 (by decide +kernel)
  (Tape.paid_stop m15.2 (by decide +kernel)))

def e16 := tape.bill axis 1008296 646168 (sectionQ pool 137 12) 314 985885 0xeaed6abadb5aeb6ad75deab7dd5b556554b6d7ac6df7f7dbb77aeb59696eb4b6daeb75bef75abf5baead56b5b575d6baf77ad7ab76a5b5bbad8 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m16 : {n : Nat // e16 = n} := by
  have h : e16 = e16 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e17 := tape.bill axis 1008296 985885 (P m16.1) 115 710619 0x68edb6defedb6ddd5b55b5b5b6b6fb1b5dfded55d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m17 : {n : Nat // e17 = n} := by
  have h : e17 = e17 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f11 := Tape.Logged.note
  (Tape.paid_next m16.2 (by decide +kernel)
  (Tape.paid_stop m17.2 (by decide +kernel)))

def e18 := tape.bill axis 1008296 710619 (sectionQ pool 149 12) 318 577137 0xd6a5b2eab4dd6cbb2db7df7addc6d6b6f5b6dab6f6adb3f6bed6ac3735dd2f5baeb6ebf7ddbc76b6b6d576b6debda6dbef6bbadac6ab756dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m18 : {n : Nat // e18 = n} := by
  have h : e18 = e18 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e19 := tape.bill axis 1008296 577137 (P m18.1) 99 706583 0xd5cbfbedefb5ab6d72db5daedb76ebedb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m19 : {n : Nat // e19 = n} := by
  have h : e19 = e19 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f12 := Tape.Logged.note
  (Tape.paid_next m18.2 (by decide +kernel)
  (Tape.paid_stop m19.2 (by decide +kernel)))

def e20 := tape.bill axis 1008296 706583 (sectionQ pool 161 12) 323 958188 0xd6acadb6d5adb6b6d8cddbb5b7d756db6ed6f6dadb5a6ddef5b6af9abb55aedb6e57b76d6defd55fda55b6b6bbb776f6eddb6fefdb5bed695ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m20 : {n : Nat // e20 = n} := by
  have h : e20 = e20 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e21 := tape.bill axis 1008296 958188 (P m20.1) 141 681548 0x6577634bdb6d3977edbb5f5ab5adb6ead5addaedbfdedbd5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m21 : {n : Nat // e21 = n} := by
  have h : e21 = e21 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f13 := Tape.Logged.note
  (Tape.paid_next m20.2 (by decide +kernel)
  (Tape.paid_stop m21.2 (by decide +kernel)))

def e22 := tape.bill axis 1008296 681548 (sectionQ pool 173 12) 316 352688 0xd60ed6d8dedcb6dedd6df3fb57b5a9b5b6b7b75bbbadbaf6db7f6b576adadddd6eb5776eb5dec75ad6db76bd6eb537b7bfaafda6b5b6bd3bada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m22 : {n : Nat // e22 = n} := by
  have h : e22 = e22 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e23 := tape.bill axis 1008296 352688 (P m22.1) 112 699711 0x78776bd7f7eadfbab58db6d51765abbafdfb6add true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m23 : {n : Nat // e23 = n} := by
  have h : e23 = e23 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f14 := Tape.Logged.note
  (Tape.paid_next m22.2 (by decide +kernel)
  (Tape.paid_stop m23.2 (by decide +kernel)))

def e24 := tape.bill axis 1008296 699711 (sectionQ pool 185 12) 321 436336 0xd75adb5dbb2db76dbae3df7b76fad5db5b6dd552d76d5bf7d6aff6bad5b6edbaebb5f5b6bef6adeabab696ddd6eb7b6dd7b7bad5feedbbd95b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m24 : {n : Nat // e24 = n} := by
  have h : e24 = e24 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e25 := tape.bill axis 1008296 436336 (P m24.1) 143 602505 0x6deededbd7d5bddf7bad6d75a9b574d6ddac76d72fdfb5b6d7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m25 : {n : Nat // e25 = n} := by
  have h : e25 = e25 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f15 := Tape.Logged.note
  (Tape.paid_next m24.2 (by decide +kernel)
  (Tape.paid_stop m25.2 (by decide +kernel)))

def e26 := tape.bill axis 1008296 602505 (sectionQ pool 197 12) 310 108814 0xd698caab6eed6cbaeedaaaaaaabdeadb5576bbbb6b66edebb6ef6dd56ef5555557daadabbaded6ebbb6db6ef7ddaedabbc6f7adaeed86dbbef5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m26 : {n : Nat // e26 = n} := by
  have h : e26 = e26 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e27 := tape.bill axis 1008296 108814 (P m26.1) 145 667721 0x7b5ad659a6db7bb7b6a5d7dfefb6eda5bacee2d77ab5dbb7e7ed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m27 : {n : Nat // e27 = n} := by
  have h : e27 = e27 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f16 := Tape.Logged.note
  (Tape.paid_next m26.2 (by decide +kernel)
  (Tape.paid_stop m27.2 (by decide +kernel)))

def e28 := tape.bill axis 1008296 667721 (sectionQ pool 209 12) 317 413864 0x6bb6aeeb76b6b66db6edfbdf6ddbb5baeed6eb76adabb7ef2d36dadd6d6b6b76db7b8ff7deab5aed6d5dda56edcbedf755555ed75addb76db7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m28 : {n : Nat // e28 = n} := by
  have h : e28 = e28 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e29 := tape.bill axis 1008296 413864 (P m28.1) 113 477142 0x5bb71aaefbedb5adb5ad5dbbbb5637b56eedbeeffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m29 : {n : Nat // e29 = n} := by
  have h : e29 = e29 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f17 := Tape.Logged.note
  (Tape.paid_next m28.2 (by decide +kernel)
  (Tape.paid_stop m29.2 (by decide +kernel)))

def e30 := tape.bill axis 1008296 477142 (sectionQ pool 221 12) 314 37016 0xd19d36baf6dbbb5b5b76db555756b1b576b76eceeb6bbbd5555557ded3b5b5dbabb6ed776daddb6edfed6b7eeb76daf6dbb6edbb6aeeeaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m30 : {n : Nat // e30 = n} := by
  have h : e30 = e30 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e31 := tape.bill axis 1008296 37016 (P m30.1) 179 626951 0x7ee5addd6db4bdb6edb9b76eb6edfbb5abbadb6d7b5bb6eedebad6eef6b57d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m31 : {n : Nat // e31 = n} := by
  have h : e31 = e31 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f18 := Tape.Logged.note
  (Tape.paid_next m30.2 (by decide +kernel)
  (Tape.paid_stop m31.2 (by decide +kernel)))

def e32 := tape.bill axis 1008296 626951 (sectionQ pool 233 12) 324 361709 0x6bbbb4badec5b5d5daddd555555f6b77daeddaddb4f6dd2edabb77eeeb775ddb6bb6edb56bb6adddfda96eb65b5daeedbbb75b6bb7eef557b8d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m32 : {n : Nat // e32 = n} := by
  have h : e32 = e32 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e33 := tape.bill axis 1008296 361709 (P m32.1) 155 658936 0x16ed76bb37bb775dbae3f776dbf75bb6d7b6dd36edadb55bebbbfd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m33 : {n : Nat // e33 = n} := by
  have h : e33 = e33 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f19 := Tape.Logged.note
  (Tape.paid_next m32.2 (by decide +kernel)
  (Tape.paid_stop m33.2 (by decide +kernel)))

def e34 := tape.bill axis 1008296 658936 (sectionQ pool 245 12) 324 486565 0xeb6db5ed6edbbb75b6bad6efeebddb2adb6db6eda9b5d7dd6f75b6f6bb5bbddb7bd72ebaab6d6abef57eebb76d76db6dbb6bdb58fad7badbbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m34 : {n : Nat // e34 = n} := by
  have h : e34 = e34 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e35 := tape.bill axis 1008296 486565 (P m34.1) 149 319589 0x1b4d376deeb6ebaf9d7bb5dbb5bd776addbb30db6aaaaabdb75bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m35 : {n : Nat // e35 = n} := by
  have h : e35 = e35 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f20 := Tape.Logged.note
  (Tape.paid_next m34.2 (by decide +kernel)
  (Tape.paid_stop m35.2 (by decide +kernel)))

def e36 := tape.bill axis 1008296 319589 (sectionQ pool 257 12) 326 848768 0xbbb6aeab6fbbb6b6f6a6b7ed775db6d35bb5bbdbddea9eeaaaaadb7ed6ed5b56bdbd776a6fb6ecf7fbb6b5fbaeed5af6dbedab7b7dd6bdb6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m36 : {n : Nat // e36 = n} := by
  have h : e36 = e36 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e37 := tape.bill axis 1008296 848768 (P m36.1) 210 666403 0x157f6d5d714dbb5f6bb77b5dadbbdbb55adaafdef6dfbadbbb6ed6eeed6b6dd6ddbfbb5dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m37 : {n : Nat // e37 = n} := by
  have h : e37 = e37 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f21 := Tape.Logged.note
  (Tape.paid_next m36.2 (by decide +kernel)
  (Tape.paid_stop m37.2 (by decide +kernel)))

def e38 := tape.bill axis 1008296 666403 (sectionQ pool 269 12) 327 482488 0xdb6dddbbadf3bbaeddda6daaaaabf6d5dd6dbbb775dd5ed6edb6db6b6dadb7b55eeb6dddbbaded756ead6eded6ed5b5ddbb6ebb5f7bbb5bb6eb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m38 : {n : Nat // e38 = n} := by
  have h : e38 = e38 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e39 := tape.bill axis 1008296 482488 (P m38.1) 194 663511 0x1daab5b5badbee36eeeddedb9b5dde9aededf6bbf6dbb6b74eaf7bb56eeb76df56abd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m39 : {n : Nat // e39 = n} := by
  have h : e39 = e39 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f22 := Tape.Logged.note
  (Tape.paid_next m38.2 (by decide +kernel)
  (Tape.paid_stop m39.2 (by decide +kernel)))

def e40 := tape.bill axis 1008296 663511 (sectionQ pool 281 12) 321 500667 0xdb75bddbb5ddeb5b4775dfbdbabdd76ddbbadb6b36faedafb7ed6df6dbaddb76b3bad755bbb5555576b5fad6dbbbb76bd5eb5db5ddbd556aaf6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m40 : {n : Nat // e40 = n} := by
  have h : e40 = e40 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e41 := tape.bill axis 1008296 500667 (P m40.1) 200 586407 0xad777bbab76b6df5db5eef77b6d55555b77577b76a977baf6f6f7b7b6ed5bdaaaabab555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m41 : {n : Nat // e41 = n} := by
  have h : e41 = e41 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f23 := Tape.Logged.note
  (Tape.paid_next m40.2 (by decide +kernel)
  (Tape.paid_stop m41.2 (by decide +kernel)))

def e42 := tape.bill axis 1008296 586407 (sectionQ pool 293 12) 319 204544 0x3536defb76beef5b6ad6ddfdfff56d6bb5dadef5edb6eeebb556abefd6b6ebbd9d6cedee9ededb76fdedb6dadddb7adaebed9777bef555557d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m42 : {n : Nat // e42 = n} := by
  have h : e42 = e42 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e43 := tape.bill axis 1008296 204544 (P m42.1) 149 462405 0x2eed55edbbb7adedbd5b7dbaaaaafdd775b5bbadcef5db776aed802d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m43 : {n : Nat // e43 = n} := by
  have h : e43 = e43 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f24 := Tape.Logged.note
  (Tape.paid_next m42.2 (by decide +kernel)
  (Tape.paid_stop m43.2 (by decide +kernel)))

def e44 := tape.bill axis 1008296 462405 (sectionQ pool 305 3) 89 4227 0x6b76ebded5edf6f7ab6dd7775d66f6ffffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m44 : {n : Nat // e44 = n} := by
  have h : e44 = e44 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f25 := Tape.Logged.note
  (Tape.paid_stop m44.2 (by decide +kernel))

def e45 := tape.bill axis 1008296 4227 (sectionQ pool 308 1) 360 676875 0x6dbbaefb7a7d6bdedbddbbf6dbeddbab7db6feef6faedf5dade5dabdb6bbaaeedb7ef775f76dbb6d7dbb6ebabede9adf6edaf7bdab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m45 : {n : Nat // e45 = n} := by
  have h : e45 = e45 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e46 := tape.bill axis 1008296 676875 (P m45.1) 325 173046 0x4edf6bb5adb7b5f6bbebb775eddeed76b6e3b6ee76bdadd4db5b5a856ebdf9caed5ba9def59d6b6bbd7beed765bdbbb6ddddd6ddbbdd555af6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m46 : {n : Nat // e46 = n} := by
  have h : e46 = e46 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e47 := tape.bill axis 1008296 173046 (P m46.1) 317 281104 0xbaedbdf4ddb6adb6bacf7fbbb5df5debbddebbad76b6bd5a937775db57b576edb6ddd6adddbb7753775dbbbdbdd77bab7b6d3aedfbdcd76dbd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m47 : {n : Nat // e47 = n} := by
  have h : e47 = e47 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e48 := tape.bill axis 1008296 281104 (P m47.1) 336 447722 0xeddbb6ebb5b5eddbb6bba55e97aef77b76b5daef5eb56fbb55db7775deeecd74ededef6eb6bad57772ddf6ebbbbaf776fbaf75bbedbebdebdee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m48 : {n : Nat // e48 = n} := by
  have h : e48 = e48 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e49 := tape.bill axis 1008296 447722 (P m48.1) 333 583114 0xeeaeeebd7676d7aef6dbfb95eedded3dbab6d2edb6bab57bb5de5bdd3b7b76daebaeeeb5f5af7d5db6ebf6eef5bb6eb77b6f6eddbbd9dde9bba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m49 : {n : Nat // e49 = n} := by
  have h : e49 = e49 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e50 := tape.bill axis 1008296 583114 (P m49.1) 333 11999 0x576d6ebbb5bf776cedddb7b76db6bb6fb5eadddaf6b6f6ddbeeedb5db3b5ed6afbb56f6ef6deddb5ddb5dd6f56bdb6dddbb6d777b76d6d6f5ea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m50 : {n : Nat // e50 = n} := by
  have h : e50 = e50 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e51 := tape.bill axis 1008296 11999 (P m50.1) 334 206806 0x57d577577775ddacaf776b6ce6dfb776dadbddddf6f76f6ef6f776eebb76ab77bbbb776b76dbdb6eadf4db5b3776b5df6f6db6b76f5bed96abb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m51 : {n : Nat // e51 = n} := by
  have h : e51 = e51 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e52 := tape.bill axis 1008296 206806 (P m51.1) 336 236737 0x5b63bbd7b6b56dbb6abadb6ddbddd1b6bb96eeaf777b6d5fb76eb77db6bded56b6d6edddbbdbeb55d7b6f7adbbbb5eeeaeeb55f66dd6cf5776f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m52 : {n : Nat // e52 = n} := by
  have h : e52 = e52 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e53 := tape.bill axis 1008296 236737 (P m52.1) 331 172073 0x55addb5deaeab6ddb5d6ddd5db6ed4debedabdf6b6f2eb6b77d576dd3bdb6ebb9bd56fdadd6eddd77bdbaddddb6f77a96bf58eebbbbdeb6bbb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m53 : {n : Nat // e53 = n} := by
  have h : e53 = e53 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e54 := tape.bill axis 1008296 172073 (P m53.1) 268 124991 0xbb75756ead6fdaeebb7bdedbdadbb74ddebb3db5abf45b43ad3b5dbaf6d5db6eee5ad6fb6dd777db6bbb76ddbeeabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m54 : {n : Nat // e54 = n} := by
  have h : e54 = e54 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f26 := Tape.Logged.note
  (Tape.paid_next m45.2 (by decide +kernel)
  (Tape.paid_next m46.2 (by decide +kernel)
  (Tape.paid_next m47.2 (by decide +kernel)
  (Tape.paid_next m48.2 (by decide +kernel)
  (Tape.paid_next m49.2 (by decide +kernel)
  (Tape.paid_next m50.2 (by decide +kernel)
  (Tape.paid_next m51.2 (by decide +kernel)
  (Tape.paid_next m52.2 (by decide +kernel)
  (Tape.paid_next m53.2 (by decide +kernel)
  (Tape.paid_stop m54.2 (by decide +kernel)))))))))))

def e55 := tape.bill axis 1008296 124991 (sectionQ pool 309 13) 224 391017 0x3aefbefdfbffffffb7b77aaaafbffffffbdeb5a96fffbffff7ded6b7fbfff7fffddddbb5fbffdffffbefdaddabefffbfff5f7def5fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m55 : {n : Nat // e55 = n} := by
  have h : e55 = e55 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f27 := Tape.Logged.note
  (Tape.paid_stop m55.2 (by decide +kernel))

def e56 := tape.bill axis 1008296 391017 (sectionQ pool 322 12) 207 370697 0xfffdfffef7beb4aafbffeffffbb7b5bf7ffddfffbf7efad55bffe9fffedbf7b6b7dffeeffffbefdeed77bffddfffbdfddad7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m56 : {n : Nat // e56 = n} := by
  have h : e56 = e56 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f28 := Tape.Logged.note
  (Tape.paid_stop m56.2 (by decide +kernel))

def e57 := tape.bill axis 1008296 370697 (sectionQ pool 334 12) 238 339640 0x1ffeefffd7bfaadfeeffeefffef6eb5ad3afff6fbfef77d6b5bedfff6fdfff7bf6d556efffbb9ffefbf7dad6aafafff77dffafbdfd6db6d6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m57 : {n : Nat // e57 = n} := by
  have h : e57 = e57 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f29 := Tape.Logged.note
  (Tape.paid_stop m57.2 (by decide +kernel))

def e58 := tape.bill axis 1008296 339640 (sectionQ pool 346 15) 183 903818 0xff7dbdff7bdfdd7bdfbbf7dfbbb3f6bbefb7df7f7defeedefbeb7df7efdf7d97baf5befbb6ef5e9bfbeff7defd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m58 : {n : Nat // e58 = n} := by
  have h : e58 = e58 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f30 := Tape.Logged.note
  (Tape.paid_stop m58.2 (by decide +kernel))

def e59 := tape.bill axis 1008296 903818 (sectionQ pool 361 24) 272 851685 0xd6f5e97f7ddddf95dd75b6fdfdefbedaed5ab6baedfef7dfdad5ab6adb556dfdefbb6b4bed556b52ad7556af3b96aaddaaaeb1aaaeaaabf7f7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m59 : {n : Nat // e59 = n} := by
  have h : e59 = e59 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e60 := tape.bill axis 1008296 851685 (P m59.1) 9 791200 0xd555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m60 : {n : Nat // e60 = n} := by
  have h : e60 = e60 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f31 := Tape.Logged.note
  (Tape.paid_next m59.2 (by decide +kernel)
  (Tape.paid_stop m60.2 (by decide +kernel)))

def e61 := tape.bill axis 1008296 791200 (sectionQ pool 385 15) 308 921186 0xd56b5ad55555aaf6ef6aaedb5ab5db5aaad5adf7dfbbb7b5ad7daaaedbb5555555defdf56adaaa5b695aaaaaafdd6bf7776fdadadd6af5ab6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m61 : {n : Nat // e61 = n} := by
  have h : e61 = e61 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e62 := tape.bill axis 1008296 921186 (P m61.1) 110 702757 0x1abdf7ab5bedb6b75def6dabab56bef7dddbaad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m62 : {n : Nat // e62 = n} := by
  have h : e62 = e62 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f32 := Tape.Logged.note
  (Tape.paid_next m61.2 (by decide +kernel)
  (Tape.paid_stop m62.2 (by decide +kernel)))

def e63 := tape.bill axis 1008296 702757 (sectionQ pool 400 12) 316 811847 0xd6adeb6e95b7556b5ef7776fdad5b5b75b6dd55579f7da6bcdb6b606555656b5bdbbdb6beb56d56ed75a56c55df7dedadafdb6d6d6ddb55dd6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m63 : {n : Nat // e63 = n} := by
  have h : e63 = e63 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e64 := tape.bill axis 1008296 811847 (P m63.1) 101 547531 0x6bfefbf777dfdab569556aad56b7bdf6bbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m64 : {n : Nat // e64 = n} := by
  have h : e64 = e64 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f33 := Tape.Logged.note
  (Tape.paid_next m63.2 (by decide +kernel)
  (Tape.paid_stop m64.2 (by decide +kernel)))

def e65 := tape.bill axis 1008296 547531 (sectionQ pool 412 12) 318 66804 0x6b1575dde96db75aabdfbb9ddf76db6d6eadd6bdd6d5bbdef7aabe95aadaad6f76daabefbf5afd56b5b777b7576ab6afbef5ad55d16d5db6eb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m65 : {n : Nat // e65 = n} := by
  have h : e65 = e65 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e66 := tape.bill axis 1008296 66804 (P m65.1) 122 581610 0x5d76d5b7bddbb6dd6eab6dbdaadeb756b5fdf7ead7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m66 : {n : Nat // e66 = n} := by
  have h : e66 = e66 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f34 := Tape.Logged.note
  (Tape.paid_next m65.2 (by decide +kernel)
  (Tape.paid_stop m66.2 (by decide +kernel)))

def e67 := tape.bill axis 1008296 581610 (sectionQ pool 424 12) 319 910354 0xd5adeadaadeaed6dafbeedd5df6b6d5d5b336bb6d6d6f7bb5ab7aab5bd5b557bddb6d6ff7efdad5daaadead56af36d58befefdadafd56ad6bb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m67 : {n : Nat // e67 = n} := by
  have h : e67 = e67 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e68 := tape.bill axis 1008296 910354 (P m67.1) 124 936074 0x76adddabb5fbafab5b7d15eaf56dad7b6b696eef55abd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m68 : {n : Nat // e68 = n} := by
  have h : e68 = e68 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f35 := Tape.Logged.note
  (Tape.paid_next m67.2 (by decide +kernel)
  (Tape.paid_stop m68.2 (by decide +kernel)))

def e69 := tape.bill axis 1008296 936074 (sectionQ pool 436 12) 312 487707 0x556b75af5aefb5ab57bf7b77776dcdb75bd5bad77b5ab57efdfdbb5adfb2ddaad756a9adb6b6dedff6db6a6ded45bad6e36fdfefaaaad7d55ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m69 : {n : Nat // e69 = n} := by
  have h : e69 = e69 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e70 := tape.bill axis 1008296 487707 (P m69.1) 139 288798 0x2eee9b6dedd6ec5ef7d5556af6db6b69ed6ddeb56b4f6f555555d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m70 : {n : Nat // e70 = n} := by
  have h : e70 = e70 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f36 := Tape.Logged.note
  (Tape.paid_next m69.2 (by decide +kernel)
  (Tape.paid_stop m70.2 (by decide +kernel)))

def e71 := tape.bill axis 1008296 288798 (sectionQ pool 448 17) 318 301821 0x76ac6ed8bb6b7ad5ad7dfbbb6d555555f56ddb56b46bbbbb5b6d7efefbeddb76c6ed75ef6ab5adefbbdb76ab6ddb6a7db56d77ff56d969bdb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m71 : {n : Nat // e71 = n} := by
  have h : e71 = e71 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e72 := tape.bill axis 1008296 301821 (P m71.1) 125 502095 0x5bedadb5baed6db6fab6ddb6f7baebb1d6bb6fbf6aaafd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m72 : {n : Nat // e72 = n} := by
  have h : e72 = e72 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f37 := Tape.Logged.note
  (Tape.paid_next m71.2 (by decide +kernel)
  (Tape.paid_stop m72.2 (by decide +kernel)))

def e73 := tape.bill axis 1008296 502095 (sectionQ pool 465 21) 324 467693 0x6ddee36ddb5edddecd6d2fbfda2abdaab75765977bb2361df7f7b52faa9b5b5eeb76eedbaac5dedadbeab6da5eeed4765edb5dbef5bdbd5fb5d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m73 : {n : Nat // e73 = n} := by
  have h : e73 = e73 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e74 := tape.bill axis 1008296 467693 (P m73.1) 161 794306 0xaeebbd76dbb6d7b5bf7eff7eebadd56eba1dd76dbb75ab1bf7f555d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m74 : {n : Nat // e74 = n} := by
  have h : e74 = e74 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f38 := Tape.Logged.note
  (Tape.paid_next m73.2 (by decide +kernel)
  (Tape.paid_stop m74.2 (by decide +kernel)))

def e75 := tape.bill axis 1008296 794306 (sectionQ pool 486 12) 321 900617 0x6aad76adaeddedb5b6bfbfdfaaab75ddb76d65d6bad5b2deaaaaaaaaf56dfbaed6eebaaadf55ad6fdfef6d57aeb5daddab77b7dd6db6ffeaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m75 : {n : Nat // e75 = n} := by
  have h : e75 = e75 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e76 := tape.bill axis 1008296 900617 (P m75.1) 211 909624 0xaaaf76efdafacdeebb4bb7b7bb6b6f9f56bb8eadddbeaadef5ad755555555eaaaaaaaf76d6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m76 : {n : Nat // e76 = n} := by
  have h : e76 = e76 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f39 := Tape.Logged.note
  (Tape.paid_next m75.2 (by decide +kernel)
  (Tape.paid_stop m76.2 (by decide +kernel)))

def e77 := tape.bill axis 1008296 909624 (sectionQ pool 498 12) 316 197216 0xadcb6edddb7b76bb5ad7d5555555edb6fdd755bb7aabbdeab5d5555555755555556eed7caddb6cdddbb97bed9b5bb76f5555555bed5f75d8ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m77 : {n : Nat // e77 = n} := by
  have h : e77 = e77 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e78 := tape.bill axis 1008296 197216 (P m77.1) 245 881824 0x5d6dddf6ed96a0003f7f76dab575dadd6edb6ef76db76fcf5eb6f75d6bbb7ab5bbb6d355555556fbfbbad6fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m78 : {n : Nat // e78 = n} := by
  have h : e78 = e78 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f40 := Tape.Logged.note
  (Tape.paid_next m77.2 (by decide +kernel)
  (Tape.paid_stop m78.2 (by decide +kernel)))

def e79 := tape.bill axis 1008296 881824 (sectionQ pool 510 12) 336 201453 0xb6ed7777dedb6efbbbbb56fdfdbaaafad75aeddeaadddddbb57ef6c03fbaf5addeedb2bbdb755dbf7fbbbb75bb569eedb6fdd76d7b7dfdefbeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m79 : {n : Nat // e79 = n} := by
  have h : e79 = e79 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e80 := tape.bill axis 1008296 201453 (P m79.1) 184 334098 0x57abdbd6d369edadb735555555ed6aaaaaf76f35ee96de9db57add6cdb7f7edb55d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m80 : {n : Nat // e80 = n} := by
  have h : e80 = e80 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f41 := Tape.Logged.note
  (Tape.paid_next m79.2 (by decide +kernel)
  (Tape.paid_stop m80.2 (by decide +kernel)))

def e81 := tape.bill axis 1008296 334098 (sectionQ pool 522 12) 320 225222 0xd76eedd77b577bb6db6aaaaaaaf555555bf55df5aeadbbd6ed5b776dddaaaaaab7db5aaaabf6af5aecd76db76dbdbb5d5bfbf6b27f7adf76bba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m81 : {n : Nat // e81 = n} := by
  have h : e81 = e81 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e82 := tape.bill axis 1008296 225222 (P m81.1) 264 249155 0x7bb776eed5bb5555555aaaaaabed6dbeb5bb6d75add777bbb6d5fb5b6dbf56edd6eef6badf6daf2baaaaaafaaaaaaf5ad55 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m82 : {n : Nat // e82 = n} := by
  have h : e82 = e82 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f42 := Tape.Logged.note
  (Tape.paid_next m81.2 (by decide +kernel)
  (Tape.paid_stop m82.2 (by decide +kernel)))

def e83 := tape.bill axis 1008296 249155 (sectionQ pool 534 14) 313 324686 0xed6ad6f6cbd77eeb5dd756daaabaaaaaaed6aeafeaddd6eddeeddaf5d96ed6f7fbd576d6f6bbb6f6bb5846d6db5abf6eaaaaaaaaaf6dab376f6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m83 : {n : Nat // e83 = n} := by
  have h : e83 = e83 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e84 := tape.bill axis 1008296 324686 (P m83.1) 301 13053 0x175b77dedbbbdefefefab5bbb6eefaeeeddab7776ed6b6dadfb6b5ab5d7ed5b5ded7afb6d6edbb75dbfff56eeb6eecedb5deed6d76d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m84 : {n : Nat // e84 = n} := by
  have h : e84 = e84 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f43 := Tape.Logged.note
  (Tape.paid_next m83.2 (by decide +kernel)
  (Tape.paid_stop m84.2 (by decide +kernel)))

def e85 := tape.bill axis 1008296 13053 (sectionQ pool 548 24) 319 665306 0xaaaaafdaaab756ef6ddb6edb73ab2f6edd55555fb555bd6eb77b6d376d76f75eddbb55555f7ab57abf7beeeb6dedadbbb69756fddb6efab7574 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m85 : {n : Nat // e85 = n} := by
  have h : e85 = e85 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e86 := tape.bill axis 1008296 665306 (P m85.1) 231 206221 0x1b6dddb7adbb6eedf9aeddbb7aeddeb6bb5cec6eeb7aab5ad6dadfb6aeadb7bb4dd7bb6db555557eed5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m86 : {n : Nat // e86 = n} := by
  have h : e86 = e86 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f44 := Tape.Logged.note
  (Tape.paid_next m85.2 (by decide +kernel)
  (Tape.paid_stop m86.2 (by decide +kernel)))

def e87 := tape.bill axis 1008296 206221 (sectionQ pool 572 14) 332 258865 0x77b777b77bad7abb76ded6db5b6d5d2afd43bdb75ef576b7d75bb7bfed9efeacbdb75eef7b7ddb6ddb5f555ad6f7ab6f777bb7bbbb7bbddabdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m87 : {n : Nat // e87 = n} := by
  have h : e87 = e87 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e88 := tape.bill axis 1008296 258865 (P m87.1) 301 338547 0x5ddffebbbf56deddd577bddeedb2cdaeaaab2f7df5b7babddbbbbddefb3bb6ed77ff75fab6eddd6f7bdbddeedb76df555addf7755c true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m88 : {n : Nat // e88 = n} := by
  have h : e88 = e88 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f45 := Tape.Logged.note
  (Tape.paid_next m87.2 (by decide +kernel)
  (Tape.paid_stop m88.2 (by decide +kernel)))

def e89 := tape.bill axis 1008296 338547 (sectionQ pool 586 14) 333 1001466 0x576bb6ef6dedef7ad7776f5aab5f5d4f5b757b6dbbbad6eeeadaadfff3d57aaddddd6eeebdb6dd56d56b6dfddeadeeeddddef6f6e5bbbf7b6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m89 : {n : Nat // e89 = n} := by
  have h : e89 = e89 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e90 := tape.bill axis 1008296 1001466 (P m89.1) 305 945731 0x36d5ad57ab6b376eef777776ef7bde1adb55557f76f7a9b52bdb7daedddbebbb6e5555bbb77f5bbdb776f7bbef6deebbb76fbffedab5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m90 : {n : Nat // e90 = n} := by
  have h : e90 = e90 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f46 := Tape.Logged.note
  (Tape.paid_next m89.2 (by decide +kernel)
  (Tape.paid_stop m90.2 (by decide +kernel)))

def e91 := tape.bill axis 1008296 945731 (sectionQ pool 600 14) 331 701965 0x8b777553bb5dbedef5db7b5556f6bbbb6edb5eef75eedddaebbb7bbb7ffddbb6ab77776ed46b6b7512d7ad6db5bdbadfab6eeeeeef7bd7bdeed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m91 : {n : Nat // e91 = n} := by
  have h : e91 = e91 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e92 := tape.bill axis 1008296 701965 (P m91.1) 316 910599 0x6edbaaaaabadab7eadb9edb56f76fbbdbddab7b5ad57b5ab5777777add7b6def755f776aad6bdb6ddf437676d77af75b75d56d56aaf5aabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m92 : {n : Nat // e92 = n} := by
  have h : e92 = e92 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f47 := Tape.Logged.note
  (Tape.paid_next m91.2 (by decide +kernel)
  (Tape.paid_stop m92.2 (by decide +kernel)))

def e93 := tape.bill axis 1008296 910599 (sectionQ pool 614 14) 335 140976 0xd53bbbb6f76bddf36dd5beb555d7557dab7777777bdd7d9ed5b6f7aad6afad55beb68efb6eeef76fb7db77abbb6db6d7b6ebadff5dd9dddeabb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m93 : {n : Nat // e93 = n} := by
  have h : e93 = e93 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e94 := tape.bill axis 1008296 140976 (P m93.1) 322 435168 0xbedef7bb7bbb5d55555aaaad5eaabddddefadbbd6ef6b5aab7f55557edddadefbbaed9ddeeeeedb5555555ad6aafb576ddef77bdeef76debbde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m94 : {n : Nat // e94 = n} := by
  have h : e94 = e94 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e95 := tape.bill axis 1008296 435168 (P m94.1) 31 185645 0x6eeeddbb6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m95 : {n : Nat // e95 = n} := by
  have h : e95 = e95 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f48 := Tape.Logged.note
  (Tape.paid_next m93.2 (by decide +kernel)
  (Tape.paid_next m94.2 (by decide +kernel)
  (Tape.paid_stop m95.2 (by decide +kernel))))

def e96 := tape.bill axis 1008296 185645 (sectionQ pool 628 9) 342 675595 0xceef7beef7777d5b7aedbdb5d5572d6ddefbeceeedbbdddbdae9ad7db6ef7bb77dedbbbbbbdbbbbbbdb7d1b77776eefbb97576eeebb7beddb2d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m96 : {n : Nat // e96 = n} := by
  have h : e96 = e96 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e97 := tape.bill axis 1008296 675595 (P m96.1) 5 2615 0xaffffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m97 : {n : Nat // e97 = n} := by
  have h : e97 = e97 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f49 := Tape.Logged.note
  (Tape.paid_next m96.2 (by decide +kernel)
  (Tape.paid_stop m97.2 (by decide +kernel)))

def e98 := tape.bill axis 1008296 2615 (sectionQ pool 637 1) 360 1314 0x359fbbb6d7bdb6ded6afdf55b5afda6baf5addb7badab7bedafb7ab7ac5b5ad5f6d55edd6b76daad5defed77ef7dedbd7777df1ebd6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m98 : {n : Nat // e98 = n} := by
  have h : e98 = e98 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e99 := tape.bill axis 1008296 1314 (P m98.1) 339 120147 0x5bd5daeee7b6dddbdbefbb7bbddbeb55bb5af5777bb7eef6f5ef6f46db7bbeaf5dcdeef6ebbedf56db777bb8fb7bb7dedbb5edebb6deeef76eb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m99 : {n : Nat // e99 = n} := by
  have h : e99 = e99 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e100 := tape.bill axis 1008296 120147 (P m99.1) 325 152684 0x5ef5ed77aef7fff5baddefbb6ddb5eeeeedeeeaaad6b54efb77bbdfb77b7dd16f6ef4db6db754b6ef7abb7bd7bbedb75d5ad55ead6ef7ef5b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m100 : {n : Nat // e100 = n} := by
  have h : e100 = e100 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e101 := tape.bill axis 1008296 152684 (P m100.1) 334 169698 0x57f77bbddddd5ad5fad56ee7deb76ed7edecedeeebaad5aedbbddbbbdaf6f7a5b77baab6b55bbbbbbbbddbecefb77757d6b6aed9bdbb6d775de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m101 : {n : Nat // e101 = n} := by
  have h : e101 = e101 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e102 := tape.bill axis 1008296 169698 (P m101.1) 338 804492 0xbdeddddb5b7eb76d56f77777bdefb6baeeb5adbbb77bdb6edaf6eddd76d6b6edae95bdadefba7757bdef6dddbbbaeaaab75d9b7ddb66bb7dddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m102 : {n : Nat // e102 = n} := by
  have h : e102 = e102 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e103 := tape.bill axis 1008296 804492 (P m102.1) 345 1769 0xddb6dddd2abbb6fbb7775ddfbbddded6f7af5baeef7bb7775dbef77bbb5bb6ed6dddeeeeddb1ddeef7ddededbb55f77d6f7bb76ebbb775bb6ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m103 : {n : Nat // e103 = n} := by
  have h : e103 = e103 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e104 := tape.bill axis 1008296 1769 (P m103.1) 344 284882 0x5b6db7b6b7bdbdbbbbddeef7baddbbabdeb76f76baeef7daef6eeeeef5bddfd69defb6acde9bddfbdbb7576ed6eb77beedb6b776ef77b575edb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m104 : {n : Nat // e104 = n} := by
  have h : e104 = e104 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e105 := tape.bill axis 1008296 284882 (P m104.1) 348 134582 0x56ef7ddb6d6ddbd6ddadb6fdb71bdefbb6daededbbdedbaddddb76bb7deee7d9cef6eddbb776fadbd975bdefb3b776fbbed6ddbbbbdd7a5bbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m105 : {n : Nat // e105 = n} := by
  have h : e105 = e105 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e106 := tape.bill axis 1008296 134582 (P m105.1) 351 933290 0xbaeef6def7def7aef76ddb5e56db577bbdefbdeeb775d776bdab577b76f7d9ef7bbdb6db7776ef2dd776df6dbbb7775bb77b6e75ebaeedbb7ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m106 : {n : Nat // e106 = n} := by
  have h : e106 = e106 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e107 := tape.bill axis 1008296 933290 (P m106.1) 304 96042 0x36fbdbb6dbaebdb5afd77aedbbb67777b7bdf7abb77ab6bd96f6edd7777bdef7dd376ddcf7bb75db7bbef6ddeedeefb5aef6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m107 : {n : Nat // e107 = n} := by
  have h : e107 = e107 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f50 := Tape.Logged.note
  (Tape.paid_next m98.2 (by decide +kernel)
  (Tape.paid_next m99.2 (by decide +kernel)
  (Tape.paid_next m100.2 (by decide +kernel)
  (Tape.paid_next m101.2 (by decide +kernel)
  (Tape.paid_next m102.2 (by decide +kernel)
  (Tape.paid_next m103.2 (by decide +kernel)
  (Tape.paid_next m104.2 (by decide +kernel)
  (Tape.paid_next m105.2 (by decide +kernel)
  (Tape.paid_next m106.2 (by decide +kernel)
  (Tape.paid_stop m107.2 (by decide +kernel)))))))))))

def e108 := tape.bill axis 1008296 96042 (sectionQ pool 638 13) 235 153428 0x73bdeeeedf7fffffdefb77adaff7ffffbecf57bfddfffbdf6deb7fbfddfffbddefbad6beff6fff73b9b775fdffdefffbf7efbedd9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m108 : {n : Nat // e108 = n} := by
  have h : e108 = e108 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f51 := Tape.Logged.note
  (Tape.paid_stop m108.2 (by decide +kernel))

def e109 := tape.bill axis 1008296 153428 (sectionQ pool 651 13) 260 612167 0xff75bfefefbefbb67bdfeeb7f9ef6fab555eff75bfefefbdf6ded5fbfdeb7fef7efdeb76dfbfef76ffdf757bacbb7eff7d76fefbdf7b5adf7fb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m109 : {n : Nat // e109 = n} := by
  have h : e109 = e109 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e110 := tape.bill axis 1008296 612167 (P m109.1) 5 32755 0xd6dfd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m110 : {n : Nat // e110 = n} := by
  have h : e110 = e110 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f52 := Tape.Logged.note
  (Tape.paid_next m109.2 (by decide +kernel)
  (Tape.paid_stop m110.2 (by decide +kernel)))

def e111 := tape.bill axis 1008296 32755 (sectionQ pool 664 14) 279 962293 0x1f7def5d6b7dffd77bb7f7efbf7d6ab5efebeddafbbefdfbf555ad7faeddafafdf7efaad6b5dfd756d7dbfeff7f7effefdbdb7bbaafddef77bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m111 : {n : Nat // e111 = n} := by
  have h : e111 = e111 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e112 := tape.bill axis 1008296 962293 (P m111.1) 27 996908 0xbc55ed57ad6fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m112 : {n : Nat // e112 = n} := by
  have h : e112 = e112 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f53 := Tape.Logged.note
  (Tape.paid_next m111.2 (by decide +kernel)
  (Tape.paid_stop m112.2 (by decide +kernel)))

def e113 := tape.bill axis 1008296 996908 (sectionQ pool 678 25) 291 788183 0xaaa2b556aaad7ef7deaaad5baaaaab5fdf7efad569aab5b5562f7efbfadaadb55aaaadafdf7e555555faada2ab56d568df77b556dafad5aabb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m113 : {n : Nat // e113 = n} := by
  have h : e113 = e113 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e114 := tape.bill axis 1008296 788183 (P m113.1) 77 25398 0xadaadd5defaaaad7adad6aab5ad5bb9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m114 : {n : Nat // e114 = n} := by
  have h : e114 = e114 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f54 := Tape.Logged.note
  (Tape.paid_next m113.2 (by decide +kernel)
  (Tape.paid_stop m114.2 (by decide +kernel)))

def e115 := tape.bill axis 1008296 25398 (sectionQ pool 703 27) 307 702229 0x7def55aabd56add775ad55756ee6ddbb7f5ad5bb76bad556dbf7efdaabebad5ad575b5a8dbfbbdd6abadaaab9aadb6b55f6fdddaf6d555775ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m115 : {n : Nat // e115 = n} := by
  have h : e115 = e115 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e116 := tape.bill axis 1008296 702229 (P m115.1) 100 666813 0x2dab75ef7d75afd35b6d55ba5ab56bf6fbaed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m116 : {n : Nat // e116 = n} := by
  have h : e116 = e116 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f55 := Tape.Logged.note
  (Tape.paid_next m115.2 (by decide +kernel)
  (Tape.paid_stop m116.2 (by decide +kernel)))

def e117 := tape.bill axis 1008296 666813 (sectionQ pool 730 20) 321 592558 0x6dad775b6a35ab75f7deadbd5b6dad555d5b76dfbdef6b5fad6ab5deb5aaaaf6fdf79dedb7ab56d95ad55ad75df7f7bbdbb7555aeb5aeb76ec6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m117 : {n : Nat // e117 = n} := by
  have h : e117 = e117 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e118 := tape.bill axis 1008296 592558 (P m117.1) 137 21350 0xaa9aff77db6feb6adbb555bad474fdef6ed96b6baaab4adb69 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m118 : {n : Nat // e118 = n} := by
  have h : e118 = e118 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f56 := Tape.Logged.note
  (Tape.paid_next m117.2 (by decide +kernel)
  (Tape.paid_stop m118.2 (by decide +kernel)))

def e119 := tape.bill axis 1008296 21350 (sectionQ pool 750 14) 344 314600 0xfdf7bddef46bb6daab776b4b6efdbdef6dead6b76f6d596b575efdfefd6dbd5b6d763bbbb5db76b6f7beed5554d76dd6eab74b5efef6f76bfd5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m119 : {n : Nat // e119 = n} := by
  have h : e119 = e119 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e120 := tape.bill axis 1008296 314600 (P m119.1) 188 19600 0xb55adb6d6eddaadfefbddead7fdb6aaebb756d6e9bdbdef6d6b5bb6eaad6d5bad6a9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m120 : {n : Nat // e120 = n} := by
  have h : e120 = e120 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f57 := Tape.Logged.note
  (Tape.paid_next m119.2 (by decide +kernel)
  (Tape.paid_stop m120.2 (by decide +kernel)))

def e121 := tape.bill axis 1008296 19600 (sectionQ pool 764 14) 342 291612 0x7bf7efadfac6dd6bbab5ad6dd2feffbfbb7ead6dbbbbcab6b575bbddebdd7bb7578f7b6ddb6d5afdfdf6bbdc6dd4d96eb1edadbb5edb76bbfad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m121 : {n : Nat // e121 = n} := by
  have h : e121 = e121 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e122 := tape.bill axis 1008296 291612 (P m121.1) 224 16920 0x55aeedaddbed6b6eaaaaaaaaaf5b55555557f7dad57d6d5add5eb756b6d3df7dd6b7ad56db776d6d96aed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m122 : {n : Nat // e122 = n} := by
  have h : e122 = e122 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f58 := Tape.Logged.note
  (Tape.paid_next m121.2 (by decide +kernel)
  (Tape.paid_stop m122.2 (by decide +kernel)))

def e123 := tape.bill axis 1008296 16920 (sectionQ pool 778 14) 331 273117 0x7f555555555fbf555f6db6d6edef6dbdbad36bedb6b555555ef6a57eddb5afbbba957b6dadaf5fbdd6b6ebb75b5b63b6f6db5eefeff7f5b5bd2 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m123 : {n : Nat // e123 = n} := by
  have h : e123 = e123 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e124 := tape.bill axis 1008296 273117 (P m123.1) 270 15768 0x2ab776db4f6eb6bdbdf7ad6df556b65bb77775ddbb5fbbf5d6aaaedaeaf56dbbad96adbbbb6b5b6bb6b6bab6ddbb6eeed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m124 : {n : Nat // e124 = n} := by
  have h : e124 = e124 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f59 := Tape.Logged.note
  (Tape.paid_next m123.2 (by decide +kernel)
  (Tape.paid_stop m124.2 (by decide +kernel)))

def e125 := tape.bill axis 1008296 15768 (sectionQ pool 792 16) 305 15437 0xaaaaaaabeaaaaaaabd55555557d4b76dfd6d5adababbb6ad5555556d5fbf7f56b6beb56b756eedf75badd7bfbdad557456b6b6edd95ddaedfdf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m125 : {n : Nat // e125 = n} := by
  have h : e125 = e125 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e126 := tape.bill axis 1008296 15437 (P m125.1) 315 194574 0xbf6d6aabd6adaed5db7addd6f5f7ded55557d55adaadeddd7757b7f7dfd55555aeef5dd8f75f5bbdbb6dbbbbfbbebb56dd7aabbb5bb5a555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m126 : {n : Nat // e126 = n} := by
  have h : e126 = e126 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e127 := tape.bill axis 1008296 194574 (P m126.1) 2 798585 0xd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m127 : {n : Nat // e127 = n} := by
  have h : e127 = e127 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f60 := Tape.Logged.note
  (Tape.paid_next m125.2 (by decide +kernel)
  (Tape.paid_next m126.2 (by decide +kernel)
  (Tape.paid_stop m127.2 (by decide +kernel))))

def e128 := tape.bill axis 1008296 798585 (sectionQ pool 808 28) 313 1002118 0xd575edb6bb7bdd6dd9bef6ad6b5fdaaebbb776ef6d36b65555556b6fe154a4addbadbbaf6f75bbaecebbaad6fb55d7bb6d76dedb6aeefaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m128 : {n : Nat // e128 = n} := by
  have h : e128 = e128 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e129 := tape.bill axis 1008296 1002118 (P m128.1) 306 146080 0xaf6b55d5b76daedadbbbdd4ed5555553d6d6db6db6fdb6aeaaedbdddeecbdb6ddad55555579adad6db5bf6ddbd155b6f6edb7b6bbaed55555ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m129 : {n : Nat // e129 = n} := by
  have h : e129 = e129 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e130 := tape.bill axis 1008296 146080 (P m129.1) 41 791064 0xedb6b5555dbadf8 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m130 : {n : Nat // e130 = n} := by
  have h : e130 = e130 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f61 := Tape.Logged.note
  (Tape.paid_next m128.2 (by decide +kernel)
  (Tape.paid_next m129.2 (by decide +kernel)
  (Tape.paid_stop m130.2 (by decide +kernel))))

def e131 := tape.bill axis 1008296 791064 (sectionQ pool 836 28) 315 110071 0xaaeeeef76db6daeebbbeaaaaaabedbb5b5566eef6edb7bb5bd6d5555557f79d5b6fd55ddddeddb6d9aeeb76b6db6b55ab5ab5b6d3add55dec77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m131 : {n : Nat // e131 = n} := by
  have h : e131 = e131 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e132 := tape.bill axis 1008296 110071 (P m131.1) 317 211863 0xbb6dbb7b76ddb6dad5557aaaaaaaddb7aab7777bbb76d76b7ad3ef7aaef557777755ddeeb5b5eb5adb6b6f5aab55576eebdb57bbddaacededb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m132 : {n : Nat // e132 = n} := by
  have h : e132 = e132 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e133 := tape.bill axis 1008296 211863 (P m132.1) 59 736009 0xbadad5555f5555557bb55f5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m133 : {n : Nat // e133 = n} := by
  have h : e133 = e133 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f62 := Tape.Logged.note
  (Tape.paid_next m131.2 (by decide +kernel)
  (Tape.paid_next m132.2 (by decide +kernel)
  (Tape.paid_stop m133.2 (by decide +kernel))))

def e134 := tape.bill axis 1008296 736009 (sectionQ pool 864 19) 323 10746 0x55776dd5bbbeead5aead6b6d6bf5555557efedfb6af76ed54eeeadeadfdfd75f57addb7b67b775bb6ba5edb6db6d6bdb6db5ab5ed6d6db6d775 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m134 : {n : Nat // e134 = n} := by
  have h : e134 = e134 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e135 := tape.bill axis 1008296 10746 (P m134.1) 331 75879 0xaabad6dddd5d76d7ba8eb6f77b6df55bbbdedddb6b76ed75555adb5db6aaaafbeb6d7db776ddddebb5ef1daf75b6db5ad5f2aaaaafdedf776ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m135 : {n : Nat // e135 = n} := by
  have h : e135 = e135 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e136 := tape.bill axis 1008296 75879 (P m135.1) 94 535898 0x575df6baeb76f6aad6ad6f5555adb5b955d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m136 : {n : Nat // e136 = n} := by
  have h : e136 = e136 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f63 := Tape.Logged.note
  (Tape.paid_next m134.2 (by decide +kernel)
  (Tape.paid_next m135.2 (by decide +kernel)
  (Tape.paid_stop m136.2 (by decide +kernel))))

def e137 := tape.bill axis 1008296 535898 (sectionQ pool 883 14) 318 245660 0x576aedba7bb7bede9b6aaaad6bbffeeab5feaaaebb7bded7a9d6db555555aaaaaadbdbb675b7bddb79b6eedd2eb555ab575ad6db5bd37d5f5db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m137 : {n : Nat // e137 = n} := by
  have h : e137 = e137 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e138 := tape.bill axis 1008296 245660 (P m137.1) 314 233977 0x573bb7776ef5bb9777ad5555fb55555ddedf46dddbbb775bda5b679bfff7fff7775ad9b6deeedef6ef6eef5b75b6db5add55ad6ddb6af5b6ded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m138 : {n : Nat // e138 = n} := by
  have h : e138 = e138 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e139 := tape.bill axis 1008296 233977 (P m138.1) 94 327732 0x2ddbbbb6ddb56aab5adbed6aaabf76edbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m139 : {n : Nat // e139 = n} := by
  have h : e139 = e139 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f64 := Tape.Logged.note
  (Tape.paid_next m137.2 (by decide +kernel)
  (Tape.paid_next m138.2 (by decide +kernel)
  (Tape.paid_stop m139.2 (by decide +kernel))))

def e140 := tape.bill axis 1008296 327732 (sectionQ pool 897 14) 328 805205 0x76db75edefbbb7abb5eadab5aabdb6dad6bf6bb7edb6bb76efaf77777b9475aabaaf6cb76db6f75aafb76f76ef7bbf757eb6ddbad5b5557aaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m140 : {n : Nat // e140 = n} := by
  have h : e140 = e140 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e141 := tape.bill axis 1008296 805205 (P m140.1) 313 25589 0x5b5edad7f6ddb75db76bbbbeeeaddd6b6db6dbff76dadf9595db5e9dda6ecd56b6daaad6b5aabed6ded6f555dcddb5dbefdddaabff7bfffb5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m141 : {n : Nat // e141 = n} := by
  have h : e141 = e141 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e142 := tape.bill axis 1008296 25589 (P m141.1) 123 687372 0x5edbb777dbdbdddd6b5edaeb56b55f55aaabdbb5ad5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m142 : {n : Nat // e142 = n} := by
  have h : e142 = e142 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f65 := Tape.Logged.note
  (Tape.paid_next m140.2 (by decide +kernel)
  (Tape.paid_next m141.2 (by decide +kernel)
  (Tape.paid_stop m142.2 (by decide +kernel))))

def e143 := tape.bill axis 1008296 687372 (sectionQ pool 911 20) 311 26716 0xadd7b6eef6db776b7b77fefbff7f6b5b6dbd6eedddebeeedbb7dd5b6d5ad55f6d6b55f5555ad753ba6ef6fbbb775bdef6daaaaafed4b6db7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m143 : {n : Nat // e143 = n} := by
  have h : e143 = e143 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e144 := tape.bill axis 1008296 26716 (P m143.1) 337 335158 0xffffbb9bbbdef6fdfb76f76db77d9d555abfddef75bdf6f7bb6ef6db77db556b5f6db6b766eed2dedbbbdbb9eebbb76dad6b7bdd7fb6daf5ede false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m144 : {n : Nat // e144 = n} := by
  have h : e144 = e144 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e145 := tape.bill axis 1008296 335158 (P m144.1) 99 760994 0x7bddeeedbb7beeaab5bbb76ed6f7dd57d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m145 : {n : Nat // e145 = n} := by
  have h : e145 = e145 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f66 := Tape.Logged.note
  (Tape.paid_next m143.2 (by decide +kernel)
  (Tape.paid_next m144.2 (by decide +kernel)
  (Tape.paid_stop m145.2 (by decide +kernel))))

def e146 := tape.bill axis 1008296 760994 (sectionQ pool 931 14) 345 582133 0xb27776f2f7dbb77777b5b755ad6fb5b7edb6bd5dbddbdbdddf6d37ad6aaf7b75b76f775ddbededfbdbb6ef755557d6eedbd769bddb76dbbbb65 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m146 : {n : Nat // e146 = n} := by
  have h : e146 = e146 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e147 := tape.bill axis 1008296 582133 (P m146.1) 338 414240 0x1bb75556bb5db57addedeeedeeeddddbdddb6db4db6f6e1ad6eeb76e9eef6f775dddb6adb5555afb7b7bddbddf76ef6df77b6edb76ebafed55 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m147 : {n : Nat // e147 = n} := by
  have h : e147 = e147 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f67 := Tape.Logged.note
  (Tape.paid_next m146.2 (by decide +kernel)
  (Tape.paid_stop m147.2 (by decide +kernel)))

def e148 := tape.bill axis 1008296 414240 (sectionQ pool 945 14) 342 196370 0xdbbb6eb3ddb75ef6ef776b5adaedb7d6f75dfaebbedbbbde4df6b5557dbb636eb7dddd5ddaedef5d6db6db5fbeeeeb7bb76fabf7da777def6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m148 : {n : Nat // e148 = n} := by
  have h : e148 = e148 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e149 := tape.bill axis 1008296 196370 (P m148.1) 324 693082 0xbeb6ab7eeb55db6ebdddbef7bddaf755eeeb5aafbb657bbafad77bbf7bd77ebdbbaedb6dbb77bb7b5ddbb6baf7eef777bb76d9bfe6eded true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m149 : {n : Nat // e149 = n} := by
  have h : e149 = e149 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f68 := Tape.Logged.note
  (Tape.paid_next m148.2 (by decide +kernel)
  (Tape.paid_stop m149.2 (by decide +kernel)))

def e150 := tape.bill axis 1008296 693082 (sectionQ pool 959 12) 335 186593 0xb6fb7776fddd76dd7a76d7556f75ade577b6def6bebdeeedf76ddbb5ab7ab6dabbbb6fbbbb6f775dd5f5b5aabead5feddbb7aededb6f7bbbbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m150 : {n : Nat // e150 = n} := by
  have h : e150 = e150 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e151 := tape.bill axis 1008296 186593 (P m150.1) 206 46221 0xb5ad6b3b7757efedddbedddeeaeafbddd6eeeed7f6deedd5ded6b6bdfbdbabb5ad6d9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m151 : {n : Nat // e151 = n} := by
  have h : e151 = e151 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f69 := Tape.Logged.note
  (Tape.paid_next m150.2 (by decide +kernel)
  (Tape.paid_stop m151.2 (by decide +kernel)))

def e152 := tape.bill axis 1008296 46221 (sectionQ pool 971 1) 333 157349 0x7b5bb6ef7bef7b7defd9defbbb76bbb4ef7beef6efdd7df7bbb9b567ddeebedbddf6f56f75555556b7eb7bd7af6dbb3dbef57b76fff73aedded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m152 : {n : Nat // e152 = n} := by
  have h : e152 = e152 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e153 := tape.bill axis 1008296 157349 (P m152.1) 342 62567 0xbeed75dbeef6efb56a6b5b6daeedb3b9fbdbbdf7edeeb6dadb5b7defb7b577d6f76bf6b7db5aeaaded776eef7deef76efb6ef6dddaeb6beddf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m153 : {n : Nat // e153 = n} := by
  have h : e153 = e153 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e154 := tape.bill axis 1008296 62567 (P m153.1) 345 171689 0xbbd7beedbddbdfbbeef56dd5edf4bdbedeee6eddbaaddab5b6daeeddef7bddbbbbeddbdbbbb6deb7753b5dddb7dfb76f777bdb3f5deebb76f7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m154 : {n : Nat // e154 = n} := by
  have h : e154 = e154 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e155 := tape.bill axis 1008296 171689 (P m154.1) 357 169650 0xf5777dbb775bbf7755f7dbafbed7dd3df6bdf6f7b7b99a5d5f97b77addbefb3b7ebdef76baaabc6eef776d7df5dfbdd7bdafdeebd6b7b5dedd3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m155 : {n : Nat // e155 = n} := by
  have h : e155 = e155 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e156 := tape.bill axis 1008296 169650 (P m155.1) 296 2540 0x2bbbaaaefb67b6f6edf7aeeeeaf6f776eedee6db76fbdcd9dd3bdb77ddddfdf5db6ddedaabdf7adbbb77bf76cf7f7bdaee9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m156 : {n : Nat // e156 = n} := by
  have h : e156 = e156 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f70 := Tape.Logged.note
  (Tape.paid_next m152.2 (by decide +kernel)
  (Tape.paid_next m153.2 (by decide +kernel)
  (Tape.paid_next m154.2 (by decide +kernel)
  (Tape.paid_next m155.2 (by decide +kernel)
  (Tape.paid_stop m156.2 (by decide +kernel))))))

def e157 := tape.bill axis 1008296 2540 (sectionQ pool 972 30) 360 81 0x3356fbbbfcd7b6efbafad7eb77d6dfdb6beeed7dedaf7babd76dceef7df7bc96db6bbdffff73ab5bfb5b6dfdf76d6f55b7e6dff7bed6f67b6bf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m157 : {n : Nat // e157 = n} := by
  have h : e157 = e157 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e158 := tape.bill axis 1008296 81 (P m157.1) 284 654152 0x17bededbdbb5fdef6bdb7deeef6b557eeffffbf7efdfb63dab5ad7db7fffeed6dfbdbfffefbfbfdefefdddaaafdb7ffbefdefbbb7ab5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m158 : {n : Nat // e158 = n} := by
  have h : e158 = e158 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f71 := Tape.Logged.note
  (Tape.paid_next m157.2 (by decide +kernel)
  (Tape.paid_stop m158.2 (by decide +kernel)))

def e159 := tape.bill axis 1008296 654152 (sectionQ pool 1002 21) 309 754783 0xdbffdf7f7eedf77ed6edbb77ffdf7df7577badb6fbdbfffbeeff7cff7f7fefef6fb72df7f7dddfbf7f7efbdfb5eeaef6fbfdf7bbfdf7efdefdf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m159 : {n : Nat // e159 = n} := by
  have h : e159 = e159 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e160 := tape.bill axis 1008296 754783 (P m159.1) 262 238106 0x6cfbef7baef75bef77bfdb5bbd55555aaaae5555555556aaaaab6aabeaaaaaaaaafaaaaaaaaabeaaaaaaaaafeb6dadb6b5aabfaaaad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m160 : {n : Nat // e160 = n} := by
  have h : e160 = e160 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f72 := Tape.Logged.note
  (Tape.paid_next m159.2 (by decide +kernel)
  (Tape.paid_stop m160.2 (by decide +kernel)))

def e161 := tape.bill axis 1008296 238106 (sectionQ pool 1023 22) 286 848346 0x5bdd7bb6bdbeaaaaaaaabadad6b6b5aad55555556bd555ad6d6b6f6b5aaaaaabdf7ab5ad57b6d7b555eadaeaefb6db6db552b6ad6ed75757eaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m161 : {n : Nat // e161 = n} := by
  have h : e161 = e161 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e162 := tape.bill axis 1008296 848346 (P m161.1) 278 866843 0x555555ad55ab5adadb56db5b6d6b55aaaaad55adab556b5b5b6beeeed55d5addaead55beb7bfffeaaaaaaaf55555556b5555557555556b5aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m162 : {n : Nat // e162 = n} := by
  have h : e162 = e162 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e163 := tape.bill axis 1008296 866843 (P m162.1) 268 865480 0x56b6b775b7daab6dedbadd5db7dfffbd5555556dffff7fff7bfffeffffb5b5d5d76d7d55b56dbf555555abfaaaaaaaf55555adbfd555555baaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m163 : {n : Nat // e163 = n} := by
  have h : e163 = e163 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e164 := tape.bill axis 1008296 865480 (P m163.1) 98 11687 0x56b6d7d56b5ad56fbbaaaaebaaedbd6aadbb5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m164 : {n : Nat // e164 = n} := by
  have h : e164 = e164 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f73 := Tape.Logged.note
  (Tape.paid_next m161.2 (by decide +kernel)
  (Tape.paid_next m162.2 (by decide +kernel)
  (Tape.paid_next m163.2 (by decide +kernel)
  (Tape.paid_stop m164.2 (by decide +kernel)))))

def e165 := tape.bill axis 1008296 11687 (sectionQ pool 1045 20) 272 688897 0xaaaad6af555555afd5556b5af5555555faaaaad6beaaaad6d7edbef5adeaedbadeaebbeffffcaaaaaabbffffdffffdffffdffffaef57eaedbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m165 : {n : Nat // e165 = n} := by
  have h : e165 = e165 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e166 := tape.bill axis 1008296 688897 (P m165.1) 289 874566 0xb776dd6b777fffb6db6db6db7e9ffffeffffeffffefffffb36b7bedb77b6ebdadb5b6f6b5ab556f6db5b6db575ad6d6db6f6db5b6db5db5adb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m166 : {n : Nat // e166 = n} := by
  have h : e166 = e166 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e167 := tape.bill axis 1008296 874566 (P m166.1) 313 464213 0xd35db6db6d6b6aaab6d6bd5ad6db5bdb555556f56aaaabaaaab5adf55ad6b57e76f7fd1d6dd75c6eeb6a7b6db6ddbbeebaeaab5b6db6db75f56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m167 : {n : Nat // e167 = n} := by
  have h : e167 = e167 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e168 := tape.bill axis 1008296 464213 (P m167.1) 312 262731 0xb556fdaaaaabdb76eddb6fbef77757eaebdd5adb7b5bb6fdaaab57ad6db74ef76eddbb6eeffffbfff555557d775b2b5badaed7b2b57eb5b6dab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m168 : {n : Nat // e168 = n} := by
  have h : e168 = e168 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e169 := tape.bill axis 1008296 262731 (P m168.1) 132 585329 0x3d6aaad7556b5afdb6db5abf5adb6b6fd6b6dad7ddab6b7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m169 : {n : Nat // e169 = n} := by
  have h : e169 = e169 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f74 := Tape.Logged.note
  (Tape.paid_next m165.2 (by decide +kernel)
  (Tape.paid_next m166.2 (by decide +kernel)
  (Tape.paid_next m167.2 (by decide +kernel)
  (Tape.paid_next m168.2 (by decide +kernel)
  (Tape.paid_stop m169.2 (by decide +kernel))))))

def e170 := tape.bill axis 1008296 585329 (sectionQ pool 1065 13) 322 743967 0x56dbcb6ddaf55abdb6ddbbb76feddbb76b5fdddddbb5aff7fffb4eddbbb77fbfff77bb777da5b7b5d6f6eb6f76f96b555bd556b57f6b6d557d5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m170 : {n : Nat // e170 = n} := by
  have h : e170 = e170 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e171 := tape.bill axis 1008296 743967 (P m170.1) 322 139584 0xad6b5fdaab6b5feaab5adeeb5bbed6eeaebb6edda3d9bfaaab5b7edb6dad6eb6dadb6fad6b6dbbed555abeb6db6eddf6db5aeb5d776dddbad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m171 : {n : Nat // e171 = n} := by
  have h : e171 = e171 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e172 := tape.bill axis 1008296 139584 (P m171.1) 312 984565 0xbd77eaaaaafd555b57f55b5aafd55b557d5ad557ab5ad57adb76eaf6b76ddbbbbd76c76efaab5b6ded6aaadf6d6aaafdaab5adeaab5b6fb6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m172 : {n : Nat // e172 = n} := by
  have h : e172 = e172 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e173 := tape.bill axis 1008296 984565 (P m172.1) 248 9319 0x1ad7d6b5b55f6b5d99b8f74c6bd6fd6b555b5aaaadad6aab7aad6aaf56b5ad756b5aabaaaaabed6b4aedba77badd7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m173 : {n : Nat // e173 = n} := by
  have h : e173 = e173 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f75 := Tape.Logged.note
  (Tape.paid_next m170.2 (by decide +kernel)
  (Tape.paid_next m171.2 (by decide +kernel)
  (Tape.paid_next m172.2 (by decide +kernel)
  (Tape.paid_stop m173.2 (by decide +kernel)))))

def e174 := tape.bill axis 1008296 9319 (sectionQ pool 1078 21) 314 800138 0xaaad4deb5aaabeaaaad5b69b6db755ad6d7b76edb5af6eddb76b5eb6edddb75aafed2dbbab6b55faaad56eb5ad6b75ad6b576b5ad5ad6b555d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m174 : {n : Nat // e174 = n} := by
  have h : e174 = e174 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e175 := tape.bill axis 1008296 800138 (P m174.1) 315 436700 0x5ad6aaabeef76ddb7ab6fdd776efaaab5b7b5ad56daad6b5afdad6ab5ad555aeb5556d55ddf76d6f6fbad6ef7aaaaeb7b4d5936ef5db5aeb556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m175 : {n : Nat // e175 = n} := by
  have h : e175 = e175 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e176 := tape.bill axis 1008296 436700 (P m175.1) 314 782010 0xa7ebaaab7ad6b6dbb5adb6df6cb6db6f76db5f53d3bbadbb6fbdb77bbaaab57ad56abb5aad5eab56aaab557b57adbbb6efb76ee9b6edaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m176 : {n : Nat // e176 = n} := by
  have h : e176 = e176 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e177 := tape.bill axis 1008296 782010 (P m176.1) 125 8415 0xb55aaaaab5ad6b56ab56ad5b6f7bd2ef74f557dddbbdbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m177 : {n : Nat // e177 = n} := by
  have h : e177 = e177 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f76 := Tape.Logged.note
  (Tape.paid_next m174.2 (by decide +kernel)
  (Tape.paid_next m175.2 (by decide +kernel)
  (Tape.paid_next m176.2 (by decide +kernel)
  (Tape.paid_stop m177.2 (by decide +kernel)))))

def a0 := [R m0.1,R m1.1,R m2.1,R m3.1,R m4.1]

def b0 := (U a0).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c0 : {n : Nat // b0 = n} := by
  have h : b0 = b0 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g0 := Sparse.Dispatch.restored c0.2 (by decide +kernel)

def a1 := [R m5.1,R m7.1,R m6.1,R m9.1,R m8.1,R m11.1,R m10.1]

def b1 := (U a1).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c1 : {n : Nat // b1 = n} := by
  have h : b1 = b1 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g1 := Sparse.Dispatch.restored c1.2 (by decide +kernel)

def a2 := [R m13.1,R m12.1,R m15.1,R m14.1,R m17.1,R m16.1,R m19.1]

def b2 := (U a2).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c2 : {n : Nat // b2 = n} := by
  have h : b2 = b2 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g2 := Sparse.Dispatch.restored c2.2 (by decide +kernel)

def a3 := [R m18.1,R m21.1,R m20.1,R m23.1,R m22.1,R m25.1]

def b3 := (U a3).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c3 : {n : Nat // b3 = n} := by
  have h : b3 = b3 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g3 := Sparse.Dispatch.restored c3.2 (by decide +kernel)

def a4 := [R m24.1,R m27.1,R m26.1,R m29.1,R m28.1,R m31.1]

def b4 := (U a4).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c4 : {n : Nat // b4 = n} := by
  have h : b4 = b4 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g4 := Sparse.Dispatch.restored c4.2 (by decide +kernel)

def a5 := [R m30.1,R m33.1,R m32.1,R m35.1,R m34.1,R m37.1]

def b5 := (U a5).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c5 : {n : Nat // b5 = n} := by
  have h : b5 = b5 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g5 := Sparse.Dispatch.restored c5.2 (by decide +kernel)

def a6 := [R m36.1,R m39.1,R m38.1,R m41.1,R m40.1]

def b6 := (U a6).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c6 : {n : Nat // b6 = n} := by
  have h : b6 = b6 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g6 := Sparse.Dispatch.restored c6.2 (by decide +kernel)

def a7 := [R m43.1,R m42.1,R m44.1,R m54.1,R m53.1]

def b7 := (U a7).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c7 : {n : Nat // b7 = n} := by
  have h : b7 = b7 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g7 := Sparse.Dispatch.restored c7.2 (by decide +kernel)

def a8 := [R m52.1,R m51.1,R m50.1,R m49.1]

def b8 := (U a8).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c8 : {n : Nat // b8 = n} := by
  have h : b8 = b8 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g8 := Sparse.Dispatch.restored c8.2 (by decide +kernel)

def a9 := [R m48.1,R m47.1,R m46.1,R m45.1]

def b9 := (U a9).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c9 : {n : Nat // b9 = n} := by
  have h : b9 = b9 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g9 := Sparse.Dispatch.restored c9.2 (by decide +kernel)

def a10 := [R m55.1,R m56.1,R m57.1,R m58.1,R m60.1]

def b10 := (U a10).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c10 : {n : Nat // b10 = n} := by
  have h : b10 = b10 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g10 := Sparse.Dispatch.restored c10.2 (by decide +kernel)

def a11 := [R m59.1,R m62.1,R m61.1,R m64.1,R m63.1,R m66.1]

def b11 := (U a11).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c11 : {n : Nat // b11 = n} := by
  have h : b11 = b11 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g11 := Sparse.Dispatch.restored c11.2 (by decide +kernel)

def a12 := [R m65.1,R m68.1,R m67.1,R m70.1,R m69.1,R m72.1]

def b12 := (U a12).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c12 : {n : Nat // b12 = n} := by
  have h : b12 = b12 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g12 := Sparse.Dispatch.restored c12.2 (by decide +kernel)

def a13 := [R m71.1,R m74.1,R m73.1,R m76.1,R m75.1]

def b13 := (U a13).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c13 : {n : Nat // b13 = n} := by
  have h : b13 = b13 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g13 := Sparse.Dispatch.restored c13.2 (by decide +kernel)

def a14 := [R m78.1,R m77.1,R m80.1,R m79.1,R m82.1]

def b14 := (U a14).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c14 : {n : Nat // b14 = n} := by
  have h : b14 = b14 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g14 := Sparse.Dispatch.restored c14.2 (by decide +kernel)

def a15 := [R m81.1,R m84.1,R m83.1,R m86.1]

def b15 := (U a15).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c15 : {n : Nat // b15 = n} := by
  have h : b15 = b15 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g15 := Sparse.Dispatch.restored c15.2 (by decide +kernel)

def a16 := [R m85.1,R m88.1,R m87.1,R m90.1]

def b16 := (U a16).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c16 : {n : Nat // b16 = n} := by
  have h : b16 = b16 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g16 := Sparse.Dispatch.restored c16.2 (by decide +kernel)

def a17 := [R m89.1,R m92.1,R m91.1,R m95.1,R m94.1]

def b17 := (U a17).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c17 : {n : Nat // b17 = n} := by
  have h : b17 = b17 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g17 := Sparse.Dispatch.restored c17.2 (by decide +kernel)

def a18 := [R m93.1,R m97.1,R m96.1,R m107.1,R m106.1]

def b18 := (U a18).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c18 : {n : Nat // b18 = n} := by
  have h : b18 = b18 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g18 := Sparse.Dispatch.restored c18.2 (by decide +kernel)

def a19 := [R m105.1,R m104.1,R m103.1,R m102.1]

def b19 := (U a19).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c19 : {n : Nat // b19 = n} := by
  have h : b19 = b19 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g19 := Sparse.Dispatch.restored c19.2 (by decide +kernel)

def a20 := [R m101.1,R m100.1,R m99.1,R m98.1]

def b20 := (U a20).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c20 : {n : Nat // b20 = n} := by
  have h : b20 = b20 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g20 := Sparse.Dispatch.restored c20.2 (by decide +kernel)

def a21 := [R m108.1,R m110.1,R m109.1,R m112.1,R m111.1,R m114.1,R m113.1]

def b21 := (U a21).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c21 : {n : Nat // b21 = n} := by
  have h : b21 = b21 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g21 := Sparse.Dispatch.restored c21.2 (by decide +kernel)

def a22 := [R m116.1,R m115.1,R m118.1,R m117.1,R m120.1,R m119.1]

def b22 := (U a22).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c22 : {n : Nat // b22 = n} := by
  have h : b22 = b22 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g22 := Sparse.Dispatch.restored c22.2 (by decide +kernel)

def a23 := [R m122.1,R m121.1,R m124.1,R m123.1,R m127.1]

def b23 := (U a23).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c23 : {n : Nat // b23 = n} := by
  have h : b23 = b23 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g23 := Sparse.Dispatch.restored c23.2 (by decide +kernel)

def a24 := [R m126.1,R m125.1,R m130.1,R m129.1,R m128.1,R m133.1]

def b24 := (U a24).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c24 : {n : Nat // b24 = n} := by
  have h : b24 = b24 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g24 := Sparse.Dispatch.restored c24.2 (by decide +kernel)

def a25 := [R m132.1,R m131.1,R m136.1,R m135.1,R m134.1]

def b25 := (U a25).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c25 : {n : Nat // b25 = n} := by
  have h : b25 = b25 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g25 := Sparse.Dispatch.restored c25.2 (by decide +kernel)

def a26 := [R m139.1,R m138.1,R m137.1,R m142.1,R m141.1]

def b26 := (U a26).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c26 : {n : Nat // b26 = n} := by
  have h : b26 = b26 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g26 := Sparse.Dispatch.restored c26.2 (by decide +kernel)

def a27 := [R m140.1,R m145.1,R m144.1,R m143.1,R m147.1]

def b27 := (U a27).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c27 : {n : Nat // b27 = n} := by
  have h : b27 = b27 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g27 := Sparse.Dispatch.restored c27.2 (by decide +kernel)

def a28 := [R m146.1,R m149.1,R m148.1,R m151.1,R m150.1]

def b28 := (U a28).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c28 : {n : Nat // b28 = n} := by
  have h : b28 = b28 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g28 := Sparse.Dispatch.restored c28.2 (by decide +kernel)

def a29 := [R m156.1,R m155.1,R m154.1,R m153.1]

def b29 := (U a29).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c29 : {n : Nat // b29 = n} := by
  have h : b29 = b29 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g29 := Sparse.Dispatch.restored c29.2 (by decide +kernel)

def a30 := [R m152.1,R m158.1,R m157.1,R m160.1]

def b30 := (U a30).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c30 : {n : Nat // b30 = n} := by
  have h : b30 = b30 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g30 := Sparse.Dispatch.restored c30.2 (by decide +kernel)

def a31 := [R m159.1,R m164.1,R m163.1,R m162.1,R m161.1]

def b31 := (U a31).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c31 : {n : Nat // b31 = n} := by
  have h : b31 = b31 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g31 := Sparse.Dispatch.restored c31.2 (by decide +kernel)

def a32 := [R m169.1,R m168.1,R m167.1,R m166.1,R m165.1]

def b32 := (U a32).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c32 : {n : Nat // b32 = n} := by
  have h : b32 = b32 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g32 := Sparse.Dispatch.restored c32.2 (by decide +kernel)

def a33 := [R m173.1,R m172.1,R m171.1,R m170.1,R m177.1]

def b33 := (U a33).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c33 : {n : Nat // b33 = n} := by
  have h : b33 = b33 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g33 := Sparse.Dispatch.restored c33.2 (by decide +kernel)

def a34 := [R m176.1,R m175.1,R m174.1]

def b34 := (U a34).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c34 : {n : Nat // b34 = n} := by
  have h : b34 = b34 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g34 := Sparse.Dispatch.restored c34.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg0 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f0 f1) (Tape.Folder.link f2 f3)) (Tape.Folder.link (Tape.Folder.link f4 f5) (Tape.Folder.link f6 (Tape.Folder.link f7 f8)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f9 f10) (Tape.Folder.link f11 (Tape.Folder.link f12 f13))) (Tape.Folder.link (Tape.Folder.link f14 f15) (Tape.Folder.link f16 (Tape.Folder.link f17 f18))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f19 f20) (Tape.Folder.link f21 f22)) (Tape.Folder.link (Tape.Folder.link f23 f24) (Tape.Folder.link f25 (Tape.Folder.link f26 f27)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f28 f29) (Tape.Folder.link f30 (Tape.Folder.link f31 f32))) (Tape.Folder.link (Tape.Folder.link f33 f34) (Tape.Folder.link f35 (Tape.Folder.link f36 f37)))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f38 f39) (Tape.Folder.link f40 f41)) (Tape.Folder.link (Tape.Folder.link f42 f43) (Tape.Folder.link f44 (Tape.Folder.link f45 f46)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f47 f48) (Tape.Folder.link f49 (Tape.Folder.link f50 f51))) (Tape.Folder.link (Tape.Folder.link f52 f53) (Tape.Folder.link f54 (Tape.Folder.link f55 f56))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f57 f58) (Tape.Folder.link f59 (Tape.Folder.link f60 f61))) (Tape.Folder.link (Tape.Folder.link f62 f63) (Tape.Folder.link f64 (Tape.Folder.link f65 f66)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f67 f68) (Tape.Folder.link f69 (Tape.Folder.link f70 f71))) (Tape.Folder.link (Tape.Folder.link f72 f73) (Tape.Folder.link f74 (Tape.Folder.link f75 f76)))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered0 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g0 g1) (TotalsOf.link g2 g3)) (TotalsOf.link (TotalsOf.link g4 g5) (TotalsOf.link g6 g7))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g8 g9) (TotalsOf.link g10 g11)) (TotalsOf.link (TotalsOf.link g12 g13) (TotalsOf.link g14 (TotalsOf.link g15 g16))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g17 g18) (TotalsOf.link g19 g20)) (TotalsOf.link (TotalsOf.link g21 g22) (TotalsOf.link g23 (TotalsOf.link g24 g25)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g26 g27) (TotalsOf.link g28 g29)) (TotalsOf.link (TotalsOf.link g30 g31) (TotalsOf.link g32 (TotalsOf.link g33 g34))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total0 : TotalsOf leg0.logs := gathered0

def checkpoint0 := total0.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache0 : {n : Nat // checkpoint0 = n} := by
  have h : checkpoint0 = checkpoint0 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net0 := total0.cache cache0.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
