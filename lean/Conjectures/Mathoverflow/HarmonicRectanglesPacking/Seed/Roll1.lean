import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e178 := tape.bill axis 1008296 8415 (sectionQ pool 1099 16) 333 975551 0x56edb5b76db4eddbbb76dad555ad5ead6db6f7aad7db5adbbadd7edaadf6dbb7776fa76b76edbdad555ed696dae6db569af7fddb6b6dbaaaaba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m178 : {n : Nat // e178 = n} := by
  have h : e178 = e178 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e179 := tape.bill axis 1008296 975551 (P m178.1) 339 648525 0x55577ab56b7ddedd5fb776f5b7bdf7b73b6ebbd6ad6deaad57d6ad57ead6b5fad556fb6eabbaeefbb77b6f6fdbb7adefdaad6d6d55aded556da false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m179 : {n : Nat // e179 = n} := by
  have h : e179 = e179 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e180 := tape.bill axis 1008296 648525 (P m179.1) 336 402940 0x5ad6bd5adabf5ebb6d4b7775f77dddb75dd5adb5ddaaabadb6d57b6b5abf6edb56beab5f66fb75b6eb77dedbedbd36db6be555b6cb5add6eab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m180 : {n : Nat // e180 = n} := by
  have h : e180 = e180 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e181 := tape.bill axis 1008296 402940 (P m180.1) 223 259160 0x176f2d6a4d6db75bdb6ef76df5de9edbbbb77dbb6d55cb5adbb5bb6abd55adb6b5bb7eb5eb5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m181 : {n : Nat // e181 = n} := by
  have h : e181 = e181 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f77 := Tape.Logged.note
  (Tape.paid_next m178.2 (by decide +kernel)
  (Tape.paid_next m179.2 (by decide +kernel)
  (Tape.paid_next m180.2 (by decide +kernel)
  (Tape.paid_stop m181.2 (by decide +kernel)))))

def e182 := tape.bill axis 1008296 259160 (sectionQ pool 1115 14) 341 25510 0xedbedf2eedddbeeafbdefb5addb76eaaaabaeab6dd6b55da96e9eeb6efcaddf76badebf7b6ebbdddddedefddb6dbbfb5ad6fbdba76eff5bb76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m182 : {n : Nat // e182 = n} := by
  have h : e182 = e182 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e183 := tape.bill axis 1008296 25510 (P m182.1) 335 397775 0xfd5adb6daeeaeaddbdeb73ddfb6b5afedad6bfab6db7d56b5f6dab5ed6edeebda6bdaaebeddeb7bcdf6b5aefb6d55fd75a97d56b6fab6ddbf75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m183 : {n : Nat // e183 = n} := by
  have h : e183 = e183 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e184 := tape.bill axis 1008296 397775 (P m183.1) 334 9136 0x56b7ddbed6edeeed6bd5b6dfad6eddf7b7b6dbf6b55bdad6af6cddbb7ea9365d77defd7baefeddededb6edf5ab5bdb56aeb5b5bd6ad6df6ad57 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m184 : {n : Nat // e184 = n} := by
  have h : e184 = e184 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e185 := tape.bill axis 1008296 9136 (P m184.1) 162 309720 0x5ad5aaafdbbbebbbbb765db5b6fd6b55eb6b57b55adf56b56add36f7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m185 : {n : Nat // e185 = n} := by
  have h : e185 = e185 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f78 := Tape.Logged.note
  (Tape.paid_next m182.2 (by decide +kernel)
  (Tape.paid_next m183.2 (by decide +kernel)
  (Tape.paid_next m184.2 (by decide +kernel)
  (Tape.paid_stop m185.2 (by decide +kernel)))))

def e186 := tape.bill axis 1008296 309720 (sectionQ pool 1129 23) 345 625532 0xb7b5efbaededdeedbdb7a96ed7b6dadbddbdbdb7b76777af6eaedb7b5ddbad795bdbd6a97d55575b55beaadabd5ab6fb56abfdcbddbdded977d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m186 : {n : Nat // e186 = n} := by
  have h : e186 = e186 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e187 := tape.bill axis 1008296 625532 (P m186.1) 348 28040 0xef6edbef77ef6eedddfb76ecdea8dedbb6fbedf6b5b77ab5abfaadb6f5b6b6fded2d57b57776f76bbf6fb6efb6fed6b7b75aded7ad4b6f75ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m187 : {n : Nat // e187 = n} := by
  have h : e187 = e187 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e188 := tape.bill axis 1008296 28040 (P m187.1) 321 481763 0x3edab77bbbddf6cdef6f7776f7ef77d6b5afedb6b5eddb6ebad6b5fb5bad9eddedd5eedf6ddaef77ad6b5f6b6b6f6d6b6fb6ab6eedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m188 : {n : Nat // e188 = n} := by
  have h : e188 = e188 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f79 := Tape.Logged.note
  (Tape.paid_next m186.2 (by decide +kernel)
  (Tape.paid_next m187.2 (by decide +kernel)
  (Tape.paid_stop m188.2 (by decide +kernel))))

def e189 := tape.bill axis 1008296 481763 (sectionQ pool 1152 28) 351 864317 0xd9676edadddeeef7bbdd5ad5bd6b5b7fbab56edf66eddddfeddf6edbed9b5bdb6bddebed6b55e6dbdbd5ebfff5774c96fe76b6dbbbab3af77bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m189 : {n : Nat // e189 = n} := by
  have h : e189 = e189 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e190 := tape.bill axis 1008296 864317 (P m189.1) 350 15720 0x6f5b7def7f5ab77feb5aefead6bfb5d6bfb9b5eedddeeabbecedbdbbbdf7dfd6aaedb5adfad6d6df5adadefbafbbdab6eeedbeeeef6ef76b55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m190 : {n : Nat // e190 = n} := by
  have h : e190 = e190 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e191 := tape.bill axis 1008296 15720 (P m190.1) 347 5802 0xbd6edd6b77b76b57f6ad6abebaeeddbddeedbbafadfdbb35f77775aeed75aaeeddbb56eb6db55bad7db6edb777befb7bdddef77ab56df5b5b7f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m191 : {n : Nat // e191 = n} := by
  have h : e191 = e191 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e192 := tape.bill axis 1008296 5802 (P m191.1) 48 531314 0xadb57b5b5bfbeaad5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m192 : {n : Nat // e192 = n} := by
  have h : e192 = e192 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f80 := Tape.Logged.note
  (Tape.paid_next m189.2 (by decide +kernel)
  (Tape.paid_next m190.2 (by decide +kernel)
  (Tape.paid_next m191.2 (by decide +kernel)
  (Tape.paid_stop m192.2 (by decide +kernel)))))

def e193 := tape.bill axis 1008296 531314 (sectionQ pool 1180 28) 341 5676 0xdb7b6eedddf5dddbbddf76eeeef6b5ae6b5afaebabd5dd576bad6ebbbb7bafbaf55abed56bfaad5f6ad5fbefbbbbbdeeeef6eeeea6fededbad7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m193 : {n : Nat // e193 = n} := by
  have h : e193 = e193 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e194 := tape.bill axis 1008296 5676 (P m193.1) 352 86138 0xa9b6dd6addf5d56bdbbb5b6eebef74bdd7dd9b57bbefad6edfb6edd5eeed5bbed6df6eddeaedddef6fab77dbddb35fbddddbf5ad7dbbdeb76ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m194 : {n : Nat // e194 = n} := by
  have h : e194 = e194 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e195 := tape.bill axis 1008296 86138 (P m194.1) 248 500330 0x71eeeeefb5bdbbdbefbbed56d56deaabefbeddbeebbb76ef6dddec6f7d7edaa7edbadf9b76df7ddabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m195 : {n : Nat // e195 = n} := by
  have h : e195 = e195 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f81 := Tape.Logged.note
  (Tape.paid_next m193.2 (by decide +kernel)
  (Tape.paid_next m194.2 (by decide +kernel)
  (Tape.paid_stop m195.2 (by decide +kernel))))

def e196 := tape.bill axis 1008296 500330 (sectionQ pool 1208 29) 356 4419 0xb4f77b7dbbdddbb6f7defb7b7756edb5adb7b7bf5b7beeeeedf7abbbdeefef9b5abdedddddddbadd6d55f5bbdeededdafb7b7bbbbdf56d7daab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m196 : {n : Nat // e196 = n} := by
  have h : e196 = e196 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e197 := tape.bill axis 1008296 4419 (P m196.1) 356 250561 0x576d77b5b75bbbbad6befb7ef7bb3efb6d6efdbb6df76ddddaabbeb7bb6defb7bdbdbdefb6bf6b66ebdbb7eb7777bf5bba75dae7ebbb6bbf6f7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m197 : {n : Nat // e197 = n} := by
  have h : e197 = e197 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e198 := tape.bill axis 1008296 250561 (P m197.1) 247 267264 0xbb777eedef5dad5e97cddbbb77bdbbdb6ef7beef5a6db76edf6b6b7bbabf6e9aff6adbebf7aaabd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m198 : {n : Nat // e198 = n} := by
  have h : e198 = e198 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f82 := Tape.Logged.note
  (Tape.paid_next m196.2 (by decide +kernel)
  (Tape.paid_next m197.2 (by decide +kernel)
  (Tape.paid_stop m198.2 (by decide +kernel))))

def e199 := tape.bill axis 1008296 267264 (sectionQ pool 1237 14) 360 560154 0x75edd7b6af7bbbd7bdbef5d6bd7775bbddd7dbdd6bf177dd9bb7bddef775df7beddbbbf6ad6fdeefbafdf6b6d76eef6b73f6f75f76efbeeeed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m199 : {n : Nat // e199 = n} := by
  have h : e199 = e199 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e200 := tape.bill axis 1008296 560154 (P m199.1) 360 588332 0x2daddb4b5bdb6b57ddad5557d6efdbd75efbeedddef7ef7f7bbb557edddd57f7bbdd57ad55fd76f75dbdebbbddef7bb7b6ed6dbdadb5adaf6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m200 : {n : Nat // e200 = n} := by
  have h : e200 = e200 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e201 := tape.bill axis 1008296 588332 (P m200.1) 314 68865 0xdbbd9dbb6eef6f754eeeddbfab6b6fd6edd7d6d3afeeededaf76eef6edef7bddefbbdf73bdad6dddab6f5edeaf77762d7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m201 : {n : Nat // e201 = n} := by
  have h : e201 = e201 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f83 := Tape.Logged.note
  (Tape.paid_next m199.2 (by decide +kernel)
  (Tape.paid_next m200.2 (by decide +kernel)
  (Tape.paid_stop m201.2 (by decide +kernel))))

def e202 := tape.bill axis 1008296 68865 (sectionQ pool 1251 22) 353 22919 0xf6f7df7edeedeef6f5ebf7eebb755db5ae9dab75556b5b5cdef7def7bf7f775bddef7bfadd5aaded7b3bbb5ef7ddf76f5ddddb6aafab5adb6fd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m202 : {n : Nat // e202 = n} := by
  have h : e202 = e202 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e203 := tape.bill axis 1008296 22919 (P m202.1) 350 769729 0xbbdbbeef777b776f7bbbdfb7ddbb55f7bbbdddd5b5fdb77bbb7badbd7f7bdeedefeb6bebabf75557fbb6edd5eeedbf5bdef7db75b5bba7b76f5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m203 : {n : Nat // e203 = n} := by
  have h : e203 = e203 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e204 := tape.bill axis 1008296 769729 (P m203.1) 177 413015 0x6db7b5b6f6bef7eedf576ef77bddf7baeefbdf77776dfbdebddb6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m204 : {n : Nat // e204 = n} := by
  have h : e204 = e204 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f84 := Tape.Logged.note
  (Tape.paid_next m202.2 (by decide +kernel)
  (Tape.paid_next m203.2 (by decide +kernel)
  (Tape.paid_stop m204.2 (by decide +kernel))))

def e205 := tape.bill axis 1008296 413015 (sectionQ pool 1273 23) 360 605971 0x2defbd9df77bab7df77bddf6ef70fdedddc77bbd6bdfbbdddeefb635dfaddf7edfadb557bdedb7bf775b77dbbbb76f7eed77badf6d5f7de6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m205 : {n : Nat // e205 = n} := by
  have h : e205 = e205 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e206 := tape.bill axis 1008296 605971 (P m205.1) 360 304453 0x12d6fbd5fb5b6db65a6b5f7777deaefbbbdeefdd7bedefbbadaebd5af7aeefbbef7df7b777dfaefbfb7eedb7f6b6f7b77dbeebbaef7befb6dba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m206 : {n : Nat // e206 = n} := by
  have h : e206 = e206 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e207 := tape.bill axis 1008296 304453 (P m206.1) 235 414697 0x5ddeefebdeebef77bbedfb7b6f7e8fb6d6deeb57f6dedbbbbdddf77ef77dbdf7bab5fded555d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m207 : {n : Nat // e207 = n} := by
  have h : e207 = e207 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f85 := Tape.Logged.note
  (Tape.paid_next m205.2 (by decide +kernel)
  (Tape.paid_next m206.2 (by decide +kernel)
  (Tape.paid_stop m207.2 (by decide +kernel))))

def e208 := tape.bill axis 1008296 414697 (sectionQ pool 1296 34) 360 268762 0xbbddbb7deeddeede9f79deeb55ef6d7edbdefb75f779def7eedbef7bddf776f6b6ddeef7dddeb775eeef7deeebb77bd77edecfbeecbefbbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m208 : {n : Nat // e208 = n} := by
  have h : e208 = e208 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e209 := tape.bill axis 1008296 268762 (P m208.1) 345 329820 0x37bbbbafbdfba6b7bad6bd77bddbdf7bbbefbdbbf76eed5f75aaafddded7bbbb6bbbdbbb37bddb6dfef5ded7bbdd7eededddf7f7bdaed6fefd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m209 : {n : Nat // e209 = n} := by
  have h : e209 = e209 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f86 := Tape.Logged.note
  (Tape.paid_next m208.2 (by decide +kernel)
  (Tape.paid_stop m209.2 (by decide +kernel)))

def e210 := tape.bill axis 1008296 329820 (sectionQ pool 1330 19) 360 462947 0xedbbbbafbdeef3efdeeef7beb5aaf5d5556dedf6fb53cddef7bbbbf7d7d7bab7bbddaaf76bdd5adbdedf377defdf7ebbdbdefdb6afdef6eabe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m210 : {n : Nat // e210 = n} := by
  have h : e210 = e210 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e211 := tape.bill axis 1008296 462947 (P m210.1) 360 164056 0xefbdf7bddbbdf7bb7dfbdf7bdb6d57ddb56f5dbdf67d6dbbbdeef7bdfef6bbb76f7deefb7d7beeedbddf6f75bef76eedadf77bd55bd76b6dddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m211 : {n : Nat // e211 = n} := by
  have h : e211 = e211 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e212 := tape.bill axis 1008296 164056 (P m211.1) 182 30540 0x7ddddeddf7bdead55b6f56b6eef7deebeef7bdf7bbfbbbdded55eeb31d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m212 : {n : Nat // e212 = n} := by
  have h : e212 = e212 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f87 := Tape.Logged.note
  (Tape.paid_next m210.2 (by decide +kernel)
  (Tape.paid_next m211.2 (by decide +kernel)
  (Tape.paid_stop m212.2 (by decide +kernel))))

def e213 := tape.bill axis 1008296 30540 (sectionQ pool 1349 6) 336 29358 0xfbdfbbef7bf7af7deddddefa6bb73defefdf77befdeecf73df77effbefd7b6b57b77bdbbbefb7777df2f7efef75adad6db6bddf6fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m213 : {n : Nat // e213 = n} := by
  have h : e213 = e213 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f88 := Tape.Logged.note
  (Tape.paid_stop m213.2 (by decide +kernel))

def e214 := tape.bill axis 1008296 29358 (sectionQ pool 1355 1) 322 374756 0xf6f6beebbd5bbeefdf4eef7d555555555b6d6b55793daf7dbabb7defbbdf7bddfffffe9d776f77b7db7f7dddbbdb69b6db5aebbaef6bdefbdf5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m214 : {n : Nat // e214 = n} := by
  have h : e214 = e214 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e215 := tape.bill axis 1008296 374756 (P m214.1) 344 60926 0x77efbb77dbeab5ada6aef77bddb7bdbdeefbd76df6aaaabfaeeefddb77776f3f77abbefad6ad76ebdbd5d9ddeefbeef7befddbdad755bdafb77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m215 : {n : Nat // e215 = n} := by
  have h : e215 = e215 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e216 := tape.bill axis 1008296 60926 (P m215.1) 360 463551 0x2ddf4efb7bbedebededdb7ddeefddef6fbbdeefbef7bbfbbdd77576ef65eef7777def5deef7bbef7beeefd5df7baddf7bdebfbddfb7bef756 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m216 : {n : Nat // e216 = n} := by
  have h : e216 = e216 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e217 := tape.bill axis 1008296 463551 (P m216.1) 262 15267 0xb6bf6eedef6ebbbbddf5dddfbbdedf6ef6fbbd7defdfabefbecdf77dbaaaaf5ddeeddddeef6f7ef7bbbed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m217 : {n : Nat // e217 = n} := by
  have h : e217 = e217 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f89 := Tape.Logged.note
  (Tape.paid_next m214.2 (by decide +kernel)
  (Tape.paid_next m215.2 (by decide +kernel)
  (Tape.paid_next m216.2 (by decide +kernel)
  (Tape.paid_stop m217.2 (by decide +kernel)))))

def e218 := tape.bill axis 1008296 15267 (sectionQ pool 1356 38) 360 535691 0x75db6ddfd77d5f6eed75eef5befbb5b5fdeeeb5eeeeefbeaaabf57557eeeadb55eebbaeefdb6fde6eef6d7df7bef5def56b6addadbeb5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m218 : {n : Nat // e218 = n} := by
  have h : e218 = e218 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e219 := tape.bill axis 1008296 535691 (P m218.1) 322 134638 0xae2dbeedbbffdfffb77bf77ef7bcfdf7bdedbdef7dffeeedf7f75def76dbdefdf7ff7bdf7eefbbdcf6db9efbfbdffefbdfb7fdf7dadb6d7eb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m219 : {n : Nat // e219 = n} := by
  have h : e219 = e219 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e220 := tape.bill axis 1008296 134638 (P m219.1) 72 218029 0x17ddbfff7f7bdfbf7bdb75d6d9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m220 : {n : Nat // e220 = n} := by
  have h : e220 = e220 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f90 := Tape.Logged.note
  (Tape.paid_next m218.2 (by decide +kernel)
  (Tape.paid_next m219.2 (by decide +kernel)
  (Tape.paid_stop m220.2 (by decide +kernel))))

def e221 := tape.bill axis 1008296 218029 (sectionQ pool 1394 21) 304 441187 0xeb5b55efd5557bb7efdfdf5b5b6db76edd6ff6bab55dddaab7dddaaaaaaaaaaaaaaaaaaefbf7b5d5daabddab6d555555555555555557dfbf7f7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m221 : {n : Nat // e221 = n} := by
  have h : e221 = e221 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e222 := tape.bill axis 1008296 441187 (P m221.1) 289 1008229 0xd555555ad6db6aaaaaabeeddb5bdab7eeb5ab6b5b5aaaaaafb5abaabb56abeaaaaaaaaaaaaaaaabefeff7efbd6b5b6ddbb5db4555bbd8b5be false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m222 : {n : Nat // e222 = n} := by
  have h : e222 = e222 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e223 := tape.bill axis 1008296 1008229 (P m222.1) 263 292924 0xaaaaaaaaaabd55555555555555557b6b5aaaaaaaaaaaaaafbddedb6d7557f4aad577ad1b6daaaaaaaaaaaaaaaabaaaaaaaaaaaaaab5b7ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m223 : {n : Nat // e223 = n} := by
  have h : e223 = e223 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e224 := tape.bill axis 1008296 292924 (P m223.1) 65 315622 0x1d55555555555b5aaabf76b5ab5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m224 : {n : Nat // e224 = n} := by
  have h : e224 = e224 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f91 := Tape.Logged.note
  (Tape.paid_next m221.2 (by decide +kernel)
  (Tape.paid_next m222.2 (by decide +kernel)
  (Tape.paid_next m223.2 (by decide +kernel)
  (Tape.paid_stop m224.2 (by decide +kernel)))))

def e225 := tape.bill axis 1008296 315622 (sectionQ pool 1415 29) 301 443581 0x6dd8eb7777badd6f555555555555555577bddf6dbddaddeadae6af7bb6aadb555555555555557aaaaaaaaaaaaab56bdfbeebefbdbb6bdb6b7d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m225 : {n : Nat // e225 = n} := by
  have h : e225 = e225 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e226 := tape.bill axis 1008296 443581 (P m225.1) 304 377962 0xbb776b6bbfbfd555555555555555f7dfdeed555ed6dba6dde7bb6fb777f7fbab555555555adaeaaaaaaaaaadb5daaaaaaaaaad6ddd5dfeeeed7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m226 : {n : Nat // e226 = n} := by
  have h : e226 = e226 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e227 := tape.bill axis 1008296 377962 (P m226.1) 294 569612 0xdb75f74dbeb7d56b5b6d6b56b5aaaaaad6db5b6eaaad6d6b6db6dbad6b6b6db6db5add555556b56b6ddfffff7e75afdd7bbce3bbbdfb5bb5b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m227 : {n : Nat // e227 = n} := by
  have h : e227 = e227 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e228 := tape.bill axis 1008296 569612 (P m227.1) 244 108805 0xb6d6b56b55edb6d6b75ad555fdfffffeffffff7ffffeffffff5ad55556feddbb6dbbad5daaaaaad77fffeffffd5555b55bf76edadefdb6d8f6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m228 : {n : Nat // e228 = n} := by
  have h : e228 = e228 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e229 := tape.bill axis 1008296 108805 (P m228.1) 213 137809 0x57bdb6ef7556b5b6db7b5556a5b6f436dbb6db5bd55ad6db76eeaab5b5adbeaaad6db6deb7568ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m229 : {n : Nat // e229 = n} := by
  have h : e229 = e229 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f92 := Tape.Logged.note
  (Tape.paid_next m225.2 (by decide +kernel)
  (Tape.paid_next m226.2 (by decide +kernel)
  (Tape.paid_next m227.2 (by decide +kernel)
  (Tape.paid_next m228.2 (by decide +kernel)
  (Tape.paid_stop m229.2 (by decide +kernel))))))

def e230 := tape.bill axis 1008296 137809 (sectionQ pool 1444 30) 328 324064 0x7dddb7d6bbeadddbad6b5b6d6bbaebac6b6db56b65b6b5b5b6db6dad5534dd3b75d6db6dbb76eddaed6a76edd3fdb75fbadd777bb4f574eb777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m230 : {n : Nat // e230 = n} := by
  have h : e230 = e230 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e231 := tape.bill axis 1008296 324064 (P m230.1) 327 362148 0xb6fb77eefbb7bd3775d6b5ad6efed6dbb6b5fb76eddb55d6b5adb7bddbb56b5aef576debdebafbeeedaed5ab56aeb56ad5beb56ad5deaad55b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m231 : {n : Nat // e231 = n} := by
  have h : e231 = e231 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e232 := tape.bill axis 1008296 362148 (P m231.1) 336 576286 0xd5ad5adbdfd6d4fadb6fb6bddb6ddad4db75d75fedbb76ed5be9d36d6abeaaa6dbbbdbb5ad6b77b5fb76f7debdbddf6b7f57bad556d5f76edb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m232 : {n : Nat // e232 = n} := by
  have h : e232 = e232 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e233 := tape.bill axis 1008296 576286 (P m232.1) 331 617787 0xdadd56b7b7b5aaaaaaf555556fdb6df5eebe6deeef7aef7b6b55ad52bd6daab6df6b5ad3abe6b5ad55e9d6ab6edfb56dad57fb752d76ff6b776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m233 : {n : Nat // e233 = n} := by
  have h : e233 = e233 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e234 := tape.bill axis 1008296 617787 (P m233.1) 86 312340 0x2adf6adb76eaeeed6b6ed6b6e6dbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m234 : {n : Nat // e234 = n} := by
  have h : e234 = e234 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f93 := Tape.Logged.note
  (Tape.paid_next m230.2 (by decide +kernel)
  (Tape.paid_next m231.2 (by decide +kernel)
  (Tape.paid_next m232.2 (by decide +kernel)
  (Tape.paid_next m233.2 (by decide +kernel)
  (Tape.paid_stop m234.2 (by decide +kernel))))))

def e235 := tape.bill axis 1008296 312340 (sectionQ pool 1474 25) 352 730999 0xbb6ef7b75bb76f76baed6b5eab6d6af5a76b5bedb6eb56d5b75ab6eddf7daadcfbd7ef6d6ddedbbd36ededddd6bddbaad6beddbbbd9eddeb5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m235 : {n : Nat // e235 = n} := by
  have h : e235 = e235 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e236 := tape.bill axis 1008296 730999 (P m235.1) 339 107071 0xdb7f76ed5695fd5af6adfddd5eedb7bedededbadb56dd6d56eed5b5d76b6addf56ad376b555555ad6aafdfbb57eedf6f6dddedeefabdbbbb7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m236 : {n : Nat // e236 = n} := by
  have h : e236 = e236 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e237 := tape.bill axis 1008296 107071 (P m236.1) 357 57242 0xfbbdfbdf777badb77559ed6b7eeb6edd7b5adbafd6eb56df5d7b77db75ddf77bdeed7dcedbb5b5adeddb5deaf6dbb7b5bf6edd6adb5d77dbeeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m237 : {n : Nat // e237 = n} := by
  have h : e237 = e237 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e238 := tape.bill axis 1008296 57242 (P m237.1) 344 299888 0xbddeef76b77eeb5bb7b55fbb76eeea7dddddbb57fb7db6dbfaf6adafbbf6eee9dbeebdeefdeeed6dddeeb5edbd6bb6ed6ebb6d4b5e7b6b6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m238 : {n : Nat // e238 = n} := by
  have h : e238 = e238 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f94 := Tape.Logged.note
  (Tape.paid_next m235.2 (by decide +kernel)
  (Tape.paid_next m236.2 (by decide +kernel)
  (Tape.paid_next m237.2 (by decide +kernel)
  (Tape.paid_stop m238.2 (by decide +kernel)))))

def e239 := tape.bill axis 1008296 299888 (sectionQ pool 1499 33) 348 633400 0x76fb775f775eef77bbeedbbbdddad7cdab5b7edd6b555eeeeddbb6dfd6f5beceefbbb7d7bdbbded77766db55276e9baabbbdddddd55d5557bb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m239 : {n : Nat // e239 = n} := by
  have h : e239 = e239 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e240 := tape.bill axis 1008296 633400 (P m239.1) 349 3209 0x5b6db7bf4bf7f7beddef6edf75b6aa5fd5bb6b7dbb6b6f75b776eb6ab7bddfbbdfdfbdddefbb7bb7ab76edfddbbbbbbeceeedb7b5ad6febdadb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m240 : {n : Nat // e240 = n} := by
  have h : e240 = e240 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e241 := tape.bill axis 1008296 3209 (P m240.1) 356 250780 0xb775dbdb6dd7eeab777dbdbb76bb7df7f7af7977bbdfb7776f3f6b4b5f6eef7decf7baf3edbbf7b6b5eeabbb7ab76ef775b6d55ad6bf37eedde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m241 : {n : Nat // e241 = n} := by
  have h : e241 = e241 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e242 := tape.bill axis 1008296 250780 (P m241.1) 169 2183 0x1ddfbddfbbdbddaeed5b4eeedbb1b36edbf6b9bbefbefbaaf5dd7eed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m242 : {n : Nat // e242 = n} := by
  have h : e242 = e242 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f95 := Tape.Logged.note
  (Tape.paid_next m239.2 (by decide +kernel)
  (Tape.paid_next m240.2 (by decide +kernel)
  (Tape.paid_next m241.2 (by decide +kernel)
  (Tape.paid_stop m242.2 (by decide +kernel)))))

def e243 := tape.bill axis 1008296 2183 (sectionQ pool 1532 32) 360 251581 0x37bb5f6db7badb77b5d7bbdbdd7bdef7bbfbf76fbdbaf6aeddef5ebb5ebf7dba7dfbef776fdfdefbf7beefdfbda76dbdef7df4fdaef7b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m243 : {n : Nat // e243 = n} := by
  have h : e243 = e243 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e244 := tape.bill axis 1008296 251581 (P m243.1) 360 646868 0x1b56eed47bbd6aabbbb577bbd4df5ddbefb5dfbf7d777b6ddb5deeb7f5d72d7f77b6abf5b7777b7dbefbaf7b7def6fbb7dfb7ddaeeeefda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m244 : {n : Nat // e244 = n} := by
  have h : e244 = e244 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e245 := tape.bill axis 1008296 646868 (P m244.1) 350 36341 0xd7daef6d7b7def76eef7dd7defdb7df5f7db77df76b55ddddadd5b35d5b6daab65ef7debafddeaafddaaaabdb3deeedbfeaeb75dedefbef77f5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m245 : {n : Nat // e245 = n} := by
  have h : e245 = e245 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e246 := tape.bill axis 1008296 36341 (P m245.1) 197 251569 0x17fb577ab6bef76bfbedeb7bddddf6e9edddfdf7ef7bded6dfbbbddfeedb557d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m246 : {n : Nat // e246 = n} := by
  have h : e246 = e246 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f96 := Tape.Logged.note
  (Tape.paid_next m243.2 (by decide +kernel)
  (Tape.paid_next m244.2 (by decide +kernel)
  (Tape.paid_next m245.2 (by decide +kernel)
  (Tape.paid_stop m246.2 (by decide +kernel)))))

def e247 := tape.bill axis 1008296 251569 (sectionQ pool 1564 34) 360 3170 0x36f77bef77afbd7bf76f7b3bdafdeeddbab6db6b56febbaefbfbf7efdfbdbbdfbbb6eab76dfbbda66d9bdef7eefdf7aef7beedddecfbb757df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m247 : {n : Nat // e247 = n} := by
  have h : e247 = e247 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e248 := tape.bill axis 1008296 3170 (P m247.1) 360 40041 0x5beedbdcf7df6fdfb7dd7def6d77975dddbddd6abefbdedef7bf59e7efbeddf57df777bf76fafb7b5bafb796def77efbdf7deb7bdf776f5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m248 : {n : Nat // e248 = n} := by
  have h : e248 = e248 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e249 := tape.bill axis 1008296 40041 (P m248.1) 349 246221 0x1f6f6df7f75dbf7dfd7df5d7bf53edef6f7bcddeefeabb7beeefdf77df7df7efbbdddefbbbbdb767bed56dbddfbddf677dbefabedad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m249 : {n : Nat // e249 = n} := by
  have h : e249 = e249 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f97 := Tape.Logged.note
  (Tape.paid_next m247.2 (by decide +kernel)
  (Tape.paid_next m248.2 (by decide +kernel)
  (Tape.paid_stop m249.2 (by decide +kernel))))

def e250 := tape.bill axis 1008296 246221 (sectionQ pool 1598 36) 360 525277 0x1defbb77bef7ef7bbf7ddeed5b55fb5b55b767df55556efda7bfbbf6b7efbf77f6feefbd59bd6bef775b6f776db7ddec7bf7defaef7efeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m250 : {n : Nat // e250 = n} := by
  have h : e250 = e250 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e251 := tape.bill axis 1008296 525277 (P m250.1) 360 3492 0x6fdf77bbd5bfdf7bdd5fddd7def7ef6fefb7efa5dddfddbbf6befb77ef7df7df7beefb7b9bb77f6b7bb7bef7bbef7eefbb9edefdd9eeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m251 : {n : Nat // e251 = n} := by
  have h : e251 = e251 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e252 := tape.bill axis 1008296 3492 (P m251.1) 360 210011 0x16df7dd3777befb5efbdbf7fddf7db7f77b7bbdedf6ed6bf6ef7bbefdeee7defddd777bb6dd77af7557db77df7efbbbbefefdefbf7dd6d7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m252 : {n : Nat // e252 = n} := by
  have h : e252 = e252 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e253 := tape.bill axis 1008296 210011 (P m252.1) 15 67720 0x5eeeb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m253 : {n : Nat // e253 = n} := by
  have h : e253 = e253 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f98 := Tape.Logged.note
  (Tape.paid_next m250.2 (by decide +kernel)
  (Tape.paid_next m251.2 (by decide +kernel)
  (Tape.paid_next m252.2 (by decide +kernel)
  (Tape.paid_stop m253.2 (by decide +kernel)))))

def e254 := tape.bill axis 1008296 67720 (sectionQ pool 1634 36) 360 119515 0x1d7bb77bf7dbef7eddefbbdefbddbf376ebaef777df7df7bf6fdf7bf7dddf5777bdeefb556aab6bbadf77dfdef5bf9b6fbbeb7b6eef6b5775ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m254 : {n : Nat // e254 = n} := by
  have h : e254 = e254 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e255 := tape.bill axis 1008296 119515 (P m254.1) 360 767561 0x1dddef7bf7eff77beafbad6efbddbbdee776fbedfbfdbdf7bdddeddbdd6b6b7dbdddefefbdafef4f777defdfbedadbdffb773befbddefbdbf77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m255 : {n : Nat // e255 = n} := by
  have h : e255 = e255 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e256 := tape.bill axis 1008296 767561 (P m255.1) 180 210675 0xddefbdeeebb77ffbdfeddfbf7bb6b7bdefbd7ab77eef56bae7b6aed5b5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m256 : {n : Nat // e256 = n} := by
  have h : e256 = e256 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f99 := Tape.Logged.note
  (Tape.paid_next m254.2 (by decide +kernel)
  (Tape.paid_next m255.2 (by decide +kernel)
  (Tape.paid_stop m256.2 (by decide +kernel))))

def e257 := tape.bill axis 1008296 210675 (sectionQ pool 1670 16) 348 27503 0x77bef6f55fbd55bdfaaaaafdfb6f7bbf6aab6aaaabf6df7bddaf7defdefdfafbdeeb6eef37ddfbddeefdeceef777b5ad6b76b7bddbefb7dfafb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m257 : {n : Nat // e257 = n} := by
  have h : e257 = e257 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e258 := tape.bill axis 1008296 27503 (P m257.1) 321 1243 0x17ddbeabadafbef75df7f7eefbefefbebdafbb6f56f7f6df6f7dfbdeffbf7bdd73d5abafbddcf7bdefbdf7b7befbddf6edd7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m258 : {n : Nat // e258 = n} := by
  have h : e258 = e258 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f100 := Tape.Logged.note
  (Tape.paid_next m257.2 (by decide +kernel)
  (Tape.paid_stop m258.2 (by decide +kernel)))

def e259 := tape.bill axis 1008296 1243 (sectionQ pool 1686 25) 360 211476 0x1dbb56bbbb7d6fdf55fdd56fbf555f7edbd7df7efadaddfb7bbdd6fa5ef7f7f77b3fbeedbbbf77bdf6ef7eeeefbb7bbf77addb776feddefa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m259 : {n : Nat // e259 = n} := by
  have h : e259 = e259 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e260 := tape.bill axis 1008296 211476 (P m259.1) 343 128872 0xef7ddf7f77bafb7dbadadfdf76b5f7b55775af6eeedaf7edf3bb7fad57f6d6b56fcfaac6feecd5aaefddb6efad6fef77f7efeffffeed76bfbd7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m260 : {n : Nat // e260 = n} := by
  have h : e260 = e260 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e261 := tape.bill axis 1008296 128872 (P m260.1) 183 4193 0xb5fdefddf5def7f7badf7beeeaaaabeff77befbdfff6ead556dad555555aebddf5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m261 : {n : Nat // e261 = n} := by
  have h : e261 = e261 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f101 := Tape.Logged.note
  (Tape.paid_next m259.2 (by decide +kernel)
  (Tape.paid_next m260.2 (by decide +kernel)
  (Tape.paid_stop m261.2 (by decide +kernel))))

def e262 := tape.bill axis 1008296 4193 (sectionQ pool 1711 38) 318 50772 0xeb555ad7ead5ab55aebfbf7f7d6ddeeeb7adad6aad6f6edfbfddeedddf9b6eb5b5b6bf6fdefdfbefaaf5b76db6ed5bd7d556aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m262 : {n : Nat // e262 = n} := by
  have h : e262 = e262 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e263 := tape.bill axis 1008296 50772 (P m262.1) 272 568985 0x5aab555555555556b5b5b6feaaaaaaaaab556b6dadb6b6fffaddd54d5b57ddab555556b555557edb6b5aaaaad6b5aaf5555adb6b6db6b556d6c false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m263 : {n : Nat // e263 = n} := by
  have h : e263 = e263 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e264 := tape.bill axis 1008296 568985 (P m263.1) 295 352348 0xb6db6db5ac555557bfdb6f4ddb76eddf66dadb6da5555556afaaaad55adb6db6db7b76ebb6d6aaaaaa55b6d75d5ad555555bfbb56aad6d0bdba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m264 : {n : Nat // e264 = n} := by
  have h : e264 = e264 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e265 := tape.bill axis 1008296 352348 (P m264.1) 290 514017 0xb7b56fb6d6b5ab5aaaaad6fdb6d2b55555adb6b6d6a65adb6cb6ddbb75dafffffffbd556beeb7ae5b77b76eed6ad6aaaab5adaa4db6db6edd75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m265 : {n : Nat // e265 = n} := by
  have h : e265 = e265 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e266 := tape.bill axis 1008296 514017 (P m265.1) 85 298916 0x16b5557bfffffffeaaaad5555b5557cdbb6dad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m266 : {n : Nat // e266 = n} := by
  have h : e266 = e266 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f102 := Tape.Logged.note
  (Tape.paid_next m262.2 (by decide +kernel)
  (Tape.paid_next m263.2 (by decide +kernel)
  (Tape.paid_next m264.2 (by decide +kernel)
  (Tape.paid_next m265.2 (by decide +kernel)
  (Tape.paid_stop m266.2 (by decide +kernel))))))

def e267 := tape.bill axis 1008296 298916 (sectionQ pool 1749 33) 311 753781 0xdbbb7375db76edb5ad55556b5b6d7eaab5ada6db6d6aafeaab1b6db6dbb76e9afb6dbb76eddad756a2bf6777ad5d776dddbd757dad6b5556b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m267 : {n : Nat // e267 = n} := by
  have h : e267 = e267 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e268 := tape.bill axis 1008296 753781 (P m267.1) 301 568491 0x5557db6d6b5556b6db6aedb5ad55556b5b6bb76edad6aaaab5add5eeabedddb6eedb5abbaaad6b6db6b555beb5aaab5ad6aaaf6d6b5556b6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m268 : {n : Nat // e268 = n} := by
  have h : e268 = e268 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e269 := tape.bill axis 1008296 568491 (P m268.1) 295 893626 0xb7d6b6db6db6db6b557dff75bded6ebb5bedd5555adad6d376ead6b6b6db6eddbb77efffffff5555555b555af3f775d56bbb5b6f6f76f6aaaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m269 : {n : Nat // e269 = n} := by
  have h : e269 = e269 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e270 := tape.bill axis 1008296 893626 (P m269.1) 273 60795 0xaab555af56ab5555556dfad6aaadb6aad6f5aaab5ad6aad77db56f6db9b776bbf6debfffff6fffffb6aab56aab55bed56b5aaadb5abefceabd5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m270 : {n : Nat // e270 = n} := by
  have h : e270 = e270 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e271 := tape.bill axis 1008296 60795 (P m270.1) 308 772199 0xbdddddab5cedeeb5556db6db5d6fd36db5ad55ad6ddb6db6dad6aaadfaab5b6d6db6db6db6ead6fd2ef6db6ed7deed5556aaaaaafd55ad56b55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m271 : {n : Nat // e271 = n} := by
  have h : e271 = e271 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e272 := tape.bill axis 1008296 772199 (P m271.1) 259 187425 0x55bd5aaaad5aab6f6b5556b5aad5d6dad6aaad6db6f5b6d6b556b5b5ed6db6db6d2ead6ed55ad6d6dbb776fdd6f5b5b7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m272 : {n : Nat // e272 = n} := by
  have h : e272 = e272 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f103 := Tape.Logged.note
  (Tape.paid_next m267.2 (by decide +kernel)
  (Tape.paid_next m268.2 (by decide +kernel)
  (Tape.paid_next m269.2 (by decide +kernel)
  (Tape.paid_next m270.2 (by decide +kernel)
  (Tape.paid_next m271.2 (by decide +kernel)
  (Tape.paid_stop m272.2 (by decide +kernel)))))))

def e273 := tape.bill axis 1008296 187425 (sectionQ pool 1782 30) 329 717049 0xaf576ddbbbf77bbdad69b6db56dad7f552d6db76eddbb7ed6aaad4b6dbdabfb76ed5ad6aaad7ddedda6d7edb3db76edededdbb76edd75aab5be false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m273 : {n : Nat // e273 = n} := by
  have h : e273 = e273 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e274 := tape.bill axis 1008296 717049 (P m273.1) 317 607135 0x96ad7556b5b7b5b6db6dbb775777fbb5aaab5adad5eef7df7555fd7bdbbdedeeebdef7aab6b5ad6b5bed6ab6b5ad552d6b5ad6b5b6ed6b5ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m274 : {n : Nat // e274 = n} := by
  have h : e274 = e274 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e275 := tape.bill axis 1008296 607135 (P m274.1) 327 751084 0x5adb76f7bdfbddf7baf6bb2eedef7bdd56d56d6ad6bd6b556ab5ab75ad6b5ad56a756b5aadad56faf7bdbdeb5edbed5f7bdeeef77dded6ad55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m275 : {n : Nat // e275 = n} := by
  have h : e275 = e275 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e276 := tape.bill axis 1008296 751084 (P m275.1) 317 601727 0x55aab6b5aab5abf6ab5ad56b6deadb555b6dabedaef5b6afb6df7bbacfb6fbdefbdeadbb6ab6ed5badbbd6f3bdef7ddad6b5ad6aaf6b5ad6b55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m276 : {n : Nat // e276 = n} := by
  have h : e276 = e276 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e277 := tape.bill axis 1008296 601727 (P m276.1) 344 810547 0xb4ed56a6db75adbdbdd56f6fb7bdddf6fbbbdedb9b5ad6f6edf5bdbdbb775bddbbbbabbb6bbedd55dbbef7bbbdbdb76df7dead756b57f6b4b56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m277 : {n : Nat // e277 = n} := by
  have h : e277 = e277 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e278 := tape.bill axis 1008296 810547 (P m277.1) 60 196786 0x1daf6b56dd6dbf6d5b57d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m278 : {n : Nat // e278 = n} := by
  have h : e278 = e278 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f104 := Tape.Logged.note
  (Tape.paid_next m273.2 (by decide +kernel)
  (Tape.paid_next m274.2 (by decide +kernel)
  (Tape.paid_next m275.2 (by decide +kernel)
  (Tape.paid_next m276.2 (by decide +kernel)
  (Tape.paid_next m277.2 (by decide +kernel)
  (Tape.paid_stop m278.2 (by decide +kernel)))))))

def e279 := tape.bill axis 1008296 196786 (sectionQ pool 1812 39) 347 366727 0xdef7674df76efbdeeebbbbbb3bbbbb776eeedd754b7aaad555bfd6b575dbbdddf77bbddeeeeeb5adeddd6ed75ad77baddadeef6f7775b96b5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m279 : {n : Nat // e279 = n} := by
  have h : e279 = e279 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e280 := tape.bill axis 1008296 366727 (P m279.1) 324 752240 0xeb77dbb5befdf7befbdd6bb76ad7fadadbb6baaf7bab76dd5af6aaaaaaaaaaab6ef7aebbdef6edbbb56adadf5d5adad7fadb6b6ed7f7f3b7dbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m280 : {n : Nat // e280 = n} := by
  have h : e280 = e280 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e281 := tape.bill axis 1008296 752240 (P m280.1) 340 384403 0xdeddd7aeedeeeeedd56fdbbbb775adfaddbb77bb5beaaadb757bb7edd7bef7b7bbdf7adedbad6bbad6eeedb4fd6b76eddb6b7777557f4bdbeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m281 : {n : Nat // e281 = n} := by
  have h : e281 = e281 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e282 := tape.bill axis 1008296 384403 (P m281.1) 325 93010 0xdf5df77dddad6b5aefbb75ad6b7edef7bdbedf76f7bb6dbbeedf7beedef5efbef77bb5d6d6ddbeddbbb756bf55adeedb77efd69bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m282 : {n : Nat // e282 = n} := by
  have h : e282 = e282 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f105 := Tape.Logged.note
  (Tape.paid_next m279.2 (by decide +kernel)
  (Tape.paid_next m280.2 (by decide +kernel)
  (Tape.paid_next m281.2 (by decide +kernel)
  (Tape.paid_stop m282.2 (by decide +kernel)))))

def e283 := tape.bill axis 1008296 93010 (sectionQ pool 1851 33) 350 98672 0x77ef777bbddef7bbecf6d5db56adb6aed5b6a5d5ad2ea9b6efb3ee7774fbeefddedddddedd6b5dbcb76eef6f75aed6edcded56fad7beededddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m283 : {n : Nat // e283 = n} := by
  have h : e283 = e283 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e284 := tape.bill axis 1008296 98672 (P m283.1) 339 898466 0xb677bdef7adaddbb7b5ed7f76daebad6fbb3bbbbbb656feb6db6dafb577eedeedeefef7dfbbdbb6eeb6fdb76edaeaabd6f69daeadb7cf5ad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m284 : {n : Nat // e284 = n} := by
  have h : e284 = e284 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e285 := tape.bill axis 1008296 898466 (P m284.1) 349 92632 0xaadddefbddef6fbdebb77dbb5deef773bab55b5bedb6db55efabfaeef7bf7debddef7ef7beb55ededdeca6eded5beededf76ebb9fb56fdfbbd7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m285 : {n : Nat // e285 = n} := by
  have h : e285 = e285 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e286 := tape.bill axis 1008296 92632 (P m285.1) 354 576854 0xb76d6f6fdef7deeed6db6b7feddbb7b776f5f6f7776db7bbbbb6db6beddb6d6dd76ed75d6aeebddd55bb7bbddb5deef7dbdb775b777df6d6dae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m286 : {n : Nat // e286 = n} := by
  have h : e286 = e286 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e287 := tape.bill axis 1008296 576854 (P m286.1) 68 126544 0x1ddf76eead775dbb6bbbb5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m287 : {n : Nat // e287 = n} := by
  have h : e287 = e287 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f106 := Tape.Logged.note
  (Tape.paid_next m283.2 (by decide +kernel)
  (Tape.paid_next m284.2 (by decide +kernel)
  (Tape.paid_next m285.2 (by decide +kernel)
  (Tape.paid_next m286.2 (by decide +kernel)
  (Tape.paid_stop m287.2 (by decide +kernel))))))

def e288 := tape.bill axis 1008296 126544 (sectionQ pool 1884 38) 352 414122 0x6df7dddfb79dfbbbdf75ab55557ddbb5aeefadadaddfdaea5bbb5dd55ddbdeeef777ddef7d7ddbb77bdf7bbef7bdbdbdb7f7776d6b55f5555ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m288 : {n : Nat // e288 = n} := by
  have h : e288 = e288 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e289 := tape.bill axis 1008296 414122 (P m288.1) 359 20933 0x5b6ddbb6edddf7dfbebddeefbdbdefbbaddf777baddfbf77f7def77efbeddef7adb5dd5bb6aedb6afbb4ddd6f9ddf6f777ddfddf76fdb75af5e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m289 : {n : Nat // e289 = n} := by
  have h : e289 = e289 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e290 := tape.bill axis 1008296 20933 (P m289.1) 350 40726 0xff777badb5576dfb5aef677bbf6fbf6d7adfbd6bb7b77b6ed6afb6b5d9dbeefaf2bfb6b7edf7dd5ed5eebb7bdcefedbd5556edeb7dfb3bdefdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m290 : {n : Nat // e290 = n} := by
  have h : e290 = e290 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e291 := tape.bill axis 1008296 40726 (P m290.1) 216 43368 0x2f7f777bbd5b77ddbbbddedeed5db7def6f7b7debabdb7756dbaafdaddbbaabeaddadd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m291 : {n : Nat // e291 = n} := by
  have h : e291 = e291 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f107 := Tape.Logged.note
  (Tape.paid_next m288.2 (by decide +kernel)
  (Tape.paid_next m289.2 (by decide +kernel)
  (Tape.paid_next m290.2 (by decide +kernel)
  (Tape.paid_stop m291.2 (by decide +kernel)))))

def e292 := tape.bill axis 1008296 43368 (sectionQ pool 1922 38) 359 206538 0xf79d6d7f7bbdfadefbb76eef6ddddfdbbbbadaabbeb6bdddefbf76ebeed7bb5babbb6aedb6ddddb6abbbdefdedbddfbf77b7eb7bb6bad7eeddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m292 : {n : Nat // e292 = n} := by
  have h : e292 = e292 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e293 := tape.bill axis 1008296 206538 (P m292.1) 360 276445 0xaf7eeef75ad6fef76f7bef7dfdcf7bfbbb76dbd6abb75ef75b5efadeff76f7beddeccbdef7bbdddeedf6f7abb6daf7accedfdef7bdefbdf7be false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m293 : {n : Nat // e293 = n} := by
  have h : e293 = e293 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e294 := tape.bill axis 1008296 276445 (P m293.1) 358 76386 0xf776a9b5dabb6d5dfb7bb76fae7f76fbbef7ef6db76d7edddbbadafbf6afb77bdeb7cbdfbdefbbb6dbded5ff777376aadfcff7b77bdbe77bdee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m294 : {n : Nat // e294 = n} := by
  have h : e294 = e294 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e295 := tape.bill axis 1008296 76386 (P m294.1) 17 1788 0x3efdf5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m295 : {n : Nat // e295 = n} := by
  have h : e295 = e295 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f108 := Tape.Logged.note
  (Tape.paid_next m292.2 (by decide +kernel)
  (Tape.paid_next m293.2 (by decide +kernel)
  (Tape.paid_next m294.2 (by decide +kernel)
  (Tape.paid_stop m295.2 (by decide +kernel)))))

def e296 := tape.bill axis 1008296 1788 (sectionQ pool 1960 42) 360 163483 0x1edbeef6b75af5d6bfbd6b6aaaf776ddbeef77b6aabdf5df7bbbbbf7ef7ef7b7bb6dbbb76f5eeeedb5afbddddfaaaefdf75ef7df77bdf5ef7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m296 : {n : Nat // e296 = n} := by
  have h : e296 = e296 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e297 := tape.bill axis 1008296 163483 (P m296.1) 360 115701 0x1eded3bbbdd35eebb76fbb6fbbdfbdeefdf7f7bdd55df77bef6fb56f77bbf77b77eefbd5efbbb7dadbb7def7df5adbfbddefbeef7bbfbbbdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m297 : {n : Nat // e297 = n} := by
  have h : e297 = e297 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e298 := tape.bill axis 1008296 115701 (P m297.1) 360 394325 0xfdb76eeaadbbad55fbefbeef5f7edddfbbddfdf7bbdad6d7eaabf6ebdddf7bf5bd7dddef4ead37deb6b77bddf7f77df77df7bdefd776bbdbea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m298 : {n : Nat // e298 = n} := by
  have h : e298 = e298 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e299 := tape.bill axis 1008296 394325 (P m298.1) 145 83610 0x12db6dbf7777f7bdbefbf7deafbbf77df7df7eb7dded6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m299 : {n : Nat // e299 = n} := by
  have h : e299 = e299 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f109 := Tape.Logged.note
  (Tape.paid_next m296.2 (by decide +kernel)
  (Tape.paid_next m297.2 (by decide +kernel)
  (Tape.paid_next m298.2 (by decide +kernel)
  (Tape.paid_stop m299.2 (by decide +kernel)))))

def e300 := tape.bill axis 1008296 83610 (sectionQ pool 2002 38) 352 43795 0x7defbdeaef7defbf7efdbeecdbb6df6ddbbbdf7f75eceefbbfaf76fbf556fd7555fb6ef7beebeefdfbb7befbedefbed555f7b7ffff7ef7b7ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m300 : {n : Nat // e300 = n} := by
  have h : e300 = e300 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e301 := tape.bill axis 1008296 43795 (P m300.1) 360 951541 0x5befbf6fbbdef76eeefebffaeefbb7def76feefbfbf7776abdfebf7bef7ef5f77d9ff7f7bdfad6f76dbbf7dbdbef7bd55af77f7eefdeefd6fb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m301 : {n : Nat // e301 = n} := by
  have h : e301 = e301 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e302 := tape.bill axis 1008296 951541 (P m301.1) 157 3332 0x6f677babb7b7775d5bddfbdd77eefbefbefaaabdefdee9bb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m302 : {n : Nat // e302 = n} := by
  have h : e302 = e302 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f110 := Tape.Logged.note
  (Tape.paid_next m300.2 (by decide +kernel)
  (Tape.paid_next m301.2 (by decide +kernel)
  (Tape.paid_stop m302.2 (by decide +kernel))))

def e303 := tape.bill axis 1008296 3332 (sectionQ pool 2040 48) 360 20 0x7abbbbdd5b6dbefddeb57eaafbbef6fabbefbbf77eedb6eeed6b7bddade76fbef7bdefbf7b4b6d57daecedef77eefb9f6eeb7d6febf556defb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m303 : {n : Nat // e303 = n} := by
  have h : e303 = e303 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e304 := tape.bill axis 1008296 20 (P m303.1) 323 21459 0xbdbf6ef6dd5f6d6b6db96dbad6b57bcaaaaaaaaaabbb7b7b76efeed75aaaf3db6d55eeedeecebecd6f7f7ad6db5addfbdddadbb6ab6dbf7ffff false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m304 : {n : Nat // e304 = n} := by
  have h : e304 = e304 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e305 := tape.bill axis 1008296 21459 (P m304.1) 304 17983 0xbbdeedf69bb7bbaab5aab5bfbdf7ef756fbdd555f5adb6db56dfefbdf77dd59db9b95b71555f55555555555555aaaaaaaaaaaaaaaaaaaaaabef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m305 : {n : Nat // e305 = n} := by
  have h : e305 = e305 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e306 := tape.bill axis 1008296 17983 (P m305.1) 34 356504 0x17edddb6ab7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m306 : {n : Nat // e306 = n} := by
  have h : e306 = e306 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f111 := Tape.Logged.note
  (Tape.paid_next m303.2 (by decide +kernel)
  (Tape.paid_next m304.2 (by decide +kernel)
  (Tape.paid_next m305.2 (by decide +kernel)
  (Tape.paid_stop m306.2 (by decide +kernel)))))

def e307 := tape.bill axis 1008296 356504 (sectionQ pool 2088 59) 306 646755 0xb6edadb6eb6fddbfbde9b6def6b76db76dddfd555555555555555555adb6db6db5aaaaaaadf5eaf76bf7b77dbb6f7777b6d6aad555555aab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m307 : {n : Nat // e307 = n} := by
  have h : e307 = e307 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e308 := tape.bill axis 1008296 646755 (P m307.1) 275 847044 0x56db6db6dadafbf5ab5adb6b5aaaaaaaaad6ad6db6df7abddd9dd55defb7b35b5d3deeaaaaaaad6d6b6db6db6db6b56bdffffffffffff56b5aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m308 : {n : Nat // e308 = n} := by
  have h : e308 = e308 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e309 := tape.bill axis 1008296 847044 (P m308.1) 279 616402 0xaaaaab6daaaaaaab5bf5ad6aaaaaaad6b5aaaaaaab5d555555555bdedadddaddb7bbeaab5adb6b5aab55555ad6db5bfadb6db6db6dad6aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m309 : {n : Nat // e309 = n} := by
  have h : e309 = e309 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e310 := tape.bill axis 1008296 616402 (P m309.1) 247 692408 0xd6ad6b77fffffffffdeb555555adb6dad555556b6dada7bb66beddbb76f77db76db6b55555556a5b5adb6db6feffffffffffead6b5b5ad55556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m310 : {n : Nat // e310 = n} := by
  have h : e310 = e310 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e311 := tape.bill axis 1008296 692408 (P m310.1) 284 976291 0xb5b6d6b5575ad6b55555ad6db5ad55556dedbeed77b67bb77bbaaad6db5b6db5aaaaad6b6b55555ad6db5b6db6dad55aaab55556aaaaadaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m311 : {n : Nat // e311 = n} := by
  have h : e311 = e311 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e312 := tape.bill axis 1008296 976291 (P m311.1) 295 502182 0xdad56f5aaab5b6d6b5aaaaad6db5afef6ef5db76f6f7df6dad6aaaab5ad6b55556db5f95555ad6db5b6d6b55555af555adb6b6db6db76eddb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m312 : {n : Nat // e312 = n} := by
  have h : e312 = e312 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e313 := tape.bill axis 1008296 502182 (P m312.1) 93 10332 0xaeaafbffffffffff6f755555b6bddbeedeed7efb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m313 : {n : Nat // e313 = n} := by
  have h : e313 = e313 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f112 := Tape.Logged.note
  (Tape.paid_next m307.2 (by decide +kernel)
  (Tape.paid_next m308.2 (by decide +kernel)
  (Tape.paid_next m309.2 (by decide +kernel)
  (Tape.paid_next m310.2 (by decide +kernel)
  (Tape.paid_next m311.2 (by decide +kernel)
  (Tape.paid_next m312.2 (by decide +kernel)
  (Tape.paid_stop m313.2 (by decide +kernel))))))))

def e314 := tape.bill axis 1008296 10332 (sectionQ pool 2147 46) 284 731745 0x3ffeaaaaaaf5b6b55555ad6b5556b5adeaaaad6b6dad6aad6b6db6bd6b556aad6b6b69b6eddb5a9eae9777ddbbdb7bddddfbdf6b5ad6aad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m314 : {n : Nat // e314 = n} := by
  have h : e314 = e314 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e315 := tape.bill axis 1008296 731745 (P m314.1) 289 755382 0xaaad6dad55ad555556b6db6b5556b72aaad6db6db6b5d555adbedb5aab556b56b5b6db6dbeb6fffff77773b7ef7bebdfeed6aad5aab5ad6b556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m315 : {n : Nat // e315 = n} := by
  have h : e315 = e315 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e316 := tape.bill axis 1008296 755382 (P m315.1) 286 348718 0xd7fd2aeaaad6b6db6b56aaadb6db6d6aaaaab5b4db76edffffffffebab76b5a696fedad2dab56b57f5b5aed6dd5b7eadbb6b6edab57956b556b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m316 : {n : Nat // e316 = n} := by
  have h : e316 = e316 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e317 := tape.bill axis 1008296 348718 (P m316.1) 311 976138 0xadb7bdd7dedbbded75b76badb6b7f5a9bb6a96dd75bb76d6a5dbdbadab6b5acddb5ad6956aad6ad7def6edebbbaf7bfbd555aaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m317 : {n : Nat // e317 = n} := by
  have h : e317 = e317 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e318 := tape.bill axis 1008296 976138 (P m317.1) 344 313126 0x555555555ddbbadacf6bab6f76d5fbb9f5df7bdbb5b5bb76d57d6b5aeee9db6d7975ad77bddddba3ef5bbdf6b5f6ef7767fbbfdf76f7ee9d75d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m318 : {n : Nat // e318 = n} := by
  have h : e318 = e318 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e319 := tape.bill axis 1008296 313126 (P m318.1) 332 291618 0xbdbad69db5aaef6ad76ed6ddbdb2eb56fcfdddbebbdbeddf77deeef6db555556b6d5695b5bad7ed4d6d6d6d57cfef77d3deef6f7b5fb7adb3b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m319 : {n : Nat // e319 = n} := by
  have h : e319 = e319 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e320 := tape.bill axis 1008296 291618 (P m319.1) 310 113838 0x16dddbedbb6ddaddebeded5b5b76defaf6bbf6f6fbbcdefdfdefefbbbeedaed2dbbabf6bdddb5dbbbbb6eaeebb5ba55db7b779 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m320 : {n : Nat // e320 = n} := by
  have h : e320 = e320 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f113 := Tape.Logged.note
  (Tape.paid_next m314.2 (by decide +kernel)
  (Tape.paid_next m315.2 (by decide +kernel)
  (Tape.paid_next m316.2 (by decide +kernel)
  (Tape.paid_next m317.2 (by decide +kernel)
  (Tape.paid_next m318.2 (by decide +kernel)
  (Tape.paid_next m319.2 (by decide +kernel)
  (Tape.paid_stop m320.2 (by decide +kernel))))))))

def e321 := tape.bill axis 1008296 113838 (sectionQ pool 2193 52) 343 176429 0xdeeeeedfddfbafbdfddbb6db6aaededabb5b6b6b576b6db6eb7ed6db6bcdadfbbdefdfb7defbdbdae9dbb676d5ddeeeed56bbb6daededd76b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m321 : {n : Nat // e321 = n} := by
  have h : e321 = e321 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e322 := tape.bill axis 1008296 176429 (P m321.1) 353 113146 0xf7bfbb6bdeef7df7efb9aeaedb5daabdbbb775b76aaf6bbb5ef6eaff5bbb5eeeedf5bdf7bdbdefbad6f6d6ef6bf7776f55d6abfddb75d6b76bf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m322 : {n : Nat // e322 = n} := by
  have h : e322 = e322 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e323 := tape.bill axis 1008296 113146 (P m322.1) 348 5422 0x5ed5b56abdddefdfbf7ef7db7bedf76eebb6b6aafbaeefb5b5d6af76eddeddb5beb6b56aadb7b77befbdfdfbbf7eefb3ab6ceddb6fdbd6deddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m323 : {n : Nat // e323 = n} := by
  have h : e323 = e323 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e324 := tape.bill axis 1008296 5422 (P m323.1) 346 382252 0xabedadbdbded77f7baedd57bdedeef7afbd775f6dadadd7b7fb535ab5aafd534db6daabdf6d6aaaaafaefdefaf7efddf77df6ddb55b7bdadb6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m324 : {n : Nat // e324 = n} := by
  have h : e324 = e324 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e325 := tape.bill axis 1008296 382252 (P m324.1) 244 44516 0x6d553b6db7756f7ef76fdf7b79f77efbeeedf7b74b776b7755525eeed7b6fdd3376eeeeaaafde7b5ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m325 : {n : Nat // e325 = n} := by
  have h : e325 = e325 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f114 := Tape.Logged.note
  (Tape.paid_next m321.2 (by decide +kernel)
  (Tape.paid_next m322.2 (by decide +kernel)
  (Tape.paid_next m323.2 (by decide +kernel)
  (Tape.paid_next m324.2 (by decide +kernel)
  (Tape.paid_stop m325.2 (by decide +kernel))))))

def e326 := tape.bill axis 1008296 44516 (sectionQ pool 2245 42) 347 726324 0xefdeef75fdef7bddfbdd6dabab6e36edb6d5addded5b776dbb76eddbeddefb6db7bdbf73edd6dbadaaaeabdb5bdb557bb576ddbbb5afbfeeddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m326 : {n : Nat // e326 = n} := by
  have h : e326 = e326 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e327 := tape.bill axis 1008296 726324 (P m326.1) 356 496598 0xddbf7efbbfeebf7bf776baebbbf77ddeeef77bb4b6aeedfb6aef77eeed7f7bddddf76deafb6ddfdb6f7776baeeedaeeddef5b576af6b556ad6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m327 : {n : Nat // e327 = n} := by
  have h : e327 = e327 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e328 := tape.bill axis 1008296 496598 (P m327.1) 360 47454 0x6f76db55db3b77beeedf77befbdeeeefbdbef6f7b76f7bbedfbdef6f77ddddbdbb5f7bdedf6dd7befbdfbdeaafbdf7bdefb7ed77556d5f73e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m328 : {n : Nat // e328 = n} := by
  have h : e328 = e328 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e329 := tape.bill axis 1008296 47454 (P m328.1) 360 172794 0x1fdbefafdefeeeedf6eb6eea9d776d6ddadb76daaef9efbfbefed7b5b7bf7b7befdef7bbb77dadddbaeeddb6eed6d5df6ef3bbefdf7beefeef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m329 : {n : Nat // e329 = n} := by
  have h : e329 = e329 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e330 := tape.bill axis 1008296 172794 (P m329.1) 70 101534 0x2eeeddaaaaadedbbbd7b6ef9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m330 : {n : Nat // e330 = n} := by
  have h : e330 = e330 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f115 := Tape.Logged.note
  (Tape.paid_next m326.2 (by decide +kernel)
  (Tape.paid_next m327.2 (by decide +kernel)
  (Tape.paid_next m328.2 (by decide +kernel)
  (Tape.paid_next m329.2 (by decide +kernel)
  (Tape.paid_stop m330.2 (by decide +kernel))))))

def e331 := tape.bill axis 1008296 101534 (sectionQ pool 2287 54) 360 704370 0x3bfbeef2b7f7f77df7bf3bb7bddd5a5eeeef5daafeb7776b5defdedfbeefbbf7bbdddbddeeedd6d7bb577f75b76d6f7bdddef77dfefbdddf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m331 : {n : Nat // e331 = n} := by
  have h : e331 = e331 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e332 := tape.bill axis 1008296 704370 (P m331.1) 360 213869 0x1dedf5efbeeb77deef75edd7b5efbbbf7bf77f77bdf7eeeadb75f5dbbbadaadaaab6b5f77efafdadaf77bbddff7b7bbef6ddededeabddfbdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m332 : {n : Nat // e332 = n} := by
  have h : e332 = e332 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e333 := tape.bill axis 1008296 213869 (P m332.1) 319 941149 0x6bcfbd7baff7bfbf76f7efbed6ed6f5b6d6edad7deeeefbfbd2aaaaaaaaabee5b6db6dbb75555555555fbef7f7aaaaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m333 : {n : Nat // e333 = n} := by
  have h : e333 = e333 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e334 := tape.bill axis 1008296 941149 (P m333.1) 347 9509 0x55df5bdebbb6dbbdf7baefbb76f7df7efdefbaadab76b6dad6b7bfb7f76d5af7bedfdf7deeeeef3f6bbdf7defdf573edd6db6b6eddb5bfbdfaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m334 : {n : Nat // e334 = n} := by
  have h : e334 = e334 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e335 := tape.bill axis 1008296 9509 (P m334.1) 24 86253 0x15bd5dbbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m335 : {n : Nat // e335 = n} := by
  have h : e335 = e335 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f116 := Tape.Logged.note
  (Tape.paid_next m331.2 (by decide +kernel)
  (Tape.paid_next m332.2 (by decide +kernel)
  (Tape.paid_next m333.2 (by decide +kernel)
  (Tape.paid_next m334.2 (by decide +kernel)
  (Tape.paid_stop m335.2 (by decide +kernel))))))

def e336 := tape.bill axis 1008296 86253 (sectionQ pool 2341 36) 360 173424 0xefbefdfb7f5fdfdaf7dfbbd7dbd6adfbbdef6b9f6ebfbfbb3555fbdd7ebbfbadfdbbead7bfbdbed7abaaeef75d77efdf7df7bf76feaf7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m336 : {n : Nat // e336 = n} := by
  have h : e336 = e336 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e337 := tape.bill axis 1008296 173424 (P m336.1) 353 53836 0xdbb7ddfbab5bb76f7bdfbf6fbf5f7f55daafbef5555db5f7f55555555fdd5adddbfbf57f6dfdafbcbeafd5ef7ecfbaaab5deeeebbeeefeefaee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m337 : {n : Nat // e337 = n} := by
  have h : e337 = e337 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e338 := tape.bill axis 1008296 53836 (P m337.1) 327 152258 0x1f77bbf7befbeebdebf6e5d6fbedf5fad656f57abefbed6f7ebdb5fabdff5bf6b7efddd6bd5b63fdf7d55ad7ddbb7d55555f5b7ddef7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m338 : {n : Nat // e338 = n} := by
  have h : e338 = e338 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f117 := Tape.Logged.note
  (Tape.paid_next m336.2 (by decide +kernel)
  (Tape.paid_next m337.2 (by decide +kernel)
  (Tape.paid_stop m338.2 (by decide +kernel))))

def e339 := tape.bill axis 1008296 152258 (sectionQ pool 2377 57) 321 307044 0xddbb6a9f5edaed5ab55f3df6abf7fdb5dff9d6abfaadabdf5beb77b7bded55ad5ad6ddb775b5b7756db5b6d7755b6bedb5b56d5b5beebb77ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m339 : {n : Nat // e339 = n} := by
  have h : e339 = e339 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e340 := tape.bill axis 1008296 307044 (P m339.1) 338 914847 0x6bb5abaf6f77b76aeaf5bb6eedafd76bf7bedbbefedddd3dadafd5b6d6db6bdfdde9afab7d56eddacff7ab76edd6eebeaeef6bddcaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m340 : {n : Nat // e340 = n} := by
  have h : e340 = e340 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e341 := tape.bill axis 1008296 914847 (P m340.1) 245 177777 0xaaaaaaaaaaaaaaaaad6b6db6b5555557dbbf76db6ddb5bdeedb5dddd75eaaaaab5ad6aaaaaaad6b5aaaaaaaaaadbfffffffffffffffdfddcd77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m341 : {n : Nat // e341 = n} := by
  have h : e341 = e341 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e342 := tape.bill axis 1008296 177777 (P m341.1) 289 862553 0xb76dceddb6eaaad555556aaaaab6aaaaad5555557ad5ad5555555ab5adb6db4db6dadad6aad7ee9b6dedb5afbbdddf67beb5aab6aaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m342 : {n : Nat // e342 = n} := by
  have h : e342 = e342 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e343 := tape.bill axis 1008296 862553 (P m342.1) 91 137949 0xaad55faab5b6b556a5ad6aad6b5adef76edd5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m343 : {n : Nat // e343 = n} := by
  have h : e343 = e343 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f118 := Tape.Logged.note
  (Tape.paid_next m339.2 (by decide +kernel)
  (Tape.paid_next m340.2 (by decide +kernel)
  (Tape.paid_next m341.2 (by decide +kernel)
  (Tape.paid_next m342.2 (by decide +kernel)
  (Tape.paid_stop m343.2 (by decide +kernel))))))

def a35 := [R m181.1,R m180.1,R m179.1,R m178.1,R m185.1]

def b35 := (U a35).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c35 : {n : Nat // b35 = n} := by
  have h : b35 = b35 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g35 := Sparse.Dispatch.restored c35.2 (by decide +kernel)

def a36 := [R m184.1,R m183.1,R m182.1,R m188.1]

def b36 := (U a36).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c36 : {n : Nat // b36 = n} := by
  have h : b36 = b36 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g36 := Sparse.Dispatch.restored c36.2 (by decide +kernel)

def a37 := [R m187.1,R m186.1,R m192.1,R m191.1,R m190.1]

def b37 := (U a37).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c37 : {n : Nat // b37 = n} := by
  have h : b37 = b37 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g37 := Sparse.Dispatch.restored c37.2 (by decide +kernel)

def a38 := [R m189.1,R m195.1,R m194.1,R m193.1,R m198.1]

def b38 := (U a38).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c38 : {n : Nat // b38 = n} := by
  have h : b38 = b38 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g38 := Sparse.Dispatch.restored c38.2 (by decide +kernel)

def a39 := [R m197.1,R m196.1,R m201.1,R m200.1]

def b39 := (U a39).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c39 : {n : Nat // b39 = n} := by
  have h : b39 = b39 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g39 := Sparse.Dispatch.restored c39.2 (by decide +kernel)

def a40 := [R m199.1,R m204.1,R m203.1,R m202.1,R m207.1]

def b40 := (U a40).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c40 : {n : Nat // b40 = n} := by
  have h : b40 = b40 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g40 := Sparse.Dispatch.restored c40.2 (by decide +kernel)

def a41 := [R m206.1,R m205.1,R m209.1,R m208.1,R m212.1]

def b41 := (U a41).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c41 : {n : Nat // b41 = n} := by
  have h : b41 = b41 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g41 := Sparse.Dispatch.restored c41.2 (by decide +kernel)

def a42 := [R m211.1,R m210.1,R m213.1,R m217.1]

def b42 := (U a42).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c42 : {n : Nat // b42 = n} := by
  have h : b42 = b42 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g42 := Sparse.Dispatch.restored c42.2 (by decide +kernel)

def a43 := [R m216.1,R m215.1,R m214.1,R m220.1,R m219.1]

def b43 := (U a43).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c43 : {n : Nat // b43 = n} := by
  have h : b43 = b43 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g43 := Sparse.Dispatch.restored c43.2 (by decide +kernel)

def a44 := [R m218.1,R m224.1,R m223.1,R m222.1,R m221.1]

def b44 := (U a44).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c44 : {n : Nat // b44 = n} := by
  have h : b44 = b44 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g44 := Sparse.Dispatch.restored c44.2 (by decide +kernel)

def a45 := [R m229.1,R m228.1,R m227.1,R m226.1]

def b45 := (U a45).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c45 : {n : Nat // b45 = n} := by
  have h : b45 = b45 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g45 := Sparse.Dispatch.restored c45.2 (by decide +kernel)

def a46 := [R m225.1,R m234.1,R m233.1,R m232.1,R m231.1]

def b46 := (U a46).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c46 : {n : Nat // b46 = n} := by
  have h : b46 = b46 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g46 := Sparse.Dispatch.restored c46.2 (by decide +kernel)

def a47 := [R m230.1,R m238.1,R m237.1,R m236.1]

def b47 := (U a47).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c47 : {n : Nat // b47 = n} := by
  have h : b47 = b47 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g47 := Sparse.Dispatch.restored c47.2 (by decide +kernel)

def a48 := [R m235.1,R m242.1,R m241.1,R m240.1,R m239.1]

def b48 := (U a48).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c48 : {n : Nat // b48 = n} := by
  have h : b48 = b48 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g48 := Sparse.Dispatch.restored c48.2 (by decide +kernel)

def a49 := [R m246.1,R m245.1,R m244.1,R m243.1,R m249.1]

def b49 := (U a49).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c49 : {n : Nat // b49 = n} := by
  have h : b49 = b49 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g49 := Sparse.Dispatch.restored c49.2 (by decide +kernel)

def a50 := [R m248.1,R m247.1,R m253.1,R m252.1,R m251.1]

def b50 := (U a50).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c50 : {n : Nat // b50 = n} := by
  have h : b50 = b50 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g50 := Sparse.Dispatch.restored c50.2 (by decide +kernel)

def a51 := [R m250.1,R m256.1,R m255.1,R m254.1,R m258.1]

def b51 := (U a51).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c51 : {n : Nat // b51 = n} := by
  have h : b51 = b51 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g51 := Sparse.Dispatch.restored c51.2 (by decide +kernel)

def a52 := [R m257.1,R m261.1,R m260.1,R m259.1,R m266.1]

def b52 := (U a52).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c52 : {n : Nat // b52 = n} := by
  have h : b52 = b52 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g52 := Sparse.Dispatch.restored c52.2 (by decide +kernel)

def a53 := [R m265.1,R m264.1,R m263.1,R m262.1]

def b53 := (U a53).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c53 : {n : Nat // b53 = n} := by
  have h : b53 = b53 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g53 := Sparse.Dispatch.restored c53.2 (by decide +kernel)

def a54 := [R m272.1,R m271.1,R m270.1,R m269.1]

def b54 := (U a54).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c54 : {n : Nat // b54 = n} := by
  have h : b54 = b54 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g54 := Sparse.Dispatch.restored c54.2 (by decide +kernel)

def a55 := [R m268.1,R m267.1,R m278.1,R m277.1,R m276.1]

def b55 := (U a55).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c55 : {n : Nat // b55 = n} := by
  have h : b55 = b55 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g55 := Sparse.Dispatch.restored c55.2 (by decide +kernel)

def a56 := [R m275.1,R m274.1,R m273.1,R m282.1]

def b56 := (U a56).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c56 : {n : Nat // b56 = n} := by
  have h : b56 = b56 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g56 := Sparse.Dispatch.restored c56.2 (by decide +kernel)

def a57 := [R m281.1,R m280.1,R m279.1,R m287.1,R m286.1]

def b57 := (U a57).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c57 : {n : Nat // b57 = n} := by
  have h : b57 = b57 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g57 := Sparse.Dispatch.restored c57.2 (by decide +kernel)

def a58 := [R m285.1,R m284.1,R m283.1,R m291.1]

def b58 := (U a58).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c58 : {n : Nat // b58 = n} := by
  have h : b58 = b58 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g58 := Sparse.Dispatch.restored c58.2 (by decide +kernel)

def a59 := [R m290.1,R m289.1,R m288.1,R m295.1,R m294.1]

def b59 := (U a59).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c59 : {n : Nat // b59 = n} := by
  have h : b59 = b59 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g59 := Sparse.Dispatch.restored c59.2 (by decide +kernel)

def a60 := [R m293.1,R m292.1,R m299.1,R m298.1,R m297.1]

def b60 := (U a60).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c60 : {n : Nat // b60 = n} := by
  have h : b60 = b60 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g60 := Sparse.Dispatch.restored c60.2 (by decide +kernel)

def a61 := [R m296.1,R m302.1,R m301.1,R m300.1,R m306.1,R m305.1]

def b61 := (U a61).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c61 : {n : Nat // b61 = n} := by
  have h : b61 = b61 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g61 := Sparse.Dispatch.restored c61.2 (by decide +kernel)

def a62 := [R m304.1,R m303.1,R m313.1,R m312.1,R m311.1]

def b62 := (U a62).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c62 : {n : Nat // b62 = n} := by
  have h : b62 = b62 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g62 := Sparse.Dispatch.restored c62.2 (by decide +kernel)

def a63 := [R m310.1,R m309.1,R m308.1,R m307.1]

def b63 := (U a63).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c63 : {n : Nat // b63 = n} := by
  have h : b63 = b63 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g63 := Sparse.Dispatch.restored c63.2 (by decide +kernel)

def a64 := [R m320.1,R m319.1,R m318.1,R m317.1]

def b64 := (U a64).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c64 : {n : Nat // b64 = n} := by
  have h : b64 = b64 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g64 := Sparse.Dispatch.restored c64.2 (by decide +kernel)

def a65 := [R m316.1,R m315.1,R m314.1,R m325.1]

def b65 := (U a65).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c65 : {n : Nat // b65 = n} := by
  have h : b65 = b65 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g65 := Sparse.Dispatch.restored c65.2 (by decide +kernel)

def a66 := [R m324.1,R m323.1,R m322.1,R m321.1,R m330.1]

def b66 := (U a66).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c66 : {n : Nat // b66 = n} := by
  have h : b66 = b66 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g66 := Sparse.Dispatch.restored c66.2 (by decide +kernel)

def a67 := [R m329.1,R m328.1,R m327.1,R m326.1,R m335.1]

def b67 := (U a67).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c67 : {n : Nat // b67 = n} := by
  have h : b67 = b67 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g67 := Sparse.Dispatch.restored c67.2 (by decide +kernel)

def a68 := [R m334.1,R m333.1,R m332.1,R m331.1]

def b68 := (U a68).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c68 : {n : Nat // b68 = n} := by
  have h : b68 = b68 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g68 := Sparse.Dispatch.restored c68.2 (by decide +kernel)

def a69 := [R m338.1,R m337.1,R m336.1,R m343.1,R m342.1]

def b69 := (U a69).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c69 : {n : Nat // b69 = n} := by
  have h : b69 = b69 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g69 := Sparse.Dispatch.restored c69.2 (by decide +kernel)

def a70 := [R m341.1,R m340.1,R m339.1]

def b70 := (U a70).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c70 : {n : Nat // b70 = n} := by
  have h : b70 = b70 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g70 := Sparse.Dispatch.restored c70.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg1 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f77 f78) (Tape.Folder.link f79 (Tape.Folder.link f80 f81))) (Tape.Folder.link (Tape.Folder.link f82 f83) (Tape.Folder.link f84 (Tape.Folder.link f85 f86)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f87 f88) (Tape.Folder.link f89 (Tape.Folder.link f90 f91))) (Tape.Folder.link (Tape.Folder.link f92 (Tape.Folder.link f93 f94)) (Tape.Folder.link f95 (Tape.Folder.link f96 f97))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f98 f99) (Tape.Folder.link f100 (Tape.Folder.link f101 f102))) (Tape.Folder.link (Tape.Folder.link f103 f104) (Tape.Folder.link f105 (Tape.Folder.link f106 f107)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f108 f109) (Tape.Folder.link f110 (Tape.Folder.link f111 f112))) (Tape.Folder.link (Tape.Folder.link f113 (Tape.Folder.link f114 f115)) (Tape.Folder.link f116 (Tape.Folder.link f117 f118))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered1 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g35 g36) (TotalsOf.link g37 g38)) (TotalsOf.link (TotalsOf.link g39 g40) (TotalsOf.link g41 (TotalsOf.link g42 g43)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g44 g45) (TotalsOf.link g46 g47)) (TotalsOf.link (TotalsOf.link g48 g49) (TotalsOf.link g50 (TotalsOf.link g51 g52))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g53 g54) (TotalsOf.link g55 g56)) (TotalsOf.link (TotalsOf.link g57 g58) (TotalsOf.link g59 (TotalsOf.link g60 g61)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g62 g63) (TotalsOf.link g64 g65)) (TotalsOf.link (TotalsOf.link g66 g67) (TotalsOf.link g68 (TotalsOf.link g69 g70))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total1 : TotalsOf leg1.logs := gathered1

def checkpoint1 := total1.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache1 : {n : Nat // checkpoint1 = n} := by
  have h : checkpoint1 = checkpoint1 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net1 := total1.cache cache1.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
