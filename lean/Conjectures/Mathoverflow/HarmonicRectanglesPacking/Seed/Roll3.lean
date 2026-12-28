import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e506 := tape.bill axis 1008296 146878 (sectionQ pool 3969 22) 322 108214 0xeecdef6eedd77add7775776eeebf9fbff6b6d5556db7bddefafbbdbab7776f7b7af6ef6d5b776dbdddeef6eeddab5bdff7faabddfad55555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m506 : {n : Nat // e506 = n} := by
  have h : e506 = e506 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e507 := tape.bill axis 1008296 108214 (P m506.1) 333 160402 0x7bdd9dddf7f7befdf77beef5bbadddaeddef7bddf7bdededf7bdeed55b7b7ddd77fadb6d6b5dfdaadadab76fdb6aad6aef7bb9eedfda5d5dbb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m507 : {n : Nat // e507 = n} := by
  have h : e507 = e507 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e508 := tape.bill axis 1008296 160402 (P m507.1) 27 240988 0xb6f6edeee9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m508 : {n : Nat // e508 = n} := by
  have h : e508 = e508 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f146 := Tape.Logged.note
  (Tape.paid_next m506.2 (by decide +kernel)
  (Tape.paid_next m507.2 (by decide +kernel)
  (Tape.paid_stop m508.2 (by decide +kernel))))

def e509 := tape.bill axis 1008296 240988 (sectionQ pool 3991 28) 351 121345 0xedb6dbb6bbb6bbbbd7defbdbdbeed7eef77abbbbed7e16fb6eabf77bbbdddb5aeddf77bbbdbb76d6bbdefbbda7bddeeededdbb6add3bbaaeb5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m509 : {n : Nat // e509 = n} := by
  have h : e509 = e509 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e510 := tape.bill axis 1008296 121345 (P m509.1) 307 688641 0xddbdbbddb7deebadbdeeeeb7b67efbddef7dfbbeefbdbbaedeffaaaaaadff6adb6d5badb5b65555fbeaab6d6baedb6ed76b5aad6b555ad555b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m510 : {n : Nat // e510 = n} := by
  have h : e510 = e510 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e511 := tape.bill axis 1008296 688641 (P m510.1) 288 555616 0xaabedeabedb5bddbad6b556aaaab5adb6b5aaaaad55adb6dad6aaaab5b6d6db6d6aaaab5adad6db5ad54556b5b5b6db5ad55556b7dddb5bb6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m511 : {n : Nat // e511 = n} := by
  have h : e511 = e511 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e512 := tape.bill axis 1008296 555616 (P m511.1) 305 53391 0x6dabb6bbb6b76aeed5a6db56ed5d5da576bbb574dbb56bb5b5bdf7bf776efdfbf7bfbf7bef79f7ededefbeefbefbdbefbbbddfffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m512 : {n : Nat // e512 = n} := by
  have h : e512 = e512 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f147 := Tape.Logged.note
  (Tape.paid_next m509.2 (by decide +kernel)
  (Tape.paid_next m510.2 (by decide +kernel)
  (Tape.paid_next m511.2 (by decide +kernel)
  (Tape.paid_stop m512.2 (by decide +kernel)))))

def e513 := tape.bill axis 1008296 53391 (sectionQ pool 4019 38) 358 94524 0xf7ddef777f7ecfdf7befdd7bdedbb6d7eb555f9df77df7dfbefbdd7efbdedef7b5b5d6dafeddb755b6aaadb6d556aaad56abf7eef6fbb5deea9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m513 : {n : Nat // e513 = n} := by
  have h : e513 = e513 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e514 := tape.bill axis 1008296 94524 (P m513.1) 325 8955 0xddb7bdaebddbbbb6f56dadadadbefab6b5bab5db555f7b6adf5fadabbaddbeffbdfbef7df76f6feefdf7aeeef6dd5add6ededdbb5ad56db4dd3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m514 : {n : Nat // e514 = n} := by
  have h : e514 = e514 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e515 := tape.bill axis 1008296 8955 (P m514.1) 337 253025 0xbf56b5bb76edd555adb66ed5ad6b5b5577b6d77bbbddddb75d6b7dfb77bddefbbdf7dfbef7df76ef6b6fbbddcedf6ebbdb3dddbddb75d6f5bb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m515 : {n : Nat // e515 = n} := by
  have h : e515 = e515 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e516 := tape.bill axis 1008296 253025 (P m515.1) 158 794168 0x6f6d6b5557df7debef7befbdfb76fddedbaf6fbdef7decd6eb7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m516 : {n : Nat // e516 = n} := by
  have h : e516 = e516 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f148 := Tape.Logged.note
  (Tape.paid_next m513.2 (by decide +kernel)
  (Tape.paid_next m514.2 (by decide +kernel)
  (Tape.paid_next m515.2 (by decide +kernel)
  (Tape.paid_stop m516.2 (by decide +kernel)))))

def e517 := tape.bill axis 1008296 794168 (sectionQ pool 4057 41) 356 208999 0xf5b6bbafb75df56bdeab6dab5adeeefbdef7d6f7aebf6b55bd6db6f77bdb76dadeefbdfb5db56dbdd7bbf7df7f7befb76adae9dbcfbefdeefde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m517 : {n : Nat // e517 = n} := by
  have h : e517 = e517 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e518 := tape.bill axis 1008296 208999 (P m517.1) 335 68748 0xf75bb77f7f777dfbef777edffb66bb5bb5f7bbaabedb5abbabfdedb7b7bb77ddebabbb6edd76f55777b576aebb9eb7b6bb74cefab56d6d76df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m518 : {n : Nat // e518 = n} := by
  have h : e518 = e518 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e519 := tape.bill axis 1008296 68748 (P m518.1) 229 85085 0xbeb5b6edd4bdf6b55ddbbbbab75defdefdefdeed776dbbd76d7bdabddbeed777576eeeafd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m519 : {n : Nat // e519 = n} := by
  have h : e519 = e519 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f149 := Tape.Logged.note
  (Tape.paid_next m517.2 (by decide +kernel)
  (Tape.paid_next m518.2 (by decide +kernel)
  (Tape.paid_stop m519.2 (by decide +kernel))))

def e520 := tape.bill axis 1008296 85085 (sectionQ pool 4098 54) 328 239302 0xf777aef6ed7bf7df7eed7f7df5dbefdf7aaeb7d3eefeeeeafdabafffffaaaaaadef6b75afb7e77bbdf76ed6aaad6fbfbd35f7776b6f6bfbdb6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m520 : {n : Nat // e520 = n} := by
  have h : e520 = e520 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e521 := tape.bill axis 1008296 239302 (P m520.1) 360 379808 0xf77b5eeeefdf7df7bafbdddf6aedfddb77deb5fad9adfdf7db57ec76cfbed77bf7ddf775fbdfbeedde5edeedef775aff5b6eeed77aeeaeae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m521 : {n : Nat // e521 = n} := by
  have h : e521 = e521 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e522 := tape.bill axis 1008296 379808 (P m521.1) 351 78091 0x5775f7eef7efbddddb6b5d6a7b76eeef7b9dddfeeefbaf5b6ab7deeed77b77aaabf7bddfb76fedabd555557bd776eb6f776bdf7efdef777bdef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m522 : {n : Nat // e522 = n} := by
  have h : e522 = e522 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e523 := tape.bill axis 1008296 78091 (P m522.1) 201 39148 0x2edeeddbbb3f7beef7bdf7defbbbedbbbbaf77bdddef7bedbdad57bb7ee7df36bbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m523 : {n : Nat // e523 = n} := by
  have h : e523 = e523 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f150 := Tape.Logged.note
  (Tape.paid_next m520.2 (by decide +kernel)
  (Tape.paid_next m521.2 (by decide +kernel)
  (Tape.paid_next m522.2 (by decide +kernel)
  (Tape.paid_stop m523.2 (by decide +kernel)))))

def e524 := tape.bill axis 1008296 39148 (sectionQ pool 4152 42) 341 281272 0x77efdbfdeff5addedd75deddfebb76edfaaddb5d7db77777b7b6b6dd6b5adededadededb6b5ad6b777b5b7bbbdad6b5aeeef77b7b6d7f777ba9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m524 : {n : Nat // e524 = n} := by
  have h : e524 = e524 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e525 := tape.bill axis 1008296 281272 (P m524.1) 326 518583 0x5db6edb6ddd57b55b6ddebbaddd655ddaedbbadb776db5daab8ffeef7f7fbedb6eddbdffdb3dff7ff76e36f7bbbbeffb5d5fbabbeddafdfdbf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m525 : {n : Nat // e525 = n} := by
  have h : e525 = e525 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e526 := tape.bill axis 1008296 518583 (P m525.1) 279 751681 0x5adaad56ab556ab55aadab55b6faadbaeddab5ddab6f6d7ddffeb5fdb6db5b6d6aad555555555555555ad5adb6b6db6b6b5ab5aaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m526 : {n : Nat // e526 = n} := by
  have h : e526 = e526 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e527 := tape.bill axis 1008296 751681 (P m526.1) 254 970900 0xaaf7deaaaaaaaaaaaab5adadb6dad6ad55555555555556b5b5b6db5aab555555f55555555555555555555556aaaaaaaaaaaab6aaaaaaaaaaaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m527 : {n : Nat // e527 = n} := by
  have h : e527 = e527 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e528 := tape.bill axis 1008296 970900 (P m527.1) 118 442154 0x5abedadbd6eaf6f77b6eddddbb55f6edddbaedbb6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m528 : {n : Nat // e528 = n} := by
  have h : e528 = e528 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f151 := Tape.Logged.note
  (Tape.paid_next m524.2 (by decide +kernel)
  (Tape.paid_next m525.2 (by decide +kernel)
  (Tape.paid_next m526.2 (by decide +kernel)
  (Tape.paid_next m527.2 (by decide +kernel)
  (Tape.paid_stop m528.2 (by decide +kernel))))))

def e529 := tape.bill axis 1008296 442154 (sectionQ pool 4194 12) 311 137502 0xb75b6ddbb557b5addad576ddd75b4edb75dbaed5db6adb6d757bfffff55b7afd756af5afbeeeeaddddededbeaef76f77bb6eddd5bbbaecdeeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m529 : {n : Nat // e529 = n} := by
  have h : e529 = e529 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e530 := tape.bill axis 1008296 137502 (P m529.1) 343 987676 0xb7b767debbb6f6ddddb5bbbb5adf7bdf7bdeef7defb6b5beed5dbeeeeeeddef6f7add3b77bdddddeeeddd6beff5bb76eeed6b6dbbabbdad6b5b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m530 : {n : Nat // e530 = n} := by
  have h : e530 = e530 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e531 := tape.bill axis 1008296 987676 (P m530.1) 188 1006969 0xdaf7befdbf7bef7dfbefb7ef7b5edad52eef76b6deebddddbdd5dddddabadd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m531 : {n : Nat // e531 = n} := by
  have h : e531 = e531 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f152 := Tape.Logged.note
  (Tape.paid_next m529.2 (by decide +kernel)
  (Tape.paid_next m530.2 (by decide +kernel)
  (Tape.paid_stop m531.2 (by decide +kernel))))

def e532 := tape.bill axis 1008296 1006969 (sectionQ pool 4206 38) 305 68039 0xffffffff5aeaf7fffffaad56dfabb7d55fddfb6dbefdbcefaaab6ed77dbb7bdef7bb6eeef6daddeef56f77e7ebafebb7b7deeb7df6b7baab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m532 : {n : Nat // e532 = n} := by
  have h : e532 = e532 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e533 := tape.bill axis 1008296 68039 (P m532.1) 339 215635 0xfbb6d6b57b7b5a77bbdf677debb5deeededdded76f7ddf7bbbbb6dbbdaf77eef6dedaeb3efbddddf775addb76ebd5baded776eb5bdbaedbdd7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m533 : {n : Nat // e533 = n} := by
  have h : e533 = e533 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e534 := tape.bill axis 1008296 215635 (P m533.1) 281 731000 0xeeddddedddb56dab6adb576d5ab76aed56adb54aedab6bb5bb56d7d4b5555556b56b5ad5ad5555555adb6b5adad5555555ad6d6b5b5ad555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m534 : {n : Nat // e534 = n} := by
  have h : e534 = e534 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e535 := tape.bill axis 1008296 731000 (P m534.1) 184 997833 0x15adb6b5ab5aaaaaaab5b5ad6db5aaaaaaab5ab5adb6b55555556b56b5b6d6b56aaaafdfdab7d779 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m535 : {n : Nat // e535 = n} := by
  have h : e535 = e535 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f153 := Tape.Logged.note
  (Tape.paid_next m532.2 (by decide +kernel)
  (Tape.paid_next m533.2 (by decide +kernel)
  (Tape.paid_next m534.2 (by decide +kernel)
  (Tape.paid_stop m535.2 (by decide +kernel)))))

def e536 := tape.bill axis 1008296 997833 (sectionQ pool 4244 43) 264 1007958 0x3fffffffd6aaaedb7dff5abdfbbef7bb77bb5ebbdef7df7d5bb734ddef55555b6d52bddaeeeeb6eedb75bbeed4b6ab5aba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m536 : {n : Nat // e536 = n} := by
  have h : e536 = e536 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e537 := tape.bill axis 1008296 1007958 (P m536.1) 195 970769 0x7fffffffffffffffffeaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5557eaaaaaaaaaad555555555555aaaaaaaaaaaaadaaaaaaaaaaaaadaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m537 : {n : Nat // e537 = n} := by
  have h : e537 = e537 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e538 := tape.bill axis 1008296 970769 (P m537.1) 257 407199 0xaaaaaab6aaaaaaaaaaaab6aaaaaaaaaaaaaaaaaaaaaaaaaaab6aaaaaaaaaaaaab6aaaaaaaaaaaaab6aadad6dd6ad6ed6daabbaaeb6adb5bdbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m538 : {n : Nat // e538 = n} := by
  have h : e538 = e538 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e539 := tape.bill axis 1008296 407199 (P m538.1) 353 195545 0xb7bbbdbab556ededaedbdef6d577bbb5bdaf6eddefbf7dbdf75b6ebbddd7df7bdf77766e9dbddefdefdb6db7dfb3def7776def6eef6ef77bdfd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m539 : {n : Nat // e539 = n} := by
  have h : e539 = e539 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e540 := tape.bill axis 1008296 195545 (P m539.1) 350 877366 0x77dfb6f76f77bdbddf6bdf77bdd555b6d6eed7b7fbefbf6d6df5db7b6dafb6db6eddbdadb6d3b76eddf56b5b6d6b5ad6f9cef5fdeefefefd555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m540 : {n : Nat // e540 = n} := by
  have h : e540 = e540 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e541 := tape.bill axis 1008296 877366 (P m540.1) 277 302159 0xb6b5aaaaaaaaaaaaaaaaaad6b6dad6aaaaaaaaaaaaaaad6b6dad6aaaaaaaaaaaaaaaaab5ad6aaaaaaaaaaabf7dbf7def757b75dbbee77eb5efd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m541 : {n : Nat // e541 = n} := by
  have h : e541 = e541 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e542 := tape.bill axis 1008296 302159 (P m541.1) 360 658261 0x777dedeeeeddefbdaf77b7bdefdeeef5bb776e7bbf7befbef6fba7b6ddef77dfb8f77bddf6f7bbaf6f77bdf77efdbf7befbbdededdbaf7bbeef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m542 : {n : Nat // e542 = n} := by
  have h : e542 = e542 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e543 := tape.bill axis 1008296 658261 (P m542.1) 294 1001626 0xbafbbf6efbddddeed773bbdf7def7beef7deef6ab5ab7bbeef96f767b6fbdbba5aeddadcedadaeeeef6d6ffbb7776eb3dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m543 : {n : Nat // e543 = n} := by
  have h : e543 = e543 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f154 := Tape.Logged.note
  (Tape.paid_next m536.2 (by decide +kernel)
  (Tape.paid_next m537.2 (by decide +kernel)
  (Tape.paid_next m538.2 (by decide +kernel)
  (Tape.paid_next m539.2 (by decide +kernel)
  (Tape.paid_next m540.2 (by decide +kernel)
  (Tape.paid_next m541.2 (by decide +kernel)
  (Tape.paid_next m542.2 (by decide +kernel)
  (Tape.paid_stop m543.2 (by decide +kernel)))))))))

def e544 := tape.bill axis 1008296 1001626 (sectionQ pool 4287 21) 308 895865 0x7d55aaaaad6ad5b56eddadd7b7756b56b36bdd6db5aeda6dedfff6bed55777baebddd9ab77bbb6dddd9db76def77776f6fb77b6efbaf7aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m544 : {n : Nat // e544 = n} := by
  have h : e544 = e544 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e545 := tape.bill axis 1008296 895865 (P m544.1) 314 30401 0x1557aeddabdddbd6f6baf6bb6edf6eed77776deedbb6bb7737b7bdeef6d7deaaaaaaaaadb5aeedb57aef77b56f6b6eb6d5bdd76fcef5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m545 : {n : Nat // e545 = n} := by
  have h : e545 = e545 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f155 := Tape.Logged.note
  (Tape.paid_next m544.2 (by decide +kernel)
  (Tape.paid_stop m545.2 (by decide +kernel)))

def e546 := tape.bill axis 1008296 30401 (sectionQ pool 4308 9) 326 1158 0xfbfbdeefbef3ef7dbfbdef76fdf7777777dcf7eef6f7df76f6fbbfb5dddfbdddf77777dfffffffffaaaab555bbb677beef773ef7bedbddb7bbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m546 : {n : Nat // e546 = n} := by
  have h : e546 = e546 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e547 := tape.bill axis 1008296 1158 (P m546.1) 131 5372 0x2ef6eab36d56aeeedddb5bb6eeed5555effffbbdfbffdd755d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m547 : {n : Nat // e547 = n} := by
  have h : e547 = e547 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f156 := Tape.Logged.note
  (Tape.paid_next m546.2 (by decide +kernel)
  (Tape.paid_stop m547.2 (by decide +kernel)))

def e548 := tape.bill axis 1008296 5372 (sectionQ pool 4317 46) 318 917253 0xb5addaa76eab5a6b6addad6b6f77776b5ad6aded5ddad6bf5ad6b56f6f6eddbbb56b76eddddb6db56ed5bbbd5e9b6b6add6b6ebad6a6edad4ce false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m548 : {n : Nat // e548 = n} := by
  have h : e548 = e548 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e549 := tape.bill axis 1008296 917253 (P m548.1) 310 716096 0xeeab76d35ab76d756f6edd6b6f556daab6aab6ab6daadb55b6adb55b55b55bf6db6f6f77bbda6dbaeb5adedeef777777776eaaad6bbddeed55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m549 : {n : Nat // e549 = n} := by
  have h : e549 = e549 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e550 := tape.bill axis 1008296 716096 (P m549.1) 317 108279 0xeb5aeeeddad6b5ab76db5addbb7776dadb6ededeeb55eff75775dbaeddb7bdddefbeb6db6f5b6d7555bbaaaaaaabf7e76eb7eebb5d6ddef7bbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m550 : {n : Nat // e550 = n} := by
  have h : e550 = e550 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e551 := tape.bill axis 1008296 108279 (P m550.1) 340 92295 0xddfbdefbb6eedb777777bf7addaaead56d5b76dab5aaaaaabedb6aed6adad35bbdcfbeefddbbef7efbf7ddddf7cf777db57edf76daeab6b777b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m551 : {n : Nat // e551 = n} := by
  have h : e551 = e551 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e552 := tape.bill axis 1008296 92295 (P m551.1) 340 156118 0xedeedb6db5bd7bdbb7b7bb6dbeedd5dddb6aeeedbb6eded7bbb6db76d5addad5bb757bbab5b6bdeeef76edeef7777b6ddbeeaeeed7bef77b6d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m552 : {n : Nat // e552 = n} := by
  have h : e552 = e552 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e553 := tape.bill axis 1008296 156118 (P m552.1) 343 600886 0xef7bbbabb7777dd5bbdadb56dbb65757abbb7775776dbb76baeed4db6fddbdddeeeddbaf7bdddefbedeef7bd9dedad7b7bdddf7ddeddedb7efe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m553 : {n : Nat // e553 = n} := by
  have h : e553 = e553 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e554 := tape.bill axis 1008296 600886 (P m553.1) 247 57305 0x36dab5bbb7defbbbbb4d7bddb6dfaad6b6dae7fbedeefbdb5af7beeeeda77cef766eeb5e7bbdeddeed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m554 : {n : Nat // e554 = n} := by
  have h : e554 = e554 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f157 := Tape.Logged.note
  (Tape.paid_next m548.2 (by decide +kernel)
  (Tape.paid_next m549.2 (by decide +kernel)
  (Tape.paid_next m550.2 (by decide +kernel)
  (Tape.paid_next m551.2 (by decide +kernel)
  (Tape.paid_next m552.2 (by decide +kernel)
  (Tape.paid_next m553.2 (by decide +kernel)
  (Tape.paid_stop m554.2 (by decide +kernel))))))))

def e555 := tape.bill axis 1008296 57305 (sectionQ pool 4363 24) 330 898662 0x6f7adf7efded6eeedef6eb5addeeeddb5adbb76eddb75d57bf77dabf777efdf7f7fb9f7def76adb5ef7deab6aad555aaaaaaaaab6aab555b555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m555 : {n : Nat // e555 = n} := by
  have h : e555 = e555 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e556 := tape.bill axis 1008296 898662 (P m555.1) 246 854767 0x55555555756ad5556aaadaaab6b556ad5556aaadaaab6b55a01d555555555555555555555556aaaaab56aab6aab555b555aaad5555555aaadaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m556 : {n : Nat // e556 = n} := by
  have h : e556 = e556 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e557 := tape.bill axis 1008296 854767 (P m556.1) 272 813973 0x56aabfdad55ad6b5aab5ad6aaadb6d6ab5b6b556b5ad555bd56b555ad556b5aad6b55ad6aab5aaad6b556d6ded556d556b55ad556d556b55aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m557 : {n : Nat // e557 = n} := by
  have h : e557 = e557 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e558 := tape.bill axis 1008296 813973 (P m557.1) 244 476605 0xadaaad6ab5abeaaab556aad56aad55aab55555aab5555555f7fffffffffffffffdfd56b6db6db6ddbb76ed6aaaaab5b6da6db6eddbb76b5575a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m558 : {n : Nat // e558 = n} := by
  have h : e558 = e558 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e559 := tape.bill axis 1008296 476605 (P m558.1) 316 159235 0xdb693b76eeeebaead6aad6b6dba76eeeeddbb5ad555abeaad6b6d3b76edb5aeaaaab5adb6dbb76edb5ab5aab77f79fbddef7df77bf7bbdfbf7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m559 : {n : Nat // e559 = n} := by
  have h : e559 = e559 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e560 := tape.bill axis 1008296 159235 (P m559.1) 356 138441 0xfbddbdafbdf7bef6bf75f7bdecddddf7bf77bbf7ef6fbeefdbef56fd55b7eeeb77b6ef77ddef7eef6def76ee77b6f7bddd73ddb7bbedebeef6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m560 : {n : Nat // e560 = n} := by
  have h : e560 = e560 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e561 := tape.bill axis 1008296 138441 (P m560.1) 344 122856 0x5bf77addbbbd7deeeeedf76eef7be96edf6ebbbceeddddef75f6f7beedebddd3af7bdbd77bbdaed67b6dbbdddebb7bdeeb5bddf6def5eee77ab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m561 : {n : Nat // e561 = n} := by
  have h : e561 = e561 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e562 := tape.bill axis 1008296 122856 (P m561.1) 270 884205 0xb7bb6eeef7ef776eef7bdedb7b776ed6afbeef6f800001aaaaaaaaaaaaaeaaad6b5555555555adb55555555556daaaaaaaaaaad6b5555555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m562 : {n : Nat // e562 = n} := by
  have h : e562 = e562 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e563 := tape.bill axis 1008296 884205 (P m562.1) 256 861104 0xad6b555555555ad6b5555555555ad6b5555555555ad6b5555555555adb6d555555f5555ab5adb6b5ab5aaaaaaaaad6b6dad6d6b555555555ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m563 : {n : Nat // e563 = n} := by
  have h : e563 = e563 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e564 := tape.bill axis 1008296 861104 (P m563.1) 266 766392 0x6dadb6b5ab55555556b5b5b6db5ad5aaaaaaab5ab5b6db5b6d6aad5555555adad6db6d6ad6aad555555ad6db5ad5555556d6b5aaaaaaab5ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m564 : {n : Nat // e564 = n} := by
  have h : e564 = e564 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e565 := tape.bill axis 1008296 766392 (P m564.1) 267 1001480 0xaaaaaad6b6dad6aaaaaaad6db6d6b55555556b5ad5555555adb6b5aaaaaaab5adb6dad5576d6b556aaaab5b6d6db6db6b4aab55555a9b6b6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m565 : {n : Nat // e565 = n} := by
  have h : e565 = e565 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e566 := tape.bill axis 1008296 1001480 (P m565.1) 178 955577 0x6dad6aad55556b6dadb6db6d6b55555556ad6b6db6db5b6d6aaaaaaad6b6db6db6db6b55bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m566 : {n : Nat // e566 = n} := by
  have h : e566 = e566 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f158 := Tape.Logged.note
  (Tape.paid_next m555.2 (by decide +kernel)
  (Tape.paid_next m556.2 (by decide +kernel)
  (Tape.paid_next m557.2 (by decide +kernel)
  (Tape.paid_next m558.2 (by decide +kernel)
  (Tape.paid_next m559.2 (by decide +kernel)
  (Tape.paid_next m560.2 (by decide +kernel)
  (Tape.paid_next m561.2 (by decide +kernel)
  (Tape.paid_next m562.2 (by decide +kernel)
  (Tape.paid_next m563.2 (by decide +kernel)
  (Tape.paid_next m564.2 (by decide +kernel)
  (Tape.paid_next m565.2 (by decide +kernel)
  (Tape.paid_stop m566.2 (by decide +kernel)))))))))))))

def e567 := tape.bill axis 1008296 955577 (sectionQ pool 4387 22) 321 41038 0xfff556aab755b5addb6edb759dbaeabb56dbb6ead6eeeedbb77bbbb77bded7b6bf7debdedddfbdf7d77ffffdef77f5f7ef6c7b7df77ddfbf76f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m567 : {n : Nat // e567 = n} := by
  have h : e567 = e567 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e568 := tape.bill axis 1008296 41038 (P m567.1) 324 667627 0x5cfdfbbf5ef75f7ddf7b3ecef7def7defbbdcf7bbbbefbbbd55555aaaaaab55ef7bdabddbddf6aaf6db6db6b556aaaab5adadb6dad6d6aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m568 : {n : Nat // e568 = n} := by
  have h : e568 = e568 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e569 := tape.bill axis 1008296 667627 (P m568.1) 92 958745 0xad6b6dadb6b5aaaaab7ddefbbddfef5ddd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m569 : {n : Nat // e569 = n} := by
  have h : e569 = e569 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f159 := Tape.Logged.note
  (Tape.paid_next m567.2 (by decide +kernel)
  (Tape.paid_next m568.2 (by decide +kernel)
  (Tape.paid_stop m569.2 (by decide +kernel))))

def e570 := tape.bill axis 1008296 958745 (sectionQ pool 4409 20) 338 29008 0x7d6b6db69d55dbb77b6eeceeebbececf7addbf6d7deaaeeeed7776dd6d57d7afbbeeadfddefbdf5ad6aab5f6f5fbdf7dfbd7aee577dfb7defb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m570 : {n : Nat // e570 = n} := by
  have h : e570 = e570 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e571 := tape.bill axis 1008296 29008 (P m570.1) 353 410487 0xaf5dfbf7f7ceef6d55dad6db3eedbbeb6ddbbbbbaefbb7df7df7b3dbefbbded5a6ededededdbb7bdbb7b7bbdddb7daedb6d6b5f7b5ad55ad6f6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m571 : {n : Nat // e571 = n} := by
  have h : e571 = e571 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e572 := tape.bill axis 1008296 410487 (P m571.1) 118 319756 0xef6efbb7b6b6edabdfed6eceeeed7bddbded555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m572 : {n : Nat // e572 = n} := by
  have h : e572 = e572 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f160 := Tape.Logged.note
  (Tape.paid_next m570.2 (by decide +kernel)
  (Tape.paid_next m571.2 (by decide +kernel)
  (Tape.paid_stop m572.2 (by decide +kernel))))

def e573 := tape.bill axis 1008296 319756 (sectionQ pool 4429 21) 345 98105 0xddebb75daddb6f6a6dedd777bbbabbeeed335bdbdddedef76f6f6eeeb6aef7bd76dbdd7b6fafb7777aecdbbbdebb5baee7d56dbf77bef7de9ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m573 : {n : Nat // e573 = n} := by
  have h : e573 = e573 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e574 := tape.bill axis 1008296 98105 (P m573.1) 236 979808 0x777bd77bdf74ed6d00000006aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m574 : {n : Nat // e574 = n} := by
  have h : e574 = e574 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e575 := tape.bill axis 1008296 979808 (P m574.1) 233 949647 0x5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aaaaaaaaaaaaaaaaaab55555555555555555555b55555555555555555555aaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m575 : {n : Nat // e575 = n} := by
  have h : e575 = e575 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e576 := tape.bill axis 1008296 949647 (P m575.1) 238 922593 0x5555556aaaaaaaaaaaaaaaaaaaab6b55555555555555555556db55555555555555555556b6d6aaaaaaaaaaaaaaaaab5ad6aaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m576 : {n : Nat // e576 = n} := by
  have h : e576 = e576 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e577 := tape.bill axis 1008296 922593 (P m576.1) 243 895824 0x555b6daaaaaaaaaaaaaaaaaaab5b6b5aaaaaaaaaaaaaaaaaaab5ad6aaaaaaaaaaaaaaaaaaaadb6d6aaaaaaaaaaaaaaaaaaab6dad6aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m577 : {n : Nat // e577 = n} := by
  have h : e577 = e577 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e578 := tape.bill axis 1008296 895824 (P m577.1) 247 872943 0x55555555556b6db55555555555555555556b5b6db5aaaaaaaaaaaaaaaaaaaab5b6db55555555555555555555adb6db6db5aaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m578 : {n : Nat // e578 = n} := by
  have h : e578 = e578 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e579 := tape.bill axis 1008296 872943 (P m578.1) 266 877009 0xaaab5ad6aaaaaaaaaaaaaaaaaaaaab5adb6b5aaaaaaaaaaaaaaaaaaaab5b6db5aaaaaaaaaaaaaaaaaaaab5adb6db6d6aaafdf77db6dedb7ad3d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m579 : {n : Nat // e579 = n} := by
  have h : e579 = e579 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e580 := tape.bill axis 1008296 877009 (P m579.1) 236 971703 0x6f77a57bdedf7de000006aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m580 : {n : Nat // e580 = n} := by
  have h : e580 = e580 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e581 := tape.bill axis 1008296 971703 (P m580.1) 238 934522 0xaaaaaab6aaaaaaaaaaaadaaaaaaaaaaaaaaaaaaaaaaaaaab6d5555555555555aaaaaaaaaaaaab6d5555555555555b5aaaaaaaaaaaaadaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m581 : {n : Nat // e581 = n} := by
  have h : e581 = e581 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e582 := tape.bill axis 1008296 934522 (P m581.1) 240 899250 0x5555555ad6aaaaaaaaaaaaad6aaaaaaaaaaaaad6aaaaaaaaaaaaaab6aaaaaaaaaaaaab6d6aaaaaaaaaaaad6b5aaaaaaaaaaaaaad6daaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m582 : {n : Nat // e582 = n} := by
  have h : e582 = e582 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e583 := tape.bill axis 1008296 899250 (P m582.1) 247 869881 0xaaaab5b6b5555555555555adb555555555555556db6aaaaaaaaaaaaab5b6b555555555555555b6daaaaaaaaaaaaaaadb6daaaaaaaaaaaaaab6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m583 : {n : Nat // e583 = n} := by
  have h : e583 = e583 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e584 := tape.bill axis 1008296 869881 (P m583.1) 254 841154 0xb6b55555555555555ad6b55555555555555ad6db5aaaaaaaaaaaaaaad6b5aaaaaaaaaaaaad6b6db6b55555555555555ad6db5ad5555557af6ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m584 : {n : Nat // e584 = n} := by
  have h : e584 = e584 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e585 := tape.bill axis 1008296 841154 (P m584.1) 139 7961 0x1bded6d5ad6edef6ddf7bb6fddbdeddadedb6eefed6fddbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m585 : {n : Nat // e585 = n} := by
  have h : e585 = e585 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f161 := Tape.Logged.note
  (Tape.paid_next m573.2 (by decide +kernel)
  (Tape.paid_next m574.2 (by decide +kernel)
  (Tape.paid_next m575.2 (by decide +kernel)
  (Tape.paid_next m576.2 (by decide +kernel)
  (Tape.paid_next m577.2 (by decide +kernel)
  (Tape.paid_next m578.2 (by decide +kernel)
  (Tape.paid_next m579.2 (by decide +kernel)
  (Tape.paid_next m580.2 (by decide +kernel)
  (Tape.paid_next m581.2 (by decide +kernel)
  (Tape.paid_next m582.2 (by decide +kernel)
  (Tape.paid_next m583.2 (by decide +kernel)
  (Tape.paid_next m584.2 (by decide +kernel)
  (Tape.paid_stop m585.2 (by decide +kernel))))))))))))))

def e586 := tape.bill axis 1008296 7961 (sectionQ pool 4450 26) 291 468655 0x55adb6db6aaad6dbb75d556db6db6b55adb6dad6aad6b6db75d555a9dbb75d755b6db6db6b5ad4db76daaab5b6db6dad6b5a9b6db6d6b5adb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m586 : {n : Nat // e586 = n} := by
  have h : e586 = e586 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e587 := tape.bill axis 1008296 468655 (P m586.1) 291 444186 0xb6d6b5ad6db6db6b5ad4db6ddbaebaaab5bb76ebaaab5adb6dd75556a6d36edad6aaad6eddbaeaaad6b6db6db5ad56936ddbb75d555ad36db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m587 : {n : Nat // e587 = n} := by
  have h : e587 = e587 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e588 := tape.bill axis 1008296 444186 (P m587.1) 295 517035 0xb5aaab5b6db6db6b555b4ddbb76ebaaab536db74db6d55a96db69dbaebaab5adb6dbb75d75556a6d36edb6daab5adb6dbb76eddad6b5b6db76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m588 : {n : Nat // e588 = n} := by
  have h : e588 = e588 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e589 := tape.bill axis 1008296 517035 (P m588.1) 295 400733 0xddbb5ad552d6dbb76ed6b5556b6da6e9dbaeaaaadb6db6dbb6d6b556b5b6db76eddbaaaaad6b76eddbb5ad55ad6db76eddbb76b5556b6db6edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m589 : {n : Nat // e589 = n} := by
  have h : e589 = e589 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e590 := tape.bill axis 1008296 400733 (P m589.1) 298 659574 0x5ddfdeeedddddd5eeddbbbb5ab4dabbf7abeffabddeefefad6b5aad6b556b6aaad6b5ad6dad555b6aab5ad6ab5ad555ad6ab5ad6aaad6d55ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m590 : {n : Nat // e590 = n} := by
  have h : e590 = e590 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e591 := tape.bill axis 1008296 659574 (P m590.1) 279 417731 0xb5aab6d2ab5ad6b556db6aab5ad6aad6b5ad6b6db6aab5ad6aad6b5ad56db6d6ab5b6daab5ad6b556b5ad555ad7fad6b5a4db76db5aaab5addb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m591 : {n : Nat // e591 = n} := by
  have h : e591 = e591 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e592 := tape.bill axis 1008296 417731 (P m591.1) 295 518486 0xb76ed6aab6db6eddbaeaad6b6da6edd6b5556b6ddbbbb5ad555addba76eddad555ad5bb76eddad555adb6deddbb5aaab5addbbbb76b5556b536 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m592 : {n : Nat // e592 = n} := by
  have h : e592 = e592 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e593 := tape.bill axis 1008296 518486 (P m592.1) 282 574175 0x6eddbb76b5aad6db56eafb56b56b56b5b5ad6d6b56b56b556b5b5adad6d56b56b5b5ad6aad6ad6b5b55ad5ad6b6b5ad55ad6b6b5ad5ad6b6ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m593 : {n : Nat // e593 = n} := by
  have h : e593 = e593 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e594 := tape.bill axis 1008296 574175 (P m593.1) 338 88383 0x56a9b55ad5ad6b5b55b6b5b6d55fbff6f77bf76eeed77deefbfbdf7ef7df5daef77ef7ddeeef76bbf77db6fbbbdedd6dbbbbdbdbbb77bd7bbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m594 : {n : Nat // e594 = n} := by
  have h : e594 = e594 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e595 := tape.bill axis 1008296 88383 (P m594.1) 277 827799 0x5deed6bbed352aaaaab556b5b5b6db65b6b56bdf55555556aaaaaaaadb6aaaabf5adb6db6d6b556aaaaaaad5ad6deded6b555555556b6daaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m595 : {n : Nat // e595 = n} := by
  have h : e595 = e595 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e596 := tape.bill axis 1008296 827799 (P m595.1) 255 676786 0x5555f5555555adb6b6dadb6b5aaaaabdf0000f5555555555557f55555556b555555556aaaabfdb5aaaaaaab5ad6b55555556b6db5aab55555aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m596 : {n : Nat // e596 = n} := by
  have h : e596 = e596 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e597 := tape.bill axis 1008296 676786 (P m596.1) 244 159189 0x5adb6db6d6b55effffffffffef6aaaaaab6daaaaaaaaab5ad7dadad5555555ad6db5adad6aabf7fffffffffffaeddbaef6ddaf6ced7bdeeebbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m597 : {n : Nat // e597 = n} := by
  have h : e597 = e597 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e598 := tape.bill axis 1008296 159189 (P m597.1) 340 142701 0x5edeef6f6db6ef76d5dbdddbb7db4edef776adcf7bef6d777b6dafbdddeddbdeddaf7becdef6edefb6edbbeeded76fbb7ddb777b7b2ed77beed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m598 : {n : Nat // e598 = n} := by
  have h : e598 = e598 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e599 := tape.bill axis 1008296 142701 (P m598.1) 331 148021 0xadbef776ad6ddf76eebb7bdddeeebdbddbbbb6fdf73deedadb5b7dfbddf77beeeddabb6d7dad6d56db75ff7d6adb55b6addbbb5557fbab7777a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m599 : {n : Nat // e599 = n} := by
  have h : e599 = e599 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e600 := tape.bill axis 1008296 148021 (P m599.1) 82 444981 0x1bdddddbedaef77ddbbbbbab76e9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m600 : {n : Nat // e600 = n} := by
  have h : e600 = e600 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f162 := Tape.Logged.note
  (Tape.paid_next m586.2 (by decide +kernel)
  (Tape.paid_next m587.2 (by decide +kernel)
  (Tape.paid_next m588.2 (by decide +kernel)
  (Tape.paid_next m589.2 (by decide +kernel)
  (Tape.paid_next m590.2 (by decide +kernel)
  (Tape.paid_next m591.2 (by decide +kernel)
  (Tape.paid_next m592.2 (by decide +kernel)
  (Tape.paid_next m593.2 (by decide +kernel)
  (Tape.paid_next m594.2 (by decide +kernel)
  (Tape.paid_next m595.2 (by decide +kernel)
  (Tape.paid_next m596.2 (by decide +kernel)
  (Tape.paid_next m597.2 (by decide +kernel)
  (Tape.paid_next m598.2 (by decide +kernel)
  (Tape.paid_next m599.2 (by decide +kernel)
  (Tape.paid_stop m600.2 (by decide +kernel))))))))))))))))

def e601 := tape.bill axis 1008296 444981 (sectionQ pool 4476 18) 323 579634 0xd5bb5deeeeebbbdddb9eefbbbbb777b7dbbded3b77b6eeeedbb75b76ed5b56dddbddb6ed76edbb5bdeedb6f56b5aad6daaad5b6e9bb4d56ebb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m601 : {n : Nat // e601 = n} := by
  have h : e601 = e601 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e602 := tape.bill axis 1008296 579634 (P m601.1) 349 649246 0xefdddbeeaed6abb5b7ad6dddb5ddd55ddb7bf7ddf7b7bddadaeee77deefb77ba6bb7b7bbdf7ddeedbdb6eed77b57dfb3bb7bbbb6ebbbbf77b7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m602 : {n : Nat // e602 = n} := by
  have h : e602 = e602 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e603 := tape.bill axis 1008296 649246 (P m602.1) 337 989324 0xdef77db6eef7deef75df777ddbb75edeeefbdef76deded5d7beeefbddfb7adb7f5bddb56bbbadbb6adddbadab6b6edbad7b75d69dddadbddadb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m603 : {n : Nat // e603 = n} := by
  have h : e603 = e603 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e604 := tape.bill axis 1008296 989324 (P m603.1) 124 990740 0x36d76f6deb5b776b5db5adbb75b5dbad4dedd6bb76daed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m604 : {n : Nat // e604 = n} := by
  have h : e604 = e604 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f163 := Tape.Logged.note
  (Tape.paid_next m601.2 (by decide +kernel)
  (Tape.paid_next m602.2 (by decide +kernel)
  (Tape.paid_next m603.2 (by decide +kernel)
  (Tape.paid_stop m604.2 (by decide +kernel)))))

def e605 := tape.bill axis 1008296 990740 (sectionQ pool 4494 19) 304 669522 0xffffd6ab5555adad5b56ab6d6da7776ddbb56a6d6d77576d6dadddb6ddd76dbd6d6dddebbb6dbabb76adeed755dbbaef6d7bbdeabb7abad6b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m605 : {n : Nat // e605 = n} := by
  have h : e605 = e605 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e606 := tape.bill axis 1008296 669522 (P m605.1) 235 1003672 0xb6b55555ad6b5aaaaad6db6d6b5556b6b5ad55aab5adb7007fffffffffffaaaaaaaaaaaaabeaaad6b5aaab5b6b55556db5ad555ad6b55556db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m606 : {n : Nat // e606 = n} := by
  have h : e606 = e606 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e607 := tape.bill axis 1008296 1003672 (P m606.1) 287 650351 0xd6aaad6bf6d3b75d6ad555556b6db6db69dbaeb6b555555ad96db6ddbb76edb5ed6aaad6b6d55aaab5ad6aad6b6db6b5556b6db6b5aab5adb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m607 : {n : Nat // e607 = n} := by
  have h : e607 = e607 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e608 := tape.bill axis 1008296 650351 (P m607.1) 279 13034 0x369dbb76b555552d6db69b6eddbaed6b5554ad696db6db76edd756fb5aead555556b6dadb6eddbb6eddbb5adad6aaaab5b6db6db6db76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m608 : {n : Nat // e608 = n} := by
  have h : e608 = e608 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e609 := tape.bill axis 1008296 13034 (P m608.1) 266 357550 0xfffffffffffffffffff7aedeefbbbaddeefbddd5756beb5a9bb6b5adbbb5ad6dd6b5b76eab5b7756b76ebab6ddbad6bb57755adbb76a9b76db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m609 : {n : Nat // e609 = n} := by
  have h : e609 = e609 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e610 := tape.bill axis 1008296 357550 (P m609.1) 306 379891 0xadbb75a96edbb5b5bb76d6b5ddeddab5bb76d75adbdbb56a76eed6b5a76f6b56eddbb755adddad6b6dbdbb5ab76edddad6b56eeeb5ad6eed6ba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m610 : {n : Nat // e610 = n} := by
  have h : e610 = e610 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e611 := tape.bill axis 1008296 379891 (P m610.1) 312 895352 0x96ceded6ba976eddd6b6dadba76b6dbb76eddab6ddbb56b5b6ddbdbb5d6b5b76feded6ed2eeadb5d5adb5756dadd5db6ed6e976b756db76edad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m611 : {n : Nat // e611 = n} := by
  have h : e611 = e611 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e612 := tape.bill axis 1008296 895352 (P m611.1) 310 303299 0x6d76ba5babb55d77575babb6d2db6db6b6bbd76bb6db66dd5d6eddad5dd6db6dd76db6d776edbabb6d3d6eddb3adb6af5b6eb6eed56db2aed5e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m612 : {n : Nat // e612 = n} := by
  have h : e612 = e612 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e613 := tape.bill axis 1008296 303299 (P m612.1) 286 733084 0xbb6eb6deabedfffff7ebdbb7dad6db6d6b55fbd9dbb7b5b6dddf7ab556b6dadb6dadad6aaaaaaaaaaaaab56b5b6db6dad6d6aaaaaaaaaaaaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m613 : {n : Nat // e613 = n} := by
  have h : e613 = e613 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e614 := tape.bill axis 1008296 733084 (P m613.1) 199 92353 0x2ad6db5b6fbf6b555555555556db6b55555555555adb6aaaaaaaaaaab5b6aaaaaaaaaaaad6efdeeed57ed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m614 : {n : Nat // e614 = n} := by
  have h : e614 = e614 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f164 := Tape.Logged.note
  (Tape.paid_next m605.2 (by decide +kernel)
  (Tape.paid_next m606.2 (by decide +kernel)
  (Tape.paid_next m607.2 (by decide +kernel)
  (Tape.paid_next m608.2 (by decide +kernel)
  (Tape.paid_next m609.2 (by decide +kernel)
  (Tape.paid_next m610.2 (by decide +kernel)
  (Tape.paid_next m611.2 (by decide +kernel)
  (Tape.paid_next m612.2 (by decide +kernel)
  (Tape.paid_next m613.2 (by decide +kernel)
  (Tape.paid_stop m614.2 (by decide +kernel)))))))))))

def e615 := tape.bill axis 1008296 92353 (sectionQ pool 4513 24) 356 496918 0xedef76bbef5fdeefbf7aedefbdf7d76f77dbeef5deeef7dbbeeadedbb57bf6eefbbbbb7dbd9dadeeddf7b76fbdeefbb77b76db5f6fd9f77db6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m615 : {n : Nat // e615 = n} := by
  have h : e615 = e615 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e616 := tape.bill axis 1008296 496918 (P m615.1) 280 924289 0xdbd6aaaaaaad73a9ab76adab5ab5ad6b5aaaad6adb6d56d56dab6aed5ab5dadadb6b5ad5b6b55a9b6b76d75b5badefdad555555555555555ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m616 : {n : Nat // e616 = n} := by
  have h : e616 = e616 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e617 := tape.bill axis 1008296 924289 (P m616.1) 258 777852 0xdb6db6b5aaaaaaaaaaaaaaab5adadb6dad5ad555555555555555ad6db5b6d6b56aaaaaaaaaaaaaaaad6db5b6db5aab55555555555555ab5adb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m617 : {n : Nat // e617 = n} := by
  have h : e617 = e617 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e618 := tape.bill axis 1008296 777852 (P m617.1) 257 756816 0x5adad6aaaaaaaaaaaaaaad55adb6b6db6b56b5555555555555556b56b6db6b6dad55aaaaaaaaaaaaad6ad6b6db6db5b6d6aad55555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m618 : {n : Nat // e618 = n} := by
  have h : e618 = e618 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e619 := tape.bill axis 1008296 756816 (P m618.1) 263 660453 0xad6b6dadb6b5ab55555555555555556ad6b6b6db6b5b5aaaaaaaaaaaaaaaab56b5b5b6db5adad55aaaaaaaaaaaaaaab5ab5b6d6db6d6d755ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m619 : {n : Nat // e619 = n} := by
  have h : e619 = e619 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e620 := tape.bill axis 1008296 660453 (P m619.1) 285 517135 0x65adb6edb4db5aeaaaab5adadb6db6db6dd6b556aaaab535a9a6db6db6dd75aaaa28b5adb6b6db6db6daebab5aaaaad6b4db6db69b6edd6b56a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m620 : {n : Nat // e620 = n} := by
  have h : e620 = e620 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e621 := tape.bill axis 1008296 517135 (P m620.1) 284 499591 0xaaaab5b5adb6db6db76eb56b555558d6d6db6db6dbb75adaeaaaaaaad6a6db6d36db6edd75dad755555ab5adb6d36ddb6db6dd7556aaaab5ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m621 : {n : Nat // e621 = n} := by
  have h : e621 = e621 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e622 := tape.bill axis 1008296 499591 (P m621.1) 326 496801 0xb6db6dbb76db6daeaad55556b56a6db4db6ddb76d6b5b6ef75ab76edd555f6f6bbbeed6b7d6f7ddef77bbaabeeed5ef5beb5bddb66afb76ebbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m622 : {n : Nat // e622 = n} := by
  have h : e622 = e622 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e623 := tape.bill axis 1008296 496801 (P m622.1) 92 988142 0x375daddadb77b7abbbb6bfffffd555ad76f77d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m623 : {n : Nat // e623 = n} := by
  have h : e623 = e623 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f165 := Tape.Logged.note
  (Tape.paid_next m615.2 (by decide +kernel)
  (Tape.paid_next m616.2 (by decide +kernel)
  (Tape.paid_next m617.2 (by decide +kernel)
  (Tape.paid_next m618.2 (by decide +kernel)
  (Tape.paid_next m619.2 (by decide +kernel)
  (Tape.paid_next m620.2 (by decide +kernel)
  (Tape.paid_next m621.2 (by decide +kernel)
  (Tape.paid_next m622.2 (by decide +kernel)
  (Tape.paid_stop m623.2 (by decide +kernel))))))))))

def e624 := tape.bill axis 1008296 988142 (sectionQ pool 4537 31) 263 452071 0x7fffffaab56b5555557b6db5b6deffffff555555fffffd55ab576eed7e6aab5ad6b6fcdf7f55bfbf2af5fbbbdead6b5aab5aadb7777bdedddee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m624 : {n : Nat // e624 = n} := by
  have h : e624 = e624 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e625 := tape.bill axis 1008296 452071 (P m624.1) 359 357487 0x55aeeeef7deef6dadbdef7aabf7dbbbfbef7f75db5bbb7f7bdbbb6edfefdddd6fdab6abadcfbd7bedd9efbd7defbbdfbdbdf7579f6ebb6eeaed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m625 : {n : Nat // e625 = n} := by
  have h : e625 = e625 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e626 := tape.bill axis 1008296 357487 (P m625.1) 49 65968 0x35d5bb6daf76b5ad6bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m626 : {n : Nat // e626 = n} := by
  have h : e626 = e626 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f166 := Tape.Logged.note
  (Tape.paid_next m624.2 (by decide +kernel)
  (Tape.paid_next m625.2 (by decide +kernel)
  (Tape.paid_stop m626.2 (by decide +kernel))))

def e627 := tape.bill axis 1008296 65968 (sectionQ pool 4568 25) 349 924044 0x3def77bbef77eeefbfbef5dd76eaafddeef7dbbbdcf7bdb5fbeeaab6f5b6f6ddbdbadfdd557d5adaf77bd6b5eedf6f76fdefbeef7b77bbefdf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m627 : {n : Nat // e627 = n} := by
  have h : e627 = e627 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e628 := tape.bill axis 1008296 924044 (P m627.1) 308 302881 0x5fb5b56b76b6ebdeeeed6f7bddfadb6db6edb6ddf77bdbedbdf7d6aaaab5555b56daad55bd6d6d6b4b5dad6adb56b56aaf6b5a96f6eeeed56b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m628 : {n : Nat // e628 = n} := by
  have h : e628 = e628 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e629 := tape.bill axis 1008296 302881 (P m628.1) 271 990565 0x5bb66dd6b57f5d75addbb7bdefbdededb6dad6b5bbd5b56d6dab56d5b5695ab6fde000006aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m629 : {n : Nat // e629 = n} := by
  have h : e629 = e629 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e630 := tape.bill axis 1008296 990565 (P m629.1) 234 950223 0x555aaaaaaaaaaaaad5555555555555555555555556d555555555555b55555555555556aaaaaaaaaaaab55555555555555aaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m630 : {n : Nat // e630 = n} := by
  have h : e630 = e630 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e631 := tape.bill axis 1008296 950223 (P m630.1) 263 541346 0xaaaaaaaaadaaaaaaaaaaaaab55555555555556aaaaaaaaaaaaaad7eaaaaac6db4db6b5b5a6aaaab5adb6db6db75d6aad55ad6db6db6edb6b556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m631 : {n : Nat // e631 = n} := by
  have h : e631 = e631 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e632 := tape.bill axis 1008296 541346 (P m631.1) 281 523172 0xaaad5ad6db6db6db6d7555552d6db5b6db6dad6d6aaaab5adad6db76edad6d6aaaab58db6db6ddbb6b556aaaab5adb6b6dbb76eb56baaaaad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m632 : {n : Nat // e632 = n} := by
  have h : e632 = e632 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e633 := tape.bill axis 1008296 523172 (P m632.1) 287 860122 0x8db6db6db5b5d7515552d6d6db6db6dbb75d6a2d55556b6db6db6da6b5b4aaaaaad4d35b6db6db376ebaab5fd55adb5ad6b6da5556b6d6aadb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m633 : {n : Nat // e633 = n} := by
  have h : e633 = e633 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e634 := tape.bill axis 1008296 860122 (P m633.1) 275 539152 0x6b5ad6db6aaad6dad55b6dad6ab6db6b55adb6daeb5adb6d55ad4b5556b5ad555ad6b5556b6d2aaadb6d6aadb6d6b554b5b6b556b5b6eaab5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m634 : {n : Nat // e634 = n} := by
  have h : e634 = e634 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e635 := tape.bill axis 1008296 539152 (P m634.1) 294 882824 0x53ad6b5b6db5ad6b6db6b5aab536ed555ad6db5d6b5adb6b57dd7af5dbbdeefbefbb7defbf7efdfffd5aaab5ddd37d556b6dad6aaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m635 : {n : Nat // e635 = n} := by
  have h : e635 = e635 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e636 := tape.bill axis 1008296 882824 (P m635.1) 248 857734 0x55556b6db6b555555555555555555b6daaaaaaaaaaaaaaaaaaadb6d6b55555555555555555ad6db6d6aaaaaaaaaaaaaaaad6db6d6aaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m636 : {n : Nat // e636 = n} := by
  have h : e636 = e636 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e637 := tape.bill axis 1008296 857734 (P m636.1) 250 951690 0xaaaaaaab5adb6dad5555555555555555adb6b5aaaaaaaaaaaaaaaaaaaab5ad6ad6aaaaaaaaaaaaaaad6b6b6db6b5aaaaaaaaaaaaaaaaaad6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m637 : {n : Nat // e637 = n} := by
  have h : e637 = e637 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e638 := tape.bill axis 1008296 951690 (P m637.1) 249 954444 0xd6ad6aaaaaaaaaaaaaaad55ad6db5ad555555555555555556b6db6db6d6aaaaaaabed55555aaaaaaaaaaaaaaaaaaaaaab555555555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m638 : {n : Nat // e638 = n} := by
  have h : e638 = e638 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e639 := tape.bill axis 1008296 954444 (P m638.1) 239 892629 0x555555555555555555aaaaaadaaaaab5555556aaaaaad555555555556b5555555555555555555b555555b555555b5555555aaaaaab5aaaaaada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m639 : {n : Nat // e639 = n} := by
  have h : e639 = e639 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e640 := tape.bill axis 1008296 892629 (P m639.1) 257 732365 0xaaaaad6aaaaaad6aaaaab5555556b5555555b5aaaaaad6aaafab6b556b6aaad6aab5ad6aab5aaab56aad6b5aaad6b556b6aaad6b5aadb5aaab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m640 : {n : Nat // e640 = n} := by
  have h : e640 = e640 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e641 := tape.bill axis 1008296 732365 (P m640.1) 262 680938 0x56b5adb5aaab5aaad6b5aaab5aaaad6b5556b5ad56b6d555ad6b5556b5aaad6b5556b5ad555ad6b5556aaab5b6daaab5b6b5556b5ad55ad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m641 : {n : Nat // e641 = n} := by
  have h : e641 = e641 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e642 := tape.bill axis 1008296 680938 (P m641.1) 73 129147 0xab7b77fbdb6dbb76edbaed6b6d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m642 : {n : Nat // e642 = n} := by
  have h : e642 = e642 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f167 := Tape.Logged.note
  (Tape.paid_next m627.2 (by decide +kernel)
  (Tape.paid_next m628.2 (by decide +kernel)
  (Tape.paid_next m629.2 (by decide +kernel)
  (Tape.paid_next m630.2 (by decide +kernel)
  (Tape.paid_next m631.2 (by decide +kernel)
  (Tape.paid_next m632.2 (by decide +kernel)
  (Tape.paid_next m633.2 (by decide +kernel)
  (Tape.paid_next m634.2 (by decide +kernel)
  (Tape.paid_next m635.2 (by decide +kernel)
  (Tape.paid_next m636.2 (by decide +kernel)
  (Tape.paid_next m637.2 (by decide +kernel)
  (Tape.paid_next m638.2 (by decide +kernel)
  (Tape.paid_next m639.2 (by decide +kernel)
  (Tape.paid_next m640.2 (by decide +kernel)
  (Tape.paid_next m641.2 (by decide +kernel)
  (Tape.paid_stop m642.2 (by decide +kernel)))))))))))))))))

def e643 := tape.bill axis 1008296 129147 (sectionQ pool 4593 9) 242 721936 0x77bb7c0000d5555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaab5555555556aaaaaaaab5557d75b5aaaaad6b5ad5aaaaad6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m643 : {n : Nat // e643 = n} := by
  have h : e643 = e643 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e644 := tape.bill axis 1008296 721936 (P m643.1) 265 689321 0xadad555556b6db6b555555adb6dad6aaa8b5b6db5a555556b6dad6b55555ad5ad6b56aaaaab5b6db5aaaaaad6db5ad6ad55556b5adb6b555555 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m644 : {n : Nat // e644 = n} := by
  have h : e644 = e644 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e645 := tape.bill axis 1008296 689321 (P m644.1) 271 701497 0xadb6b5aab55555ad6db5ad55aaaaad6b6dad6aaaab5adadb6dad6aaaab5b6d6b5ab55555aead6db6d6aaad6b6db6db5aaab5adb6b5aaaaad6b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m645 : {n : Nat // e645 = n} := by
  have h : e645 = e645 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e646 := tape.bill axis 1008296 701497 (P m645.1) 278 547638 0xdad6aaad6db4db56baaab5b6db6d6d6aaad6db6db5a95556b5b6d6b55555ad6db5ad55556b5b6db5ab5aab52db6db6d6baab52db6dbb75ad55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m646 : {n : Nat // e646 = n} := by
  have h : e646 = e646 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e647 := tape.bill axis 1008296 547638 (P m646.1) 293 753418 0xd6db5b6d6b55555ad6db6db6b575b6d36dad6aaad6db6ddbb76ed6b556b5b6db6dad6aad6b6db6eddbb76b5aab5adb6add3b76ed6aaad6b6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m647 : {n : Nat // e647 = n} := by
  have h : e647 = e647 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e648 := tape.bill axis 1008296 753418 (P m647.1) 292 569150 0xdb5aaab5adb6edd3b76dad55ad6d36ddbb76ed6baab5adb6dba76adb5aaaaaad6eddbbbba76ed6b55ad6b5ad6ab6daad6b5adb556daad6b5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m648 : {n : Nat // e648 = n} := by
  have h : e648 = e648 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e649 := tape.bill axis 1008296 569150 (P m648.1) 286 287232 0x5aadaad6dad6b5ad6b5aadb6aadbb55b6b55ad6b52d6b5ad6b5ad6ab4db55b6dd56db7555b75aadb6eadb6daad36d6ab6d7ad7556b5bb76f77b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m649 : {n : Nat // e649 = n} := by
  have h : e649 = e649 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e650 := tape.bill axis 1008296 287232 (P m649.1) 315 272764 0x5ddddd75556b5bb7777776eddb6aaad6eddbbbbbbbbbad75556b76edddddb3bbaebaab5ad6ddeef57b7b7b6dad6b5adb6ededeef7777576ebaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m650 : {n : Nat // e650 = n} := by
  have h : e650 = e650 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e651 := tape.bill axis 1008296 272764 (P m650.1) 174 13647 0x14b5bb76ef77b6b7bfbf7dbbad7b56ef7bfbf77beef7ef77ebfbe9bbe9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m651 : {n : Nat // e651 = n} := by
  have h : e651 = e651 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f168 := Tape.Logged.note
  (Tape.paid_next m643.2 (by decide +kernel)
  (Tape.paid_next m644.2 (by decide +kernel)
  (Tape.paid_next m645.2 (by decide +kernel)
  (Tape.paid_next m646.2 (by decide +kernel)
  (Tape.paid_next m647.2 (by decide +kernel)
  (Tape.paid_next m648.2 (by decide +kernel)
  (Tape.paid_next m649.2 (by decide +kernel)
  (Tape.paid_next m650.2 (by decide +kernel)
  (Tape.paid_stop m651.2 (by decide +kernel))))))))))

def e652 := tape.bill axis 1008296 13647 (sectionQ pool 4602 15) 260 13326 0x5555b6d55555555555b5aaaaaaaaaaab6aaaaaaaaaaad6d5555555f55555555555ad5ad6db6db6b65ad5ad55555555555adad6db5b6d6b6b5ab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m652 : {n : Nat // e652 = n} := by
  have h : e652 = e652 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e653 := tape.bill axis 1008296 13326 (P m652.1) 250 868199 0x80000d55555555555555555555555f5adadb6db6d6b56b555555555556b6b5b4d6db6db6b56b556aaaaaaaab7aaaaaaaadb5aaaaaaaaaadb6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m653 : {n : Nat // e653 = n} := by
  have h : e653 = e653 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e654 := tape.bill axis 1008296 868199 (P m653.1) 255 774521 0xaaaaaaaab6d6aaaaaaaaab5b6b7dd55555b5555555556aaaaaaaab5aaaaaaaab6aaaaaaaab6aabd55555555adb6dad6aaaaaaad6db5ad55aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m654 : {n : Nat // e654 = n} := by
  have h : e654 = e654 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e655 := tape.bill axis 1008296 774521 (P m654.1) 170 745669 0x5555ad6db5ad5555befdfffffffffffffffffffffff7fffffffffffffffffffffb6b55555556b5ad5ad5555555adb6dad5555555ad6db5ad55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m655 : {n : Nat // e655 = n} := by
  have h : e655 = e655 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e656 := tape.bill axis 1008296 745669 (P m655.1) 210 722739 0xadffffffffffffffffffffffd55555555555555556aaaaaad5555556aaaaaadaaaaabdad5555555ad6b6b55555556b5adad6aaaaaaad6b6dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m656 : {n : Nat // e656 = n} := by
  have h : e656 = e656 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e657 := tape.bill axis 1008296 722739 (P m656.1) 266 952475 0xaafad96db6db5aab55555556b6b5b6db6dad6aaaaaaa95ad6db6db7f555aaaaaaaaaaaad5555555555556aaaaaab6aaaaabfaaaab5b5555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m657 : {n : Nat // e657 = n} := by
  have h : e657 = e657 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e658 := tape.bill axis 1008296 952475 (P m657.1) 271 645752 0xd555556b5555555b5aaaaaad6aaaaff5ab5b6db5ad555555ad6db6d6aad55556b5b6d6b6b5aaaabf5555adb6b6db6b556aaaab5adadb6dad6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m658 : {n : Nat // e658 = n} := by
  have h : e658 = e658 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e659 := tape.bill axis 1008296 645752 (P m658.1) 275 11554 0x55556b5b6db6db7ead6ad6b5aab55555adb6dad6aaaab5b6db5ad55556b5b57b1b6d6db5ad5555555adb6db6db5aaaaad6b6b5b6d6db5ad5e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m659 : {n : Nat // e659 = n} := by
  have h : e659 = e659 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e660 := tape.bill axis 1008296 11554 (P m659.1) 208 606115 0x7ffffffffffffffffffbdad55556ad55556d6aaaab6aaaaab6aaaaab5aaaabeefed6ab5aaf7abbeffffff55ffffffaaddb6f9b6db5f56ad55b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m660 : {n : Nat // e660 = n} := by
  have h : e660 = e660 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e661 := tape.bill axis 1008296 606115 (P m660.1) 93 983809 0x5b5b56d6ab7d55555b6d56dab6dd2fc536dbdfffffff5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m661 : {n : Nat // e661 = n} := by
  have h : e661 = e661 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f169 := Tape.Logged.note
  (Tape.paid_next m652.2 (by decide +kernel)
  (Tape.paid_next m653.2 (by decide +kernel)
  (Tape.paid_next m654.2 (by decide +kernel)
  (Tape.paid_next m655.2 (by decide +kernel)
  (Tape.paid_next m656.2 (by decide +kernel)
  (Tape.paid_next m657.2 (by decide +kernel)
  (Tape.paid_next m658.2 (by decide +kernel)
  (Tape.paid_next m659.2 (by decide +kernel)
  (Tape.paid_next m660.2 (by decide +kernel)
  (Tape.paid_stop m661.2 (by decide +kernel)))))))))))

def e662 := tape.bill axis 1008296 983809 (sectionQ pool 4617 15) 256 999513 0xfffffffd7755eaaaaaaadfffffffaffff7f7ddaaad6aadad5ab5ab5ab5b5ab5aab3f7bfbf7efbff7dcfbf77dfd5555555555555555555aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m662 : {n : Nat // e662 = n} := by
  have h : e662 = e662 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e663 := tape.bill axis 1008296 999513 (P m662.1) 258 499794 0xaaaaaaaaaaaaaaaaaaab5555555555555555555555555aaaaaaaaaaaaaaaaaabef5f77bdd5aaaaaab5555aadaab56ab6ab6aad6ad6af6b4db6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m663 : {n : Nat // e663 = n} := by
  have h : e663 = e663 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e664 := tape.bill axis 1008296 499794 (P m663.1) 292 589727 0x6eddbb5ad552d6d376eddbb76b5556b5b6d5bbd7556b5ba76ebaaab5b6edd75d55ad6eddbaeaaa97eaad6b5ad6b52d6b5ad6b55ad6b5ad6b5ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m664 : {n : Nat // e664 = n} := by
  have h : e664 = e664 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e665 := tape.bill axis 1008296 589727 (P m664.1) 302 534581 0x5ad6cdb76eddbb76b5556b5bdbdab7b6dd75aad6db7a76ed5b7f755b6dbaebaadb4db75d54db6d6aaa96b6d555bb6ddaaadb6baad6b5ad4b76a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m665 : {n : Nat // e665 = n} := by
  have h : e665 = e665 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e666 := tape.bill axis 1008296 534581 (P m665.1) 306 315922 0xab6db6bad6b5ab7dddbb7b76edd7556aaad6db6ddbbbaaab56f6db5d76baffaab5ad6b5adb6d56db6d755adb5aadb6dad5577776edb6dad7556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m666 : {n : Nat // e666 = n} := by
  have h : e666 = e666 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e667 := tape.bill axis 1008296 315922 (P m666.1) 304 879714 0xb5bb7b776ecf75bb56b5ab5aab5badb556db6ab6d6ab5bb55addaad6b5ad6dad5d554b5bb777777777775d555addbb7777777775d7556d55ada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m667 : {n : Nat // e667 = n} := by
  have h : e667 = e667 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e668 := tape.bill axis 1008296 879714 (P m667.1) 301 494023 0xd5ad5ad5ad55aab56b56b556aafaaadbad56daea5a96b5ad6b55addb6aa6dacd6db76edddddab36eddddbb5d6aaad6eddbbdd6eb77babd6b5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m668 : {n : Nat // e668 = n} := by
  have h : e668 = e668 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e669 := tape.bill axis 1008296 494023 (P m668.1) 290 656435 0xab5b6d556ddbaad6daebad6db6ab6df556aaab556aaab56d555b5556adab7edd552d6eddab76b5ad6eddbb776d6b5addbb76bad6ad55ab5ab56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m669 : {n : Nat // e669 = n} := by
  have h : e669 = e669 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e670 := tape.bill axis 1008296 656435 (P m669.1) 176 7118 0xb6b5ab556ad6ad6adfb5addbb7b7b5ad555ad5bb76eeeebad6b6dddd59ef6d5dffffffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m670 : {n : Nat // e670 = n} := by
  have h : e670 = e670 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f170 := Tape.Logged.note
  (Tape.paid_next m662.2 (by decide +kernel)
  (Tape.paid_next m663.2 (by decide +kernel)
  (Tape.paid_next m664.2 (by decide +kernel)
  (Tape.paid_next m665.2 (by decide +kernel)
  (Tape.paid_next m666.2 (by decide +kernel)
  (Tape.paid_next m667.2 (by decide +kernel)
  (Tape.paid_next m668.2 (by decide +kernel)
  (Tape.paid_next m669.2 (by decide +kernel)
  (Tape.paid_stop m670.2 (by decide +kernel))))))))))

def a108 := [R m508.1,R m507.1,R m506.1,R m512.1,R m511.1]

def b108 := (U a108).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c108 : {n : Nat // b108 = n} := by
  have h : b108 = b108 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g108 := Sparse.Dispatch.restored c108.2 (by decide +kernel)

def a109 := [R m510.1,R m509.1,R m516.1,R m515.1,R m514.1]

def b109 := (U a109).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c109 : {n : Nat // b109 = n} := by
  have h : b109 = b109 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g109 := Sparse.Dispatch.restored c109.2 (by decide +kernel)

def a110 := [R m513.1,R m519.1,R m518.1,R m517.1,R m523.1]

def b110 := (U a110).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c110 : {n : Nat // b110 = n} := by
  have h : b110 = b110 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g110 := Sparse.Dispatch.restored c110.2 (by decide +kernel)

def a111 := [R m522.1,R m521.1,R m520.1,R m528.1,R m527.1]

def b111 := (U a111).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c111 : {n : Nat // b111 = n} := by
  have h : b111 = b111 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g111 := Sparse.Dispatch.restored c111.2 (by decide +kernel)

def a112 := [R m526.1,R m525.1,R m524.1,R m531.1,R m530.1]

def b112 := (U a112).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c112 : {n : Nat // b112 = n} := by
  have h : b112 = b112 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g112 := Sparse.Dispatch.restored c112.2 (by decide +kernel)

def a113 := [R m529.1,R m535.1,R m534.1,R m533.1]

def b113 := (U a113).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c113 : {n : Nat // b113 = n} := by
  have h : b113 = b113 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g113 := Sparse.Dispatch.restored c113.2 (by decide +kernel)

def a114 := [R m532.1,R m543.1,R m542.1,R m541.1]

def b114 := (U a114).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c114 : {n : Nat // b114 = n} := by
  have h : b114 = b114 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g114 := Sparse.Dispatch.restored c114.2 (by decide +kernel)

def a115 := [R m540.1,R m539.1,R m538.1,R m537.1]

def b115 := (U a115).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c115 : {n : Nat // b115 = n} := by
  have h : b115 = b115 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g115 := Sparse.Dispatch.restored c115.2 (by decide +kernel)

def a116 := [R m536.1,R m545.1,R m544.1,R m547.1,R m546.1]

def b116 := (U a116).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c116 : {n : Nat // b116 = n} := by
  have h : b116 = b116 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g116 := Sparse.Dispatch.restored c116.2 (by decide +kernel)

def a117 := [R m554.1,R m553.1,R m552.1,R m551.1]

def b117 := (U a117).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c117 : {n : Nat // b117 = n} := by
  have h : b117 = b117 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g117 := Sparse.Dispatch.restored c117.2 (by decide +kernel)

def a118 := [R m550.1,R m549.1,R m548.1,R m566.1]

def b118 := (U a118).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c118 : {n : Nat // b118 = n} := by
  have h : b118 = b118 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g118 := Sparse.Dispatch.restored c118.2 (by decide +kernel)

def a119 := [R m565.1,R m564.1,R m563.1,R m562.1]

def b119 := (U a119).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c119 : {n : Nat // b119 = n} := by
  have h : b119 = b119 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g119 := Sparse.Dispatch.restored c119.2 (by decide +kernel)

def a120 := [R m561.1,R m560.1,R m559.1,R m558.1]

def b120 := (U a120).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c120 : {n : Nat // b120 = n} := by
  have h : b120 = b120 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g120 := Sparse.Dispatch.restored c120.2 (by decide +kernel)

def a121 := [R m557.1,R m556.1,R m555.1,R m569.1,R m568.1]

def b121 := (U a121).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c121 : {n : Nat // b121 = n} := by
  have h : b121 = b121 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g121 := Sparse.Dispatch.restored c121.2 (by decide +kernel)

def a122 := [R m567.1,R m572.1,R m571.1,R m570.1,R m585.1]

def b122 := (U a122).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c122 : {n : Nat // b122 = n} := by
  have h : b122 = b122 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g122 := Sparse.Dispatch.restored c122.2 (by decide +kernel)

def a123 := [R m584.1,R m583.1,R m582.1,R m581.1]

def b123 := (U a123).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c123 : {n : Nat // b123 = n} := by
  have h : b123 = b123 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g123 := Sparse.Dispatch.restored c123.2 (by decide +kernel)

def a124 := [R m580.1,R m579.1,R m578.1,R m577.1]

def b124 := (U a124).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c124 : {n : Nat // b124 = n} := by
  have h : b124 = b124 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g124 := Sparse.Dispatch.restored c124.2 (by decide +kernel)

def a125 := [R m576.1,R m575.1,R m574.1,R m573.1,R m600.1]

def b125 := (U a125).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c125 : {n : Nat // b125 = n} := by
  have h : b125 = b125 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g125 := Sparse.Dispatch.restored c125.2 (by decide +kernel)

def a126 := [R m599.1,R m598.1,R m597.1,R m596.1]

def b126 := (U a126).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c126 : {n : Nat // b126 = n} := by
  have h : b126 = b126 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g126 := Sparse.Dispatch.restored c126.2 (by decide +kernel)

def a127 := [R m595.1,R m594.1,R m593.1,R m592.1]

def b127 := (U a127).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c127 : {n : Nat // b127 = n} := by
  have h : b127 = b127 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g127 := Sparse.Dispatch.restored c127.2 (by decide +kernel)

def a128 := [R m591.1,R m590.1,R m589.1,R m588.1]

def b128 := (U a128).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c128 : {n : Nat // b128 = n} := by
  have h : b128 = b128 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g128 := Sparse.Dispatch.restored c128.2 (by decide +kernel)

def a129 := [R m587.1,R m586.1,R m604.1,R m603.1,R m602.1]

def b129 := (U a129).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c129 : {n : Nat // b129 = n} := by
  have h : b129 = b129 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g129 := Sparse.Dispatch.restored c129.2 (by decide +kernel)

def a130 := [R m601.1,R m614.1,R m613.1,R m612.1]

def b130 := (U a130).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c130 : {n : Nat // b130 = n} := by
  have h : b130 = b130 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g130 := Sparse.Dispatch.restored c130.2 (by decide +kernel)

def a131 := [R m611.1,R m610.1,R m609.1,R m608.1]

def b131 := (U a131).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c131 : {n : Nat // b131 = n} := by
  have h : b131 = b131 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g131 := Sparse.Dispatch.restored c131.2 (by decide +kernel)

def a132 := [R m607.1,R m606.1,R m605.1,R m623.1,R m622.1]

def b132 := (U a132).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c132 : {n : Nat // b132 = n} := by
  have h : b132 = b132 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g132 := Sparse.Dispatch.restored c132.2 (by decide +kernel)

def a133 := [R m621.1,R m620.1,R m619.1,R m618.1]

def b133 := (U a133).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c133 : {n : Nat // b133 = n} := by
  have h : b133 = b133 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g133 := Sparse.Dispatch.restored c133.2 (by decide +kernel)

def a134 := [R m617.1,R m616.1,R m615.1,R m626.1,R m625.1]

def b134 := (U a134).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c134 : {n : Nat // b134 = n} := by
  have h : b134 = b134 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g134 := Sparse.Dispatch.restored c134.2 (by decide +kernel)

def a135 := [R m624.1,R m642.1,R m641.1,R m640.1,R m639.1]

def b135 := (U a135).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c135 : {n : Nat // b135 = n} := by
  have h : b135 = b135 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g135 := Sparse.Dispatch.restored c135.2 (by decide +kernel)

def a136 := [R m638.1,R m637.1,R m636.1,R m635.1]

def b136 := (U a136).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c136 : {n : Nat // b136 = n} := by
  have h : b136 = b136 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g136 := Sparse.Dispatch.restored c136.2 (by decide +kernel)

def a137 := [R m634.1,R m633.1,R m632.1,R m631.1]

def b137 := (U a137).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c137 : {n : Nat // b137 = n} := by
  have h : b137 = b137 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g137 := Sparse.Dispatch.restored c137.2 (by decide +kernel)

def a138 := [R m630.1,R m629.1,R m628.1,R m627.1,R m651.1]

def b138 := (U a138).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c138 : {n : Nat // b138 = n} := by
  have h : b138 = b138 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g138 := Sparse.Dispatch.restored c138.2 (by decide +kernel)

def a139 := [R m650.1,R m649.1,R m648.1,R m647.1]

def b139 := (U a139).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c139 : {n : Nat // b139 = n} := by
  have h : b139 = b139 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g139 := Sparse.Dispatch.restored c139.2 (by decide +kernel)

def a140 := [R m646.1,R m645.1,R m644.1,R m643.1,R m661.1]

def b140 := (U a140).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c140 : {n : Nat // b140 = n} := by
  have h : b140 = b140 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g140 := Sparse.Dispatch.restored c140.2 (by decide +kernel)

def a141 := [R m660.1,R m659.1,R m658.1,R m657.1]

def b141 := (U a141).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c141 : {n : Nat // b141 = n} := by
  have h : b141 = b141 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g141 := Sparse.Dispatch.restored c141.2 (by decide +kernel)

def a142 := [R m656.1,R m655.1,R m654.1,R m653.1]

def b142 := (U a142).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c142 : {n : Nat // b142 = n} := by
  have h : b142 = b142 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g142 := Sparse.Dispatch.restored c142.2 (by decide +kernel)

def a143 := [R m652.1,R m670.1,R m669.1,R m668.1]

def b143 := (U a143).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c143 : {n : Nat // b143 = n} := by
  have h : b143 = b143 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g143 := Sparse.Dispatch.restored c143.2 (by decide +kernel)

def a144 := [R m667.1,R m666.1,R m665.1,R m664.1]

def b144 := (U a144).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c144 : {n : Nat // b144 = n} := by
  have h : b144 = b144 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g144 := Sparse.Dispatch.restored c144.2 (by decide +kernel)

def a145 := [R m663.1,R m662.1]

def b145 := (U a145).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c145 : {n : Nat // b145 = n} := by
  have h : b145 = b145 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g145 := Sparse.Dispatch.restored c145.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg3 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f146 (Tape.Folder.link f147 f148)) (Tape.Folder.link f149 (Tape.Folder.link f150 f151))) (Tape.Folder.link (Tape.Folder.link f152 (Tape.Folder.link f153 f154)) (Tape.Folder.link f155 (Tape.Folder.link f156 f157)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f158 (Tape.Folder.link f159 f160)) (Tape.Folder.link f161 (Tape.Folder.link f162 f163))) (Tape.Folder.link (Tape.Folder.link f164 (Tape.Folder.link f165 f166)) (Tape.Folder.link (Tape.Folder.link f167 f168) (Tape.Folder.link f169 f170)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered3 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g108 g109) (TotalsOf.link g110 g111)) (TotalsOf.link (TotalsOf.link g112 g113) (TotalsOf.link g114 (TotalsOf.link g115 g116)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g117 g118) (TotalsOf.link g119 (TotalsOf.link g120 g121))) (TotalsOf.link (TotalsOf.link g122 g123) (TotalsOf.link g124 (TotalsOf.link g125 g126))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g127 g128) (TotalsOf.link g129 g130)) (TotalsOf.link (TotalsOf.link g131 g132) (TotalsOf.link g133 (TotalsOf.link g134 g135)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g136 g137) (TotalsOf.link g138 (TotalsOf.link g139 g140))) (TotalsOf.link (TotalsOf.link g141 g142) (TotalsOf.link g143 (TotalsOf.link g144 g145))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total3 : TotalsOf leg3.logs := gathered3

def checkpoint3 := total3.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache3 : {n : Nat // checkpoint3 = n} := by
  have h : checkpoint3 = checkpoint3 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net3 := total3.cache cache3.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
