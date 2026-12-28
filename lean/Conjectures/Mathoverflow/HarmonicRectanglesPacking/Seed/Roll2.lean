import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e344 := tape.bill axis 1008296 137949 (sectionQ pool 2434 54) 327 1006461 0xeaf6f6ef77edbd56a74f6eeedb6dad6b5baad6db6ddbb77776edd2d55af4def6dad6f7ddf77ef7b7df6ed55b6eaada6dab6ddabfadbb7556dba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m344 : {n : Nat // e344 = n} := by
  have h : e344 = e344 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e345 := tape.bill axis 1008296 1006461 (P m344.1) 324 288839 0x6ab6edab7ded6fdf7dddf7babdf6b7bd4b5b5a96d6b56b56ed6b6dbdbaadb76edaadf7f6fb77adedf77adbbbaad6eddb5ad6b6ed5fb76f77bbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m345 : {n : Nat // e345 = n} := by
  have h : e345 = e345 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e346 := tape.bill axis 1008296 288839 (P m345.1) 346 277988 0xb6eb5ad6eddbd5fbd36dddbcdef7bdbf7bef6eeb5add3dbddedeebaad6aeddabd5dbbbbaeaaadb76bdef7bdeab77ef7daeefbd7777b6b6eeeed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m346 : {n : Nat // e346 = n} := by
  have h : e346 = e346 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e347 := tape.bill axis 1008296 277988 (P m346.1) 329 213290 0x5b6bad6b7b55b7b7b7b6db6b52d6edd7eefdfdd7bf7dbdb7bfb6edb556daadb55b6dad6d6d76b56b6bab7f75af7beeefbbefbbef7bdf6db69b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m347 : {n : Nat // e347 = n} := by
  have h : e347 = e347 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e348 := tape.bill axis 1008296 213290 (P m347.1) 338 197688 0xaab5addbedb5ad6b7b76cfbbeebbabeedb5add7bbdeefbdf77daedeeceeeeedb556ed5ddbb6d7addddddddbd3b6a5ad5afdadb7777bf7bbd7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m348 : {n : Nat // e348 = n} := by
  have h : e348 = e348 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e349 := tape.bill axis 1008296 197688 (P m348.1) 126 49469 0x1df5f7ad55b75ab6edadb5b7abcf6dad6ddbbbb56b55d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m349 : {n : Nat // e349 = n} := by
  have h : e349 = e349 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f119 := Tape.Logged.note
  (Tape.paid_next m344.2 (by decide +kernel)
  (Tape.paid_next m345.2 (by decide +kernel)
  (Tape.paid_next m346.2 (by decide +kernel)
  (Tape.paid_next m347.2 (by decide +kernel)
  (Tape.paid_next m348.2 (by decide +kernel)
  (Tape.paid_stop m349.2 (by decide +kernel)))))))

def e350 := tape.bill axis 1008296 49469 (sectionQ pool 2488 42) 343 925323 0x7dcedad6ddfbf7efbef7bbef7bf6eeef77b6d6b5bb76f7f6db55555555bbfdadfbdeef7ddd6fdeeeeedddadb6dd75d6bbf5d6b5bb77bddeeeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m350 : {n : Nat // e350 = n} := by
  have h : e350 = e350 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e351 := tape.bill axis 1008296 925323 (P m350.1) 337 184260 0xaaf5b6b7cfabf7dddbeefeefbd6eddbbeefbbdbd3bbadf569b6aaab6dbddffdefbef7dbddefdb5f5b6daab6daaef6db5dd76bbadadf5ef777b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m351 : {n : Nat // e351 = n} := by
  have h : e351 = e351 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e352 := tape.bill axis 1008296 184260 (P m351.1) 333 753590 0x5baeaded77b75aebaf7bbddd6eeededdbad6b5bdbb6f7bdeef5bbbdef6dd6bb6bddcddeeeb76ef7bddededddb76afaaaaaaaaaaad6b6dadb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m352 : {n : Nat // e352 = n} := by
  have h : e352 = e352 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e353 := tape.bill axis 1008296 753590 (P m352.1) 341 55893 0xaab555555555ad5adb6dbbddfbfbdfb7eefefbedeed776bdeadaab6eefefbefdefbdefdded773adddb6babed5ebb5abb5adbbfbb7ef7bdf7df6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m353 : {n : Nat // e353 = n} := by
  have h : e353 = e353 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e354 := tape.bill axis 1008296 55893 (P m353.1) 293 35616 0x7ba6ed56dddb5a5de7def7777a96b6eb7ef7eefb3f77ee756dd56d5b57e7fbbeee7dbeef7dfddddb6db6d5b6edb7bdeebd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m354 : {n : Nat // e354 = n} := by
  have h : e354 = e354 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f120 := Tape.Logged.note
  (Tape.paid_next m350.2 (by decide +kernel)
  (Tape.paid_next m351.2 (by decide +kernel)
  (Tape.paid_next m352.2 (by decide +kernel)
  (Tape.paid_next m353.2 (by decide +kernel)
  (Tape.paid_stop m354.2 (by decide +kernel))))))

def e355 := tape.bill axis 1008296 35616 (sectionQ pool 2530 55) 337 387357 0xfbddbedf7ef7befbf5bdbaedabbddadb7777dfe1ecfb77ef7d55557bbeaab5ab5ad6d6aaaaaaad6ad6ddd6faf7addbdf9ef5ddfbdfdaf7dfef3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m355 : {n : Nat // e355 = n} := by
  have h : e355 = e355 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e356 := tape.bill axis 1008296 387357 (P m355.1) 360 222087 0x1aeddeefbbf77bdae7df6fddfbf76fdefefbfbef7dbf77defbdeeef555ab757f7ddef7ef9ef7befdfbeb6bbdefbb7ef7af775555f7bdedfbfd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m356 : {n : Nat // e356 = n} := by
  have h : e356 = e356 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e357 := tape.bill axis 1008296 222087 (P m356.1) 360 55872 0x757dfdfbeededb6beddecfa6dafedbf7bdfbadf5fbf77ab7baddbbbbbb58bcff7f7dcfefdef6b5b5ef7f555557eff7bbeedddef6d7aab6db56f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m357 : {n : Nat // e357 = n} := by
  have h : e357 = e357 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e358 := tape.bill axis 1008296 55872 (P m357.1) 231 30307 0xbbdfbbbbedfbcfbefbf76edbbdeedeadbbbf5efbdbdfefef2fbefbdbd9bdeedb57ea777d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m358 : {n : Nat // e358 = n} := by
  have h : e358 = e358 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f121 := Tape.Logged.note
  (Tape.paid_next m355.2 (by decide +kernel)
  (Tape.paid_next m356.2 (by decide +kernel)
  (Tape.paid_next m357.2 (by decide +kernel)
  (Tape.paid_stop m358.2 (by decide +kernel)))))

def e359 := tape.bill axis 1008296 30307 (sectionQ pool 2585 50) 360 169761 0x3fbaeeefbeabdf6fddfd56dbaedeefbb75dd777df7b69addb3ddfbf7db69bfbbf57dfefdefd6ed557bbef5d3b75ad76ed6d6fddaed777dfbd77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m359 : {n : Nat // e359 = n} := by
  have h : e359 = e359 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e360 := tape.bill axis 1008296 169761 (P m359.1) 360 134210 0x7df6fadaf7aaabddaf7ef7b7befaf75fbefbef77abbbbbb7ebf7af77bf7b55d57befefdbb7b6ef57eeefeef7efaebeafd75fed756eabefaf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m360 : {n : Nat // e360 = n} := by
  have h : e360 = e360 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e361 := tape.bill axis 1008296 134210 (P m360.1) 345 18656 0x777deaababdf5ad5eaaaeb55577557f7778dfdf7bfdf6f57eabdfddfdedd55bef7d5efddbfd577fbaf7ef7ed55556b6db6db6d6abbbf7f7dfdf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m361 : {n : Nat // e361 = n} := by
  have h : e361 = e361 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e362 := tape.bill axis 1008296 18656 (P m361.1) 186 36239 0x17ebfbf5d5ef7b7f7df77abdeffdfdefeefbf76efd557bfbdfbb76edbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m362 : {n : Nat // e362 = n} := by
  have h : e362 = e362 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f122 := Tape.Logged.note
  (Tape.paid_next m359.2 (by decide +kernel)
  (Tape.paid_next m360.2 (by decide +kernel)
  (Tape.paid_next m361.2 (by decide +kernel)
  (Tape.paid_stop m362.2 (by decide +kernel)))))

def e363 := tape.bill axis 1008296 36239 (sectionQ pool 2635 46) 350 908573 0x7becefef57d77cdfdfbbefdef77bdab7eefeb7f77ab5b6dfdfd56fdad6db6d55555adfab6daaaaaf79ded5ad7bde7dfbef7edfbfd76f7fb7dfa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m363 : {n : Nat // e363 = n} := by
  have h : e363 = e363 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e364 := tape.bill axis 1008296 908573 (P m363.1) 358 498724 0xad5baab77bcfbefef7ebefebbf6edf6d5bdd6b5b76d5b6edab6db6adeeefbefbf7afaabeafabedfbadbdbdd9f73abbb7557efdefdf7d7deddf5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m364 : {n : Nat // e364 = n} := by
  have h : e364 = e364 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e365 := tape.bill axis 1008296 498724 (P m364.1) 360 186638 0x55ebd7b7bbbddbef74eefbde5befdf57bfad7ebaeeeb77befdfb5db5fbbe7deddf2befedd7d7dbeab6fedef76d6fbbef2b6bb7577bbd6ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m365 : {n : Nat // e365 = n} := by
  have h : e365 = e365 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e366 := tape.bill axis 1008296 186638 (P m365.1) 160 388130 0x3b7bbdb5b556b5fb5ddedbdb7eedaabaef7dddef57def7beedef9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m366 : {n : Nat // e366 = n} := by
  have h : e366 = e366 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f123 := Tape.Logged.note
  (Tape.paid_next m363.2 (by decide +kernel)
  (Tape.paid_next m364.2 (by decide +kernel)
  (Tape.paid_next m365.2 (by decide +kernel)
  (Tape.paid_stop m366.2 (by decide +kernel)))))

def e367 := tape.bill axis 1008296 388130 (sectionQ pool 2681 72) 288 817011 0xed55b76beaeb5bb5ddeaf7af6deaadb6d5dbeeeaaaaaaaaaaadb6aaaaaaaaaaaaaaaaab6b555555555555555557f776d7bd5aaaaeeeeeefaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m367 : {n : Nat // e367 = n} := by
  have h : e367 = e367 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e368 := tape.bill axis 1008296 817011 (P m367.1) 276 829693 0xaaaaaaab5adb6dad55555555555556b56b5ad5aaaaaaaaaaad6d6b6dadb6b6dad6ad55555555555ad5ad6d6db6db6b5b5aff7bbe76db76dbe9a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m368 : {n : Nat // e368 = n} := by
  have h : e368 = e368 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e369 := tape.bill axis 1008296 829693 (P m368.1) 245 813733 0x555555ad6db6d6aaaaaaaaab5b6b555555555556b5b6d7c0000d5555555555555555555555555eaad6b5aaaaaaaaaad6db6d6b555555555ad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m369 : {n : Nat // e369 = n} := by
  have h : e369 = e369 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e370 := tape.bill axis 1008296 813733 (P m369.1) 245 692669 0x5ad6aaaaf7eedddadfaf5b773bbdedffffffffffffffffffff6db5aab55555556b6dadb6db6d6b56b555551555ad6dfb5ab5b6db5ad5aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m370 : {n : Nat // e370 = n} := by
  have h : e370 = e370 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e371 := tape.bill axis 1008296 692669 (P m370.1) 247 509367 0xb5adadb6dad55aaaaaaab5aaeeb7b3bef7376edb6fbfffffffffffffffee55555555555555555555555555556aabeaad6b6db6db6db6edd2db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m371 : {n : Nat // e371 = n} := by
  have h : e371 = e371 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e372 := tape.bill axis 1008296 509367 (P m371.1) 302 6726 0x55555555ad5ad6db65b6eded6de7ebdef776efbdeab5ab6d6b6b5ad55ad5ad6dbb75ad6b76edad6a5bb76d6ab76eddad6b536dbdded6b556b5b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m372 : {n : Nat // e372 = n} := by
  have h : e372 = e372 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e373 := tape.bill axis 1008296 6726 (P m372.1) 321 290470 0xabfbdb5eeeedefdeedeefbf5addbbbb76db6d6b5addbbaabbb6eadaaab6ab5555b5556d5b5b5ad5ad6ad6ad6ad6ad6fddbb6d6fdbbbdb6eefdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m373 : {n : Nat // e373 = n} := by
  have h : e373 = e373 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e374 := tape.bill axis 1008296 290470 (P m373.1) 329 258617 0xf76dedd56b6ddbaeab53b76d6b5b7d6f75776eebaeb5addabbb76daafad6f6f6f57bbbb76eddbb76b5ad6bbd6d6adb6bf6f6f7b6bdbddbb76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m374 : {n : Nat // e374 = n} := by
  have h : e374 = e374 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e375 := tape.bill axis 1008296 258617 (P m374.1) 196 79436 0xad75ad6eddddeef6f6eddfb5b5b55b5adad6ad6ad6ddad6b76db5ad6b76eeedaad6ef5adc true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m375 : {n : Nat // e375 = n} := by
  have h : e375 = e375 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f124 := Tape.Logged.note
  (Tape.paid_next m367.2 (by decide +kernel)
  (Tape.paid_next m368.2 (by decide +kernel)
  (Tape.paid_next m369.2 (by decide +kernel)
  (Tape.paid_next m370.2 (by decide +kernel)
  (Tape.paid_next m371.2 (by decide +kernel)
  (Tape.paid_next m372.2 (by decide +kernel)
  (Tape.paid_next m373.2 (by decide +kernel)
  (Tape.paid_next m374.2 (by decide +kernel)
  (Tape.paid_stop m375.2 (by decide +kernel))))))))))

def e376 := tape.bill axis 1008296 79436 (sectionQ pool 2753 46) 325 261447 0x7bf7daeeefbf76dbcb56adab56ad5b56adaabbb75ad4ddbaad4edad5bb77daeb5add3bbb7a6db6bad6b79b6db57b79edeefbbdbdf7ddd5d75d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m376 : {n : Nat // e376 = n} := by
  have h : e376 = e376 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e377 := tape.bill axis 1008296 261447 (P m376.1) 327 706396 0x5b6edeef77bbbab75dacad6ededef7bdeededa6db6db5fdab5dab56b6b6ad5ab6fddbadaddf5ef3bf7debef7daaddbb77776edddb6dad6baaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m377 : {n : Nat // e377 = n} := by
  have h : e377 = e377 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e378 := tape.bill axis 1008296 706396 (P m377.1) 323 6847 0xaaadb6db5555775b76d5bbb75b75ab775ddf5bdb5f6ecfdb77bbdbdbbd6b5bb77bbabbdd5ddbb5af576aadb56daadb5babe976bb5daed5ab6b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m378 : {n : Nat // e378 = n} := by
  have h : e378 = e378 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e379 := tape.bill axis 1008296 6847 (P m378.1) 341 426048 0xb775b6fbbefbf7ddf6f7dedeeeb5bbb76b6ed5dd6bdab5bb77576d76ededdbded6ededeefb6f776aabb7bddd755ddefdddef7efb76dd6edad76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m379 : {n : Nat // e379 = n} := by
  have h : e379 = e379 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e380 := tape.bill axis 1008296 426048 (P m379.1) 346 177264 0x7bb5adbbb6d55fd6eeddb55d6bbbdeeeeeed5eeef6eeb5aeeeeeeedad6b7bb76eaf6d63fddbefbdf6fbdeedbb77bdeeeeef6eeedb6bf6eef777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m380 : {n : Nat // e380 = n} := by
  have h : e380 = e380 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e381 := tape.bill axis 1008296 177264 (P m380.1) 334 360265 0xb7bb3dddad6dd76bbddddeef76e9dedd6b55f5555db6bdf77bbefbeefbb76aeed6edadab6976d5b75daeddbbb75dd6bb776ed6dddeeedac7f77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m381 : {n : Nat // e381 = n} := by
  have h : e381 = e381 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e382 := tape.bill axis 1008296 360265 (P m381.1) 340 557772 0xdefaefbbbbbffb6b5dbb6bdf77b6dd55bdb5adf7bbb6deeeed5afbdbdddeeeedad6b66b7ef6ddddb5577bdb6def6b5dddedddddabab7f76eeba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m382 : {n : Nat // e382 = n} := by
  have h : e382 = e382 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e383 := tape.bill axis 1008296 557772 (P m382.1) 126 890 0x75d777b9dedfbb76ddebdeeeefdfbef77f77b777d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m383 : {n : Nat // e383 = n} := by
  have h : e383 = e383 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f125 := Tape.Logged.note
  (Tape.paid_next m376.2 (by decide +kernel)
  (Tape.paid_next m377.2 (by decide +kernel)
  (Tape.paid_next m378.2 (by decide +kernel)
  (Tape.paid_next m379.2 (by decide +kernel)
  (Tape.paid_next m380.2 (by decide +kernel)
  (Tape.paid_next m381.2 (by decide +kernel)
  (Tape.paid_next m382.2 (by decide +kernel)
  (Tape.paid_stop m383.2 (by decide +kernel)))))))))

def e384 := tape.bill axis 1008296 890 (sectionQ pool 2799 41) 352 259348 0x6bbddd5addedbbbbbeeef7f7ef7bdd77bdf76f7b6baeaafb56aa6b6db5bba776dd6daef6ff7efddeef7bef76f6d5b2dbbdab56fdbbb6db76ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m384 : {n : Nat // e384 = n} := by
  have h : e384 = e384 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e385 := tape.bill axis 1008296 259348 (P m384.1) 354 67249 0xbbd6f7f555555af57ef7bf77fbf76fb7b6dd77aeeeeeeb6fbaddded6d7749b5f7efedabb5b4fadf7b7dfbf6beff7df7befbdbef3eeeaeafbeef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m385 : {n : Nat // e385 = n} := by
  have h : e385 = e385 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e386 := tape.bill axis 1008296 67249 (P m385.1) 359 51631 0xbefbdefbdf54d7ebbaedee6f77f7dfbbdeedbdbbbdef6f7bbddef7bdbb6efb776bbbb5eefbdeefbefebbdaf7b7b6eb555f5dddddbbbcdeab7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m386 : {n : Nat // e386 = n} := by
  have h : e386 = e386 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e387 := tape.bill axis 1008296 51631 (P m386.1) 215 4938 0x79f7fdfbbbfdad55f7bdb7ffb5bfdffedb7d7f6adb5eff57afbdbedd5555eef7ed6fbffbaad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m387 : {n : Nat // e387 = n} := by
  have h : e387 = e387 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f126 := Tape.Logged.note
  (Tape.paid_next m384.2 (by decide +kernel)
  (Tape.paid_next m385.2 (by decide +kernel)
  (Tape.paid_next m386.2 (by decide +kernel)
  (Tape.paid_stop m387.2 (by decide +kernel)))))

def e388 := tape.bill axis 1008296 4938 (sectionQ pool 2840 55) 322 279499 0xffdbd7edb555ad6b555ad6aadb6aad6b5ad56dad57ef7df6bdbb6eff6adbfeffad3fab5ad6af5bbd557ef6aff7eebb5555fbefb6fbd7dffef59 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m388 : {n : Nat // e388 = n} := by
  have h : e388 = e388 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e389 := tape.bill axis 1008296 279499 (P m388.1) 347 587581 0xf7bb55fdbbefcfabeeff003badd77cbfedb6fddeededeefbf7badbd7def7cb7dbbff6ef6f7efd6dd6ddb6bd75557befd555b7eeeefb5ab5efbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m389 : {n : Nat // e389 = n} := by
  have h : e389 = e389 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e390 := tape.bill axis 1008296 587581 (P m389.1) 317 90569 0x756ddefb76dbfabb777df6aafbf77558dad6db5b6db6db6d55b6b5b5f802aaaaaaaaaaaf7f7efb556dbaeb5adb6eab5f7edd9b7dedabbb76daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m390 : {n : Nat // e390 = n} := by
  have h : e390 = e390 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e391 := tape.bill axis 1008296 90569 (P m390.1) 246 34837 0xb777afabebefaadfaabbf77bdefb7dfbefb6efdfd7bedfddf77bbdd7def6edff5fefbf7bbbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m391 : {n : Nat // e391 = n} := by
  have h : e391 = e391 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f127 := Tape.Logged.note
  (Tape.paid_next m388.2 (by decide +kernel)
  (Tape.paid_next m389.2 (by decide +kernel)
  (Tape.paid_next m390.2 (by decide +kernel)
  (Tape.paid_stop m391.2 (by decide +kernel)))))

def e392 := tape.bill axis 1008296 34837 (sectionQ pool 2895 58) 360 909050 0x3f676aaaaaaad6b6dad6def75f7f55bbd5fbb7bf7b6ab9fdf7d7bf77d5dfaf3eabb5b77d7eebfabdafaf7afdf5bddfbdfbbfabebdfafb57f7fb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m392 : {n : Nat // e392 = n} := by
  have h : e392 = e392 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e393 := tape.bill axis 1008296 909050 (P m392.1) 352 261281 0xdde76abddeebd55dfbbb75f7f77efdad55777dfb5bf77d5bfbf55adeff6b7ef76f773bf77eafb5fabbededb7faab6d5bbead553bf55d2edb6fe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m393 : {n : Nat // e393 = n} := by
  have h : e393 = e393 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e394 := tape.bill axis 1008296 261281 (P m393.1) 308 632316 0xfaaaaafbb5abebffeeedb5adf6baedeef66f6d76db6d6bd57adaaedefdb5ad55b3aaaaaaaaab5ab5adadb6dad5ad55aaadfdfbb7b55555556b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m394 : {n : Nat // e394 = n} := by
  have h : e394 = e394 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e395 := tape.bill axis 1008296 632316 (P m394.1) 175 94154 0xb5b6d6db5b6d6aafbf75edb76776eddbb76ddaaab52addbfb5aad555555555556bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m395 : {n : Nat // e395 = n} := by
  have h : e395 = e395 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f128 := Tape.Logged.note
  (Tape.paid_next m392.2 (by decide +kernel)
  (Tape.paid_next m393.2 (by decide +kernel)
  (Tape.paid_next m394.2 (by decide +kernel)
  (Tape.paid_stop m395.2 (by decide +kernel)))))

def e396 := tape.bill axis 1008296 94154 (sectionQ pool 2953 88) 276 189517 0x75b75adbdb5b7b53ddaef7efdeadb5eab4edb6d6d7df55555555555555555555555555555555555555555555556aaaaaaaaaaaaaad555ed5f75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m396 : {n : Nat // e396 = n} := by
  have h : e396 = e396 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e397 := tape.bill axis 1008296 189517 (P m396.1) 255 219765 0xb776f7dcb58000001aaaaaaaaaaaaaaaaaaab95555555555555555555555555555555555555aaaaaaaaaaaaaabefb7bdd6ad55577deddaedddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m397 : {n : Nat // e397 = n} := by
  have h : e397 = e397 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e398 := tape.bill axis 1008296 219765 (P m397.1) 273 164456 0xf55ad6db6d6aaaab5ad6b55555ad6b556aaaab5ad6aaaaab5ad5f555b555555b55555adb55556b6aaaaab5aaaaab5ad55556bf75b4b77bbbebd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m398 : {n : Nat // e398 = n} := by
  have h : e398 = e398 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e399 := tape.bill axis 1008296 164456 (P m398.1) 284 258628 0xeecab7f56b5ad555556b5ad555adb6dad555ad6daab5556b5ad579aaab556b6db6edad6aaeaaaab5a4db6db6b6b5d55556b5b7f7d56dad7eefd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m399 : {n : Nat // e399 = n} := by
  have h : e399 = e399 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e400 := tape.bill axis 1008296 258628 (P m399.1) 275 696869 0xdbbddeeeaaaaaaaaab555555555555555555aaaaaab81555555555555555555555555555555577ead6db6d6aaabf6ef77dfbb7f7bd6dfad6d55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m400 : {n : Nat // e400 = n} := by
  have h : e400 = e400 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e401 := tape.bill axis 1008296 696869 (P m400.1) 303 312224 0x5ad56b5aad6b55ad556b555aaaadb6bea5b6db6dad7556aad6b6db6eddbb76b5554b5b6ddbebdb75ad7ab5ddf7bef7bef777eeddba75d555add false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m401 : {n : Nat // e401 = n} := by
  have h : e401 = e401 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e402 := tape.bill axis 1008296 312224 (P m401.1) 313 959956 0x3b7756edbb5ad5558ddbb7beb6d556dbad6b6dbaeb5adb555bb76d6b6befbb6f6eddddf77bef777deb6b5b5adad55b5adad6ad55adad7dbbb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m402 : {n : Nat // e402 = n} := by
  have h : e402 = e402 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e403 := tape.bill axis 1008296 959956 (P m402.1) 318 491077 0xd2ad6f6addbb5aadb77776dad569d5555555557f7befdeff7f7dbdebdeb5ad6eddbbddf776edbbbdd75d6b76f6eeaafaed6b6b5ab5ad5aeb6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m403 : {n : Nat // e403 = n} := by
  have h : e403 = e403 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e404 := tape.bill axis 1008296 491077 (P m403.1) 298 42532 0xb6d6bab7cfd77f7ef7dcf7eb7deed77ab5ef77776b5a96ededededddbb56d6ff5ab5d5ab5d5adaead6d6ad7557d5deed6db5d7bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m404 : {n : Nat // e404 = n} := by
  have h : e404 = e404 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f129 := Tape.Logged.note
  (Tape.paid_next m396.2 (by decide +kernel)
  (Tape.paid_next m397.2 (by decide +kernel)
  (Tape.paid_next m398.2 (by decide +kernel)
  (Tape.paid_next m399.2 (by decide +kernel)
  (Tape.paid_next m400.2 (by decide +kernel)
  (Tape.paid_next m401.2 (by decide +kernel)
  (Tape.paid_next m402.2 (by decide +kernel)
  (Tape.paid_next m403.2 (by decide +kernel)
  (Tape.paid_stop m404.2 (by decide +kernel))))))))))

def e405 := tape.bill axis 1008296 42532 (sectionQ pool 3041 52) 329 634813 0xefbdbbf7bb77f6bd3adaeddb55baead9edadb57eeef77bbbdbb6b5adddeecf776edb7e6f555556b555556b55556dad55f77b7ef7defbf55bb76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m405 : {n : Nat // e405 = n} := by
  have h : e405 = e405 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e406 := tape.bill axis 1008296 634813 (P m405.1) 334 380444 0x56f6eeeb6f777b6bb7b6bafb775b76cd6edd6b4edeefbad6d7fbbd777b6f6b6ff7deddfbdeefbdddb55db55ddb6aedab6dbbb4aeadb5756edb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m406 : {n : Nat // e406 = n} := by
  have h : e406 = e406 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e407 := tape.bill axis 1008296 380444 (P m406.1) 328 836165 0xaeeaaeedf7fbdfb67dd7ec7daaaaaaab555555b5aabbb6d555aab6b5b6eeefd6eb5daedddd76bbbad3b6efbb6aabbf7befdbdfbcbdfef77ddba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m407 : {n : Nat // e407 = n} := by
  have h : e407 = e407 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e408 := tape.bill axis 1008296 836165 (P m407.1) 298 16094 0xeb5ad6daad6dbad6b5b6b55a9b76df7ffd577bef7555a96db6dedef7e76bbf7f74bdad6db6d6aaaab5adb6dad55556b5b6db5aaaaaad6db6d6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m408 : {n : Nat // e408 = n} := by
  have h : e408 = e408 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e409 := tape.bill axis 1008296 16094 (P m408.1) 273 5756 0x2feffff7ed77bdefdeefbbdf55bdd7bb7ffab7dbbbaebaaab4ddafefdedf7bfb55bf77f55ddbfb7ef7def7ef7d5de79 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m409 : {n : Nat // e409 = n} := by
  have h : e409 = e409 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f130 := Tape.Logged.note
  (Tape.paid_next m405.2 (by decide +kernel)
  (Tape.paid_next m406.2 (by decide +kernel)
  (Tape.paid_next m407.2 (by decide +kernel)
  (Tape.paid_next m408.2 (by decide +kernel)
  (Tape.paid_stop m409.2 (by decide +kernel))))))

def e410 := tape.bill axis 1008296 5756 (sectionQ pool 3093 56) 356 2097 0x7ffddeefdbbad776ba6d7ef7efefdefbf7df56fbffd6b7defb7bb55bbefefef7ddeff7f6efbdaad6dd6d6bfbdefefbefbf7df7b6eededbb6ddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m410 : {n : Nat // e410 = n} := by
  have h : e410 = e410 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e411 := tape.bill axis 1008296 2097 (P m410.1) 350 911753 0xb7bbef7edeeaedab9eb5af6f7bf7eefb5aefdffe9dbb7daadaafdf7efdfdef7efdcaeef7bffdbdb5dbdef55f7befdfd77dfdf33f6fff75bef7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m411 : {n : Nat // e411 = n} := by
  have h : e411 = e411 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e412 := tape.bill axis 1008296 911753 (P m411.1) 126 19211 0xdd5557df7defd5f7eabd6effed55f7df7babbdeb5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m412 : {n : Nat // e412 = n} := by
  have h : e412 = e412 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f131 := Tape.Logged.note
  (Tape.paid_next m410.2 (by decide +kernel)
  (Tape.paid_next m411.2 (by decide +kernel)
  (Tape.paid_stop m412.2 (by decide +kernel))))

def e413 := tape.bill axis 1008296 19211 (sectionQ pool 3149 58) 321 761197 0xeaaeafdd7f557aaafd5555daab7d55effdaff7fbf77bbefdfabdfabeaaffd5555b77db6d6b556f7df6bfbefbafd555555555555b6dabfb7deb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m413 : {n : Nat // e413 = n} := by
  have h : e413 = e413 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e414 := tape.bill axis 1008296 761197 (P m413.1) 304 834363 0xaaad6aabfbf55555555556b5b6db6dad6aaaaaaaaddaf6daddbeeb7bf56fedb7df7d7beaaaaaaaf55555555555faad696db6df7db5eedaaebde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m414 : {n : Nat // e414 = n} := by
  have h : e414 = e414 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e415 := tape.bill axis 1008296 834363 (P m414.1) 330 856754 0xddf6bbf77b77d5aedbd555f601fbe76feeaaaad6db52b5aadad6aab5bed6b52d9b555ad6db554db6dbaaadb6d9f57dfdf5555f5ea7ed7f57d57 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m415 : {n : Nat // e415 = n} := by
  have h : e415 = e415 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e416 := tape.bill axis 1008296 856754 (P m415.1) 335 8014 0xdf56fdeddf57ed5fbdf7edeb5fb5abad6b7ad6ff77eebbbf55b5b555556aaab56d57bb5aaaddfbf7bafeab6dbaaaaabcaad6db5ae5aaaafbbfb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m416 : {n : Nat // e416 = n} := by
  have h : e416 = e416 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e417 := tape.bill axis 1008296 8014 (P m416.1) 210 28232 0x5576fafdf6adb7f75f6b7d55fb4bf37db752d76d6db7b6dbf5fab76bed6feddf6cd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m417 : {n : Nat // e417 = n} := by
  have h : e417 = e417 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f132 := Tape.Logged.note
  (Tape.paid_next m413.2 (by decide +kernel)
  (Tape.paid_next m414.2 (by decide +kernel)
  (Tape.paid_next m415.2 (by decide +kernel)
  (Tape.paid_next m416.2 (by decide +kernel)
  (Tape.paid_stop m417.2 (by decide +kernel))))))

def e418 := tape.bill axis 1008296 28232 (sectionQ pool 3207 47) 360 13932 0x3f5555575eff6feadbfafbfddbed34b5b7bbdef7abd5f5bf57adf7edefbf579fbd76f7bdb6efbeef5efdb5f76db6bdd79eaeedeb57dad6e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m418 : {n : Nat // e418 = n} := by
  have h : e418 = e418 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e419 := tape.bill axis 1008296 13932 (P m418.1) 360 9171 0x17dfd5fb5aed7ed5fbb7f6f5eddb6eb5efbf6fd7dff6deb5f6b7aadfb6beef7dddaadb2d555adb7ef6ebe7dfab576ff57b6f6bf7baf76ed75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m419 : {n : Nat // e419 = n} := by
  have h : e419 = e419 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e420 := tape.bill axis 1008296 9171 (P m419.1) 339 553020 0xadbf7dfaef6fdb6f5bbdb7dabdb7b4dbadb75dd5f7f777f5aeffaaafb6b6bfaadf6b57dfdead6abbadbad5abddeed6db5ad55ad6db6d6aaad6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m420 : {n : Nat // e420 = n} := by
  have h : e420 = e420 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e421 := tape.bill axis 1008296 553020 (P m420.1) 210 10370 0x5b6b5aab5adb6db6aad6df5ddbab73df7bbf7fbeefffffffffffffffffffffffbfb9a99af777ba4f775573fffffffffffffffffffffb76f7bda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m421 : {n : Nat // e421 = n} := by
  have h : e421 = e421 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e422 := tape.bill axis 1008296 10370 (P m421.1) 22 14354 0x5b7df7ffffffffffffffffffffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m422 : {n : Nat // e422 = n} := by
  have h : e422 = e422 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f133 := Tape.Logged.note
  (Tape.paid_next m418.2 (by decide +kernel)
  (Tape.paid_next m419.2 (by decide +kernel)
  (Tape.paid_next m420.2 (by decide +kernel)
  (Tape.paid_next m421.2 (by decide +kernel)
  (Tape.paid_stop m422.2 (by decide +kernel))))))

def e423 := tape.bill axis 1008296 14354 (sectionQ pool 3254 72) 294 518847 0x3eef7ddd776d5ddaf5fb777b6be7dbaaaaaaaaaaaadb5bbb56ad6d74dddeddaf5ad6b5ad6aab6aab5aad6b5ad6b55ad556b555b6d556b55eab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m423 : {n : Nat // e423 = n} := by
  have h : e423 = e423 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e424 := tape.bill axis 1008296 518847 (P m423.1) 297 162842 0x56ed555adb6daebaab5addb6d6a5adb6dad555adb6dd75556a35b4db6d555a9b69d75d55ad6d36d6ab5b6ddbb75aeab6db6db6fef6ddd75dbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m424 : {n : Nat // e424 = n} := by
  have h : e424 = e424 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e425 := tape.bill axis 1008296 162842 (P m424.1) 288 477934 0x5df76d6db7eef741ffd555555555555555555555555556fef6f6eddbb5aaab5b6edddddddb6b5ad6dba7777776ed6b55a6db7edb5aad6dbad56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m425 : {n : Nat // e425 = n} := by
  have h : e425 = e425 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e426 := tape.bill axis 1008296 477934 (P m425.1) 308 502436 0x5b6daaadb6bad4b53b7555adb6d556eedb6eaeaeadb6dbbbef77777afbb5aeb5addbb75aad6dbb76ad6a5add3b76eaab6db76dfdad75b6d56b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m426 : {n : Nat // e426 = n} := by
  have h : e426 = e426 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e427 := tape.bill axis 1008296 502436 (P m426.1) 305 235408 0x56b6d56db55ad75adbaadbb55ad6bf6ad5ad5ab5ab556ad6ad55ab5ab5ab556aefbfab5bdbbbddf77efbdeeeebaeb5b6da74edddddbb7b6dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m427 : {n : Nat // e427 = n} := by
  have h : e427 = e427 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e428 := tape.bill axis 1008296 235408 (P m427.1) 325 28566 0x5556b76eddeef6f6ed6b5addbb7a7b7a6dad6b5a9dbbbbbbbbbbbb76b5aafeed6b5ad6edd9ede9b6b55ad6f6f6f4f6dd75adb76ef77af77deb9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m428 : {n : Nat // e428 = n} := by
  have h : e428 = e428 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e429 := tape.bill axis 1008296 28566 (P m428.1) 315 399969 0x5eefbdf77bd5b5a5b5ab56d6adad76ad5adad5ab5d5db6baeb5addbdde9edddbb55b76ef77b76eeddbad6edefedab76dd6dd6addb75aab56edb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m429 : {n : Nat // e429 = n} := by
  have h : e429 = e429 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e430 := tape.bill axis 1008296 399969 (P m429.1) 335 600112 0xad6dd6b4eb5bdd36db6b3f7ddbefb9f7bf6d6edef7bbddbabbdbdd75ad75ddef77bbdb6ddd757ad7bb5d6dd6b6edbddadddbb56ef6eb5b76eed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m430 : {n : Nat // e430 = n} := by
  have h : e430 = e430 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e431 := tape.bill axis 1008296 600112 (P m430.1) 339 511321 0xdbbdee6f6f6edb6db5ad75deef77bef7deeddb6f6ef75adefb7bdbebefdb76f4eddb6adadb6edefbbbb4f6baeddbdbddd7ed756dd6dbadb75b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m431 : {n : Nat // e431 = n} := by
  have h : e431 = e431 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e432 := tape.bill axis 1008296 511321 (P m431.1) 292 746959 0xf5b6b6dd52ebb4eb5ad6bbbbdde9edbb776eb5aeeeef7bbddebfb6b5ab5aaaaaaaaaaab5b6d6db5ad55aaaaaaaaaaab5b6d6b6dad55aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m432 : {n : Nat // e432 = n} := by
  have h : e432 = e432 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e433 := tape.bill axis 1008296 746959 (P m432.1) 325 190622 0xad55ad6db5adad55555557abbbdb7addb7777afbeaaadef7ef7bfbeaf7ef2dbb5b77b6bab5d6ddda4ef5aedb5db7dbbbb56ededdbb576ed6db7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m433 : {n : Nat // e433 = n} := by
  have h : e433 = e433 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e434 := tape.bill axis 1008296 190622 (P m433.1) 143 518751 0x16f77b6da575ad7f756f7def7beb77b7bbeeb4edab6dab6ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m434 : {n : Nat // e434 = n} := by
  have h : e434 = e434 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f134 := Tape.Logged.note
  (Tape.paid_next m423.2 (by decide +kernel)
  (Tape.paid_next m424.2 (by decide +kernel)
  (Tape.paid_next m425.2 (by decide +kernel)
  (Tape.paid_next m426.2 (by decide +kernel)
  (Tape.paid_next m427.2 (by decide +kernel)
  (Tape.paid_next m428.2 (by decide +kernel)
  (Tape.paid_next m429.2 (by decide +kernel)
  (Tape.paid_next m430.2 (by decide +kernel)
  (Tape.paid_next m431.2 (by decide +kernel)
  (Tape.paid_next m432.2 (by decide +kernel)
  (Tape.paid_next m433.2 (by decide +kernel)
  (Tape.paid_stop m434.2 (by decide +kernel)))))))))))))

def e435 := tape.bill axis 1008296 518751 (sectionQ pool 3326 47) 249 292032 0xd556adb7dddbef36d5efbfddfbf76bdefddbffffffffffffffffffffffefffdfff5555555dffededddb6bbddf7bddddf7fbdeeffeb5dcd36eee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m435 : {n : Nat // e435 = n} := by
  have h : e435 = e435 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e436 := tape.bill axis 1008296 292032 (P m435.1) 326 17357 0xb6adad7dd6f7bbbf77af77df74b7eebfbb9edde6f5b6f6eb6adeffeedd6d6adf55fbdf7f5bafdecffedaaaaf7ffaddbb5db6ebb5aeeb6daeeb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m436 : {n : Nat // e436 = n} := by
  have h : e436 = e436 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e437 := tape.bill axis 1008296 17357 (P m436.1) 68 154563 0x75eff6df7df77bebef5fffd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m437 : {n : Nat // e437 = n} := by
  have h : e437 = e437 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f135 := Tape.Logged.note
  (Tape.paid_next m435.2 (by decide +kernel)
  (Tape.paid_next m436.2 (by decide +kernel)
  (Tape.paid_stop m437.2 (by decide +kernel))))

def e438 := tape.bill axis 1008296 154563 (sectionQ pool 3373 45) 353 7582 0x7dbbb6dbbf76eddbbbbbbbbbbbfbddefdeefefdfb777f5dbafbeffad6bbffefaabbf7abefbf7e9bfbfbfdfdeefbebb77dddbdbbbdeddeebaedd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m438 : {n : Nat // e438 = n} := by
  have h : e438 = e438 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e439 := tape.bill axis 1008296 7582 (P m438.1) 355 512046 0xaf7bbaedd5debaebddeeaab67efbfbbbbdf777ad775abeddf7bbdedd73daaf77beefefdcaafbdfaaaaaaaeeaab6fefbef7ddbb7bdbdf5eddeb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m439 : {n : Nat // e439 = n} := by
  have h : e439 = e439 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e440 := tape.bill axis 1008296 512046 (P m439.1) 280 293031 0x15b7fbbdddddef7db5eef7ed2aaaeaaaabbbb76abbdb556fdf7ffffffffffd56b6aaaaaaaadb5aaaaaaabdaab55555556b6dad6b6b5555f776f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m440 : {n : Nat // e440 = n} := by
  have h : e440 = e440 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e441 := tape.bill axis 1008296 293031 (P m440.1) 19 115777 0xbff6d555d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m441 : {n : Nat // e441 = n} := by
  have h : e441 = e441 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f136 := Tape.Logged.note
  (Tape.paid_next m438.2 (by decide +kernel)
  (Tape.paid_next m439.2 (by decide +kernel)
  (Tape.paid_next m440.2 (by decide +kernel)
  (Tape.paid_stop m441.2 (by decide +kernel)))))

def e442 := tape.bill axis 1008296 115777 (sectionQ pool 3418 60) 298 211727 0x777bdbdefbf777576faaaddaaaaabf556dad55556fbf6daa36db556db555555555555555b6aaaaaaaaaaaaaaaaaaab7bbdeeef7bad6abfdfeeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m442 : {n : Nat // e442 = n} := by
  have h : e442 = e442 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e443 := tape.bill axis 1008296 211727 (P m442.1) 340 14611 0xbdd3eed7776f5d6dbf6ef6d75b6eadb5d7d55555f6f5755f377cdb55bdaaaaafaaaaabbbdbaebaaabeff6ef5eddadfef5aedfaafb5d557bbb6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m443 : {n : Nat // e443 = n} := by
  have h : e443 = e443 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e444 := tape.bill axis 1008296 14611 (P m443.1) 294 886759 0xbeaaaadf7dfedeeded5f5eefdf7f6dbb76edb007fd57eaaaaaad55555aaaaaf6d56b5ab6d6b6dbeaaaaaab5adad6db6db6b556aaaaaaa9559b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m444 : {n : Nat // e444 = n} := by
  have h : e444 = e444 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e445 := tape.bill axis 1008296 886759 (P m444.1) 275 669637 0xd75dfdaab555555555556b56b6dadb6b5b5ad5aaaaaaf7eb56b556d5bfbeaaaaaaaaaaaaaaab5555555555555555555555557d6dadfdf76bb7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m445 : {n : Nat // e445 = n} := by
  have h : e445 = e445 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e446 := tape.bill axis 1008296 669637 (P m445.1) 337 1002293 0xaf5d5fbbdb757ef76feaaaaab556b6dadf555555555aaaaaaaaafdefff557fbeb7edf3dbfd76efeb7eaabfbbbbadfdf5bdb6bf6eb5eedfeaaf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m446 : {n : Nat // e446 = n} := by
  have h : e446 = e446 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e447 := tape.bill axis 1008296 1002293 (P m446.1) 326 930593 0xafdf7ddb7cdadb6af6db5b6dfbb5b6bedd6fbbbfbeeaabd57ef6b6f77df537aaab6db5aaaaaadfd96db6db6db6eb5ab5557b555555bdfbb76dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m447 : {n : Nat // e447 = n} := by
  have h : e447 = e447 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e448 := tape.bill axis 1008296 930593 (P m447.1) 83 161797 0xdbd6fdfb6f7d556daddbb75bbed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m448 : {n : Nat // e448 = n} := by
  have h : e448 = e448 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f137 := Tape.Logged.note
  (Tape.paid_next m442.2 (by decide +kernel)
  (Tape.paid_next m443.2 (by decide +kernel)
  (Tape.paid_next m444.2 (by decide +kernel)
  (Tape.paid_next m445.2 (by decide +kernel)
  (Tape.paid_next m446.2 (by decide +kernel)
  (Tape.paid_next m447.2 (by decide +kernel)
  (Tape.paid_stop m448.2 (by decide +kernel))))))))

def e449 := tape.bill axis 1008296 161797 (sectionQ pool 3478 59) 341 206961 0xebabded55557dff5bd7ddfb7b57bbb6d7556aafdff6eeddfd555555557b5fafd7a6b76d5f75eb6deaafbfffb5d5fbd6edebf5f55b7b7deaaf7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m449 : {n : Nat // e449 = n} := by
  have h : e449 = e449 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e450 := tape.bill axis 1008296 206961 (P m449.1) 338 844813 0x5f7bef7def67bef7d9baebaf73ddef77b7eddbb6d6ff7f7f6faf6f6eef6d6bdb5eaaeefdef6bdbb6efdeddb5efbfad6db6db6b5aaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m450 : {n : Nat // e450 = n} := by
  have h : e450 = e450 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e451 := tape.bill axis 1008296 844813 (P m450.1) 275 30249 0xaaaaaad55adb6dedbb76b5ad5fbf7b5df7ad5555555555555555556d55555555557b755555b6aaaaaaaaaaaaaaaaab5b6b5555f5cf6eb55fdfb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m451 : {n : Nat // e451 = n} := by
  have h : e451 = e451 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e452 := tape.bill axis 1008296 30249 (P m451.1) 322 257739 0x5efdfb5f56dbaadb400003d7bd776dbab7dddbddbbb5deedefbeebd6d5ecf6b9bbaaaaf76f7bddbb75af7776bb6ceeb5eeeefb7f7bb6b5ad4f7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m452 : {n : Nat // e452 = n} := by
  have h : e452 = e452 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e453 := tape.bill axis 1008296 257739 (P m452.1) 284 294 0xbbbb76ed6b5addbb7bbdb6edadba76eddd76efaaaaaaaaaaaaaaaaaaaaaaad5555555555555556aaab5555aaaaaaafbdbdad7f7db6d5af7febd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m453 : {n : Nat // e453 = n} := by
  have h : e453 = e453 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e454 := tape.bill axis 1008296 294 (P m453.1) 313 409517 0x5d75dbdbbefbb6d7bbbbb77bb57bbbdbef776eddbb76b5aaaaad6b6db6db76edcbb5ad55554b5b6db69bb76eddad6aaaaa5ad36db6ddbb76ed6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m454 : {n : Nat // e454 = n} := by
  have h : e454 = e454 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e455 := tape.bill axis 1008296 409517 (P m454.1) 64 3451 0x5ab55f7ffffffffffffffffffffffffffffef555b5f77abbdf9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m455 : {n : Nat // e455 = n} := by
  have h : e455 = e455 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f138 := Tape.Logged.note
  (Tape.paid_next m449.2 (by decide +kernel)
  (Tape.paid_next m450.2 (by decide +kernel)
  (Tape.paid_next m451.2 (by decide +kernel)
  (Tape.paid_next m452.2 (by decide +kernel)
  (Tape.paid_next m453.2 (by decide +kernel)
  (Tape.paid_next m454.2 (by decide +kernel)
  (Tape.paid_stop m455.2 (by decide +kernel))))))))

def e456 := tape.bill axis 1008296 3451 (sectionQ pool 3537 61) 282 624003 0x7ff55aedef7776eeed6b7bbef6dbadb6f6f77b776d75dfd5556aad555555555555aab5555aaaaaaaaaaaad5556ad5555adf6d6b556b55b5ad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m456 : {n : Nat // e456 = n} := by
  have h : e456 = e456 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e457 := tape.bill axis 1008296 624003 (P m456.1) 215 435257 0x56b5adad6b55b5ad6aad6b5b6ad6b5adaad6b5adabb7b77defbbf7b5fbfbef7d8003fffffffffffffffffffffffffffffffd555eab6addb75ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m457 : {n : Nat // e457 = n} := by
  have h : e457 = e457 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e458 := tape.bill axis 1008296 435257 (P m457.1) 318 914922 0xbad6ddb56edbad6dd6b6edab76ed56b5d6b6eb56ebfb6ddbad6b5bdbb76eddbb75ad6b74eddeed6fb7d36db5ad6b7b777777776ab7bdbef5b6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m458 : {n : Nat // e458 = n} := by
  have h : e458 = e458 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e459 := tape.bill axis 1008296 914922 (P m458.1) 309 154961 0xdb5bef7bdf7bdf4f756db5dad756db5dad756dab5ab5b5db6eab6ed6ddd6f5b5d36ad5adaaad6d754d4bab6b6eadb6bb5b6d76df77b7fffefde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m459 : {n : Nat // e459 = n} := by
  have h : e459 = e459 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e460 := tape.bill axis 1008296 154961 (P m459.1) 319 229728 0xfbbe7befbab5b75ab76dadb5adbb6a96dd4b4eb56ed56b5d6b6bebb7dab5ed5b5aedeeeb5dbbb5aeddb6d7b7bdddadb7bb7b776daeddbeed4b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m460 : {n : Nat // e460 = n} := by
  have h : e460 = e460 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e461 := tape.bill axis 1008296 229728 (P m460.1) 329 201909 0x5ddeeb5dbb7776d6deef7bb5dbbf76d9dbafefee7df7777efdded6ad6b5b5aad6b55b5ad6adb56ad6b6fb5dbdddd5aeddebabbde9daededeedb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m461 : {n : Nat // e461 = n} := by
  have h : e461 = e461 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e462 := tape.bill axis 1008296 201909 (P m461.1) 349 363700 0xb4bb57b5afbb53dfdefdfdddf555556eedfbdf7bf75b77d7bdddb6db6ddaec9bbaf7676d5b7ddeb7beeb7db6ddbb7777bdafb6aebf7efedbddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m462 : {n : Nat // e462 = n} := by
  have h : e462 = e462 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e463 := tape.bill axis 1008296 363700 (P m462.1) 286 14402 0x5ad6b5b7fcb556abdb3edf4db7ddf6eab6db6db6aadb6f7bdf6f7ef7eaaaad6db6d6aaaabead6dd6afdf56b6aaeeb75f6ed6ded6ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m463 : {n : Nat // e463 = n} := by
  have h : e463 = e463 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f139 := Tape.Logged.note
  (Tape.paid_next m456.2 (by decide +kernel)
  (Tape.paid_next m457.2 (by decide +kernel)
  (Tape.paid_next m458.2 (by decide +kernel)
  (Tape.paid_next m459.2 (by decide +kernel)
  (Tape.paid_next m460.2 (by decide +kernel)
  (Tape.paid_next m461.2 (by decide +kernel)
  (Tape.paid_next m462.2 (by decide +kernel)
  (Tape.paid_stop m463.2 (by decide +kernel)))))))))

def e464 := tape.bill axis 1008296 14402 (sectionQ pool 3598 66) 329 920776 0xbfbeaabe87dead6b7bd6deeedb6eddbaeaaad6db6db6dad5552d6eddbb76b5556b5ab76eddad6afef76f7deeeab4f7ddef6d7abdeaaabdd555e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m464 : {n : Nat // e464 = n} := by
  have h : e464 = e464 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e465 := tape.bill axis 1008296 920776 (P m464.1) 319 364624 0xdeaaaab5adad7ededdbad1f775fb6ed5ab776eddbdf5baad56ad56aab6b5aaab55ab55ad56d6b5aaaafefb6faad6bdadfeaaabf756ebfbf7595 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m465 : {n : Nat // e465 = n} := by
  have h : e465 = e465 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e466 := tape.bill axis 1008296 364624 (P m465.1) 316 12377 0xddbdbddad5f7f5f7d57edbeeafaaaf7efd35beffaaaaaaaaad6b5aaaaaaaaaad6b5aaaaaaaaad6b5aaaaaaaaabef6f6cfbb56d6d7af75bbbfb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m466 : {n : Nat // e466 = n} := by
  have h : e466 = e466 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e467 := tape.bill axis 1008296 12377 (P m466.1) 333 473692 0xbaefaf56ddfeebb7deeaad6dba76eefaedd56b5f5b77daad5f6d6beaaadf56b5afdabf7b77df7eefbaefef5f77f555555555555ab7abd6bf7fe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m467 : {n : Nat // e467 = n} := by
  have h : e467 = e467 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e468 := tape.bill axis 1008296 473692 (P m467.1) 305 687101 0x6eed7d6aadaaaaaabead6b6b5b7eed5bdd6defbddfbbf5fbdbcfb5555555555555ad6db5b6d6b56aaaaaeaaaaaaaaa8b556b6b5b4db6db6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m468 : {n : Nat // e468 = n} := by
  have h : e468 = e468 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e469 := tape.bill axis 1008296 687101 (P m468.1) 332 567745 0x56b6eaad6b6dad6aaaaaaaaaaaaaaaaab5bfbab6ad5ab75bb6d7b6fdbeff56bbadbefefdef77befbbb7dbbb777b555ebeed6db7fddb6dbed6be false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m469 : {n : Nat // e469 = n} := by
  have h : e469 = e469 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e470 := tape.bill axis 1008296 567745 (P m469.1) 24 25057 0x551eedad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m470 : {n : Nat // e470 = n} := by
  have h : e470 = e470 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f140 := Tape.Logged.note
  (Tape.paid_next m464.2 (by decide +kernel)
  (Tape.paid_next m465.2 (by decide +kernel)
  (Tape.paid_next m466.2 (by decide +kernel)
  (Tape.paid_next m467.2 (by decide +kernel)
  (Tape.paid_next m468.2 (by decide +kernel)
  (Tape.paid_next m469.2 (by decide +kernel)
  (Tape.paid_stop m470.2 (by decide +kernel))))))))

def e471 := tape.bill axis 1008296 25057 (sectionQ pool 3664 73) 316 459348 0xffdd5f7756bff75d5aad6aaadaaaf5a6edaedef76bad555ad6db6db6db6d6daaad5556ab6aad55adbbbb6b6f7f6fdbebdd6f6eb6bdddf77eeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m471 : {n : Nat // e471 = n} := by
  have h : e471 = e471 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e472 := tape.bill axis 1008296 459348 (P m471.1) 304 784890 0xaadd7b5eabbefbf7bbdad6dfb5adfcfeedab56d6d76b6ad5adb5b5ab6b6b6ad6d6d6ad7eddb5daaaaaab6d6aaaaaaad6b5aaaeaaaaaab5b6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m472 : {n : Nat // e472 = n} := by
  have h : e472 = e472 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e473 := tape.bill axis 1008296 784890 (P m472.1) 351 7970 0xad555555ad6ddb56dbbbbfedfabdbb7baaabdddabddbb76f2aaabaad6ededaddd6b5addbdbb7776b57ed76f77dbb777bbdb5bd5dbe55ed5eddf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m473 : {n : Nat // e473 = n} := by
  have h : e473 = e473 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e474 := tape.bill axis 1008296 7970 (P m473.1) 345 701248 0x575f6daf6f7757d5bdaaad6db5afaafdb6d6d6d57dded6bfeeddad5adb6b7fef96ab6fbeed5d75b5d4f655bebb7dbdbdabad5fba5ad6db6d6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m474 : {n : Nat // e474 = n} := by
  have h : e474 = e474 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e475 := tape.bill axis 1008296 701248 (P m474.1) 292 319951 0x555556b5b696b6b5aaaaaab5adb6dad55aaaaadf6dad6ad6aaaaaad6b6dadb6db6d6b5555556aad6b6db6db6dadfe75557afb4dabedef75ad7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m475 : {n : Nat // e475 = n} := by
  have h : e475 = e475 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e476 := tape.bill axis 1008296 319951 (P m475.1) 360 908367 0x2b7bdd57bcb5bf7bf7aeedabb6f57eaedfabdd6bf6eadaeeaaa9ddab7b7579eadb4eedfbabeb5eeaab5d6ddd6aeedbdafbf7ddb5f76dbb555ae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m476 : {n : Nat // e476 = n} := by
  have h : e476 = e476 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e477 := tape.bill axis 1008296 908367 (P m476.1) 303 862066 0xafddbbdad5557f6f6b7dab5b7b76f6df7ad5555555556b6db6b5aaaaaabfd6b6dadb6db6d96dad5ad55555555fbeb5ad6aaaaaaaad6daaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m477 : {n : Nat // e477 = n} := by
  have h : e477 = e477 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e478 := tape.bill axis 1008296 862066 (P m477.1) 71 91350 0x156db6b56b556aaaaaaaab5adadb6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m478 : {n : Nat // e478 = n} := by
  have h : e478 = e478 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f141 := Tape.Logged.note
  (Tape.paid_next m471.2 (by decide +kernel)
  (Tape.paid_next m472.2 (by decide +kernel)
  (Tape.paid_next m473.2 (by decide +kernel)
  (Tape.paid_next m474.2 (by decide +kernel)
  (Tape.paid_next m475.2 (by decide +kernel)
  (Tape.paid_next m476.2 (by decide +kernel)
  (Tape.paid_next m477.2 (by decide +kernel)
  (Tape.paid_stop m478.2 (by decide +kernel)))))))))

def e479 := tape.bill axis 1008296 91350 (sectionQ pool 3737 55) 354 653243 0xefb7bf77d7bddddbb5ad56efd57f5f6aafdf6d7dbdfbaeddb534f7ffab5555556aaf6aeeebf5b6abb577d6edefbdd556bb7bb77bdbb76f7bbdf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m479 : {n : Nat // e479 = n} := by
  have h : e479 = e479 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e480 := tape.bill axis 1008296 653243 (P m479.1) 316 791894 0xddddef77adde7bbefdbef6fdf6edadfdabed6bbedf7fbda5be6bd6fbb7ddad6db5ad5ad555555555555555adb6db6db5aab5555555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m480 : {n : Nat // e480 = n} := by
  have h : e480 = e480 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e481 := tape.bill axis 1008296 791894 (P m480.1) 318 64682 0xb5b6d7bfed557df5bb7def71f6f55af6edd5abb7ddffab7bb6db6b5aab55555adad6db6d6aabd75bbaaad7dbb6ead6edb6b6eeddddd6baed5f5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m481 : {n : Nat // e481 = n} := by
  have h : e481 = e481 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e482 := tape.bill axis 1008296 64682 (P m481.1) 286 608083 0x7beefdf5aaabbdebbdbf56aadaadbf7ddebbdded6aaaaab5b6db5ad55ad6d6b5aaaaad6b6db6b5556b6dadb6dad555adb6dad6aaaab5adb6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m482 : {n : Nat // e482 = n} := by
  have h : e482 = e482 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e483 := tape.bill axis 1008296 608083 (P m482.1) 296 622823 0x55556b5b4d6b5556b6b1b6d6b5556b6db6db5ad7f7bba7b7bb9dedf55efeef5f7b5ad6b5ad6b5aadb5aaadb6aab6d6ab5ad6ab5b6b556db6ab5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m483 : {n : Nat // e483 = n} := by
  have h : e483 = e483 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e484 := tape.bill axis 1008296 622823 (P m483.1) 278 476484 0xad6b55b6b5556dad6b5ad6aab6dad56b6d756ad5ab56d5ab56ad5ab5b56ad5aab56ad5ab56aad5ab56aad5ab5b5b5adad5ab5b5ab56fbe5b6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m484 : {n : Nat // e484 = n} := by
  have h : e484 = e484 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e485 := tape.bill axis 1008296 476484 (P m484.1) 291 3645 0x1eb7dfbf7bbbefdeeeb76edeecbdee7bf7b73def6ebafbbddbfab6eb6eeab5b6edb6d36ab6adaddb5dd5adb7ddeeddddefd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m485 : {n : Nat // e485 = n} := by
  have h : e485 = e485 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f142 := Tape.Logged.note
  (Tape.paid_next m479.2 (by decide +kernel)
  (Tape.paid_next m480.2 (by decide +kernel)
  (Tape.paid_next m481.2 (by decide +kernel)
  (Tape.paid_next m482.2 (by decide +kernel)
  (Tape.paid_next m483.2 (by decide +kernel)
  (Tape.paid_next m484.2 (by decide +kernel)
  (Tape.paid_stop m485.2 (by decide +kernel))))))))

def e486 := tape.bill axis 1008296 3645 (sectionQ pool 3792 52) 279 770776 0xadf7ef7ef7ddb5556b5b6d6b556aaaab5ab5b6db5ad555555ad6db6d6aaaaaaad6b6b5adad6aaaaaad6b6db6b556aaaab5adad6db5ad555555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m486 : {n : Nat // e486 = n} := by
  have h : e486 = e486 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e487 := tape.bill axis 1008296 770776 (P m486.1) 354 270878 0x6adafbb7def7bedbb67ddefbef7b27b75dbf7f7befddbb5fdefb3bdbbb5ea63d56fbfdf9f7bd6faf776aeeebaad6eddeeeeeececd6b5addbdbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m487 : {n : Nat // e487 = n} := by
  have h : e487 = e487 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e488 := tape.bill axis 1008296 270878 (P m487.1) 336 270865 0x5ddbbbbaeaab6dabf7bd5eeef676f777aed6eadb6ef775eeb5f3ff77bdafaaf57eaaf7ddeeb5ed56edd3dddaed6cddbbbb5ab7b7bbdab5d6bb7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m488 : {n : Nat // e488 = n} := by
  have h : e488 = e488 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e489 := tape.bill axis 1008296 270865 (P m488.1) 303 327539 0xbbdffdb7effffedabeedded76ed776f6bfab7eefbd5557eaaaaeadd7fab6d5addeeeddf6f7aaabcaaaaab555555d555556b7f5eeabf7ffef7dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m489 : {n : Nat // e489 = n} := by
  have h : e489 = e489 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e490 := tape.bill axis 1008296 327539 (P m489.1) 329 929266 0x6bdbbbf6bbef6df7b6dafefebf5555db6d6ad76b6db6b55fb6dddddddbdbbb77dbef7bfff55addbdb6dfd7bff55557efffeeeddafaeef7ddbda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m490 : {n : Nat // e490 = n} := by
  have h : e490 = e490 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e491 := tape.bill axis 1008296 929266 (P m490.1) 16 109360 0x577fedd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m491 : {n : Nat // e491 = n} := by
  have h : e491 = e491 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f143 := Tape.Logged.note
  (Tape.paid_next m486.2 (by decide +kernel)
  (Tape.paid_next m487.2 (by decide +kernel)
  (Tape.paid_next m488.2 (by decide +kernel)
  (Tape.paid_next m489.2 (by decide +kernel)
  (Tape.paid_next m490.2 (by decide +kernel)
  (Tape.paid_stop m491.2 (by decide +kernel)))))))

def e492 := tape.bill axis 1008296 109360 (sectionQ pool 3844 76) 344 698717 0xedbbbbddbdb76b775a96d6db6d6aabfd55d6eb6feddaf7daad6dbb6fd7eddbeda6dad6aafddfbdef77befdf7bbd757adaaab5ad6afb5ad56db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m492 : {n : Nat // e492 = n} := by
  have h : e492 = e492 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e493 := tape.bill axis 1008296 698717 (P m492.1) 337 503919 0xaad6b5add5b7b4b6f7abf6d5aeaddb75b76a5b55fddddbd6deeef7697b6ef77776f7bbaf7b6eaddcedbebbeedddf77bdddeedd6b6eddbaeb556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m493 : {n : Nat // e493 = n} := by
  have h : e493 = e493 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e494 := tape.bill axis 1008296 503919 (P m493.1) 351 80618 0xb5b5b6db6db6b5556a5b6ddbb75aaaf7b7bbef7776f7756bf5adeafbb5eaddd776adfdf7bdd75ddafbb6adbaeb5aaecf555b7bdbdeddf72dad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m494 : {n : Nat // e494 = n} := by
  have h : e494 = e494 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e495 := tape.bill axis 1008296 80618 (P m494.1) 321 776823 0x75eeeed6bfebdafb77afddfbb5bf7556b6d55b6ab5ad6b5ad56daab6db55ad6b5ad6b5ad57b5d77bb7af5eeedebdbbbb6baeeedad7f6d6aab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m495 : {n : Nat // e495 = n} := by
  have h : e495 = e495 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e496 := tape.bill axis 1008296 776823 (P m495.1) 318 6164 0x555b5556b5555ad6b55b6b556b5555ad6b555ad555aaaad6b5abf54baeb5f5eedb5f7badb6db7b6bfad7d55aeeedfbdd5fb7bda556d6f7feaaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m496 : {n : Nat // e496 = n} := by
  have h : e496 = e496 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e497 := tape.bill axis 1008296 6164 (P m496.1) 355 479533 0xbbdbbf500fbadad6b7eebbdef7ab55555fad7b57ed7ed5bf5aafdb6d5fbed5fdfbbf7baaabafb6bed5576f7bab5dd6d5efbdded769b6db6d6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m497 : {n : Nat // e497 = n} := by
  have h : e497 = e497 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e498 := tape.bill axis 1008296 479533 (P m497.1) 10 9126 0x2afd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m498 : {n : Nat // e498 = n} := by
  have h : e498 = e498 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f144 := Tape.Logged.note
  (Tape.paid_next m492.2 (by decide +kernel)
  (Tape.paid_next m493.2 (by decide +kernel)
  (Tape.paid_next m494.2 (by decide +kernel)
  (Tape.paid_next m495.2 (by decide +kernel)
  (Tape.paid_next m496.2 (by decide +kernel)
  (Tape.paid_next m497.2 (by decide +kernel)
  (Tape.paid_stop m498.2 (by decide +kernel))))))))

def e499 := tape.bill axis 1008296 9126 (sectionQ pool 3920 49) 301 638890 0xff6fddbf5555fbdbf7555eaeafb5aaab5adadb6dad6aa96b6dad6aad55ad6db5ad55ab36d6aaad6b6dad6aaaab5adb6b5aaaaad6b6dad6aaeaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m499 : {n : Nat // e499 = n} := by
  have h : e499 = e499 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e500 := tape.bill axis 1008296 638890 (P m499.1) 334 44458 0x555ad6db6d6aaad6a6b5ad55556b5b6d6b556b5adad6da6db6fdb6df7beeabd6f6b57f76f56aff7b6fb6b3555fb2afaaedfdbadfedb5ad4daaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m500 : {n : Nat // e500 = n} := by
  have h : e500 = e500 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e501 := tape.bill axis 1008296 44458 (P m500.1) 350 122799 0x5fbdfdfdfaf7bff776befbbdbabf7bbbdddf7776f66d76edded75abdd67bdb75dae96b5b5df7bdddf7efad6dbeedeeeeed77baf5fbf6f5bb7b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m501 : {n : Nat // e501 = n} := by
  have h : e501 = e501 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e502 := tape.bill axis 1008296 122799 (P m501.1) 292 1007968 0x5daddb6eddbb76ebfb5dbbfbf6faab6d55555555556ad55555557eb55a9b6eddabbb9afd55555555ad555555555ad6afbeefb776dddefbe0002 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m502 : {n : Nat // e502 = n} := by
  have h : e502 = e502 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e503 := tape.bill axis 1008296 1007968 (P m502.1) 251 921287 0x555555555555555555555555555555555555555555555557df5555555555556b5b5b6db5aaaaaaaaaaaaaaaaaad55ad6db6db6b556aaabb57aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m503 : {n : Nat // e503 = n} := by
  have h : e503 = e503 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e504 := tape.bill axis 1008296 921287 (P m503.1) 292 947927 0xaaaaaaaaaaaaadb6b55555555555555555555555b6daaaaaaaaaaab9ad5df6dbbfbadef76eb76ddaef7d775555b6b55ab5b55beedbb55facef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m504 : {n : Nat // e504 = n} := by
  have h : e504 = e504 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e505 := tape.bill axis 1008296 947927 (P m504.1) 166 146878 0x3555555aaadad6db6d6aaaaaaad6b6dad6ad6aaaab5b6d6db6d6aaaaaaad6bd5aff9ffffaa9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m505 : {n : Nat // e505 = n} := by
  have h : e505 = e505 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f145 := Tape.Logged.note
  (Tape.paid_next m499.2 (by decide +kernel)
  (Tape.paid_next m500.2 (by decide +kernel)
  (Tape.paid_next m501.2 (by decide +kernel)
  (Tape.paid_next m502.2 (by decide +kernel)
  (Tape.paid_next m503.2 (by decide +kernel)
  (Tape.paid_next m504.2 (by decide +kernel)
  (Tape.paid_stop m505.2 (by decide +kernel))))))))

def a71 := [R m349.1,R m348.1,R m347.1,R m346.1,R m345.1]

def b71 := (U a71).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c71 : {n : Nat // b71 = n} := by
  have h : b71 = b71 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g71 := Sparse.Dispatch.restored c71.2 (by decide +kernel)

def a72 := [R m344.1,R m354.1,R m353.1,R m352.1]

def b72 := (U a72).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c72 : {n : Nat // b72 = n} := by
  have h : b72 = b72 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g72 := Sparse.Dispatch.restored c72.2 (by decide +kernel)

def a73 := [R m351.1,R m350.1,R m358.1,R m357.1]

def b73 := (U a73).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c73 : {n : Nat // b73 = n} := by
  have h : b73 = b73 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g73 := Sparse.Dispatch.restored c73.2 (by decide +kernel)

def a74 := [R m356.1,R m355.1,R m362.1,R m361.1,R m360.1]

def b74 := (U a74).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c74 : {n : Nat // b74 = n} := by
  have h : b74 = b74 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g74 := Sparse.Dispatch.restored c74.2 (by decide +kernel)

def a75 := [R m359.1,R m366.1,R m365.1,R m364.1,R m363.1]

def b75 := (U a75).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c75 : {n : Nat // b75 = n} := by
  have h : b75 = b75 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g75 := Sparse.Dispatch.restored c75.2 (by decide +kernel)

def a76 := [R m375.1,R m374.1,R m373.1,R m372.1]

def b76 := (U a76).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c76 : {n : Nat // b76 = n} := by
  have h : b76 = b76 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g76 := Sparse.Dispatch.restored c76.2 (by decide +kernel)

def a77 := [R m371.1,R m370.1,R m369.1,R m368.1]

def b77 := (U a77).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c77 : {n : Nat // b77 = n} := by
  have h : b77 = b77 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g77 := Sparse.Dispatch.restored c77.2 (by decide +kernel)

def a78 := [R m367.1,R m383.1,R m382.1,R m381.1,R m380.1]

def b78 := (U a78).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c78 : {n : Nat // b78 = n} := by
  have h : b78 = b78 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g78 := Sparse.Dispatch.restored c78.2 (by decide +kernel)

def a79 := [R m379.1,R m378.1,R m377.1,R m376.1]

def b79 := (U a79).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c79 : {n : Nat // b79 = n} := by
  have h : b79 = b79 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g79 := Sparse.Dispatch.restored c79.2 (by decide +kernel)

def a80 := [R m387.1,R m386.1,R m385.1,R m384.1,R m391.1]

def b80 := (U a80).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c80 : {n : Nat // b80 = n} := by
  have h : b80 = b80 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g80 := Sparse.Dispatch.restored c80.2 (by decide +kernel)

def a81 := [R m390.1,R m389.1,R m388.1,R m395.1]

def b81 := (U a81).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c81 : {n : Nat // b81 = n} := by
  have h : b81 = b81 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g81 := Sparse.Dispatch.restored c81.2 (by decide +kernel)

def a82 := [R m394.1,R m393.1,R m392.1,R m404.1]

def b82 := (U a82).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c82 : {n : Nat // b82 = n} := by
  have h : b82 = b82 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g82 := Sparse.Dispatch.restored c82.2 (by decide +kernel)

def a83 := [R m403.1,R m402.1,R m401.1,R m400.1]

def b83 := (U a83).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c83 : {n : Nat // b83 = n} := by
  have h : b83 = b83 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g83 := Sparse.Dispatch.restored c83.2 (by decide +kernel)

def a84 := [R m399.1,R m398.1,R m397.1,R m396.1]

def b84 := (U a84).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c84 : {n : Nat // b84 = n} := by
  have h : b84 = b84 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g84 := Sparse.Dispatch.restored c84.2 (by decide +kernel)

def a85 := [R m409.1,R m408.1,R m407.1,R m406.1]

def b85 := (U a85).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c85 : {n : Nat // b85 = n} := by
  have h : b85 = b85 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g85 := Sparse.Dispatch.restored c85.2 (by decide +kernel)

def a86 := [R m405.1,R m412.1,R m411.1,R m410.1,R m417.1]

def b86 := (U a86).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c86 : {n : Nat // b86 = n} := by
  have h : b86 = b86 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g86 := Sparse.Dispatch.restored c86.2 (by decide +kernel)

def a87 := [R m416.1,R m415.1,R m414.1,R m413.1,R m422.1]

def b87 := (U a87).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c87 : {n : Nat // b87 = n} := by
  have h : b87 = b87 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g87 := Sparse.Dispatch.restored c87.2 (by decide +kernel)

def a88 := [R m421.1,R m420.1,R m419.1,R m418.1,R m434.1]

def b88 := (U a88).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c88 : {n : Nat // b88 = n} := by
  have h : b88 = b88 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g88 := Sparse.Dispatch.restored c88.2 (by decide +kernel)

def a89 := [R m433.1,R m432.1,R m431.1,R m430.1]

def b89 := (U a89).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c89 : {n : Nat // b89 = n} := by
  have h : b89 = b89 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g89 := Sparse.Dispatch.restored c89.2 (by decide +kernel)

def a90 := [R m429.1,R m428.1,R m427.1,R m426.1]

def b90 := (U a90).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c90 : {n : Nat // b90 = n} := by
  have h : b90 = b90 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g90 := Sparse.Dispatch.restored c90.2 (by decide +kernel)

def a91 := [R m425.1,R m424.1,R m423.1,R m437.1,R m436.1]

def b91 := (U a91).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c91 : {n : Nat // b91 = n} := by
  have h : b91 = b91 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g91 := Sparse.Dispatch.restored c91.2 (by decide +kernel)

def a92 := [R m435.1,R m441.1,R m440.1,R m439.1,R m438.1,R m448.1]

def b92 := (U a92).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c92 : {n : Nat // b92 = n} := by
  have h : b92 = b92 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g92 := Sparse.Dispatch.restored c92.2 (by decide +kernel)

def a93 := [R m447.1,R m446.1,R m445.1,R m444.1]

def b93 := (U a93).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c93 : {n : Nat // b93 = n} := by
  have h : b93 = b93 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g93 := Sparse.Dispatch.restored c93.2 (by decide +kernel)

def a94 := [R m443.1,R m442.1,R m455.1,R m454.1,R m453.1]

def b94 := (U a94).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c94 : {n : Nat // b94 = n} := by
  have h : b94 = b94 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g94 := Sparse.Dispatch.restored c94.2 (by decide +kernel)

def a95 := [R m452.1,R m451.1,R m450.1,R m449.1]

def b95 := (U a95).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c95 : {n : Nat // b95 = n} := by
  have h : b95 = b95 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g95 := Sparse.Dispatch.restored c95.2 (by decide +kernel)

def a96 := [R m463.1,R m462.1,R m461.1,R m460.1]

def b96 := (U a96).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c96 : {n : Nat // b96 = n} := by
  have h : b96 = b96 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g96 := Sparse.Dispatch.restored c96.2 (by decide +kernel)

def a97 := [R m459.1,R m458.1,R m457.1,R m456.1,R m470.1]

def b97 := (U a97).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c97 : {n : Nat // b97 = n} := by
  have h : b97 = b97 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g97 := Sparse.Dispatch.restored c97.2 (by decide +kernel)

def a98 := [R m469.1,R m468.1,R m467.1,R m466.1]

def b98 := (U a98).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c98 : {n : Nat // b98 = n} := by
  have h : b98 = b98 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g98 := Sparse.Dispatch.restored c98.2 (by decide +kernel)

def a99 := [R m465.1,R m464.1,R m478.1,R m477.1,R m476.1]

def b99 := (U a99).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c99 : {n : Nat // b99 = n} := by
  have h : b99 = b99 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g99 := Sparse.Dispatch.restored c99.2 (by decide +kernel)

def a100 := [R m475.1,R m474.1,R m473.1,R m472.1]

def b100 := (U a100).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c100 : {n : Nat // b100 = n} := by
  have h : b100 = b100 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g100 := Sparse.Dispatch.restored c100.2 (by decide +kernel)

def a101 := [R m471.1,R m485.1,R m484.1,R m483.1]

def b101 := (U a101).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c101 : {n : Nat // b101 = n} := by
  have h : b101 = b101 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g101 := Sparse.Dispatch.restored c101.2 (by decide +kernel)

def a102 := [R m482.1,R m481.1,R m480.1,R m479.1,R m491.1]

def b102 := (U a102).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c102 : {n : Nat // b102 = n} := by
  have h : b102 = b102 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g102 := Sparse.Dispatch.restored c102.2 (by decide +kernel)

def a103 := [R m490.1,R m489.1,R m488.1,R m487.1]

def b103 := (U a103).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c103 : {n : Nat // b103 = n} := by
  have h : b103 = b103 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g103 := Sparse.Dispatch.restored c103.2 (by decide +kernel)

def a104 := [R m486.1,R m498.1,R m497.1,R m496.1,R m495.1]

def b104 := (U a104).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c104 : {n : Nat // b104 = n} := by
  have h : b104 = b104 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g104 := Sparse.Dispatch.restored c104.2 (by decide +kernel)

def a105 := [R m494.1,R m493.1,R m492.1,R m505.1]

def b105 := (U a105).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c105 : {n : Nat // b105 = n} := by
  have h : b105 = b105 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g105 := Sparse.Dispatch.restored c105.2 (by decide +kernel)

def a106 := [R m504.1,R m503.1,R m502.1,R m501.1]

def b106 := (U a106).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c106 : {n : Nat // b106 = n} := by
  have h : b106 = b106 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g106 := Sparse.Dispatch.restored c106.2 (by decide +kernel)

def a107 := [R m500.1,R m499.1]

def b107 := (U a107).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c107 : {n : Nat // b107 = n} := by
  have h : b107 = b107 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g107 := Sparse.Dispatch.restored c107.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg2 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f119 (Tape.Folder.link f120 f121)) (Tape.Folder.link f122 (Tape.Folder.link f123 f124))) (Tape.Folder.link (Tape.Folder.link f125 (Tape.Folder.link f126 f127)) (Tape.Folder.link (Tape.Folder.link f128 f129) (Tape.Folder.link f130 f131)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f132 (Tape.Folder.link f133 f134)) (Tape.Folder.link (Tape.Folder.link f135 f136) (Tape.Folder.link f137 f138))) (Tape.Folder.link (Tape.Folder.link f139 (Tape.Folder.link f140 f141)) (Tape.Folder.link (Tape.Folder.link f142 f143) (Tape.Folder.link f144 f145)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered2 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g71 g72) (TotalsOf.link g73 g74)) (TotalsOf.link (TotalsOf.link g75 g76) (TotalsOf.link g77 (TotalsOf.link g78 g79)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g80 g81) (TotalsOf.link g82 g83)) (TotalsOf.link (TotalsOf.link g84 g85) (TotalsOf.link g86 (TotalsOf.link g87 g88))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g89 g90) (TotalsOf.link g91 g92)) (TotalsOf.link (TotalsOf.link g93 g94) (TotalsOf.link g95 (TotalsOf.link g96 g97)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g98 g99) (TotalsOf.link g100 (TotalsOf.link g101 g102))) (TotalsOf.link (TotalsOf.link g103 g104) (TotalsOf.link g105 (TotalsOf.link g106 g107))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total2 : TotalsOf leg2.logs := gathered2

def checkpoint2 := total2.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache2 : {n : Nat // checkpoint2 = n} := by
  have h : checkpoint2 = checkpoint2 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net2 := total2.cache cache2.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
