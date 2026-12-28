import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e2643 := tape.bill axis 1008296 685406 (sectionQ pool 7431 21) 343 66132 0x6b5ad76b6badddedd75d3577bbbaeef76f7afbbb6eeddb6f77bdeeedbdf5deebbd7777d7deef7bf7bbeef6fbbdd7bbbd9eebeebef6fb73df7b7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2643 : {n : Nat // e2643 = n} := by
  have h : e2643 = e2643 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2644 := tape.bill axis 1008296 66132 (P m2643.1) 360 234908 0xbdf77bef6fbed77ef77bedfbbbdd7777bdfb6efbdf6f5dfdf77ddddef7bbdef7def7bd77dfbef7bbaf7f7bddddbbbb7ef7ddfbbbaefbdbf7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2644 : {n : Nat // e2644 = n} := by
  have h : e2644 = e2644 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2645 := tape.bill axis 1008296 234908 (P m2644.1) 360 725443 0xeef7bb77befdfb7bdddbdefbdfbefb7befbbefafbefdf7bfbef779f6fb6eef7f7defef6ef6f77777775fbf7f7dfbf7fb7afeddbf77ef7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2645 : {n : Nat // e2645 = n} := by
  have h : e2645 = e2645 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2646 := tape.bill axis 1008296 725443 (P m2645.1) 342 576677 0xddadaedbab75ad5bdd6bbd6d6dad6f7def777b65775ef557bd8f7db6ef77bb77bbbdbdbdeef5bdbebdbddeeefaf7bbd3eedd7bbeeeedbf7bdf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2646 : {n : Nat // e2646 = n} := by
  have h : e2646 = e2646 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2647 := tape.bill axis 1008296 576677 (P m2646.1) 360 43482 0x26b9deefddd7efbdddee6f7bdbdbbdf7bb7df777d7dfb76b9fbdeef5afbf7bbddefef77ddddf7df5bbdedef7de7bef7bbdcf7f7bbddef7bdf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2647 : {n : Nat // e2647 = n} := by
  have h : e2647 = e2647 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2648 := tape.bill axis 1008296 43482 (P m2647.1) 360 117879 0x17f7ddf76f76f7bef7ef7defb5eefbdf7df7edefddeda77dfbdefefdf6bdefbbddbbbdbdfbefdfdddf7bef7bddbbeefdef7abeaf6f5a5eb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2648 : {n : Nat // e2648 = n} := by
  have h : e2648 = e2648 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2649 := tape.bill axis 1008296 117879 (P m2648.1) 342 72981 0x7b5afd555ab4eb6d5bdabbbbedd5ddf6edddddedbaebacd5bb5ddedb7bbeedef7b6f76edbeeeb3ef7dddbeddaeddef7bbdf76fdbbdddeef7efa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2649 : {n : Nat // e2649 = n} := by
  have h : e2649 = e2649 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2650 := tape.bill axis 1008296 72981 (P m2649.1) 360 65779 0xbdbdefbeddfbbbdf7ef6f7bedddbbbbf7ddedf7efbd6f7df76df797bddbbdeeed67dfdefbeef6ef7df6ddddefdeefdbddeefdfb7ddeedefbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2650 : {n : Nat // e2650 = n} := by
  have h : e2650 = e2650 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2651 := tape.bill axis 1008296 65779 (P m2650.1) 360 36463 0x1f7dedefddddefbfdef7beedadf7befef7df2efb777befdfdfddafefddf6ddefbf7fbfbfbefbefbf77df46eb7f7cfbefdedf7ef7cefdd76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2651 : {n : Nat // e2651 = n} := by
  have h : e2651 = e2651 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2652 := tape.bill axis 1008296 36463 (P m2651.1) 74 713881 0xf777deeb5db5f5535d56f555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2652 : {n : Nat // e2652 = n} := by
  have h : e2652 = e2652 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f456 := Tape.Logged.note
  (Tape.paid_next m2643.2 (by decide +kernel)
  (Tape.paid_next m2644.2 (by decide +kernel)
  (Tape.paid_next m2645.2 (by decide +kernel)
  (Tape.paid_next m2646.2 (by decide +kernel)
  (Tape.paid_next m2647.2 (by decide +kernel)
  (Tape.paid_next m2648.2 (by decide +kernel)
  (Tape.paid_next m2649.2 (by decide +kernel)
  (Tape.paid_next m2650.2 (by decide +kernel)
  (Tape.paid_next m2651.2 (by decide +kernel)
  (Tape.paid_stop m2652.2 (by decide +kernel)))))))))))

def e2653 := tape.bill axis 1008296 713881 (sectionQ pool 7452 21) 343 73911 0x6d5ab75db6b5dddb6eb6deb5bbaf576dab6eeeeebdb777def6fbdeef5bddd7b7777bbd7bdd9df4e77dbbbdf7777f77beef72fb9bf7bbdf5ef77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2653 : {n : Nat // e2653 = n} := by
  have h : e2653 = e2653 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2654 := tape.bill axis 1008296 73911 (P m2653.1) 360 151902 0x17bdbbdddef75ef7defbf775efbbb9f7defbbefdef6ef7defb7bdfbdeddcf77dad7dfbef7bededbdf7bdeef7dfbf7bf6edddfbfbdededb9efb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2654 : {n : Nat // e2654 = n} := by
  have h : e2654 = e2654 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2655 := tape.bill axis 1008296 151902 (P m2654.1) 360 4818 0xefbbef67b7df7efdf3dfbbbeebdf7ddfbef7df7efb777def7bedefbdf6e9eefdfbeebf7efbbefbf6f4add7bf7ef7efdf7bbfbbf77bb37af false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2655 : {n : Nat // e2655 = n} := by
  have h : e2655 = e2655 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2656 := tape.bill axis 1008296 4818 (P m2655.1) 344 82512 0x5de6abdbdaadbad5b6ddd6d6d6eeedaddeddddb6ef7769bddbb5ddebbb77bbdbedb3ddadaf6dbf6f7dddf6fdbbb777bdbdefb7b7dddef77afbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2656 : {n : Nat // e2656 = n} := by
  have h : e2656 = e2656 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2657 := tape.bill axis 1008296 82512 (P m2656.1) 360 406658 0xbab777b7bd76f7beeb7bef77bbedf7bef6bbdb7bf7bb7dfb7bb5f7df777dee7bedb7dfbdeedf77df77b7defbbbddddf7dddf6efbbdf7b7dd77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2657 : {n : Nat // e2657 = n} := by
  have h : e2657 = e2657 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2658 := tape.bill axis 1008296 406658 (P m2657.1) 360 400047 0x6fbeefb7daf7dfbfbdeefb6b7bb7dfef36fbdcef6cfbf7bef5eedefdd6fbefbdfbee7b9bd6edddfbdf7dfbeefbbbbefbbbbbf777efefdfbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2658 : {n : Nat // e2658 = n} := by
  have h : e2658 = e2658 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2659 := tape.bill axis 1008296 400047 (P m2658.1) 346 89740 0x6f9dfbbdeeedeeedebb7f67eb5b6b5b5b6d6d5b76aebddedded6f7dddbbd777af7baf77beddb6ee76dedbdb7dbddd5bded7d7dbededeeef7a77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2659 : {n : Nat // e2659 = n} := by
  have h : e2659 = e2659 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2660 := tape.bill axis 1008296 89740 (P m2659.1) 360 59505 0x177bdefef7bddef6f75777bbdedcfddbdf7d7df575efdeddf7bbbbbef77bef76eefddedddef6fbbbdafbeefbf7bb7bbdd77ddf75efddf7bbdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2660 : {n : Nat // e2660 = n} := by
  have h : e2660 = e2660 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2661 := tape.bill axis 1008296 59505 (P m2660.1) 360 45010 0x3dfbef7db76f7df7eefbbaf6fddfbf7f7bbdb9beefbf7ed9edeeeef7defefddef7bddaf77bf77efbdefbeef7377befbddfefb77f7bef3b6ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2661 : {n : Nat // e2661 = n} := by
  have h : e2661 = e2661 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2662 := tape.bill axis 1008296 45010 (P m2661.1) 124 734776 0xfbfbbf77dfddf75efdedbeb7daeddf5bf7ad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2662 : {n : Nat // e2662 = n} := by
  have h : e2662 = e2662 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f457 := Tape.Logged.note
  (Tape.paid_next m2653.2 (by decide +kernel)
  (Tape.paid_next m2654.2 (by decide +kernel)
  (Tape.paid_next m2655.2 (by decide +kernel)
  (Tape.paid_next m2656.2 (by decide +kernel)
  (Tape.paid_next m2657.2 (by decide +kernel)
  (Tape.paid_next m2658.2 (by decide +kernel)
  (Tape.paid_next m2659.2 (by decide +kernel)
  (Tape.paid_next m2660.2 (by decide +kernel)
  (Tape.paid_next m2661.2 (by decide +kernel)
  (Tape.paid_stop m2662.2 (by decide +kernel)))))))))))

def e2663 := tape.bill axis 1008296 734776 (sectionQ pool 7473 21) 345 81189 0xb5addb756db6deebd2f7ba776ddb6eb6db3af5ebbbbddbbbb76eeef7beef6f7af73dbd7bdbb7bdf7b7bbdbeef777f7bdf5eb73bbef77eeaefdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2663 : {n : Nat // e2663 = n} := by
  have h : e2663 = e2663 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2664 := tape.bill axis 1008296 81189 (P m2663.1) 360 585884 0xbdf5ed7deef777bb77eedddeef5df7bb77dfbf6f7deeddef7dcdef7eeef77bdefb6ef7ef7bbdef7beeef77bbfbf6f735afdefbdeef77773efb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2664 : {n : Nat // e2664 = n} := by
  have h : e2664 = e2664 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2665 := tape.bill axis 1008296 585884 (P m2664.1) 360 38549 0x5f7bdebefef3ef79ed776f7bbef75f777b7777ddf7def77bbbedb5ef7f77f777bbbaf7b7bdefbef7ef6f777def6dddfdf7efdfdf7ef5efbf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2665 : {n : Nat // e2665 = n} := by
  have h : e2665 = e2665 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2666 := tape.bill axis 1008296 38549 (P m2665.1) 342 87602 0x5dbebfd76fafafad6abb6d575badbb74af5bbb5d7ded777beddd76adddddedb76eef7bdaeefdbb3ebbbbdddddebadb6fdbddef77bbeeeedef6f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2666 : {n : Nat // e2666 = n} := by
  have h : e2666 = e2666 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2667 := tape.bill axis 1008296 87602 (P m2666.1) 360 435566 0x5b7ddbdddded7bbdddeeefddef7ddb6dbdeddfbbd7bddb6f77b777afb6bbfbef6ddfbddbb7bf7b77bdb7dfbf7beeedfbefb7dfbbbddf7f7befb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2667 : {n : Nat // e2667 = n} := by
  have h : e2667 = e2667 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2668 := tape.bill axis 1008296 435566 (P m2667.1) 360 46941 0xf6defbefeebdddeeef7df7efdef7df76f7df7dfdddfbbdedbbddfbef7bdcbef7bbbdb7bd7df7ddef77bbddbefdfbcefbfbdddef77bdebbbc false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2668 : {n : Nat // e2668 = n} := by
  have h : e2668 = e2668 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2669 := tape.bill axis 1008296 46941 (P m2668.1) 339 436807 0xfdf7befdf7bde7777ab6d2db6d55bb776dddb6f6d5dddbbdddb6b7b7ddef6f7b6d6b6b6f7baddeeef7bdef6faef476f77bbbef76ddeef76f76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2669 : {n : Nat // e2669 = n} := by
  have h : e2669 = e2669 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2670 := tape.bill axis 1008296 436807 (P m2669.1) 360 56092 0xddbbef777777ef6fbbbbafaf7deeef73bdfbaedf7dabdcfbb7bafbbafbf776ef7ddd5ef77beeef7bef7edb77df7efbb773f75f6f5defdfbdef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2670 : {n : Nat // e2670 = n} := by
  have h : e2670 = e2670 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2671 := tape.bill axis 1008296 56092 (P m2670.1) 360 992717 0xbdeef7ef7bdf676efbbcfddef76bbf77dfbbdddeeeef7bdefdddbbddeeef7befefbdfbefbefbbbbefbf7df7df7ddeecefbdddef7befdeefb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2671 : {n : Nat // e2671 = n} := by
  have h : e2671 = e2671 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2672 := tape.bill axis 1008296 992717 (P m2671.1) 141 764618 0x37de7bf7df7db5efbbdfbdfddfef7e7bf77faff6fd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2672 : {n : Nat // e2672 = n} := by
  have h : e2672 = e2672 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f458 := Tape.Logged.note
  (Tape.paid_next m2663.2 (by decide +kernel)
  (Tape.paid_next m2664.2 (by decide +kernel)
  (Tape.paid_next m2665.2 (by decide +kernel)
  (Tape.paid_next m2666.2 (by decide +kernel)
  (Tape.paid_next m2667.2 (by decide +kernel)
  (Tape.paid_next m2668.2 (by decide +kernel)
  (Tape.paid_next m2669.2 (by decide +kernel)
  (Tape.paid_next m2670.2 (by decide +kernel)
  (Tape.paid_next m2671.2 (by decide +kernel)
  (Tape.paid_stop m2672.2 (by decide +kernel)))))))))))

def e2673 := tape.bill axis 1008296 764618 (sectionQ pool 7494 21) 337 314212 0xd55757556b5776f6eef776f7769deeedd6bbdb37b76af6ddb6ddb6f7b777dbbaf6eedf6deefbbeefb6db9ddddaf77b5eeefbbdf6f7db7b97bdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2673 : {n : Nat // e2673 = n} := by
  have h : e2673 = e2673 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2674 := tape.bill axis 1008296 314212 (P m2673.1) 360 744453 0x1dfb6efb6f7bd7ddf5b7bbbddef5eef7ddefbdf75efedeedeeefbd7bf7bb7ddefbef5ef6ef6fdbef6bee7eddef4efdefbef7776fbf77deeaddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2674 : {n : Nat // e2674 = n} := by
  have h : e2674 = e2674 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2675 := tape.bill axis 1008296 744453 (P m2674.1) 360 21698 0x377bf7d9ef7ddb77bdfddefdbbddef7bf77dbdeefbef5df7def7ef7bedb7baef77ef7dfdefbfbf77bbdddefbf7ef77ddbdfbdf7df77adefef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2675 : {n : Nat // e2675 = n} := by
  have h : e2675 = e2675 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2676 := tape.bill axis 1008296 21698 (P m2675.1) 339 93872 0xbf7efbef7b6b555aedb76b5baeeaddb757775baaeadef6fbb5b775ecf6eddb6df7deaebbddef5bebdddcdaef7ddbdf5afbbdbef6ef77bdf7b7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2676 : {n : Nat // e2676 = n} := by
  have h : e2676 = e2676 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2677 := tape.bill axis 1008296 93872 (P m2676.1) 358 56862 0xbbbbbbdd7bb7df76fbbedf76def6ddef65afddbb7dfbdebefbbdddef7bbbb3addb7bb9e7b77bdf7bdacfdfbf7bd2f7df7ded76defbbdf77bafb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2677 : {n : Nat // e2677 = n} := by
  have h : e2677 = e2677 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2678 := tape.bill axis 1008296 56862 (P m2677.1) 360 383842 0x2f7bdeeeebbddf7b3ef76ef7deefdefbef7776eef7bfbdbbeef6bdefbdefdf7bf7bedeedef77def7efdbbf7b9def5bddddefbb7edef77bdedab false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2678 : {n : Nat // e2678 = n} := by
  have h : e2678 = e2678 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2679 := tape.bill axis 1008296 383842 (P m2678.1) 343 476558 0xdef7dafeadf57d57aafb556b6addb77bb6adb6edd5767bbddbbeed77b6eb5b77adefbdddddbb4daedddeb7bbbdedfb6f7bb7ddd77ef7b776edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2679 : {n : Nat // e2679 = n} := by
  have h : e2679 = e2679 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2680 := tape.bill axis 1008296 476558 (P m2679.1) 358 181008 0xdecdf777dbdddeee76eef6deeddeeddf75def773bdebbb76f7ef6ef7ddf75efbbaef7dfb1dddf7def76f7bef7aaf77eddeef7def7b7a7bdf7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2680 : {n : Nat // e2680 = n} := by
  have h : e2680 = e2680 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2681 := tape.bill axis 1008296 181008 (P m2680.1) 360 364489 0x76d6fbf7eef6ef6ef7bf77bbbaefbdf7ddf77bb5def7bf6f7dddeefbdf77dfddefdefb7b779f7befdf7beef7ef75777df7efdf7bdee77bddbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2681 : {n : Nat // e2681 = n} := by
  have h : e2681 = e2681 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2682 := tape.bill axis 1008296 364489 (P m2681.1) 105 788911 0x1defbefbefdf76bdfbdefdbdef79f7fbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2682 : {n : Nat // e2682 = n} := by
  have h : e2682 = e2682 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f459 := Tape.Logged.note
  (Tape.paid_next m2673.2 (by decide +kernel)
  (Tape.paid_next m2674.2 (by decide +kernel)
  (Tape.paid_next m2675.2 (by decide +kernel)
  (Tape.paid_next m2676.2 (by decide +kernel)
  (Tape.paid_next m2677.2 (by decide +kernel)
  (Tape.paid_next m2678.2 (by decide +kernel)
  (Tape.paid_next m2679.2 (by decide +kernel)
  (Tape.paid_next m2680.2 (by decide +kernel)
  (Tape.paid_next m2681.2 (by decide +kernel)
  (Tape.paid_stop m2682.2 (by decide +kernel)))))))))))

def e2683 := tape.bill axis 1008296 788911 (sectionQ pool 7515 21) 333 91595 0x55ad6db6edabb6bb6dd6db54f6eaeeef76dd6baf76ddef6edb69efbdeb77bbddeed7b76df76dbbddb6d6dfb7b77b7bddeefbbbbb77b6dbbbdd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2683 : {n : Nat // e2683 = n} := by
  have h : e2683 = e2683 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2684 := tape.bill axis 1008296 91595 (P m2683.1) 359 203803 0xbbb7bbbbdceef7db7bdddbbddd7befbbb5f6fbbdfbefb6fbdf7ba7befb7baef7ddbaf7df7b6ddf75f67776efdeebddbafbefdfb6f66ef7ef7dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2684 : {n : Nat // e2684 = n} := by
  have h : e2684 = e2684 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2685 := tape.bill axis 1008296 203803 (P m2684.1) 360 263369 0xf7deadeefbefdbeef69daefbdf776c76eef6dfdefdef7ddbb6dafdef7efb77ddf6ef5ef7defdf7ef7dd776f7b6f7bcf7dfbcf8f79df7ddefd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2685 : {n : Nat // e2685 = n} := by
  have h : e2685 = e2685 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2686 := tape.bill axis 1008296 263369 (P m2685.1) 335 986214 0xdb75ed4f6edffabfaab6b69aaddad6b76bb6d2db55776d56faf76eebdaeed9eeddb5ef7bd6df777b577d6f4f5ddbeeeddbeeeef7af7bbafb777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2686 : {n : Nat // e2686 = n} := by
  have h : e2686 = e2686 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2687 := tape.bill axis 1008296 986214 (P m2686.1) 359 62581 0xdf7ddedded5df6bbdddfddbb7b7df777bbdb3bdf6efdeedefdf75fbdddded7bddbbefb9edbefbb76fbf7ddedd9fbdedddbb5df76f777def7df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2687 : {n : Nat // e2687 = n} := by
  have h : e2687 = e2687 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2688 := tape.bill axis 1008296 62581 (P m2687.1) 360 47416 0x17baf77df7debddddf7dfbf7bdef7add7befdbbbbed77bdf7ee7bbbdbb7befbb7bddefbeeed67bdfbefbeeeeeef6d5d7bf7efbfbefb9ebef7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2688 : {n : Nat // e2688 = n} := by
  have h : e2688 = e2688 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2689 := tape.bill axis 1008296 47416 (P m2688.1) 335 758431 0xbbaeef7ef7df7bf77bd57fdfdadeabaafdf56d6aedadab76ab5b77a6db76a6dbdadd6adbb76ddaddeedddef7df76a766b76ef6fbb6bbeddbdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2689 : {n : Nat // e2689 = n} := by
  have h : e2689 = e2689 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2690 := tape.bill axis 1008296 758431 (P m2689.1) 351 284177 0xdedeef6b5f6daf777ddbddefbbb9b7bd7bb573eeef7db7edddf6eddef75f7ef75ef7777bd7bb6f7b9edbef7bbdbdefb3bdbbdeedb77bdbef6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2690 : {n : Nat // e2690 = n} := by
  have h : e2690 = e2690 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2691 := tape.bill axis 1008296 284177 (P m2690.1) 360 485956 0x7bdf676eeef7f7df7bddbdefdf7bef7bb7bbefef77b776f775fbfb7beddb777bdefdafbbbeeb7bdddfbefbdaf7bbb7ddefbdf7dbdf7b6ddabb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2691 : {n : Nat // e2691 = n} := by
  have h : e2691 = e2691 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2692 := tape.bill axis 1008296 485956 (P m2691.1) 152 816404 0x6f7bf7dfbdf67bef777bdbbbef7efbbefbdeddbedd6bf5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2692 : {n : Nat // e2692 = n} := by
  have h : e2692 = e2692 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f460 := Tape.Logged.note
  (Tape.paid_next m2683.2 (by decide +kernel)
  (Tape.paid_next m2684.2 (by decide +kernel)
  (Tape.paid_next m2685.2 (by decide +kernel)
  (Tape.paid_next m2686.2 (by decide +kernel)
  (Tape.paid_next m2687.2 (by decide +kernel)
  (Tape.paid_next m2688.2 (by decide +kernel)
  (Tape.paid_next m2689.2 (by decide +kernel)
  (Tape.paid_next m2690.2 (by decide +kernel)
  (Tape.paid_next m2691.2 (by decide +kernel)
  (Tape.paid_stop m2692.2 (by decide +kernel)))))))))))

def e2693 := tape.bill axis 1008296 816404 (sectionQ pool 7536 21) 328 907452 0xaaaadadb6bb5b4eb56db6db76edaeb74faeb6f6ef56ddef6fbbbddb6deeebdebbb565ddbdbb6ddbadbedeeddbdbb5eeeef77db7dafbb7bbbbed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2693 : {n : Nat // e2693 = n} := by
  have h : e2693 = e2693 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2694 := tape.bill axis 1008296 907452 (P m2693.1) 358 61620 0xded577dbbeec77bdf6df7bbbbef776fbdd6bdfb7b6f7bbbbddf75eeeed7def75df7bdf7bdbefefbbbedbbbddf776b7deff77b76ddeefddedddb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2694 : {n : Nat // e2694 = n} := by
  have h : e2694 = e2694 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2695 := tape.bill axis 1008296 61620 (P m2694.1) 360 5675 0x2fbbdfbdd7beeaef7bdfbbdeeeedef7defdf7bef7ddd7bef77bd7bef6f6def5deeebefdf7befbbbbb6beef7bdef7bbf7ddddded77bbefbfb75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2695 : {n : Nat // e2695 = n} := by
  have h : e2695 = e2695 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2696 := tape.bill axis 1008296 5675 (P m2695.1) 335 106905 0xb76fafaeaadb5adada9addab6dedeb57badd56aeeddddb76adad9deb76f7bef77b7adf6f6edbf5bb6bb7777d7b7dbdef7bbb7dbbddddbdbdbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2696 : {n : Nat // e2696 = n} := by
  have h : e2696 = e2696 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2697 := tape.bill axis 1008296 106905 (P m2696.1) 355 440104 0xbbbeddd76f77775d5ee6df6ebdf6f67dddbdec97def76f7dbb77bbba7bdf7bedef3f76ebdfbddeebdef77bf577bf7dbbbbbbdef76edbdf7eeda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2697 : {n : Nat // e2697 = n} := by
  have h : e2697 = e2697 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2698 := tape.bill axis 1008296 440104 (P m2697.1) 360 544733 0xdeb7df775ef7b6eefbdf3bdedbb7bdfbefbef7df7bd5dfbddfbdd7def6d3bf77dfbfbedddd9badef7bdef7dbf7f7bb76ebbbdf7defbeedefbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2698 : {n : Nat // e2698 = n} := by
  have h : e2698 = e2698 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2699 := tape.bill axis 1008296 544733 (P m2698.1) 338 124977 0x9db76f7bddf5bddbaeaaf6fddeaad6aebaeb5b56db6bbaab6bb75dbdddebb5bddbb777baeddf777bbabdbed6fbbb6b77ddd776eef5dbdbaefbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2699 : {n : Nat // e2699 = n} := by
  have h : e2699 = e2699 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2700 := tape.bill axis 1008296 124977 (P m2699.1) 349 70608 0x5ddf6edefb7bafb6eebef77bb7bb7bed9edd7b75db5f7edbbdbb7deeeddfbb5ddef6bbf7776ef6f75cfbdef76f7deef777bdedfbdd7befbbded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2700 : {n : Nat // e2700 = n} := by
  have h : e2700 = e2700 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2701 := tape.bill axis 1008296 70608 (P m2700.1) 360 997986 0x2eef7edeed77df7bbf77bb7df7defbefbabbbecb7defbef6ebbbdefefb7b775adefbefdf6ef7776bdeefbef75bdf7dded6f7df7defdf77bdbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2701 : {n : Nat // e2701 = n} := by
  have h : e2701 = e2701 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2702 := tape.bill axis 1008296 997986 (P m2701.1) 137 838450 0x6eeeefdefbef7df7b9df7bef77aabd6febed75befd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2702 : {n : Nat // e2702 = n} := by
  have h : e2702 = e2702 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f461 := Tape.Logged.note
  (Tape.paid_next m2693.2 (by decide +kernel)
  (Tape.paid_next m2694.2 (by decide +kernel)
  (Tape.paid_next m2695.2 (by decide +kernel)
  (Tape.paid_next m2696.2 (by decide +kernel)
  (Tape.paid_next m2697.2 (by decide +kernel)
  (Tape.paid_next m2698.2 (by decide +kernel)
  (Tape.paid_next m2699.2 (by decide +kernel)
  (Tape.paid_next m2700.2 (by decide +kernel)
  (Tape.paid_next m2701.2 (by decide +kernel)
  (Tape.paid_stop m2702.2 (by decide +kernel)))))))))))

def e2703 := tape.bill axis 1008296 838450 (sectionQ pool 7557 21) 333 108621 0x56ab6d6aaa6edb56eeedd6aef6edb7b776debaeded7bb6bbddf77bdbb6efbbdbbb4eeef69ebeddddbbdddef75dbdbbddeddeded9f77beedf76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2703 : {n : Nat // e2703 = n} := by
  have h : e2703 = e2703 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2704 := tape.bill axis 1008296 108621 (P m2703.1) 355 176323 0xbb7dddef76eeebdddbbbaefbef6f7ddddeeeeef7dbaf3dedddef776f73f776b6fbeeeddef77bdebddf7beeebdefdef6edbefbeef7bddbefbddc false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2704 : {n : Nat // e2704 = n} := by
  have h : e2704 = e2704 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2705 := tape.bill axis 1008296 176323 (P m2704.1) 360 138036 0xdf6db7bef7bbefb6ef77bdf7dddbdef5bbefbf7bdf6f7baef73defddfbdf6eebbdf7df7ef76f7ddeeedbef7bdefbf7df7f7defbdddb5efbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2705 : {n : Nat // e2705 = n} := by
  have h : e2705 = e2705 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2706 := tape.bill axis 1008296 138036 (P m2705.1) 338 293085 0xeef7aeefbbddfbbadafd7edebebf5b6aad5adb6ba6d5edb5ddebb75ddebaf57776eddbbb77aba7b6bbdf73b6ddddb6dddd6ebedddbdbb76f2ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2706 : {n : Nat // e2706 = n} := by
  have h : e2706 = e2706 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2707 := tape.bill axis 1008296 293085 (P m2706.1) 353 75763 0x76fb77b7dbbb76beddb3dbbbbbbbdbded779edefbbbdeeddfb9eeeeeddf766efbbaf7eefb6fbbbbbbbefb777bf7ddd7bbef7777bef77bb77777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2707 : {n : Nat // e2707 = n} := by
  have h : e2707 = e2707 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2708 := tape.bill axis 1008296 75763 (P m2707.1) 358 182562 0xbdf5def7bbbdb777bdefdddbdf7df7bbbbb77bbde6fb7bb7befbdf3eef6fbd6f7dee7ef7bdddadddeefef77b7babb777bdef7def7bdbddb7bdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2708 : {n : Nat // e2708 = n} := by
  have h : e2708 = e2708 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2709 := tape.bill axis 1008296 182562 (P m2708.1) 335 150143 0x6ef7bddddcfbeeeeef7defbefbefbef7bef777ddfbb5aadab6ad6aadb75aad676dad5552b76d7addf76f6db7bbbbb77beedb7bbb77bdb6ed77b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2709 : {n : Nat // e2709 = n} := by
  have h : e2709 = e2709 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2710 := tape.bill axis 1008296 150143 (P m2709.1) 351 974902 0xb5f7bbdbbbb6bdeeddbb7777b6e8ecdf75ddedefbbbdebddddefb7bd5bbeeddf3bb77beef75d36bdbdbbbeed7bbbbb77ddddbbefbcd777deef6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2710 : {n : Nat // e2710 = n} := by
  have h : e2710 = e2710 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2711 := tape.bill axis 1008296 974902 (P m2710.1) 360 58389 0xdbbefbdddb3df7beef7777df7bb6f5f7bdf6fb7addc7beef6daef7ef5d76eeebdf7df7ddf777bb77dfbdbdfbdf76ed6f77bde7bdeeefbbd5def false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2711 : {n : Nat // e2711 = n} := by
  have h : e2711 = e2711 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2712 := tape.bill axis 1008296 58389 (P m2711.1) 215 858249 0x5f7f7dbbeefbbb5bbccfbefbefbbeef7dddaf673bbddefddef7df5b5babd5daf6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2712 : {n : Nat // e2712 = n} := by
  have h : e2712 = e2712 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f462 := Tape.Logged.note
  (Tape.paid_next m2703.2 (by decide +kernel)
  (Tape.paid_next m2704.2 (by decide +kernel)
  (Tape.paid_next m2705.2 (by decide +kernel)
  (Tape.paid_next m2706.2 (by decide +kernel)
  (Tape.paid_next m2707.2 (by decide +kernel)
  (Tape.paid_next m2708.2 (by decide +kernel)
  (Tape.paid_next m2709.2 (by decide +kernel)
  (Tape.paid_next m2710.2 (by decide +kernel)
  (Tape.paid_next m2711.2 (by decide +kernel)
  (Tape.paid_stop m2712.2 (by decide +kernel)))))))))))

def e2713 := tape.bill axis 1008296 858249 (sectionQ pool 7578 21) 331 702786 0xaadad55aaeab5bb6ceb6b575d76addd9af6dbbdd6eedbbbbbddedbbb6eef76f6d77aef6d6aeddbb7b7af6e9f777b7dddededbbbdbb9f6fbd1ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2713 : {n : Nat // e2713 = n} := by
  have h : e2713 = e2713 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2714 := tape.bill axis 1008296 702786 (P m2713.1) 350 71361 0xdf5dedd9db36ddeddf6ebdf6dddef5dfbbaeeef6eeefbdbdf7dbaf7deedbdef76f6eef77bd77beef66def7bbeed776f7bef76bbbefb7dbb5df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2714 : {n : Nat // e2714 = n} := by
  have h : e2714 = e2714 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2715 := tape.bill axis 1008296 71361 (P m2714.1) 360 148338 0xbdefbb7b77bf7bdbeddbbbbdf77bddeeed7befddef7776ddbbdf7df7f73bbbdf7dd6cfbefbdf76ef7bdded77beefdfdfbeeefdbdeeedbbb3efd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2715 : {n : Nat // e2715 = n} := by
  have h : e2715 = e2715 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2716 := tape.bill axis 1008296 148338 (P m2715.1) 323 128028 0xf7dfbeab55baaddb6eaaad555aeb6db56ead6edddbb76d6b5bbbb37adedbbb6bb7bbbbb5db7bb576def5ef5e6ef76ad6bb76dbeeedbabeddaed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2716 : {n : Nat // e2716 = n} := by
  have h : e2716 = e2716 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2717 := tape.bill axis 1008296 128028 (P m2716.1) 354 216395 0xbf76fbb7db7df5ddbbeebddddefb77edddef7aebed7bbdd6bdeebbeecd7df7bd77dfb5dbbdebbbbb5efbddb77ddddaef79bddd7bdfbbeefb7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2717 : {n : Nat // e2717 = n} := by
  have h : e2717 = e2717 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2718 := tape.bill axis 1008296 216395 (P m2717.1) 360 58021 0xefddeef5bbdf76ef75befbdf7baee9bdefbf7bbbdd5bd9ef7efbbddbbb77773f7dbbddddaf7bf7bbf7ddef75dddddf7bdef7decfdf7bddb5eef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2718 : {n : Nat // e2718 = n} := by
  have h : e2718 = e2718 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2719 := tape.bill axis 1008296 58021 (P m2718.1) 333 164177 0x5cfbdf7bdefbb7bb776deef7bdf79f7f6df6ded7adf57556b5b5556babb6adb6f776daeedbdbbb6bbd75b6eeddda96b56eaef6d777adeddedda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2719 : {n : Nat // e2719 = n} := by
  have h : e2719 = e2719 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2720 := tape.bill axis 1008296 164177 (P m2719.1) 346 87411 0xbbb737ad4ddbebb77775edeedcedddeeef76f7bbbeebb6f6eddbaf7bbdf755efb5df776ef776f7ddaf77bbbdefbdd6fdf7bd9bdf7776ef7dbee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2720 : {n : Nat // e2720 = n} := by
  have h : e2720 = e2720 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2721 := tape.bill axis 1008296 87411 (P m2720.1) 360 63343 0xbbdfdef7b6f7bef77b373efb5ef75ddefb7b5eb7baf75bbbb5dfb9ef76deebbdef7df7bf77bacf7ddf7dbef7b4bbefbdf7deeeef7badef7bdf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2721 : {n : Nat // e2721 = n} := by
  have h : e2721 = e2721 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2722 := tape.bill axis 1008296 63343 (P m2721.1) 223 881877 0x2defb6f6dbdf7dddfbf7bbdf7ddddaf7bf777bfbedef7dbdbba6deebdbf6fed5eeaf755 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2722 : {n : Nat // e2722 = n} := by
  have h : e2722 = e2722 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f463 := Tape.Logged.note
  (Tape.paid_next m2713.2 (by decide +kernel)
  (Tape.paid_next m2714.2 (by decide +kernel)
  (Tape.paid_next m2715.2 (by decide +kernel)
  (Tape.paid_next m2716.2 (by decide +kernel)
  (Tape.paid_next m2717.2 (by decide +kernel)
  (Tape.paid_next m2718.2 (by decide +kernel)
  (Tape.paid_next m2719.2 (by decide +kernel)
  (Tape.paid_next m2720.2 (by decide +kernel)
  (Tape.paid_next m2721.2 (by decide +kernel)
  (Tape.paid_stop m2722.2 (by decide +kernel)))))))))))

def e2723 := tape.bill axis 1008296 881877 (sectionQ pool 7599 21) 324 122588 0x5556d5adb5adaedb56edbbb6b5b6eeeedadd7b755d5db6d6b5555bdddbbbad6ddedddbaef77b7b76fabddadb6f776b7b76ddeddb7bb75ddefbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2723 : {n : Nat // e2723 = n} := by
  have h : e2723 = e2723 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2724 := tape.bill axis 1008296 122588 (P m2723.1) 352 120292 0xbdaf6edfbb6cf7bdedebbbb77bdebbdeeb5eedbdddedbbf7b77bbeedebdf7dd76eef7deecddfbedab7773ef7bbbbdefbbedd7beefb7bdddbdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2724 : {n : Nat // e2724 = n} := by
  have h : e2724 = e2724 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2725 := tape.bill axis 1008296 120292 (P m2724.1) 360 134181 0x1ededbb77bdf7bdfbddb779f7bf7beef6d7bbeefdefbeeef6ef7ddeefdbdef76d7bdfbef7f7dbefeef7b76ef7bdf7dfbdef76eeb76def7defbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2725 : {n : Nat // e2725 = n} := by
  have h : e2725 = e2725 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2726 := tape.bill axis 1008296 134181 (P m2725.1) 326 146502 0x7efbddfbefbdf6dadf7edaf7b7aaad6b5b5aad556dba6d6f575b5dbadb777abdeed557775b6ddb6b6ded5debdb76b77b776f5af7b6cdd76f77b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2726 : {n : Nat // e2726 = n} := by
  have h : e2726 = e2726 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2727 := tape.bill axis 1008296 146502 (P m2726.1) 347 85278 0x5dd76ef6eebeedad76df7b7bdbddeef775ddd76ebdeeddf7aaf776ef77bbbdcf75eeeeebafdbedbdedeebdeeef75df7beeb6f7dedbbaf7dfb77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2727 : {n : Nat // e2727 = n} := by
  have h : e2727 = e2727 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2728 := tape.bill axis 1008296 85278 (P m2727.1) 355 228390 0xb777bbeddef5eef7f6deeb7777376ed77defbdeef6ebdf7def6f7dbdaf7bdfbf7dbddb3ab3deefbdef6b7ddadef7bdefdbbefbefb75bddd7dfb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2728 : {n : Nat // e2728 = n} := by
  have h : e2728 = e2728 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2729 := tape.bill axis 1008296 228390 (P m2728.1) 329 174401 0xf7dbdf7b77bbaddfb77defde7def7ddef6f7d56fd6df55dcad6ad5aadd55ab56ddd5aad7b56edba75bdbbb4edbb6b6edbad777bbaddaddbbdbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2729 : {n : Nat // e2729 = n} := by
  have h : e2729 = e2729 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2730 := tape.bill axis 1008296 174401 (P m2729.1) 350 257315 0xb7adef777dbbbdddbdedb7bbbdb1de9776eeefbd7bd76df75eed76f775def5eeebbdef6f77abbdbdbbf6cbbdf76def7bbbbdf7bbbdb7eef677b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2730 : {n : Nat // e2730 = n} := by
  have h : e2730 = e2730 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2731 := tape.bill axis 1008296 257315 (P m2730.1) 357 68269 0xdf7ddb7bdedef5def5bded7bddbeeeedddf7b79d9b7eefb76eeb7bdefbbb36b3ef7dbbdddaf7deefdefdf6bbd5df7ef7ddf7b9ef6ddf7bf77dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2731 : {n : Nat // e2731 = n} := by
  have h : e2731 = e2731 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2732 := tape.bill axis 1008296 68269 (P m2731.1) 261 902816 0xbddeeddbbdeef7ef77bdbbba6eefbefbbefdbeebb76f76f7ddf7f7df7dfbdefdbdddb6fdeafd5f55d5d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2732 : {n : Nat // e2732 = n} := by
  have h : e2732 = e2732 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f464 := Tape.Logged.note
  (Tape.paid_next m2723.2 (by decide +kernel)
  (Tape.paid_next m2724.2 (by decide +kernel)
  (Tape.paid_next m2725.2 (by decide +kernel)
  (Tape.paid_next m2726.2 (by decide +kernel)
  (Tape.paid_next m2727.2 (by decide +kernel)
  (Tape.paid_next m2728.2 (by decide +kernel)
  (Tape.paid_next m2729.2 (by decide +kernel)
  (Tape.paid_next m2730.2 (by decide +kernel)
  (Tape.paid_next m2731.2 (by decide +kernel)
  (Tape.paid_stop m2732.2 (by decide +kernel)))))))))))

def e2733 := tape.bill axis 1008296 902816 (sectionQ pool 7620 21) 322 130286 0x5adad5b5ad6d6edbb6d5b6adb6db6b6af7b6ebb596f6d5bbbb776db77b5db76bbaddbbabaf6edb6daf6efadbbbd76fbbbdbbaf6dddddeddb7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2733 : {n : Nat // e2733 = n} := by
  have h : e2733 = e2733 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2734 := tape.bill axis 1008296 130286 (P m2733.1) 353 164086 0xbb6df76efbaef7bbbf6defb4ddddbbddedeeef76fbdeebdedeedddf7baeefbdddeef777bb7df7b556eebdbdf76efdeeef7bbbdf7ef7bedaf7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2734 : {n : Nat // e2734 = n} := by
  have h : e2734 = e2734 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2735 := tape.bill axis 1008296 164086 (P m2734.1) 360 440401 0x777dd5bbbbfbeeee9adf7defbdef6bbaefbefdf6ef7775bbdef5fb7df7bb6bbdf7ef7ddbcfbbbeeddeef77bef77bddedddbdeefdefbfbdddf7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2735 : {n : Nat // e2735 = n} := by
  have h : e2735 = e2735 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2736 := tape.bill axis 1008296 440401 (P m2735.1) 330 334009 0xf777577bbbddef7bbbbedfb7ebf5ebfeb6b6ab56ab56d5aedb754d5aeedbbb755b6db5d695ddbbab5b57776ddbdaeedef5ed7777777af6edd6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2736 : {n : Nat // e2736 = n} := by
  have h : e2736 = e2736 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2737 := tape.bill axis 1008296 334009 (P m2736.1) 346 93547 0xd7dbbbbaf6ed77bb767bbbbbbdeddf75ddbdeedeedbeddef7b6f776eeedddbbbbddbbbdddb7df7bbbddedadf77b737ddbbd6f79dbb7b9dbddad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2737 : {n : Nat // e2737 = n} := by
  have h : e2737 = e2737 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2738 := tape.bill axis 1008296 93547 (P m2737.1) 357 69108 0x5dedef6bddde776dbddfbecf775ddd7efbbed5ddef7dfb7b7baef7befbb75ddd77bef7efddeef7b6ef773efdbf7bddd5eefbf7bddddf7ddf75b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2738 : {n : Nat // e2738 = n} := by
  have h : e2738 = e2738 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2739 := tape.bill axis 1008296 69108 (P m2738.1) 336 223267 0x5df7defdedef7b76f7af77bf7bbeeb7bdedbddb6ddefbbef9f7f6f6f5f6f6db6f55ab555b5ab5aeeedaad55b69addbdb5bb76edd77adbbb5ad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2739 : {n : Nat // e2739 = n} := by
  have h : e2739 = e2739 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2740 := tape.bill axis 1008296 223267 (P m2739.1) 340 107022 0xb6eef6babd6f6bb2eeef6cdddbbbdb9dadeeeedf5f6f75ef6d35db6d76bdb77b6fdd7bed7dddbdd1bbdb76dbbbded7776bbbb6e7db5eeef759f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2740 : {n : Nat // e2740 = n} := by
  have h : e2740 = e2740 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2741 := tape.bill axis 1008296 107022 (P m2740.1) 355 75833 0xbbb5def56b7beedaf77defbddbef7dceedeeef76eeefdf7df7eeebbefbf77a77af77bddf6edbb5f7cfbdf7375edbbdf6eeee76eeef7bef77776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2741 : {n : Nat // e2741 = n} := by
  have h : e2741 = e2741 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2742 := tape.bill axis 1008296 75833 (P m2741.1) 312 930092 0x177befdfbf6efdddbaef7bbdfbf777b73b55ef77befdfddefbbbbedb6e77efdef6f5f77bdef6eaeddeefdef6b7ab6b56da9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2742 : {n : Nat // e2742 = n} := by
  have h : e2742 = e2742 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f465 := Tape.Logged.note
  (Tape.paid_next m2733.2 (by decide +kernel)
  (Tape.paid_next m2734.2 (by decide +kernel)
  (Tape.paid_next m2735.2 (by decide +kernel)
  (Tape.paid_next m2736.2 (by decide +kernel)
  (Tape.paid_next m2737.2 (by decide +kernel)
  (Tape.paid_next m2738.2 (by decide +kernel)
  (Tape.paid_next m2739.2 (by decide +kernel)
  (Tape.paid_next m2740.2 (by decide +kernel)
  (Tape.paid_next m2741.2 (by decide +kernel)
  (Tape.paid_stop m2742.2 (by decide +kernel)))))))))))

def e2743 := tape.bill axis 1008296 930092 (sectionQ pool 7641 21) 321 140643 0xaadb56b6d6badadb6bb69addb5adeb56ddb6eb5b6dd6eeadb5bbb37dedaddd7775ddd9db9bbb75575dbd76ef776dbbdb776bddb777b77bbaeeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2743 : {n : Nat // e2743 = n} := by
  have h : e2743 = e2743 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2744 := tape.bill axis 1008296 140643 (P m2743.1) 349 242542 0xbbbbddb3aefdeeef7adf6dddbaeef75ef7b5ddf75df777b7bf7bb7bdef76b5f76d77bef76def7ddeeb73df7b75b5ed7bdad7bceeeeddbbef7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2744 : {n : Nat // e2744 = n} := by
  have h : e2744 = e2744 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2745 := tape.bill axis 1008296 242542 (P m2744.1) 354 270772 0xee6edef7bbdeedaf7b9f7aeddd1777bdf76edef76f7dafdf6efb7babb3defdeef6ed76b777beefb77d9dedb6ef7def7ef6ef76f6dbbb9dfbdeb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2745 : {n : Nat // e2745 = n} := by
  have h : e2745 = e2745 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2746 := tape.bill axis 1008296 270772 (P m2745.1) 327 178224 0xdf7bbdfbdf7b6b77bbf7deadb7576ed736b2aaaab6b5b6b5ab75a5ab75575ded54db6baebb6db6f6eb5ab57bb776dbaefbb6ed9d5eeedbbbddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2746 : {n : Nat // e2746 = n} := by
  have h : e2746 = e2746 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2747 := tape.bill axis 1008296 178224 (P m2746.1) 346 366523 0xaed9def6edeb3bdd76ef6f6bbaeedddbdedddb7ddb7ddbbedbbdeddef76edbaf7b7b7bdbb77ded5bdb6ebde76eb9eddd7bddedb7dfbded7777b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2747 : {n : Nat // e2747 = n} := by
  have h : e2747 = e2747 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2748 := tape.bill axis 1008296 366523 (P m2747.1) 352 730845 0xf7ba59dc7def55bdf7bddd5ef7dddbdb7bdcfb6f75bdf77b7bb3aeef3df6dbbdb77777bddf67dd55ef77ef7776bb5dddeebddbbef4fb5deeef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2748 : {n : Nat // e2748 = n} := by
  have h : e2748 = e2748 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2749 := tape.bill axis 1008296 730845 (P m2748.1) 338 250466 0xdefbdeeeddaeeef777efb7efdeefbbb6edbbefbeff7ef7ddf77db7775befbdf7efd55ad5aad6dad4b6dabb6b6ddbabbbb777ab5aed57757776d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2749 : {n : Nat // e2749 = n} := by
  have h : e2749 = e2749 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2750 := tape.bill axis 1008296 250466 (P m2749.1) 336 567967 0xad5ddbbb6d59adee9addbb7b6ecedebaeddbd777bb7d7bbbed5eddddf6eedb36edbeebbb7bedbdb59daf6d77db7bdddbbcdebdedaf7bb5befdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2750 : {n : Nat // e2750 = n} := by
  have h : e2750 = e2750 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2751 := tape.bill axis 1008296 567967 (P m2750.1) 353 82179 0xdbbbdefaf77bd95df777b777eef776f7bb7b6ef7b7bdaf7bdd6dddb7befdeeeeddef7dbddf75def7eedeedb77defbf77ddeeedddd77bddef6d7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2751 : {n : Nat // e2751 = n} := by
  have h : e2751 = e2751 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2752 := tape.bill axis 1008296 82179 (P m2751.1) 331 950904 0x17bbef7bbb7bdbb6ef7bdef7bbb76af777bdfdeeefddb37af7bbdfbdf7dbbeebddded77bed7bef7f7bbefbeef7b56d7b7b75ddbdbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2752 : {n : Nat // e2752 = n} := by
  have h : e2752 = e2752 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f466 := Tape.Logged.note
  (Tape.paid_next m2743.2 (by decide +kernel)
  (Tape.paid_next m2744.2 (by decide +kernel)
  (Tape.paid_next m2745.2 (by decide +kernel)
  (Tape.paid_next m2746.2 (by decide +kernel)
  (Tape.paid_next m2747.2 (by decide +kernel)
  (Tape.paid_next m2748.2 (by decide +kernel)
  (Tape.paid_next m2749.2 (by decide +kernel)
  (Tape.paid_next m2750.2 (by decide +kernel)
  (Tape.paid_next m2751.2 (by decide +kernel)
  (Tape.paid_stop m2752.2 (by decide +kernel)))))))))))

def e2753 := tape.bill axis 1008296 950904 (sectionQ pool 7662 21) 318 217482 0xad55b556db6ddadab6dbad56b5b6edbb6eeb76dd77adbbb5ad5b5b76dddd2ddbbdb5aef77aeedb6edbbdddb5eddaf5db7db6bbdddedef77bdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2753 : {n : Nat // e2753 = n} := by
  have h : e2753 = e2753 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2754 := tape.bill axis 1008296 217482 (P m2753.1) 344 252809 0xf6dddbbdeb7bb76cbdeeddeed7676bdbb776f6ddedb776eebdfb36bbdddadefddb6efbf77bbb7bddf6edeefbbdbb7777ef7dbaf7bbdbeeeb6bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2754 : {n : Nat // e2754 = n} := by
  have h : e2754 = e2754 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2755 := tape.bill axis 1008296 252809 (P m2754.1) 356 355840 0xdeef74d76b6fbdddddaf7bf7ef77ded56ef3bf7bbdf77bd7b9ef77decfb776dbbeef76f77bb7deeaf7befbefdddeddd9b5ddeef7befb6bbdef6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2755 : {n : Nat // e2755 = n} := by
  have h : e2755 = e2755 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2756 := tape.bill axis 1008296 355840 (P m2755.1) 321 185502 0xedb7bbbe7dfbf7dbbdddadeadb6b75756aadb6dadab6d55bb5b6dd6af4b6db74ddd6d6f76ebb5deed6b5355b77babbdbb7aeeb6b6ddbd75dbaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2756 : {n : Nat // e2756 = n} := by
  have h : e2756 = e2756 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2757 := tape.bill axis 1008296 185502 (P m2756.1) 344 899915 0xb6f59dedbdbbdbbbbaf75eedf76e6ef7777b6eedbdd77db7bbed8f776f776ef74def6edefbedbbdedd7b5badf7deddbddb52efbdeeebddf776d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2757 : {n : Nat // e2757 = n} := by
  have h : e2757 = e2757 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2758 := tape.bill axis 1008296 899915 (P m2757.1) 353 78481 0xddeeeef6aef76eeeeefbeee76b77deeddd577bdeef7776eeefdf6f6dabbefbeddeef7777bdcf7eeeed76edeefbefdb7deeeebbbeefbcf77bbbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2758 : {n : Nat // e2758 = n} := by
  have h : e2758 = e2758 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2759 := tape.bill axis 1008296 78481 (P m2758.1) 339 286371 0xb6dbddef7efb6eeeecd5efbbdfbdededdf77bd55aef7bdefbf7f7ddbdeeeafdfafd7fbe575555adab6ad55dab6edad5b5b6ddbbb4b75d76ebca false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2759 : {n : Nat // e2759 = n} := by
  have h : e2759 = e2759 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2760 := tape.bill axis 1008296 286371 (P m2759.1) 334 275136 0xbdbad4b76d56ddaeef5ddaf6bdb7afb76edbbba7bb7769f5eef7afb6f6fb5f7b7d9bdb7ddbdedddd76da1dbbbd6e4eef6ebdefb5f7dadddd6f6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2760 : {n : Nat // e2760 = n} := by
  have h : e2760 = e2760 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2761 := tape.bill axis 1008296 275136 (P m2760.1) 353 89261 0x776fbdbd6f76eeeef7ef6dbdfbef6ddefdbdd6fbeef7bb7bdeeeeeeefbb77bb77bdf77ddaeefbdef77b5def7def76db7bbbeeef776ddef77bbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2761 : {n : Nat // e2761 = n} := by
  have h : e2761 = e2761 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2762 := tape.bill axis 1008296 89261 (P m2761.1) 356 972778 0xbddaef777def7efbded7bddf7bdbbbbbb5def7bbdf6efbbbb6db3ed7dfbedbb7bdaed77b3dddf7bbdb77776ed77bdf7bef7df5fb7abdf5f6dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2762 : {n : Nat // e2762 = n} := by
  have h : e2762 = e2762 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f467 := Tape.Logged.note
  (Tape.paid_next m2753.2 (by decide +kernel)
  (Tape.paid_next m2754.2 (by decide +kernel)
  (Tape.paid_next m2755.2 (by decide +kernel)
  (Tape.paid_next m2756.2 (by decide +kernel)
  (Tape.paid_next m2757.2 (by decide +kernel)
  (Tape.paid_next m2758.2 (by decide +kernel)
  (Tape.paid_next m2759.2 (by decide +kernel)
  (Tape.paid_next m2760.2 (by decide +kernel)
  (Tape.paid_next m2761.2 (by decide +kernel)
  (Tape.paid_stop m2762.2 (by decide +kernel)))))))))))

def e2763 := tape.bill axis 1008296 972778 (sectionQ pool 7683 21) 314 844137 0xaab5aadb6ad5adad6d5dbbab5dd6dab6d5d76edd77574db5adda55b66ddbc6ed775dddadb6ebd75dbaf5eef76ebeeeebdb6eeeddaf75ef5dadd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2763 : {n : Nat // e2763 = n} := by
  have h : e2763 = e2763 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2764 := tape.bill axis 1008296 844137 (P m2763.1) 343 269609 0xd7bb77b6f697bb37775dee9bded77abaef7badadcd77b75bdf57777beeedbbbddd9b33bbaddeebbeeb7bdf6746defbddedaf7bbdbb9d6eebeee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2764 : {n : Nat // e2764 = n} := by
  have h : e2764 = e2764 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2765 := tape.bill axis 1008296 269609 (P m2764.1) 355 109293 0xdb5bbdcf77ba36f7bdfbb7b66dddf7deeeefbbabbef7beee7bddb6ef7dedbdddef6eeb77bdf7dfbdddddeaebbbf7bdf7df77bdefbb6ebddf77e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2765 : {n : Nat // e2765 = n} := by
  have h : e2765 = e2765 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2766 := tape.bill axis 1008296 109293 (P m2765.1) 328 413041 0xf7dd77beef673bbb6f7def77bf7d7dbd7f5f77dbeaaad55556adb6dbadb5b6ad6db6a55deb76edb5dadb6d6b5b5776edb6ed776ef5eedaeeddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2766 : {n : Nat // e2766 = n} := by
  have h : e2766 = e2766 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2767 := tape.bill axis 1008296 413041 (P m2766.1) 345 298597 0xdbb76eb6b5dbd9d5777bd7db6def77a2f75eedbdaf6def2dbbab7ed5ddedaddb77bdbbd3ebdf7bb77dadbbdf775f76d6ddf7775ef7deeef77ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2767 : {n : Nat // e2767 = n} := by
  have h : e2767 = e2767 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2768 := tape.bill axis 1008296 298597 (P m2767.1) 351 86367 0x776ef7b7b573df77b5bd97deeeb77bf6cf6bbbefdefbb57777bbededbdefbdbbb757bbf7def7776bbbddfbdbdeeeaf777bf773bbeedbbbefbef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2768 : {n : Nat // e2768 = n} := by
  have h : e2768 = e2768 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2769 := tape.bill axis 1008296 86367 (P m2768.1) 344 844629 0xbb77df776dbeeef7df7bdf777776df7bbbbf79bbedf776edbbdef7befbdeef7bddbd5bdf7bbf5755eef5bd7d55b5ad6aaaad6b6eaed55bb75ba false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2769 : {n : Nat // e2769 = n} := by
  have h : e2769 = e2769 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2770 := tape.bill axis 1008296 844629 (P m2769.1) 327 144115 0xd5b6d76d29b6edbbb6b5b5aadbb6eaed4eddd375eeddb7776edededeeedb6f5d55ebdeddddd56bbaf7bbb6f775eedbdd77bb6b6bbdeddeedded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2770 : {n : Nat // e2770 = n} := by
  have h : e2770 = e2770 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2771 := tape.bill axis 1008296 144115 (P m2770.1) 346 97046 0x57bbdd7bbdd77db6eef6ebb35bb7bdbedbddef776f7b775befdef6d7bef76f75efbddded777beef76bbddf6eeeadddddbedd5ef7defba7db6ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2771 : {n : Nat // e2771 = n} := by
  have h : e2771 = e2771 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2772 := tape.bill axis 1008296 97046 (P m2771.1) 354 76013 0x5f7efbbeded5deef7bbdf7b75deef77bdef4eedb77ddf7def76f76eb76bdf7df6dddefbb577bdfbd7dfbddf7ddeeed5deeef77dceef7bdf76ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2772 : {n : Nat // e2772 = n} := by
  have h : e2772 = e2772 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2773 := tape.bill axis 1008296 76013 (P m2772.1) 49 1005007 0x16def5d7af6f6ebc true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2773 : {n : Nat // e2773 = n} := by
  have h : e2773 = e2773 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f468 := Tape.Logged.note
  (Tape.paid_next m2763.2 (by decide +kernel)
  (Tape.paid_next m2764.2 (by decide +kernel)
  (Tape.paid_next m2765.2 (by decide +kernel)
  (Tape.paid_next m2766.2 (by decide +kernel)
  (Tape.paid_next m2767.2 (by decide +kernel)
  (Tape.paid_next m2768.2 (by decide +kernel)
  (Tape.paid_next m2769.2 (by decide +kernel)
  (Tape.paid_next m2770.2 (by decide +kernel)
  (Tape.paid_next m2771.2 (by decide +kernel)
  (Tape.paid_next m2772.2 (by decide +kernel)
  (Tape.paid_stop m2773.2 (by decide +kernel))))))))))))

def e2774 := tape.bill axis 1008296 1005007 (sectionQ pool 7704 21) 314 744394 0xab55555aadb5b6dad6d56dd753bb5af6d76ddb6babbb569bcbbdb55b76d5bd6d6bbaedeeab6ebaeddbd76ede9baf777ae6dbbdaf75b7b7b3775 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2774 : {n : Nat // e2774 = n} := by
  have h : e2774 = e2774 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2775 := tape.bill axis 1008296 744394 (P m2774.1) 342 108855 0xdaeeebb6ddddeecb7b6efbb6f6d6f7ab7bef76efbb5deddb77add6f776b7def76df7776b7bd9ddb77beeef5ddefbbbd5eefbdddaeeef77baaef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2775 : {n : Nat // e2775 = n} := by
  have h : e2775 = e2775 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2776 := tape.bill axis 1008296 108855 (P m2775.1) 352 203486 0xbbdd56d5ef7bef7b9b76fbdefbbaf6db6f7bbeeeef756b3ddfdddfbddd5ddeeefbbbb7bb57bbddfbeeef76eeb6fbeef7beef7defb7b5bbddf7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2776 : {n : Nat // e2776 = n} := by
  have h : e2776 = e2776 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2777 := tape.bill axis 1008296 203486 (P m2776.1) 326 990201 0xf7beeefb3bbb577bbefbdf7df7bbef76ef7b7b7b7b7dbefb5556ab552b6d6ab6adda56db5adb5b75bbbb6d736dbbb5d556b6c9b6db5ddbbd76b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2777 : {n : Nat // e2777 = n} := by
  have h : e2777 = e2777 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2778 := tape.bill axis 1008296 990201 (P m2777.1) 333 235014 0xdbbad77775d76f6edbaebdb6ddddaeed9abb6fb6eedf7aedb7baedbb76dbddb7b6bded77b6def6eddedb75deebdedddddee95ef6edbbddb5bbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2778 : {n : Nat // e2778 = n} := by
  have h : e2778 = e2778 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2779 := tape.bill axis 1008296 235014 (P m2778.1) 348 93745 0xddd777dbdb6dbefb6d77becddb6f7bded6eb773eef6edbddef6ed2bbef7defbbbbb777bbbbedb5bbdefddededaddef77dbbb73bb6ed7dfbeef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2779 : {n : Nat // e2779 = n} := by
  have h : e2779 = e2779 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2780 := tape.bill axis 1008296 93745 (P m2779.1) 347 510567 0x5af76db5dddefbddeeef66b7bdeef7beddf7bdbbadcfbbbdefdf6f7377776b777defbbdf677bef7bb6edfdbfbfb7f57af6aad6dad6ab6aadb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2780 : {n : Nat // e2780 = n} := by
  have h : e2780 = e2780 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2781 := tape.bill axis 1008296 510567 (P m2780.1) 323 167693 0xb555ab6dd6bbbab6b5ddbadddd6ddbbbb6f776d36ef5db57b77777a9dbd66eddb76ef6db5d7776deddd7bb777bb6eb776edbeeb76deddef76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2781 : {n : Nat // e2781 = n} := by
  have h : e2781 = e2781 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2782 := tape.bill axis 1008296 167693 (P m2781.1) 344 111464 0x56bedbdaeddaf6b3aeb7bdd6fb76badbb77bbb5efb7b6eededbbeeecedef76ed777eef4b77bdedb6f7df7bb5777b7776ddde7def6edbdf7af57 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2782 : {n : Nat // e2782 = n} := by
  have h : e2782 = e2782 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2783 := tape.bill axis 1008296 111464 (P m2782.1) 353 119504 0xbdbb7bbdeef76db7bddeefbeedaddefbaf77dddb6def7bdf6f7b6eaeef7bdf77beeef75dddcfdebeeedb7776bbbbdef7defbbf7def6b6bbbdee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2783 : {n : Nat // e2783 = n} := by
  have h : e2783 = e2783 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2784 := tape.bill axis 1008296 119504 (P m2783.1) 123 999049 0x3ddeedddbb2db5777bbbefef5ef6bf7ddfedf7dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2784 : {n : Nat // e2784 = n} := by
  have h : e2784 = e2784 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f469 := Tape.Logged.note
  (Tape.paid_next m2774.2 (by decide +kernel)
  (Tape.paid_next m2775.2 (by decide +kernel)
  (Tape.paid_next m2776.2 (by decide +kernel)
  (Tape.paid_next m2777.2 (by decide +kernel)
  (Tape.paid_next m2778.2 (by decide +kernel)
  (Tape.paid_next m2779.2 (by decide +kernel)
  (Tape.paid_next m2780.2 (by decide +kernel)
  (Tape.paid_next m2781.2 (by decide +kernel)
  (Tape.paid_next m2782.2 (by decide +kernel)
  (Tape.paid_next m2783.2 (by decide +kernel)
  (Tape.paid_stop m2784.2 (by decide +kernel))))))))))))

def e2785 := tape.bill axis 1008296 999049 (sectionQ pool 7725 21) 309 184517 0x6aab5adadad5ab6daad56dbb56dd76db6eda6daeaeeb6eddddb6d6ef6d6db5bb5b5b5daeddb75d56cdebaf6f6daebb775ddbbbbb6eba776eddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2785 : {n : Nat // e2785 = n} := by
  have h : e2785 = e2785 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2786 := tape.bill axis 1008296 184517 (P m2785.1) 341 132025 0xbbaddaeddddddddd7bd5b7bb5eef6ef6ebdeeebbdb76ef76deedf76f7eeed77eeef5defbb6bdd777badee77b6ddefbb76ddeeef6d6f77edd9b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2786 : {n : Nat // e2786 = n} := by
  have h : e2786 = e2786 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2787 := tape.bill axis 1008296 132025 (P m2786.1) 354 261412 0xef7df7bd3af7bbef76fb6daf77dddeedb7bdeef7bbbdabb3df7eeefbb6af6bbdf77bdbbb76efbdefdddddbdf6af77beefddbbf7bbb57bdf7efb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2787 : {n : Nat // e2787 = n} := by
  have h : e2787 = e2787 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2788 := tape.bill axis 1008296 261412 (P m2787.1) 329 648028 0xefdedefbdedbabddeef779eeeefbb77b75dd9defbefb9eeee6badbefabfabed55556aaab5ab5b6d553ab6bb6ed7756d75da75bb6ddb6dad5ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2788 : {n : Nat // e2788 = n} := by
  have h : e2788 = e2788 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2789 := tape.bill axis 1008296 648028 (P m2788.1) 331 296635 0xded76ed6edb75b6d77aeb7775d76f7769b6dcbbb7aef6eddd6d77b676eeddf6deeab6dcdbb95bbbd6f556e775dddbbdbdbddbdbbdeddbbddabd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2789 : {n : Nat // e2789 = n} := by
  have h : e2789 = e2789 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2790 := tape.bill axis 1008296 296635 (P m2789.1) 347 104888 0x6dadf7deedbef77db7bdf7b6def7bbb5ddf6ed5ef7deeed77bdddeeb7befbdeef6bbdef76a657bbdedddddb7bbbeef7bb76ef77bdaeedd5ef77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2790 : {n : Nat // e2790 = n} := by
  have h : e2790 = e2790 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2791 := tape.bill axis 1008296 104888 (P m2790.1) 356 29653 0xbddd6f7b5ddef77df77b6ed59ef77bdeef7776aef77bdf7deeeeeeedb7b5f7bbcfb6f776ddb6ef7bf7df7efb6eedb776af77bbdefd7f6fdbd7d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2791 : {n : Nat // e2791 = n} := by
  have h : e2791 = e2791 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2792 := tape.bill axis 1008296 29653 (P m2791.1) 314 825293 0xbfdbeeab56ab6d56b56b55b6b6db6b4db76dbbaedb75db7756ee9db6ed5bbb8b77ab76eeedbb6b7ad77775d75edebb6edd7b76ddbaaf76eeded false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2792 : {n : Nat // e2792 = n} := by
  have h : e2792 = e2792 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2793 := tape.bill axis 1008296 825293 (P m2792.1) 339 126772 0xdadbb6f75ed77b5eeedeeb7ddbabadeeed6ed77db5eeeebdddb77ddd6fb7baef7b6bdeedadd76eebbbdedaeefbbbadefbbeeadbbef776b7bbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2793 : {n : Nat // e2793 = n} := by
  have h : e2793 = e2793 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2794 := tape.bill axis 1008296 126772 (P m2793.1) 351 192456 0xbbaeef73bdbd5deefbbd5d6eefbaf7766b77bef7bbbdadddfbedb776f6dbbdefbf77bb76b777bdf7bbddeeeb6bddef7df77bb775777df7db7de false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2794 : {n : Nat // e2794 = n} := by
  have h : e2794 = e2794 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e2795 := tape.bill axis 1008296 192456 (P m2794.1) 217 993176 0xef7bedddb6f77bef7df7deeaf7bb757bb33ddef777bdef7bdab6eeef7def5735bd6d5f5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m2795 : {n : Nat // e2795 = n} := by
  have h : e2795 = e2795 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f470 := Tape.Logged.note
  (Tape.paid_next m2785.2 (by decide +kernel)
  (Tape.paid_next m2786.2 (by decide +kernel)
  (Tape.paid_next m2787.2 (by decide +kernel)
  (Tape.paid_next m2788.2 (by decide +kernel)
  (Tape.paid_next m2789.2 (by decide +kernel)
  (Tape.paid_next m2790.2 (by decide +kernel)
  (Tape.paid_next m2791.2 (by decide +kernel)
  (Tape.paid_next m2792.2 (by decide +kernel)
  (Tape.paid_next m2793.2 (by decide +kernel)
  (Tape.paid_next m2794.2 (by decide +kernel)
  (Tape.paid_stop m2795.2 (by decide +kernel))))))))))))

def a603 := [R m2652.1,R m2651.1,R m2650.1,R m2649.1,R m2648.1]

def b603 := (U a603).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c603 : {n : Nat // b603 = n} := by
  have h : b603 = b603 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g603 := Sparse.Dispatch.restored c603.2 (by decide +kernel)

def a604 := [R m2647.1,R m2646.1,R m2645.1,R m2644.1]

def b604 := (U a604).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c604 : {n : Nat // b604 = n} := by
  have h : b604 = b604 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g604 := Sparse.Dispatch.restored c604.2 (by decide +kernel)

def a605 := [R m2643.1,R m2662.1,R m2661.1,R m2660.1,R m2659.1]

def b605 := (U a605).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c605 : {n : Nat // b605 = n} := by
  have h : b605 = b605 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g605 := Sparse.Dispatch.restored c605.2 (by decide +kernel)

def a606 := [R m2658.1,R m2657.1,R m2656.1,R m2655.1]

def b606 := (U a606).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c606 : {n : Nat // b606 = n} := by
  have h : b606 = b606 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g606 := Sparse.Dispatch.restored c606.2 (by decide +kernel)

def a607 := [R m2654.1,R m2653.1,R m2672.1,R m2671.1,R m2670.1]

def b607 := (U a607).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c607 : {n : Nat // b607 = n} := by
  have h : b607 = b607 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g607 := Sparse.Dispatch.restored c607.2 (by decide +kernel)

def a608 := [R m2669.1,R m2668.1,R m2667.1,R m2666.1]

def b608 := (U a608).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c608 : {n : Nat // b608 = n} := by
  have h : b608 = b608 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g608 := Sparse.Dispatch.restored c608.2 (by decide +kernel)

def a609 := [R m2665.1,R m2664.1,R m2663.1,R m2682.1,R m2681.1]

def b609 := (U a609).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c609 : {n : Nat // b609 = n} := by
  have h : b609 = b609 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g609 := Sparse.Dispatch.restored c609.2 (by decide +kernel)

def a610 := [R m2680.1,R m2679.1,R m2678.1,R m2677.1]

def b610 := (U a610).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c610 : {n : Nat // b610 = n} := by
  have h : b610 = b610 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g610 := Sparse.Dispatch.restored c610.2 (by decide +kernel)

def a611 := [R m2676.1,R m2675.1,R m2674.1,R m2673.1,R m2692.1]

def b611 := (U a611).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c611 : {n : Nat // b611 = n} := by
  have h : b611 = b611 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g611 := Sparse.Dispatch.restored c611.2 (by decide +kernel)

def a612 := [R m2691.1,R m2690.1,R m2689.1,R m2688.1]

def b612 := (U a612).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c612 : {n : Nat // b612 = n} := by
  have h : b612 = b612 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g612 := Sparse.Dispatch.restored c612.2 (by decide +kernel)

def a613 := [R m2687.1,R m2686.1,R m2685.1,R m2684.1]

def b613 := (U a613).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c613 : {n : Nat // b613 = n} := by
  have h : b613 = b613 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g613 := Sparse.Dispatch.restored c613.2 (by decide +kernel)

def a614 := [R m2683.1,R m2702.1,R m2701.1,R m2700.1,R m2699.1]

def b614 := (U a614).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c614 : {n : Nat // b614 = n} := by
  have h : b614 = b614 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g614 := Sparse.Dispatch.restored c614.2 (by decide +kernel)

def a615 := [R m2698.1,R m2697.1,R m2696.1,R m2695.1]

def b615 := (U a615).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c615 : {n : Nat // b615 = n} := by
  have h : b615 = b615 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g615 := Sparse.Dispatch.restored c615.2 (by decide +kernel)

def a616 := [R m2694.1,R m2693.1,R m2712.1,R m2711.1]

def b616 := (U a616).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c616 : {n : Nat // b616 = n} := by
  have h : b616 = b616 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g616 := Sparse.Dispatch.restored c616.2 (by decide +kernel)

def a617 := [R m2710.1,R m2709.1,R m2708.1,R m2707.1]

def b617 := (U a617).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c617 : {n : Nat // b617 = n} := by
  have h : b617 = b617 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g617 := Sparse.Dispatch.restored c617.2 (by decide +kernel)

def a618 := [R m2706.1,R m2705.1,R m2704.1,R m2703.1]

def b618 := (U a618).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c618 : {n : Nat // b618 = n} := by
  have h : b618 = b618 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g618 := Sparse.Dispatch.restored c618.2 (by decide +kernel)

def a619 := [R m2722.1,R m2721.1,R m2720.1,R m2719.1]

def b619 := (U a619).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c619 : {n : Nat // b619 = n} := by
  have h : b619 = b619 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g619 := Sparse.Dispatch.restored c619.2 (by decide +kernel)

def a620 := [R m2718.1,R m2717.1,R m2716.1,R m2715.1]

def b620 := (U a620).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c620 : {n : Nat // b620 = n} := by
  have h : b620 = b620 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g620 := Sparse.Dispatch.restored c620.2 (by decide +kernel)

def a621 := [R m2714.1,R m2713.1,R m2732.1,R m2731.1]

def b621 := (U a621).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c621 : {n : Nat // b621 = n} := by
  have h : b621 = b621 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g621 := Sparse.Dispatch.restored c621.2 (by decide +kernel)

def a622 := [R m2730.1,R m2729.1,R m2728.1,R m2727.1]

def b622 := (U a622).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c622 : {n : Nat // b622 = n} := by
  have h : b622 = b622 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g622 := Sparse.Dispatch.restored c622.2 (by decide +kernel)

def a623 := [R m2726.1,R m2725.1,R m2724.1,R m2723.1]

def b623 := (U a623).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c623 : {n : Nat // b623 = n} := by
  have h : b623 = b623 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g623 := Sparse.Dispatch.restored c623.2 (by decide +kernel)

def a624 := [R m2742.1,R m2741.1,R m2740.1,R m2739.1]

def b624 := (U a624).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c624 : {n : Nat // b624 = n} := by
  have h : b624 = b624 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g624 := Sparse.Dispatch.restored c624.2 (by decide +kernel)

def a625 := [R m2738.1,R m2737.1,R m2736.1,R m2735.1]

def b625 := (U a625).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c625 : {n : Nat // b625 = n} := by
  have h : b625 = b625 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g625 := Sparse.Dispatch.restored c625.2 (by decide +kernel)

def a626 := [R m2734.1,R m2733.1,R m2752.1,R m2751.1]

def b626 := (U a626).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c626 : {n : Nat // b626 = n} := by
  have h : b626 = b626 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g626 := Sparse.Dispatch.restored c626.2 (by decide +kernel)

def a627 := [R m2750.1,R m2749.1,R m2748.1,R m2747.1]

def b627 := (U a627).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c627 : {n : Nat // b627 = n} := by
  have h : b627 = b627 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g627 := Sparse.Dispatch.restored c627.2 (by decide +kernel)

def a628 := [R m2746.1,R m2745.1,R m2744.1,R m2743.1]

def b628 := (U a628).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c628 : {n : Nat // b628 = n} := by
  have h : b628 = b628 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g628 := Sparse.Dispatch.restored c628.2 (by decide +kernel)

def a629 := [R m2762.1,R m2761.1,R m2760.1,R m2759.1]

def b629 := (U a629).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c629 : {n : Nat // b629 = n} := by
  have h : b629 = b629 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g629 := Sparse.Dispatch.restored c629.2 (by decide +kernel)

def a630 := [R m2758.1,R m2757.1,R m2756.1,R m2755.1]

def b630 := (U a630).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c630 : {n : Nat // b630 = n} := by
  have h : b630 = b630 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g630 := Sparse.Dispatch.restored c630.2 (by decide +kernel)

def a631 := [R m2754.1,R m2753.1,R m2773.1,R m2772.1,R m2771.1]

def b631 := (U a631).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c631 : {n : Nat // b631 = n} := by
  have h : b631 = b631 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g631 := Sparse.Dispatch.restored c631.2 (by decide +kernel)

def a632 := [R m2770.1,R m2769.1,R m2768.1,R m2767.1]

def b632 := (U a632).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c632 : {n : Nat // b632 = n} := by
  have h : b632 = b632 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g632 := Sparse.Dispatch.restored c632.2 (by decide +kernel)

def a633 := [R m2766.1,R m2765.1,R m2764.1,R m2763.1,R m2784.1]

def b633 := (U a633).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c633 : {n : Nat // b633 = n} := by
  have h : b633 = b633 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g633 := Sparse.Dispatch.restored c633.2 (by decide +kernel)

def a634 := [R m2783.1,R m2782.1,R m2781.1,R m2780.1]

def b634 := (U a634).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c634 : {n : Nat // b634 = n} := by
  have h : b634 = b634 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g634 := Sparse.Dispatch.restored c634.2 (by decide +kernel)

def a635 := [R m2779.1,R m2778.1,R m2777.1,R m2776.1]

def b635 := (U a635).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c635 : {n : Nat // b635 = n} := by
  have h : b635 = b635 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g635 := Sparse.Dispatch.restored c635.2 (by decide +kernel)

def a636 := [R m2775.1,R m2774.1,R m2795.1,R m2794.1]

def b636 := (U a636).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c636 : {n : Nat // b636 = n} := by
  have h : b636 = b636 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g636 := Sparse.Dispatch.restored c636.2 (by decide +kernel)

def a637 := [R m2793.1,R m2792.1,R m2791.1,R m2790.1]

def b637 := (U a637).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c637 : {n : Nat // b637 = n} := by
  have h : b637 = b637 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g637 := Sparse.Dispatch.restored c637.2 (by decide +kernel)

def a638 := [R m2789.1,R m2788.1,R m2787.1,R m2786.1]

def b638 := (U a638).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c638 : {n : Nat // b638 = n} := by
  have h : b638 = b638 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g638 := Sparse.Dispatch.restored c638.2 (by decide +kernel)

def a639 := [R m2785.1]

def b639 := (U a639).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c639 : {n : Nat // b639 = n} := by
  have h : b639 = b639 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g639 := Sparse.Dispatch.restored c639.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg16 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f456 (Tape.Folder.link f457 f458)) (Tape.Folder.link (Tape.Folder.link f459 f460) (Tape.Folder.link f461 f462))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f463 f464) (Tape.Folder.link f465 f466)) (Tape.Folder.link (Tape.Folder.link f467 f468) (Tape.Folder.link f469 f470))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered16 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g603 g604) (TotalsOf.link g605 g606)) (TotalsOf.link (TotalsOf.link g607 g608) (TotalsOf.link g609 (TotalsOf.link g610 g611)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g612 g613) (TotalsOf.link g614 g615)) (TotalsOf.link (TotalsOf.link g616 g617) (TotalsOf.link g618 (TotalsOf.link g619 g620))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g621 g622) (TotalsOf.link g623 g624)) (TotalsOf.link (TotalsOf.link g625 g626) (TotalsOf.link g627 (TotalsOf.link g628 g629)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g630 g631) (TotalsOf.link g632 (TotalsOf.link g633 g634))) (TotalsOf.link (TotalsOf.link g635 g636) (TotalsOf.link g637 (TotalsOf.link g638 g639))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total16 : TotalsOf leg16.logs := gathered16

def checkpoint16 := total16.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache16 : {n : Nat // checkpoint16 = n} := by
  have h : checkpoint16 = checkpoint16 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net16 := total16.cache cache16.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
