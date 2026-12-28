import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e1671 := tape.bill axis 1008296 957121 (sectionQ pool 6116 7) 253 960322 0xaeef9d6b6dadb6dad5ad555555556b5bdbad6db5ad555555556b5b6db5aa9fd555b555555556d5555555b5bfffffffffff555555555556aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1671 : {n : Nat // e1671 = n} := by
  have h : e1671 = e1671 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1672 := tape.bill axis 1008296 960322 (P m1671.1) 138 236431 0xaaaabedad6db5ad55aaaaaab5adb6b5bd555555ad5ad6db5adad55555e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1672 : {n : Nat // e1672 = n} := by
  have h : e1672 = e1672 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1673 := tape.bill axis 1008296 236431 (P m1672.1) 55 934054 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6b556b5ad6aad6b5aaab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1673 : {n : Nat // e1673 = n} := by
  have h : e1673 = e1673 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1674 := tape.bill axis 1008296 934054 (P m1673.1) 265 853407 0xd6aab6dad6ab5b6aaaad6daaaaadb6aaaab6daaaab6db6b5556b5ad555ad6b5556b5ad555ad6b5556b6db6b555b6d6b5556b5ad555adb5aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1674 : {n : Nat // e1674 = n} := by
  have h : e1674 = e1674 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1675 := tape.bill axis 1008296 853407 (P m1674.1) 270 634368 0x6dad6aaad6b5aaaab6db6b5aaa5ad6aaaad6db7ab5ad56b5ad6b5aad6b5ad6b5aadb5aaadb5556d6aadad55ad6aab5ad6b5ad6ab5ad556dad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1675 : {n : Nat // e1675 = n} := by
  have h : e1675 = e1675 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1676 := tape.bill axis 1008296 634368 (P m1675.1) 269 765760 0xad6ab5ad6b55b6b555b6d6ab5ad6ab5b6aaad6b55ad6b5556db6ab5ad6aaadb4aad6b5ad7dadab56adadab555555adad56aaab56ad556b6ad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1676 : {n : Nat // e1676 = n} := by
  have h : e1676 = e1676 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1677 := tape.bill axis 1008296 765760 (P m1676.1) 280 381038 0xab56aaab56aad5aaad6ad5ad5adaab5b5ab5b5ab5ab5ab5b5ab5ab5aab56b56b56b56aad6ad6b6b5b5af56edd56db6f6eddaadb6eddad6b52dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1677 : {n : Nat // e1677 = n} := by
  have h : e1677 = e1677 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1678 := tape.bill axis 1008296 381038 (P m1677.1) 305 376184 0xbaeb5adb76eddb55b6adeddbbad6b5bb76d6ab5b6eddddaab6dbb776daad6eddbb76b55addab76d6ab6db76eddad6a5bb76eddaaadf6d6b6db6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1678 : {n : Nat // e1678 = n} := by
  have h : e1678 = e1678 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1679 := tape.bill axis 1008296 376184 (P m1678.1) 316 325625 0xeeaddb6d6b5dbbab3bb6d6bad6f777bbb76d6b5adeddbbbbad6b5bb7b7a76ed6aab7b77777768d5ad6b5bd2dbb776ebaadb76eeeeeeedad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1679 : {n : Nat // e1679 = n} := by
  have h : e1679 = e1679 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1680 := tape.bill axis 1008296 325625 (P m1679.1) 60 13879 0x376ed9dddbf7df777775 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1680 : {n : Nat // e1680 = n} := by
  have h : e1680 = e1680 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f327 := Tape.Logged.note
  (Tape.paid_next m1671.2 (by decide +kernel)
  (Tape.paid_next m1672.2 (by decide +kernel)
  (Tape.paid_next m1673.2 (by decide +kernel)
  (Tape.paid_next m1674.2 (by decide +kernel)
  (Tape.paid_next m1675.2 (by decide +kernel)
  (Tape.paid_next m1676.2 (by decide +kernel)
  (Tape.paid_next m1677.2 (by decide +kernel)
  (Tape.paid_next m1678.2 (by decide +kernel)
  (Tape.paid_next m1679.2 (by decide +kernel)
  (Tape.paid_stop m1680.2 (by decide +kernel)))))))))))

def e1681 := tape.bill axis 1008296 13879 (sectionQ pool 6123 8) 263 414760 0xb5b5adb6db6db6dadad6ad555515555eaaab5aaaaaaaaaaab5ad6aaaaabbf055555555555555555555555f6aaaaaaaaaaad6b6b5b6d6b56aaaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1681 : {n : Nat // e1681 = n} := by
  have h : e1681 = e1681 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1682 := tape.bill axis 1008296 414760 (P m1681.1) 264 13446 0xdd55555556b5b5adb6b5aaaaaaaaaf555555adad6db5adad6aad55555575555555555555555555555557f6aaaaaaaaaaad6b6db6db5ad5555ef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1682 : {n : Nat // e1682 = n} := by
  have h : e1682 = e1682 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1683 := tape.bill axis 1008296 13446 (P m1682.1) 262 829837 0x55555555aaaaaaaaaad5555557555ad5555555556b6d6aaaaaaaf7dfeaaab5ab5b6d6b6b5aab55555555fd555b5555555555b5555555557f6aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1683 : {n : Nat // e1683 = n} := by
  have h : e1683 = e1683 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1684 := tape.bill axis 1008296 829837 (P m1683.1) 268 794303 0x5555555556b5ad555555557d6b5555555555adad6db5ad55aabbf5555555b5555555556daaaaaaf6d6aad555555556aad6b6b6db6daefeb6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1684 : {n : Nat // e1684 = n} := by
  have h : e1684 = e1684 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1685 := tape.bill axis 1008296 794303 (P m1684.1) 267 706721 0xaaaaaaaad6b6dad6aaaaaf7ed555555555aaaaaaaaaaad56f6aaaaaaaab5ab5b6db5ad5aaaafbfd55555555555555555556d55fdb6db5ab5aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1685 : {n : Nat // e1685 = n} := by
  have h : e1685 = e1685 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1686 := tape.bill axis 1008296 706721 (P m1685.1) 279 866596 0xaaaaaaad6db5b6d6fdfb2ad6b6dad6aaaaaaaaab5b6db5abfbfad6aaaaaaad5ad6b56b555555d55555ad5ad6db5adad6aaaaaafdf5555b6daaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1686 : {n : Nat // e1686 = n} := by
  have h : e1686 = e1686 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1687 := tape.bill axis 1008296 866596 (P m1686.1) 252 883362 0xaaaaab6db555555ad5aaaaaaab5adad6db5aaaaabbfaaaaad6b5aaaaaaab5ad6aaaffab5adb6db6d6d6b556aaaaaaad7dfdfffffffffffd6daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1687 : {n : Nat // e1687 = n} := by
  have h : e1687 = e1687 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1688 := tape.bill axis 1008296 883362 (P m1687.1) 240 729728 0x55555556b55555556b5a5555555ad6b555555555ad6f55555ad6b555555555ad6db57dfffffffffffeaaaab6aaaaaab5aaaaaaaafadb6dad55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1688 : {n : Nat // e1688 = n} := by
  have h : e1688 = e1688 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1689 := tape.bill axis 1008296 729728 (P m1688.1) 250 822125 0xaaaad55adb6dad6aeaaaaaad6b4b69b6db6d6d6b556fb6aaaaaaab5555555ad5555fd56b5ad5ad55556b56b5ad5ad77fffffffffefb55555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1689 : {n : Nat // e1689 = n} := by
  have h : e1689 = e1689 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1690 := tape.bill axis 1008296 822125 (P m1689.1) 281 894933 0xb5ad5555555ad6bef6b6dad6b77bddbb77bb6eab77f77df55555556b6dadb6dad55aaaaaaaaaaaaaaab5adadb6dad6ad5555555555555555ada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1690 : {n : Nat // e1690 = n} := by
  have h : e1690 = e1690 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1691 := tape.bill axis 1008296 894933 (P m1690.1) 254 779737 0xd6db5ad55aaaaaaaaaaaaaaab5ab5b6da5b5ad555555555555555556b5b5b6db5aab5555555555555556aad6b6db6db5aab5555555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1691 : {n : Nat // e1691 = n} := by
  have h : e1691 = e1691 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1692 := tape.bill axis 1008296 779737 (P m1691.1) 261 792761 0x5ab75555ad6d6b5aaaaaaaaaaab5adb6b5aaaaaaaaaaab5b6db5ad55555555555adb6dad6aaaaaaaaaaad6db6db6dad55555555555ad6da6d6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1692 : {n : Nat // e1692 = n} := by
  have h : e1692 = e1692 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1693 := tape.bill axis 1008296 792761 (P m1692.1) 144 1003133 0x55555555556b5b6d6b56b555555555ad5adb6dad6aaaaaaaaaaad6d700007ffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1693 : {n : Nat // e1693 = n} := by
  have h : e1693 = e1693 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1694 := tape.bill axis 1008296 1003133 (P m1693.1) 101 11285 0x1555555555555555555577ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bbd7bbdeebefdf7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1694 : {n : Nat // e1694 = n} := by
  have h : e1694 = e1694 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f328 := Tape.Logged.note
  (Tape.paid_next m1681.2 (by decide +kernel)
  (Tape.paid_next m1682.2 (by decide +kernel)
  (Tape.paid_next m1683.2 (by decide +kernel)
  (Tape.paid_next m1684.2 (by decide +kernel)
  (Tape.paid_next m1685.2 (by decide +kernel)
  (Tape.paid_next m1686.2 (by decide +kernel)
  (Tape.paid_next m1687.2 (by decide +kernel)
  (Tape.paid_next m1688.2 (by decide +kernel)
  (Tape.paid_next m1689.2 (by decide +kernel)
  (Tape.paid_next m1690.2 (by decide +kernel)
  (Tape.paid_next m1691.2 (by decide +kernel)
  (Tape.paid_next m1692.2 (by decide +kernel)
  (Tape.paid_next m1693.2 (by decide +kernel)
  (Tape.paid_stop m1694.2 (by decide +kernel)))))))))))))))

def e1695 := tape.bill axis 1008296 11285 (sectionQ pool 6131 9) 276 598000 0xad6b6db6db5ad55aaaaad6d6b6db6b6b5aaaaaaab5b6d6db6d6d6b55555556b6dadb6db6d6b55555554b6dadb6b5b5ad5555555adb6b6db6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1695 : {n : Nat // e1695 = n} := by
  have h : e1695 = e1695 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1696 := tape.bill axis 1008296 598000 (P m1695.1) 283 512342 0x56ad555556ad6b6db2db5bfb5b5d755555516b5b5b6db6db2e5d75aaaaad55adb69b6ddb6db6daeaad5555635b6da69b6db6dd75d5aaaaaad4d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1696 : {n : Nat // e1696 = n} := by
  have h : e1696 = e1696 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1697 := tape.bill axis 1008296 512342 (P m1696.1) 179 227288 0xa5b4db6dbb76d6ad755555aab5b6db65b6db6db75d7007ffffffffffffffffffffffffffffeaaaaaaaaaaaaaaaaaaaaad555555aabe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1697 : {n : Nat // e1697 = n} := by
  have h : e1697 = e1697 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1698 := tape.bill axis 1008296 227288 (P m1697.1) 152 874870 0x7ffffffffffffffffffffffffffffffffffffffffffeaaaaab55b55556aaaaaaaaaaaaaaaaaaaaab556aad55555556aad56d55555556aaaaada false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1698 : {n : Nat // e1698 = n} := by
  have h : e1698 = e1698 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1699 := tape.bill axis 1008296 874870 (P m1698.1) 290 471399 0xaaaab55b55555b7fdb6db5ad56a4db4edd75d55ad6db76db5ad55a96e99baeaaad6db6ddbb75d555adb6db6db5aaab5adb6da955ad6d36ddbae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1699 : {n : Nat // e1699 = n} := by
  have h : e1699 = e1699 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1700 := tape.bill axis 1008296 471399 (P m1699.1) 282 320317 0x5d55af6daaad6b5aadb6d555ad6b55adb6aab5ad6aab6dad6b5adb5556dad6ab5b6d6b5adb6daaad6dad555b6b5aad3ddbb76db5ad555adb6db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1700 : {n : Nat // e1700 = n} := by
  have h : e1700 = e1700 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1701 := tape.bill axis 1008296 320317 (P m1700.1) 303 609543 0xb77774eddbbbbbb76dad6aad6b6dbb76eeeeddba76e6ebaab5556b6db6eddbbbbb76eddddbb6d6b556b566daad6ab6b5ad6ab6ab5ad56d56b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1701 : {n : Nat // e1701 = n} := by
  have h : e1701 = e1701 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1702 := tape.bill axis 1008296 609543 (P m1701.1) 288 926815 0xadaad6b5adaaad6b5ad56db55ad6b5ad55b6ab5ad6b5ad5afb76d56b6dbaeb5b6edd6b5adb6daadb6add556dbb75aad6eddb5ad6b76d554db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1702 : {n : Nat // e1702 = n} := by
  have h : e1702 = e1702 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1703 := tape.bill axis 1008296 926815 (P m1702.1) 283 924942 0xd556db6dbaa96db6eb6faedbbbb76ef7b7ef7f5bef776fbefaaaad555555555555556aaaaaaaaaaaaaab6aaaaaaab55555555aaaaaaaadaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1703 : {n : Nat // e1703 = n} := by
  have h : e1703 = e1703 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1704 := tape.bill axis 1008296 924942 (P m1703.1) 277 793140 0xaab6aaaaaaadad55555556aaaaaaadaaaaaaab56aaaaaaadaaaaaaabdebbb6d56db55ea9756b4b5b6ead6d4b4dab6d5b75b6d74b5dad76b6def false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1704 : {n : Nat // e1704 = n} := by
  have h : e1704 = e1704 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1705 := tape.bill axis 1008296 793140 (P m1704.1) 261 796778 0xdef77f5556b5b6d6b55555555555555adb6dad5555555555555555adb6dad6aaaaaaaaaaaab5adb6dad5ad5555555555556b5b69b5aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1705 : {n : Nat // e1705 = n} := by
  have h : e1705 = e1705 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1706 := tape.bill axis 1008296 796778 (P m1705.1) 236 975469 0xaaaaaaab5b6db5ad5aaaaaaaaaaab5ab5b6db5adad780001aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555555555555555555555556aaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1706 : {n : Nat // e1706 = n} := by
  have h : e1706 = e1706 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1707 := tape.bill axis 1008296 975469 (P m1706.1) 251 769936 0x555aaaaaaaaaaaaaaaaaaaaaaaf5555555ad6b5555555555ad6b55555556b6db6b5aaaaaaab5b6db5aaaaaaab5adb6b5aaaaaaaaaad6b5aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1707 : {n : Nat // e1707 = n} := by
  have h : e1707 = e1707 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1708 := tape.bill axis 1008296 769936 (P m1707.1) 189 401195 0xaaaad6b6dad6aaaaaaad6b6dad6aaaaaaad6db7e0007fffffffffffffffffffffffff555555555555555555555555aaaaaaaaaaaaaaaaaaaaaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1708 : {n : Nat // e1708 = n} := by
  have h : e1708 = e1708 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1709 := tape.bill axis 1008296 401195 (P m1708.1) 261 535435 0x755556db6aaaad6db6aaaab5ad6b55555ad6b55555ad6b555555ad6b55555ad6b555555ad6b55555ad6b555555ad6b55555ad6b555555db6db5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1709 : {n : Nat // e1709 = n} := by
  have h : e1709 = e1709 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1710 := tape.bill axis 1008296 535435 (P m1709.1) 287 167591 0xaab55555ad6db6db6edd6b556aaaab5adb6db6db6bad55aab5ab5b6c36db6dbaeb556aaaab5b6da6db6edd2b6b5d55556b6dad969bb6db6dfda false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1710 : {n : Nat // e1710 = n} := by
  have h : e1710 = e1710 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1711 := tape.bill axis 1008296 167591 (P m1710.1) 32 11822 0x3bed7bdedf5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1711 : {n : Nat // e1711 = n} := by
  have h : e1711 = e1711 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f329 := Tape.Logged.note
  (Tape.paid_next m1695.2 (by decide +kernel)
  (Tape.paid_next m1696.2 (by decide +kernel)
  (Tape.paid_next m1697.2 (by decide +kernel)
  (Tape.paid_next m1698.2 (by decide +kernel)
  (Tape.paid_next m1699.2 (by decide +kernel)
  (Tape.paid_next m1700.2 (by decide +kernel)
  (Tape.paid_next m1701.2 (by decide +kernel)
  (Tape.paid_next m1702.2 (by decide +kernel)
  (Tape.paid_next m1703.2 (by decide +kernel)
  (Tape.paid_next m1704.2 (by decide +kernel)
  (Tape.paid_next m1705.2 (by decide +kernel)
  (Tape.paid_next m1706.2 (by decide +kernel)
  (Tape.paid_next m1707.2 (by decide +kernel)
  (Tape.paid_next m1708.2 (by decide +kernel)
  (Tape.paid_next m1709.2 (by decide +kernel)
  (Tape.paid_next m1710.2 (by decide +kernel)
  (Tape.paid_stop m1711.2 (by decide +kernel))))))))))))))))))

def e1712 := tape.bill axis 1008296 11822 (sectionQ pool 6140 7) 253 792020 0xaaaaab6d6aaaaaad6b5ad5555555ad6b555555adb6aaaaaab5adeaaaaaaaaaaaaab6aaaaab6aaaaaab555555b5555555b5555aeaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1712 : {n : Nat // e1712 = n} := by
  have h : e1712 = e1712 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1713 := tape.bill axis 1008296 792020 (P m1712.1) 257 773313 0xaaad6db5b6d6b6b5aaaaaaaaaaaaaaaaaaab5ab5b6db6db6b556aaaaaaaaaaaaaaaaaaad6b6b5b6d6db5ad5aaaaaaaaaaaaaaaaaaaab5b5adb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1713 : {n : Nat // e1713 = n} := by
  have h : e1713 = e1713 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1714 := tape.bill axis 1008296 773313 (P m1713.1) 247 901036 0x5b6d6b6b555555555555555555556b56bf5b6aaaaaaaaaaaaaadb55555555555555adaaaaaaaaaaaaaad6b5aaaaaaaaaaaaad6b5aaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1714 : {n : Nat // e1714 = n} := by
  have h : e1714 = e1714 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1715 := tape.bill axis 1008296 901036 (P m1714.1) 256 717085 0x555b6daaaaaaaaaaaaaaadb5aaaaaaaaaaaaaad6db6aaaaaaaaaaaaab775adb6dad6ad5555555aab5b6db5ad5aaaaaaab556b6db6b556aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1715 : {n : Nat // e1715 = n} := by
  have h : e1715 = e1715 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1716 := tape.bill axis 1008296 717085 (P m1715.1) 174 12625 0x2b556b6db6b56b5555555555adad6db5ad5ad555555ad6d6b6dad6d6b555555555ad6d6db7e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1716 : {n : Nat // e1716 = n} := by
  have h : e1716 = e1716 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1717 := tape.bill axis 1008296 12625 (P m1716.1) 156 631041 0x7ffffffffffffffffffffffffffffffffffffffffffffffffff76b6dad6aad55556b6dadb6dad5555555ad6db6db6b5ab555552d6db5b6d6b56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1717 : {n : Nat // e1717 = n} := by
  have h : e1717 = e1717 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1718 := tape.bill axis 1008296 631041 (P m1717.1) 272 612718 0x5aaaaac6d6b6db6b6b5aaaaaaab5b6db6db6b56b55555ad5adb6dadb6db6b5aaaaad6b6b6db6b556aaaab5adb6dad55aaaaad6b6dad6d6aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1718 : {n : Nat // e1718 = n} := by
  have h : e1718 = e1718 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1719 := tape.bill axis 1008296 612718 (P m1718.1) 270 750045 0xb5b6db6db6b556aad6ad6b6dad6d6aaaaab5b6db69b6b5555ed6b5aaab5ad5555ad6aaad6b5aaaab6db55555adaaaaad6b5aaab5ad6aaad6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1719 : {n : Nat // e1719 = n} := by
  have h : e1719 = e1719 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1720 := tape.bill axis 1008296 750045 (P m1719.1) 265 705510 0xaaab6d6aaaab5ad6aaad6b5aaaab6db6d56dad5555b6b5556b5ad555ad6aaad6b5aaab5ad6aaad6dad555ad6b556b5ad6aaad6db6aaaadb6b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1720 : {n : Nat // e1720 = n} := by
  have h : e1720 = e1720 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1721 := tape.bill axis 1008296 705510 (P m1720.1) 297 432304 0x555ad6b556feaaaad6b6b6db6edddddbaebb5aaab556b6db4d376eddbb76b56b556b5b6d6db76edddddbb76b5aaaaad6a6b6db6eddb6db76ed6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1721 : {n : Nat // e1721 = n} := by
  have h : e1721 = e1721 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1722 := tape.bill axis 1008296 432304 (P m1721.1) 297 153892 0xaaf6b5aaab5b6b5556b6db6b5556b5b6aaad6db6d6b556b5b6b55556db5ad555adb6dad555ad6db55aaab5ad6dbdb76dafdf7bf74fbbbfbbdef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1722 : {n : Nat // e1722 = n} := by
  have h : e1722 = e1722 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1723 := tape.bill axis 1008296 153892 (P m1722.1) 256 852634 0xefbfbed6aaaaaaaaaaad6dad5555555555555b6d5555555555555adb5aaaaaaaaaaab5adb6d5555555555556b5b6b5555555555555adb5aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1723 : {n : Nat // e1723 = n} := by
  have h : e1723 = e1723 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1724 := tape.bill axis 1008296 852634 (P m1723.1) 71 14179 0xaaaaaaab5b6db5aaaabbad3b7f7b5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1724 : {n : Nat // e1724 = n} := by
  have h : e1724 = e1724 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f330 := Tape.Logged.note
  (Tape.paid_next m1712.2 (by decide +kernel)
  (Tape.paid_next m1713.2 (by decide +kernel)
  (Tape.paid_next m1714.2 (by decide +kernel)
  (Tape.paid_next m1715.2 (by decide +kernel)
  (Tape.paid_next m1716.2 (by decide +kernel)
  (Tape.paid_next m1717.2 (by decide +kernel)
  (Tape.paid_next m1718.2 (by decide +kernel)
  (Tape.paid_next m1719.2 (by decide +kernel)
  (Tape.paid_next m1720.2 (by decide +kernel)
  (Tape.paid_next m1721.2 (by decide +kernel)
  (Tape.paid_next m1722.2 (by decide +kernel)
  (Tape.paid_next m1723.2 (by decide +kernel)
  (Tape.paid_stop m1724.2 (by decide +kernel))))))))))))))

def e1725 := tape.bill axis 1008296 14179 (sectionQ pool 6147 4) 244 898211 0xd555555555555ad5555555555555ad5555555555555adaaaaaaaaaaaaad6daaaaaaaaaaaaab6d5555555555555ad6b55555555555556db6aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1725 : {n : Nat // e1725 = n} := by
  have h : e1725 = e1725 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1726 := tape.bill axis 1008296 898211 (P m1725.1) 264 812619 0xaaaafbedf5555ad6b55555556b5ad5555555ad6db5ad5555555ad6b55555556b6db6b5aaaaaaab5ad6aaaaaaaab5ad6b5555556b5b6db5aaaaf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1726 : {n : Nat // e1726 = n} := by
  have h : e1726 = e1726 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1727 := tape.bill axis 1008296 812619 (P m1726.1) 239 26347 0xd5555556b6db6b556aaaab5adad6db5ad5555555adb6b5aab55555556b5b6d6b56aaaa8aad6b6dad6aad55556aad6db6d6aad55e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1727 : {n : Nat // e1727 = n} := by
  have h : e1727 = e1727 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1728 := tape.bill axis 1008296 26347 (P m1727.1) 167 779537 0xffffffffffffffffffffffffffffffffffffffffff5ad6b55556b5aaaaadb6aaaab5ad6aaaadb6d55556b5ad55555ad555556b5ad5555b6daaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1728 : {n : Nat // e1728 = n} := by
  have h : e1728 = e1728 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1729 := tape.bill axis 1008296 779537 (P m1728.1) 273 958556 0xaad6b5aaaaad6dad6bdb6db5aaaaaad6db6d6aaad6b6b5ad55556b5b5ad6aaaab5adb6b5aaaaad6b6db6b55555ad6db6d6aaaab5adb6daf5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1729 : {n : Nat // e1729 = n} := by
  have h : e1729 = e1729 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1730 := tape.bill axis 1008296 958556 (P m1729.1) 268 896165 0x6dad6aaad6db6d6b556b5b6d6b55555ad6b5aaaaad6db6d6b556b5b4d6b5556a6db6dadad555adb6dad6abeaaaaaab6aab555b5555555aaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1730 : {n : Nat // e1730 = n} := by
  have h : e1730 = e1730 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1731 := tape.bill axis 1008296 896165 (P m1730.1) 258 701923 0x55555aaad5556d556aaab6aaadaaad5556aaaaaab5555abaab5ad6aab5aaab5ad6aab5aaab5ad6ab5ad6aad6b5aaab55555ad6aaad6b5aaadb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1731 : {n : Nat // e1731 = n} := by
  have h : e1731 = e1731 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1732 := tape.bill axis 1008296 701923 (P m1731.1) 270 502693 0xaab5ad6abdaaad5aaad556aab56aab555ad56ad556aab5aaad5556d556b555aaad6aab56aadad56b7db5ad56db6db6dad555ad6db76e9d75556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1732 : {n : Nat // e1732 = n} := by
  have h : e1732 = e1732 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1733 := tape.bill axis 1008296 502693 (P m1732.1) 296 392089 0x52db6edb6b5aab5a9b6edb6b5aab5adb6db6d6b556b5b6db6ad6d36ddbb76edb6dad555ad6db4ddb76eddbb5ad55ad5ad6db76edddddbb76b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1733 : {n : Nat // e1733 = n} := by
  have h : e1733 = e1733 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1734 := tape.bill axis 1008296 392089 (P m1733.1) 280 996902 0xaaaad6db6ddbb76edbafb7bef6f7755ad6db76dfbbfdefbdf55555555556daaaaaaaaaaaaaaaaaaaaaaaadb6d6aaaaaaaaaaaaaaaaaaaaaab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1734 : {n : Nat // e1734 = n} := by
  have h : e1734 = e1734 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1735 := tape.bill axis 1008296 996902 (P m1734.1) 253 712248 0xd6aaaaaaaaaaaaaaaaaaaaaaab6daaaaaaaaaaaaaaaaaaaaaaaad6db6aaaaaaaaaaaaafbdfaaaaaaaaaab56b5b5adb6db6d696b556aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1735 : {n : Nat // e1735 = n} := by
  have h : e1735 = e1735 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1736 := tape.bill axis 1008296 712248 (P m1735.1) 269 714995 0xaad6d6b6dadb6b6dad2ad55555555555556aad6d6b6db6db5b6d6aad55555555555556b6b5b6db6db6cb6d6ad6b6dadb6b5ab555555555556b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1736 : {n : Nat // e1736 = n} := by
  have h : e1736 = e1736 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1737 := tape.bill axis 1008296 714995 (P m1736.1) 267 992388 0xb5b6db5adad55aaaaaaaaad6ad6b6db6db5adad55555555555ad5adb6db6db5ab5aab555555555aab5b6d6db7dfedaaaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1737 : {n : Nat // e1737 = n} := by
  have h : e1737 = e1737 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1738 := tape.bill axis 1008296 992388 (P m1737.1) 245 838394 0xaaaaaaaaaaaaaad555555aaaaaaaaaaaaaaaaaaad5555555555555aaaaaab6aadeaad6d5555556b555555ad6aaaaab52aaaaaad6d5555556daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1738 : {n : Nat // e1738 = n} := by
  have h : e1738 = e1738 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1739 := tape.bill axis 1008296 838394 (P m1738.1) 134 16891 0xaaaaadb5aaaaaad6b555555ad6b55555ad6b55577bcf776deef5aad true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1739 : {n : Nat // e1739 = n} := by
  have h : e1739 = e1739 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f331 := Tape.Logged.note
  (Tape.paid_next m1725.2 (by decide +kernel)
  (Tape.paid_next m1726.2 (by decide +kernel)
  (Tape.paid_next m1727.2 (by decide +kernel)
  (Tape.paid_next m1728.2 (by decide +kernel)
  (Tape.paid_next m1729.2 (by decide +kernel)
  (Tape.paid_next m1730.2 (by decide +kernel)
  (Tape.paid_next m1731.2 (by decide +kernel)
  (Tape.paid_next m1732.2 (by decide +kernel)
  (Tape.paid_next m1733.2 (by decide +kernel)
  (Tape.paid_next m1734.2 (by decide +kernel)
  (Tape.paid_next m1735.2 (by decide +kernel)
  (Tape.paid_next m1736.2 (by decide +kernel)
  (Tape.paid_next m1737.2 (by decide +kernel)
  (Tape.paid_next m1738.2 (by decide +kernel)
  (Tape.paid_stop m1739.2 (by decide +kernel))))))))))))))))

def e1740 := tape.bill axis 1008296 16891 (sectionQ pool 6151 4) 251 851229 0xffdaaaaaaaaaaaaaaaaaaaaaad6b6db6b5555555555555555555555ad6db6d6aaaaaaaaaaaaaaaaaaaaab5adb6dad5555555555555555555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1740 : {n : Nat // e1740 = n} := by
  have h : e1740 = e1740 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1741 := tape.bill axis 1008296 851229 (P m1740.1) 231 675498 0x5adb6dad5ad5560000003555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf6db5ad5ad5aaaaaaaaaaaaa2aab56 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1741 : {n : Nat // e1741 = n} := by
  have h : e1741 = e1741 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1742 := tape.bill axis 1008296 675498 (P m1741.1) 266 785501 0x5adad6db6db6db5b6d6b6b556aaaaaaaaaaaaaaad6ad6db5b6d6db6db6b56b56b555555555555555555ab5adad6fd555555555556b5b6d6b56a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1742 : {n : Nat // e1742 = n} := by
  have h : e1742 = e1742 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1743 := tape.bill axis 1008296 785501 (P m1742.1) 254 980959 0x55555555556b5b5adb6b5aab555555555556b6dadb6dad55555555555556b6b5b6db5aab555555555556b56fd5555aaaaaaaaaad5555555556a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1743 : {n : Nat // e1743 = n} := by
  have h : e1743 = e1743 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1744 := tape.bill axis 1008296 980959 (P m1743.1) 247 641198 0x555555555aaaaaaaaaab5555555555aaaaaaaaaaaaaaaaaaaaad5555555555b6aaaa9aab555555555ad6d6db6db6db6d6b56aaaaaaaaab556b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1744 : {n : Nat // e1744 = n} := by
  have h : e1744 = e1744 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1745 := tape.bill axis 1008296 641198 (P m1744.1) 265 822159 0xb5b6db6dadb6b556aaaaaaaab5ab5adadb6db6d6b6b5ab5555555555abeab5b6b5aaaaaab5ad6b555555556db6aaaaaaaab5ad6b55555556b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1745 : {n : Nat // e1745 = n} := by
  have h : e1745 = e1745 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1746 := tape.bill axis 1008296 822159 (P m1745.1) 267 628027 0x5b5aaaaaaab5ad6aaaaaaaaab5ad6aaaaaaaaf6db5b6d6b56aaaaaaad6ad6db6db6dad5ad5555555adad6db6db6b5a95aaaaaab5ab5adb6db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1746 : {n : Nat // e1746 = n} := by
  have h : e1746 = e1746 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1747 := tape.bill axis 1008296 628027 (P m1746.1) 251 958065 0xb6b5aab55555556b6b5b6f555555aaaaaad555555aaaaaab555555b555555b555555b555555aaaaaaaaaaaaaad555555b6aaaadf56aaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1747 : {n : Nat // e1747 = n} := by
  have h : e1747 = e1747 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1748 := tape.bill axis 1008296 958065 (P m1747.1) 246 843871 0x56aaaaaaaaaab6aaaab555555aaaaab6aaaab6aaaaad55555b555555555556d5555daaaaab5b55555ad55555aaaaaab5aaaaab5aaaaab5aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1748 : {n : Nat // e1748 = n} := by
  have h : e1748 = e1748 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1749 := tape.bill axis 1008296 843871 (P m1748.1) 272 10369 0x5ad6aaaaad6aaaab6daaaaad6daaaaf556b6db6b555555a9b6b6db6b55555ad6db6d6aaaab5adb6b6dad6aaaab5adb6b5b5ad55556b6db6b5b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1749 : {n : Nat // e1749 = n} := by
  have h : e1749 = e1749 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1750 := tape.bill axis 1008296 10369 (P m1749.1) 280 686639 0xb6b4aaaaad4d6b6db6db5adad555554b6db6db6ddb5ad4aaab556b6db6db6db6bad55556b56b6db6db6dbeaaad6b6dad6aaaab5adb56b5554b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1750 : {n : Nat // e1750 = n} := by
  have h : e1750 = e1750 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1751 := tape.bill axis 1008296 686639 (P m1750.1) 274 572781 0x9b6b555555adb5ab5aab5adb6b5aaaaad6b6db6b55555aeb5adad6db5ad55556b5b6db65ad55555636db6d36d6aaaab5adb6dbb6b5aaaaad6b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1751 : {n : Nat // e1751 = n} := by
  have h : e1751 = e1751 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1752 := tape.bill axis 1008296 572781 (P m1751.1) 37 8926 0x6db6dad6af75eed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1752 : {n : Nat // e1752 = n} := by
  have h : e1752 = e1752 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f332 := Tape.Logged.note
  (Tape.paid_next m1740.2 (by decide +kernel)
  (Tape.paid_next m1741.2 (by decide +kernel)
  (Tape.paid_next m1742.2 (by decide +kernel)
  (Tape.paid_next m1743.2 (by decide +kernel)
  (Tape.paid_next m1744.2 (by decide +kernel)
  (Tape.paid_next m1745.2 (by decide +kernel)
  (Tape.paid_next m1746.2 (by decide +kernel)
  (Tape.paid_next m1747.2 (by decide +kernel)
  (Tape.paid_next m1748.2 (by decide +kernel)
  (Tape.paid_next m1749.2 (by decide +kernel)
  (Tape.paid_next m1750.2 (by decide +kernel)
  (Tape.paid_next m1751.2 (by decide +kernel)
  (Tape.paid_stop m1752.2 (by decide +kernel))))))))))))))

def e1753 := tape.bill axis 1008296 8926 (sectionQ pool 6155 4) 264 521303 0x555555555555556aad55aaaaab555555556ab555556d55556d555db6d6b5ad6b556b6d556b6d6aad6b5ad55b6daaad6dad55ad6b5aadb6daaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1753 : {n : Nat // e1753 = n} := by
  have h : e1753 = e1753 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1754 := tape.bill axis 1008296 521303 (P m1753.1) 298 353168 0xb4ddb6d56ab6db6edd6baaab5bb76d6b556b5bb75d75556b6dd3aeaaad4b6db6afbb76db6d6aaad6db6ddbb6eddbb7b6eddb6d6b556b5b69b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1754 : {n : Nat // e1754 = n} := by
  have h : e1754 = e1754 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1755 := tape.bill axis 1008296 353168 (P m1754.1) 282 847933 0x3b76f7776eddb6db5aaabdaaadb6dad56a6dad6aaad6ed6aad6b76db5aad6dbb75d56b6dad6aaad77d5555aaaaaaaaab6aaadaaab6aaadaaab6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1755 : {n : Nat // e1755 = n} := by
  have h : e1755 = e1755 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1756 := tape.bill axis 1008296 847933 (P m1755.1) 277 768920 0xaad5555555b5557fdb6ebaaab5addb5ad56db6ddb6aad6b6db6b5556a6ddbaebaab5addbaeaed555b556b556d555aab6aaad55aab5555aab556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1756 : {n : Nat // e1756 = n} := by
  have h : e1756 = e1756 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1757 := tape.bill axis 1008296 768920 (P m1756.1) 296 341942 0xaad55ad6bedb6d6b5ad4aab6db75d4b5bb555b4d352d6b6db556b5ad56b69db5bddd75aab5ad36dbdbdbdbb6dad75556b6ddbbb76eddb6b56b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1757 : {n : Nat // e1757 = n} := by
  have h : e1757 = e1757 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1758 := tape.bill axis 1008296 341942 (P m1757.1) 309 376052 0xadb6b74eeeeb5bb6db6b5aadad6edddddd1bb76db5a56b5b4ddbb77776addb6d35aaab5a7dbb76b5ad6db6ddbb6b5556b76eddbb76b5556dbdb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1758 : {n : Nat // e1758 = n} := by
  have h : e1758 = e1758 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1759 := tape.bill axis 1008296 376052 (P m1758.1) 300 434755 0x5bb76ed6b5adb6dabb6d56db6ebaeb5b6edad56b76daaa5b6dd755b6db5d56a6ddbad4d75d6b4d37556b536edad56a74ebad6b53b75d6a5a9db false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1759 : {n : Nat // e1759 = n} := by
  have h : e1759 = e1759 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1760 := tape.bill axis 1008296 434755 (P m1759.1) 306 858465 0xaeb5add3b77d55ad376eed6ab5ba74eddad75addbb76ebaab6db76edad56b6dbaf6e9dbaaab5addbb75aaadb6eddddb6aab6db7576eeeaad36d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1760 : {n : Nat // e1760 = n} := by
  have h : e1760 = e1760 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1761 := tape.bill axis 1008296 858465 (P m1760.1) 207 4679 0xe95bb5dddbb76db6d6b5adb6dbdbddeef6ddad6aaad6eddbbbbbbb66dad55b7bbf76b5edc true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1761 : {n : Nat // e1761 = n} := by
  have h : e1761 = e1761 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f333 := Tape.Logged.note
  (Tape.paid_next m1753.2 (by decide +kernel)
  (Tape.paid_next m1754.2 (by decide +kernel)
  (Tape.paid_next m1755.2 (by decide +kernel)
  (Tape.paid_next m1756.2 (by decide +kernel)
  (Tape.paid_next m1757.2 (by decide +kernel)
  (Tape.paid_next m1758.2 (by decide +kernel)
  (Tape.paid_next m1759.2 (by decide +kernel)
  (Tape.paid_next m1760.2 (by decide +kernel)
  (Tape.paid_stop m1761.2 (by decide +kernel))))))))))

def e1762 := tape.bill axis 1008296 4679 (sectionQ pool 6159 14) 315 28737 0x4ef754bbb5aedad5ba6ad6d5b5b7bb5adbaeb6ed6ddd6975dad6d6dbadb6bb5aed4bab6eabed6b5bb7bbbabb6b5ad6ededef7bb4dad6eddbdde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1762 : {n : Nat // e1762 = n} := by
  have h : e1762 = e1762 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1763 := tape.bill axis 1008296 28737 (P m1762.1) 312 537532 0xfd776baedab5edadbb6ad76d6ddb56a6ab5b57ab6db6aadb6aadb6aada55b6d56daafe9bb7b775adbb7b7776baa76f6eddadbb5b76eddbf56d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1763 : {n : Nat // e1763 = n} := by
  have h : e1763 = e1763 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1764 := tape.bill axis 1008296 537532 (P m1763.1) 316 584456 0x96ed6d5b5b56ad5daed77574b6b7edd5ddddb6b5ad6f77bdeef6f76f75ad6deddddcd74ddd49a5dad375b6d74db754dab6dad6df6d3b75ad75d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1764 : {n : Nat // e1764 = n} := by
  have h : e1764 = e1764 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1765 := tape.bill axis 1008296 584456 (P m1764.1) 322 225768 0xdddef6edddbb5ad76ef77bbddd5bdef6eead76f6ad77775b5bbb76d6f6aed6bb76b7fd6daab6d556db6aaab6db555556db77775d6b6f7767a77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1765 : {n : Nat // e1765 = n} := by
  have h : e1765 = e1765 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1766 := tape.bill axis 1008296 225768 (P m1765.1) 319 766244 0xbb5addbdddddd6b5dbdf7ab56d76b7576b75dd6ed76babbadd5d7ddbddbdd6b6f6eddf76edb6b5ad6eef77bbddad5abb574d6daddab6b76aed6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1766 : {n : Nat // e1766 = n} := by
  have h : e1766 = e1766 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1767 := tape.bill axis 1008296 766244 (P m1766.1) 326 3735 0x76adaeeeb777766d2b75ad75deeef7dbbb7776b5d7aedeadbadbbb576ead7b6bb6edaf76add6dd55d76f6eeededb5ad77bbef6e9ad76eddeed9 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1767 : {n : Nat // e1767 = n} := by
  have h : e1767 = e1767 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1768 := tape.bill axis 1008296 3735 (P m1767.1) 320 961362 0x5bdff6ddbaeaafd3df7bdefdf7dfbefdddefbef7dedf6d5b6b6d5aef6f7def7f77def7dfdfddefefdf555555555555aaaaaaaaaaaaaaaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1768 : {n : Nat // e1768 = n} := by
  have h : e1768 = e1768 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1769 := tape.bill axis 1008296 961362 (P m1768.1) 257 799839 0xaaaaaaaaaaaab6dad55555555555555555555555555555556b5aaaaaaaaaaaaabdf7deed6b6b6ddeaaaaaab5ad6aaaaaaad6dad7f6aaaaaaad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1769 : {n : Nat // e1769 = n} := by
  have h : e1769 = e1769 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1770 := tape.bill axis 1008296 799839 (P m1769.1) 170 7616 0x6b5b6db5ab5aaaabf5ddddf7df7bbdf7ddedf7ef7bdd7bdfbdad75d5f7d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1770 : {n : Nat // e1770 = n} := by
  have h : e1770 = e1770 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f334 := Tape.Logged.note
  (Tape.paid_next m1762.2 (by decide +kernel)
  (Tape.paid_next m1763.2 (by decide +kernel)
  (Tape.paid_next m1764.2 (by decide +kernel)
  (Tape.paid_next m1765.2 (by decide +kernel)
  (Tape.paid_next m1766.2 (by decide +kernel)
  (Tape.paid_next m1767.2 (by decide +kernel)
  (Tape.paid_next m1768.2 (by decide +kernel)
  (Tape.paid_next m1769.2 (by decide +kernel)
  (Tape.paid_stop m1770.2 (by decide +kernel))))))))))

def e1771 := tape.bill axis 1008296 7616 (sectionQ pool 6173 4) 310 826888 0xeddddbb5aaaaadb5bb5b7b7b76db5ad4b6db6fd6b555b5aadb5aad6b5ad6b5adb556dfb6f6f6f67bbb3bbad6aa96b6b5bb7577776eddb6da5b6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1771 : {n : Nat // e1771 = n} := by
  have h : e1771 = e1771 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1772 := tape.bill axis 1008296 826888 (P m1771.1) 304 417780 0xedad6b536ea5ad6a6dd6b5adb76eb5fb5adb6dbb7777776eddb6d6b556b5b69b74ecae96d56b5ad6b55b5aad6b5b6d56b5adfdb4ddbb76eeb5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1772 : {n : Nat // e1772 = n} := by
  have h : e1772 = e1772 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1773 := tape.bill axis 1008296 417780 (P m1772.1) 304 405882 0x6b5b6ddbbbaebaab5ada76beedb376b5aab5adb6dbb7575776e9dbb75d757356daad6b55b55ad6b5b55ad6b5ad7d4addbb75d55b6dbb76ebaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1773 : {n : Nat // e1773 = n} := by
  have h : e1773 = e1773 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1774 := tape.bill axis 1008296 405882 (P m1773.1) 304 445437 0xb5ba76edd5576f6f6f4eddb5d555ad6e95dddddbbad6aad7b5ab5aab556b5b55aab556b5b5adf6edd55ad6db5ad6b5ba75d755b6db6daf6dd75 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1774 : {n : Nat // e1774 = n} := by
  have h : e1774 = e1774 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1775 := tape.bill axis 1008296 445437 (P m1774.1) 308 356187 0xad6d36eb5ad6d36eb555b6dbb75b77abd3dbdbb76ebaaab5bb76eeeeeaddbb76ebcd6b5ad6b5ad6b55ad755b69aadb6dfad6b76eddab56ed55a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1775 : {n : Nat // e1775 = n} := by
  have h : e1775 = e1775 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1776 := tape.bill axis 1008296 356187 (P m1775.1) 309 486564 0xd4dbb7777776ed6b7dadad6ad6b56b5b5adaad6ad6aabd6db5aadb6dbb556dbb75d6b5bb75d6df5ad6b5b6ddbb7777777375d7556b5bb76afae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1776 : {n : Nat // e1776 = n} := by
  have h : e1776 = e1776 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1777 := tape.bill axis 1008296 486564 (P m1776.1) 295 419897 0xb5adb5d6b76daadb76d5536d4ab7adb76edad556db6e9dad6ab6db7776ebeb555b55aaab556ab6ab6ab6aaedaab4dbb75d4b6ddbad6b5bb76d6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1777 : {n : Nat // e1777 = n} := by
  have h : e1777 = e1777 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1778 := tape.bill axis 1008296 419897 (P m1777.1) 308 587858 0xb5f76dd6b5addbbbbbbb76edb6b5ad6b6dbbedab5ad6b6d6adb6d56ed75ad6b56b5556b7b7b76ed75d6b5bb7777776db6df5a5acad6ad6ad6ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1778 : {n : Nat // e1778 = n} := by
  have h : e1778 = e1778 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1779 := tape.bill axis 1008296 587858 (P m1778.1) 222 17939 0xb5b6d6b6b5bbb7b5ad6b5bb56eddad56dbb7776eaaab6ad5aad6d5ab56ab5b56ad6feedef6d7aabdeafb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1779 : {n : Nat // e1779 = n} := by
  have h : e1779 = e1779 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f335 := Tape.Logged.note
  (Tape.paid_next m1771.2 (by decide +kernel)
  (Tape.paid_next m1772.2 (by decide +kernel)
  (Tape.paid_next m1773.2 (by decide +kernel)
  (Tape.paid_next m1774.2 (by decide +kernel)
  (Tape.paid_next m1775.2 (by decide +kernel)
  (Tape.paid_next m1776.2 (by decide +kernel)
  (Tape.paid_next m1777.2 (by decide +kernel)
  (Tape.paid_next m1778.2 (by decide +kernel)
  (Tape.paid_stop m1779.2 (by decide +kernel))))))))))

def e1780 := tape.bill axis 1008296 17939 (sectionQ pool 6177 6) 197 957597 0x7c0003fffffffffffffffeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555aaaaaaaaaaaaaaadaaaaaaadaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1780 : {n : Nat // e1780 = n} := by
  have h : e1780 = e1780 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1781 := tape.bill axis 1008296 957597 (P m1780.1) 244 618100 0xb6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6d5555555555555555aaaaaaab6aaaaaaab6d5555555b555555556d5555555b5aaaaaaab5aaaaaafd5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1781 : {n : Nat // e1781 = n} := by
  have h : e1781 = e1781 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1782 := tape.bill axis 1008296 618100 (P m1781.1) 272 641262 0xadb6dad555ad6db5ad5555b6d6b555555adb6dad555ad6db5ad555adb6b5aaaaaad6db6d6b556b5b6d6b556aad6b6dad6aaad6db6db6dad555a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1782 : {n : Nat // e1782 = n} := by
  have h : e1782 = e1782 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1783 := tape.bill axis 1008296 641262 (P m1782.1) 283 576656 0x9b6dad2aaaab5b6db5ad55ad6db5b6d69556b5b6d6db5ad555ada6b6dad6aaad6db6db6b5aaab5b6d6db6d6aaa969a5b6db596b6db75d75adb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1783 : {n : Nat // e1783 = n} := by
  have h : e1783 = e1783 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1784 := tape.bill axis 1008296 576656 (P m1783.1) 284 479549 0x4ebaad6db6d6aaad6db6aaad6edb6b4ad6db6d7555b6db6daaad6dbb6b5ad4db6d6b556b5bb6b5ad6b6db6b5556a69db5aaadb6db6aaad6db4d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1784 : {n : Nat // e1784 = n} := by
  have h : e1784 = e1784 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1785 := tape.bill axis 1008296 479549 (P m1784.1) 297 981681 0xbaeaad6b76edd7555b6ddb6d6b5adb6db6db5ad6b6db6db55ad6ddd6b5ad6edad6b5b6eddbaeab4db56ed755ad4e9ad6ab5bb76eb55a6d3b76e false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1785 : {n : Nat // e1785 = n} := by
  have h : e1785 = e1785 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1786 := tape.bill axis 1008296 981681 (P m1785.1) 308 283205 0xd56a53b6ed6ab5b6eddbb5aa96eddbaeab5b6a9dbb5ad6b5bb76edd55adb776edb55addbbbdab5ad6a74f4eddbb5ad6a7b56eb6deddbbbbaeb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1786 : {n : Nat // e1786 = n} := by
  have h : e1786 = e1786 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1787 := tape.bill axis 1008296 283205 (P m1786.1) 317 266678 0x56eddb5bdd3aeab5bb7776adb6bad6b5bbbb76eedd6b5bb7b775776db5ad6b76f6f6f4db6d6db6ddeef7ab76d5755addbbbbbbb7776b55addbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1787 : {n : Nat // e1787 = n} := by
  have h : e1787 = e1787 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1788 := tape.bill axis 1008296 266678 (P m1787.1) 324 667525 0xbb3bbbbb3b752d6eddbddeeddbb5b7dd6b6eddbdbbad6bb76edeebad6bbbb776eb5aef7576ed6b5bdddeeecd6adeddab775d6b6f756f6dd75ad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1788 : {n : Nat // e1788 = n} := by
  have h : e1788 = e1788 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1789 := tape.bill axis 1008296 667525 (P m1788.1) 322 228780 0x6deddddd6abb5b76f6dd75ad77bbabb6d6b5aeeeeeeddb5addb6f7b7766aaddd9bb6d6d6eeeedb55bb7bbd6db6addbdddd5b6adedeef7775ad7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1789 : {n : Nat // e1789 = n} := by
  have h : e1789 = e1789 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1790 := tape.bill axis 1008296 228780 (P m1789.1) 319 432535 0x5bdbeddedd6b6f7777bbbb6b5bbddddd37b56edeefbddd6b5eddbbbd3b6edad56fdbbb6db5557776db55bbb6d57776d55db6adbb6adddab6da5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1790 : {n : Nat // e1790 = n} := by
  have h : e1790 = e1790 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1791 := tape.bill axis 1008296 432535 (P m1790.1) 321 195895 0x5b6b6edaddb56daedb5b6d776adb576b6d5bdaed5bb556bef7776bb76f76b5dbbbddb6bbeedeebb5bdeeeeed76edf76d5d777ddbadbbbeeddd6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1791 : {n : Nat // e1791 = n} := by
  have h : e1791 = e1791 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1792 := tape.bill axis 1008296 195895 (P m1791.1) 153 5197 0x2f6eef6d5bb7767b6adaedddeedd76eef7bb6ed7aabdd6b777bdd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1792 : {n : Nat // e1792 = n} := by
  have h : e1792 = e1792 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f336 := Tape.Logged.note
  (Tape.paid_next m1780.2 (by decide +kernel)
  (Tape.paid_next m1781.2 (by decide +kernel)
  (Tape.paid_next m1782.2 (by decide +kernel)
  (Tape.paid_next m1783.2 (by decide +kernel)
  (Tape.paid_next m1784.2 (by decide +kernel)
  (Tape.paid_next m1785.2 (by decide +kernel)
  (Tape.paid_next m1786.2 (by decide +kernel)
  (Tape.paid_next m1787.2 (by decide +kernel)
  (Tape.paid_next m1788.2 (by decide +kernel)
  (Tape.paid_next m1789.2 (by decide +kernel)
  (Tape.paid_next m1790.2 (by decide +kernel)
  (Tape.paid_next m1791.2 (by decide +kernel)
  (Tape.paid_stop m1792.2 (by decide +kernel))))))))))))))

def e1793 := tape.bill axis 1008296 5197 (sectionQ pool 6183 3) 310 228063 0x6daeb5bdbbb5ad6b76ef6db56b76addab556edd33775aefedb556d56d55a55b55b55b55b55b55b56d5b6bdb6edd75ad6ededef77b777bdbdad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1793 : {n : Nat // e1793 = n} := by
  have h : e1793 = e1793 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1794 := tape.bill axis 1008296 228063 (P m1793.1) 321 31919 0x5ad6edddddddddeeed5addeeeeeddb6b5ad6eddddbdbb6dad6b5bddedeef76eeeb5bb76dd6b6edd9ed6b5b76f6ed6bad7776ed75ad7776f75aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1794 : {n : Nat // e1794 = n} := by
  have h : e1794 = e1794 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1795 := tape.bill axis 1008296 31919 (P m1794.1) 315 337480 0x5eed75aeddbdddad5bb7b776d6d6f6edddaad6adddb6b6badbadbb6ad6dd6a6d6bb576ad76eb6edad76deaa7f6b5a776b5dabb5d69edaeddab6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1795 : {n : Nat // e1795 = n} := by
  have h : e1795 = e1795 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1796 := tape.bill axis 1008296 337480 (P m1795.1) 333 387913 0xb56f6d6adedad57776eeb6db6dddeef77bbbbbbb76ea5bdbb77bdef7b7b6db755bdba74f6dbb6db7b76f77776dbad6b69bd6f7bbbbb5ad6afea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1796 : {n : Nat // e1796 = n} := by
  have h : e1796 = e1796 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1797 := tape.bill axis 1008296 387913 (P m1796.1) 322 187741 0xed6b6eddb5adbb76eb5aeddbb6b5b6eeb5dbdb75fadab56b6bb5ab6b6daed6db6dd56b6dd5adde5addbdbdef7defbbee9d9dd755ad5bdbdb7bd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1797 : {n : Nat // e1797 = n} := by
  have h : e1797 = e1797 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1798 := tape.bill axis 1008296 187741 (P m1797.1) 326 628416 0xbdbddbb6abb5edab7b576dadeeeed75b76f776d6b77b775adbb76ed5ed6ddaadbadbb6eb6eb56eed2dbadadbad76ddeddddbbaeb5addbdbdf6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1798 : {n : Nat // e1798 = n} := by
  have h : e1798 = e1798 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1799 := tape.bill axis 1008296 628416 (P m1798.1) 325 593729 0xededf6eddbb76b5ad6f6eabddadbdbbbddb4d5bb7bdf776b56edaeed9d6da76f6f6d76eed5bab76d76cdd6dddd6d76f76b6edad6ed5b6d55b6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1799 : {n : Nat // e1799 = n} := by
  have h : e1799 = e1799 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1800 := tape.bill axis 1008296 593729 (P m1799.1) 321 765536 0xb555b6daaaaaadb6db6aeeeb5bb7bbdbb67aeb5d77bbbbbb75d6baeb7bdedd577696dddbad7696d2ad76cbb5b75af6d6d75f7bdbddef6eebaed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1800 : {n : Nat // e1800 = n} := by
  have h : e1800 = e1800 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1801 := tape.bill axis 1008296 765536 (P m1800.1) 339 602535 0xdbb77def6f6bdeddd75aebd7777baadd6ddbb77bdeeeeef776ceb5d7b7adefb6bbdddd5ed757cb5dab66d6eedd976eef776d6ddbedddad75dbe false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1801 : {n : Nat // e1801 = n} := by
  have h : e1801 = e1801 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1802 := tape.bill axis 1008296 602535 (P m1801.1) 330 500059 0xed7757574b6b4b6adb6db6db6ebbabaaf7b9beef776edb56eef776f6dbdddab5bdbbdeed6dbeb5dbbbdddadbb7bbb6d5aeeedddb5b7b7a7abf6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1802 : {n : Nat // e1802 = n} := by
  have h : e1802 = e1802 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1803 := tape.bill axis 1008296 500059 (P m1802.1) 320 165669 0x6d56db6ab6db55ddb5b76d5b6d2daeed6d767777b7b7776dbb76fb7776f6dbd75ad6b7d55b6db6d76edaadb6d5b76d6dddabebaeef75eeeedd3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1803 : {n : Nat // e1803 = n} := by
  have h : e1803 = e1803 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1804 := tape.bill axis 1008296 165669 (P m1803.1) 128 164310 0x2edad6f7777dbdbb6dadbb7bb7def7ddf6badbbab54d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1804 : {n : Nat // e1804 = n} := by
  have h : e1804 = e1804 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f337 := Tape.Logged.note
  (Tape.paid_next m1793.2 (by decide +kernel)
  (Tape.paid_next m1794.2 (by decide +kernel)
  (Tape.paid_next m1795.2 (by decide +kernel)
  (Tape.paid_next m1796.2 (by decide +kernel)
  (Tape.paid_next m1797.2 (by decide +kernel)
  (Tape.paid_next m1798.2 (by decide +kernel)
  (Tape.paid_next m1799.2 (by decide +kernel)
  (Tape.paid_next m1800.2 (by decide +kernel)
  (Tape.paid_next m1801.2 (by decide +kernel)
  (Tape.paid_next m1802.2 (by decide +kernel)
  (Tape.paid_next m1803.2 (by decide +kernel)
  (Tape.paid_stop m1804.2 (by decide +kernel)))))))))))))

def e1805 := tape.bill axis 1008296 164310 (sectionQ pool 6186 3) 284 606944 0xdbefbdf75f5555556b56b5b6db6db6d6b56b555555555ad6db6db6db6d6d6b555555555ad6d6b6db6db5b5ad552aaa2aab5b5adb6db6d96dad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1805 : {n : Nat // e1805 = n} := by
  have h : e1805 = e1805 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1806 := tape.bill axis 1008296 606944 (P m1805.1) 267 788558 0xad555555554b5b6c6db6db6b6b5aab5555556aac6b6b6db6db6d6d6b555f55555b6aaaaab5ad6aaaab5ad6aaaab5ad6b55555ad6b55555ad6b5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1806 : {n : Nat // e1806 = n} := by
  have h : e1806 = e1806 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1807 := tape.bill axis 1008296 788558 (P m1806.1) 266 596338 0xaaaaad6b5aaaaad6b5ad55556b5ad55556b5ad555556b6db55555556b5ad55556b5ad6aaaab5b6dbda9b6b6db6b556aad6b6dadb6b5ab5aab5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1807 : {n : Nat // e1807 = n} := by
  have h : e1807 = e1807 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1808 := tape.bill axis 1008296 596338 (P m1807.1) 282 442237 0x6d6db6d6b6b55555ad6db6d6d6955555ac6db6db6b5aaaaad6b6b6db6b56b55555ad6db6db6b5aaaaad6ad6db6db6b5aaaabeeddb76eddbb5ae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1808 : {n : Nat // e1808 = n} := by
  have h : e1808 = e1808 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1809 := tape.bill axis 1008296 442237 (P m1808.1) 294 427545 0x56aaaaa5adb6db6ddbb76ed6bb5ad55556b5b69a6d3b77776eddbb5aaaaaad696b6db6db76eddbb6dbb5aaaaaad6db5b4da76ddbb76ed75dad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1809 : {n : Nat // e1809 = n} := by
  have h : e1809 = e1809 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1810 := tape.bill axis 1008296 427545 (P m1809.1) 260 785097 0xaaaab5b6f5556d55555aaaaab6aaaab6aaaaad556d56aaad556d56aab5556aab6aab5556ab55556aab5556aab55ab555aaadaab6b55beda76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1810 : {n : Nat // e1810 = n} := by
  have h : e1810 = e1810 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1811 := tape.bill axis 1008296 785097 (P m1810.1) 300 621616 0xdbab5aaab5b6db76eddbb5ad55ad6db6ddbb76ed6baab5adb4eddab76db6d6b556b5b4db76eddbb5aead555adb76eeddbb76b5aab5adb6b76f5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1811 : {n : Nat // e1811 = n} := by
  have h : e1811 = e1811 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1812 := tape.bill axis 1008296 621616 (P m1811.1) 282 353048 0xad6b5ad56b5aad6daad6b5ad6b5ad6b5ad6b5ad56b6d6ab6d6aadb6d556dad6b5ad6b5ad6ab5b6daab5b6b5ad6b5ad6aeb5adb6dbb56eddad6a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1812 : {n : Nat // e1812 = n} := by
  have h : e1812 = e1812 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1813 := tape.bill axis 1008296 353048 (P m1812.1) 304 429865 0xad6b6dbb76f775776ad6baaab5b6db56eddbb5ad555adaddbdbddeeaeddad6aaad6db6ddab76f6edb6baaaa5bdad6b5addaaebaa9b6db76eaad false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1813 : {n : Nat // e1813 = n} := by
  have h : e1813 = e1813 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1814 := tape.bill axis 1008296 429865 (P m1813.1) 310 289584 0x1b6edbb5ad4b76ebad56b6ddbb75556dbb76d6b5addbb76eaaad6edb6b5ad6db6eddbb57dba77bbdbdadbdbb75d7556b53dab777bb76edb6dae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1814 : {n : Nat // e1814 = n} := by
  have h : e1814 = e1814 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1815 := tape.bill axis 1008296 289584 (P m1814.1) 298 348226 0x2aab5bb76eeeeeeddb4db5aaab5addbbddeef77bbddd9dbb76bad6b6db6eddd5f5bb6d5adbadb4ead6dad6dd6addb56a6eb5b75aa74d5bd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1815 : {n : Nat // e1815 = n} := by
  have h : e1815 = e1815 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f338 := Tape.Logged.note
  (Tape.paid_next m1805.2 (by decide +kernel)
  (Tape.paid_next m1806.2 (by decide +kernel)
  (Tape.paid_next m1807.2 (by decide +kernel)
  (Tape.paid_next m1808.2 (by decide +kernel)
  (Tape.paid_next m1809.2 (by decide +kernel)
  (Tape.paid_next m1810.2 (by decide +kernel)
  (Tape.paid_next m1811.2 (by decide +kernel)
  (Tape.paid_next m1812.2 (by decide +kernel)
  (Tape.paid_next m1813.2 (by decide +kernel)
  (Tape.paid_next m1814.2 (by decide +kernel)
  (Tape.paid_stop m1815.2 (by decide +kernel))))))))))))

def e1816 := tape.bill axis 1008296 348226 (sectionQ pool 6189 4) 270 752435 0xddef7ddf7bbd5555555555ad6db5adad6aaaaaaaaaaad6db5adb6b555555555556aad6b6dad6d6b555555555556b6dadb6b5ab5aaaaaaaaad55 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1816 : {n : Nat // e1816 = n} := by
  have h : e1816 = e1816 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1817 := tape.bill axis 1008296 752435 (P m1816.1) 267 1006129 0xadb6b5b6d6aad555555556b56b5b6d6db5aaaaaaaaaab7f5556b6db6b55555556b5ad6d6aaaab5adb6b5aab55555ad6d6b5b5ad55556b6b5ad6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1817 : {n : Nat // e1817 = n} := by
  have h : e1817 = e1817 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1818 := tape.bill axis 1008296 1006129 (P m1817.1) 260 771548 0x6b55555556b5b6d6b55555556b6db6b5aaaaaaab5b6d6b56b55555556b7d5555adb5aaaaaad6daaaaaaadb6dad555556b5ad55556b5ad555556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1818 : {n : Nat // e1818 = n} := by
  have h : e1818 = e1818 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1819 := tape.bill axis 1008296 771548 (P m1818.1) 161 815643 0xb5ad55556b5b6aaaaaaad6b5aaaaaad6b5aaaaad6b6dad6aaaab5ad6aafbfffffffffffffffffffffffffffffffffffffffffffffffd5556b5a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1819 : {n : Nat // e1819 = n} := by
  have h : e1819 = e1819 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1820 := tape.bill axis 1008296 815643 (P m1819.1) 270 619203 0xd555556b5ad55556b5ad555556b5ad55556b5b6aad555adb6dad555ad6db5ad55556b5b6d6b5556b6db6b5aab5adb6af5556b6db6b5aab5adb6 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1820 : {n : Nat // e1820 = n} := by
  have h : e1820 = e1820 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1821 := tape.bill axis 1008296 619203 (P m1820.1) 279 502348 0x5ad555adb6dad6aad6b6dad6aaad4db6d6aaad6b6dad6aaad6db6d6aaaaab5b6db5ad55ad4db5ad555dad6db74dbaeaaac6b6b6ddbb6d6b5556 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1821 : {n : Nat // e1821 = n} := by
  have h : e1821 = e1821 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1822 := tape.bill axis 1008296 502348 (P m1821.1) 295 458107 0x5b6db76edd75556b6dadb6db6d6b556b5a0db76ebaeaad6b4b5b69b6dad7556b5b6db6db6f6db6ddb5d755555ad6db6936b5556b5b6ddbb76ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1822 : {n : Nat // e1822 = n} := by
  have h : e1822 = e1822 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1823 := tape.bill axis 1008296 458107 (P m1822.1) 289 513585 0xb5aaab5b6db76eddab5ad552d6db6ddbaebaab556a5b6ddbb76eddad555f6dad6aab6dad6aaad6db6ebaaaa6db6daaad6b6dad6aad6b6ddbaea false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1823 : {n : Nat // e1823 = n} := by
  have h : e1823 = e1823 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1824 := tape.bill axis 1008296 513585 (P m1823.1) 303 349480 0x556b76edad6b5b6db6db556b5b6db5aaab7f6b556b5b6d6db76ed5ab777775d6aad6b6db6eddd5dbb76a9b75ad55ad6db69dbbbbabb76db6d6b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1824 : {n : Nat // e1824 = n} := by
  have h : e1824 = e1824 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1825 := tape.bill axis 1008296 349480 (P m1824.1) 312 315550 0x555a96d36ddbbbbb76edbbb36db6d6aaad6db6dd3b77756eddb6dbaeaad4b6db6db69edeef7376edb6dad6aad6b69addbadd6deddbb7776edb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1825 : {n : Nat // e1825 = n} := by
  have h : e1825 = e1825 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e1826 := tape.bill axis 1008296 315550 (P m1825.1) 48 9912 0x2aaf6deeadb6d57ff5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m1826 : {n : Nat // e1826 = n} := by
  have h : e1826 = e1826 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f339 := Tape.Logged.note
  (Tape.paid_next m1816.2 (by decide +kernel)
  (Tape.paid_next m1817.2 (by decide +kernel)
  (Tape.paid_next m1818.2 (by decide +kernel)
  (Tape.paid_next m1819.2 (by decide +kernel)
  (Tape.paid_next m1820.2 (by decide +kernel)
  (Tape.paid_next m1821.2 (by decide +kernel)
  (Tape.paid_next m1822.2 (by decide +kernel)
  (Tape.paid_next m1823.2 (by decide +kernel)
  (Tape.paid_next m1824.2 (by decide +kernel)
  (Tape.paid_next m1825.2 (by decide +kernel)
  (Tape.paid_stop m1826.2 (by decide +kernel))))))))))))

def a378 := [R m1680.1,R m1679.1,R m1678.1,R m1677.1,R m1676.1]

def b378 := (U a378).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c378 : {n : Nat // b378 = n} := by
  have h : b378 = b378 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g378 := Sparse.Dispatch.restored c378.2 (by decide +kernel)

def a379 := [R m1675.1,R m1674.1,R m1673.1,R m1672.1,R m1671.1]

def b379 := (U a379).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c379 : {n : Nat // b379 = n} := by
  have h : b379 = b379 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g379 := Sparse.Dispatch.restored c379.2 (by decide +kernel)

def a380 := [R m1694.1,R m1693.1,R m1692.1,R m1691.1]

def b380 := (U a380).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c380 : {n : Nat // b380 = n} := by
  have h : b380 = b380 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g380 := Sparse.Dispatch.restored c380.2 (by decide +kernel)

def a381 := [R m1690.1,R m1689.1,R m1688.1,R m1687.1]

def b381 := (U a381).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c381 : {n : Nat // b381 = n} := by
  have h : b381 = b381 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g381 := Sparse.Dispatch.restored c381.2 (by decide +kernel)

def a382 := [R m1686.1,R m1685.1,R m1684.1,R m1683.1]

def b382 := (U a382).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c382 : {n : Nat // b382 = n} := by
  have h : b382 = b382 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g382 := Sparse.Dispatch.restored c382.2 (by decide +kernel)

def a383 := [R m1682.1,R m1681.1,R m1711.1,R m1710.1,R m1709.1]

def b383 := (U a383).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c383 : {n : Nat // b383 = n} := by
  have h : b383 = b383 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g383 := Sparse.Dispatch.restored c383.2 (by decide +kernel)

def a384 := [R m1708.1,R m1707.1,R m1706.1,R m1705.1]

def b384 := (U a384).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c384 : {n : Nat // b384 = n} := by
  have h : b384 = b384 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g384 := Sparse.Dispatch.restored c384.2 (by decide +kernel)

def a385 := [R m1704.1,R m1703.1,R m1702.1,R m1701.1]

def b385 := (U a385).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c385 : {n : Nat // b385 = n} := by
  have h : b385 = b385 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g385 := Sparse.Dispatch.restored c385.2 (by decide +kernel)

def a386 := [R m1700.1,R m1699.1,R m1698.1,R m1697.1]

def b386 := (U a386).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c386 : {n : Nat // b386 = n} := by
  have h : b386 = b386 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g386 := Sparse.Dispatch.restored c386.2 (by decide +kernel)

def a387 := [R m1696.1,R m1695.1,R m1724.1,R m1723.1,R m1722.1]

def b387 := (U a387).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c387 : {n : Nat // b387 = n} := by
  have h : b387 = b387 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g387 := Sparse.Dispatch.restored c387.2 (by decide +kernel)

def a388 := [R m1721.1,R m1720.1,R m1719.1,R m1718.1]

def b388 := (U a388).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c388 : {n : Nat // b388 = n} := by
  have h : b388 = b388 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g388 := Sparse.Dispatch.restored c388.2 (by decide +kernel)

def a389 := [R m1717.1,R m1716.1,R m1715.1,R m1714.1]

def b389 := (U a389).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c389 : {n : Nat // b389 = n} := by
  have h : b389 = b389 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g389 := Sparse.Dispatch.restored c389.2 (by decide +kernel)

def a390 := [R m1713.1,R m1712.1,R m1739.1,R m1738.1,R m1737.1]

def b390 := (U a390).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c390 : {n : Nat // b390 = n} := by
  have h : b390 = b390 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g390 := Sparse.Dispatch.restored c390.2 (by decide +kernel)

def a391 := [R m1736.1,R m1735.1,R m1734.1,R m1733.1]

def b391 := (U a391).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c391 : {n : Nat // b391 = n} := by
  have h : b391 = b391 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g391 := Sparse.Dispatch.restored c391.2 (by decide +kernel)

def a392 := [R m1732.1,R m1731.1,R m1730.1,R m1729.1]

def b392 := (U a392).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c392 : {n : Nat // b392 = n} := by
  have h : b392 = b392 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g392 := Sparse.Dispatch.restored c392.2 (by decide +kernel)

def a393 := [R m1728.1,R m1727.1,R m1726.1,R m1725.1,R m1752.1]

def b393 := (U a393).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c393 : {n : Nat // b393 = n} := by
  have h : b393 = b393 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g393 := Sparse.Dispatch.restored c393.2 (by decide +kernel)

def a394 := [R m1751.1,R m1750.1,R m1749.1,R m1748.1]

def b394 := (U a394).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c394 : {n : Nat // b394 = n} := by
  have h : b394 = b394 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g394 := Sparse.Dispatch.restored c394.2 (by decide +kernel)

def a395 := [R m1747.1,R m1746.1,R m1745.1,R m1744.1]

def b395 := (U a395).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c395 : {n : Nat // b395 = n} := by
  have h : b395 = b395 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g395 := Sparse.Dispatch.restored c395.2 (by decide +kernel)

def a396 := [R m1743.1,R m1742.1,R m1741.1,R m1740.1]

def b396 := (U a396).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c396 : {n : Nat // b396 = n} := by
  have h : b396 = b396 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g396 := Sparse.Dispatch.restored c396.2 (by decide +kernel)

def a397 := [R m1761.1,R m1760.1,R m1759.1,R m1758.1]

def b397 := (U a397).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c397 : {n : Nat // b397 = n} := by
  have h : b397 = b397 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g397 := Sparse.Dispatch.restored c397.2 (by decide +kernel)

def a398 := [R m1757.1,R m1756.1,R m1755.1,R m1754.1]

def b398 := (U a398).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c398 : {n : Nat // b398 = n} := by
  have h : b398 = b398 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g398 := Sparse.Dispatch.restored c398.2 (by decide +kernel)

def a399 := [R m1753.1,R m1770.1,R m1769.1,R m1768.1,R m1767.1]

def b399 := (U a399).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c399 : {n : Nat // b399 = n} := by
  have h : b399 = b399 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g399 := Sparse.Dispatch.restored c399.2 (by decide +kernel)

def a400 := [R m1766.1,R m1765.1,R m1764.1,R m1763.1]

def b400 := (U a400).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c400 : {n : Nat // b400 = n} := by
  have h : b400 = b400 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g400 := Sparse.Dispatch.restored c400.2 (by decide +kernel)

def a401 := [R m1762.1,R m1779.1,R m1778.1,R m1777.1]

def b401 := (U a401).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c401 : {n : Nat // b401 = n} := by
  have h : b401 = b401 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g401 := Sparse.Dispatch.restored c401.2 (by decide +kernel)

def a402 := [R m1776.1,R m1775.1,R m1774.1,R m1773.1]

def b402 := (U a402).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c402 : {n : Nat // b402 = n} := by
  have h : b402 = b402 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g402 := Sparse.Dispatch.restored c402.2 (by decide +kernel)

def a403 := [R m1772.1,R m1771.1,R m1792.1,R m1791.1,R m1790.1]

def b403 := (U a403).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c403 : {n : Nat // b403 = n} := by
  have h : b403 = b403 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g403 := Sparse.Dispatch.restored c403.2 (by decide +kernel)

def a404 := [R m1789.1,R m1788.1,R m1787.1,R m1786.1]

def b404 := (U a404).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c404 : {n : Nat // b404 = n} := by
  have h : b404 = b404 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g404 := Sparse.Dispatch.restored c404.2 (by decide +kernel)

def a405 := [R m1785.1,R m1784.1,R m1783.1,R m1782.1]

def b405 := (U a405).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c405 : {n : Nat // b405 = n} := by
  have h : b405 = b405 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g405 := Sparse.Dispatch.restored c405.2 (by decide +kernel)

def a406 := [R m1781.1,R m1780.1,R m1804.1,R m1803.1,R m1802.1]

def b406 := (U a406).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c406 : {n : Nat // b406 = n} := by
  have h : b406 = b406 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g406 := Sparse.Dispatch.restored c406.2 (by decide +kernel)

def a407 := [R m1801.1,R m1800.1,R m1799.1,R m1798.1]

def b407 := (U a407).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c407 : {n : Nat // b407 = n} := by
  have h : b407 = b407 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g407 := Sparse.Dispatch.restored c407.2 (by decide +kernel)

def a408 := [R m1797.1,R m1796.1,R m1795.1,R m1794.1]

def b408 := (U a408).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c408 : {n : Nat // b408 = n} := by
  have h : b408 = b408 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g408 := Sparse.Dispatch.restored c408.2 (by decide +kernel)

def a409 := [R m1793.1,R m1815.1,R m1814.1,R m1813.1]

def b409 := (U a409).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c409 : {n : Nat // b409 = n} := by
  have h : b409 = b409 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g409 := Sparse.Dispatch.restored c409.2 (by decide +kernel)

def a410 := [R m1812.1,R m1811.1,R m1810.1,R m1809.1]

def b410 := (U a410).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c410 : {n : Nat // b410 = n} := by
  have h : b410 = b410 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g410 := Sparse.Dispatch.restored c410.2 (by decide +kernel)

def a411 := [R m1808.1,R m1807.1,R m1806.1,R m1805.1,R m1826.1]

def b411 := (U a411).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c411 : {n : Nat // b411 = n} := by
  have h : b411 = b411 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g411 := Sparse.Dispatch.restored c411.2 (by decide +kernel)

def a412 := [R m1825.1,R m1824.1,R m1823.1,R m1822.1]

def b412 := (U a412).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c412 : {n : Nat // b412 = n} := by
  have h : b412 = b412 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g412 := Sparse.Dispatch.restored c412.2 (by decide +kernel)

def a413 := [R m1821.1,R m1820.1,R m1819.1,R m1818.1]

def b413 := (U a413).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c413 : {n : Nat // b413 = n} := by
  have h : b413 = b413 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g413 := Sparse.Dispatch.restored c413.2 (by decide +kernel)

def a414 := [R m1817.1,R m1816.1]

def b414 := (U a414).pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def c414 : {n : Nat // b414 = n} := by
  have h : b414 = b414 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g414 := Sparse.Dispatch.restored c414.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def leg10 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f327 (Tape.Folder.link f328 f329)) (Tape.Folder.link f330 (Tape.Folder.link f331 f332))) (Tape.Folder.link (Tape.Folder.link f333 (Tape.Folder.link f334 f335)) (Tape.Folder.link (Tape.Folder.link f336 f337) (Tape.Folder.link f338 f339))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def gathered10 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g378 g379) (TotalsOf.link g380 g381)) (TotalsOf.link (TotalsOf.link g382 g383) (TotalsOf.link g384 (TotalsOf.link g385 g386)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g387 g388) (TotalsOf.link g389 g390)) (TotalsOf.link (TotalsOf.link g391 g392) (TotalsOf.link g393 (TotalsOf.link g394 g395))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g396 g397) (TotalsOf.link g398 g399)) (TotalsOf.link (TotalsOf.link g400 g401) (TotalsOf.link g402 (TotalsOf.link g403 g404)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g405 g406) (TotalsOf.link g407 (TotalsOf.link g408 g409))) (TotalsOf.link (TotalsOf.link g410 g411) (TotalsOf.link g412 (TotalsOf.link g413 g414))))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def total10 : TotalsOf leg10.logs := gathered10

def checkpoint10 := total10.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def cache10 : {n : Nat // checkpoint10 = n} := by
  have h : checkpoint10 = checkpoint10 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net10 := total10.cache cache10.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
