import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Control

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

def e3614 := tape.freeze 1008296 1008072 (sectionQ pool 9349 105) 1 1007044

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3614 : {n : Nat // e3614 = n} := by
  have h : e3614 = e3614 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3614 := (Spool.restore m3614.1).closed.flatMap Ticket.resolved

def e3614a := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff (h3614.take 300)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3614a : {n : Nat // e3614a = n} := by
  have h : e3614a = e3614a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3614b := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3614.drop 300)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3614b : {n : Nat // e3614b = n} := by
  have h : e3614b = e3614b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3615 := tape.bill axis 1008296 1007044 (Spool.restore m3614.1).reset 242 839982 0x555555555555555555556aaaaaaad55555556aaaaaaab55555555b55555555b6aaaaaaadb555555555b555555556db555555556db555555556d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3615 : {n : Nat // e3615 = n} := by
  have h : e3615 = e3615 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3616 := tape.bill axis 1008296 839982 (P m3615.1) 89 1008289 0x5b555555555b6daaaaaaaab6db6d5555777777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3616 : {n : Nat // e3616 = n} := by
  have h : e3616 = e3616 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3617 := tape.freeze 1008296 1008289 (P m3616.1) 1 1007299

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3617 : {n : Nat // e3617 = n} := by
  have h : e3617 = e3617 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3617 := (Spool.restore m3617.1).closed.flatMap Ticket.resolved

def e3617a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff (h3617.take 306)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3617a : {n : Nat // e3617a = n} := by
  have h : e3617a = e3617a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3617b := axis.record 0x20fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3617.drop 306)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3617b : {n : Nat // e3617b = n} := by
  have h : e3617b = e3617b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3618 := tape.bill axis 1008296 1007299 (Spool.restore m3617.1).reset 242 841724 0xaaaaaaaaaad555555555555556aaaaaaad55555556aaaaaaaadaaaaaaaadaaaaaaaab6d55555555b6aaaaaaaadb6aaaaaaaadb5555555556daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3618 : {n : Nat // e3618 = n} := by
  have h : e3618 = e3618 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3619 := tape.bill axis 1008296 841724 (P m3618.1) 90 1007713 0x2aaaaaaadb6d555555555b6d557efdf7dfde false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3619 : {n : Nat // e3619 = n} := by
  have h : e3619 = e3619 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3620 := tape.freeze 1008296 1007713 (P m3619.1) 1 1006710

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3620 : {n : Nat // e3620 = n} := by
  have h : e3620 = e3620 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3620 := (Spool.restore m3620.1).closed.flatMap Ticket.resolved

def e3620a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3620.take 309)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3620a : {n : Nat // e3620a = n} := by
  have h : e3620a = e3620a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3620b := axis.record 0x207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3620.drop 309)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3620b : {n : Nat // e3620b = n} := by
  have h : e3620b = e3620b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3621 := tape.bill axis 1008296 1006710 (Spool.restore m3620.1).reset 242 842087 0xaaaaaaaaaaaaaaad555555555555555aaaaaaaad55555555b55555555b555555556daaaaaaaab6d55555555b6d55555555b6aaaaaaaaadb5aaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3621 : {n : Nat // e3621 = n} := by
  have h : e3621 = e3621 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3622 := tape.bill axis 1008296 842087 (P m3621.1) 91 1007537 0xaaaaab6db555555555b6dad55fbf7efefbf false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3622 : {n : Nat // e3622 = n} := by
  have h : e3622 = e3622 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3623 := tape.freeze 1008296 1007537 (P m3622.1) 1 1006539

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3623 : {n : Nat // e3623 = n} := by
  have h : e3623 = e3623 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3623 := (Spool.restore m3623.1).closed.flatMap Ticket.resolved

def e3623a := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff (h3623.take 312)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3623a : {n : Nat // e3623a = n} := by
  have h : e3623a = e3623a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3623b := axis.record 0x103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3623.drop 312)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3623b : {n : Nat // e3623b = n} := by
  have h : e3623b = e3623b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3624 := tape.bill axis 1008296 1006539 (Spool.restore m3623.1).reset 241 842720 0xaaaaaaaaaaaaaaaaaaaaad55555556aaaaaaab55555555b555555556d55555555b555555556daaaaaaaab6daaaaaaaaadb5555555556daaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3624 : {n : Nat // e3624 = n} := by
  have h : e3624 = e3624 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3625 := tape.bill axis 1008296 842720 (P m3624.1) 56 1008052 0xaaab6db5555555556db6dbb5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3625 : {n : Nat // e3625 = n} := by
  have h : e3625 = e3625 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3626 := tape.freeze 1008296 1008052 (P m3625.1) 1 1007071

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3626 : {n : Nat // e3626 = n} := by
  have h : e3626 = e3626 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3626 := (Spool.restore m3626.1).closed.flatMap Ticket.resolved

def e3626a := axis.record 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff (h3626.take 316)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3626a : {n : Nat // e3626a = n} := by
  have h : e3626a = e3626a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3626b := axis.record 0x83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3626.drop 316)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3626b : {n : Nat // e3626b = n} := by
  have h : e3626b = e3626b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3627 := tape.bill axis 1008296 1007071 (Spool.restore m3626.1).reset 238 842648 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555aaaaaaaaad55555555b555555555b5555555556d555555555b6aaaaaaaaadb6aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3627 : {n : Nat // e3627 = n} := by
  have h : e3627 = e3627 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3628 := tape.bill axis 1008296 842648 (P m3627.1) 66 1008224 0xb6db5555555555b6df6df7efb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3628 : {n : Nat // e3628 = n} := by
  have h : e3628 = e3628 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3629 := tape.freeze 1008296 1008224 (P m3628.1) 1 1007261

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3629 : {n : Nat // e3629 = n} := by
  have h : e3629 = e3629 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3629 := (Spool.restore m3629.1).closed.flatMap Ticket.resolved

def e3629a := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff (h3629.take 320)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3629a : {n : Nat // e3629a = n} := by
  have h : e3629a = e3629a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3629b := axis.record 0x83ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3629.drop 320)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3629b : {n : Nat // e3629b = n} := by
  have h : e3629b = e3629b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3630 := tape.bill axis 1008296 1007261 (Spool.restore m3629.1).reset 241 845568 0xaaaaaaaaaaaaaaaab55555555aaaaaaaadaaaaaaaab555555556d55555555b555555555b6aaaaaaaab6aaaaaa8aadb5555555556db6aaaaaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3630 : {n : Nat // e3630 = n} := by
  have h : e3630 = e3630 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3631 := tape.bill axis 1008296 845568 (P m3630.1) 49 1007980 0x16db5555555556d9eefb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3631 : {n : Nat // e3631 = n} := by
  have h : e3631 = e3631 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3632 := tape.freeze 1008296 1007980 (P m3631.1) 1 1007020

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3632 : {n : Nat // e3632 = n} := by
  have h : e3632 = e3632 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3632 := (Spool.restore m3632.1).closed.flatMap Ticket.resolved

def e3632a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff (h3632.take 325)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3632a : {n : Nat // e3632a = n} := by
  have h : e3632a = e3632a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3632b := axis.record 0x207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3632.drop 325)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3632b : {n : Nat // e3632b = n} := by
  have h : e3632b = e3632b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3633 := tape.bill axis 1008296 1007020 (Spool.restore m3632.1).reset 241 847943 0x5555555555555555555556aaaaaaaad55555555aaaaaaaaad555555556d555555556daaaaaaaaadaaaaaaaaab6d555555555b6daaaaaaaaab6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3633 : {n : Nat // e3633 = n} := by
  have h : e3633 = e3633 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3634 := tape.bill axis 1008296 847943 (P m3633.1) 48 1007639 0x15555555556fbef7bae false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3634 : {n : Nat // e3634 = n} := by
  have h : e3634 = e3634 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3635 := tape.freeze 1008296 1007639 (P m3634.1) 1 1006697

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3635 : {n : Nat // e3635 = n} := by
  have h : e3635 = e3635 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3635 := (Spool.restore m3635.1).closed.flatMap Ticket.resolved

def e3635a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff (h3635.take 330)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3635a : {n : Nat // e3635a = n} := by
  have h : e3635a = e3635a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3635b := axis.record 0x40fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3635.drop 330)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3635b : {n : Nat // e3635b = n} := by
  have h : e3635b = e3635b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3636 := tape.bill axis 1008296 1006697 (Spool.restore m3635.1).reset 242 849462 0xaaaaaaaaaad5555555555555555aaaaaaaaad55555555b555555556d555555555b555555555b6aaaaaaaaadb5555555556db5555555555b6daa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3636 : {n : Nat // e3636 = n} := by
  have h : e3636 = e3636 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3637 := tape.bill axis 1008296 849462 (P m3636.1) 21 1007833 0x55555db6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3637 : {n : Nat // e3637 = n} := by
  have h : e3637 = e3637 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3638 := tape.freeze 1008296 1007833 (P m3637.1) 1 1006913

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3638 : {n : Nat // e3638 = n} := by
  have h : e3638 = e3638 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3638 := (Spool.restore m3638.1).closed.flatMap Ticket.resolved

def e3638a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff (h3638.take 333)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3638a : {n : Nat // e3638a = n} := by
  have h : e3638a = e3638a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3638b := axis.record 0x103fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3638.drop 333)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3638b : {n : Nat // e3638b = n} := by
  have h : e3638b = e3638b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3639 := tape.bill axis 1008296 1006913 (Spool.restore m3638.1).reset 239 848858 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555556aaaaaaaab6aaaaaaaab6aaaaaaaaadb5555555556daaaaaaaaab6d5555555555b6aaaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3639 : {n : Nat // e3639 = n} := by
  have h : e3639 = e3639 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3640 := tape.bill axis 1008296 848858 (P m3639.1) 18 1007870 0xaab6ecd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3640 : {n : Nat // e3640 = n} := by
  have h : e3640 = e3640 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3641 := tape.freeze 1008296 1007870 (P m3640.1) 1 1006935

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3641 : {n : Nat // e3641 = n} := by
  have h : e3641 = e3641 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3641 := (Spool.restore m3641.1).closed.flatMap Ticket.resolved

def e3641a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff (h3641.take 337)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3641a : {n : Nat // e3641a = n} := by
  have h : e3641a = e3641a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3641b := axis.record 0x103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3641.drop 337)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3641b : {n : Nat // e3641b = n} := by
  have h : e3641b = e3641b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3642 := tape.bill axis 1008296 1006935 (Spool.restore m3641.1).reset 243 41220 0x5555556aaaaaaaaaaaaaa2ad555555556aaaaaaaadaaaaaaaaa95555555556d555555555b6aaaaaaaaadb5555555556daaaaaaaaaadb6d5555f false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3642 : {n : Nat // e3642 = n} := by
  have h : e3642 = e3642 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3643 := tape.bill axis 1008296 41220 (P m3642.1) 28 1007680 0x17efbf7df false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3643 : {n : Nat // e3643 = n} := by
  have h : e3643 = e3643 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3644 := tape.freeze 1008296 1007680 (P m3643.1) 1 1006758

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3644 : {n : Nat // e3644 = n} := by
  have h : e3644 = e3644 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3644 := (Spool.restore m3644.1).closed.flatMap Ticket.resolved

def e3644a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3644.take 341)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3644a : {n : Nat // e3644a = n} := by
  have h : e3644a = e3644a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3644b := axis.record 0x103fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3644.drop 341)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3644b : {n : Nat // e3644b = n} := by
  have h : e3644b = e3644b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3645 := tape.bill axis 1008296 1006758 (Spool.restore m3644.1).reset 243 108402 0x555555555555555555555555555556aa8aaaaab6aaaaaaaab5555555556d5555555556d555555555b6aaaa8aaaab6d5555555555b6aaaaaf7b3 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3645 : {n : Nat // e3645 = n} := by
  have h : e3645 = e3645 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3646 := tape.bill axis 1008296 108402 (P m3645.1) 7 1008093 0x7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3646 : {n : Nat // e3646 = n} := by
  have h : e3646 = e3646 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3647 := tape.freeze 1008296 1008093 (P m3646.1) 1 1007159

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3647 : {n : Nat // e3647 = n} := by
  have h : e3647 = e3647 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3647 := (Spool.restore m3647.1).closed.flatMap Ticket.resolved

def e3647a := axis.record 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffff (h3647.take 343)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3647a : {n : Nat // e3647a = n} := by
  have h : e3647a = e3647a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3647b := axis.record 0x81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3647.drop 343)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3647b : {n : Nat // e3647b = n} := by
  have h : e3647b = e3647b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3648 := tape.bill axis 1008296 1007159 (Spool.restore m3647.1).reset 250 1007643 0xaaaaaaaaaaaaaaaaaaad55555555aaaaaaaaab555555555b555555555b5555555555b5555555555b55555555556daaaaaaaaaadb6d57befbdef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3648 : {n : Nat // e3648 = n} := by
  have h : e3648 = e3648 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3649 := tape.freeze 1008296 1007643 (P m3648.1) 1 1006736

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3649 : {n : Nat // e3649 = n} := by
  have h : e3649 = e3649 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3649 := (Spool.restore m3649.1).closed.flatMap Ticket.resolved

def e3649a := axis.record 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff (h3649.take 347)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3649a : {n : Nat // e3649a = n} := by
  have h : e3649a = e3649a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3649b := axis.record 0x40fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3649.drop 347)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3649b : {n : Nat // e3649b = n} := by
  have h : e3649b = e3649b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3650 := tape.bill axis 1008296 1006736 (Spool.restore m3649.1).reset 229 1008105 0xaaaaaaaaaaaaaaaaaaaaaaaaab555555555b555555555b5555555556aaaaaaaaab6aaaaaaaaab6d5555555556daaaaaaaaaadb6aaa76a false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3650 : {n : Nat // e3650 = n} := by
  have h : e3650 = e3650 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3651 := tape.freeze 1008296 1008105 (P m3650.1) 1 1007186

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3651 : {n : Nat // e3651 = n} := by
  have h : e3651 = e3651 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3651 := (Spool.restore m3651.1).closed.flatMap Ticket.resolved

def e3651a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff (h3651.take 350)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3651a : {n : Nat // e3651a = n} := by
  have h : e3651a = e3651a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3651b := axis.record 0x207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3651.drop 350)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3651b : {n : Nat // e3651b = n} := by
  have h : e3651b = e3651b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3652 := tape.bill axis 1008296 1007186 (Spool.restore m3651.1).reset 231 1008205 0x1555555555555555aaaaaaaaad555555556aaaaaaaaadaaaaaaaaab55555555556aaaaaaaaaad5555555555b6aaaaaaaaaadbbdf7efb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3652 : {n : Nat // e3652 = n} := by
  have h : e3652 = e3652 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3653 := tape.freeze 1008296 1008205 (P m3652.1) 1 1007296

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3653 : {n : Nat // e3653 = n} := by
  have h : e3653 = e3653 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3653 := (Spool.restore m3653.1).closed.flatMap Ticket.resolved

def e3653a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff (h3653.take 354)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3653a : {n : Nat // e3653a = n} := by
  have h : e3653a = e3653a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3653b := axis.record 0x40fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3653.drop 354)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3653b : {n : Nat // e3653b = n} := by
  have h : e3653b = e3653b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3654 := tape.bill axis 1008296 1007296 (Spool.restore m3653.1).reset 227 1007992 0x5555555555555555555555555555555aaaaaaaaab5555555555b5555555556daaaaaaaaab6d5555555556daaaaaaaaaab6d9f677dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3654 : {n : Nat // e3654 = n} := by
  have h : e3654 = e3654 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f526 := Tape.Logged.note
  (Tape.freeze_next m3614.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3614a.2 (by decide +kernel)) (Axis.recorded m3614b.2 (by decide +kernel))))
  (Tape.paid_next m3615.2 (by decide +kernel)
  (Tape.paid_next m3616.2 (by decide +kernel)
  (Tape.freeze_next m3617.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3617a.2 (by decide +kernel)) (Axis.recorded m3617b.2 (by decide +kernel))))
  (Tape.paid_next m3618.2 (by decide +kernel)
  (Tape.paid_next m3619.2 (by decide +kernel)
  (Tape.freeze_next m3620.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3620a.2 (by decide +kernel)) (Axis.recorded m3620b.2 (by decide +kernel))))
  (Tape.paid_next m3621.2 (by decide +kernel)
  (Tape.paid_next m3622.2 (by decide +kernel)
  (Tape.freeze_next m3623.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3623a.2 (by decide +kernel)) (Axis.recorded m3623b.2 (by decide +kernel))))
  (Tape.paid_next m3624.2 (by decide +kernel)
  (Tape.paid_next m3625.2 (by decide +kernel)
  (Tape.freeze_next m3626.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3626a.2 (by decide +kernel)) (Axis.recorded m3626b.2 (by decide +kernel))))
  (Tape.paid_next m3627.2 (by decide +kernel)
  (Tape.paid_next m3628.2 (by decide +kernel)
  (Tape.freeze_next m3629.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3629a.2 (by decide +kernel)) (Axis.recorded m3629b.2 (by decide +kernel))))
  (Tape.paid_next m3630.2 (by decide +kernel)
  (Tape.paid_next m3631.2 (by decide +kernel)
  (Tape.freeze_next m3632.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3632a.2 (by decide +kernel)) (Axis.recorded m3632b.2 (by decide +kernel))))
  (Tape.paid_next m3633.2 (by decide +kernel)
  (Tape.paid_next m3634.2 (by decide +kernel)
  (Tape.freeze_next m3635.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3635a.2 (by decide +kernel)) (Axis.recorded m3635b.2 (by decide +kernel))))
  (Tape.paid_next m3636.2 (by decide +kernel)
  (Tape.paid_next m3637.2 (by decide +kernel)
  (Tape.freeze_next m3638.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3638a.2 (by decide +kernel)) (Axis.recorded m3638b.2 (by decide +kernel))))
  (Tape.paid_next m3639.2 (by decide +kernel)
  (Tape.paid_next m3640.2 (by decide +kernel)
  (Tape.freeze_next m3641.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3641a.2 (by decide +kernel)) (Axis.recorded m3641b.2 (by decide +kernel))))
  (Tape.paid_next m3642.2 (by decide +kernel)
  (Tape.paid_next m3643.2 (by decide +kernel)
  (Tape.freeze_next m3644.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3644a.2 (by decide +kernel)) (Axis.recorded m3644b.2 (by decide +kernel))))
  (Tape.paid_next m3645.2 (by decide +kernel)
  (Tape.paid_next m3646.2 (by decide +kernel)
  (Tape.freeze_next m3647.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3647a.2 (by decide +kernel)) (Axis.recorded m3647b.2 (by decide +kernel))))
  (Tape.paid_next m3648.2 (by decide +kernel)
  (Tape.freeze_next m3649.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3649a.2 (by decide +kernel)) (Axis.recorded m3649b.2 (by decide +kernel))))
  (Tape.paid_next m3650.2 (by decide +kernel)
  (Tape.freeze_next m3651.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3651a.2 (by decide +kernel)) (Axis.recorded m3651b.2 (by decide +kernel))))
  (Tape.paid_next m3652.2 (by decide +kernel)
  (Tape.freeze_next m3653.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3653a.2 (by decide +kernel)) (Axis.recorded m3653b.2 (by decide +kernel))))
  (Tape.paid_stop m3654.2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))

def e3655 := tape.freeze 1008296 1007992 (sectionQ pool 9454 192) 1 1007099

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3655 : {n : Nat // e3655 = n} := by
  have h : e3655 = e3655 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3655 := (Spool.restore m3655.1).closed.flatMap Ticket.resolved

def e3655a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb9ffffff (h3655.take 357)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3655a : {n : Nat // e3655a = n} := by
  have h : e3655a = e3655a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3655b := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3655.drop 357)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3655b : {n : Nat // e3655b = n} := by
  have h : e3655b = e3655b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3656 := tape.bill axis 1008296 1007099 (Spool.restore m3655.1).reset 214 1007698 0x55555555555555555556aaaaaaaaad555555555aaaaaaaaaad5555555556daaaaaaaaab6d5555555555b6aaa2aaaabef7777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3656 : {n : Nat // e3656 = n} := by
  have h : e3656 = e3656 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3657 := tape.freeze 1008296 1007698 (P m3656.1) 1 1006810

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3657 : {n : Nat // e3657 = n} := by
  have h : e3657 = e3657 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3657 := (Spool.restore m3657.1).closed.flatMap Ticket.resolved

def e3657a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff (h3657.take 362)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3657a : {n : Nat // e3657a = n} := by
  have h : e3657a = e3657a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3657b := axis.record 0x207ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3657.drop 362)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3657b : {n : Nat // e3657b = n} := by
  have h : e3657b = e3657b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3658 := tape.bill axis 1008296 1006810 (Spool.restore m3657.1).reset 207 1007485 0xaaaaaaaaaaaaaaaaaaaaaaaaaad555555555aaaaaaaaaadaaaaaaaaaadaaaaaaaaaadb5555555555b6aaaaaaaaaf77777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3658 : {n : Nat // e3658 = n} := by
  have h : e3658 = e3658 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3659 := tape.freeze 1008296 1007485 (P m3658.1) 1 1006636

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3659 : {n : Nat // e3659 = n} := by
  have h : e3659 = e3659 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3659 := (Spool.restore m3659.1).closed.flatMap Ticket.resolved

def e3659a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff (h3659.take 366)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3659a : {n : Nat // e3659a = n} := by
  have h : e3659a = e3659a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3659b := axis.record 0x203fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3659.drop 366)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3659b : {n : Nat // e3659b = n} := by
  have h : e3659b = e3659b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3660 := tape.bill axis 1008296 1006636 (Spool.restore m3659.1).reset 189 1007466 0xaaaaaaaaaaaaaaaaaaaaaaab5555555556aaaaaaaaaad5555555555b5555555555b55555555555b55555574edd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3660 : {n : Nat // e3660 = n} := by
  have h : e3660 = e3660 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3661 := tape.freeze 1008296 1007466 (P m3660.1) 1 1006618

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3661 : {n : Nat // e3661 = n} := by
  have h : e3661 = e3661 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3661 := (Spool.restore m3661.1).closed.flatMap Ticket.resolved

def e3661a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff (h3661.take 370)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3661a : {n : Nat // e3661a = n} := by
  have h : e3661a = e3661a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3661b := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3661.drop 370)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3661b : {n : Nat // e3661b = n} := by
  have h : e3661b = e3661b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3662 := tape.bill axis 1008296 1006618 (Spool.restore m3661.1).reset 196 1008043 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555556d5555555556d5555555555b55555555556daaaaaaaeef7df7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3662 : {n : Nat // e3662 = n} := by
  have h : e3662 = e3662 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3663 := tape.freeze 1008296 1008043 (P m3662.1) 1 1007199

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3663 : {n : Nat // e3663 = n} := by
  have h : e3663 = e3663 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3663 := (Spool.restore m3663.1).closed.flatMap Ticket.resolved

def e3663a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff (h3663.take 373)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3663a : {n : Nat // e3663a = n} := by
  have h : e3663a = e3663a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3663b := axis.record 0x103fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3663.drop 373)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3663b : {n : Nat // e3663b = n} := by
  have h : e3663b = e3663b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3664 := tape.bill axis 1008296 1007199 (Spool.restore m3663.1).reset 185 1007674 0xaaaaaaaaaaaaaaaaaaab5555555555aaaaaaaaaadaaaaaaaaaadaaaaaaaaaab6aaaaaaaaaadb5555ef7777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3664 : {n : Nat // e3664 = n} := by
  have h : e3664 = e3664 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3665 := tape.freeze 1008296 1007674 (P m3664.1) 1 1006857

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3665 : {n : Nat // e3665 = n} := by
  have h : e3665 = e3665 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3665 := (Spool.restore m3665.1).closed.flatMap Ticket.resolved

def e3665a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffff (h3665.take 378)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3665a : {n : Nat // e3665a = n} := by
  have h : e3665a = e3665a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3665b := axis.record 0x203ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3665.drop 378)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3665b : {n : Nat // e3665b = n} := by
  have h : e3665b = e3665b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3666 := tape.bill axis 1008296 1006857 (Spool.restore m3665.1).reset 173 1008288 0x55555555555555555aaaaaaaaaad5555555556d5555555556d5555555555b55555555555b55556db77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3666 : {n : Nat // e3666 = n} := by
  have h : e3666 = e3666 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3667 := tape.freeze 1008296 1008288 (P m3666.1) 1 1007453

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3667 : {n : Nat // e3667 = n} := by
  have h : e3667 = e3667 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3667 := (Spool.restore m3667.1).closed.flatMap Ticket.resolved

def e3667a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff (h3667.take 382)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3667a : {n : Nat // e3667a = n} := by
  have h : e3667a = e3667a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3667b := axis.record 0x207fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3667.drop 382)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3667b : {n : Nat // e3667b = n} := by
  have h : e3667b = e3667b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3668 := tape.bill axis 1008296 1007453 (Spool.restore m3667.1).reset 166 1008183 0x55555555555555555555555555555555555aaaaaaaaaab55555555555b55555555554b6aeef76b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3668 : {n : Nat // e3668 = n} := by
  have h : e3668 = e3668 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3669 := tape.freeze 1008296 1008183 (P m3668.1) 1 1007380

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3669 : {n : Nat // e3669 = n} := by
  have h : e3669 = e3669 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3669 := (Spool.restore m3669.1).closed.flatMap Ticket.resolved

def e3669a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff (h3669.take 385)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3669a : {n : Nat // e3669a = n} := by
  have h : e3669a = e3669a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3669b := axis.record 0x103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3669.drop 385)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3669b : {n : Nat // e3669b = n} := by
  have h : e3669b = e3669b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3670 := tape.bill axis 1008296 1007380 (Spool.restore m3669.1).reset 171 1008167 0x15555555555556aaaaaaaaab5555555555aaaaaaaaaab6aaaaaaaaaadb55555555556daafbdecef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3670 : {n : Nat // e3670 = n} := by
  have h : e3670 = e3670 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3671 := tape.freeze 1008296 1008167 (P m3670.1) 1 1007332

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3671 : {n : Nat // e3671 = n} := by
  have h : e3671 = e3671 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3671 := (Spool.restore m3671.1).closed.flatMap Ticket.resolved

def e3671a := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff (h3671.take 388)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3671a : {n : Nat // e3671a = n} := by
  have h : e3671a = e3671a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3671b := axis.record 0x103fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3671.drop 388)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3671b : {n : Nat // e3671b = n} := by
  have h : e3671b = e3671b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3672 := tape.bill axis 1008296 1007332 (Spool.restore m3671.1).reset 154 1008127 0x555555555555555555555aaaaaaaaaadaaaaaaaaaadaaaaaaaaaaadaaaaaaaaaaaeeef77 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3672 : {n : Nat // e3672 = n} := by
  have h : e3672 = e3672 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3673 := tape.freeze 1008296 1008127 (P m3672.1) 1 1007328

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3673 : {n : Nat // e3673 = n} := by
  have h : e3673 = e3673 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3673 := (Spool.restore m3673.1).closed.flatMap Ticket.resolved

def e3673a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffff (h3673.take 394)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3673a : {n : Nat // e3673a = n} := by
  have h : e3673a = e3673a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3673b := axis.record 0x40fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3673.drop 394)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3673b : {n : Nat // e3673b = n} := by
  have h : e3673b = e3673b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3674 := tape.bill axis 1008296 1007328 (Spool.restore m3673.1).reset 145 1007956 0xaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555156aaaaaaaaaab6aaa8aaaaaaaeeef7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3674 : {n : Nat // e3674 = n} := by
  have h : e3674 = e3674 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3675 := tape.freeze 1008296 1007956 (P m3674.1) 1 1007139

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3675 : {n : Nat // e3675 = n} := by
  have h : e3675 = e3675 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3675 := (Spool.restore m3675.1).closed.flatMap Ticket.resolved

def e3675a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffff (h3675.take 398)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3675a : {n : Nat // e3675a = n} := by
  have h : e3675a = e3675a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3675b := axis.record 0x203fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3675.drop 398)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3675b : {n : Nat // e3675b = n} := by
  have h : e3675b = e3675b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3676 := tape.bill axis 1008296 1007139 (Spool.restore m3675.1).reset 133 1007834 0x2aaaaaaaaaaaaaaaaaaaaaaaab555555555558aaaaaaaaaab555555557677bb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3676 : {n : Nat // e3676 = n} := by
  have h : e3676 = e3676 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3677 := tape.freeze 1008296 1007834 (P m3676.1) 1 1007031

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3677 : {n : Nat // e3677 = n} := by
  have h : e3677 = e3677 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3677 := (Spool.restore m3677.1).closed.flatMap Ticket.resolved

def e3677a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff (h3677.take 406)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3677a : {n : Nat // e3677a = n} := by
  have h : e3677a = e3677a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3677b := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3677.drop 406)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3677b : {n : Nat // e3677b = n} := by
  have h : e3677b = e3677b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3678 := tape.bill axis 1008296 1007031 (Spool.restore m3677.1).reset 135 1008125 0xaaaaaaaaaaaaaaaaaaaab55555555556d55555555556d555555557bef7bef false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3678 : {n : Nat // e3678 = n} := by
  have h : e3678 = e3678 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3679 := tape.freeze 1008296 1008125 (P m3678.1) 1 1007322

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3679 : {n : Nat // e3679 = n} := by
  have h : e3679 = e3679 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3679 := (Spool.restore m3679.1).closed.flatMap Ticket.resolved

def e3679a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff (h3679.take 409)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3679a : {n : Nat // e3679a = n} := by
  have h : e3679a = e3679a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3679b := axis.record 0x103ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3679.drop 409)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3679b : {n : Nat // e3679b = n} := by
  have h : e3679b = e3679b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3680 := tape.bill axis 1008296 1007322 (Spool.restore m3679.1).reset 111 1007910 0x5555555555555555555aaaaaaaaaaad55555555555aaaaaab6dbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3680 : {n : Nat // e3680 = n} := by
  have h : e3680 = e3680 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3681 := tape.freeze 1008296 1007910 (P m3680.1) 1 1007130

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3681 : {n : Nat // e3681 = n} := by
  have h : e3681 = e3681 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3681 := (Spool.restore m3681.1).closed.flatMap Ticket.resolved

def e3681a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff (h3681.take 417)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3681a : {n : Nat // e3681a = n} := by
  have h : e3681a = e3681a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3681b := axis.record 0x101ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3681.drop 417)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3681b : {n : Nat // e3681b = n} := by
  have h : e3681b = e3681b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3682 := tape.bill axis 1008296 1007130 (Spool.restore m3681.1).reset 121 1007785 0x1555aaaaaaaaaaaaaaaaaaaaaad55555555555aaaaaaafbefdfbf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3682 : {n : Nat // e3682 = n} := by
  have h : e3682 = e3682 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3683 := tape.freeze 1008296 1007785 (P m3682.1) 1 1007017

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3683 : {n : Nat // e3683 = n} := by
  have h : e3683 = e3683 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3683 := (Spool.restore m3683.1).closed.flatMap Ticket.resolved

def e3683a := axis.record 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffff (h3683.take 420)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3683a : {n : Nat // e3683a = n} := by
  have h : e3683a = e3683a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3683b := axis.record 0x101fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3683.drop 420)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3683b : {n : Nat // e3683b = n} := by
  have h : e3683b = e3683b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3684 := tape.bill axis 1008296 1007017 (Spool.restore m3683.1).reset 94 1007984 0xaaaaaaaaaaab555555555556aaaaaaaaaaad5556ed9d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3684 : {n : Nat // e3684 = n} := by
  have h : e3684 = e3684 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3685 := tape.freeze 1008296 1007984 (P m3684.1) 1 1007204

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3685 : {n : Nat // e3685 = n} := by
  have h : e3685 = e3685 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3685 := (Spool.restore m3685.1).closed.flatMap Ticket.resolved

def e3685a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff (h3685.take 425)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3685a : {n : Nat // e3685a = n} := by
  have h : e3685a = e3685a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3685b := axis.record 0x203ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3685.drop 425)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3685b : {n : Nat // e3685b = n} := by
  have h : e3685b = e3685b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3686 := tape.bill axis 1008296 1007204 (Spool.restore m3685.1).reset 91 1008217 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555777777 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3686 : {n : Nat // e3686 = n} := by
  have h : e3686 = e3686 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3687 := tape.freeze 1008296 1008217 (P m3686.1) 1 1007454

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3687 : {n : Nat // e3687 = n} := by
  have h : e3687 = e3687 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3687 := (Spool.restore m3687.1).closed.flatMap Ticket.resolved

def e3687a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff (h3687.take 430)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3687a : {n : Nat // e3687a = n} := by
  have h : e3687a = e3687a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3687b := axis.record 0x203fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3687.drop 430)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3687b : {n : Nat // e3687b = n} := by
  have h : e3687b = e3687b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3688 := tape.bill axis 1008296 1007454 (Spool.restore m3687.1).reset 68 1007598 0x555555555555555555555555555556aaaa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3688 : {n : Nat // e3688 = n} := by
  have h : e3688 = e3688 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3689 := tape.freeze 1008296 1007598 (P m3688.1) 1 1006882

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3689 : {n : Nat // e3689 = n} := by
  have h : e3689 = e3689 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3689 := (Spool.restore m3689.1).closed.flatMap Ticket.resolved

def e3689a := axis.record 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffff (h3689.take 435)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3689a : {n : Nat // e3689a = n} := by
  have h : e3689a = e3689a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3689b := axis.record 0x807ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3689.drop 435)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3689b : {n : Nat // e3689b = n} := by
  have h : e3689b = e3689b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3690 := tape.bill axis 1008296 1006882 (Spool.restore m3689.1).reset 73 1007651 0x155555555555555aaaaaaaaaaab55dbdbd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3690 : {n : Nat // e3690 = n} := by
  have h : e3690 = e3690 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3691 := tape.freeze 1008296 1007651 (P m3690.1) 1 1006906

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3691 : {n : Nat // e3691 = n} := by
  have h : e3691 = e3691 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3691 := (Spool.restore m3691.1).closed.flatMap Ticket.resolved

def e3691a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff (h3691.take 441)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3691a : {n : Nat // e3691a = n} := by
  have h : e3691a = e3691a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3691b := axis.record 0x100ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3691.drop 441)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3691b : {n : Nat // e3691b = n} := by
  have h : e3691b = e3691b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3692 := tape.bill axis 1008296 1006906 (Spool.restore m3691.1).reset 59 1007667 0x5555555555555555555555dbbbb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3692 : {n : Nat // e3692 = n} := by
  have h : e3692 = e3692 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3693 := tape.freeze 1008296 1007667 (P m3692.1) 1 1006960

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3693 : {n : Nat // e3693 = n} := by
  have h : e3693 = e3693 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3693 := (Spool.restore m3693.1).closed.flatMap Ticket.resolved

def e3693a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3693.take 445)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3693a : {n : Nat // e3693a = n} := by
  have h : e3693a = e3693a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3693b := axis.record 0x201fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3693.drop 445)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3693b : {n : Nat // e3693b = n} := by
  have h : e3693b = e3693b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3694 := tape.bill axis 1008296 1006960 (Spool.restore m3693.1).reset 47 1008035 0x55555555555555555555ad5 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3694 : {n : Nat // e3694 = n} := by
  have h : e3694 = e3694 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3695 := tape.freeze 1008296 1008035 (P m3694.1) 1 1007319

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3695 : {n : Nat // e3695 = n} := by
  have h : e3695 = e3695 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3695 := (Spool.restore m3695.1).closed.flatMap Ticket.resolved

def e3695a := axis.record 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff (h3695.take 449)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3695a : {n : Nat // e3695a = n} := by
  have h : e3695a = e3695a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3695b := axis.record 0x203ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3695.drop 449)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3695b : {n : Nat // e3695b = n} := by
  have h : e3695b = e3695b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3696 := tape.bill axis 1008296 1007319 (Spool.restore m3695.1).reset 54 1007900 0x555555555555557bef6afb false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3696 : {n : Nat // e3696 = n} := by
  have h : e3696 = e3696 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3697 := tape.freeze 1008296 1007900 (P m3696.1) 1 1007177

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3697 : {n : Nat // e3697 = n} := by
  have h : e3697 = e3697 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3697 := (Spool.restore m3697.1).closed.flatMap Ticket.resolved

def e3697a := axis.record 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff79ffffffffffffff (h3697.take 455)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3697a : {n : Nat // e3697a = n} := by
  have h : e3697a = e3697a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3697b := axis.record 0x80ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3697.drop 455)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3697b : {n : Nat // e3697b = n} := by
  have h : e3697b = e3697b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3698 := tape.bill axis 1008296 1007177 (Spool.restore m3697.1).reset 34 1007789 0x1555555555546ddd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3698 : {n : Nat // e3698 = n} := by
  have h : e3698 = e3698 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3699 := tape.freeze 1008296 1007789 (P m3698.1) 1 1007088

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3699 : {n : Nat // e3699 = n} := by
  have h : e3699 = e3699 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3699 := (Spool.restore m3699.1).closed.flatMap Ticket.resolved

def e3699a := axis.record 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff (h3699.take 462)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3699a : {n : Nat // e3699a = n} := by
  have h : e3699a = e3699a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3699b := axis.record 0x403fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3699.drop 462)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3699b : {n : Nat // e3699b = n} := by
  have h : e3699b = e3699b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3700 := tape.bill axis 1008296 1007088 (Spool.restore m3699.1).reset 21 1007994 0x2aaabb6ed false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3700 : {n : Nat // e3700 = n} := by
  have h : e3700 = e3700 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3701 := tape.freeze 1008296 1007994 (P m3700.1) 1 1007304

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3701 : {n : Nat // e3701 = n} := by
  have h : e3701 = e3701 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3701 := (Spool.restore m3701.1).closed.flatMap Ticket.resolved

def e3701a := axis.record 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffff (h3701.take 466)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3701a : {n : Nat // e3701a = n} := by
  have h : e3701a = e3701a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3701b := axis.record 0x407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3701.drop 466)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3701b : {n : Nat // e3701b = n} := by
  have h : e3701b = e3701b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3702 := tape.bill axis 1008296 1007304 (Spool.restore m3701.1).reset 25 49153 0x1567bdef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3702 : {n : Nat // e3702 = n} := by
  have h : e3702 = e3702 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3703 := tape.freeze 1008296 49153 (P m3702.1) 1 90828

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3703 : {n : Nat // e3703 = n} := by
  have h : e3703 = e3703 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3703 := (Spool.restore m3703.1).closed.flatMap Ticket.resolved

def e3703a := axis.record 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffff (h3703.take 467)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3703a : {n : Nat // e3703a = n} := by
  have h : e3703a = e3703a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3703b := axis.record 0x5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3703.drop 467)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3703b : {n : Nat // e3703b = n} := by
  have h : e3703b = e3703b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3704 := tape.bill axis 1008296 90828 (Spool.restore m3703.1).reset 19 82567 0xeeeef7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3704 : {n : Nat // e3704 = n} := by
  have h : e3704 = e3704 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3705 := tape.freeze 1008296 82567 (P m3704.1) 1 106395

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3705 : {n : Nat // e3705 = n} := by
  have h : e3705 = e3705 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def h3705 := (Spool.restore m3705.1).closed.flatMap Ticket.resolved

def e3705a := axis.record 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3705.take 469)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3705a : {n : Nat // e3705a = n} := by
  have h : e3705a = e3705a := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3705b := axis.record 0x2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (h3705.drop 469)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3705b : {n : Nat // e3705b = n} := by
  have h : e3705b = e3705b := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3706 := tape.bill axis 1008296 106395 (Spool.restore m3705.1).reset 59 42821 0xfbefbf7efbdeeeeefbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3706 : {n : Nat // e3706 = n} := by
  have h : e3706 = e3706 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f527 := Tape.Logged.note
  (Tape.freeze_next m3655.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3655a.2 (by decide +kernel)) (Axis.recorded m3655b.2 (by decide +kernel))))
  (Tape.paid_next m3656.2 (by decide +kernel)
  (Tape.freeze_next m3657.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3657a.2 (by decide +kernel)) (Axis.recorded m3657b.2 (by decide +kernel))))
  (Tape.paid_next m3658.2 (by decide +kernel)
  (Tape.freeze_next m3659.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3659a.2 (by decide +kernel)) (Axis.recorded m3659b.2 (by decide +kernel))))
  (Tape.paid_next m3660.2 (by decide +kernel)
  (Tape.freeze_next m3661.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3661a.2 (by decide +kernel)) (Axis.recorded m3661b.2 (by decide +kernel))))
  (Tape.paid_next m3662.2 (by decide +kernel)
  (Tape.freeze_next m3663.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3663a.2 (by decide +kernel)) (Axis.recorded m3663b.2 (by decide +kernel))))
  (Tape.paid_next m3664.2 (by decide +kernel)
  (Tape.freeze_next m3665.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3665a.2 (by decide +kernel)) (Axis.recorded m3665b.2 (by decide +kernel))))
  (Tape.paid_next m3666.2 (by decide +kernel)
  (Tape.freeze_next m3667.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3667a.2 (by decide +kernel)) (Axis.recorded m3667b.2 (by decide +kernel))))
  (Tape.paid_next m3668.2 (by decide +kernel)
  (Tape.freeze_next m3669.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3669a.2 (by decide +kernel)) (Axis.recorded m3669b.2 (by decide +kernel))))
  (Tape.paid_next m3670.2 (by decide +kernel)
  (Tape.freeze_next m3671.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3671a.2 (by decide +kernel)) (Axis.recorded m3671b.2 (by decide +kernel))))
  (Tape.paid_next m3672.2 (by decide +kernel)
  (Tape.freeze_next m3673.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3673a.2 (by decide +kernel)) (Axis.recorded m3673b.2 (by decide +kernel))))
  (Tape.paid_next m3674.2 (by decide +kernel)
  (Tape.freeze_next m3675.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3675a.2 (by decide +kernel)) (Axis.recorded m3675b.2 (by decide +kernel))))
  (Tape.paid_next m3676.2 (by decide +kernel)
  (Tape.freeze_next m3677.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3677a.2 (by decide +kernel)) (Axis.recorded m3677b.2 (by decide +kernel))))
  (Tape.paid_next m3678.2 (by decide +kernel)
  (Tape.freeze_next m3679.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3679a.2 (by decide +kernel)) (Axis.recorded m3679b.2 (by decide +kernel))))
  (Tape.paid_next m3680.2 (by decide +kernel)
  (Tape.freeze_next m3681.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3681a.2 (by decide +kernel)) (Axis.recorded m3681b.2 (by decide +kernel))))
  (Tape.paid_next m3682.2 (by decide +kernel)
  (Tape.freeze_next m3683.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3683a.2 (by decide +kernel)) (Axis.recorded m3683b.2 (by decide +kernel))))
  (Tape.paid_next m3684.2 (by decide +kernel)
  (Tape.freeze_next m3685.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3685a.2 (by decide +kernel)) (Axis.recorded m3685b.2 (by decide +kernel))))
  (Tape.paid_next m3686.2 (by decide +kernel)
  (Tape.freeze_next m3687.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3687a.2 (by decide +kernel)) (Axis.recorded m3687b.2 (by decide +kernel))))
  (Tape.paid_next m3688.2 (by decide +kernel)
  (Tape.freeze_next m3689.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3689a.2 (by decide +kernel)) (Axis.recorded m3689b.2 (by decide +kernel))))
  (Tape.paid_next m3690.2 (by decide +kernel)
  (Tape.freeze_next m3691.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3691a.2 (by decide +kernel)) (Axis.recorded m3691b.2 (by decide +kernel))))
  (Tape.paid_next m3692.2 (by decide +kernel)
  (Tape.freeze_next m3693.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3693a.2 (by decide +kernel)) (Axis.recorded m3693b.2 (by decide +kernel))))
  (Tape.paid_next m3694.2 (by decide +kernel)
  (Tape.freeze_next m3695.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3695a.2 (by decide +kernel)) (Axis.recorded m3695b.2 (by decide +kernel))))
  (Tape.paid_next m3696.2 (by decide +kernel)
  (Tape.freeze_next m3697.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3697a.2 (by decide +kernel)) (Axis.recorded m3697b.2 (by decide +kernel))))
  (Tape.paid_next m3698.2 (by decide +kernel)
  (Tape.freeze_next m3699.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3699a.2 (by decide +kernel)) (Axis.recorded m3699b.2 (by decide +kernel))))
  (Tape.paid_next m3700.2 (by decide +kernel)
  (Tape.freeze_next m3701.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3701a.2 (by decide +kernel)) (Axis.recorded m3701b.2 (by decide +kernel))))
  (Tape.paid_next m3702.2 (by decide +kernel)
  (Tape.freeze_next m3703.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3703a.2 (by decide +kernel)) (Axis.recorded m3703b.2 (by decide +kernel))))
  (Tape.paid_next m3704.2 (by decide +kernel)
  (Tape.freeze_next m3705.2 (by decide +kernel) (Axis.Records.resolve (Axis.Records.parts (Axis.recorded m3705a.2 (by decide +kernel)) (Axis.recorded m3705b.2 (by decide +kernel))))
  (Tape.paid_stop m3706.2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))

def e3707 := tape.bill axis 1008296 42821 (sectionQ pool 9646 192) 329 522330 0xed6779efbdf7defbbdcefcfbf7efefdaaafdf7befbddb6dbddd9dd03ddeef7636e3ef777bbef7befdefbefdfbf7b5b576d6efdeeeef76daa07d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3707 : {n : Nat // e3707 = n} := by
  have h : e3707 = e3707 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3708 := tape.bill axis 1008296 522330 (P m3707.1) 140 74647 0x1addddeef776d557555b75bdddff7f7f7f7efdaaaf3df7def05 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3708 : {n : Nat // e3708 = n} := by
  have h : e3708 = e3708 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f528 := Tape.Logged.note
  (Tape.paid_next m3707.2 (by decide +kernel)
  (Tape.paid_stop m3708.2 (by decide +kernel)))

def e3709 := tape.bill axis 1008296 74647 (sectionQ pool 9838 192) 326 501291 0x7b6ddbb77777b6dddfdf7efbf7df7bdef7df77777df7ddeeef68aedb6df75efbdeeedeedaaaedbdddb6db7bbbbdf6db56aabb6eddfbefbf7cfd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3709 : {n : Nat // e3709 = n} := by
  have h : e3709 = e3709 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3710 := tape.bill axis 1008296 501291 (P m3709.1) 112 414487 0x2adb7555fdf79f7df7bbbbbdad57455f7bdef775ab5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3710 : {n : Nat // e3710 = n} := by
  have h : e3710 = e3710 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f529 := Tape.Logged.note
  (Tape.paid_next m3709.2 (by decide +kernel)
  (Tape.paid_stop m3710.2 (by decide +kernel)))

def e3711 := tape.bill axis 1008296 414487 (sectionQ pool 10030 192) 325 382260 0x5b658a5bf7bbddf6adb7bbbbbbb6db76db6f776eefbdee7b9f7bdf7bddb776fbdaf7bdedb6efbddeef76db6d557f7efdf7dfbb6db7bdded776d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3711 : {n : Nat // e3711 = n} := by
  have h : e3711 = e3711 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3712 := tape.bill axis 1008296 382260 (P m3711.1) 142 57844 0xba7dddddbb69bdeeeeeddb6dbddd6f7bddddb7def77bdf7bdd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3712 : {n : Nat // e3712 = n} := by
  have h : e3712 = e3712 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f530 := Tape.Logged.note
  (Tape.paid_next m3711.2 (by decide +kernel)
  (Tape.paid_stop m3712.2 (by decide +kernel)))

def e3713 := tape.bill axis 1008296 57844 (sectionQ pool 10222 192) 319 181816 0x7bbd9dddeedb6ddaabbb6ddfb5ef77bb6eedee7bdcfbef777777776ed55769b6fbdefbeefdf7bef7daaad5576eddbddddbbbb76deeeeebbb6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3713 : {n : Nat // e3713 = n} := by
  have h : e3713 = e3713 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3714 := tape.bill axis 1008296 181816 (P m3713.1) 105 207604 0x16ab5f7bddef7afbdd7bdeeddb7df7aef7d03555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3714 : {n : Nat // e3714 = n} := by
  have h : e3714 = e3714 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f531 := Tape.Logged.note
  (Tape.paid_next m3713.2 (by decide +kernel)
  (Tape.paid_stop m3714.2 (by decide +kernel)))

def e3715 := tape.bill axis 1008296 207604 (sectionQ pool 10414 192) 331 478398 0xeeeeeeedb6deeeddbef7bdeed557ef7777dddb6df79af7befded7bd6d557bbab77bbb3ba07b77bd3f7df7daf7dcf7bdd9db69ee6ecefefdfbf7 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3715 : {n : Nat // e3715 = n} := by
  have h : e3715 = e3715 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3716 := tape.bill axis 1008296 478398 (P m3715.1) 140 97980 0x77ced36dceeeef6aabef7bdecfbbdddf76d34f77776d557efbd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3716 : {n : Nat // e3716 = n} := by
  have h : e3716 = e3716 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f532 := Tape.Logged.note
  (Tape.paid_next m3715.2 (by decide +kernel)
  (Tape.paid_stop m3716.2 (by decide +kernel)))

def e3717 := tape.bill axis 1008296 97980 (sectionQ pool 10606 192) 323 439711 0xfbded55befbefbf7bb7776f5f7df79fbef7bdefb5ad7bbbbdddb6dbddddbb56dbeeeeeefdf7bef7bb6db7bbdddbbb6dddeeeeed556ab6edb6dd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3717 : {n : Nat // e3717 = n} := by
  have h : e3717 = e3717 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3718 := tape.bill axis 1008296 439711 (P m3717.1) 100 159087 0x5b6ddb6dbb6db6aab5ddd9ddb6edf7bdef76ad1 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3718 : {n : Nat // e3718 = n} := by
  have h : e3718 = e3718 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f533 := Tape.Logged.note
  (Tape.paid_next m3717.2 (by decide +kernel)
  (Tape.paid_stop m3718.2 (by decide +kernel)))

def e3719 := tape.bill axis 1008296 159087 (sectionQ pool 10798 192) 304 668619 0xfb9ef7b9aaaf6dddb555db45db6dbddd99eedb69dbbbb6aabef7bdef776eddef7bd2ef7777740edb6df7bdef776db6f7bdef776db6d557555ee false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3719 : {n : Nat // e3719 = n} := by
  have h : e3719 = e3719 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3720 := tape.bill axis 1008296 668619 (P m3719.1) 70 90780 0x26dddb6ddddddb7bbb3bbb6db75 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3720 : {n : Nat // e3720 = n} := by
  have h : e3720 = e3720 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f534 := Tape.Logged.note
  (Tape.paid_next m3719.2 (by decide +kernel)
  (Tape.paid_stop m3720.2 (by decide +kernel)))

def e3721 := tape.bill axis 1008296 90780 (sectionQ pool 10990 192) 307 210134 0xdb6d5576d5bd5ddddeeee7bb555db6da96db7bbbb3ddb6dd035ab6aabb6db6b6dbbb6dbbdddddbb6dbbaf7b5ef7def7b5ef777577df7bef7bdd false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3721 : {n : Nat // e3721 = n} := by
  have h : e3721 = e3721 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3722 := tape.bill axis 1008296 210134 (P m3721.1) 67 162034 0x377740edb6ddb6ddecedddeeeed true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3722 : {n : Nat // e3722 = n} := by
  have h : e3722 = e3722 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f535 := Tape.Logged.note
  (Tape.paid_next m3721.2 (by decide +kernel)
  (Tape.paid_stop m3722.2 (by decide +kernel)))

def e3723 := tape.bill axis 1008296 162034 (sectionQ pool 11182 192) 322 237106 0xed5b6f76dbb555edb6efbdeef7a076db6f7777776db6f77777bef7b9ef76db6edb6efbded7bbddddddee6eeef39ed6bdf7defbdf7bdef7bbb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3723 : {n : Nat // e3723 = n} := by
  have h : e3723 = e3723 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3724 := tape.bill axis 1008296 237106 (P m3723.1) 109 91207 0x5bef7bdef7bbbbbb6eeaeed557b76ddaaaf776775 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3724 : {n : Nat // e3724 = n} := by
  have h : e3724 = e3724 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f536 := Tape.Logged.note
  (Tape.paid_next m3723.2 (by decide +kernel)
  (Tape.paid_stop m3724.2 (by decide +kernel)))

def e3725 := tape.bill axis 1008296 91207 (sectionQ pool 11374 192) 292 752489 0xaabdddddddb6db555ddb76d5576db6f777776aaa076db6f76dbbddddddeeeeeef76edddb6dba6edb5559b6db96edbd9d9deedb6dd94dbb6db76 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3725 : {n : Nat // e3725 = n} := by
  have h : e3725 = e3725 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3726 := tape.bill axis 1008296 752489 (P m3725.1) 35 103122 0x6db40f9bbbbddb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3726 : {n : Nat // e3726 = n} := by
  have h : e3726 = e3726 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f537 := Tape.Logged.note
  (Tape.paid_next m3725.2 (by decide +kernel)
  (Tape.paid_stop m3726.2 (by decide +kernel)))

def e3727 := tape.bill axis 1008296 103122 (sectionQ pool 11566 192) 309 155465 0x6eedb6daaad5576db6d557dac73deedb6deeeeeed557bb9bb7bddeeefbdef7bb555eaeeef7def7bdefdf7df7ded557badef57bbbbbb555aab7b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3727 : {n : Nat // e3727 = n} := by
  have h : e3727 = e3727 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3728 := tape.bill axis 1008296 155465 (P m3727.1) 85 163495 0x5ddddeeeeef7def7b5cd556aabdddddd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3728 : {n : Nat // e3728 = n} := by
  have h : e3728 = e3728 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f538 := Tape.Logged.note
  (Tape.paid_next m3727.2 (by decide +kernel)
  (Tape.paid_stop m3728.2 (by decide +kernel)))

def e3729 := tape.bill axis 1008296 163495 (sectionQ pool 11758 192) 297 120744 0xee8eeeebdef7b5eeeeeed5576db6d5576db681aaadbdef7bb5ddddd9b6dbb6db76db6f7776776db6fbddeefbdddddd03b6db7add6ef40d5576d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3729 : {n : Nat // e3729 = n} := by
  have h : e3729 = e3729 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3730 := tape.bill axis 1008296 120744 (P m3729.1) 59 144723 0xb6f6775774db6edb6efbdd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3730 : {n : Nat // e3730 = n} := by
  have h : e3730 = e3730 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f539 := Tape.Logged.note
  (Tape.paid_next m3729.2 (by decide +kernel)
  (Tape.paid_stop m3730.2 (by decide +kernel)))

def e3731 := tape.bill axis 1008296 144723 (sectionQ pool 11950 192) 301 234631 0x7bdad5576db6edb6ddb6db555eeeeeeedf7efbef76db6f767777bbbbab9ddddddb6edd6a5aaad5540d5578abbbbb6db76db6f777777ddeef77b false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3731 : {n : Nat // e3731 = n} := by
  have h : e3731 = e3731 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3732 := tape.bill axis 1008296 234631 (P m3731.1) 81 179857 0x5ddddeeeeeeedb6deeeeef7dd5ddd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3732 : {n : Nat // e3732 = n} := by
  have h : e3732 = e3732 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f540 := Tape.Logged.note
  (Tape.paid_next m3731.2 (by decide +kernel)
  (Tape.paid_stop m3732.2 (by decide +kernel)))

def e3733 := tape.bill axis 1008296 179857 (sectionQ pool 12142 192) 299 940421 0xfdb75f7ded5576d96edb6daaad556aabb6db7babbddaaaedb6bb6cb7bbbbddeeeeeeebdef7bd5b6dbb6db79f7befbdda69bb6dad556b52edb6d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3733 : {n : Nat // e3733 = n} := by
  have h : e3733 = e3733 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3734 := tape.bill axis 1008296 940421 (P m3733.1) 57 204652 0xdb6dbdddddd836bb6db7dd true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3734 : {n : Nat // e3734 = n} := by
  have h : e3734 = e3734 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f541 := Tape.Logged.note
  (Tape.paid_next m3733.2 (by decide +kernel)
  (Tape.paid_stop m3734.2 (by decide +kernel)))

def e3735 := tape.bill axis 1008296 204652 (sectionQ pool 12334 192) 273 249249 0xeeef40edb6ddb6ddaaad5556da4e9b6daaad557def7bdef757776aaa06aabb6ddb555aaaed6b7bbbbbbb6db6aaba6db76db6d5576db6f767776 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3735 : {n : Nat // e3735 = n} := by
  have h : e3735 = e3735 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3736 := tape.bill axis 1008296 249249 (P m3735.1) 3 248944 0xa9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3736 : {n : Nat // e3736 = n} := by
  have h : e3736 = e3736 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f542 := Tape.Logged.note
  (Tape.paid_next m3735.2 (by decide +kernel)
  (Tape.paid_stop m3736.2 (by decide +kernel)))

def e3737 := tape.bill axis 1008296 248944 (sectionQ pool 12526 192) 301 158683 0x2edb6ed557bbbbbbef7bdef76db6d557def7bdec4576db6f757777bbdddb555eeeeeaf7777776db2fdf7df7ded5576db6edb6daaaf575776aa false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3737 : {n : Nat // e3737 = n} := by
  have h : e3737 = e3737 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3738 := tape.bill axis 1008296 158683 (P m3737.1) 27 214764 0x281aaaedb6d03541d true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3738 : {n : Nat // e3738 = n} := by
  have h : e3738 = e3738 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f543 := Tape.Logged.note
  (Tape.paid_next m3737.2 (by decide +kernel)
  (Tape.paid_stop m3738.2 (by decide +kernel)))

def e3739 := tape.bill axis 1008296 214764 (sectionQ pool 12718 192) 299 416610 0xeeeeeedb6daaaf776ddaaaf7575776db776db6e5b6ef75bbdb555db6d336db7def3bddaaafbded7bbbb776edb6d5b6db555aaaedb6dddddcb9d false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3739 : {n : Nat // e3739 = n} := by
  have h : e3739 = e3739 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3740 := tape.bill axis 1008296 416610 (P m3739.1) 30 176252 0x1339b555aaa81db5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3740 : {n : Nat // e3740 = n} := by
  have h : e3740 = e3740 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f544 := Tape.Logged.note
  (Tape.paid_next m3739.2 (by decide +kernel)
  (Tape.paid_stop m3740.2 (by decide +kernel)))

def e3741 := tape.bill axis 1008296 176252 (sectionQ pool 12910 192) 271 445674 0xdbb6db7bb76eeedbb7def3bded457babbba07bbb777bbb9ba06aabdddcdbb69af7577740f7777776db681db6db555aaa81aaad556aab555db69 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3741 : {n : Nat // e3741 = n} := by
  have h : e3741 = e3741 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3742 := tape.bill axis 1008296 445674 (P m3741.1) 0 445674 0x5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3742 : {n : Nat // e3742 = n} := by
  have h : e3742 = e3742 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f545 := Tape.Logged.note
  (Tape.paid_next m3741.2 (by decide +kernel)
  (Tape.paid_stop m3742.2 (by decide +kernel)))

def e3743 := tape.bill axis 1008296 445674 (sectionQ pool 13102 192) 277 934532 0xaaaedb6deee6eed556aab555aaad5540d5576cb6d557bb9bbbb6db76db6f6eedb5556eeeedeeeeeeedb6ed7777776db6f77776d4576d36d5576 false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3743 : {n : Nat // e3743 = n} := by
  have h : e3743 = e3743 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def e3744 := tape.bill axis 1008296 934532 (P m3743.1) 13 245243 0x16dbb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3744 : {n : Nat // e3744 = n} := by
  have h : e3744 = e3744 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f546 := Tape.Logged.note
  (Tape.paid_next m3743.2 (by decide +kernel)
  (Tape.paid_stop m3744.2 (by decide +kernel)))

def e3745 := tape.bill axis 1008296 245243 (sectionQ pool 13294 192) 250 448806 0x36d03b6db76db681d6adaaaecb6daaaedb6daeeaeef7677740edb6deeeaeed5576db681db6cb555db6cbb2db40f7babddaaad5540f77775 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3745 : {n : Nat // e3745 = n} := by
  have h : e3745 = e3745 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f547 := Tape.Logged.note
  (Tape.paid_stop m3745.2 (by decide +kernel))

def e3746 := tape.bill axis 1008296 448806 (sectionQ pool 13486 192) 209 520453 0x1db65b555aaaedb6d03dd3bdbb6db76db2f577776aab545a8a810396db6aab55503555aaaf7777681db6db51582b76db6d545 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3746 : {n : Nat // e3746 = n} := by
  have h : e3746 = e3746 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f548 := Tape.Logged.note
  (Tape.paid_stop m3746.2 (by decide +kernel))

def e3747 := tape.bill axis 1008296 520453 (sectionQ pool 13678 192) 221 268988 0x1db6dbb69b76db6d5540f7777740d5576db6edb2ddb4db555db6daddddddaa2d5576db76a8b555aaa81aaad554081eeeeeeedb5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3747 : {n : Nat // e3747 = n} := by
  have h : e3747 = e3747 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f549 := Tape.Logged.note
  (Tape.paid_stop m3747.2 (by decide +kernel))

def e3748 := tape.bill axis 1008296 268988 (sectionQ pool 13870 192) 218 480718 0x376d94d5576db6edb6ddb6dbdddddbb6d96aab555db6db34db62ab515eeeeee81aaa81aaaedb6ed556aabb6db40d5540d5562a5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3748 : {n : Nat // e3748 = n} := by
  have h : e3748 = e3748 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f550 := Tape.Logged.note
  (Tape.paid_stop m3748.2 (by decide +kernel))

def e3749 := tape.bill axis 1008296 480718 (sectionQ pool 14062 192) 217 437879 0xd5576db681db65bdddddddb6edeeeeeeedb6daaad5576db681db6dbb6db6aaa0408103b6db769b6f7777776db6819b6db4405 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3749 : {n : Nat // e3749 = n} := by
  have h : e3749 = e3749 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f551 := Tape.Logged.note
  (Tape.paid_stop m3749.2 (by decide +kernel))

def e3750 := tape.bill axis 1008296 437879 (sectionQ pool 14254 192) 174 760494 0xeda6d02040f7777776db681db2da076cb6ed36d03555eeceeed554081aaaedb6d03555aaaedb6daaad556aab555 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3750 : {n : Nat // e3750 = n} := by
  have h : e3750 = e3750 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f552 := Tape.Logged.note
  (Tape.paid_stop m3750.2 (by decide +kernel))

def e3751 := tape.bill axis 1008296 760494 (sectionQ pool 14446 192) 192 959140 0x3555d365a06aab55503555aaaedb2d2aa81db6dbb6db7bbbbbbb6db7691681aaaedb6d03b6db76db68103b6db76db45 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3751 : {n : Nat // e3751 = n} := by
  have h : e3751 = e3751 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f553 := Tape.Logged.note
  (Tape.paid_stop m3751.2 (by decide +kernel))

def e3752 := tape.bill axis 1008296 959140 (sectionQ pool 14638 192) 177 875073 0x355503555eeeeeeedb2daaa81aaae5b6d03555aaaeeeeedaaaedb43b6cb6aab55502076db6d55408103b6cb76db5 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3752 : {n : Nat // e3752 = n} := by
  have h : e3752 = e3752 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f554 := Tape.Logged.note
  (Tape.paid_stop m3752.2 (by decide +kernel))

def e3753 := tape.bill axis 1008296 875073 (sectionQ pool 14830 192) 194 356099 0x3555db2db555aaaedb6daaad5540d156aabb6db6aabb6db76db6d5576db4d5568aa04081eeeeeead94d03555db6db5559 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3753 : {n : Nat // e3753 = n} := by
  have h : e3753 = e3753 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f555 := Tape.Logged.note
  (Tape.paid_stop m3753.2 (by decide +kernel))

def e3754 := tape.bill axis 1008296 356099 (sectionQ pool 15022 192) 160 396624 0xaad556aaa06aabb6db68ab555aaa81aaad5540d5540f777776aaa076db6d5576db6edb6d03b6db40d556aa05 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3754 : {n : Nat // e3754 = n} := by
  have h : e3754 = e3754 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f556 := Tape.Logged.note
  (Tape.paid_stop m3754.2 (by decide +kernel))

def e3755 := tape.bill axis 1008296 396624 (sectionQ pool 15214 192) 182 432959 0x1aaad557bbbbbbb65b6a8bb6db6aaa040d5540f69b77bbbbba06a2bb2db6aabb6d96aab555aaa818aad5576db50205 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3755 : {n : Nat // e3755 = n} := by
  have h : e3755 = e3755 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f557 := Tape.Logged.note
  (Tape.paid_stop m3755.2 (by decide +kernel))

def e3756 := tape.bill axis 1008296 432959 (sectionQ pool 15406 192) 124 506591 0x6a8a06aab55503555025550204081aaad156aabb6db6aab515aaaedb6daaad556aab51503555a1 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3756 : {n : Nat // e3756 = n} := by
  have h : e3756 = e3756 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f558 := Tape.Logged.note
  (Tape.paid_stop m3756.2 (by decide +kernel))

def e3757 := tape.bill axis 1008296 506591 (sectionQ pool 15598 192) 165 567176 0x15db6dbdddddda8a81aaa810206aab555aa2d556aab555aaad54b555ee6eeed5476db6d554081aa89546aab515 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3757 : {n : Nat // e3757 = n} := by
  have h : e3757 = e3757 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f559 := Tape.Logged.note
  (Tape.paid_stop m3757.2 (by decide +kernel))

def e3758 := tape.bill axis 1008296 567176 (sectionQ pool 15790 192) 111 522293 0x103455aaa81aaad556aaa040edb6d8aa81db6da04081aaad554081aaad5540d556aabb6db69 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3758 : {n : Nat // e3758 = n} := by
  have h : e3758 = e3758 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f560 := Tape.Logged.note
  (Tape.paid_stop m3758.2 (by decide +kernel))

def e3759 := tape.bill axis 1008296 522293 (sectionQ pool 15982 192) 152 482821 0xaa06aabb6db76db502040d556aaa06aab55503b65b6aaa040edb6daaa85540edb6ddb6cbb6db6aab555aa9 true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3759 : {n : Nat // e3759 = n} := by
  have h : e3759 = e3759 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def f561 := Tape.Logged.note
  (Tape.paid_stop m3759.2 (by decide +kernel))

def e3760 := tape.bill axis 1008296 482821 (sectionQ pool 16174 192) 110 620654 0x204aa2076db6d556aab55503b6db4081aaa81aaad556aab555aaa8102040d1440d556aa35559 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3760 : {n : Nat // e3760 = n} := by
  have h : e3760 = e3760 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f562 := Tape.Logged.note
  (Tape.paid_stop m3760.2 (by decide +kernel))

def e3761 := tape.bill axis 1008296 620654 (sectionQ pool 16366 192) 111 661399 0x554081db6da04081a8aedb6d02076db5db6db555aaa810355503b6db40d55408103545db6d05 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3761 : {n : Nat // e3761 = n} := by
  have h : e3761 = e3761 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f563 := Tape.Logged.note
  (Tape.paid_stop m3761.2 (by decide +kernel))

def e3762 := tape.bill axis 1008296 661399 (sectionQ pool 16558 192) 121 731018 0x8103555aaad556aab555aa2d556aab555db6db555aaad54408102040d55409556aab555aaad555 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3762 : {n : Nat // e3762 = n} := by
  have h : e3762 = e3762 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f564 := Tape.Logged.note
  (Tape.paid_stop m3762.2 (by decide +kernel))

def e3763 := tape.bill axis 1008296 731018 (sectionQ pool 16750 192) 59 678544 0x555aaa8103515035550204081aaad5540d55408102040d556aaa040d5410205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3763 : {n : Nat // e3763 = n} := by
  have h : e3763 = e3763 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f565 := Tape.Logged.note
  (Tape.paid_stop m3763.2 (by decide +kernel))

def e3764 := tape.bill axis 1008296 678544 (sectionQ pool 16942 192) 120 848725 0x3555aaaedb6d0206aab555aaa81aaad456aaa06aab15502040d556aaa06aaa06aabb6db6aab555 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3764 : {n : Nat // e3764 = n} := by
  have h : e3764 = e3764 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f566 := Tape.Logged.note
  (Tape.paid_stop m3764.2 (by decide +kernel))

def e3765 := tape.bill axis 1008296 848725 (sectionQ pool 17134 192) 106 623117 0x2aab55502040d5576db6d55408103455aaad556aab55503555aaad554081aaad55b55502069 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3765 : {n : Nat // e3765 = n} := by
  have h : e3765 = e3765 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f567 := Tape.Logged.note
  (Tape.paid_stop m3765.2 (by decide +kernel))

def e3766 := tape.bill axis 1008296 623117 (sectionQ pool 17326 192) 99 574100 0x550206aab555aaa81aaad554081aa8d5540d556aaa06aaa06aab555aaa81aaa81aaa81aa9 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3766 : {n : Nat // e3766 = n} := by
  have h : e3766 = e3766 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f568 := Tape.Logged.note
  (Tape.paid_stop m3766.2 (by decide +kernel))

def e3767 := tape.bill axis 1008296 574100 (sectionQ pool 17518 192) 69 968613 0x103555aaad55408ab55502040810206aaa040d554081aaa81aaa81aaa81aaad545 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3767 : {n : Nat // e3767 = n} := by
  have h : e3767 = e3767 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f569 := Tape.Logged.note
  (Tape.paid_stop m3767.2 (by decide +kernel))

def e3768 := tape.bill axis 1008296 968613 (sectionQ pool 17710 192) 71 718997 0x40d5540d556aab55503555020408102040d456aaa06aab55502040d556aaa06a9 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3768 : {n : Nat // e3768 = n} := by
  have h : e3768 = e3768 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f570 := Tape.Logged.note
  (Tape.paid_stop m3768.2 (by decide +kernel))

def e3769 := tape.bill axis 1008296 718997 (sectionQ pool 17902 192) 85 634819 0x140d554081aaa8103555aaad554aab55503555aaa81035550206a2b5550206aab55205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3769 : {n : Nat // e3769 = n} := by
  have h : e3769 = e3769 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f571 := Tape.Logged.note
  (Tape.paid_stop m3769.2 (by decide +kernel))

def e3770 := tape.bill axis 1008296 634819 (sectionQ pool 18094 192) 54 915438 0x1aaa810206aaa040d556aaa040810206aab5550206aaa06aaa06aa0810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3770 : {n : Nat // e3770 = n} := by
  have h : e3770 = e3770 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f572 := Tape.Logged.note
  (Tape.paid_stop m3770.2 (by decide +kernel))

def e3771 := tape.bill axis 1008296 915438 (sectionQ pool 18286 192) 54 808476 0x810206aaa040810355503555aaa81035510206aaa06aaa04081aaa81aaa05 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3771 : {n : Nat // e3771 = n} := by
  have h : e3771 = e3771 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f573 := Tape.Logged.note
  (Tape.paid_stop m3771.2 (by decide +kernel))

def e3772 := tape.bill axis 1008296 808476 (sectionQ pool 18478 192) 63 692247 0x555409556aaa04081aaa8102040d556aab555aaa810206aaa040d55408102069 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3772 : {n : Nat // e3772 = n} := by
  have h : e3772 = e3772 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f574 := Tape.Logged.note
  (Tape.paid_stop m3772.2 (by decide +kernel))

def e3773 := tape.bill axis 1008296 692247 (sectionQ pool 18670 192) 63 955608 0x55aaa810204081aaad556aaa06aaa04081035550204081aaad556aaa04081aa9 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3773 : {n : Nat // e3773 = n} := by
  have h : e3773 = e3773 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f575 := Tape.Logged.note
  (Tape.paid_stop m3773.2 (by decide +kernel))

def e3774 := tape.bill axis 1008296 955608 (sectionQ pool 18862 192) 68 728225 0xd55408103555aaad556aaa04081aaa81aaad556aab51502040810355502040819 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3774 : {n : Nat // e3774 = n} := by
  have h : e3774 = e3774 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f576 := Tape.Logged.note
  (Tape.paid_stop m3774.2 (by decide +kernel))

def e3775 := tape.bill axis 1008296 728225 (sectionQ pool 19054 192) 64 760802 0xaa8102040d556aaa06aaa06aaa04081035550206aaa06aaa040d556aab550205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3775 : {n : Nat // e3775 = n} := by
  have h : e3775 = e3775 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f577 := Tape.Logged.note
  (Tape.paid_stop m3775.2 (by decide +kernel))

def e3776 := tape.bill axis 1008296 760802 (sectionQ pool 19246 192) 43 866874 0x35550204081020408103555035550206aaa06aaa0408103555aaa810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3776 : {n : Nat // e3776 = n} := by
  have h : e3776 = e3776 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f578 := Tape.Logged.note
  (Tape.paid_stop m3776.2 (by decide +kernel))

def e3777 := tape.bill axis 1008296 866874 (sectionQ pool 19438 192) 29 966228 0x1556aaa06aaa04081020408102040d55408102040810206aa0810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3777 : {n : Nat // e3777 = n} := by
  have h : e3777 = e3777 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f579 := Tape.Logged.note
  (Tape.paid_stop m3777.2 (by decide +kernel))

def e3778 := tape.bill axis 1008296 966228 (sectionQ pool 19630 192) 60 919247 0x206aab5550355502040d554081aaad556aaa04081aaa81aaa810206aa810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3778 : {n : Nat // e3778 = n} := by
  have h : e3778 = e3778 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f580 := Tape.Logged.note
  (Tape.paid_stop m3778.2 (by decide +kernel))

def e3779 := tape.bill axis 1008296 919247 (sectionQ pool 19822 192) 24 879802 0x204081aaa81020408102040810355503555035508102040810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3779 : {n : Nat // e3779 = n} := by
  have h : e3779 = e3779 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f581 := Tape.Logged.note
  (Tape.paid_stop m3779.2 (by decide +kernel))

def e3780 := tape.bill axis 1008296 879802 (sectionQ pool 20014 192) 36 845280 0x10206aaa040810204081aaad55408102040d55408103555aa80810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3780 : {n : Nat // e3780 = n} := by
  have h : e3780 = e3780 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f582 := Tape.Logged.note
  (Tape.paid_stop m3780.2 (by decide +kernel))

def e3781 := tape.bill axis 1008296 845280 (sectionQ pool 20206 192) 18 946036 0x206aaa04081020408102040810204081aaa8102040810206aa205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3781 : {n : Nat // e3781 = n} := by
  have h : e3781 = e3781 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f583 := Tape.Logged.note
  (Tape.paid_stop m3781.2 (by decide +kernel))

def e3782 := tape.bill axis 1008296 946036 (sectionQ pool 20398 192) 41 960507 0x10206aaa06aab5550206aaa0408102040810204081aaa8102040d556a9 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3782 : {n : Nat // e3782 = n} := by
  have h : e3782 = e3782 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f584 := Tape.Logged.note
  (Tape.paid_stop m3782.2 (by decide +kernel))

def e3783 := tape.bill axis 1008296 960507 (sectionQ pool 20590 192) 25 937512 0x14081aaa8102040d5540d554081020408102040810206aa40810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3783 : {n : Nat // e3783 = n} := by
  have h : e3783 = e3783 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f585 := Tape.Logged.note
  (Tape.paid_stop m3783.2 (by decide +kernel))

def e3784 := tape.bill axis 1008296 937512 (sectionQ pool 20782 192) 18 949624 0x10204081aaa81035550204081020408102040810204081aa8205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3784 : {n : Nat // e3784 = n} := by
  have h : e3784 = e3784 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f586 := Tape.Logged.note
  (Tape.paid_stop m3784.2 (by decide +kernel))

def e3785 := tape.bill axis 1008296 949624 (sectionQ pool 20974 192) 18 979767 0x810355502040d554081020408102040810204081020408103555 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3785 : {n : Nat // e3785 = n} := by
  have h : e3785 = e3785 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f587 := Tape.Logged.note
  (Tape.paid_stop m3785.2 (by decide +kernel))

def e3786 := tape.bill axis 1008296 979767 (sectionQ pool 21166 42) 0 979767 0x20408102040 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3786 : {n : Nat // e3786 = n} := by
  have h : e3786 = e3786 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f588 := Tape.Logged.note
  (Tape.paid_stop m3786.2 (by decide +kernel))

def e3787 := tape.bill axis 1008296 979767 (sectionQ pool 21208 192) 18 978370 0x2aaa040810206aaa040810206aa10204081020408102040810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3787 : {n : Nat // e3787 = n} := by
  have h : e3787 = e3787 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f589 := Tape.Logged.note
  (Tape.paid_stop m3787.2 (by decide +kernel))

def e3788 := tape.bill axis 1008296 978370 (sectionQ pool 21400 67) 0 978370 0x40810204081020408 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3788 : {n : Nat // e3788 = n} := by
  have h : e3788 = e3788 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f590 := Tape.Logged.note
  (Tape.paid_stop m3788.2 (by decide +kernel))

def e3789 := tape.bill axis 1008296 978370 (sectionQ pool 21467 192) 30 996325 0x2aaa040d55408102040d554081aaa81aa84081020408102040810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3789 : {n : Nat // e3789 = n} := by
  have h : e3789 = e3789 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f591 := Tape.Logged.note
  (Tape.paid_stop m3789.2 (by decide +kernel))

def e3790 := tape.bill axis 1008296 996325 (sectionQ pool 21659 74) 0 996325 0x2040810204081020408 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3790 : {n : Nat // e3790 = n} := by
  have h : e3790 = e3790 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f592 := Tape.Logged.note
  (Tape.paid_stop m3790.2 (by decide +kernel))

def e3791 := tape.bill axis 1008296 996325 (sectionQ pool 21733 192) 6 1008296 0x2aa10204081020408102040810204081020408102040810205 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3791 : {n : Nat // e3791 = n} := by
  have h : e3791 = e3791 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f593 := Tape.Logged.note
  (Tape.paid_stop m3791.2 (by decide +kernel))

def e3792 := tape.bill axis 1008296 1008296 (sectionQ pool 21925 192) 0 1008296 0x20408102040810204081020408102040810204081020408 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3792 : {n : Nat // e3792 = n} := by
  have h : e3792 = e3792 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f594 := Tape.Logged.note
  (Tape.paid_stop m3792.2 (by decide +kernel))

def e3793 := tape.bill axis 1008296 1008296 (sectionQ pool 22117 14) 0 1008296 0x81 true

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def m3793 : {n : Nat // e3793 = n} := by
  have h : e3793 = e3793 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def f595 := Tape.Logged.note
  (Tape.paid_stop m3793.2 (by decide +kernel))

def a837 := [R m3654.1,m3653a.1,m3653b.1,R m3652.1,m3651a.1]

def b837 := (U a837).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c837 : {n : Nat // b837 = n} := by
  have h : b837 = b837 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g837 := Sparse.Dispatch.restored c837.2 (by decide +kernel)

def a838 := [m3651b.1,R m3650.1,m3649a.1,m3649b.1,R m3648.1]

def b838 := (U a838).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c838 : {n : Nat // b838 = n} := by
  have h : b838 = b838 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g838 := Sparse.Dispatch.restored c838.2 (by decide +kernel)

def a839 := [m3647a.1,m3647b.1,R m3646.1,R m3645.1,m3644a.1,m3644b.1,R m3643.1]

def b839 := (U a839).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c839 : {n : Nat // b839 = n} := by
  have h : b839 = b839 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g839 := Sparse.Dispatch.restored c839.2 (by decide +kernel)

def a840 := [R m3642.1,m3641a.1,m3641b.1,R m3640.1,R m3639.1,m3638a.1]

def b840 := (U a840).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c840 : {n : Nat // b840 = n} := by
  have h : b840 = b840 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g840 := Sparse.Dispatch.restored c840.2 (by decide +kernel)

def a841 := [m3638b.1,R m3637.1,R m3636.1,m3635a.1,m3635b.1,R m3634.1,R m3633.1]

def b841 := (U a841).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c841 : {n : Nat // b841 = n} := by
  have h : b841 = b841 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g841 := Sparse.Dispatch.restored c841.2 (by decide +kernel)

def a842 := [m3632a.1,m3632b.1,R m3631.1,R m3630.1,m3629a.1,m3629b.1,R m3628.1]

def b842 := (U a842).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c842 : {n : Nat // b842 = n} := by
  have h : b842 = b842 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g842 := Sparse.Dispatch.restored c842.2 (by decide +kernel)

def a843 := [R m3627.1,m3626a.1,m3626b.1,R m3625.1,R m3624.1,m3623a.1]

def b843 := (U a843).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c843 : {n : Nat // b843 = n} := by
  have h : b843 = b843 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g843 := Sparse.Dispatch.restored c843.2 (by decide +kernel)

def a844 := [m3623b.1,R m3622.1,R m3621.1,m3620a.1,m3620b.1,R m3619.1]

def b844 := (U a844).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c844 : {n : Nat // b844 = n} := by
  have h : b844 = b844 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g844 := Sparse.Dispatch.restored c844.2 (by decide +kernel)

def a845 := [R m3618.1,m3617a.1,m3617b.1,R m3616.1,R m3615.1,m3614a.1]

def b845 := (U a845).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c845 : {n : Nat // b845 = n} := by
  have h : b845 = b845 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g845 := Sparse.Dispatch.restored c845.2 (by decide +kernel)

def a846 := [m3614b.1,R m3706.1,m3705a.1,m3705b.1,R m3704.1,m3703a.1]

def b846 := (U a846).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c846 : {n : Nat // b846 = n} := by
  have h : b846 = b846 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g846 := Sparse.Dispatch.restored c846.2 (by decide +kernel)

def a847 := [m3703b.1,R m3702.1,m3701a.1,m3701b.1,R m3700.1,m3699a.1]

def b847 := (U a847).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c847 : {n : Nat // b847 = n} := by
  have h : b847 = b847 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g847 := Sparse.Dispatch.restored c847.2 (by decide +kernel)

def a848 := [m3699b.1,R m3698.1,m3697a.1,m3697b.1,R m3696.1,m3695a.1]

def b848 := (U a848).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c848 : {n : Nat // b848 = n} := by
  have h : b848 = b848 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g848 := Sparse.Dispatch.restored c848.2 (by decide +kernel)

def a849 := [m3695b.1,R m3694.1,m3693a.1,m3693b.1,R m3692.1,m3691a.1]

def b849 := (U a849).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c849 : {n : Nat // b849 = n} := by
  have h : b849 = b849 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g849 := Sparse.Dispatch.restored c849.2 (by decide +kernel)

def a850 := [m3691b.1,R m3690.1,m3689a.1,m3689b.1,R m3688.1,m3687a.1]

def b850 := (U a850).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c850 : {n : Nat // b850 = n} := by
  have h : b850 = b850 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g850 := Sparse.Dispatch.restored c850.2 (by decide +kernel)

def a851 := [m3687b.1,R m3686.1,m3685a.1,m3685b.1,R m3684.1,m3683a.1]

def b851 := (U a851).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c851 : {n : Nat // b851 = n} := by
  have h : b851 = b851 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g851 := Sparse.Dispatch.restored c851.2 (by decide +kernel)

def a852 := [m3683b.1,R m3682.1,m3681a.1,m3681b.1,R m3680.1,m3679a.1]

def b852 := (U a852).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c852 : {n : Nat // b852 = n} := by
  have h : b852 = b852 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g852 := Sparse.Dispatch.restored c852.2 (by decide +kernel)

def a853 := [m3679b.1,R m3678.1,m3677a.1,m3677b.1,R m3676.1]

def b853 := (U a853).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c853 : {n : Nat // b853 = n} := by
  have h : b853 = b853 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g853 := Sparse.Dispatch.restored c853.2 (by decide +kernel)

def a854 := [m3675a.1,m3675b.1,R m3674.1,m3673a.1,m3673b.1]

def b854 := (U a854).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c854 : {n : Nat // b854 = n} := by
  have h : b854 = b854 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g854 := Sparse.Dispatch.restored c854.2 (by decide +kernel)

def a855 := [R m3672.1,m3671a.1,m3671b.1,R m3670.1,m3669a.1]

def b855 := (U a855).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c855 : {n : Nat // b855 = n} := by
  have h : b855 = b855 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g855 := Sparse.Dispatch.restored c855.2 (by decide +kernel)

def a856 := [m3669b.1,R m3668.1,m3667a.1,m3667b.1,R m3666.1]

def b856 := (U a856).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c856 : {n : Nat // b856 = n} := by
  have h : b856 = b856 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g856 := Sparse.Dispatch.restored c856.2 (by decide +kernel)

def a857 := [m3665a.1,m3665b.1,R m3664.1,m3663a.1,m3663b.1]

def b857 := (U a857).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c857 : {n : Nat // b857 = n} := by
  have h : b857 = b857 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g857 := Sparse.Dispatch.restored c857.2 (by decide +kernel)

def a858 := [R m3662.1,m3661a.1,m3661b.1,R m3660.1,m3659a.1]

def b858 := (U a858).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c858 : {n : Nat // b858 = n} := by
  have h : b858 = b858 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g858 := Sparse.Dispatch.restored c858.2 (by decide +kernel)

def a859 := [m3659b.1,R m3658.1,m3657a.1,m3657b.1,R m3656.1]

def b859 := (U a859).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c859 : {n : Nat // b859 = n} := by
  have h : b859 = b859 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g859 := Sparse.Dispatch.restored c859.2 (by decide +kernel)

def a860 := [m3655a.1,m3655b.1,R m3708.1,R m3707.1,R m3710.1,R m3709.1]

def b860 := (U a860).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c860 : {n : Nat // b860 = n} := by
  have h : b860 = b860 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g860 := Sparse.Dispatch.restored c860.2 (by decide +kernel)

def a861 := [R m3712.1,R m3711.1,R m3714.1,R m3713.1,R m3716.1,R m3715.1,R m3718.1]

def b861 := (U a861).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c861 : {n : Nat // b861 = n} := by
  have h : b861 = b861 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g861 := Sparse.Dispatch.restored c861.2 (by decide +kernel)

def a862 := [R m3717.1,R m3720.1,R m3719.1,R m3722.1,R m3721.1,R m3724.1]

def b862 := (U a862).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c862 : {n : Nat // b862 = n} := by
  have h : b862 = b862 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g862 := Sparse.Dispatch.restored c862.2 (by decide +kernel)

def a863 := [R m3723.1,R m3726.1,R m3725.1,R m3728.1,R m3727.1,R m3730.1]

def b863 := (U a863).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c863 : {n : Nat // b863 = n} := by
  have h : b863 = b863 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g863 := Sparse.Dispatch.restored c863.2 (by decide +kernel)

def a864 := [R m3729.1,R m3732.1,R m3731.1,R m3734.1,R m3733.1,R m3736.1,R m3735.1]

def b864 := (U a864).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c864 : {n : Nat // b864 = n} := by
  have h : b864 = b864 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g864 := Sparse.Dispatch.restored c864.2 (by decide +kernel)

def a865 := [R m3738.1,R m3737.1,R m3740.1,R m3739.1,R m3742.1,R m3741.1,R m3744.1,R m3743.1]

def b865 := (U a865).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c865 : {n : Nat // b865 = n} := by
  have h : b865 = b865 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g865 := Sparse.Dispatch.restored c865.2 (by decide +kernel)

def a866 := [R m3745.1,R m3746.1,R m3747.1,R m3748.1,R m3749.1]

def b866 := (U a866).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c866 : {n : Nat // b866 = n} := by
  have h : b866 = b866 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g866 := Sparse.Dispatch.restored c866.2 (by decide +kernel)

def a867 := [R m3750.1,R m3751.1,R m3752.1,R m3753.1,R m3754.1]

def b867 := (U a867).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c867 : {n : Nat // b867 = n} := by
  have h : b867 = b867 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g867 := Sparse.Dispatch.restored c867.2 (by decide +kernel)

def a868 := [R m3755.1,R m3756.1,R m3757.1,R m3758.1,R m3759.1,R m3760.1]

def b868 := (U a868).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c868 : {n : Nat // b868 = n} := by
  have h : b868 = b868 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g868 := Sparse.Dispatch.restored c868.2 (by decide +kernel)

def a869 := [R m3761.1,R m3762.1,R m3763.1,R m3764.1,R m3765.1,R m3766.1,R m3767.1]

def b869 := (U a869).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c869 : {n : Nat // b869 = n} := by
  have h : b869 = b869 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g869 := Sparse.Dispatch.restored c869.2 (by decide +kernel)

def a870 := [R m3768.1,R m3769.1,R m3770.1,R m3771.1,R m3772.1,R m3773.1,R m3774.1,R m3775.1]

def b870 := (U a870).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c870 : {n : Nat // b870 = n} := by
  have h : b870 = b870 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g870 := Sparse.Dispatch.restored c870.2 (by decide +kernel)

def a871 := [R m3776.1,R m3777.1,R m3778.1,R m3779.1,R m3780.1,R m3781.1,R m3782.1,R m3783.1,R m3784.1]

def b871 := (U a871).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c871 : {n : Nat // b871 = n} := by
  have h : b871 = b871 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g871 := Sparse.Dispatch.restored c871.2 (by decide +kernel)

def a872 := [R m3785.1,R m3786.1,R m3787.1,R m3788.1,R m3789.1,R m3790.1,R m3791.1,R m3792.1,R m3793.1]

def b872 := (U a872).pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
noncomputable def c872 : {n : Nat // b872 = n} := by
  have h : b872 = b872 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def g872 := Sparse.Dispatch.restored c872.2 (by decide +kernel)

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def leg22 := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f526 f527) (Tape.Folder.link f528 f529)) (Tape.Folder.link (Tape.Folder.link f530 f531) (Tape.Folder.link f532 f533))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f534 f535) (Tape.Folder.link f536 f537)) (Tape.Folder.link (Tape.Folder.link f538 f539) (Tape.Folder.link f540 (Tape.Folder.link f541 f542))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f543 f544) (Tape.Folder.link f545 f546)) (Tape.Folder.link (Tape.Folder.link f547 f548) (Tape.Folder.link f549 (Tape.Folder.link f550 f551)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f552 f553) (Tape.Folder.link f554 f555)) (Tape.Folder.link (Tape.Folder.link f556 f557) (Tape.Folder.link f558 (Tape.Folder.link f559 f560)))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f561 f562) (Tape.Folder.link f563 f564)) (Tape.Folder.link (Tape.Folder.link f565 f566) (Tape.Folder.link f567 f568))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f569 f570) (Tape.Folder.link f571 f572)) (Tape.Folder.link (Tape.Folder.link f573 f574) (Tape.Folder.link f575 (Tape.Folder.link f576 f577))))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f578 f579) (Tape.Folder.link f580 f581)) (Tape.Folder.link (Tape.Folder.link f582 f583) (Tape.Folder.link f584 (Tape.Folder.link f585 f586)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link f587 f588) (Tape.Folder.link f589 f590)) (Tape.Folder.link (Tape.Folder.link f591 f592) (Tape.Folder.link f593 (Tape.Folder.link f594 f595)))))))

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def gathered22 := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g837 g838) (TotalsOf.link g839 g840)) (TotalsOf.link (TotalsOf.link g841 g842) (TotalsOf.link g843 (TotalsOf.link g844 g845)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g846 g847) (TotalsOf.link g848 g849)) (TotalsOf.link (TotalsOf.link g850 g851) (TotalsOf.link g852 (TotalsOf.link g853 g854))))) (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link g855 g856) (TotalsOf.link g857 g858)) (TotalsOf.link (TotalsOf.link g859 g860) (TotalsOf.link g861 (TotalsOf.link g862 g863)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link g864 g865) (TotalsOf.link g866 g867)) (TotalsOf.link (TotalsOf.link g868 g869) (TotalsOf.link g870 (TotalsOf.link g871 g872))))))

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def total22 : TotalsOf leg22.logs := gathered22

def checkpoint22 := total22.value.pack

set_option maxRecDepth 128000 in
set_option maxHeartbeats 10000000 in
def cache22 : {n : Nat // checkpoint22 = n} := by
  have h : checkpoint22 = checkpoint22 := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

def net22 := total22.cache cache22.2 (by decide +kernel)

end
end ReciprocalSeed.Bridge.InitialData
