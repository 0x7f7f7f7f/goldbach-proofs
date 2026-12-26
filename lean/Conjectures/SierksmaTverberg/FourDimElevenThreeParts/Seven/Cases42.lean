import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Seven.Core

/- Seven-row words, width 4, minimum distance 2.
The lookup has 3 entries. The last step checks the supplied permutations. -/

namespace ElevenGeom.Seven
open ElevenGeom.Recovery
open ElevenGeom.Seven.Fast
variable {C : Type}

def sheet42 : Sheet := ⟨
  0x1b,
  0x102030405060708090a0b0c0d0e0f101112131415161718191a,
  0x4f1344811c421003c0e8380d4300b82a0a0260882006c18058140400e0240800c01,
  0x111111111111111111111111111,
  0x111000000111111000111111111100110111100110111100110111011101011101011011011011101,
  0x200000000000000000000000000eff610000000000000000000000fb7a05e53100000000000000000c9a5b6ff7d36310000000000000a7dfef935efe7db231000000000e977fbdfeb37dfeda4e41000000ff7bedd3ebeda4977f5b6ff7010⟩

def tabs42 : List (ℕ × Tag) := [
  (0x480f0350b82203801, ⟨0xa599542418422a, 0x1ac688, 0x53⟩),
  (0x48100300a02203808, ⟨0xa521840018425a, 0x1ac688, 0x53⟩),
  (0x480f0380a01805008, ⟨0xa599690096665a, 0x1ac688, 0x53⟩)]

set_option maxHeartbeats 8000000 in
lemma basePassed42 : baseCheck sheet42 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
lemma lanes42 : checkPlanes sheet42 planes4 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
lemma links42 : checkEdges sheet42 planes4 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
lemma pruned42 : search sheet42 rules4 4 3
    (descend sheet42 (inspect 4 shapes4 (fetch tabs42)) 4) = true :=
  by decide +kernel

lemma edges42 : Edges sheet42 4 2 :=
  packed_ok planes4 (by decide) (by decide) (base_ok basePassed42) lanes42 links42

theorem classify42 [Fintype C] {L : ℕ} {z : C → Nine.B → K}
    (h : SevenFrame L z) (hm : Fintype.card C = 4) :
    Lists 4 shapes4 z :=
  Fast.search_ok h hm (by decide) (.inl le_rfl)
    (base_ok basePassed42) edges42 (rules_ok checkedRules4)
    (covers_simple (base_ok basePassed42) edges42 4 _) (by decide) pruned42

end ElevenGeom.Seven
