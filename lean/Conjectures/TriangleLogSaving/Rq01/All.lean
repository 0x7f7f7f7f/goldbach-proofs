import Conjectures.TriangleLogSaving.Rq01.Logic
import Conjectures.TriangleLogSaving.Rq01.CheckA
import Conjectures.TriangleLogSaving.Rq01.CheckB
import Conjectures.TriangleLogSaving.Rq01.CheckC
import Conjectures.TriangleLogSaving.Rq01.CheckD
import Conjectures.TriangleLogSaving.Rq01.CheckE
import Conjectures.TriangleLogSaving.Rq01.CheckF
import Conjectures.TriangleLogSaving.Rq01.CheckG
import Conjectures.TriangleLogSaving.Rq01.CheckH
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

private def locus : List ℕ := [4,5,7,9,10,11,12,13,14,15,16,19,21,23,26,27,30,33,36,38,39,41,42,44,45,46,54,55,57,58,59,60,61,63,65,67,71,72,74,78,79,80,86,88,89,91,92,94,96,97,99,100,101,103,104,106,109,111,112,114,119,121,123,128,131,132,133,136,137,142,143,145,146,148,150,152,153,155,158,159,160,161,162,164,165,167]

set_option maxRecDepth 4096 in
private lemma full :
    ∀ x ∈ D, (RGTwo.code x = 1 ∨ RGTwo.code x = 3) → x ∈ locus := by
  decide +kernel

set_option maxRecDepth 4096 in
private lemma certified : ∀ x ∈ locus, Result x := by
  simp only [locus, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨result_of cert4,
    result_of cert5,
    result_of cert7,
    result_of cert9,
    result_of cert10,
    result_of cert11,
    result_of cert12,
    result_of cert13,
    result_of cert14,
    result_of cert15,
    result_of cert16,
    result_of cert19,
    result_of cert21,
    result_of cert23,
    result_of cert26,
    result_of cert27,
    result_of cert30,
    result_of cert33,
    result_of cert36,
    result_of cert38,
    result_of cert39,
    result_of cert41,
    result_of cert42,
    result_of cert44,
    result_of cert45,
    result_of cert46,
    result_of cert54,
    result_of cert55,
    result_of cert57,
    result_of cert58,
    result_of cert59,
    result_of cert60,
    result_of cert61,
    result_of cert63,
    result_of cert65,
    result_of cert67,
    result_of cert71,
    result_of cert72,
    result_of cert74,
    result_of cert78,
    result_of cert79,
    result_of cert80,
    result_of cert86,
    result_of cert88,
    result_of cert89,
    result_of cert91,
    result_of cert92,
    result_of cert94,
    result_of cert96,
    result_of cert97,
    result_of cert99,
    result_of cert100,
    result_of cert101,
    result_of cert103,
    result_of cert104,
    result_of cert106,
    result_of cert109,
    result_of cert111,
    result_of cert112,
    result_of cert114,
    result_of cert119,
    result_of cert121,
    result_of cert123,
    result_of cert128,
    result_of cert131,
    result_of cert132,
    result_of cert133,
    result_of cert136,
    result_of cert137,
    result_of cert142,
    result_of cert143,
    result_of cert145,
    result_of cert146,
    result_of cert148,
    result_of cert150,
    result_of cert152,
    result_of cert153,
    result_of cert155,
    result_of cert158,
    result_of cert159,
    result_of cert160,
    result_of cert161,
    result_of cert162,
    result_of cert164,
    result_of cert165,
    result_of cert167⟩

theorem expansion {x : ℕ} {C Y : Finset ℕ} (hc : regular C) (hy : fills x Y) :
    ∃ a ∈ zeros \ C, ∃ b ∈ Y, inexpensive x a b :=
  certified x (full x hy.1 hy.2.1) C Y hc hy
end Mend
