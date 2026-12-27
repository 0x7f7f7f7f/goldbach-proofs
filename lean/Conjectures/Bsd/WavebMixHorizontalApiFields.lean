import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixHorizontalApiFields :
    ((∀ [Conjectures.Bsd.MegaC14C15.HorizontalAPI] (W : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Coords W] (Ec : Conjectures.Bsd.SeedEcTower.Curve), Nonempty (Conjectures.Bsd.MegaC14C15.HorizontalData W Ec)) ∧ ∀ [Conjectures.Bsd.MegaC14C15.HorizontalAPI] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] {Ec : Conjectures.Bsd.SeedEcTower.Curve} (hd : Conjectures.Bsd.MegaC14C15.HorizontalData W Ec) {s t : Finset ℕ} {A Bv : Conjectures.Bsd.SeedEcTower.HMat ℕ}, Conjectures.Bsd.MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A) ∧ W.r (hd.horiz A) = Conjectures.Bsd.MegaC14C15.hmatDet (A.restr s) ∧ hd.horiz 0 = 1 ∧ (∀ (i : ℕ) {q : ℚ}, 0 < q → hd.horiz (q • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) = hd.unary i q) ∧ (Conjectures.Bsd.MegaC14C15.hmatPD Bv t → Disjoint s t → hd.horiz (A + Bv) = hd.horiz A * hd.horiz Bv)) := by
  refine ⟨?_, ?_⟩
  · intro _ W _ Ec
    exact HorizontalAPI.data W Ec
  · intro _ W _ Ec hd s t A Bv hA
    exact ⟨HorizontalAPI.neutral_horiz hd hA,
    HorizontalAPI.r_horiz hd hA, HorizontalAPI.horiz_zero hd,
    fun i _ hq => HorizontalAPI.horiz_axis hd i hq,
    fun hB hdis => HorizontalAPI.horiz_add hd hA hB hdis⟩
