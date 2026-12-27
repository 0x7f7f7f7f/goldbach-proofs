import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixEndpointGeometry :
    (∀ {a : ℕ} (v : Fin a → ℤ) (m zm : Fin a → ℕ) (c : Fin a → ℚ) (L : Conjectures.Bsd.SeedEcTower.HMat ℕ) (i : Fin a) (p : Fin a × Conjectures.Bsd.MegaC14C15.LitMult.Coord), Conjectures.Bsd.MegaC14C15.Endpoint.dbl L = L + L ∧ Conjectures.Bsd.MegaC14C15.Endpoint.depth a = 8 * a ∧ Conjectures.Bsd.MegaC14C15.Endpoint.mass v = ∑ i, (v i).natAbs ^ 2 ∧ Conjectures.Bsd.MegaC14C15.Endpoint.scale v = 10 * Conjectures.Bsd.MegaC14C15.Endpoint.depth a * Conjectures.Bsd.MegaC14C15.Endpoint.mass v ∧ Conjectures.Bsd.MegaC14C15.Endpoint.center a = Conjectures.Bsd.MegaC14C15.Endpoint.depth a • Conjectures.Bsd.SeedEcTower.HMat.diagId {0} ∧ Conjectures.Bsd.MegaC14C15.Endpoint.z i = (Conjectures.Bsd.MegaC14C15.Mix.startPost i).z ∧ Conjectures.Bsd.MegaC14C15.Endpoint.fr a = Finset.univ.sup (fun i : Fin a => (Conjectures.Bsd.MegaC14C15.Mix.startPost i).fr) ∧ Conjectures.Bsd.MegaC14C15.Endpoint.row v = ∑ i, (v i : ℚ) • Conjectures.Bsd.SeedEcTower.QMat.unitRow (Conjectures.Bsd.MegaC14C15.Mix.startPost i).z ∧ Conjectures.Bsd.MegaC14C15.Endpoint.S v = (Conjectures.Bsd.MegaC14C15.Endpoint.depth a : ℚ) • (Conjectures.Bsd.MegaC14C15.Endpoint.row v).sq ∧ Conjectures.Bsd.MegaC14C15.Endpoint.yi m c i = (m i : ℚ) • (Conjectures.Bsd.MegaC14C15.Mix.startPost i).ray (c i) ∧ Conjectures.Bsd.MegaC14C15.Endpoint.Q m c = ∑ i, Conjectures.Bsd.MegaC14C15.Endpoint.yi m c i ∧ Conjectures.Bsd.MegaC14C15.Endpoint.diagonal zm m = ∑ i, (m i : ℚ) • (Conjectures.Bsd.SeedEcTower.QMat.unitRow (zm i)).sq ∧ Conjectures.Bsd.MegaC14C15.Endpoint.dec zm p = p.2.width (zm p.1) 2 ∧ ∀ {ι : Type} {X : Type} (f : ι → X) (x : X) (j : ι), Conjectures.Bsd.MegaC14C15.Endpoint.also f x none = x ∧ Conjectures.Bsd.MegaC14C15.Endpoint.also f x (some j) = f j) := by
  intro a v m zm c L i p
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun f x j => ⟨rfl, rfl⟩⟩
