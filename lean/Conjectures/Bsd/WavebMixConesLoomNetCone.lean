import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixConesLoomNetCone :
    ((∀ {W : Conjectures.Bsd.SeedC03.Coh} {Λ : Type} (l : Conjectures.Bsd.MegaC14C15.Cones.Loom W Λ) (Bx : Conjectures.Bsd.SeedC04.Box) (w : ℝ), Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w = l.R.S Bx w * l.Z ∧ (Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).lo = ⊥ ∧ (Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).hi = (W.η.ob (Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w)).full ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, (Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).box A = (W.η.arr (l.R.res Bx A w)).ker * (W.η.ob l.Z).full) ∧ (∀ (i : ℕ) (g : Λ) (d : ℝ), (Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).y i g d = l.packY i Bx w g d * (W.η.ob l.Z).full) ∧ (∀ (i : ℕ) (g : Λ) (d : ℝ), (Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).z i g d = (W.η.ob (l.R.S Bx w)).full * l.packZ i g d) ∧ Conjectures.Bsd.MegaC14C15.Cones.Loom.mult l = l.R.ρ * W.r l.Z ∧ ∀ [W.Here] (p : Nat.Primes) (d : ℝ), (Conjectures.Bsd.MegaC14C15.Cones.Loom.locNet l Bx w p d).lo = ⊥ ∧ (Conjectures.Bsd.MegaC14C15.Cones.Loom.locNet l Bx w p d).hi = ((W.place (some p)).red d (Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w)).full ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, (Conjectures.Bsd.MegaC14C15.Cones.Loom.locNet l Bx w p d).box A = (W.place (some p)).spec d (Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w) ((Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).box A)) ∧ (∀ (i : ℕ) (g : Λ) (x : ℝ), (Conjectures.Bsd.MegaC14C15.Cones.Loom.locNet l Bx w p d).y i g x = (W.place (some p)).spec d (Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w) ((Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).y i g x)) ∧ ∀ (i : ℕ) (g : Λ) (x : ℝ), (Conjectures.Bsd.MegaC14C15.Cones.Loom.locNet l Bx w p d).z i g x = (W.place (some p)).spec d (Conjectures.Bsd.MegaC14C15.Cones.Loom.obj l Bx w) ((Conjectures.Bsd.MegaC14C15.Cones.Loom.net l Bx w).z i g x)) ∧ (∀ {Λ L : Type} [Lattice L] [InfSet L] [SupSet L] (n : Conjectures.Bsd.MegaC14C15.Cones.Net Λ L) (Bx : Conjectures.Bsd.SeedC04.Box) (p : Conjectures.Bsd.MegaC14C15.Cones.Pairing Λ) (t : Conjectures.Bsd.MegaC14C15.Cones.Test), Conjectures.Bsd.MegaC14C15.Cones.Net.cone n Bx p t = Conjectures.Bsd.MegaC14C15.Cones.Net.span n p t.s (fun r => Conjectures.Bsd.MegaC14C15.Cones.Grant.Valid r Bx t.s ∧ ∀ x ∈ (Conjectures.Bsd.MegaC14C15.Cones.boxCell r.b).closed, Conjectures.Bsd.MegaC14C15.Cones.Grant.cost r t.s x.1 ≤ Conjectures.Bsd.MegaC14C15.Cones.Price.surplus t.price x)) ∧ ∀ {C : Conjectures.Bsd.SeedC03.Sheet} [InfSet C.Cut] [SupSet C.Cut] {Λ : Type} (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut) (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ), Conjectures.Bsd.MegaC14C15.horizontalCut X p Z g e = sInf (insert X.full ((fun d : ℕ → ℝ => Conjectures.Bsd.MegaC14C15.Fan.fjoinOf ⊥ Z fun i => p i (g i) (d i)) '' {d | (∀ i ∈ Z, 0 ≤ d i) ∧ ∑ i ∈ Z, d i ≤ e}))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W Λ l Bx w
    refine ⟨rfl, rfl, rfl, fun A => rfl,
      fun i g d => rfl, fun i g d => rfl, rfl, ?_⟩
    intro _ p d
    exact ⟨rfl, rfl, fun A => rfl, fun i g x => rfl,
      fun i g x => rfl⟩
  · intro Λ L _ _ _ n Bx p t
    rfl
  · intro C _ _ Λ X p Z g e
    rfl
