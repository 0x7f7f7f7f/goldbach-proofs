import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! A span of commuting semisimple operators consists of diagonalizable
operators over an algebraically closed field. -/

namespace PW

theorem span_diagonal {k V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : Set (Module.End k V)) (hs : ∀ x ∈ S, x.IsSemisimple)
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (D : Module.End k V) (hd : D ∈ Submodule.span k S) :
    (⨆ μ : k, D.eigenspace μ) = ⊤ := by
  have hspan (x : Module.End k V) (hx : ∀ y ∈ S, Commute x y)
      (z : Module.End k V) (hz : z ∈ Submodule.span k S) : Commute x z := by
    induction hz using Submodule.span_induction with
    | mem y hy => exact hx y hy
    | zero => exact Commute.zero_right _
    | add _ _ _ _ hu hv => exact hu.add_right hv
    | smul a _ _ hu => exact hu.smul_right a
  apply Module.End.IsSemisimple.iSup_eigenspace_eq_top
  induction hd using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact Module.End.isSemisimple_zero
  | add x y hx hy hu hv =>
    have hxy : Commute x y :=
      hspan x (fun z hz => (hspan z (hc z hz) x hx).symm) y hy
    exact Module.End.IsSemisimple.add_of_commute hxy hu hv
  | smul a _ _ hu => exact Module.End.IsSemisimple_smul a hu

end PW
