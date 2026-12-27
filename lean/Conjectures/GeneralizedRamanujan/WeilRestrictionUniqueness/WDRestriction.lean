import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.PlaceWeil
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}

/-- Compatible Kummer data. The exponent is determined on every finite
layer, so the tame character cannot be replaced by an arbitrary map. -/
structure TameSystem (p : PlaceLift v) (ℓ : ℕ) [Fact ℓ.Prime] where
  different : ringChar F ≠ ℓ
  uniformizer : v.val
  generates : Ideal.span {uniformizer} = IsLocalRing.maximalIdeal v.val
  nonzero : uniformizer ≠ 0
  roots : ℕ → AlgebraicClosure F
  first : roots 0 = algebraMap F (AlgebraicClosure F) uniformizer.val
  compatible : ∀ n, roots (n+1)^ℓ = roots n
  zeta : ℕ → AlgebraicClosure F
  primitive : ∀ n, IsPrimitiveRoot (zeta n) (ℓ^n)
  compatibleZeta : ∀ n, zeta (n+1)^ℓ = zeta n
  tame : p.frame.degree.ker →* Multiplicative ℤ_[ℓ]
  kummer : ∀ (a : p.frame.degree.ker) (n : ℕ),
    a.val.val.2.val (roots n) =
      zeta n ^ (PadicInt.toZModPow n (tame a).toAdd).val * roots n

variable {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}

def localDual (B : DualFrame (absoluteGaloisGroup F) V) (p : PlaceLift v) :
    DualFrame p.weil V where
  G := B.G
  J := B.J
  sub := B.sub
  closed := B.closed
  normal := B.normal
  Delta := B.Delta
  groupDelta := B.groupDelta
  finiteDelta := B.finiteDelta
  proj := B.proj
  kernel := B.kernel
  action := letI := B.groupDelta; B.action.comp p.toGlobal
  locallyConstant := by
    let _ := B.groupDelta
    have hc : Continuous p.toGlobal := by
      change Continuous (fun a : p.weil => a.val.2.val)
      fun_prop
    exact B.locallyConstant.preimage hc

def tameValue {p : PlaceLift v} (t : TameSystem p ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (a : p.frame.degree.ker) : ℂ :=
  ι (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ((t.tame a).toAdd : ℚ_[ℓ]))

/-- Multiplicative Jordan decomposition in the faithful representation. -/
def FrobeniusPart (s x : Module.End ℂ V) : Prop :=
  Module.End.IsSemisimple s ∧ ∃ u : Module.End ℂ V,
    IsNilpotent (u - 1) ∧ Commute s u ∧ x = s * u

/-- Frobenius semisimplification keeps the entire inertia restriction and
the normalized monodromy logarithm. The full label is already in its
finite-order central normalization. -/
def WDRestriction (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p)) : Prop :=
  FrobeniusPart (P.r p.geometricFrob).val.val (s.σ (p.toGlobal p.geometricFrob)).val.val ∧
  ∃ n : ℕ, 2 ≤ n ∧ P.N^n = 0 ∧ ∀ a : p.frame.degree.ker,
    (s.σ (p.toGlobal a.val)).val.val =
      (P.r a.val).val.val * truncated n P.N (tameValue t ι a)

def FullMatchAt (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (Q : LocalWD p.frame (localDual B p)) : Prop :=
  ∃ P, WDRestriction s p t P ∧ Matches P Q

theorem fullMatchAt_iff [Module.Finite ℂ V] (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (Q : LocalWD p.frame (localDual B p)) :
    FullMatchAt s p t Q ↔ ∃ P, WDRestriction s p t P ∧ ∃ g : (localDual B p).G, g.val ∈ B.J ∧
      g * P.r p.geometricFrob * g⁻¹ = Q.r p.geometricFrob ∧
      (∀ a : p.frame.degree.ker, g * P.r a.val * g⁻¹ = Q.r a.val) ∧
      conjMap g.val P.N = Q.N := by
  unfold FullMatchAt
  exact exists_congr fun P => and_congr_right fun _ => matchesGenerators P Q

end
end ResearchSupport.Defs.Ramanujan.C3
