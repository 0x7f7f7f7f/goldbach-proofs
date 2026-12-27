import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.GlobalLabel

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F]

abbrev residueAction (F : Type) [Field F] (A : ValuationSubring (AlgebraicClosure F)) :=
  MulSemiringAction.toRingAut (A.decompositionSubgroup F) (IsLocalRing.ResidueField A)

/-- A choice of prolongation and geometric Frobenius at a place.
The power condition on its inverse specifies the arithmetic convention. -/
structure PlaceLift (v : Place F) where
  A : ValuationSubring (AlgebraicClosure F)
  above : Above v A
  q_gt : 1 < Nat.card (IsLocalRing.ResidueField v.val)
  frob : A.decompositionSubgroup F
  geometric : ∀ x, residueAction F A frob⁻¹ x = x ^ Nat.card (IsLocalRing.ResidueField v.val)
  compact : IsCompact (A.inertiaSubgroup F : Set (A.decompositionSubgroup F))

namespace PlaceLift
variable {v : Place F} (p : PlaceLift v)

def residuePowers : Multiplicative ℤ →* RingAut (IsLocalRing.ResidueField p.A) where
  toFun n := residueAction F p.A p.frob ^ n.toAdd
  map_one' := by simp
  map_mul' := by intros; simp [zpow_add]

def weil : Subgroup (Multiplicative ℤ × p.A.decompositionSubgroup F) :=
  ((residueAction F p.A).comp (MonoidHom.snd _ _)).eqLocus
    (p.residuePowers.comp (MonoidHom.fst _ _))

def deg : p.weil →* Multiplicative ℤ := (MonoidHom.fst _ _).comp p.weil.subtype

def toGlobal : p.weil →* absoluteGaloisGroup F where
  toFun a := a.val.2.val
  map_one' := rfl
  map_mul' _ _ := rfl

def geometricFrob : p.weil :=
  ⟨(Multiplicative.ofAdd 1,p.frob),by
    change residueAction F p.A p.frob = residueAction F p.A p.frob ^ (1 : ℤ)
    rw [zpow_one]⟩

def inertiaMap : p.A.inertiaSubgroup F →* p.weil where
  toFun a := ⟨(1,a.val),by
    change residueAction F p.A a.val = p.residuePowers 1
    rw [map_one]
    exact a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inertiaRange : Set.range p.inertiaMap = (p.deg.ker : Set p.weil) := by
  ext a
  constructor
  · rintro ⟨g,rfl⟩; rfl
  · intro h
    change a.val.1 = 1 at h
    have eq : residueAction F p.A a.val.2 = p.residuePowers a.val.1 := a.property
    rw [h,map_one] at eq
    exact ⟨⟨a.val.2,eq⟩,Subtype.ext (Prod.ext h.symm rfl)⟩

def frame : WeilFrame p.weil where
  q := Nat.card (IsLocalRing.ResidueField v.val)
  q_gt := p.q_gt
  degree := p.deg
  frob := p.geometricFrob
  degree_frob := rfl
  openInertia := (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage
    (show Continuous p.deg from continuous_fst.comp continuous_subtype_val)
  compactInertia := by
    rw [← p.inertiaRange]
    let : CompactSpace (p.A.inertiaSubgroup F) := isCompact_iff_compactSpace.mp p.compact
    have hm : Continuous p.inertiaMap := by
      exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact isCompact_range hm

theorem unramifiedRestriction {H : Type} [Group H] (σ : absoluteGaloisGroup F →* H)
    (hu : UnramifiedAt σ v) (a : p.frame.degree.ker) : σ (p.toGlobal a.val) = 1 := by
  obtain ⟨g,hg⟩ := (Set.ext_iff.mp p.inertiaRange a.val).mpr a.property
  rw [← hg]
  exact hu p.A p.above g

end PlaceLift
end
end ResearchSupport.Defs.Ramanujan.C3
