import Conjectures.GeneralizedRamanujan.LocalShtukaTower.AnalyticChain

/- EDGE volume II, Appendix A, line 152. Positions use inverse arrows. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

structure DiscCocharacter (k H : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H] where
  point : ∀ (B : Type) [CommRing B] [Algebra k⟦X⟧ B], Bˣ →* Points k⟦X⟧ H B
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k⟦X⟧ A] [Algebra k⟦X⟧ B]
    (f : A →ₐ[k⟦X⟧] B) (x : Aˣ), extend H f (point A x) = point B (Units.map f.toMonoidHom x)

def uniformizer (k R : Type) [Field k] [CommRing R] [Algebra k R] : (Punctured R)ˣ :=
  (show IsUnit (inclusion k R X) from IsLocalization.Away.algebraMap_isUnit _).unit

theorem uniformizer_change (f : R →ₐ[k] S) :
    Units.map (punctMap f).toMonoidHom (uniformizer k R) = uniformizer k S := by
  apply Units.ext
  change punctMap f (inclusion k R X) = inclusion k S X
  rw [punct_inc,show discMap f X = X from PowerSeries.map_X _]

namespace DiscCocharacter
variable (μ : DiscCocharacter k H)

def atParameter (R : Type) [CommRing R] [Algebra k R] : Loop k R H :=
  μ.point (Punctured R) (uniformizer k R)

theorem base (f : R →ₐ[k] S) :
    changeBase f H (μ.atParameter R) = μ.atParameter S := by
  unfold changeBase atParameter
  rw [μ.natural,uniformizer_change]

def orbit (x : Loop k R H) : Prop :=
  ∃ a b : integralLoops k R H, x = a.val * μ.atParameter R * b.val

theorem center : μ.orbit (μ.atParameter R) := ⟨1,1,by simp⟩



end DiscCocharacter
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Equations pulled back to all affine tests. Equality of extended ideals
is required even for non-flat maps and on non-reduced test rings. -/
structure LoopEquations (k H : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H] where
  ideal : ∀ {R : Type} [CommRing R] [Algebra k R], Loop k R H → Ideal R
  change : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : Loop k R H), Ideal.map f.toRingHom (ideal x) = ideal (changeBase f H x)
  invariant : ∀ {R : Type} [CommRing R] [Algebra k R] (a b : integralLoops k R H) (x : Loop k R H),
    ideal (a.val * x * b.val) = ideal x

namespace DiscCocharacter
variable (μ : DiscCocharacter k H)

def ContainsOrbit (E : LoopEquations k H) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra k R] (x : Loop k R H), μ.orbit x → E.ideal x = ⊥

theorem contains_iff (E : LoopEquations k H) :
    μ.ContainsOrbit E ↔ E.ideal (μ.atParameter k) = ⊥ := by
  constructor
  · exact fun h => h _ μ.center
  · intro h R _ _ x hx
    obtain ⟨a,b,rfl⟩ := hx
    have e := E.change (Algebra.ofId k R) (μ.atParameter k)
    rw [h,Ideal.map_bot,μ.base] at e
    exact (E.invariant a b _).trans e.symm

def closure : LoopEquations k H where
  ideal x := ⨆ E : {E : LoopEquations k H // μ.ContainsOrbit E}, E.val.ideal x
  change f x := by
    rw [Ideal.map_iSup]
    exact iSup_congr fun E => E.val.change f x
  invariant a b x := iSup_congr fun E => E.val.invariant a b x

theorem contains : μ.ContainsOrbit μ.closure := by
  intro R _ _ x hx
  exact bot_unique (iSup_le fun E => le_of_eq (E.property x hx))

theorem least {E : LoopEquations k H} (h : μ.ContainsOrbit E) (x : Loop k R H) :
    E.ideal x ≤ μ.closure.ideal x :=
  le_iSup (fun E : {E : LoopEquations k H // μ.ContainsOrbit E} => E.val.ideal x) ⟨E,h⟩

def bounded (x : Loop k R H) : Prop := μ.closure.ideal x = ⊥




end DiscCocharacter
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscCocharacter
variable (μ : DiscCocharacter k H) {x : Loop k R H}

theorem bounded_change_iff (f : R →ₐ[k] S) :
    μ.bounded (changeBase f H x) ↔ μ.closure.ideal x ≤ RingHom.ker f.toRingHom := by
  unfold bounded
  rw [← μ.closure.change,← le_bot_iff,Ideal.map_le_iff_le_comap]
  rfl

theorem change_bound (f : R →ₐ[k] S) (h : μ.bounded x) :
    μ.bounded (changeBase f H x) :=
  (μ.bounded_change_iff f).mpr (h.le.trans bot_le)

theorem detect {ι : Type} {B : ι → Type} [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (f : ∀ i, R →ₐ[k] B i) (h : ∀ a : R, (∀ i, f i a = 0) → a = 0) :
    μ.bounded x ↔ ∀ i, μ.bounded (changeBase (f i) H x) := by
  refine ⟨fun e i => μ.change_bound (f i) e,?_⟩
  intro e
  apply bot_unique
  intro a ha
  exact h a fun i => (μ.bounded_change_iff (f i)).mp (e i) ha

theorem translate (a b : integralLoops k R H) :
    μ.bounded (a.val * x * b.val) ↔ μ.bounded x := by
  unfold bounded
  rw [μ.closure.invariant]

theorem test_quotient (J : Ideal R) :
    μ.bounded (changeBase (Ideal.Quotient.mkₐ k J) H x) ↔ μ.closure.ideal x ≤ J := by
  rw [bounded_change_iff]
  exact Iff.of_eq (congrArg (fun K => μ.closure.ideal x ≤ K) (Ideal.mk_ker (I := J)))



end DiscCocharacter
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable {d : ℕ} {σ : Loop k R H →* Loop k R H}
  (A B : FramedChain σ d) (μ : Fin d → DiscCocharacter k H)

def position (i : Fin d) := (A.arrow i)⁻¹

theorem position_eq (i : Fin d) :
    A.position i = (A.frame i.castSucc)⁻¹ * A.frame i.succ := by
  rw [position,A.recover,mul_inv_rev,inv_inv]

def equations : Ideal R := ⨆ i, (μ i).closure.ideal (A.position i)

def bounded : Prop := A.equations μ = ⊥

theorem bounded_iff : A.bounded μ ↔ ∀ i, (μ i).bounded (A.position i) := by
  simp only [bounded,equations,DiscCocharacter.bounded,← le_bot_iff,iSup_le_iff]

theorem position_gauge (h : Gauge A B (integralLoops k R H)) (i : Fin d) :
    ∃ a b : integralLoops k R H, A.position i = a.val * B.position i * b.val := by
  obtain ⟨u,_,hu⟩ := h
  refine ⟨(u i.castSucc)⁻¹,u i.succ,?_⟩
  rw [position_eq,position_eq,← hu,← hu,mul_inv_rev]
  simp only [Subgroup.coe_inv,mul_assoc]

theorem equations_gauge (h : Gauge A B (integralLoops k R H)) :
    A.equations μ = B.equations μ := by
  unfold equations
  apply iSup_congr
  intro i
  obtain ⟨a,b,e⟩ := A.position_gauge B h i
  rw [e,(μ i).closure.invariant]



end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable {d : ℕ} [Fintype k] (A : FramedChain (τ k R H) d)
  (μ : Fin d → DiscCocharacter k H) (f : R →ₐ[k] S)

def baseChange : FramedChain (τ k S H) d where
  arrow i := changeBase f H (A.arrow i)
  frame i := changeBase f H (A.frame i)
  quasi := by
    constructor
    · intro i
      have h := A.quasi.1 i
      simp only [one_mul] at h
      rw [one_mul,← map_mul,← h]
    · exact (congrArg (changeBase f H) A.quasi.2).trans (τ_natural f H _)

theorem equations_change :
    Ideal.map f.toRingHom (A.equations μ) = (A.baseChange f).equations μ := by
  unfold equations
  rw [Ideal.map_iSup]
  apply iSup_congr
  intro i
  rw [(μ i).closure.change,position,map_inv]
  rfl

theorem bounded_change_iff :
    (A.baseChange f).bounded μ ↔ A.equations μ ≤ RingHom.ker f.toRingHom := by
  unfold bounded
  rw [← equations_change,← le_bot_iff,Ideal.map_le_iff_le_comap]
  rfl

theorem universal_bound (J : Ideal R) :
    (A.baseChange (Ideal.Quotient.mkₐ k J)).bounded μ ↔ A.equations μ ≤ J := by
  rw [bounded_change_iff]
  change A.equations μ ≤ RingHom.ker (Ideal.Quotient.mk J) ↔ _
  rw [Ideal.mk_ker]



end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def LoopEquations.swap (E : LoopEquations k H) : LoopEquations k H where
  ideal x := E.ideal x⁻¹
  change f x := by rw [E.change,map_inv]
  invariant a b x := by
    rw [mul_inv_rev,mul_inv_rev,← mul_assoc]
    exact E.invariant b⁻¹ a⁻¹ x⁻¹

namespace DiscCocharacter
variable (μ ν : DiscCocharacter k H)

def opposite : DiscCocharacter k H where
  point B := (μ.point B).comp invMonoidHom
  natural f x := by
    exact (μ.natural f x⁻¹).trans (congrArg (μ.point _) (map_inv (Units.map f.toMonoidHom) x))

theorem opposite_parameter : μ.opposite.atParameter R = (μ.atParameter R)⁻¹ :=
  map_inv (μ.point (Punctured R)) (uniformizer k R)

theorem swapped (x : Loop k R H) :
    μ.opposite.closure.ideal x⁻¹ = μ.closure.ideal x := by
  apply le_antisymm
  · have h : μ.ContainsOrbit μ.opposite.closure.swap := by
      rw [contains_iff]
      change μ.opposite.closure.ideal (μ.atParameter k)⁻¹ = ⊥
      rw [← opposite_parameter]
      exact μ.opposite.contains _ μ.opposite.center
    exact μ.least h x
  · have h : μ.opposite.ContainsOrbit μ.closure.swap := by
      rw [contains_iff]
      change μ.closure.ideal (μ.opposite.atParameter k)⁻¹ = ⊥
      rw [opposite_parameter,inv_inv]
      exact μ.contains _ μ.center
    have t := μ.opposite.least h x⁻¹
    change μ.closure.ideal x⁻¹⁻¹ ≤ _ at t
    rwa [inv_inv] at t

theorem same_orbit (h : μ.orbit (ν.atParameter k)) (x : Loop k R H) :
    μ.closure.ideal x = ν.closure.ideal x := by
  apply le_antisymm
  · exact ν.least ((ν.contains_iff _).mpr (μ.contains _ h)) x
  · obtain ⟨a,b,e⟩ := h
    have q : ν.orbit (μ.atParameter k) := by
      refine ⟨a⁻¹,b⁻¹,?_⟩
      rw [e,Subgroup.coe_inv,Subgroup.coe_inv]
      group
    exact μ.least ((μ.contains_iff _).mpr (ν.contains _ q)) x

theorem reverse_bound (h : μ.opposite.orbit (ν.atParameter k)) (x : Loop k R H) :
    ν.bounded x⁻¹ ↔ μ.bounded x := by
  unfold bounded
  rw [← μ.opposite.same_orbit ν h,swapped]



end DiscCocharacter
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable [Fintype k] {d : ℕ}
  (A : FramedChain (τ k R H) (d+1)) (μ : Fin (d+1) → DiscCocharacter k H)

abbrev Lattices (k H R : Type) [Field k] [Fintype k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] (d : ℕ) :=
  Fin (d+1) → Loop k R H ⧸ integralLoops k R H

def layerIdeal (x : Lattices k H R d) : Ideal R :=
  (representatives (integralLoops k R H) (τ k R H) x).equations μ

theorem layerIdeal_eq :
    layerIdeal μ (layers (integralLoops k R H) A) = A.equations μ := by
  unfold layerIdeal
  apply equations_gauge
  rw [layers_gauge _ _ _ (integral_frob k R H)]
  funext i
  simp only [layers,lattice,representatives,fromFrame,Fin.lastCases_castSucc]
  exact Quotient.out_eq _

def boundedLattices (R : Type) [CommRing R] [Algebra k R] :=
  {x : Lattices k H R d // layerIdeal μ x = ⊥}

theorem bounded_classification (x : Lattices k H R d) :
    layerIdeal μ x = ⊥ ↔ ∃ B : FramedChain (τ k R H) (d+1),
      layers (integralLoops k R H) B = x ∧ B.bounded μ := by
  constructor
  · intro h
    obtain ⟨B,rfl⟩ := layers_surjective (integralLoops k R H) (τ k R H) x
    exact ⟨B,rfl,(B.layerIdeal_eq μ).symm.trans h⟩
  · rintro ⟨B,rfl,h⟩
    exact (B.layerIdeal_eq μ).trans h



end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open WithConv
theorem integral_iff_negative (x : Punctured R) :
    (∃ y, inc R y = x) ↔ ∀ h : ℕ, negative (h+1) x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ h
    exact negative_zero (n := 0) ⟨y,by simp⟩ (Nat.zero_lt_succ _)
  · intro h
    obtain ⟨n,f,hf⟩ := presentation x
    have hd : X^n ∣ f := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hi
      have a := h j
      rw [negative_eq _ n _ f hf,show n = i+(j+1) by omega,coeff_X_pow_mul] at a
      exact a
    obtain ⟨g,rfl⟩ := hd
    rw [map_mul] at hf
    have hu : IsUnit (inc R (X^n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (X : R⟦X⟧)).pow n
    exact ⟨g,hu.mul_left_cancel hf.symm⟩

theorem integral_iff_values (x : Loop k R H) :
    x ∈ integralLoops k R H ↔ ∀ a : H, ∀ h : ℕ, negative (h+1) (x.ofConv a) = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ a
    exact (integral_iff_negative _).mp ⟨y.ofConv a,rfl⟩
  · intro h
    let f := inclusion k R
    have hf : Function.Injective f := punctured_injective
    let e := AlgEquiv.ofInjective f hf
    have ht : ∀ a, x.ofConv a ∈ f.range := fun a => (integral_iff_negative _).mpr (h a)
    let y := e.symm.toAlgHom.comp (x.ofConv.codRestrict f.range ht)
    refine ⟨toConv y,?_⟩
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (e.apply_symm_apply (x.ofConv.codRestrict f.range ht a))


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open WithConv
def obstruction (x : Loop k R H) : Ideal R :=
  Ideal.span (Set.range fun p : H × ℕ => negative (p.2+1) (x.ofConv p.1))

theorem obstruction_change (f : R →ₐ[k] S) (x : Loop k R H) :
    Ideal.map f.toRingHom (obstruction x) = obstruction (changeBase f H x) := by
  unfold obstruction
  rw [Ideal.map_span,← Set.range_comp]
  congr 2
  funext a
  exact (negative_change f (x.ofConv a.1) (a.2+1)).symm

theorem obstruction_bot (x : Loop k R H) :
    obstruction x = ⊥ ↔ x ∈ integralLoops k R H := by
  rw [obstruction,← le_bot_iff,Ideal.span_le,integral_iff_values]
  constructor
  · exact fun h a j => h (Set.mem_range_self (f := fun p : H × ℕ =>
      negative (p.2+1) (x.ofConv p.1)) (a,j))
  · rintro h _ ⟨⟨a,j⟩,rfl⟩
    exact h a j

theorem obstruction_le (x : Loop k R H) (J : Ideal R) :
    obstruction x ≤ J ↔ changeBase (Ideal.Quotient.mkₐ k J) H x ∈ integralLoops k (R ⧸ J) H := by
  rw [← obstruction_bot,← obstruction_change,← le_bot_iff,Ideal.map_le_iff_le_comap]
  change _ ↔ obstruction x ≤ RingHom.ker (Ideal.Quotient.mk J)
  rw [Ideal.mk_ker]

theorem integral_change (f : R →ₐ[k] S) (x : Loop k R H) (h : x ∈ integralLoops k R H) :
    changeBase f H x ∈ integralLoops k S H := by
  rw [← obstruction_bot,← obstruction_change,(obstruction_bot x).mpr h,Ideal.map_bot]

theorem obstruction_translate (a b : integralLoops k R H) (x : Loop k R H) :
    obstruction (a.val * x * b.val) = obstruction x := by
  apply le_antisymm
  · rw [obstruction_le,map_mul,map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (integral_change _ _ a.property)
      ((obstruction_le x _).mp le_rfl)) (integral_change _ _ b.property)
  · let J := obstruction (a.val * x * b.val)
    let f := Ideal.Quotient.mkₐ k J
    have h := (obstruction_le (a.val * x * b.val) J).mp le_rfl
    rw [map_mul,map_mul] at h
    rw [obstruction_le]
    exact (Subgroup.mul_mem_cancel_right _ (integral_change f _ b.property)).mp h |>
      (Subgroup.mul_mem_cancel_left _ (integral_change f _ a.property)).mp


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def integralEquations (k H : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H] :
    LoopEquations k H where
  ideal := obstruction
  change := obstruction_change
  invariant := obstruction_translate

def zeroWeight (k H : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H] :
    DiscCocharacter k H where
  point _ := 1
  natural _ _ := map_one _

theorem zero_orbit (x : Loop k R H) :
    (zeroWeight k H).orbit x ↔ x ∈ integralLoops k R H := by
  have e : (zeroWeight k H).atParameter R = 1 := rfl
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [e,mul_one]
    exact Subgroup.mul_mem _ a.property b.property
  · intro h
    exact ⟨⟨x,h⟩,1,by rw [e];simp⟩

theorem zero_equations (x : Loop k R H) :
    (zeroWeight k H).closure.ideal x = obstruction x := by
  apply le_antisymm
  · let J := obstruction x
    apply ((zeroWeight k H).test_quotient (x := x) J).mp
    exact (zeroWeight k H).contains _ ((zero_orbit _).mpr ((obstruction_le x J).mp le_rfl))
  · apply (zeroWeight k H).least (E := integralEquations k H) _ x
    intro S _ _ y h
    exact (obstruction_bot y).mpr ((zero_orbit y).mp h)

theorem zero_bound (x : Loop k R H) :
    (zeroWeight k H).bounded x ↔ x ∈ integralLoops k R H := by
  rw [DiscCocharacter.bounded,zero_equations,obstruction_bot]

theorem zero_step {d : ℕ} {σ : Loop k R H →* Loop k R H}
    (A : FramedChain σ d) (i : Fin d) :
    (zeroWeight k H).bounded (A.position i) ↔
    A.lattice (integralLoops k R H) i.castSucc = A.lattice (integralLoops k R H) i.succ := by
  rw [zero_bound,A.position_eq]
  exact QuotientGroup.eq.symm



end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscCocharacter
variable (μ : DiscCocharacter k H)

def Central : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra k R] (a : integralLoops k R H),
    Commute (μ.atParameter R) a.val

def translated (h : μ.Central) : LoopEquations k H where
  ideal {R} _ _ x := obstruction ((μ.atParameter R)⁻¹ * x)
  change f x := by rw [obstruction_change,map_mul,map_inv,μ.base]
  invariant {R} _ _ a b x := by
    rw [← mul_assoc,← mul_assoc,(h a).inv_left.eq,mul_assoc a.val,obstruction_translate]

theorem central_orbit (h : μ.Central) (x : Loop k R H) :
    μ.orbit x ↔ (μ.atParameter R)⁻¹ * x ∈ integralLoops k R H := by
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [← (h a).eq,mul_assoc,inv_mul_cancel_left]
    exact Subgroup.mul_mem _ a.property b.property
  · intro hx
    exact ⟨1,⟨_,hx⟩,by simp⟩

theorem central_equations (h : μ.Central) (x : Loop k R H) :
    μ.closure.ideal x = obstruction ((μ.atParameter R)⁻¹ * x) := by
  apply le_antisymm
  · let J := obstruction ((μ.atParameter R)⁻¹ * x)
    apply (μ.test_quotient (x := x) J).mp
    apply μ.contains
    rw [μ.central_orbit h]
    have e := (obstruction_le ((μ.atParameter R)⁻¹ * x) J).mp le_rfl
    rwa [map_mul,map_inv,μ.base] at e
  · apply μ.least (E := μ.translated h) _ x
    intro S _ _ y hy
    exact (obstruction_bot _).mpr ((μ.central_orbit h _).mp hy)

theorem central_bound (h : μ.Central) (x : Loop k R H) : μ.bounded x ↔ μ.orbit x := by
  rw [bounded,μ.central_equations h,obstruction_bot,μ.central_orbit h]



end DiscCocharacter
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable [Fintype k] {d : ℕ} (A : FramedChain (τ k R H) d)
  (μ : Fin d → DiscCocharacter k H)

theorem central_test (h : ∀ i, (μ i).Central) (B : FramedChain (τ k R H) d)
    (e : A.Gauge B (integralLoops k R H)) (f : R →ₐ[k] S) :
    A.equations μ ≤ RingHom.ker f.toRingHom ↔
    ∀ i, (μ i).orbit (changeBase f H (B.arrow i)⁻¹) := by
  rw [A.equations_gauge B μ e,← B.bounded_change_iff, bounded_iff]
  apply forall_congr'
  intro i
  rw [(μ i).central_bound (h i),map_inv]
  rfl

theorem unique_central (h : ∀ i, (μ i).Central) :
    ∃! I : Ideal R, ∀ B : FramedChain (τ k R H) d,
      A.Gauge B (integralLoops k R H) →
      ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (I ≤ RingHom.ker f.toRingHom ↔ ∀ i, (μ i).orbit (changeBase f H (B.arrow i)⁻¹)) := by
  refine ⟨A.equations μ,fun B e _ _ _ f => A.central_test μ h B e f,?_⟩
  intro J hJ
  have e : A.Gauge A (integralLoops k R H) := (gauge_iff _ _ _).mpr rfl
  have comp (L : Ideal R) : J ≤ L ↔ A.equations μ ≤ L := by
    let f := Ideal.Quotient.mkₐ k L
    have t := (hJ A e _ f).trans (A.central_test μ h A e f).symm
    change J ≤ RingHom.ker (Ideal.Quotient.mk L) ↔
      A.equations μ ≤ RingHom.ker (Ideal.Quotient.mk L) at t
    rwa [Ideal.mk_ker] at t
  exact le_antisymm ((comp _).mpr le_rfl) ((comp _).mp le_rfl)


end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc

open ResearchSupport.Defs.Ramanujan.C3.Disc

theorem Conjectures.GeneralizedRamanujan.CentralPositionIdeal :
  (by
  classical
  exact ∀ (k H : Type) [Field k] [Fintype k] [CommRing H] [HopfAlgebra (PowerSeries k) H] (d : ℕ) (u : Fin d → ∀ (T : Type) [CommRing T] [Algebra (PowerSeries k) T], Tˣ →* ResearchSupport.Defs.Ramanujan.C3.Disc.Points (PowerSeries k) H T) (_hu : ∀ (i : Fin d) {A B : Type} [CommRing A] [CommRing B] [Algebra (PowerSeries k) A] [Algebra (PowerSeries k) B] (f : A →ₐ[PowerSeries k] B) (x : Aˣ), ResearchSupport.Defs.Ramanujan.C3.Disc.extend H f (u i A x) = u i B (Units.map f.toMonoidHom x)), let c := fun (i : Fin d) (S : Type) [CommRing S] [Algebra k S] => u i (ResearchSupport.Defs.Ramanujan.C3.Disc.Punctured S) (show IsUnit (ResearchSupport.Defs.Ramanujan.C3.Disc.inclusion k S PowerSeries.X) from IsLocalization.Away.algebraMap_isUnit _).unit; (∀ (i : Fin d) (S : Type) [CommRing S] [Algebra k S] (a : ResearchSupport.Defs.Ramanujan.C3.Disc.integralLoops k S H), Commute (c i S) a.val) → ∀ (R : Type) [CommRing R] [Algebra k R] (A : ResearchSupport.Defs.Ramanujan.C3.Disc.FramedChain (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k R H) d), ∃! I : Ideal R, ∀ (B : ResearchSupport.Defs.Ramanujan.C3.Disc.FramedChain (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k R H) d), ResearchSupport.Defs.Ramanujan.C3.Disc.FramedChain.Gauge A B (ResearchSupport.Defs.Ramanujan.C3.Disc.integralLoops k R H) → ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (I ≤ RingHom.ker f.toRingHom ↔ ∀ i : Fin d, ∃ a b : ResearchSupport.Defs.Ramanujan.C3.Disc.integralLoops k S H, ResearchSupport.Defs.Ramanujan.C3.Disc.changeBase f H (B.arrow i)⁻¹ = a.val * c i S * b.val)) := by
  classical
  intro k H _ _ _ _ d u hu c hc R _ _ A
  let μ : Fin d → DiscCocharacter k H := fun i => { point := u i, natural := hu i }
  have h : ∀ i, (μ i).Central := fun i S _ _ a => hc i S a
  exact A.unique_central μ h
