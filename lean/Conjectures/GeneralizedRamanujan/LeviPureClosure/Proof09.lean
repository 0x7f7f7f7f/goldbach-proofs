import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof08

section SourceOrbitMorphism
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
variable [Module.Finite ℂ A] (J : Subgroup Aˣ) (u : ι → G)

theorem pull_regular (f : orbitRing J u) :
    (fun t : Fin 1 → J => f.val (t 0)) ∈ regularTuples J 1 := by
  induction f using ring_induction u with
  | gen i l =>
    have h := RegularSlot.coord (G := J) (n := 1) 0
    have hc : RegularElement (fun _ : Fin 1 → J => (u i).val.val) :=
      fun q => (regularTuples J 1).algebraMap_mem _
    exact ((h.1.mul hc).mul h.2) l
  | constant c => exact (regularTuples J 1).algebraMap_mem c
  | add f g hf hg => exact add_mem hf hg
  | mul f g hf hg => exact mul_mem hf hg

def pullOrbit : orbitRing J u →ₐ[ℂ] regularTuples J 1 where
  toFun f := ⟨_,pull_regular J u f⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pull_injective : Function.Injective (pullOrbit J u) := by
  intro f g h
  apply Subtype.ext
  funext t
  exact congrArg (fun z : regularTuples J 1 => z.val (fun _ => t)) h

theorem pull_domain [IsDomain (regularTuples J 1)] : IsDomain (orbitRing J u) :=
  Function.Injective.isDomain (pullOrbit J u) (pull_injective J u)

theorem regular_evaluation (hc : UnitClosed J) (χ : regularTuples J 1 →ₐ[ℂ] ℂ) :
    ∃ t : J, ∀ f : regularTuples J 1, χ f = f.val (fun _ => t) := by
  let t : Fin 1 → J := fun j => ⟨tupleUnit χ j,tupleUnit_mem hc χ j⟩
  refine ⟨t 0,fun f => ?_⟩
  have ht : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  rw [ht]
  obtain ⟨p,hp⟩ := f.property
  rw [← show polynomialSlot p = f from Subtype.ext hp]
  exact evaluate_character χ p

end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitMorphism

section SourceOrbitDensePoint
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
variable [Module.Finite ℂ A] (J : Subgroup Aˣ) (u : ι → G)

theorem dense_point [Finite ι] [IsDomain (regularTuples J 1)] (hc : UnitClosed J)
    (χ : orbitRing J u →ₐ[ℂ] ℂ) (hd : orbitIdeal χ = ⊥) :
    ∃ t : J, ∀ f : orbitRing J u, χ f = f.val t := by
  let := regular_finite_type J 1
  let := orbit_finite J u
  let := Algebra.FiniteType.isNoetherianRing ℂ (orbitRing J u)
  obtain ⟨p,hp,h⟩ := Reynolds.point_patch (pullOrbit J u)
  have he : ∃ a : J, χ (shiftBy u a p) ≠ 0 := by
    by_contra! hn
    have hmem := (mem_orbitIdeal χ).mpr hn
    rw [hd,Submodule.mem_bot] at hmem
    exact hp (by rw [hmem,map_zero])
  obtain ⟨a,ha⟩ := he
  let φ := χ.comp (shiftBy u a)
  have hk : RingHom.ker (pullOrbit J u) ≤ RingHom.ker φ := by
    intro f hf
    have eq := pull_injective J u ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
    rw [eq]
    exact Submodule.zero_mem _
  obtain ⟨g,hg⟩ := h φ hk ha
  obtain ⟨t,ht⟩ := regular_evaluation J hc g
  refine ⟨a⁻¹ * t,fun f => ?_⟩
  have ef := DFunLike.congr_fun hg (shiftBy u a⁻¹ f)
  simp only [φ,AlgHom.comp_apply,shift_comp,inv_mul_cancel,shift_one] at ef
  exact ef.symm.trans (ht _)

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [Group W] [TopologicalSpace W] (B : DualFrame W V)

omit [Module.Finite ℂ A] in
theorem neutral_unit_closed : UnitClosed B.J := by
  intro x hx
  apply B.closed
  intro p hp
  have h (a : (Module.End ℂ V)ˣ) : tupleEval (moveTest 1 p) (fun _ => a) = test p a.val := by
    rw [moveTest_eval,mul_one]
  rw [← h]
  exact hx _ (fun y hy => (h y).trans (hp _ hy))

end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitDensePoint

section SourceOrbitPresentation
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

open MvPolynomial
variable (J : Subgroup Aˣ) (u : ι → G)

def coordinates : MvPolynomial (ι × Module.Dual ℂ A) ℂ →ₐ[ℂ] orbitRing J u :=
  aeval (fun i => ⟨_,entry_mem u i.1 i.2⟩)

theorem coordinates_X (i : ι) (l : Module.Dual ℂ A) :
    coordinates J u (X (i,l)) = ⟨_,entry_mem u i l⟩ := aeval_X _ _

theorem coordinates_surjective : Function.Surjective (coordinates J u) := by
  intro f
  induction f using ring_induction u with
  | gen i l => exact ⟨X (i,l),coordinates_X J u i l⟩
  | constant c => exact ⟨algebraMap ℂ _ c,(coordinates J u).commutes c⟩
  | add f g hf hg =>
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨p+q,map_add _ _ _⟩
  | mul f g hf hg =>
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨p*q,map_mul _ _ _⟩

theorem coordinates_eval (p : MvPolynomial (ι × Module.Dual ℂ A) ℂ) (t : J) :
    (coordinates J u p).val t =
    eval (fun i => i.2 (conjMap t.val (u i.1).val.val)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C]
    change (coordinates J u (algebraMap ℂ _ c)).val t = c
    rw [AlgHom.commutes];rfl
  | add p q hp hq =>
    rw [map_add,map_add,← hp,← hq]
    rfl
  | mul_X p i hp =>
    obtain ⟨i,l⟩ := i
    rw [map_mul,map_mul,eval_X,coordinates_X,← hp]
    rfl

end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceOrbitPresentation

section SourceClosedWeilOrbit
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Integration
variable {A ι : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

open MvPolynomial
variable (J : Subgroup Aˣ) (u : ι → G)

theorem closed_of_evaluation [Module.Finite ℂ A] (hj : J ≤ G)
    (h : ∀ χ : orbitRing J u →ₐ[ℂ] ℂ, ∃ t : J, ∀ f : orbitRing J u, χ f = f.val t) :
    ClosedConjugacyTest u J := by
  intro z hz
  let Z : ι × Module.Dual ℂ A → ℂ := fun i => i.2 (z i.1)
  have hk : RingHom.ker (coordinates J u).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) Z).toRingHom := by
    intro p hp
    have e : coordinates J u p = 0 := RingHom.mem_ker.mp hp
    change aeval Z p = 0
    rw [aeval_eq_eval]
    apply hz
    intro a ha
    have ht := coordinates_eval J u p ⟨a.val,ha⟩
    rw [e] at ht
    exact ht.symm
  let φ := AlgHom.liftOfSurjective (coordinates J u) (coordinates_surjective J u)
    (aeval Z) hk
  obtain ⟨t,ht⟩ := h φ
  refine ⟨⟨t.val,hj t.property⟩,t.property,fun i => ?_⟩
  apply (Module.finBasis ℂ A).repr.injective
  ext k
  let l := (Module.finBasis ℂ A).coord k
  have e := ht (coordinates J u (X (i,l)))
  unfold φ at e
  rw [AlgHom.liftOfSurjective_apply,aeval_X,coordinates_X] at e
  exact e

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W} (P : LocalWD D B)

theorem closed_weil_orbit [IsDomain (regularTuples B.J 1)] :
    ClosedConjugacyTest P.weilTuple B.J := by
  let := P.finite_tuple
  let := pull_domain B.J P.weilTuple
  apply closed_of_evaluation _ _ B.sub
  intro χ
  exact dense_point B.J _ (neutral_unit_closed B) χ (weil_orbit_dense P χ)

end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceClosedWeilOrbit

section SourceNeutralCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Reynolds MvPolynomial
variable {F : Type} [Field F] {m : ℕ} (B : MatrixFrame F m)

def neutralSlots (i : Fin 1 × Bool × Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) : Reg m ℂ :=
  rename (fun j : MatrixSlot m => (i.2.1,j.2)) (testSlot i.2.2)

theorem neutral_poly (p : TuplePolynomial (Module.End ℂ (Fin m → ℂ)) 1) (g : GLPoints m ℂ) :
    eval (entriesInv g) (bind₁ neutralSlots p) = tupleEval p (fun _ => asGL m g) := by
  have e (i : Fin 1 × Bool × Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) :
      eval (entriesInv g) (neutralSlots i) =
        i.2.2 (if i.2.1 then (asGL m g).val else ((asGL m g)⁻¹).val) := by
    rcases i with ⟨i,b,l⟩
    cases b <;> rw [neutralSlots,eval_rename,eval_testSlot] <;> rfl
  simpa only [aeval_eq_eval,e,tupleEval] using aeval_bind₁ (entriesInv g) neutralSlots p

theorem neutral_nonzero (f : regularTuples B.J 1) (hf : f ≠ 0) :
    ∃ p : Reg m ℂ, (∃ g ∈ neutral B, eval (entriesInv g) p ≠ 0) ∧
      ∀ g, ∀ h : g ∈ neutral B, eval (entriesInv g) p = f.val (fun _ => ⟨asGL m g,h⟩) := by
  obtain ⟨q,hq⟩ := f.property
  have e (g) (h : g ∈ neutral B) :
      eval (entriesInv g) (bind₁ neutralSlots q) = f.val (fun _ => ⟨asGL m g,h⟩) := by
    rw [neutral_poly,← hq];rfl
  refine ⟨_,?_,e⟩
  by_contra! hn
  apply hf
  apply Subtype.ext
  funext t
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
  rw [ht]
  obtain ⟨z,hz⟩ := t 0
  obtain ⟨g,rfl⟩ := (asGL m).surjective z
  exact (e g hz).symm.trans (hn g hz)

end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceNeutralCoordinates

section SourceSingleEntries
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

def fromNeutral (B : MatrixFrame F m) : neutral B →* inside B.G B.J where
  toFun a := ⟨⟨asGL m a.val,B.sub a.property⟩,a.property⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

theorem fromNeutral_surjective (B : MatrixFrame F m) : Function.Surjective (fromNeutral B) := by
  rintro ⟨⟨x,hx⟩,h⟩
  obtain ⟨y,rfl⟩ := (asGL m).surjective x
  exact ⟨⟨y,h⟩,rfl⟩

theorem RationalSingle.read (h : RationalSingle ρ) (l : Dual ℂ (Module.End ℂ V)) :
    ∃ f : regularTuples B.G 1, ∀ a : inside B.G B.J, f.val (fun _ => a.val) = l (ρ a) := by
  have hl : l ∈ Submodule.span ℂ (Set.range (endRead (V := V))) := by rw [endRead_span];trivial
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,k⟩,rfl⟩ := hx
    exact h v k
  | zero => exact ⟨0,fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun a => congrArg₂ (· + ·) (hf a) (hg a)⟩
  | smul c x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,fun a => congrArg (c • ·) (hf a)⟩

theorem RationalSingle.poly (h : RationalSingle ρ) (l : Dual ℂ (Module.End ℂ V)) :
    ∃ p : Reg m ℂ, ∀ a : neutral B, MvPolynomial.eval (entriesInv a.val) p =
      l (ρ (fromNeutral B a)) := by
  obtain ⟨⟨_,p,rfl⟩,hp⟩ := h.read l
  exact ⟨_,fun a => (WeilRigidity.neutral_poly p a.val).trans (hp (fromNeutral B a))⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleEntries

section SourceSingleDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem single_curve_eval (p : Reg m ℂ) (u : ℂ → GLPoints m ℂ)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) :
    HasDerivAt (fun z => MvPolynomial.eval (entriesInv (u z)) p) (matrixDiff p Y) 0 := by
  have h (i j : Fin m) : HasDerivAt (fun z => (u z).val i j) (Y i j) 0 := by
    change HasDerivAt (fun z i j => (u z).val i j) (fun i j => Y i j) 0 at hd
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  apply diff_curve p Y (fun t => entriesInv (u t)) (by rw [h0];rfl)
  rintro ⟨b,i,j⟩
  cases b
  · change HasDerivAt (fun t => ((u t)⁻¹).val i j) (-Y i j) 0
    simp_rw [hi]
    have k : HasDerivAt (fun z => (u z).val i j) (Y i j) (-0) := by rw [neg_zero];exact h i j
    simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
  · exact h i j

def SingleDiff (ρ : inside B.G B.J →* Module.End ℂ V)
    (d : Square m →ₗ[ℂ] Module.End ℂ V) :=
  ∀ (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ neutral B), u 0 = 1 →
    (∀ z, (u z)⁻¹ = u (-z)) → ∀ Y : Square m,
    HasDerivAt (fun z => (u z).val) Y 0 →
    Velocity (fun z => ρ (fromNeutral B ⟨u z,hu z⟩)) (d Y)

theorem single_derivative (h : RationalSingle ρ) :
    ∃ d : Square m →ₗ[ℂ] Module.End ℂ V, SingleDiff ρ d := by
  let b := finBasis ℂ (Module.End ℂ V)
  choose p hp using fun i => h.poly (b.coord i)
  let d := ∑ i, (matrixDiff (p i)).smulRight (b i)
  refine ⟨d,?_⟩
  intro u hu h0 hi Y hd l
  let R := fun z => ρ (fromNeutral B ⟨u z,hu z⟩)
  have e (z : ℂ) : l (R z) = ∑ i, MvPolynomial.eval (entriesInv (u z)) (p i) * l (b i) := by
    conv_lhs => rw [← b.sum_repr (R z),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i ⟨u z,hu z⟩,map_smul]
    rfl
  change HasDerivAt (fun z => l (R z)) (l (d Y)) 0
  simp only [e,d,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (single_curve_eval (p i) u h0 hi Y hd).mul_const _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleDerivative

section SourceDifferentialCovariance
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

theorem exp_in_neutral (hY : Y ∈ lieSpace (neutral B)) (z : ℂ) : expMatrix Y z ∈ neutral B := by
  change asGL m ((asGL m).symm _) ∈ B.J
  rw [MulEquiv.apply_symm_apply]
  exact exponential_mem B.closed (lie_tangent hY) z

theorem exp_at_zero (Y : Square m) : expMatrix Y 0 = 1 := by
  have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
  rw [expMatrix,e,map_one]

theorem exp_inverse (Y : Square m) (z : ℂ) : (expMatrix Y z)⁻¹ = expMatrix Y (-z) := by
  rw [expMatrix,expMatrix,← map_inv]
  exact congrArg (asGL m).symm (Units.ext rfl)

def expInside (hY : Y ∈ lieSpace (neutral B)) (z : ℂ) : inside B.G B.J :=
  fromNeutral B ⟨_,exp_in_neutral hY z⟩

theorem expInside_zero (hY : Y ∈ lieSpace (neutral B)) : expInside hY 0 = 1 :=
  (congrArg (fromNeutral B) (show (⟨_,exp_in_neutral hY 0⟩ : neutral B) = 1 from
    Subtype.ext (exp_at_zero Y))).trans (map_one _)

omit [FiniteDimensional ℂ V] in
theorem SingleDiff.exp (hd : SingleDiff ρ d) (hY : Y ∈ lieSpace (neutral B)) :
    Velocity (fun z => ρ (expInside hY z)) (d Y) :=
  hd _ (exp_in_neutral hY) (exp_at_zero _) (exp_inverse _) _ (expMatrix_deriv _)

theorem SingleDiff.covariant (hd : SingleDiff ρ d) (hY : Y ∈ lieSpace (neutral B))
    (g : neutral B) :
    d (actMatrix g.val Y) = repConj ρ (fromNeutral B g) (d Y) := by
  let f := fun z => g.val * expMatrix Y z * g.val⁻¹
  have hf (z) : f z ∈ neutral B := (neutral B).mul_mem
    ((neutral B).mul_mem g.property (exp_in_neutral hY z)) ((neutral B).inv_mem g.property)
  have h0 : f 0 = 1 := by simp [f,exp_at_zero]
  have hi (z) : (f z)⁻¹ = f (-z) := by simp [f,exp_inverse,mul_assoc]
  have hx := hd f hf h0 hi (actMatrix g.val Y)
    (((expMatrix_deriv Y).const_mul g.val.val).mul_const (g.val⁻¹).val)
  apply hx.unique
  have e (z : ℂ) : ρ (fromNeutral B ⟨f z,hf z⟩) =
      repConj ρ (fromNeutral B g) (ρ (expInside hY z)) := by
    rw [show (⟨f z,hf z⟩ : neutral B) = g * ⟨_,exp_in_neutral hY z⟩ * g⁻¹ from rfl,
      map_mul,map_mul,map_inv,map_mul,map_mul]
    rfl
  simp_rw [e]
  exact fun l => hd.exp hY (l.comp (repConj ρ (fromNeutral B g)))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDifferentialCovariance

section SourceStableWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

def StableDirections (B : MatrixFrame F m) (K : Submodule ℂ (Square m)) :=
  ∀ g ∈ neutral B, ∀ X ∈ K, actMatrix g X ∈ K

theorem StableDirections.component (h : StableDirections B K) (hX : X ∈ K)
    (A : OrbitExpansion T X) (b : Weight r) (hb : b ∈ A.support) : A.coeff b ∈ K := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hl
  apply A.zero (fun a => l (A.coeff a)) _ b hb
  intro t
  have hm : l (actMatrix (T.t t) X) ∈ K.map l :=
    ⟨_,h _ (T.inside ⟨t,rfl⟩) X hX,rfl⟩
  rw [he,Submodule.mem_bot,A.matrix_sum,map_sum] at hm
  refine Eq.trans (Finset.sum_congr rfl ?_) hm
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem StableDirections.commutator (h : StableDirections B K) (hX : X ∈ K)
    (hY : Y ∈ lieSpace (neutral B)) : X*Y - Y*X ∈ K := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let f := fun z => actMatrix (expMatrix Y z) X
  have hf (z) : l (f z) = 0 := by
    have hm : l (f z) ∈ K.map l := ⟨_,h _ (exp_in_neutral hY z) X hX,rfl⟩
    rwa [he,Submodule.mem_bot] at hm
  let l' := l.comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  have e (z : ℂ) : l' (conjMap (exponentialUnit (lin Y) z) (lin X)) = l (f z) := by
    have ha : lin (f z) = conjMap (exponentialUnit (lin Y) z) (lin X) := by
      change lin ((expMatrix Y z).val * X * ((expMatrix Y z)⁻¹).val) = _
      simp only [lin,map_mul]
      change conjMap (asGL m (expMatrix Y z)) (lin X) = _
      rw [expMatrix,MulEquiv.apply_symm_apply]
    rw [← ha];exact congrArg l (Matrix.toLinAlgEquiv'.symm_apply_apply _)
  have hz := zero_slope (conjugation_velocity (lin Y) (lin X) l') (fun z => (e z).trans (hf z))
  have hh : l (Y*X-X*Y) = 0 := by
    rw [← show l' (lin (Y*X-X*Y)) = _ from congrArg l (Matrix.toLinAlgEquiv'.symm_apply_apply _)]
    simpa only [lin,map_sub,map_mul] using hz
  apply hl
  rw [← neg_sub,map_neg,hh,neg_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStableWeights

section SourceStableRootReduction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem root_bracket_fixed {b : Weight r} {u v : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    actMatrix (T.t t) (velocity u * velocity v - velocity v * velocity u) =
      velocity u * velocity v - velocity v * velocity u := by
  have h := (fixed_bracket hu hv t).eq
  have e : (T.t t).val * (velocity u * velocity v - velocity v * velocity u) =
      (velocity u * velocity v - velocity v * velocity u) * (T.t t).val := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,map_sub,map_mul,map_mul]
    exact h
  rw [actMatrix,e,mul_assoc,Units.mul_inv,mul_one]

theorem StableDirections.root_into (hK : StableDirections B K)
    (hL : StableDirections B L) (hr : GeomReductive (neutral B))
    (hf : ∀ X ∈ K, (∀ t, actMatrix (T.t t) X = X) → X ∈ L)
    {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) (hx : velocity u ∈ K) : velocity u ∈ L := by
  obtain ⟨v,a,hv,hs⟩ := reductive_triple
    Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
    Conjectures.GeneralizedRamanujan.UnipotentIrreducible hr hu
  obtain ⟨c,hc,he⟩ := triple_scale hu hv hs
  have k := hK.commutator hx (tangent_to_lie (root_tangent hv))
  have l := hf _ k (root_bracket_fixed hu hv)
  have hl := hL.commutator l (tangent_to_lie (root_tangent hu))
  dsimp only at he
  rw [he] at hl
  exact (L.smul_mem_iff hc).mp hl

theorem StableDirections.into (hK : StableDirections B K)
    (hL : StableDirections B L) (hr : GeomReductive (neutral B))
    (hk : K ≤ lieSpace (neutral B))
    (hf : ∀ X ∈ K, (∀ t, actMatrix (T.t t) X = X) → X ∈ L) : K ≤ L := by
  intro Z hz
  let A := orbitExpansion T Z
  rw [A.total]
  apply L.sum_mem
  intro b hb
  have h := hK.component hz A b hb
  by_cases e : b = 0
  · apply hf _ h
    intro t
    rw [A.eigen t b hb]
    simp [e,wtEval]
  by_cases h0 : A.coeff b = 0
  · rw [h0];exact L.zero_mem
  have hu := nonzero_weight_root (T := T) (hk h) h0 b e (fun t => A.eigen t b hb)
  rw [← exp_velocity (A.coeff b)]
  exact hK.root_into hL hr hf hu (by rwa [exp_velocity])

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStableRootReduction

section SourceDifferentialSpan
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem SingleDiff.in_span (hd : SingleDiff ρ d) (hX : X ∈ lieSpace (neutral B)) :
    d X ∈ Submodule.span ℂ (Set.range fun g => ρ g - 1) := by
  by_contra hn
  obtain ⟨l,hl,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have e (g) : l (ρ g) = l 1 := by
    have he : l (ρ g - 1) ∈ Submodule.map l (Submodule.span ℂ (Set.range fun g => ρ g - 1)) :=
      ⟨_,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
    rwa [h,Submodule.mem_bot,map_sub,sub_eq_zero] at he
  apply hl
  have h' := hd.exp hX l
  simp_rw [e] at h'
  exact h'.unique (hasDerivAt_const _ _)

theorem SingleDiff.image_stable (hd : SingleDiff ρ d) :
    RepStable (repConj ρ) ((lieSpace (neutral B)).map d) := by
  rintro g _ ⟨Z,hZ,rfl⟩
  obtain ⟨a,rfl⟩ := fromNeutral_surjective B g
  exact ⟨_,lie_conjugate _ _ a.property Z hZ,hd.covariant hZ a⟩

def traceNull (d : Square m →ₗ[ℂ] Module.End ℂ V) (B : MatrixFrame F m) :
    Submodule ℂ (Square m) :=
  { carrier := {X | X ∈ lieSpace (neutral B) ∧
      ∀ Y ∈ lieSpace (neutral B), LinearMap.trace ℂ V (d X * d Y) = 0}, add_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      exact ⟨add_mem ha hb,fun Y hy => by rw [map_add,add_mul,map_add,ea Y hy,eb Y hy,add_zero]⟩
    zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
    smul_mem' := by
      rintro c a ⟨ha,ea⟩
      exact ⟨Submodule.smul_mem _ c ha,fun Y hy => by rw [map_smul,smul_mul_assoc,map_smul,ea Y hy,smul_zero]⟩ }

theorem SingleDiff.kernel_stable (hd : SingleDiff ρ d) :
    StableDirections B (lieSpace (neutral B) ⊓ LinearMap.ker d) := by
  rintro g hg Z ⟨hz,he⟩
  exact ⟨lie_conjugate _ _ hg Z hz,LinearMap.mem_ker.mpr
    ((hd.covariant hz ⟨g,hg⟩).trans (by rw [LinearMap.mem_ker.mp he,map_zero]))⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDifferentialSpan

section SourceSingleKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem expInside_add (hX : X ∈ lieSpace (neutral B)) (z t : ℂ) :
    expInside hX (z+t) = expInside hX z * expInside hX t := by
  unfold expInside
  rw [← map_mul]
  apply congrArg (fromNeutral B)
  apply Subtype.ext
  change expMatrix X (z+t) = expMatrix X z * expMatrix X t
  unfold expMatrix
  rw [← map_mul]
  exact congrArg (asGL m).symm (Units.ext (expLine_add _ _ _))

theorem SingleDiff.exp_trivial (hd : SingleDiff ρ d) (hX : X ∈ lieSpace (neutral B)) (he : d X = 0)
    (z : ℂ) : ρ (expInside hX z) = 1 := by
  have hv := hd.exp hX
  rw [he] at hv
  exact congrFun (UniCurve.line_velocity_unique _ (fun _ => 1) 0 hv (Velocity.const 1)
    (by rw [expInside_zero,map_one]) rfl (fun x y => by rw [expInside_add,map_mul])
    (fun _ _ => (one_mul _).symm)) z

def singleKernel (ρ : inside B.G B.J →* Module.End ℂ V) :=
  (ρ.comp (fromNeutral B)).ker.map (neutral B).subtype

omit [FiniteDimensional ℂ V] in
theorem in_singleKernel {a : neutral B} :
    a.val ∈ singleKernel ρ ↔ ρ (fromNeutral B a) = 1 := by
  constructor
  · rintro ⟨b,hb,h⟩
    have e : b = a := Subtype.ext h
    subst b
    exact hb
  · exact fun h => ⟨a,h,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem singleKernel_le : singleKernel ρ ≤ neutral B := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

theorem singleKernel_closed (h : RationalSingle ρ) (hc : ZClosed (neutral B)) :
    ZClosed (singleKernel ρ) := by
  intro g hg
  have hmem := hc g (fun p hp => hg p (fun x hx => hp x (singleKernel_le hx)))
  let a : neutral B := ⟨g,hmem⟩
  apply (in_singleKernel (a := a)).mpr
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨p,hp⟩ := h.poly l
  rw [map_sub,← hp]
  have he := hg (p - MvPolynomial.C (l 1)) (by
    rintro _ ⟨b,hb,rfl⟩
    change ρ (fromNeutral B b) = 1 at hb
    rw [map_sub,MvPolynomial.eval_C]
    exact sub_eq_zero.mpr ((hp b).trans (congrArg l hb)))
  rw [map_sub,MvPolynomial.eval_C] at he
  exact he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleKernel

section SourceSingleRadical
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

theorem SingleDiff.trivial (hd : SingleDiff ρ d) (h : RationalSingle ρ)
    (hr : GeomReductive (neutral B))
    (he : (lieSpace (neutral B)).map d = ⊥) : ∀ g x, ρ g x = x := by
  have hl : lieSpace (neutral B) ≤ lieSpace (singleKernel ρ) := by
    intro Z hZ
    have hz : d Z ∈ (lieSpace (neutral B)).map d := ⟨_,hZ,rfl⟩
    rw [he,Submodule.mem_bot] at hz
    apply curve_lie _ (expMatrix Z) _ (exp_at_zero _) (exp_inverse _) _ (expMatrix_deriv Z)
    intro z
    exact (in_singleKernel (a := ⟨_,exp_in_neutral hZ z⟩)).mpr (hd.exp_trivial hZ hz z)
  have hk := subgroup_of_lie _ _ hr.1 hr.2.1 (singleKernel_closed h hr.1) singleKernel_le hl
  intro g x
  obtain ⟨a,rfl⟩ := fromNeutral_surjective B g
  rw [(in_singleKernel (a := a)).mp (hk a.property)]
  rfl

theorem SingleDiff.radical_stable (hd : SingleDiff ρ d) : StableDirections B (traceNull d B) := by
  rintro g hg Z ⟨hZ,hq⟩
  refine ⟨lie_conjugate _ _ hg Z hZ,?_⟩
  intro W hw
  let a := fromNeutral B ⟨g,hg⟩
  let u : neutral B := ⟨g,hg⟩
  have h' := hq _ (lie_conjugate _ _ (u⁻¹ : neutral B).property W hw)
  rw [hd.covariant hw (u⁻¹),map_inv] at h'
  rw [hd.covariant hZ u]
  change LinearMap.trace ℂ V (ρ a * d Z * ρ a⁻¹ * d W) = _
  change LinearMap.trace ℂ V (d Z * (ρ a⁻¹ * d W * ρ (a⁻¹)⁻¹)) = 0 at h'
  rw [inv_inv,← mul_assoc,← mul_assoc] at h'
  rw [mul_assoc,mul_assoc,LinearMap.trace_mul_comm ℂ (ρ a)]
  simpa only [mul_assoc] using h'

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleRadical

section SourceSingleWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

def torusInside (T : TorusChart r (neutral B)) : SplitPoints r ℂ →* inside B.G B.J :=
  (fromNeutral B).comp (T.t.codRestrict (neutral B) fun t => T.inside ⟨t,rfl⟩)

omit [FiniteDimensional ℂ V] in
theorem torus_coeff_regular (h : RationalSingle ρ) (x : V) (l : Dual ℂ V) :
    (fun t => l (ρ (torusInside T₀ t) x)) ∈ weightSpan ℂ r := by
  obtain ⟨f,hf⟩ := h x l
  exact (show (fun t => f.val (fun _ => torusPoint T₀ t)) =
    (fun t => l (ρ (torusInside T₀ t) x)) from funext fun t => hf (torusInside T₀ t)) ▸
      torus_regular T₀ f

theorem torus_vec_sum (h : RationalSingle ρ) (x : V) :
    ∃ (s : Finset (Weight r)) (v : Weight r → V),
      ∀ t, ρ (torusInside T₀ t) x = ∑ a ∈ s, weightCharacter ℂ a t • v a := by
  classical
  let b := finBasis ℂ V
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (torus_coeff_regular T₀ h x (b.coord i))
  let s := Finset.univ.biUnion fun i => (c i).support
  refine ⟨s,fun a => ∑ i, (c i) a • b i,fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr (ρ (torusInside T₀ t) x)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrFun (hc i) t
  change b.coord i _ • _ = _
  rw [← he]
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]
  rw [← Finset.sum_subset (show (c i).support ⊆ s from Finset.subset_biUnion_of_mem (fun j => (c j).support) hi)
    (f := fun a => (weightCharacter ℂ a t * (c i) a) • b i) (by
      intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha])]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleWeights

section SourceSingleEigenbasis
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

omit [FiniteDimensional ℂ V] in
theorem torus_vec_eigen (x : V) {s : Finset (Weight r)} {v : Weight r → V}
    (he : ∀ t, ρ (torusInside T₀ t) x = ∑ a ∈ s, weightCharacter ℂ a t • v a)
    (a : Weight r) (ha : a ∈ s) (t : SplitPoints r ℂ) :
    ρ (torusInside T₀ t) (v a) = weightCharacter ℂ a t • v a := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply linearIndependent_iff'.mp hi s (fun b =>
    l (ρ (torusInside T₀ t) (v b) - weightCharacter ℂ b t • v b)) _ a ha
  funext u
  have h := congrArg l (he (t*u))
  rw [map_mul,map_mul,mul_apply_eq_comp,he] at h
  simp only [map_sum,map_smul,smul_eq_mul,map_mul] at h
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    map_sub,map_smul,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro i _;ring
  · intro i _;ring

theorem torus_eigenbasis (h : RationalSingle ρ) :
    ∃ (ι : Type) (_ : Finite ι) (b : Basis ι ℂ V) (a : ι → Weight r),
      ∀ i t, ρ (torusInside T₀ t) (b i) = weightCharacter ℂ (a i) t • b i := by
  let S : Set V := {x | ∃ a : Weight r, ∀ t,
    ρ (torusInside T₀ t) x = weightCharacter ℂ a t • x}
  have hs : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨s,v,he⟩ := torus_vec_sum T₀ h x
    have eq := he 1
    simp only [map_one,one_apply_eq_self,one_smul] at eq
    rw [eq]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span
      ⟨i,torus_vec_eigen T₀ x he i hi⟩
  obtain ⟨s,sub,span,ind⟩ := exists_linearIndependent ℂ S
  let b := Basis.mk ind (by rw [Subtype.range_coe];exact hs.ge.trans span.ge)
  choose a ha using fun i : s => show ∃ a : Weight r, ∀ t,
    ρ (torusInside T₀ t) i.val = weightCharacter ℂ a t • i.val from sub i.property
  exact ⟨s,Module.Finite.finite_basis b,b,a,fun i t => by simpa only [b,Basis.mk_apply] using ha i t⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSingleEigenbasis

section SourceTorusMirror
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

theorem torus_lift (hx : X ∈ lieSpace (neutral B))
    (hf : ∀ s, actMatrix (T₀.t s) X = X) :
    ∃ t : ℂ → SplitPoints r ℂ, (∀ z, T₀.t (t z) = expMatrix X z) ∧
      t 0 = 1 ∧ ∀ z, (t z)⁻¹ = t (-z) := by
  have he (s) : Commute (asGL m (T₀.t s)).val (lin X) := by
    have eq := congrArg (fun M : Square m => M * (T₀.t s).val) (hf s)
    simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at eq
    change lin (T₀.t s).val * lin X = lin X * lin (T₀.t s).val
    rw [← map_mul,← map_mul,eq]
  choose t ht using fun z => exp_in_torus (T := T₀) (lie_tangent hx) he z
  have e (z) : T₀.t (t z) = expMatrix X z := (asGL m).eq_symm_apply.mpr (ht z)
  refine ⟨t,e,T₀.injective ?_,fun z => T₀.injective ?_⟩
  · rw [e,exp_at_zero,map_one]
  · rw [map_inv,e,e,exp_inverse]

theorem torus_param_diff (ht : ∀ z, T₀.t (t z) = expMatrix X z) (i : Fin r) :
    DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0 := by
  obtain ⟨p,hp⟩ := T₀.inverse i
  have hd := single_curve_eval p (expMatrix X) (exp_at_zero X) (exp_inverse X) X (expMatrix_deriv X)
  have e (z : ℂ) : MvPolynomial.eval (entriesInv (expMatrix X z)) p = (t z i : ℂ) := by
    rw [← ht];exact hp (t z)
  simp_rw [e] at hd
  exact hd.differentiableAt

def mirror (t : ℂ → SplitPoints r ℂ) (z : ℂ) : SplitPoints r ℂ :=
  fun i => Units.map (starRingEnd ℂ).toMonoidHom (t (conj z) i)

theorem weight_product (a : Weight r) (s : SplitPoints r ℂ) :
    weightCharacter ℂ a s = ∏ i, (s i : ℂ) ^ a i := by
  change Units.coeHom ℂ (∏ i, s i ^ a i) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => Units.val_zpow_eq_zpow_val _ _

theorem mirror_weight (a : Weight r) (z : ℂ) :
    weightCharacter ℂ a (mirror t z) = conj (weightCharacter ℂ a (t (conj z))) := by
  simp only [weight_product,map_prod,map_zpow₀,mirror]
  rfl

theorem weight_diff (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)
    (a : Weight r) : DifferentiableAt ℂ (fun z => weightCharacter ℂ a (t z)) 0 := by
  simp only [weight_product]
  apply DifferentiableAt.fun_finsetProd
  exact fun i _ => (ht i).zpow (Or.inl (Units.ne_zero _))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusMirror

section SourceMirrorCurve
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

include ht in
theorem mirror_deriv (a : Weight r) :
    HasDerivAt (fun z => weightCharacter ℂ a (mirror t z))
      (conj (deriv (fun z => weightCharacter ℂ a (t z)) 0)) 0 := by
  simp only [mirror_weight]
  simpa only [Function.comp_def,map_zero] using (weight_diff ht a).hasDerivAt.conj_conj

include ht in
theorem mirror_entry (i j : Fin m) :
    DifferentiableAt ℂ (fun z => (T₀.t (mirror t z)).val i j) 0 := by
  obtain ⟨s,c,e⟩ := T₀.regular i j
  simp_rw [e]
  apply DifferentiableAt.fun_sum
  exact fun a _ => (mirror_deriv ht a).differentiableAt.const_mul _

omit [FiniteDimensional ℂ V] in
include ht in
theorem mirror_curve (h0 : t 0 = 1) (hi : ∀ z, (t z)⁻¹ = t (-z)) :
    ∃ Y ∈ lieSpace (neutral B), ∀ (d : Square m →ₗ[ℂ] Module.End ℂ V), SingleDiff ρ d →
      Velocity (fun z => ρ (torusInside T₀ (mirror t z))) (d Y) := by
  let u := fun z => T₀.t (mirror t z)
  have hu (z) : u z ∈ neutral B := T₀.inside ⟨_,rfl⟩
  have hzero : u 0 = 1 := by
    have e : mirror t 0 = 1 := by funext i;simp [mirror,h0]
    rw [show u 0 = T₀.t (mirror t 0) from rfl,e,map_one]
  have hinv (z) : (u z)⁻¹ = u (-z) := by
    unfold u
    rw [← map_inv]
    apply congrArg
    funext i
    simp only [Pi.inv_apply,mirror,map_neg,← hi, map_inv]
  let Z : Square m := Matrix.of fun i j => deriv (fun z => (u z).val i j) 0
  have he : HasDerivAt (fun z => (u z).val) Z 0 := by
    change HasDerivAt (fun z i j => (u z).val i j)
      (fun i j => deriv (fun z => (u z).val i j) 0) 0
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (mirror_entry T₀ ht i j).hasDerivAt
  exact ⟨Z,curve_lie _ u hu hzero hinv Z he,fun d hd => hd u hu hzero hinv _ he⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMirrorCurve

section SourceMirrorTrace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

omit [FiniteDimensional ℂ V] in
theorem eigen_deriv {x : V} {f : ℂ → Module.End ℂ V} {z : Module.End ℂ V} {a : ℂ → ℂ}
    {c : ℂ} (hv : Velocity f z) (h : ∀ w, f w x = a w • x)
    (ha : HasDerivAt a c 0) : z x = c • x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have he := hv (endRead (x,l))
  change HasDerivAt (fun w => l (f w x)) (l (z x)) 0 at he
  simp_rw [h,map_smul,smul_eq_mul] at he
  rw [map_sub,map_smul,smul_eq_mul,he.unique (ha.mul_const (l x)),sub_self]

omit [FiniteDimensional ℂ V] in
theorem mirror_trace {ι : Type} [Fintype ι] (b : Basis ι ℂ V) (c : ι → ℂ)
    (P Q : Module.End ℂ V) (hp : ∀ i, P (b i) = c i • b i)
    (hq : ∀ i, Q (b i) = conj (c i) • b i)
    (h : LinearMap.trace ℂ V (P*Q) = 0) : P = 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace] at h
  have he (i : ι) : (LinearMap.toMatrix b b (P*Q)).diag i = (Complex.normSq (c i) : ℂ) := by
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,mul_apply_eq_comp,hq,map_smul,hp,
      map_smul,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.smul_apply,
      Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,mul_one,mul_comm,Complex.mul_conj]
  simp_rw [he] at h
  have hz : ∑ i, Complex.normSq (c i) = 0 := by exact_mod_cast h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (c i))).mp hz
  apply b.ext
  intro i
  rw [hp,Complex.normSq_eq_zero.mp (hs i (Finset.mem_univ _)),zero_smul,LinearMap.zero_apply]

theorem SingleDiff.fixed_null (h : RationalSingle ρ) (hd : SingleDiff ρ d)
    (hx : X ∈ traceNull d B) (hf : ∀ s, actMatrix (T₀.t s) X = X) : d X = 0 := by
  obtain ⟨t,ht,h0,hi⟩ := torus_lift T₀ hx.1 hf
  have hdiff := torus_param_diff T₀ ht
  obtain ⟨Z,hZ,hz⟩ := mirror_curve (ρ := ρ) T₀ hdiff h0 hi
  obtain ⟨ι,fin,b,a,he⟩ := torus_eigenbasis T₀ h
  let := Fintype.ofFinite ι
  let c := fun i => deriv (fun z => weightCharacter ℂ (a i) (t z)) 0
  apply mirror_trace b c _ (d Z) _ _ (hx.2 Z hZ)
  · intro i
    apply eigen_deriv (hd.exp hx.1) _ (weight_diff hdiff (a i)).hasDerivAt
    intro z
    have e : expInside hx.1 z = torusInside T₀ (t z) :=
      congrArg (fromNeutral B) (Subtype.ext (ht z).symm)
    rw [e,he]
  · intro i
    exact eigen_deriv (hz d hd) (fun z => he i (mirror t z)) (mirror_deriv hdiff (a i))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMirrorTrace

section SourceReductiveSplitting
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

include T₀ in
theorem SingleDiff.trace_faithful (h : RationalSingle ρ) (hd : SingleDiff ρ d)
    (hr : GeomReductive (neutral B)) (hx : X ∈ traceNull d B) : d X = 0 := by
  have e := hd.radical_stable.into hd.kernel_stable hr (fun _ hz => hz.1)
    (T := T₀) (fun Z hz hf => ⟨hz.1,LinearMap.mem_ker.mpr (hd.fixed_null T₀ h hz hf)⟩)
  exact LinearMap.mem_ker.mp (e hx).2

theorem based_single_trace (D : BasedDual G B r) : SingleTraceLaw B.G B.J := by
  intro U _ _ _ σ h
  obtain ⟨δ,hδ⟩ := single_derivative h
  by_cases e : (lieSpace (neutral B)).map δ = ⊥
  · exact Or.inl (hδ.trivial h D.red e)
  right
  refine ⟨_,e,hδ.image_stable,?_,?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩ hz
    exact hδ.trace_faithful D.target h D.red ⟨hZ,fun Y hY => hz _ ⟨Y,hY,rfl⟩⟩
  · rintro _ ⟨Z,hZ,rfl⟩
    exact hδ.in_span hZ

theorem based_split (D : BasedDual G B r) (k : ℕ) : SplitFiniteTranslations B.G B.J k :=
  (based_single_trace D).pair.split k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductiveSplitting

namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)

def UniformEntries : Prop :=
  ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ w, ‖l (ρ w x)‖ ≤ C

def UnitSpan (A : End ℂ V) : Prop :=
  Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ A x = z • x} = ⊤

theorem eigen_pow_action (g : W) (x : V) (z : ℂ) (h : ρ g x = z • x) (n : ℕ) :
    ρ (g ^ n) x = z ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,map_mul,mul_apply_eq_comp,h,map_smul,ih,smul_smul,mul_comm,pow_succ]

theorem inverse_eigen (g : W) {x : V} (hx : x ≠ 0) {z : ℂ} (h : ρ g x = z • x) :
    z ≠ 0 ∧ ρ g⁻¹ x = z⁻¹ • x := by
  have he := congrArg (ρ g⁻¹) h
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_smul] at he
  have hz : z ≠ 0 := by intro ez;rw [ez,zero_smul] at he;exact hx he
  exact ⟨hz,by nth_rw 2 [he];rw [inv_smul_smul₀ hz]⟩

theorem eigen_norm_le (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ ≤ 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨C,hC⟩ := hb x l
  by_contra! ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖l x‖) ha
  have hu := hC (g^n)
  rw [eigen_pow_action ρ g x z h,map_smul,norm_smul,norm_pow] at hu
  exact (not_lt.mpr hu) ((div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hn)

theorem eigen_norm_eq (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ = 1 := by
  obtain ⟨hz,hi⟩ := inverse_eigen ρ g hx h
  have h' := eigen_norm_le ρ hb _ hx hi
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hz)] at h'
  exact le_antisymm (eigen_norm_le ρ hb g hx h) h'

end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)

theorem jordan_action (g : W) (x y : V) (z : ℂ) (hx : ρ g x = z • x)
    (hy : ρ g y = x + z • y) (n : ℕ) :
    ρ (g^(n+1)) y = ((n+1 : ℕ) : ℂ) • (z^n • x) + z^(n+1) • y := by
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [pow_succ g (n+1),map_mul,mul_apply_eq_comp,hy,map_add,map_smul,ih,
      eigen_pow_action ρ g x z hx,smul_add,smul_comm z,smul_smul z,smul_smul z,
      ← pow_succ',← pow_succ',Nat.cast_succ (n+1),add_smul,one_smul]
    rw [← add_assoc,add_comm (z^(n+1) • x)]

theorem no_jordan (hb : UniformEntries ρ) (g : W) (z : ℂ) (y : V)
    (h : ((ρ g - z • 1)^2 : End ℂ V) y = 0) : (ρ g - z • 1) y = 0 := by
  let x := (ρ g - z • 1) y
  have hx : ρ g x = z • x := by
    rw [sq,mul_apply_eq_comp] at h
    change (ρ g - z • 1) x = 0 at h
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at h
  have hy : ρ g y = x + z • y := by simp [x]
  by_contra hn
  have hz := eigen_norm_eq ρ hb g (x := x) hn hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ (show x ≠ 0 from hn)
  obtain ⟨C,hC⟩ := hb y l
  obtain ⟨n,hN⟩ := exists_nat_gt ((C + ‖l y‖) / ‖l x‖)
  have e := congrArg l (jordan_action ρ g x y z hx hy n)
  rw [map_add,map_smul,map_smul,map_smul] at e
  have b := (norm_sub_le (l (ρ (g^(n+1)) y)) (z^(n+1) • l y)).trans
    (add_le_add_left (hC _) _)
  rw [e,add_sub_cancel_right,norm_smul,norm_smul,norm_smul,norm_pow,norm_pow,hz,
    one_pow,one_pow,one_mul,one_mul,Complex.norm_natCast] at b
  have q := (div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hN
  push_cast at b
  nlinarith [norm_nonneg (l x)]

end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)

theorem bounded_unit_span [FiniteDimensional ℂ V] (hb : UniformEntries ρ) (g : W) :
    UnitSpan (ρ g) := by
  unfold UnitSpan
  apply top_unique
  rw [← (ρ g).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro z x hx
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  let A := ρ g - z • 1
  have h (m : ℕ) (hm : (A ^ m) x = 0) : A x = 0 := by
    induction m with
    | zero => simp only [pow_zero,one_apply_eq_self] at hm;rw [hm,map_zero]
    | succ m ih =>
      cases m with
      | zero => simpa using hm
      | succ m =>
        apply ih
        rw [pow_succ',mul_apply_eq_comp]
        apply no_jordan ρ hb g z
        change (A ^ 2) ((A ^ m) x) = 0
        rw [← mul_apply_eq_comp,← pow_add,add_comm]
        exact hm
  have he := h n hn
  simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at he
  by_cases hz : x = 0
  · rw [hz];exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨z,eigen_norm_eq ρ hb g hz he,he⟩

theorem eigen_int_norm (g : W) {x : V} (hx : x ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (h : ρ g x = z • x) (m : ℤ) (l : V →ₗ[ℂ] ℂ) :
    ‖l (ρ (g ^ m) x)‖ = ‖l x‖ := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,eigen_pow_action ρ g x z h];simp [hz]
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,eigen_pow_action ρ _ _ _ (inverse_eigen ρ g hx h).2]
    simp [hz]

theorem bounded_powers (g : W) (hs : UnitSpan (ρ g)) (x : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ c : ℝ, ∀ m : ℤ, ‖l (ρ (g ^ m) x)‖ ≤ c := by
  have h : x ∈ Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ ρ g x = z • x} := by
    rw [show Submodule.span ℂ _ = ⊤ from hs];trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,he⟩ := hx
    refine ⟨‖l x‖,fun m => ?_⟩
    by_cases h : x = 0
    · simp [h]
    exact (eigen_int_norm ρ g h hz he m l).le
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨a+b,fun m => ?_⟩
    rw [map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha m) (hb m))
  | smul z x _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨‖z‖ * c,fun m => ?_⟩
    rw [map_smul,map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)

end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (φ : W × SL →* B.G)

def weilAction : W →* End ℂ V := (Units.coeHom _).comp (weilUnits φ)

omit [FiniteDimensional ℂ V] in
theorem complete_inertia (h : Completes P φ) (i : D.degree.ker) :
    weilAction φ i.val = (P.r i.val).val.val := by
  have e := h.1.1 i.val
  have he : D.half i.val = 1 := halfNorm_inertia _ _ _ i
  rw [he,map_one] at e
  exact congrArg (fun a : B.G => a.val.val) e

theorem bounded_iff_frobenius (h : Completes P φ) :
    BoundedWeil (B := B) φ ↔ UnitSpan (weilAction φ D.frob) := by
  refine ⟨fun hb => bounded_unit_span (weilAction φ) hb D.frob,?_⟩
  intro hs x l
  let I := inertiaImage P.r D.degree.ker
  have : Finite I := P.inertiaFinite
  choose C hC using fun a : I => bounded_powers (weilAction φ) D.frob hs x (l.comp a.val.val.val)
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  refine ⟨R,fun w => ?_⟩
  let k := (D.degree w).toAdd
  let i : D.degree.ker := ⟨w * (D.frob ^ k)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp [D.degree_frob,k]⟩
  let a : I := ⟨P.r i.val,⟨i,rfl⟩⟩
  have hw : w = i.val * D.frob ^ k := (inv_mul_cancel_right _ _).symm
  change ‖l (weilAction φ w x)‖ ≤ R
  rw [hw,map_mul,mul_apply_eq_comp,complete_inertia P φ h]
  exact (hC a k).trans (hR (Set.mem_range_self a))

theorem pure_iff_frobenius :
    PureZero P ↔ ∃ ψ : W × SL →* B.G,
      Completes P ψ ∧ UnitSpan (weilAction ψ D.frob) := by
  exact exists_congr fun ψ => and_congr_right fun h => bounded_iff_frobenius P ψ h

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  (B : DualFrame W V)

theorem closed_extension : RelativelyClosed B.G := by
  classical
  intro u hu
  by_contra hn
  let _ := B.groupDelta
  have := B.finiteDelta
  let I := B.proj.range
  have : Finite I := Finite.of_injective (fun a : I => a.val) Subtype.val_injective
  let _ := Fintype.ofFinite I
  choose r hr using fun a : I => show ∃ b : B.G, B.proj b = a.val from a.property
  have exists_test (a : I) : ∃ p : MatrixTest V, Vanishes B.J p ∧
      test p ((r a).val⁻¹ * u).val ≠ 0 := by
    by_contra! h
    have he := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem (r a).property he)
  choose f hf ef using exists_test
  let g (a : I) : MatrixTest V :=
    MvPolynomial.rename (fun l : End ℂ V →ₗ[ℂ] ℂ =>
      l.comp (LinearMap.mulLeft ℂ ((r a).val⁻¹).val)) (f a)
  have eval (a : I) (v : (End ℂ V)ˣ) :
      test (g a) v.val = test (f a) ((r a).val⁻¹ * v).val := by
    unfold test g
    rw [MvPolynomial.eval_rename]
    rfl
  have hprod (v : (End ℂ V)ˣ) : test (∏ a, g a) v.val = ∏ a, test (g a) v.val :=
    map_prod _ _ _
  have vanish : Vanishes B.G (∏ a, g a) := by
    intro v hv
    let b : B.G := ⟨v,hv⟩
    let a : I := B.proj.rangeRestrict b
    rw [hprod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [eval]
    apply hf
    exact (B.kernel ((r a)⁻¹ * b)).mp (by rw [map_mul,map_inv,hr];exact inv_mul_cancel _)
  have h := hu _ vanish
  rw [hprod] at h
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => (eval a u).symm ▸ ef a) h

theorem finite_sl_trivial {H : Type} [Group H] [Finite H] (φ : SL →* H) (s : SL) :
    φ s = 1 := by
  apply Matrix.SL2.transvection_induction (fun a => φ a = 1) _ _ s
  · intro i j h c
    let t : ℂ → SL := Matrix.SpecialLinearGroup.transvection h
    have hp (x : ℂ) (n : ℕ) : t x ^ n = t (n*x) := by
      induction n with
      | zero =>
        rw [pow_zero]
        apply Subtype.ext
        simp [t]
      | succ n ih =>
        rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
        apply Subtype.ext
        exact Matrix.transvection_mul_transvection_same i j h _ _
    have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have e := pow_card_eq_one' (x := φ (t (c / Nat.card H)))
    rw [← map_pow,hp,mul_div_cancel₀ _ hn] at e
    exact e
  · intro a b ha hb
    rw [map_mul,ha,hb,one_mul]

theorem in_neutral (φ : W × SL →* B.G) (s : SL) : (φ (1,s)).val ∈ B.J := by
  let _ := B.groupDelta
  have := B.finiteDelta
  exact (B.kernel _).mp (finite_sl_trivial (B.proj.comp (φ.comp (MonoidHom.inr W SL))) s)

end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem trunc_length {k n : ℕ} (X : End ℂ V) (hk : X^k = 0) (hn : X^n = 0)
    (t : ℂ) : truncated k X t = truncated n X t := by
  suffices ∀ j l : ℕ, j ≤ l → X^j = 0 → truncated j X t = truncated l X t by
    rcases le_total k n with h|h
    · exact this k n h hk
    · exact (this n k h hn).symm
  intro j l h hj
  unfold truncated
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  rw [pow_eq_zero_of_le (le_of_not_gt (fun e => hi (Finset.mem_range.mpr e))) hj,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section

variable {ι V : Type} [AddCommGroup V] [Module ℂ V] (S : Subalgebra ℂ (ι → ℂ))

def controlled (A : ι → End ℂ V) : Prop := ∀ v (l : Dual ℂ V), (fun i => l (A i v)) ∈ S

theorem controlled_mul [FiniteDimensional ℂ V] {A B : ι → End ℂ V}
    (hA : controlled S A) (hB : controlled S B) :
    controlled S (fun i => A i * B i) := by
  let b := Module.finBasis ℂ V
  intro v l
  have e : (fun i => l ((A i * B i) v)) =
      ∑ j, (fun i => b.coord j (B i v)) * (fun i => l (A i (b j))) := by
    funext i
    rw [Finset.sum_apply,mul_apply_eq_comp]
    conv => lhs;rw [← b.sum_repr (B i v)]
    simp only [map_sum,map_smul,Pi.mul_apply,smul_eq_mul,Module.Basis.coord_apply]
  rw [e]
  exact S.sum_mem fun j _ => S.mul_mem (hB _ _) (hA _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.PureComparison

namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section

variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V} {P : LocalWD D B}
  {φ : W × SL →* B.G} (S : Subalgebra ℂ (ι → ℂ))

theorem controlled_const (T : End ℂ V) : controlled S (fun _ => T) :=
  fun v l => S.algebraMap_mem (l (T v))

theorem controlled_sl (h : Completes P φ) (g : ι → SL)
    (he : ∀ a, (fun i => entries (g i) a) ∈ S) :
    controlled S (fun i => wdValue φ (1,g i)) := by
  intro v l
  obtain ⟨p,hp⟩ := h.2.2 v l
  change (fun i => l ((φ (1,g i)).val.val v)) ∈ S
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    exact S.algebraMap_mem z
  | add p q hp hq =>
    simp only [map_add]
    exact S.add_mem hp hq
  | mul_X p a hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact S.mul_mem hp (he a)

end
end ResearchSupport.Defs.Ramanujan.C3.PureComparison

namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
abbrev A (m : ℕ) := End ℂ (Fin m → ℂ)
variable {m n : ℕ} (i j : Fin n) (z : ℂ)

def entry (a b : Fin m) : A m →ₗ[ℂ] ℂ :=
  { toFun := fun f => f (Pi.single b 1) a
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

def mat (m : ℕ) (t : Bool) : Matrix (Fin m) (Fin m) (TuplePolynomial (A m) n) :=
  Matrix.of fun a b => X (i,t,entry a b)

theorem det_eval (x : Fin n → (A m)ˣ) :
    tupleEval (((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det) x =
    LinearMap.det (z • (x j).val - (x i).val) * LinearMap.det ((x j)⁻¹).val := by
  unfold tupleEval
  rw [map_mul,RingHom.map_det,RingHom.map_det,← LinearMap.det_toMatrix',← LinearMap.det_toMatrix']
  congr 2 <;> ext a b <;>
    simp [RingHom.mapMatrix_apply,mat,entry,LinearMap.toMatrix'_apply]

end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest

namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem det_inv_mul (a : (A m)ˣ) :
    LinearMap.det a.val * LinearMap.det (a⁻¹).val = 1 := by
  rw [← map_mul,Units.mul_inv,map_one]

def word (w : Γ) : ExcursionWord Γ G J where
  arity := n
  legs t := if t = i then w else 1
  test := ((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det
  invariant := by
    intro a _ b _ x _
    rw [det_eval,det_eval]
    simp only [Units.val_mul,mul_inv_rev]
    rw [← smul_mul_assoc,← mul_smul_comm,← sub_mul,← mul_sub]
    simp only [map_mul]
    generalize LinearMap.det (z • (x j).val - (x i).val) = t
    generalize LinearMap.det ((x j)⁻¹).val = u
    calc
      _ = (t * u) * (LinearMap.det a.val * LinearMap.det (a⁻¹).val) *
          (LinearMap.det b.val * LinearMap.det (b⁻¹).val) := by ac_rfl
      _ = _ := by rw [det_inv_mul,det_inv_mul,mul_one,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest

namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem evaluate (w : Γ) (ρ : Γ →* G) (hne : j ≠ i) :
    jointValue ρ (word (J := J) i j z w) =
      LinearMap.det (algebraMap ℂ (A m) z - (ρ w).val.val) := by
  unfold jointValue
  dsimp only [word]
  rw [det_eval]
  simp [hne,Algebra.algebraMap_eq_smul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

def LeviSeparation (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    IsDomain (regularTuples K.frame.J 1) ∧
    SplitFiniteTranslations K.frame.G K.frame.J (2 * finrank ℂ (End ℂ (Fin m → ℂ)))

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)

theorem levi_weil_compare (geom : LeviSeparation C p) (Q : LocalWD p.frame K.frame)
    (he : ∀ b : ExcursionWord p.weil K.frame.G K.frame.J,
      b.arity = 2 * finrank ℂ (End ℂ (Fin m → ℂ)) → jointValue P.r b = jointValue Q.r b) :
    ∃ g : K.frame.G, g.val ∈ K.frame.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w := by
  let := (geom R K).1
  exact fixed_arity_conjugacy P.r Q.r K.frame.sub (frame_points K.frame _) (geom R K).2
    (P.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit P))
    (Q.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit Q)) he

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

def joinTorus (x : SplitPoints r ℂ) (z : ℂ) : SplitPoints r ℂ :=
  fun i => Units.mk0 (Complex.exp (z * Complex.log (x i))) (Complex.exp_ne_zero _)

theorem joinTorus_zero (x : SplitPoints r ℂ) : joinTorus x 0 = 1 := by
  funext i
  apply Units.ext
  simp [joinTorus]

theorem joinTorus_one (x : SplitPoints r ℂ) : joinTorus x 1 = x := by
  funext i
  apply Units.ext
  simp [joinTorus,Complex.exp_log]

theorem joinTorus_diff (x : SplitPoints r ℂ) {f : SplitPoints r ℂ → ℂ}
    (h : f ∈ weightSpan ℂ r) : Differentiable ℂ (fun z => f (joinTorus x z)) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    change Differentiable ℂ (fun z => ((∏ i, joinTorus x z i ^ a i : ℂˣ) : ℂ))
    simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val]
    apply Differentiable.fun_finsetProd
    intro i _
    exact (differentiable_id.mul_const (Complex.log (x i))).cexp.zpow
      (Or.inl fun _ => Complex.exp_ne_zero _)
  | zero => exact differentiable_const _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ ha => exact ha.const_smul a

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

theorem curve_intersect (f g : ℂ → ℂ) (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hf : f 1 ≠ 0) (hg : g 0 ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  by_contra! he
  have hz : ∀ᶠ z in nhds (0 : ℂ), g z ≠ 0 :=
    dg.continuous.continuousAt.eventually_ne hg
  have h : Filter.EventuallyEq (nhds (0 : ℂ)) f (fun _ => 0) :=
    hz.mono fun z h => by_contra fun hn => h (he z hn)
  have a : AnalyticOnNhd ℂ f Set.univ := fun z _ => df.analyticAt z
  exact hf (congrFun (a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h) 1)

open Reynolds
theorem torus_shift {H L : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)
    (h : T.t.range ≤ L) (x : SplitPoints r ℂ) : openShift L (T.t x) := by
  intro p q hp hq
  let e := fun (f : Reg m ℂ) (z : ℂ) => eval (entriesInv (T.t (joinTorus x z))) f
  have hd (f : Reg m ℂ) : Differentiable ℂ (e f) := by
    exact joinTorus_diff x (T.regular_span (RingHom.id ℂ) f)
  obtain ⟨z,a,b⟩ := curve_intersect (e p) (e q) (hd p) (hd q)
    (by simpa only [e,joinTorus_one] using hp)
    (by simpa only [e,joinTorus_zero,map_one] using hq)
  exact ⟨_,h ⟨joinTorus x z,rfl⟩,a,b⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

theorem levi_generators_irreducible (D : BasedDual G B r)
    (S : StandardLevi (G.group.localPoints v) r) :
    ZIrreducible (Subgroup.closure (DualLeviGenerators S D)) := by
  let L := Subgroup.closure (DualLeviGenerators S D)
  apply generated_irreducible
  rintro g (⟨x,rfl⟩|⟨a,b,u,z,h₁,h₂,h₃,hu,rfl⟩)
  · have h : D.target.t.range ≤ L := fun _ h => Subgroup.subset_closure (Or.inl h)
    exact torus_shift D.target h x
  have h (t : ℂ) : u t ∈ L :=
    Subgroup.subset_closure (Or.inr ⟨a,b,u,t,h₁,h₂,h₃,hu,rfl⟩)
  rcases hu with ha|ha <;> exact root_openShift ha h z

theorem levi_irreducible :
    ZIrreducible (K.frame.J.comap (asGL m).toMonoidHom) := by
  have e : K.frame.J.comap (asGL m).toMonoidHom =
      Subgroup.closure (DualLeviGenerators S D) := by
    rw [K.generated]
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (show y = x from (asGL m).injective he) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [e]
  exact levi_generators_irreducible D S

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)
open WeilRigidity MvPolynomial
theorem levi_nonzero (f : regularTuples K.frame.J 1) (hf : f ≠ 0) :
    ∃ p : Reg m ℂ, (∃ g ∈ K.frame.J.comap (asGL m).toMonoidHom, eval (entriesInv g) p ≠ 0) ∧
      ∀ g, ∀ h : g ∈ K.frame.J.comap (asGL m).toMonoidHom, eval (entriesInv g) p = f.val (fun _ => ⟨asGL m g,h⟩) := by
  obtain ⟨q,hq⟩ := f.property
  have e (g) (h : g ∈ K.frame.J.comap (asGL m).toMonoidHom) :
      eval (entriesInv g) (bind₁ neutralSlots q) = f.val (fun _ => ⟨asGL m g,h⟩) := by
    rw [neutral_poly,← hq];rfl
  refine ⟨_,?_,e⟩
  by_contra! hn
  apply hf
  apply Subtype.ext
  funext t
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
  rw [ht]
  obtain ⟨z,hz⟩ := t 0
  obtain ⟨g,rfl⟩ := (asGL m).surjective z
  exact (e g hz).symm.trans (hn g hz)

theorem levi_domain : IsDomain (regularTuples K.frame.J 1) := by
  have : NoZeroDivisors (regularTuples K.frame.J 1) := by
    constructor
    intro f g he
    by_contra! hn
    obtain ⟨p,hp,ep⟩ := levi_nonzero K f hn.1
    obtain ⟨q,hq,eq⟩ := levi_nonzero K g hn.2
    obtain ⟨a,ha,h₁,h₂⟩ := levi_irreducible K p q hp hq
    rw [ep a ha] at h₁
    rw [eq a ha] at h₂
    exact mul_ne_zero h₁ h₂
      (congrArg (fun z : regularTuples K.frame.J 1 => z.val (fun _ => ⟨asGL m a,ha⟩)) he)
  exact NoZeroDivisors.to_isDomain _

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

theorem torus_single_trace (T : TorusChart r (neutral B)) (red : GeomReductive (neutral B)) : SingleTraceLaw B.G B.J := by
  intro U _ _ _ σ h
  obtain ⟨δ,hδ⟩ := single_derivative h
  by_cases e : (lieSpace (neutral B)).map δ = ⊥
  · exact Or.inl (hδ.trivial h red e)
  right
  refine ⟨_,e,hδ.image_stable,?_,?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩ hz
    exact hδ.trace_faithful T h red ⟨hZ,fun Y hY => hz _ ⟨Y,hY,rfl⟩⟩
  · rintro _ ⟨Z,hZ,rfl⟩
    exact hδ.in_span hZ

def leviGroup (K : DualLeviAt C p S) :=
  K.frame.J.comap (asGL m).toMonoidHom

theorem levi_le : leviGroup K ≤ neutral B := by
  intro g hg
  exact K.inc.connected hg

def leviTorus : TorusChart r (leviGroup K) where
  t := D.target.t
  inside := by
    intro x hx
    change asGL m x ∈ K.frame.J
    rw [K.generated]
    exact ⟨x,Subgroup.subset_closure (Or.inl hx),rfl⟩
  injective := D.target.injective
  regular := D.target.regular
  inverse := D.target.inverse
  maximal := fun g hg => D.target.maximal g (levi_le K hg)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

open MvPolynomial
theorem levi_closed : ZClosed (leviGroup K) := by
  intro x hx
  apply K.frame.closed
  intro q hq
  have e (y : GLPoints m ℂ) : eval (entriesInv y) (bind₁ testSlot q) =
      test q (asGL m y).val := eval_test_poly _ _
  change test q (asGL m x).val = 0
  rw [← e]
  apply hx
  intro y hy
  rw [e]
  exact hq _ hy

def LeviRadicalFree : Prop :=
  ∀ U, ZClosed U → ZIrreducible U → NormalIn U (leviGroup K) → AllUnipotent U → U = ⊥

theorem levi_red (h : LeviRadicalFree K) : GeomReductive (leviGroup K) :=
  ⟨levi_closed K,levi_irreducible K,h⟩

theorem levi_split (h : LeviRadicalFree K) (d : ℕ) :
    SplitFiniteTranslations K.frame.G K.frame.J d := by
  let _ := K.frame.groupDelta
  let B' : MatrixFrame F m := {
    G := K.frame.G
    J := K.frame.J
    sub := K.frame.sub
    closed := K.frame.closed
    normal := K.frame.normal
    Delta := K.frame.Delta
    groupDelta := K.frame.groupDelta
    finiteDelta := K.frame.finiteDelta
    proj := K.frame.proj
    kernel := K.frame.kernel
    action := 1
    locallyConstant := by
      rw [MonoidHom.ker_one]
      exact isOpen_univ }
  exact (torus_single_trace (B := B') (leviTorus K) (levi_red K h)).pair.split d

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

def DualLeviRadicalGoal : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
 (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S)
 (U : Subgroup (ResearchSupport.Defs.Ramanujan.C3.GLPoints m ℂ)),
 ResearchSupport.Defs.Ramanujan.C3.ZClosed U → ResearchSupport.Defs.Ramanujan.C3.ZIrreducible U →
 ResearchSupport.Defs.Ramanujan.C3.NormalIn U (K.frame.J.comap (ResearchSupport.Defs.Ramanujan.C3.asGL m).toMonoidHom) →
 ResearchSupport.Defs.Ramanujan.C3.AllUnipotent U → U = ⊥)

theorem separation_from_radical (h : DualLeviRadicalGoal) (C : PinnedAction D)
    (p : PlaceLift v) : LeviSeparation C p := by
  intro R L
  have hr : LeviRadicalFree L := h F n m r v G B D C p R L
  exact ⟨levi_domain L,levi_split L hr _⟩

end
end ResearchSupport.Defs.Ramanujan.C3
