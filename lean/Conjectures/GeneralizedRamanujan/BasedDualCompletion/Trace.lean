import Conjectures.GeneralizedRamanujan.BasedDualCompletion.Foundation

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

def traceNull (d : Square m →ₗ[ℂ] Module.End ℂ V) (B : MatrixFrame F m) :
    Submodule ℂ (Square m) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk ({X | X ∈ lieSpace (neutral B) ∧
    ∀ Y ∈ lieSpace (neutral B), LinearMap.trace ℂ V (d X * d Y) = 0}) (by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨add_mem ha hb,fun Y hy => by rw [map_add,add_mul,map_add,ea Y hy,eb Y hy,add_zero]⟩)) (⟨Submodule.zero_mem _,by simp⟩)) (by
    rintro c a ⟨ha,ea⟩
    exact ⟨Submodule.smul_mem _ c ha,fun Y hy => by rw [map_smul,smul_mul_assoc,map_smul,ea Y hy,smul_zero]⟩)

theorem SingleDiff.kernel_stable (hd : SingleDiff ρ d) :
    StableDirections B (lieSpace (neutral B) ⊓ LinearMap.ker d) := by
  rintro g hg Z ⟨hz,he⟩
  exact ⟨lie_conjugate _ _ hg Z hz,LinearMap.mem_ker.mpr
    ((hd.covariant hz ⟨g,hg⟩).trans (by rw [LinearMap.mem_ker.mp he,map_zero]))⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDifferentialSpan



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

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductiveSplitting


