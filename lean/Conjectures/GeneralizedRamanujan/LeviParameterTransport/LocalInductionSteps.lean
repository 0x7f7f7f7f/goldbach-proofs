import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F] {n m r : ℕ}
abbrev MatrixFrame (F : Type) [Field F] (m : ℕ) :=
  DualFrame (absoluteGaloisGroup F) (Fin m → ℂ)
abbrev asGL (m : ℕ) : GLPoints m ℂ ≃* (Module.End ℂ (Fin m → ℂ))ˣ :=
  Matrix.GeneralLinearGroup.toLin
abbrev neutral (B : MatrixFrame F m) : Subgroup (GLPoints m ℂ) :=
  B.J.comap (asGL m).toMonoidHom

structure BasedDual (G : QuasiSplitModel F n) (B : MatrixFrame F m) (r : ℕ) where
  red : GeomReductive (neutral B)
  borel : Subgroup (GLPoints m ℂ)
  definedBorel : IsBorelOf borel (neutral B)
  source : TorusChart r G.group.geom
  target : TorusChart r (neutral B)
  based : source.t.range ≤ G.borel.geom
  dualBased : target.t.range ≤ borel
  reversed : ∀ a b,
    (SimpleWeight source G.borel.geom a ∧ CorootOf source a b) ↔
    (SimpleWeight target borel b ∧ CorootOf target b a)
  hasCoroot : ∀ a, SimpleWeight source G.borel.geom a → ∃ b, CorootOf source a b
  hasDualCoroot : ∀ b, SimpleWeight target borel b → ∃ a, CorootOf target b a

variable {G : QuasiSplitModel F n} {B : MatrixFrame F m}
theorem BasedDual.simple_dual (D : BasedDual G B r) (a : Weight r)
    (ha : SimpleWeight D.source G.borel.geom a) :
    ∃ b, SimpleWeight D.target D.borel b ∧ CorootOf D.target b a := by
  obtain ⟨b,hb⟩ := D.hasCoroot a ha
  exact ⟨b,(D.reversed a b).mp ⟨ha,hb⟩⟩
end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F] {n m r : ℕ}
variable {G : QuasiSplitModel F n} {B : MatrixFrame F m}
abbrev LatticeAction (r : ℕ) := Weight r ≃ₗ[ℤ] Weight r
abbrev dualConj (g : B.G) (x : GLPoints m ℂ) :=
  (asGL m).symm g.val * x * ((asGL m).symm g.val)⁻¹
structure PinnedAction (D : BasedDual G B r) where
  onto : Function.Surjective B.action
  lift : absoluteGaloisGroup F →* B.G
  section_proj : ∀ g, B.proj (lift g) = B.action g
  factors : ∀ g h, B.action g = B.action h → lift g = lift h
  chars : absoluteGaloisGroup F →* LatticeAction r
  equivariant : ∀ g a z,
    Matrix.GeneralLinearGroup.map g.toRingEquiv.toRingHom (D.source.t (coEval a z)) =
      D.source.t (coEval (chars g a) (Units.map g.toRingEquiv.toMonoidHom z))
  transport : ∀ g t, ∃ s, dualConj (B := B) (lift g) (D.target.t t) = D.target.t s ∧
    ∀ a, wtEval (chars g a) s = wtEval a t
  pin : Weight r → ℂ → GLPoints m ℂ
  pinned : ∀ b, SimpleWeight D.target D.borel b → RootMap D.target D.borel b (pin b)
  preserve : ∀ g b, SimpleWeight D.target D.borel b →
    SimpleWeight D.target D.borel (chars g b) ∧
    ∀ z, dualConj (B := B) (lift g) (pin b z) = pin (chars g b) z

variable {D : BasedDual G B r}
theorem PinnedAction.decompose (P : PinnedAction D) (x : B.G) :
    ∃ g, (x * (P.lift g)⁻¹).val ∈ B.J := by
  let := B.groupDelta
  obtain ⟨g,hg⟩ := P.onto (B.proj x)
  exact ⟨g,(B.kernel _).mp (by rw [map_mul,map_inv,P.section_proj,hg,mul_inv_cancel])⟩
end
end ResearchSupport.Defs.Ramanujan.C3




namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (D : BasedDual G B r)

structure DualDegreeData (η : G.group.adelic →* ℂˣ) where
  orders : NormalizedOrders F
  d : ℕ
  c : Fin d → RationalCharacter G.group
  a : Fin d → Weight r
  z : Fin d → ℂˣ
  unitary : ∀ i, ‖(z i : ℂ)‖ = 1
  finite : ∀ i g, (Function.support (orderAt orders (c i) g)).Finite
  rational : (G.group.diagonal k).range ≤ η.ker
  smooth : IsOpen (η.ker : Set G.group.adelic)
  realizes : ∀ g, η g = ∏ i, z i ^ characterDegree k orders (c i) g
  restricts : ∀ i t, (c i).χ (AlgebraicClosure F)
    ⟨D.source.t t,D.source.inside ⟨t,rfl⟩⟩ = wtEval (a i) t

variable {k D} {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)

include d in
theorem DualDegreeData.character : UnitaryDegreeCharacter k η :=
  ⟨d.rational,d.smooth,d.orders,d.d,d.c,d.z,d.unitary,d.finite,d.realizes⟩

def DualDegreeData.element : (Module.End ℂ (Fin m → ℂ))ˣ :=
  asGL m (D.target.t (∏ i, coEval (d.a i) (d.z i)))

theorem DualDegreeData.neutral_mem : d.element ∈ B.J :=
  D.target.inside ⟨_,rfl⟩

variable {v : Place F} (p : PlaceLift v)

def DualDegreeData.weilValue (w : p.weil) : (Module.End ℂ (Fin m → ℂ))ˣ :=
  d.element ^ ((placeDegree k v : ℤ) * (p.frame.degree w).toAdd)

theorem DualDegreeData.onInertia (w : p.frame.degree.ker) :
    d.weilValue p w.val = 1 := by
  have hw : p.frame.degree w.val = 1 := w.property
  simp [DualDegreeData.weilValue,hw]

def IsDegreeTwist (P Q : LocalWD p.frame (localDual B p)) : Prop :=
  Q.N = P.N ∧ ∀ w, (Q.r w).val = d.weilValue p w * (P.r w).val

end
end ResearchSupport.Defs.Ramanujan.C3


/-! II V1. Push a Weil–Deligne parameter through a Levi inclusion in a
common faithful matrix realization. The root datum identifying a geometric
Levi is a separate condition on the two frames. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  {D : WeilFrame W} {L B : DualFrame W V}

structure FrameInclusion (L B : DualFrame W V) : Prop where
  group : L.G ≤ B.G
  connected : L.J ≤ B.J
  overBase : ∀ (w : W) (x : L.G), L.proj x = L.action w →
    B.proj (Subgroup.inclusion group x) = B.action w

namespace FrameInclusion
variable (h : FrameInclusion L B)
def push (P : LocalWD D L) : LocalWD D B where
  r := (Subgroup.inclusion h.group).comp P.r
  overAction w := h.overBase w _ (P.overAction w)
  inertiaFinite := by
    let j := Subgroup.inclusion h.group
    let S := inertiaImage P.r D.degree.ker
    let : Finite S := P.inertiaFinite
    have e : inertiaImage (j.comp P.r) D.degree.ker = S.map j := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨_,⟨a,rfl⟩,rfl⟩
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        exact ⟨a,rfl⟩
    rw [e]
    exact Finite.of_surjective (fun a : S => (⟨j a.val,a.val,a.property,rfl⟩ : S.map j))
      (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  inertiaSmooth := by
    have e : (((Subgroup.inclusion h.group).comp P.r).comp D.degree.ker.subtype).ker =
        (P.r.comp D.degree.ker.subtype).ker := by
      ext a
      change Subgroup.inclusion h.group (P.r a.val) = 1 ↔ P.r a.val = 1
      rw [← (Subgroup.inclusion h.group).map_one, (Subgroup.inclusion_injective h.group).eq_iff]
    rw [e]
    exact P.inertiaSmooth
  frobeniusSemisimple := P.frobeniusSemisimple
  N := P.N
  tangent p hp := P.tangent p (fun u hu => hp u (h.connected hu))
  nilpotent := P.nilpotent
  covariance := P.covariance

theorem preservesMatches {P Q : LocalWD D L} (hm : Matches P Q) :
    Matches (h.push P) (h.push Q) := by
  obtain ⟨g,hg,hw,hn⟩ := hm
  refine ⟨Subgroup.inclusion h.group g,h.connected hg,fun w => ?_,hn⟩
  exact congrArg (Subgroup.inclusion h.group) (hw w)

theorem preservesPureZero {P : LocalWD D L} (hp : PureZero P) : PureZero (h.push P) := by
  obtain ⟨φ,⟨⟨hr,n,hn,he,ht⟩,hs,ha⟩,hb⟩ := hp
  exact ⟨(Subgroup.inclusion h.group).comp φ,
    ⟨⟨fun a => congrArg (Subgroup.inclusion h.group) (hr a),n,hn,he,ht⟩,
      fun s => h.connected (hs s),ha⟩,hb⟩
end FrameInclusion
end
end ResearchSupport.Defs.Ramanujan.C3





namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

/-- Identify the prolongation used in the Weil group with the one used
to read absolute roots over the completed field. -/
structure CompletionEmbedding where
  i : AlgebraicClosure F →+* AlgebraicClosure (LocalField v)
  extendsBase : ∀ a : F, i (algebraMap F (AlgebraicClosure F) a) =
    algebraMap (LocalField v) _ (embedLocal v a)
  A : ValuationSubring (AlgebraicClosure (LocalField v))
  localRing : A.comap (algebraMap (LocalField v) _) = LocalIntegers v
  globalRing : A.comap i = p.A

def ScalarExtensionAt (H : GroupModel F n) (R : GroupModel (LocalField v) n) : Prop :=
  R.equations = MvPolynomial.map (embedLocal v) '' H.equations

variable (S : StandardLevi (G.group.localPoints v) r)

def AlignedLevi (D : BasedDual G B r) (j : CompletionEmbedding p) : Prop :=
  ScalarExtensionAt G.group S.G.group ∧ ScalarExtensionAt G.borel S.G.borel ∧
  ∀ t, Matrix.GeneralLinearGroup.map j.i (D.source.t t) =
    S.torus.t (fun a => Units.map j.i.toMonoidHom (t a))

def DualLeviGenerators (D : BasedDual G B r) : Set (GLPoints m ℂ) :=
  {g | g ∈ D.target.t.range ∨
    ∃ (a b : Weight r) (u : ℂ → GLPoints m ℂ) (z : ℂ),
      SimpleWeight S.torus S.G.borel.geom a ∧ Positive S.torus S.L.geom a ∧
      CorootOf S.torus a b ∧
      (RootMap D.target (neutral B) b u ∨ RootMap D.target (neutral B) (-b) u) ∧ u z = g}

structure DualLeviAt (C : PinnedAction D) (p : PlaceLift v)
    (S : StandardLevi (G.group.localPoints v) r) where
  embedding : CompletionEmbedding p
  aligned : AlignedLevi p S D embedding
  frame : DualFrame p.weil (Fin m → ℂ)
  inc : FrameInclusion frame (localDual B p)
  generated : frame.J = (Subgroup.closure (DualLeviGenerators S D)).map (asGL m).toMonoidHom
  extended : ∀ x, x ∈ frame.G ↔
    ∃ (w : p.weil) (l : frame.J), x = l.val * (C.lift (p.toGlobal w)).val

theorem generated_in_dual (D : BasedDual G B r) :
    Subgroup.closure (DualLeviGenerators S D) ≤ neutral B := by
  rw [Subgroup.closure_le]
  rintro g (hg|⟨a,b,u,z,_,_,_,hu,rfl⟩)
  · exact D.target.inside hg
  · rcases hu with hu|hu <;> exact hu.2.2.2.1 z

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r} (L : DualLeviAt C p S)
  (E : RealExponent S)

def normPower (q : ℕ) (h : 1 < q) (x : ℝ) : ℂˣ :=
  Units.mk0 (((q : ℝ) ^ (-x) : ℝ) : ℂ) (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt h
    exact_mod_cast (Real.rpow_pos_of_pos hq (-x)).ne')

def exponentElement (D : BasedDual G B r) (p : PlaceLift v) :=
  asGL m (D.target.t (∏ i, coEval (E.weight i)
    (normPower p.frame.q p.frame.q_gt (E.power i))))

theorem exponent_mem : exponentElement E D p ∈ L.frame.J := by
  rw [L.generated]
  exact ⟨_, Subgroup.subset_closure (show _ ∈ DualLeviGenerators S D from
    Or.inl ⟨_,rfl⟩),rfl⟩

def IsRealParameterTwist (P Q : LocalWD p.frame L.frame) : Prop :=
  Q.N = P.N ∧ ∀ w, (Q.r w).val =
    exponentElement E D p ^ (p.frame.degree w).toAdd * (P.r w).val

theorem IsRealParameterTwist.inertia {P Q : LocalWD p.frame L.frame}
    (h : IsRealParameterTwist L E P Q) (w : p.frame.degree.ker) :
    Q.r w.val = P.r w.val := by
  have hw : p.frame.degree w.val = 1 := w.property
  apply Subtype.ext
  rw [h.2, hw]
  simp

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {W U : Type} [Group W] [TopologicalSpace W] [AddCommGroup U] [Module ℂ U]
  {D : WeilFrame W} {B : DualFrame W U} {P Q P' Q' : LocalWD D B}

/-- One simultaneous conjugator before and after the same central twist. -/
theorem cancelCentralTwist (z : W → (Module.End ℂ U)ˣ)
    (hz : ∀ w g, g ∈ B.J → Commute g (z w))
    (hp : P'.N = P.N ∧ ∀ w, (P'.r w).val = z w * (P.r w).val)
    (hq : Q'.N = Q.N ∧ ∀ w, (Q'.r w).val = z w * (Q.r w).val) :
    Matches P' Q' ↔ Matches P Q := by
  unfold Matches
  rw [hp.1,hq.1]
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  apply and_congr_left
  intro _
  apply forall_congr'
  intro w
  rw [← Subtype.val_inj, ← Subtype.val_inj (a := g * P.r w * g⁻¹)]
  change g.val * (P'.r w).val * g.val⁻¹ = (Q'.r w).val ↔
    g.val * (P.r w).val * g.val⁻¹ = (Q.r w).val
  rw [hp.2,hq.2,← mul_assoc g.val,(hz w _ hg).eq,mul_assoc,mul_assoc,mul_right_inj,mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MeasureTheory
variable {A V : Type} [Group A] [TopologicalSpace A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem squareToTempered {π : A →* Module.End ℂ V}
    (h : SquareIntegrableModCenter π) : TemperedUnitary π := by
  let : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  obtain ⟨hu,μ,hμ,hc⟩ := h
  refine ⟨hu,μ,hμ,?_⟩
  intro x y _ _
  obtain ⟨c,desc,hl⟩ := hc x y
  have bound (z : A ⧸ Subgroup.center A) : ‖c z‖ ≤ ‖x‖ * ‖y‖ := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    have hg : ‖π g x‖ = ‖x‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hu.2.2.1,← norm_eq_sqrt_re_inner]
    rw [desc,Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_inner_le_norm (π g x) y).trans_eq (by rw [hg])
  refine ⟨c,desc,fun ε he => ?_⟩
  have hp : 0 < 2 + ε := by positivity
  apply (integrable_norm_rpow_iff hl.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  have hi := hl.integrable_norm_rpow (by norm_num) (by norm_num)
  apply (hi.mul_const ((‖x‖ * ‖y‖)^ε)).mono'
  · exact (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hl.aestronglyMeasurable.norm
  · filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) he.le]
    norm_num only [ENNReal.toReal_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (bound z) he.le)
      (Real.rpow_nonneg (norm_nonneg _) _)

end
end ResearchSupport.Defs.Ramanujan.C3



/-! The local Bernstein center and the finite-word spectral test of II,
Appendix A. An element of the center is natural on all smooth modules.
The test does not identify a general family with the geometric Fargues–Scholze map. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable (A : Type) [Group A] [TopologicalSpace A]

structure SmoothModule where
  V : Type
  [add : AddCommGroup V]
  [linear : Module ℂ V]
  π : A →* Module.End ℂ V
  smooth : ∀ x, IsOpen {a : A | π a x = x}

local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear

structure BernsteinOperator where
  op : ∀ M : SmoothModule A, Module.End ℂ M.V
  equivariant : ∀ (M : SmoothModule A) (a : A) (x : M.V), op M (M.π a x) = M.π a (op M x)
  naturality : ∀ (M N : SmoothModule A) (T : M.V →ₗ[ℂ] N.V),
    (∀ a x, T (M.π a x) = N.π a (T x)) → ∀ x, T (op M x) = op N (T x)

variable {A}
theorem bernstein_commute (a b : BernsteinOperator A) (M : SmoothModule A) :
    Commute (a.op M) (b.op M) := by
  apply LinearMap.ext
  intro x
  exact (a.naturality M M (b.op M) (b.equivariant M) x).symm

variable {W U : Type} [Group W] [TopologicalSpace W] [AddCommGroup U] [Module ℂ U]
  {D : WeilFrame W} {B : DualFrame W U}
  (T : ExcursionWord W B.G B.J → BernsteinOperator A) (M : SmoothModule A)

def LocalWordTest (P : LocalWD D B) : Prop :=
  ∀ i x, (T i).op M x = jointValue P.r i • x

theorem words_conjugate {P Q : LocalWD D B} (h : Matches P Q) :
    LocalWordTest T M P ↔ LocalWordTest T M Q := by
  obtain ⟨g,hg,he,_⟩ := h
  unfold LocalWordTest
  rw [jointValue_conj P.r Q.r g hg he]

theorem same_joint_values [Nontrivial M.V] {P Q : LocalWD D B}
    (hp : LocalWordTest T M P) (hq : LocalWordTest T M Q) :
    jointValue (J := B.J) P.r = jointValue Q.r := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M.V)
  funext i
  exact smul_left_injective ℂ hx ((hp i x).symm.trans (hq i x))

end
end ResearchSupport.Defs.Ramanujan.C3





/-! II V1. Local induction steps for a given Bernstein action. Identifying
that action with the geometric excursion operators remains separate. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r} (L : DualLeviAt C p S)
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (π : G.group.localPoints v →* Module.End ℂ V)
  (σ : S.analytic.L →* Module.End ℂ W)
  (T : ExcursionWord p.weil L.frame.G L.frame.J → BernsteinOperator S.analytic.L)
  (P : LocalWD p.frame L.frame)

def SquareCompletion : Prop :=
  ∃ h : SquareIntegrableModCenter σ, PureZero P ∧ LocalWordTest T
    { V := W, π := σ, smooth := h.1.2.1 } P

def UnitaryStep (Q : LocalWD p.frame (localDual B p)) : Prop :=
  UnitaryConstituent S.analytic π σ ∧ SquareCompletion L σ T P ∧ Matches (L.inc.push P) Q

theorem unitaryStep_pure {Q : LocalWD p.frame (localDual B p)}
    (h : UnitaryStep L π σ T P Q) :
    TemperedUnitary σ ∧ PureZero (L.inc.push P) ∧ Matches (L.inc.push P) Q := by
  obtain ⟨_,⟨hs,hp,_⟩,hm⟩ := h
  exact ⟨squareToTempered hs,L.inc.preservesPureZero hp,hm⟩

def StandardStep (o : NormalizedOrders F) (e : RealExponent S)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  LanglandsQuotientAt o e π σ ∧ ∃ R, IsRealParameterTwist L e P R ∧ Matches (L.inc.push R) Q

end
end ResearchSupport.Defs.Ramanujan.C3
