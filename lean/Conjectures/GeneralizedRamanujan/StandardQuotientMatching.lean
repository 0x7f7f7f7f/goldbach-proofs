import Conjectures.GeneralizedRamanujan.FullMatchCriterion

/- EDGE volume II, V1 line 46. Real twists and full matching for standard quotients. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


def MatrixMatch (r : p.weil → (Module.End ℂ V)ˣ) (N : Module.End ℂ V) : Prop :=
  ∃ u : B.G, u.val ∈ B.J ∧
    FrobeniusPart (conjMap u.val (r p.geometricFrob).val)
      (s.σ (p.toGlobal p.geometricFrob)).val.val ∧
    ∃ n : ℕ, 2 ≤ n ∧ N^n = 0 ∧ ∀ a : p.frame.degree.ker,
      (s.σ (p.toGlobal a.val)).val.val = conjMap u.val
        ((r a.val).val * truncated n N (tameValue t ι a))

theorem matrix_match_rebase {r r' : p.weil → (Module.End ℂ V)ˣ} {X Y : Module.End ℂ V}
    (g : B.G) (hg : g.val ∈ B.J) (hr : ∀ w, g.val * r w * g.val⁻¹ = r' w)
    (hn : conjMap g.val X = Y) (h : MatrixMatch s p t r' Y) : MatrixMatch s p t r X := by
  obtain ⟨u,hu,hf,n,h2,hy,ha⟩ := h
  have hw (w) : (r' w).val = conjMap g.val (r w).val :=
    congrArg Units.val (hr w).symm
  refine ⟨u*g,B.J.mul_mem hu hg,?_,n,h2,?_,?_⟩
  · rw [hw,Integration.conj_mul] at hf
    exact hf
  · apply conjugate_injective g.val
    rw [conjugate_power,hn,hy,map_zero]
  · intro a
    rw [ha,hw,← hn,← conjugate_truncated,← conjugate_product,Integration.conj_mul]
    rfl

theorem matrix_match_iff {r : p.weil → (Module.End ℂ V)ˣ} {X : Module.End ℂ V}
    (g : B.G) (hg : g.val ∈ B.J) (hr : ∀ w, g.val * r w * g.val⁻¹ = (Q.r w).val)
    (hn : conjMap g.val X = Q.N) : FullMatchAt s p t Q ↔ MatrixMatch s p t r X := by
  rw [full_iff_single]
  change MatrixMatch s p t (fun w => (Q.r w).val) Q.N ↔ _
  refine ⟨matrix_match_rebase s p t g hg hr hn,?_⟩
  apply matrix_match_rebase s p t g⁻¹ (B.J.inv_mem hg)
  · intro w
    change g.val⁻¹ * (Q.r w).val * (g.val⁻¹)⁻¹ = r w
    rw [← hr]
    group
  · rw [← hn]
    exact conjugate_cancel _ _


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))



def TwistedMatch (z : (Module.End ℂ V)ˣ) (r : p.weil → (Module.End ℂ V)ˣ)
    (N : Module.End ℂ V) : Prop :=
  ∃ u : B.G, u.val ∈ B.J ∧
    FrobeniusPart (conjMap u.val (z * r p.geometricFrob).val)
      (s.σ (p.toGlobal p.geometricFrob)).val.val ∧
    ∃ n : ℕ, 2 ≤ n ∧ N^n = 0 ∧ ∀ a : p.frame.degree.ker,
      (s.σ (p.toGlobal a.val)).val.val = conjMap u.val
        ((r a.val).val * truncated n N (tameValue t ι a))

theorem twist_match_iff (z : (Module.End ℂ V)ˣ) (r : p.weil → (Module.End ℂ V)ˣ)
    (N : Module.End ℂ V) (g : B.G) (hg : g.val ∈ B.J)
    (hr : ∀ w, g.val * (z ^ (p.frame.degree w).toAdd * r w) * g.val⁻¹ = (Q.r w).val)
    (hn : conjMap g.val N = Q.N) :
    FullMatchAt s p t Q ↔ TwistedMatch s p t z r N := by
  rw [matrix_match_iff s p t Q (r := fun w => z ^ (p.frame.degree w).toAdd * r w) g hg hr hn]
  have hf : (p.frame.degree p.geometricFrob).toAdd = 1 := p.frame.degree_frob
  have ha (a : p.frame.degree.ker) : (p.frame.degree a.val).toAdd = 0 :=
    congrArg Multiplicative.toAdd a.property
  unfold MatrixMatch TwistedMatch
  simp only [hf,ha,zpow_one,zpow_zero,one_mul]


end
end ResearchSupport.Defs.Ramanujan.C3
/-! II V1. Resolve the tempered inducing representation on a standard Levi
by unitary induction from a square integrable representation on a smaller Levi.
The two Levi groups live inside the same ambient local matrix group. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  (L : DualLeviAt C p S) (K : DualLeviAt C p R)

structure NestedLevi where
  samePlace : K.embedding.i = L.embedding.i
  smaller : R.L.geom ≤ S.L.geom
  lower : LeviDecomposition S.analytic.L
  parabolic : lower.P = R.analytic.P.comap S.analytic.L.subtype
  unipotent : lower.U = R.analytic.U.comap S.analytic.L.subtype
  levi : lower.L.map S.analytic.L.subtype = R.analytic.L
  inc : FrameInclusion K.frame L.frame

namespace NestedLevi
variable {K L} (N : NestedLevi L K)

def forget : N.lower.L →* R.analytic.L :=
  (S.analytic.L.subtype.comp N.lower.L.subtype).codRestrict _ (fun x => by
    exact (le_of_eq N.levi) ⟨x.val,x.property,rfl⟩)

theorem forget_bijective : Function.Bijective N.forget := by
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.analytic.L => z.val) he))
  · intro x
    have hx : x.val ∈ N.lower.L.map S.analytic.L.subtype := (le_of_eq N.levi.symm) x.property
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem push_weil (P : LocalWD p.frame K.frame) (w : p.weil) :
    (L.inc.push (N.inc.push P)).r w = (K.inc.push P).r w := rfl

theorem push_monodromy (P : LocalWD p.frame K.frame) :
    (L.inc.push (N.inc.push P)).N = (K.inc.push P).N := rfl




end NestedLevi
end
end ResearchSupport.Defs.Ramanujan.C3
/-! II V1. The square integrable datum in the inner Levi is selected by
the local word test there. The outer standard quotient has a tempered
inducing representation obtained from that square integrable datum. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}
  {V W X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (N : NestedLevi L K)
  (π : G.group.localPoints v →* Module.End ℂ V)
  (σ : S.analytic.L →* Module.End ℂ W)
  (τ : R.analytic.L →* Module.End ℂ X)
  (T : ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L)
  (P : LocalWD p.frame K.frame)

def TemperedDatum : Prop :=
  UnitaryConstituent N.lower σ (τ.comp N.forget) ∧ SquareCompletion K τ T P

def StandardDatum (o : NormalizedOrders F) (e : RealExponent S)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  TemperedDatum N σ τ T P ∧ StandardStep L π σ (N.inc.push P) o e Q

theorem temperedDatum_pure (h : TemperedDatum N σ τ T P) :
    TemperedUnitary τ ∧ PureZero (N.inc.push P) ∧ PureZero (K.inc.push P) := by
  obtain ⟨_,hs,hp,_⟩ := h
  exact ⟨squareToTempered hs,N.inc.preservesPureZero hp,K.inc.preservesPureZero hp⟩

theorem standardDatum_inertia {o : NormalizedOrders F} {e : RealExponent S}
    {Q : LocalWD p.frame (localDual B p)} (h : StandardDatum N π σ τ T P o e Q) :
    ∃ U : LocalWD p.frame (localDual B p), Matches U Q ∧
      U.N = (K.inc.push P).N ∧ ∀ w : p.frame.degree.ker,
        U.r w.val = (K.inc.push P).r w.val := by
  obtain ⟨_,_,Y,hy,hm⟩ := h
  refine ⟨L.inc.push Y,hm,hy.1,fun w => ?_⟩
  exact congrArg (Subgroup.inclusion L.inc.group) (IsRealParameterTwist.inertia L e hy w)

theorem standardDatum_formula {o : NormalizedOrders F} {e : RealExponent S}
    {Q : LocalWD p.frame (localDual B p)} (h : StandardDatum N π σ τ T P o e Q) :
    ∃ g : B.G, g.val ∈ B.J ∧
      (∀ w, g.val * (exponentElement e D p ^ (p.frame.degree w).toAdd * (P.r w).val) *
        g.val⁻¹ = (Q.r w).val) ∧ Integration.conjMap g.val P.N = Q.N := by
  obtain ⟨_,_,Y,hy,g,hg,hw,hn⟩ := h
  refine ⟨g,hg,fun w => ?_,?_⟩
  · have he := congrArg (fun u : B.G => u.val) (hw w)
    change g.val * (Y.r w).val * g.val⁻¹ = (Q.r w).val at he
    rw [hy.2 w] at he
    exact he
  · change Integration.conjMap g.val Y.N = Q.N at hn
    rw [hy.1] at hn
    exact hn




end
end ResearchSupport.Defs.Ramanujan.C3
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
  (P : LocalWD p.frame L.frame) (o : NormalizedOrders F) (e : RealExponent S)
  (Q : LocalWD p.frame (localDual B p)) {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)

theorem standard_match (h : StandardStep L π σ P o e Q) :
    FullMatchAt s p t Q ↔
    TwistedMatch s p t (exponentElement e D p) (fun w => (P.r w).val) P.N := by
  obtain ⟨_,Y,hy,g,hg,hr,hn⟩ := h
  refine twist_match_iff s p t Q _ _ _ g hg ?_ ?_
  · intro w
    have he := congrArg (fun u : B.G => u.val) (hr w)
    change g.val * (Y.r w).val * g.val⁻¹ = (Q.r w).val at he
    rw [hy.2 w] at he
    exact he
  · change Integration.conjMap g.val Y.N = Q.N at hn
    rw [hy.1] at hn
    exact hn


end
end ResearchSupport.Defs.Ramanujan.C3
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
  (P : LocalWD p.frame L.frame) (o : NormalizedOrders F) (e : RealExponent S)
  (Q : LocalWD p.frame (localDual B p)) {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)

theorem standard_step_unique {Q' : LocalWD p.frame (localDual B p)}
    (h : StandardStep L π σ P o e Q) (h' : StandardStep L π σ P o e Q') :
    Matches Q Q' := by
  obtain ⟨_,Y,hy,g,hg,hr,hn⟩ := h
  obtain ⟨_,Z,hz,b,hb,hr',hn'⟩ := h'
  have hw (w : p.weil) : (L.inc.push Y).r w = (L.inc.push Z).r w := by
    apply Subtype.ext
    change (Y.r w).val = (Z.r w).val
    rw [hy.2,hz.2]
  have hN : (L.inc.push Y).N = (L.inc.push Z).N := hy.1.trans hz.1.symm
  refine ⟨b*g⁻¹,B.J.mul_mem hb (B.J.inv_mem hg),?_,?_⟩
  · intro w
    rw [← hr,← hr',hw]
    group
  · rw [← hn,← hn']
    change Integration.conjMap (b.val*g.val⁻¹) _ = _
    rw [← Integration.conj_mul,conjugate_cancel,hN]

theorem standard_step_iff {Q' : LocalWD p.frame (localDual B p)}
    (h : StandardStep L π σ P o e Q) (h' : StandardStep L π σ P o e Q') :
    FullMatchAt s p t Q ↔ FullMatchAt s p t Q' :=
  (standard_match L π σ P o e Q s t h).trans (standard_match L π σ P o e Q' s t h').symm



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

abbrev LeviCenterFamily :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L

variable {C p} (Z : LeviCenterFamily C p) (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* Module.End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def CenterInductionGraph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* Module.End ℂ W) (τ : R.analytic.L →* Module.End ℂ X)
    (P : LocalWD p.frame K.frame),
    StandardDatum N π σ τ (Z R K) P o e Q

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)

theorem CenterInductionGraph.match_formula (h : CenterInductionGraph Z o π Q) :
    ∃ (S R : StandardLevi (G.group.localPoints v) r)
      (K : DualLeviAt C p R) (e : RealExponent S) (P : LocalWD p.frame K.frame),
      e.dominant ∧ PureZero P ∧
      (FullMatchAt s p t Q ↔ TwistedMatch s p t (exponentElement e D p)
        (fun w => (P.r w).val) P.N) := by
  obtain ⟨S,R,L,K,N,e,W,X,a,b,c,d,σ,τ,P,h⟩ := h
  obtain ⟨_,hp,_⟩ := h.1.2
  exact ⟨S,R,K,e,P,h.2.1.1,hp,standard_match L π σ (N.inc.push P) o e Q s t h.2⟩


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.StandardQuotientMatching :
  (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r) (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (L : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S) (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : G.group.localPoints v →* Module.End ℂ V) (σ : S.analytic.L →* Module.End ℂ W) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame L.frame) (o : ResearchSupport.Defs.Ramanujan.C3.NormalizedOrders F) (e : ResearchSupport.Defs.Ramanujan.C3.RealExponent S) (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ), ResearchSupport.Defs.Ramanujan.C3.StandardStep L π σ P o e Q → (∀ R : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p), ResearchSupport.Defs.Ramanujan.C3.StandardStep L π σ P o e R → ResearchSupport.Defs.Ramanujan.C3.Matches Q R) ∧ (ResearchSupport.Defs.Ramanujan.C3.FullMatchAt s p t Q ↔ ∃ u : B.G, u.val ∈ B.J ∧ ResearchSupport.Defs.Ramanujan.C3.FrobeniusPart (ResearchSupport.Defs.Ramanujan.Integration.conjMap u.val (ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p * (P.r p.geometricFrob).val).val) (s.σ (p.toGlobal p.geometricFrob)).val.val ∧ ∃ d : ℕ, 2 ≤ d ∧ P.N^d = 0 ∧ ∀ a : p.frame.degree.ker, (s.σ (p.toGlobal a.val)).val.val = ResearchSupport.Defs.Ramanujan.Integration.conjMap u.val ((P.r a.val).val.val * ResearchSupport.Defs.Ramanujan.Integration.truncated d P.N (ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a)))) := by
  classical
  intro F _ n m r v G B D C p S L V W _ _ _ _ π σ P o e Q ℓ _ ι s t h
  exact ⟨fun _ h' => standard_step_unique L π σ P o e Q h h',
    standard_match L π σ P o e Q s t h⟩
