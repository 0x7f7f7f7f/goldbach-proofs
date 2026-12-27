import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup076GenerateRepeat
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zGeometryModule

/-! A module of scalar functions contains an algebra-valued function if it contains every basis coordinate. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}
variable [Algebra L[X] (I → L)] {W : Submodule L[X] (I → L)}

def InSpan (W : Submodule L[X] (I → L)) (f : I → S) : Prop :=
  ∀ ℓ : S →ₗ[L] L, (fun i => ℓ (f i)) ∈ W

lemma span_const (hp : algebraMap L[X] (I → L)=profile u)
    {v : I → L} (hv : v ∈ W) (a : L) : (fun i => v i*a) ∈ W := by
  have he : C a • v=(fun i => v i*a) := by
    rw [Algebra.smul_def,hp]
    funext i
    change eval (u i) (C a)*v i=v i*a
    rw [eval_C,mul_comm]
  exact he ▸ W.smul_mem (C a) hv

lemma span_coords (hp : algebraMap L[X] (I → L)=profile u)
    (B : Module.Basis J L S) (h : ∀ j, (fun i => B.coord j (f i)) ∈ W) : InSpan W f := by
  intro ℓ
  have he : (fun i => ℓ (f i))=∑ j, (fun i => B.coord j (f i)*ℓ (B j)) := by
    funext i
    rw [Finset.sum_apply,evaluate_coords]
  rw [he]
  exact W.sum_mem fun j _ => span_const hp (h j) _

lemma InSpan.transform (h : InSpan W f) (a : S) : InSpan W (fun i => a*f i) :=
  fun ℓ => h (ℓ.comp (LinearMap.mulLeft L a))

lemma InSpan.add (hf : InSpan W f) (hg : InSpan W g) : InSpan W (fun i => f i+g i) := by
  intro ℓ
  simp only [dswRoot_map_add]
  exact W.add_mem (hf ℓ) (hg ℓ)

lemma InSpan.parameter (hp : algebraMap L[X] (I → L)=profile u) (hf : InSpan W f) :
    InSpan W (fun i => algebraMap L S (u i)*f i) := by
  intro ℓ
  have he : (X:L[X]) • (fun i => ℓ (f i)) = (fun i => ℓ (algebraMap L S (u i)*f i)) := by
    rw [Algebra.smul_def,hp]
    funext i
    change eval (u i) X*ℓ (f i)=ℓ (algebraMap L S (u i)*f i)
    rw [eval_X,← Algebra.smul_def,map_smul,smul_eq_mul]
  exact he ▸ W.smul_mem X (hf ℓ)

end Geometry
end DSWBlock.Cover

end

end zGeometryModule

section zGeometryColumn

/-! Simultaneous integrality of all the coordinates in a pair stabilized by Frobenius. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}
variable [Algebra L[X] (I → L)] {W : Submodule L[X] (I → L)}

lemma column_integral (hp : algebraMap L[X] (I → L)=profile u)
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K))
    (h : ∀ W : Submodule L[X] (I → L), InSpan W f → InSpan W g →
      InSpan W (fun i => σ (f i)) ∧ InSpan W (fun i => σ (g i))) :
    (∀ j, IsIntegral L[X] (fun i => B.coord j (f i))) ∧
    (∀ j, IsIntegral L[X] (fun i => B.coord j (g i))) := by
  let a := fun j i => B.coord j (f i)
  let b := fun j i => B.coord j (g i)
  let s := Set.range a ∪ Set.range b
  let Y := Submodule.span L[X] s
  have hf (j) : a j ∈ Y := Submodule.subset_span (Or.inl ⟨j,rfl⟩)
  have hg (j) : b j ∈ Y := Submodule.subset_span (Or.inr ⟨j,rfl⟩)
  obtain ⟨he,hd⟩ := h Y (span_coords hp B hf) (span_coords hp B hg)
  let : Algebra K (I → L) := (RingHom.pi (fun _ : I => κ)).toAlgebra
  have hw : ∀ x ∈ Y, x^Fintype.card K ∈ Y := by
    refine power_stable (FiniteField.frobeniusAlgHom K (I → L)).toRingHom (fun _ => rfl) ?_
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · simpa only [hb.coord,a,← Pi.pow_def] using he (B.coord j)
    simpa only [hb.coord,b,← Pi.pow_def] using hd (B.coord j)
  have hf' : Y.FG := Submodule.fg_span ((Set.finite_range a).union (Set.finite_range b))
  exact ⟨fun j => power_integral Y hf' Fintype.one_lt_card hw (hf j),
    fun j => power_integral Y hf' Fintype.one_lt_card hw (hg j)⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryColumn

section zGeometryLine

/-! Simultaneous specialization along the line of coefficients I plus tZ. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}
variable [Algebra L[X] (I → L)] {W : Submodule L[X] (I → L)}

def linearFrame (Z : Arr S) (t : L) := 1 + scalar (algebraMap L S t)*Z

lemma column_line (hp : algebraMap L[X] (I → L)=profile u)
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K)) {Z : Arr S}
    (h₁ : ∀ i, σ (f i)=f i+algebraMap L S (u i)*(Z.a*f i+Z.b*g i))
    (h₂ : ∀ i, σ (g i)=g i+algebraMap L S (u i)*(Z.c*f i+Z.d*g i)) :
    (∀ j, IsIntegral L[X] (fun i => B.coord j (f i))) ∧
    (∀ j, IsIntegral L[X] (fun i => B.coord j (g i))) := by
  apply column_integral hp κ hb
  intro W hf hg
  simp only [h₁,h₂]
  exact ⟨hf.add (InSpan.parameter hp ((hf.transform _).add (hg.transform _))),
    hg.add (InSpan.parameter hp ((hf.transform _).add (hg.transform _)))⟩

omit [Algebra L[X] (I → L)] in
lemma specialize_line [IsAlgClosed L] (hu : (Set.range u).Infinite)
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K)) {Z : Arr S} {g : I → Arr S}
    (hh : ∀ i, (g i).map σ=linearFrame Z (u i)*g i) (t : L) :
    ∃ (P : Place I L) (A : Arr S), P.holds u t ∧ Entries P g A := by
  let := (profile u).toAlgebra
  have hp : algebraMap L[X] (I → L)=profile u := rfl
  obtain ⟨P,ht,hs⟩ := specialize hu hp t
  simp only [linearFrame,add_mul,one_mul,mul_assoc] at hh
  obtain ⟨ha,hc⟩ := column_line hp κ hb (Z:=Z) (f:=fun i => (g i).a) (g:=fun i => (g i).c)
    (fun i => by simpa [Arr.map,scalar] using congrArg Arr.a (hh i))
    (fun i => by simpa [Arr.map,scalar] using congrArg Arr.c (hh i))
  obtain ⟨hb',hd⟩ := column_line hp κ hb (Z:=Z) (f:=fun i => (g i).b) (g:=fun i => (g i).d)
    (fun i => by simpa [Arr.map,scalar] using congrArg Arr.b (hh i))
    (fun i => by simpa [Arr.map,scalar] using congrArg Arr.d (hh i))
  obtain ⟨a,ga⟩ := across_exists B (f:=fun i => (g i).a) (fun j => hs _ (ha j))
  obtain ⟨b,gb⟩ := across_exists B (f:=fun i => (g i).b) (fun j => hs _ (hb' j))
  obtain ⟨c,gc⟩ := across_exists B (f:=fun i => (g i).c) (fun j => hs _ (hc j))
  obtain ⟨d,gd⟩ := across_exists B (f:=fun i => (g i).d) (fun j => hs _ (hd j))
  exact ⟨P,⟨a,b,c,d⟩,ht,ga,gb,gc,gd⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryLine

section zGeometryValue

/-! The matrix equation, determinant and evaluation at zero survive specialization. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

variable {U : I → Arr S} {A Z : Arr S}

lemma Entries.linear {t : L} (Z : Arr S) (ht : P.holds u t) (B : Module.Basis J L S) :
    Entries P (fun i => linearFrame Z (u i)) (linearFrame Z t) := by
  have he : Entries P (fun i => scalar (algebraMap L S (u i)))
      (scalar (algebraMap L S t)) := ⟨.scalar ht,.const _ _,.const _ _,.scalar ht⟩
  exact (Entries.const P 1).add (he.mul B (Entries.const P Z))

lemma Entries.solution {t : L} {q : ℕ} (h : Entries P U A) (ht : P.holds u t)
    (hb : FixedBasis B σ q) (hs : ∀ i, (U i).map σ=linearFrame Z (u i)*U i) :
    A.map σ=linearFrame Z t*A := by
  have he := h.frob hb
  simp only [hs] at he
  exact he.unique B ((Entries.linear Z ht B).mul B h)

lemma Entries.special (B : Module.Basis J L S) (h : Entries P U A)
    (hd : ∀ i, (U i).det=1) : A.det=1 := by
  have he := h.det B
  simp only [hd] at he
  exact he.unique B (Across.const _ _)

def evalu (p : S →+* L) (hp : ∀ t : L, p (algebraMap L S t)=t) : S →ₗ[L] L where
  toFun := p
  map_add' := dswRoot_map_add p
  map_smul' := by intro t x;rw [Algebra.smul_def,dswRoot_map_mul,hp];rfl

lemma Entries.base (p : S →+* L) (hp : ∀ t : L, p (algebraMap L S t)=t)
    (h : Entries P U A) (hb : ∀ i, (U i).map p=1) : A.map p=1 := by
  let ℓ := evalu p hp
  have ha : ∀ i, ℓ (U i).a=1 := fun i => congrArg Arr.a (hb i)
  have hn : ∀ i, ℓ (U i).b=0 := fun i => congrArg Arr.b (hb i)
  have hc : ∀ i, ℓ (U i).c=0 := fun i => congrArg Arr.c (hb i)
  have hd : ∀ i, ℓ (U i).d=1 := fun i => congrArg Arr.d (hb i)
  apply Arr.ext
  · exact P.unique (h.a ℓ) (by simp only [ha];exact P.const _)
  · exact P.unique (h.b ℓ) (by simp only [hn];exact P.const _)
  · exact P.unique (h.c ℓ) (by simp only [hc];exact P.const _)
  exact P.unique (h.d ℓ) (by simp only [hd];exact P.const _)

end Geometry
end DSWBlock.Cover

end

end zGeometryValue

section zGeometryCurve

/-! Specialize a family of normalized frames and keep its coefficient equation. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

structure Sol (p : S →+* L) (σ : S →+* S) (M : Arr S) (g : SL S) : Prop where
  zero : send p g=1
  equation : (mat g).map σ=M*mat g

variable {p : S →+* L} {A : Arr S} {a b : SL S}

omit [Algebra L S] in
lemma Sol.right (ha : Sol p σ A a) (hb : send p b=1) (hf : send σ b=b) :
    Sol p σ A (a*b) := by
  constructor
  · rw [send_mul,ha.zero,hb,one_mul]
  rw [mat_mul,Arr.map_mul,ha.equation,← mat_send,hf,mul_assoc]

omit [Algebra L S] in
lemma Sol.ratio (ha : Sol p σ A a) (hb : Sol p σ A b) :
    send p (a⁻¹*b)=1 ∧ send σ (a⁻¹*b)=a⁻¹*b := by
  have he : send σ b=send σ a*(a⁻¹*b) := by
    apply mat_ext
    rw [mat_send,mat_mul,mat_send,ha.equation,hb.equation,mul_assoc,← mat_mul,
      mul_inv_cancel_left]
  exact ⟨by rw [send_mul,send_inv,ha.zero,hb.zero,inv_mul_cancel],
    by rw [send_mul,send_inv,he,inv_mul_cancel_left]⟩

lemma specialize_solution [IsAlgClosed L] (hu : (Set.range u).Infinite)
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K))
    (hp : ∀ t : L, p (algebraMap L S t)=t) {Z : Arr S} {h : I → SL S}
    (he : ∀ i, Sol p σ (linearFrame Z (u i)) (h i)) (t : L) :
    ∃ (P : Place I L) (g : SL S), P.holds u t ∧ Entries P (fun i => mat (h i)) (mat g) ∧
      Sol p σ (linearFrame Z t) g := by
  obtain ⟨P,A,ht,ha⟩ := specialize_line hu κ hb (g:=fun i => mat (h i))
    (Z:=Z) (fun i => (he i).equation) t
  refine ⟨P,⟨A,ha.special B (fun i => mat_det _)⟩,ht,ha,mat_ext ?_,
    ha.solution ht hb (fun i => (he i).equation)⟩
  exact ha.base p hp (fun i => congrArg mat (he i).zero)

end Geometry
end DSWBlock.Cover

end

end zGeometryCurve

section zGeometryTable

/-! A finite deck group allows simultaneous specialization of a complete table of colors. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

variable {p : S →+* L} {Z : Arr S}

def Deck (p : S →+* L) (σ : S →+* S) := {g : SL S | send p g=1 ∧ send σ g=g}

def Preserves (p : S →+* L) (σ : S →+* S) (Z : Arr S) (f : L → SL S → Bool) : Prop :=
  ∀ (I : Type) (P : Place I L) (u : I → L) (h : I → SL S) (t : L) (g : SL S) (b : Bool),
    (∀ i, Sol p σ (linearFrame Z (u i)) (h i)) → Sol p σ (linearFrame Z t) g →
    P.holds u t → Entries P (fun i => mat (h i)) (mat g) →
    (∀ i, f (u i) (h i)=b) → f t g=b

lemma evaluate_table [IsAlgClosed L] (hu : (Set.range u).Infinite)
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K))
    (hp : ∀ t : L, p (algebraMap L S t)=t) {h : I → SL S}
    (he : ∀ i, Sol p σ (linearFrame Z (u i)) (h i)) {f : L → SL S → Bool}
    (hf : Preserves p σ Z f) (c : Deck p σ → Bool)
    (hc : ∀ (i : I) (b : Deck p σ), f (u i) (h i*b.val)=c b) (t : L) :
    ∃ g, Sol p σ (linearFrame Z t) g ∧ ∀ b : Deck p σ, f t (g*b.val)=c b := by
  obtain ⟨P,g,ht,ha,hg⟩ := specialize_solution hu κ hb hp he t
  refine ⟨g,hg,fun b => hf I P u (fun i => h i*b.val) _ _ _
    (fun i => (he i).right b.property.1 b.property.2) (hg.right b.property.1 b.property.2)
    ht ?_ (fun i => hc i b)⟩
  simp only [mat_mul]
  exact ha.mul B (Entries.const _ _)

end Geometry
end DSWBlock.Cover

end

end zGeometryTable

section zGeometryConstant

/-! A locally constant color on a finite frame cover of a line is fixed by its value on the whole fiber at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

variable {p : S →+* L} {Z : Arr S}

omit [Algebra L S] in
lemma deck_finite [Fintype R] {π : R →+* S} (hf : FixedBy π σ)
    (hi : Function.Injective π) (p : S →+* L) : (Deck p σ).Finite :=
  (Set.finite_range (send π)).subset fun g hg => (hf.sl hi g).mp hg.2

theorem line_constant [IsAlgClosed L] [Infinite L]
    (κ : K →+* L) (hb : FixedBasis B σ (Fintype.card K))
    (hp : ∀ t : L, p (algebraMap L S t)=t) (hd : (Deck p σ).Finite)
    (hl : ∀ t : L, ∃ g, Sol p σ (linearFrame Z t) g) {f : L → SL S → Bool}
    (hf : Preserves p σ Z f) {b : Bool}
    (h₀ : ∀ g, Sol p σ (linearFrame Z (0:L)) g → f 0 g=b)
    (t : L) {g : SL S} (hg : Sol p σ (linearFrame Z t) g) : f t g=b := by
  let := hd.fintype
  choose h hh using hl
  let table : L → Deck p σ → Bool := fun x y => f x (h x*y.val)
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber table
  let I := ↥(table ⁻¹' {c})
  let u : I → L := Subtype.val
  have hu : (Set.range u).Infinite := Set.infinite_range_of_injective Subtype.val_injective
  have hv := evaluate_table hu κ hb hp (h:=fun i => h (u i))
    (fun i => hh _) hf c (fun i y => congrFun (show table (u i)=c from i.property) y)
  obtain ⟨g₀,he₀,hv₀⟩ := hv 0
  obtain ⟨g₁,he₁,hv₁⟩ := hv t
  let y : Deck p σ := ⟨g₁⁻¹*g,he₁.ratio hg⟩
  have hm : g₁*y.val=g := mul_inv_cancel_left _ _
  exact (congrArg (f t) hm.symm).trans ((hv₁ y).trans ((hv₀ y).symm.trans
    (h₀ _ (he₀.right y.property.1 y.property.2))))

end Geometry
end DSWBlock.Cover

end

end zGeometryConstant

section zGeometryModel

/-! The normalized Lang equations over an arbitrary extension field. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}

def Pure (N : Arr L) := tr N=0 ∧ N.det=0

def nilLine (N : Arr L) (t : L) := scalar t*N

lemma Pure.scale (hn : Pure N) (t : L) : Pure (nilLine N t) := by
  rw [nilLine,Pure,tr_scalar,det_mul,hn.1,hn.2,mul_zero,mul_zero]
  trivial

@[simp] lemma nil_zero (N : Arr L) : nilLine N 0=0 := by simp [nilLine]
@[simp] lemma nil_one (N : Arr L) : nilLine N 1=N := by simp [nilLine]

def slope (P : L[X]) (N : Arr L) :=
    (N.map C * scalar X).map (res P)

lemma along (P : L[X]) (N : Arr L) (t : L) :
    (straight (nilLine N t)).map (res P)=linearFrame (slope P N) t := by
  rw [straight,nilLine,Arr.map_mul,map_scalar,mul_assoc,map_sum,Arr.map_one,
    Arr.map_mul,map_scalar,linearFrame,slope]
  rfl

def On (κ : K →+* L) (hx : X ∣ V) (N : Arr L) (g : SL (AdjoinRoot (V.map κ))) :=
  Pure N ∧ Sol (atZero (zero_map κ hx)) (residuePower κ V)
    ((straight N).map (res (V.map κ))) g

def RegularTest (κ : K →+* L) (hx : X ∣ V)
    (f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool) : Prop :=
  ∀ (I : Type) (P : Place I L) (M : I → Arr L) (h : I → SL (AdjoinRoot (V.map κ)))
    (N : Arr L) (g : SL (AdjoinRoot (V.map κ))) (b : Bool),
    (∀ i, On κ hx (M i) (h i)) → On κ hx N g → Entries P M N →
    Entries P (fun i => mat (h i)) (mat g) → (∀ i, f (M i) (h i)=b) → f N g=b

lemma zero_on (hx : X ∣ V) :
    On κ hx 0 g ↔ send (atZero (zero_map κ hx)) g=1 ∧ send (residuePower κ V) g=g := by
  have he : (straight (0:Arr L)).map (res (V.map κ))=1 := by
    rw [← nil_zero 0,along]
    simp [linearFrame]
  rw [On,he]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h.zero,mat_ext (by rw [mat_send,h.equation,one_mul])⟩
  rintro ⟨ha,hb⟩
  exact ⟨by simp [Pure,tr,det],ha,by rw [← mat_send,hb,one_mul]⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryModel

section zGeometryRuling

/-! Reduction of a regular test to its values above the origin. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

lemma nil_entries {P : Place I L} (N : Arr L) {u : I → L} {t : L}
    (ht : P.holds u t) : Entries P (fun i => nilLine N (u i)) (nilLine N t) := by
  have ha (a : L) : Across P (fun i => u i*a) (t*a) := Across.smul ht (.const P a)
  constructor <;> simp only [nilLine,scalar,mul_a,mul_b,mul_c,mul_d,zero_mul,
    zero_add,add_zero] <;> exact ha _

lemma RegularTest.preserves (hf : RegularTest κ hx f) (hn : Pure N) :
    Preserves (atZero (zero_map κ hx)) (residuePower κ V) (slope (V.map κ) N)
      (fun t => f (nilLine N t)) := by
  intro I P u h t g b he hg ht ha hv
  refine hf I P (fun i => nilLine N (u i)) h (nilLine N t) g b ?_
    ⟨hn.scale _,by rw [along];exact hg⟩ (nil_entries N ht) ha hv
  exact fun i => ⟨hn.scale _,by rw [along];exact he i⟩

def Full (κ : K →+* L) (hx : X ∣ V) := ∀ N : Arr L, Pure N → ∃ g, On κ hx N g

lemma RegularTest.origin [Fintype (AdjoinRoot V)] [IsAlgClosed L] [Infinite L]
    (hf : RegularTest κ hx f) (hm : V.Monic) (h : Full κ hx)
    {b : Bool} (h₀ : ∀ g, On κ hx 0 g → f 0 g=b) (hg : On κ hx N g) : f N g=b := by
  have ht := (finite_fixed κ (powerHom_apply κ)).quotient hm (residuePower_honors κ V)
  have hh (t : L) : ∃ x, Sol (atZero (zero_map κ hx)) (residuePower κ V)
      (linearFrame (slope (V.map κ) N) t) x := by
    obtain ⟨x,_,hx⟩ := h _ (hg.1.scale t)
    rw [along] at hx
    exact ⟨x,hx⟩
  have he := line_constant κ (basis_action κ hm) (p:=atZero (zero_map κ hx))
    (zero_section _) (deck_finite ht (extend_inj κ V) _) hh (hf.preserves hg.1)
    (b:=b) ?_ 1 (g:=g) ?_
  · rwa [nil_one] at he
  · intro g' hg'
    rw [nil_zero]
    rw [← along,nil_zero] at hg'
    exact h₀ _ ⟨by simp [Pure,tr,det],hg'⟩
  rw [← along,nil_one]
  exact hg.2

end Geometry
end DSWBlock.Cover

end

end zGeometryRuling

section zGeometryRays

/-! Unipotent paths in the normalized group. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}

lemma Pure.determinant (hn : Pure N) : (straight N).det=1 := by
  have he : (straight N).det=1+C (tr N)*X+C N.det*X^2 := by
    simp [Arr.det,straight,tr,scalar,Arr.map]
    ring
  simp [he,hn.1,hn.2]

lemma Pure.sq (hn : Pure N) : N*N=0 := by
  have hc : Curve N 0 := ⟨hn.1,by rw [hn.2,neg_zero]⟩
  exact hc.sq

lemma Pure.at_zero {W : L[X]} (hn : Pure N) (h : X ∣ W) :
    send (atZero h) (motion W N)=1 := by
  apply mat_ext
  rw [motion,mat_send,mat_value _ hn.determinant,mat_one]
  have ht : atZero h (AdjoinRoot.root W)=0 := (atZero_res h X).trans eval_X
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,straight,scalar,ht]

lemma motion_value (W : L[X]) (hn : Pure N) (t : L) :
    mat (motion W (nilLine N t))=linearFrame (slope W N) t := by
  rw [motion,mat_value _ (hn.scale _).determinant,along]

lemma Pure.slope_sq (hn : Pure N) (W : L[X]) : slope W N * slope W N=0 := by
  have hv : N.map C*N.map (C:L →+* L[X])=0 := by
    rw [← Arr.map_mul,hn.sq]
    apply Arr.ext <;> simp [Arr.map]
  rw [slope,← Arr.map_mul,← mul_assoc,mul_assoc _ (scalar _),scalar_comm,
    ← mul_assoc,hv,zero_mul,zero_mul]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]

lemma motion_add (W : L[X]) (hn : Pure N) (t u : L) :
    motion W (nilLine N (t+u))=motion W (nilLine N t)*motion W (nilLine N u) := by
  apply mat_ext
  rw [mat_mul,motion_value _ hn,motion_value _ hn,motion_value _ hn,linearFrame,
    linearFrame,linearFrame,mul_add,mul_one,add_mul,one_mul,Generate.scalar_pair,
    hn.slope_sq,mul_zero,add_zero,dswRoot_map_add,add_assoc]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,add_mul]

end Geometry
end DSWBlock.Cover

end

end zGeometryRays

section zGeometryMotion

/-! The path parameter b has image b to the q minus b on the nilpotent base. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}

lemma pure_lift {D : Arr K} (hd : D ∈ cone K) (κ : K →+* L) : Pure (D.map κ) := by
  obtain ⟨ha,hb⟩ := (mem_filter.mp hd).2
  exact ⟨by simpa [tr,Arr.map] using congrArg κ ha,
    by rw [det_map,hb,dswRoot_map_zero]⟩

lemma motion_over {D : Arr K} (hd : D ∈ cone K) (κ : K →+* L) (V : K[X]) :
    send (extend κ V) (motion V D)=motion (V.map κ) (D.map κ) := by
  apply mat_ext
  rw [motion,motion,mat_send,mat_value _ (straight_det hd),
    mat_value _ (pure_lift hd κ).determinant]
  apply Arr.ext <;> simp only [Arr.map] <;> rw [extend_apply] <;>
    simp [straight,Arr.map,scalar]

lemma direction_fixed {D : Arr K} (κ : K →+* L) (V : K[X]) :
    (slope (V.map κ) (D.map κ)).map (residuePower κ V)=slope (V.map κ) (D.map κ) := by
  let σ := residuePower κ V
  have ha (f : L[X]) : σ (res (V.map κ) f)=res (V.map κ) (f.map (powerHom κ)) :=
    (residuePower_honors κ V f).symm
  have hv (x : K) : powerHom κ (κ x)=κ x := (finite_fixed κ (powerHom_apply κ)).value _
  unfold slope
  apply Arr.ext <;> simp only [Arr.map] <;> rw [ha] <;> simp [scalar,hv]

end Geometry
end DSWBlock.Cover

end

end zGeometryMotion

section zGeometryPath

/-! An explicit path between two frames in the fiber at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}

variable {D : Arr K}

lemma ray_power (hd : D ∈ cone K) (κ : K →+* L) (V : K[X]) (t : L) :
    send (residuePower κ V) (motion (V.map κ) (nilLine (D.map κ) t)) =
      motion (V.map κ) (nilLine (D.map κ) (t^Fintype.card K)) := by
  apply mat_ext
  rw [mat_send,motion_value _ (pure_lift hd κ),motion_value _ (pure_lift hd κ),
    linearFrame,linearFrame,map_sum,Arr.map_one,Arr.map_mul,map_scalar,direction_fixed,
    show residuePower κ V (algebraMap L _ t)=algebraMap L _ (t^Fintype.card K) from
      power_constant κ V t]

lemma path_on (hd : D ∈ cone K) (hz : On κ hx 0 g) (t : L) :
    On κ hx (nilLine (D.map κ) (t^Fintype.card K-t))
      (motion (V.map κ) (nilLine (D.map κ) t)*g) := by
  have hn := pure_lift hd κ
  obtain ⟨ha,hb⟩ := (zero_on hx).mp hz
  refine ⟨hn.scale _,by rw [send_mul,(hn.scale _).at_zero _,ha,one_mul],?_⟩
  rw [← mat_send,send_mul,ray_power hd,hb,← mat_value _ (hn.scale _).determinant,
    ← mat_mul,← mul_assoc]
  change mat _=mat (motion _ _ * motion _ _ * g)
  rw [← motion_add _ hn,sub_add_cancel]

lemma motion_zero (W : L[X]) (hn : Pure N) : motion W (nilLine N 0)=1 := by
  apply mat_ext
  rw [motion_value _ hn,mat_one]
  simp [linearFrame]

end Geometry
end DSWBlock.Cover

end

end zGeometryPath

section zGeometryPathColor

/-! Every regular color has equal values at the two endpoints of each rational unipotent path. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

lemma line_place [IsAlgClosed L] {u : I → L} (hu : (Set.range u).Infinite)
    (t : L) : ∃ P : Place I L, P.holds u t := by
  let := (profile u).toAlgebra
  obtain ⟨P,h,_⟩ := specialize hu rfl t
  exact ⟨P,h⟩

lemma RegularTest.step [IsAlgClosed L] [Infinite L] (hf : RegularTest κ hx f)
    (hm : V.Monic) {D : Arr K} (hd : D ∈ cone K) (hz : On κ hx 0 g) :
    f 0 (send (extend κ V) (motion V D)*g)=f 0 g := by
  let ν (t : L) := nilLine (D.map κ) (t^Fintype.card K-t)
  let y (t : L) := motion (V.map κ) (nilLine (D.map κ) t)*g
  let color (t : L) := f (ν t) (y t)
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber color
  let J := ↥(color ⁻¹' {b})
  let u : J → L := Subtype.val
  have hu : (Set.range u).Infinite := Set.infinite_range_of_injective Subtype.val_injective
  have hh : ∀ t, f (ν t) (y t)=b := by
    intro t
    obtain ⟨P,hp⟩ := line_place hu t
    refine hf J P (fun i => ν (u i)) (fun i => y (u i)) _ _ _
      (fun i => path_on hd hz _) (path_on hd hz t)
      (nil_entries _ (P.sub (P.pow hp _) hp)) ?_ (fun i => i.property)
    simp only [y,mat_mul,motion_value _ (pure_lift hd κ)]
    let B := (AdjoinRoot.powerBasis (hm.map κ).ne_zero).basis
    exact (Entries.linear _ hp B).mul B (Entries.const _ _)
  have h := (hh 1).trans (hh 0).symm
  have hq : Fintype.card K≠0 := Fintype.card_ne_zero
  have hz₀ := motion_zero (V.map κ) (pure_lift hd κ)
  rw [nil_zero] at hz₀
  simpa only [ν,y,one_pow,zero_pow hq,sub_self,nil_zero,hz₀,
    one_mul,nil_one,← motion_over hd] using h

end Geometry
end DSWBlock.Cover

end

end zGeometryPathColor

section zGeometryPeriod

/-! The periods of a color form a subgroup of normalized ground frames. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

omit [Fintype K] in
lemma at_origin (κ : K →+* L) (hx : X ∣ V) (x : AdjoinRoot V) :
    atZero (zero_map κ hx) (extend κ V x)=κ (atZero hx x) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  change atZero _ (extend _ V (res V P))=κ (atZero hx (res V P))
  rw [extend_apply,atZero_res,atZero_res,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero,coeff_map]

omit [Fintype K] in
lemma zero_ground (κ : K →+* L) (hx : X ∣ V) (x : SL (AdjoinRoot V)) :
    send (atZero (zero_map κ hx)) (send (extend κ V) x)=send κ (send (atZero hx) x) := by
  apply mat_ext
  apply Arr.ext <;> exact at_origin κ hx _

lemma ground_on (κ : K →+* L) (hm : V.Monic) {x : SL (AdjoinRoot V)}
    (he : send (atZero hx) x=1) : On κ hx 0 (send (extend κ V) x) := by
  have ht := (finite_fixed κ (powerHom_apply κ)).quotient hm (residuePower_honors κ V)
  rw [zero_on hx,zero_ground κ hx,he,send_one]
  exact ⟨rfl,(ht.sl (extend_inj κ V) _).mpr ⟨x,rfl⟩⟩

def periods (p : R →+* K) (c : SL R → Bool) : Subgroup (SL R) where
  carrier := {g | send p g=1 ∧ ∀ h, send p h=1 → c (g*h)=c h}
  one_mem' := ⟨send_one _,by simp⟩
  mul_mem' hg hh := ⟨by rw [send_mul,hg.1,hh.1,one_mul],by
    intro x hx
    rw [mul_assoc,hg.2 _ (by rw [send_mul,hh.1,hx,one_mul]),hh.2 _ hx]⟩
  inv_mem' hg := ⟨by rw [send_inv,hg.1,inv_one],by
    intro x hx
    exact (hg.2 _ (by rw [send_mul,send_inv,hg.1,hx,inv_mul_cancel])).symm.trans
      (congrArg c (mul_inv_cancel_left _ _))⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryPeriod

section zGeometryConnected

/-! All regular colors on the Lang cover are constant provided there is a frame above every nilpotent. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

variable [IsAlgClosed L] [Infinite L]

lemma RegularTest.zero (hf : RegularTest κ hx f) (hm : V.Monic) (hs : V.Splits)
    (hk : 3<Fintype.card K) (hu : (2:K)≠0) (hg : On κ hx 0 g) : f 0 g=f 0 1 := by
  have ht := (finite_fixed κ (powerHom_apply κ)).quotient hm (residuePower_honors κ V)
  obtain ⟨ha,hb⟩ := (zero_on hx).mp hg
  obtain ⟨b,rfl⟩ := (ht.sl (extend_inj κ V) g).mp hb
  rw [zero_ground κ hx] at ha
  have he := send_inj κ.injective (ha.trans (send_one κ).symm)
  let c := fun x => f 0 (send (extend κ V) x)
  have hmem (D) (hd : D ∈ cone K) : motion V D ∈ periods (atZero hx) c := by
    refine ⟨straight_base hx hd,?_⟩
    intro x hx'
    unfold c
    rw [send_mul]
    exact hf.step hm hd (ground_on κ hm hx')
  have hc : b ∈ periods (atZero hx) c := Generate.based_generate hk hu hm hs hx hmem he
  simpa only [c,mul_one,send_one] using hc.2 1 (send_one _)

theorem RegularTest.constant [Fintype (AdjoinRoot V)] (hf : RegularTest κ hx f)
    (hm : V.Monic) (hs : V.Splits) (hk : 3<Fintype.card K) (hu : (2:K)≠0)
    (h : Full κ hx) (hg : On κ hx N g) : f N g=f 0 1 :=
  hf.origin hm h (fun _ => hf.zero hm hs hk hu) hg

end Geometry
end DSWBlock.Cover

end

end zGeometryConnected

section zGeometryNorm

/-! A multiple of the degree kills the norm obstruction for any finite level. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F]
  {ι : K →+* E} {j : E →+* L} {d n : ℕ} {D : Arr E}

lemma norm_power {ρ : R →+* R} (hp : ρ^d=1) (g : SL R) (n : ℕ) :
    frobProduct ρ (d*n) g=(frobProduct ρ d g)^n := by
  induction n with
  | zero => apply mat_ext;rw [mat_product,Nat.mul_zero,orbit,pow_zero,mat_one]
  | succ n ih =>
    have hh (x : SL R) : send (1:R →+* R) x=x := by
      apply mat_ext
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
    rw [Nat.mul_succ,product_shift,hp,hh,ih,pow_succ]

lemma norm_trivial [Fintype R] {ρ : R →+* R} (hp : ρ^d=1) (g : SL R) :
    frobProduct ρ (d*Fintype.card (SL R)) g=1 := by
  rw [norm_power hp,pow_card_eq_one]

lemma some_degree (ι : K →+* E) :
    ∃ d : ℕ, 0<d ∧ Fintype.card E=Fintype.card K^d := by
  let := ι.toAlgebra
  exact ⟨Module.finrank K E,Module.finrank_pos,Module.card_eq_pow_finrank⟩

lemma solve_norm [Fintype (AdjoinRoot (V.map ι))]
    (hm : V.Monic) (hx : X ∣ V) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) (hD : D ∈ cone E)
    (hn : frobProduct (residuePower ι V) d (motion (V.map ι) D)=1) :
    ∃ g, On ι hx D g := by
  let := quotient_artinian (hm.map ι)
  obtain ⟨x,hx'⟩ := hilbert_frame (power_constant ι V) Fintype.one_lt_card he hd
    (mat_det (motion (V.map ι) D)) ((mat_product ..).symm.trans ((congrArg mat hn).trans mat_one))
  have hv : Honors ((res (V.map ι)).comp C) (powerHom ι) (residuePower ι V) :=
    fun a => (power_constant ι V a).symm
  obtain ⟨y,hy⟩ := based_solution (atZero_honors hx ι) hv
    (zero_section _) (straight_base _ hD) (mat_ext hx')
  refine ⟨y,(mem_filter.mp hD).2,(mem_filter.mp (mem_filter.mp hy).1).2,?_⟩
  rw [← mat_send,(mem_filter.mp hy).2,mat_mul,mat_value _ (straight_det hD)]

end Geometry
end DSWBlock.Cover

end

end zGeometryNorm
