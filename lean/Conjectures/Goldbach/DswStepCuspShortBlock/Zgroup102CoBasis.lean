import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup100DirIsolate
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup101FcEnergy
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoBasis

/-! The power coordinates of the residual algebra, uniform under extension of scalars. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}

abbrev Carrier (F : Type) [CommRing F] (Q : F[X]) (r : ℕ) :=
  Module.Basis (Fin r) F (AdjoinRoot Q)

def frame (hm : Q.Monic) (hr : Q.natDegree=r) : Carrier F Q r :=
  (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hr)

lemma frame_at (hm : Q.Monic) (hr : Q.natDegree=r) (i : Fin r) :
    frame hm hr i = AdjoinRoot.root Q ^ (i:ℕ) := by
  subst r
  rw [frame,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def realize (B : Carrier F Q r) (a : Fin r → F) := B.equivFun.symm a

lemma realize_sum (B : Carrier F Q r) (a : Fin r → F) :
    realize B a = ∑ i, AdjoinRoot.of Q (a i) * B i := by
  rw [realize,B.equivFun_symm_apply]
  exact sum_congr rfl fun _ _ => Algebra.smul_def ..

lemma realize_map {P : R[X]} (κ : F →+* R) (h : Q.map κ=P)
    (hm : Q.Monic) (hr : Q.natDegree=r) (hm' : P.Monic) (hr' : P.natDegree=r)
    (a : Fin r → F) :
    AdjoinRoot.map κ Q P (dvd_of_eq h.symm) (realize (frame hm hr) a) =
      realize (frame hm' hr') (κ ∘ a) := by
  rw [realize_sum,dswRoot_map_sum,realize_sum]
  apply sum_congr rfl
  intro i _
  rw [dswRoot_map_mul,frame_at,frame_at,dswRoot_map_pow,AdjoinRoot.map_root,AdjoinRoot.map_of]
  rfl

end Coords
end DSWBlock.Cover

end

end zCoBasis

section zCoEntries

/-! Uniform coordinates on all entries of a matrix tuple. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}

inductive Cell where
  | nw | ne | sw | se
  deriving DecidableEq
open Cell
instance : Fintype Cell := ⟨{nw,ne,sw,se},by intro i;cases i <;>simp⟩

abbrev Slot (l r : ℕ) := Fin l × Cell × Fin r

def entry (A : Arr R) : Cell → R
  | nw => A.a
  | ne => A.b
  | sw => A.c
  | se => A.d

lemma entry_ext {A B : Arr R} (h : ∀ c, entry A c=entry B c) : A=B :=
  Arr.ext (h nw) (h ne) (h sw) (h se)

lemma entry_map (π : R →+* S) (A : Arr R) (c : Cell) :
    entry (A.map π) c = π (entry A c) := by cases c <;> rfl

def pack (x : Cell → R) : Arr R := ⟨x nw,x ne,x sw,x se⟩
lemma entry_pack (x : Cell → R) (c : Cell) : entry (pack x) c=x c := by cases c <;> rfl

def tuple (B : Carrier F Q r) (l : ℕ) : (Slot l r → F) ≃ (Fin l → Arr (AdjoinRoot Q)) where
  toFun x i := pack fun c => realize B (fun j => x (i,c,j))
  invFun A v := B.equivFun (entry (A v.1) v.2.1) v.2.2
  left_inv x := by
    funext ⟨i,c,j⟩
    simp only [entry_pack,realize,LinearEquiv.apply_symm_apply]
  right_inv A := by
    funext i
    apply entry_ext
    intro c
    rw [entry_pack]
    exact B.equivFun.symm_apply_apply (entry (A i) c)

lemma tuple_at (B : Carrier F Q r) (x : Slot l r → F) (i : Fin l) (c : Cell) :
    entry (tuple B l x i) c=realize B (fun j => x (i,c,j)) := entry_pack .. 

lemma tuple_map {P : R[X]} (κ : F →+* R) (h : Q.map κ=P)
    (hm : Q.Monic) (hr : Q.natDegree=r) (hm' : P.Monic) (hr' : P.natDegree=r)
    (x : Slot l r → F) (i : Fin l) :
    (tuple (frame hm hr) l x i).map (AdjoinRoot.map κ Q P (dvd_of_eq h.symm)) =
      tuple (frame hm' hr') l (κ ∘ x) i := by
  apply entry_ext
  intro c
  rw [entry_map,tuple_at,tuple_at,realize_map κ h hm hr hm' hr']
  rfl

end Coords
end DSWBlock.Cover

end

end zCoEntries

section zCoParts

/-! The first and second coefficients of each shear action. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}

inductive Part where
  | rise | rise₂ | fall | fall₂
  deriving DecidableEq
open Part

def piece (T : R) (A : Arr R) : Part → Arr R
  | rise => ⟨A.c,A.d-A.a,0,-A.c⟩
  | rise₂ => ⟨0,-A.c,0,0⟩
  | fall => ⟨-T*A.b,0,T*(A.a-A.d),T*A.b⟩
  | fall₂ => ⟨0,0,-T^2*A.b,0⟩

lemma piece_map (π : R →+* S) (T : R) (A : Arr R) (j : Part) :
    (piece T A j).map π = piece (π T) (A.map π) j := by
  cases j <;>(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [piece,Arr.map]

lemma high_action (T x : R) (A : Arr R) :
    conjugateBy (high x) A =
    A + (scalar x * piece T A rise + scalar (x^2) * piece T A rise₂) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;>simp [conjugateBy,adj,piece,scalar] <;>ring

lemma low_action (T x : R) (A : Arr R) :
    conjugateBy (low (x*T)) A =
    A + (scalar x * piece T A fall + scalar (x^2) * piece T A fall₂) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;>simp [conjugateBy,adj,piece,scalar] <;>ring

end Coords
end DSWBlock.Cover

end

end zCoParts

section zCoLinearity

/-! The shear coefficients are linear in the matrix tuple. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)

lemma entry_add (x y : Arr R) (c : Cell) : entry (x+y) c=entry x c+entry y c := by
  cases c <;>rfl

lemma entry_scale (z : R) (x : Arr R) (c : Cell) :
    entry (scalar z*x) c=z*entry x c := by
  cases c <;>simp [entry,scalar]

lemma tuple_add (x y : Slot l r → F) (i : Fin l) :
    tuple B l (x+y) i=tuple B l x i+tuple B l y i := by
  apply entry_ext
  intro c
  rw [entry_add,tuple_at,tuple_at,tuple_at]
  exact map_add B.equivFun.symm (fun j => x (i,c,j)) (fun j => y (i,c,j))

lemma tuple_smul (z : F) (x : Slot l r → F) (i : Fin l) :
    tuple B l (z • x) i=scalar (AdjoinRoot.of Q z)*tuple B l x i := by
  apply entry_ext
  intro c
  rw [entry_scale,tuple_at,tuple_at,←AdjoinRoot.algebraMap_eq,←Algebra.smul_def]
  exact map_smul B.equivFun.symm z (fun j => x (i,c,j))

lemma piece_add (T : R) (A B : Arr R) (j : Part) :
    piece T (A+B) j=piece T A j+piece T B j := by
  cases j <;> (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [piece] <;> ring

lemma piece_scale (T z : R) (A : Arr R) (j : Part) :
    piece T (scalar z*A) j=scalar z*piece T A j := by
  cases j <;> (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [piece,scalar] <;> ring

def partMap (p : Part) (i : Slot l r) : (Slot l r → F) →ₗ[F] F where
  toFun x := B.equivFun (entry (piece (AdjoinRoot.root Q) (tuple B l x i.1) p) i.2.1) i.2.2
  map_add' x y := by rw [tuple_add,piece_add,entry_add,map_add,Pi.add_apply]
  map_smul' z x := by
    rw [tuple_smul,piece_scale,entry_scale,←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,
      map_smul,Pi.smul_apply];rfl

end Coords
end DSWBlock.Cover

end

end zCoLinearity

section zCoCoefficients

/-! The four matrices of shear coefficients commute with scalar extension. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)

def atom (F : Type) [CommRing F] (j i : Slot l r) : F := if i=j then 1 else 0

def coef (l : ℕ) (p : Part) (i j : Slot l r) := partMap B p i (atom F j)

lemma expand (p : Part) (i : Slot l r) (x : Slot l r → F) :
    partMap B p i x=∑ j, coef B l p i j*x j := by
  have hx : x=∑ j, x j • atom F j := by
    funext k
    simp [Finset.sum_apply,atom]
  conv => lhs;rw [hx,dswRoot_map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

lemma equiv_map {P : R[X]} (κ : F →+* R) (h : Q.map κ=P)
    (hm : Q.Monic) (hr : Q.natDegree=r) (hm' : P.Monic) (hr' : P.natDegree=r)
    (x : AdjoinRoot Q) (i : Fin r) :
    κ ((frame hm hr).equivFun x i) =
      (frame hm' hr').equivFun (AdjoinRoot.map κ Q P (dvd_of_eq h.symm) x) i := by
  have he := realize_map κ h hm hr hm' hr' ((frame hm hr).equivFun x)
  rw [realize,LinearEquiv.symm_apply_apply,realize] at he
  rw [he,LinearEquiv.apply_symm_apply];rfl

lemma coef_map {P : R[X]} (κ : F →+* R) (h : Q.map κ=P)
    (hm : Q.Monic) (hr : Q.natDegree=r) (hm' : P.Monic) (hr' : P.natDegree=r)
    (p : Part) (i j : Slot l r) :
    κ (coef (frame hm hr) l p i j) = coef (frame hm' hr') l p i j := by
  have he : κ ∘ atom F j=atom R j := by funext k; simp [atom]
  simp only [coef,partMap,LinearMap.coe_mk,AddHom.coe_mk]
  rw [equiv_map κ h hm hr hm' hr',←entry_map, piece_map,AdjoinRoot.map_root,
    tuple_map κ h hm hr hm' hr',he]

end Coords
end DSWBlock.Cover

end

end zCoCoefficients

section zCoOrder

/-! Opposite triangular orders for the upper and lower contributions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)

def rank : Cell → ℕ
  | ne => 2
  | sw => 0
  | _ => 1

def rising : Part → Bool
  | rise | rise₂ => true
  | fall | fall₂ => false

def before (p : Part) (a b : Cell) : Prop :=
  if rising p then rank b < rank a else rank a < rank b

lemma atom_empty (i : Fin l) (j : Slot l r) (c : Cell) (h : c ≠ j.2.1) :
    entry (tuple B l (atom F j) i) c=0 := by
  rw [tuple_at,realize]
  have he : (fun k => atom F j (i,c,k))=0 := by
    funext k
    exact ite_eq_right (fun e => h (congrArg (fun v : Slot l r => v.2.1) e))
  rw [he,map_zero]

lemma before_zero (T : R) (A : Arr R) (p : Part) (c : Cell)
    (h : ∀ b, before p c b → entry A b=0) : entry (piece T A p) c=0 := by
  cases p <;> cases c <;>
    have ha := h nw <;> have hb := h ne <;> have hc := h sw <;> have hd := h se <;>
    simp [before,rank,rising,entry] at ha hb hc hd <;>
    simp_all [entry,piece]

lemma coef_before (p : Part) (i j : Slot l r) (h : coef B l p i j≠0) :
    before p i.2.1 j.2.1 := by
  by_contra hn
  have he : entry (piece (AdjoinRoot.root Q) (tuple B l (atom F j) i.1) p) i.2.1=0 :=
    before_zero _ _ _ _ (fun c hc => atom_empty B _ _ c (fun h => hn (h ▸ hc)))
  apply h
  simp only [coef,partMap,LinearMap.coe_mk,AddHom.coe_mk,he,map_zero,Pi.zero_apply]

end Coords
end DSWBlock.Cover

end

end zCoOrder

section zCoAction

/-! Two one-parameter groups on tuple coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]

abbrev Coeff (G R : Type) := Part → G → G → R

def change (κ : R →+* S) (L : Coeff G R) : Coeff G S :=
  fun p i j => κ (L p i j)

def sendVec (L : Coeff G R) (p : Part) (x : G → R) (i : G) :=
  ∑ j, L p i j * x j

def lin (b : Bool) := if b then rise else fall
def quad (b : Bool) := if b then rise₂ else fall₂

def action (L : Coeff G R) (b : Bool) (z : R) (x : G → R) (i : G) :=
  x i+(z*sendVec L (lin b) x i+z^2*sendVec L (quad b) x i)

lemma action_zero (L : Coeff G R) (b : Bool) (x : G → R) :
    action L b 0 x=x := by funext i;simp [action]

lemma action_map (κ : R →+* S) (L : Coeff G R) (b : Bool) (z : R) (x : G → R) :
    κ ∘ action L b z x = action (change κ L) b (κ z) (κ ∘ x) := by
  funext i
  simp only [Function.comp_apply,action,sendVec,change,dswRoot_map_add,dswRoot_map_sum,
    dswRoot_map_mul,dswRoot_map_pow]

lemma tuple_piece (p : Part) (x : Slot l r → F) (i : Fin l) :
    tuple B l (sendVec (coef B l) p x) i =
      piece (AdjoinRoot.root Q) (tuple B l x i) p := by
  apply entry_ext
  intro c
  rw [tuple_at]
  have he : (fun j => sendVec (coef B l) p x (i,c,j)) =
      B.equivFun (entry (piece (AdjoinRoot.root Q) (tuple B l x i) p) c) := by
    funext j
    exact (expand B p (i,c,j) x).symm
  rw [he,realize,LinearEquiv.symm_apply_apply]

def transvection (T : R) (b : Bool) (x : R) := if b then high x else low (x*T)

lemma transvection_add (T : R) (b : Bool) (x y : R) :
    transvection T b (x+y)=transvection T b x*transvection T b y := by
  cases b <;>simp [transvection,add_mul]

end Coords
end DSWBlock.Cover

end

end zCoAction

section zCoLaw

/-! The shear law holds over arbitrary coefficient extensions, including polynomial rings. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]

lemma tuple_action (b : Bool) (z : F) (x : Slot l r → F) (i : Fin l) :
    tuple B l (action (coef B l) b z x) i =
      conjugateBy (transvection (AdjoinRoot.root Q) b (AdjoinRoot.of Q z)) (tuple B l x i) := by
  have he : action (coef B l) b z x =
      x + (z • sendVec (coef B l) (lin b) x + z^2 • sendVec (coef B l) (quad b) x) := rfl
  rw [he,tuple_add,tuple_add,tuple_smul,tuple_smul,tuple_piece,tuple_piece,dswRoot_map_pow]
  cases b
  · exact (low_action ..).symm
  exact (high_action ..).symm

def Law (L : Coeff G R) := ∀ b y z x, action L b y (action L b z x)=action L b (y+z) x

lemma action_law (l : ℕ) : Law (coef B l) := by
  intro b y z x
  apply (tuple B l).injective
  funext i
  rw [tuple_action,tuple_action,tuple_action,dswRoot_map_add,transvection_add,conj_mul]

def model (hm : V.Monic) (l : ℕ) := coef (frame hm rfl) l

lemma model_map (hm : V.Monic) (l : ℕ) (κ : K →+* F) (h : V.map κ=Q)
    (hQ : Q.Monic) (hr : Q.natDegree=V.natDegree) :
    change κ (model hm l) = coef (frame hQ hr) l := by
  funext p i j
  exact coef_map κ h hm rfl hQ hr p i j

lemma model_law [Nontrivial F] (hm : V.Monic) (l : ℕ) (κ : K →+* F) :
    Law (change κ (model hm l)) := by
  rw [model_map hm l κ rfl (hm.map κ) (hm.natDegree_map κ)]
  exact action_law _ _

lemma change_comp (κ : K →+* F) (τ : F →+* R) (L : Coeff G K) :
    change τ (change κ L)=change (τ.comp κ) L := rfl

end Coords
end DSWBlock.Cover

end

end zCoLaw

section zCoTerms

/-! Nine terms for the Fourier phase in coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence Generate
namespace Coords
variable {K F R S : Type} [Field K] [CommRing F] [CommRing R] [CommRing S]
  {V : K[X]} {Q : F[X]} {r l : ℕ}
open DSWBlock.Cover.Coords.Cell DSWBlock.Cover.Coords.Part
variable (B : Carrier F Q r)
variable {G : Type} [Fintype G]
variable {E : Type} [Field E] [Fintype K] [Fintype E] (κ : K →+* E)
open DSWBlock.Phase.Count
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment TgfqtLongProof.EvalSum.Action

inductive Off where
  | upLong | upShort | square | mid | last | lo | low₂
  deriving DecidableEq

open Off

instance : Fintype Off := ⟨{upLong,upShort,square,mid,last,lo,low₂}, by intro a;cases a <;> simp⟩

def part : Off → Part
  | upLong | upShort => rise
  | square | mid | last => rise₂
  | lo => fall
  | low₂ => fall₂

def height (q : ℕ) : Off → ℕ
  | upLong => q
  | square => 2*q
  | mid => q+1
  | last | low₂ => 2
  | _ => 1

def scaleOff (R : Type) [CommRing R] : Off → R
  | upShort | lo | low₂ => -1
  | mid => -2
  | _ => 1

abbrev Label (G : Type) := (Bool × G) ⊕ (Off × G × G)

def coeff (L : Coeff G R) : Label G → R
  | .inl (b,_) => if b then 1 else -1
  | .inr (a,i,j) => scaleOff R a * L (part a) i j

def powers (q : ℕ) : Label G → Index (Var G)
  | .inl (b,i) => coord (dst i)+(if b then q else 1) • coord (src i)
  | .inr (a,i,j) => coord (dst i)+((if rising (part a) then q else 1) • coord (src j) +
      height q a • coord (base (!(rising (part a)))))

lemma coeff_map (τ : R →+* S) (L : Coeff G R) (a : Label G) :
    τ (coeff L a)=coeff (change τ L) a := by
  rcases a with ⟨b,i⟩|⟨a,i,j⟩
  · cases b <;> simp [coeff]
  cases a <;> simp [coeff,change,scaleOff,map_ofNat]

end Coords
end DSWBlock.Cover

end

end zCoTerms
