import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Registers
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Glass

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.Window.Wire -/
noncomputable section FromC02WindowWire

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame} {A B : F} {ι κ τ υ : Type}

namespace Wire

structure Endo (A : F) where
  val : (Frame.Gate _ A A)

lemma Endo.ext {x y : Endo A} (e : x.val = y.val) : x = y :=
  congrArg Endo.mk e

instance : Group (Endo A) where
  one := ⟨F.id A⟩
  mul x y := ⟨(Frame.seq _ y.val x.val)⟩
  inv x := ⟨(Frame.inv _ x.val)⟩
  mul_one x := Endo.ext (F.id_seq x.val)
  one_mul x := Endo.ext (F.seq_id x.val)
  mul_assoc x y z := Endo.ext (F.seq_seq z.val y.val x.val).symm
  inv_mul_cancel x := Endo.ext (F.seq_inv x.val)

abbrev Entry (A : F) := MonoidAlgebra ℚ (Endo A)

def bead (g : (Frame.Gate _ A A)) : Entry A := MonoidAlgebra.of _ _ ⟨g⟩

@[simp] lemma bead_id (A : F) : bead (F.id A) = 1 :=
  map_one (MonoidAlgebra.of ℚ (Endo A))

lemma bead_seq (g h : (Frame.Gate _ A A)) : bead ((Frame.seq _ g h)) = bead h * bead g :=
  map_mul (MonoidAlgebra.of ℚ (Endo A)) ⟨h⟩ ⟨g⟩

lemma induction {p : Entry A → Prop} (x : Entry A)
    (gate : ∀ g, p (bead g))
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (q : ℚ) x, p x → p (q • x)) : p x :=
  MonoidAlgebra.induction_on x (fun g => gate g.val) add smul

section
variable {R : Type*} [Semiring R] [Algebra ℚ R]
  (f : ((Frame.Gate _ A A)) → R) (one : f (F.id A) = 1)
  (seq : ∀ g h, f ((Frame.seq _ g h)) = f h * f g)
include one seq

def lift : Entry A →ₐ[ℚ] R :=
  MonoidAlgebra.lift ℚ R _ { toFun g := f g.val, map_one' := one, map_mul' _ _ := seq _ _ }

@[simp] lemma lift_bead (g : (Frame.Gate _ A A)) : lift f one seq (bead g) = f g :=
  MonoidAlgebra.lift_of _ _

end
end Wire

abbrev Wire (A : F) (ι κ : Type) := Matrix κ ι (Wire.Entry A)

namespace Wire

def rat (A : F) (x : Matrix κ ι ℚ) : Wire A ι κ :=
  x.map (algebraMap ℚ (Entry A))

@[simp] lemma rat_apply (x : Matrix κ ι ℚ) (j i) :
    rat A x j i = algebraMap ℚ _ (x j i) := rfl

open scoped Classical in

def line (e : ι → κ) (g : ι → ((Frame.Gate _ A A))) : Wire A ι κ :=
  Matrix.of fun j i => if j = e i then bead (g i) else 0

def beads (g : ι → ((Frame.Gate _ A A))) : Wire A ι ι := line id g

def fwd (A : F) (e : ι → κ) : Wire A ι κ := line e fun _ => F.id A

def back (A : F) (e : ι → κ) : Wire A κ ι := (fwd A e).transpose

lemma line_apply [d : DecidableEq κ] (e : ι → κ) (g : ι → ((Frame.Gate _ A A))) (j i) :
    line e g j i = if j = e i then bead (g i) else 0 := by
  cases Subsingleton.elim d (Classical.typeDecidableEq κ)
  rfl

lemma beads_apply [DecidableEq ι] (g : ι → ((Frame.Gate _ A A))) (i j) :
    beads g i j = if i = j then bead (g j) else 0 := line_apply id g i j

lemma fwd_apply [DecidableEq κ] (e : ι → κ) (j i) :
    fwd A e j i = if j = e i then 1 else 0 := by rw [fwd, line_apply, bead_id]

lemma back_apply [DecidableEq κ] (e : ι → κ) (i j) :
    back A e i j = if j = e i then 1 else 0 := fwd_apply e j i

lemma fwd_id [DecidableEq ι] : fwd A (id : ι → ι) = 1 := by
  ext i j : 1
  rw [fwd_apply, Matrix.one_apply, id_eq]

@[simp] lemma mul_line [Fintype κ] (x : Wire A κ τ) (e : ι → κ) (g : ι → ((Frame.Gate _ A A))) (k i) :
    (x * line e g) k i = x k (e i) * bead (g i) := by
  classical
  simp [Matrix.mul_apply, line_apply, mul_ite]

@[simp] lemma mul_fwd [Fintype κ] (x : Wire A κ τ) (e : ι → κ) (k i) :
    (x * fwd A e) k i = x k (e i) := by simp [fwd]

@[simp] lemma back_mul [Fintype κ] (e : ι → κ) (x : Wire A τ κ) (i k) :
    (back A e * x) i k = x (e i) k := by
  classical
  simp [Matrix.mul_apply, back_apply, ite_mul]

lemma line_mul [Fintype ι] (e : ι → κ) (h : Function.Injective e)
    (g : ι → ((Frame.Gate _ A A))) (x : Wire A τ ι) (i k) :
    (line e g * x) (e i) k = bead (g i) * x i k := by
  classical
  simp [Matrix.mul_apply, line_apply, ite_mul, h.eq_iff]

lemma beads_mul [Fintype ι] (g : ι → ((Frame.Gate _ A A))) (x : Wire A κ ι) (i j) :
    (beads g * x) i j = bead (g i) * x i j :=
  line_mul id Function.injective_id g x i j

lemma line_comp [Fintype κ] (e : ι → κ) (g : ι → ((Frame.Gate _ A A)))
    (f : κ → τ) (h : κ → ((Frame.Gate _ A A))) :
    line f h * line e g = line (fun i => f (e i)) (fun i => (Frame.seq _ (g i) (h (e i)))) := by
  classical
  ext k i : 1
  rw [mul_line, line_apply, line_apply, bead_seq, ite_mul, zero_mul]

lemma fwd_comp [Fintype κ] (e : ι → κ) (f : κ → τ) :
    fwd A f * fwd A e = fwd A (fun i => f (e i)) := by
  classical
  ext k i : 1
  rw [mul_fwd, fwd_apply, fwd_apply]

lemma back_comp [Fintype κ] (e : ι → κ) (f : κ → τ) :
    back A e * back A f = back A (fun i => f (e i)) := by
  classical
  ext i k : 1
  rw [back_mul, back_apply, back_apply]

lemma line_eq [Fintype ι] (e : ι → κ) (g : ι → ((Frame.Gate _ A A))) :
    line e g = fwd A e * beads g := by
  simp [fwd, beads, line_comp]

lemma back_fwd [DecidableEq ι] [Fintype κ] (e : ι → κ) (h : Function.Injective e) :
    back A e * fwd A e = 1 := by
  classical
  ext i j : 1
  simp only [back_mul, fwd_apply, h.eq_iff, Matrix.one_apply]

@[simp] lemma map_rat (x : Matrix κ ι ℚ) (f : Entry A →ₐ[ℚ] Entry B) :
    (rat A x).map f = rat B x := by
  ext j i : 1
  simp only [Matrix.map_apply, rat_apply, f.commutes]

lemma map_beads (g : ι → ((Frame.Gate _ A A))) (h : ι → ((Frame.Gate _ B B)))
    (f : Entry A →ₐ[ℚ] Entry B) (e : ∀ i, f (bead (g i)) = bead (h i)) :
    (beads g).map f = beads h := by
  classical
  ext i j : 1
  simp only [Matrix.map_apply, beads_apply, apply_ite f, map_zero, e]

lemma single_bead (g : Endo A) (q : ℚ) :
    MonoidAlgebra.single g q = algebraMap ℚ _ q * bead g.val := by
  simp [bead]

lemma expand_coeff (x : Entry A) (s : Finset (Endo A)) (h : x.coeff.support ⊆ s)
    [Fintype τ] (e : τ ≃ s) :
    x = ∑ t, algebraMap ℚ _ (x.coeff (e t).val) * bead (e t).val.val := by
  conv => lhs; rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum_of_support_subset _ h _ (by simp), ← Finset.sum_attach]
  change ∑ g : s, _ = _
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun _ _ => single_bead ..

theorem factor [Nonempty ι] [Fintype ι] [Fintype κ] (x : Wire A ι κ) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : Nonempty τ)
      (l : Matrix κ τ ℚ) (g : τ → ((Frame.Gate _ A A))) (r : Matrix τ ι ℚ),
      x = rat A l * (beads g * rat A r) := by
  classical
  let s := insert 1 (Finset.univ.biUnion
    (fun p : κ × ι => (x p.1 p.2).coeff.support))
  let K := Fin (Fintype.card s)
  let e : K ≃ s := (Fintype.equivFin s).symm
  have : Nonempty K := ⟨e.symm ⟨1, Finset.mem_insert_self ..⟩⟩
  refine ⟨K × ι, inferInstance, inferInstance,
    Matrix.of (fun j k => (x j k.2).coeff (e k.1).val),
    fun k => (e k.1).val.val, Matrix.of (fun k i => if k.2 = i then 1 else 0), ?_⟩
  ext j i : 1
  have h : (x j i).coeff.support ⊆ s := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, ha⟩)
  apply (expand_coeff _ s h e).trans
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [beads_mul, mul_ite]

variable {C : F} (z : (Frame.Gate _ (Frame.box _ A B) C))

def parallel (g : (Frame.Gate _ A A)) (h : (Frame.Gate _ B B)) : (Frame.Gate _ C C) :=
  (Frame.seq _ (Frame.inv _ z) (Frame.seq _ (Frame.par _ g h) z))

@[simp] lemma parallel_id : parallel z (F.id A) (F.id B) = F.id C := by simp [parallel]

lemma parallel_seq (g g' : (Frame.Gate _ A A)) (h h' : (Frame.Gate _ B B)) :
    (Frame.seq _ (parallel z g h) (parallel z g' h')) =
      parallel z ((Frame.seq _ g g')) ((Frame.seq _ h h')) := by
  simp only [parallel, Frame.par_seq, Frame.seq_seq]
  rw [← F.seq_seq z, F.seq_inv, F.id_seq]

def left : Entry A →ₐ[ℚ] Entry C :=
  lift (fun g => bead (parallel z g (F.id B))) (by simp)
    (fun _ _ => by rw [← bead_seq, parallel_seq, F.id_seq])

def right : Entry B →ₐ[ℚ] Entry C :=
  lift (fun h => bead (parallel z (F.id A) h)) (by simp)
    (fun _ _ => by rw [← bead_seq, parallel_seq, F.id_seq])

@[simp] lemma left_bead (g : (Frame.Gate _ A A)) :
    left z (bead g) = bead (parallel z g (F.id B)) := by simp [left]

@[simp] lemma right_bead (h : (Frame.Gate _ B B)) :
    right z (bead h) = bead (parallel z (F.id A) h) := by simp [right]

lemma commute (x : Entry A) (y : Entry B) : Commute (left z x) (right z y) := by
  induction x using Wire.induction with
  | add _ _ h k => rw [map_add]; exact h.add_left k
  | smul q _ h => rw [map_smul]; exact h.smul_left q
  | gate g =>
    induction y using Wire.induction with
    | add _ _ h k => rw [map_add]; exact h.add_right k
    | smul q _ h => rw [map_smul]; exact h.smul_right q
    | gate h =>
      rw [left_bead, right_bead]
      unfold Commute SemiconjBy
      simp [← bead_seq, parallel_seq]

def pair : Entry A →ₗ[ℚ] Entry B →ₗ[ℚ] Entry C :=
  LinearMap.mk₂ ℚ (fun x y => left z x * right z y)
    (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp)

lemma pair_eq (x y) : pair z x y = left z x * right z y := rfl

@[simp] lemma pair_one (x) : pair z x 1 = left z x := by simp [pair_eq]

@[simp] lemma one_pair (y) : pair z 1 y = right z y := by simp [pair_eq]

@[simp] lemma pair_bead (g : (Frame.Gate _ A A)) (h : (Frame.Gate _ B B)) :
    pair z (bead g) (bead h) = bead (parallel z g h) := by
  simp [pair_eq, ← bead_seq, parallel_seq]

lemma pair_mul (x x' y y') :
    pair z (x * x') (y * y') = pair z x y * pair z x' y' := by
  simp only [pair_eq, map_mul, mul_assoc]
  rw [(commute z x' y).left_comm]

def tensor (x : Wire A ι τ) (y : Wire B κ υ) : Wire C (ι × κ) (τ × υ) :=
  Matrix.of fun p q => pair z (x p.1 q.1) (y p.2 q.2)

lemma tensor_apply (x : Wire A ι τ) (y : Wire B κ υ) (p q) :
    tensor z x y p q = pair z (x p.1 q.1) (y p.2 q.2) := rfl

lemma tensor_mul {ι' κ' : Type} [Fintype ι] [Fintype κ]
    (x : Wire A ι τ) (x' : Wire A ι' ι) (y : Wire B κ υ) (y' : Wire B κ' κ) :
    tensor z (x * x') (y * y') = tensor z x y * tensor z x' y' := by
  ext p q : 1
  simp only [Matrix.mul_apply, tensor_apply, Fintype.sum_prod_type]
  rw [map_sum (pair z), LinearMap.sum_apply]
  simp only [map_sum, pair_mul]

lemma tensor_id [DecidableEq ι] [DecidableEq κ] :
    tensor z (1 : Wire A ι ι) (1 : Wire B κ κ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [tensor_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = k <;> by_cases h' : j = l <;> simp [h, h']

lemma tensor_line (e : ι → τ) (g : ι → ((Frame.Gate _ A A)))
    (f : κ → υ) (h : κ → ((Frame.Gate _ B B))) :
    tensor z (line e g) (line f h) =
      line (fun p => (e p.1, f p.2)) (fun p => parallel z (g p.1) (h p.2)) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [tensor_apply, line_apply, Prod.mk.injEq]
  by_cases h₁ : i = e k <;> by_cases h₂ : j = f l <;> simp [h₁, h₂]

end Wire
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowWire

/- C02.Window.Section -/
noncomputable section FromC02WindowSection

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

variable {P : Type*} {I J : P → Type} {ι κ : Type}

structure Divides (e : ∀ p : P, I p → ι) : Prop where
  inj (p) : Function.Injective (e p)
  eq {p q : P} {i j} : e p i = e q j → p = q
  cover (i) : ∃ p j, e p j = i

namespace Divides
variable {e : ∀ p : P, I p → ι} (h : Divides e)
include h

def equiv : (Σ p, I p) ≃ ι := Equiv.ofBijective (fun x => e x.1 x.2)
  ⟨by
    rintro ⟨p,i⟩ ⟨q,j⟩ w
    obtain rfl : p = q := h.eq w
    obtain rfl : i = j := h.inj p w
    rfl, by
    intro i
    obtain ⟨p,j,rfl⟩ := h.cover i
    exact ⟨⟨p,j⟩, rfl⟩⟩

lemma finite [Finite ι] : {p : P | Nonempty (I p)}.Finite := by
  let f (p : {p : P | Nonempty (I p)}) := e p.1 (Classical.choice p.2)
  exact @Set.toFinite _ _ (Finite.of_injective f (fun _ _ w => Subtype.ext (h.eq w)))

def live [Finite ι] : Finset P := h.finite.toFinset

@[simp] lemma mem_live [Finite ι] (p) : p ∈ h.live ↔ Nonempty (I p) := by simp [live]

lemma restrict (s : Set P) (hs : ∀ p, Nonempty (I p) → p ∈ s) :
    Divides (fun p : s => e p.1) where
  inj _ := h.inj _
  eq w := Subtype.ext (h.eq w)
  cover i := by
    obtain ⟨p,j,rfl⟩ := h.cover i
    exact ⟨⟨p,hs p ⟨j⟩⟩, j, rfl⟩

lemma exists_stitch (X : Type*) (d : ∀ p, I p → X) :
    ∃ f : ι → X, ∀ p i, f (e p i) = d p i := by
  let g (x : Σ p, I p) := d x.1 x.2
  exact ⟨fun i => g (h.equiv.symm i), fun p i =>
    congrArg g (h.equiv.symm_apply_apply ⟨p,i⟩)⟩

lemma exists_equiv {f : ∀ p : P, J p → κ} (k : Divides f) (d : ∀ p, I p ≃ J p) :
    ∃ g : ι ≃ κ, ∀ p i, g (e p i) = f p (d p i) := by
  let u := Equiv.sigmaCongrRight d
  exact ⟨h.equiv.symm.trans (u.trans k.equiv), fun p i =>
    congrArg (u.trans k.equiv) (h.equiv.symm_apply_apply ⟨p,i⟩)⟩

end Divides

namespace Wire
open Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame} {A B C : F} {τ υ ι' κ' τ' υ' : Type}
variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

structure Section (e : ι → ι') (f : κ → κ') (x : Wire A ι κ) (y : Wire A ι' κ') : Prop where
  col : y * fwd A e = fwd A f * x
  row : back A f * y = x * back A e

namespace Section
variable {e : ι → ι'} {f : κ → κ'} {x : Wire A ι κ} {y : Wire A ι' κ'}
variable [Fintype τ] [Fintype υ] [Fintype τ'] [Fintype υ']

lemma trans {e' : ι' → τ} {f' : κ' → υ} {z : Wire A τ υ}
    (h : Section e f x y) (k : Section e' f' y z) :
    Section (fun i => e' (e i)) (fun j => f' (f j)) x z where
  col := by rw [← fwd_comp e e', ← fwd_comp f f', ← Matrix.mul_assoc, k.col,
    Matrix.mul_assoc, h.col, ← Matrix.mul_assoc]
  row := by rw [← back_comp f f', ← back_comp e e', Matrix.mul_assoc, k.row,
    ← Matrix.mul_assoc, h.row, Matrix.mul_assoc]

lemma add {x' : Wire A ι κ} {y' : Wire A ι' κ'}
    (h : Section e f x y) (k : Section e f x' y') :
    Section e f (x + x') (y + y') where
  col := by rw [Matrix.add_mul, h.col, k.col, Matrix.mul_add]
  row := by rw [Matrix.mul_add, h.row, k.row, Matrix.add_mul]

lemma one [DecidableEq ι] [DecidableEq ι'] : Section (A := A) e e 1 1 :=
  ⟨by simp, by simp⟩

lemma mul {d : τ → τ'} {s : Wire A τ ι} {t : Wire A τ' ι'}
    (h : Section e f x y) (k : Section d e s t) :
    Section d f (x * s) (y * t) where
  col := by rw [Matrix.mul_assoc, k.col, ← Matrix.mul_assoc, h.col, Matrix.mul_assoc]
  row := by rw [← Matrix.mul_assoc, h.row, Matrix.mul_assoc, k.row, ← Matrix.mul_assoc]

lemma refl (x : Wire A ι κ) : Section id id x x := by
  classical
  constructor
  · rw [fwd_id, fwd_id]; simp
  · simp [back, fwd_id]

lemma column (h : Section e f x y) (i : ι) (j : κ') :
    y j (e i) = (fwd A f * x) j i := by rw [← h.col, mul_fwd]

lemma test {z : Wire A ι' κ'} (h : Section e f x y) (k : Section e f x z)
    (i : ι) (j : κ') : y j (e i) = z j (e i) :=
  (h.column i j).trans (k.column i j).symm

end Section

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
lemma tensor_fwd (z : (Frame.Gate _ (Frame.box _ A B) C)) (e : ι → ι') (f : κ → κ') :
    tensor z (fwd A e) (fwd B f) = fwd C (Prod.map e f) := by
  simp [fwd, tensor_line]
  rfl

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
lemma tensor_back (z : (Frame.Gate _ (Frame.box _ A B) C)) (e : ι → ι') (f : κ → κ') :
    tensor z (back A e) (back B f) = back C (Prod.map e f) :=
  congrArg Matrix.transpose (tensor_fwd z e f)

lemma Section.tensor [Fintype τ] [Fintype υ] [Fintype τ'] [Fintype υ']
    (z : (Frame.Gate _ (Frame.box _ A B) C)) {x : Wire A ι κ} {y : Wire A ι' κ'}
    {s : Wire B τ υ} {t : Wire B τ' υ'} {a b c d}
    (h : Section a b x y) (k : Section c d s t) :
    Section (Prod.map a c) (Prod.map b d) (tensor z x s) (tensor z y t) where
  col := by rw [← tensor_fwd z, ← tensor_mul, h.col, k.col, tensor_mul, tensor_fwd]
  row := by rw [← tensor_back z, ← tensor_mul, h.row, k.row, tensor_mul, tensor_back]

omit [Fintype ι] [Fintype κ] in
lemma back_fwd_disjoint [Fintype τ] (e : ι → τ) (f : κ → τ)
    (h : ∀ i j, e i ≠ f j) :
    back A e * fwd A f = 0 := by
  classical
  ext i j : 1
  rw [back_mul, fwd_apply, ite_eq_right (h i j), Matrix.zero_apply]

section pack

variable [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  {e : ∀ p, I p → ι} {f : ∀ p, J p → κ}
  (he : Divides e) (hf : Divides f)

omit [∀ p, Fintype (I p)] [Fintype κ] in
lemma eq_of_cover (he : Divides e) (x y : Wire A ι κ)
    (h : ∀ p, x * fwd A (e p) = y * fwd A (e p)) :
    x = y := by
  ext j i : 1
  obtain ⟨p,i,rfl⟩ := he.cover i
  rw [← mul_fwd x (e p), h, mul_fwd]

include he hf

lemma sections_of_col (x : ∀ p, Wire A (I p) (J p)) (y : Wire A ι κ)
    (col : ∀ p, y * fwd A (e p) = fwd A (f p) * x p)
    (p) : Section (e p) (f p) (x p) y := by
  classical
  refine ⟨col p, eq_of_cover he _ _ (fun q => ?_)⟩
  rw [Matrix.mul_assoc, col q, ← Matrix.mul_assoc, Matrix.mul_assoc (x p)]
  by_cases k : p = q
  · subst q
    rw [back_fwd _ (hf.inj p), back_fwd _ (he.inj p), Matrix.one_mul, Matrix.mul_one]
  · rw [back_fwd_disjoint _ _ (fun _ _ h => k (hf.eq h)),
      back_fwd_disjoint _ _ (fun _ _ h => k (he.eq h)), Matrix.zero_mul, Matrix.mul_zero]

lemma exists_sections (x : ∀ p, Wire A (I p) (J p)) :
    ∃ y : Wire A ι κ, ∀ p, Section (e p) (f p) (x p) y := by
  obtain ⟨g,hg⟩ := he.exists_stitch (κ → Entry A)
    (fun p i j => (fwd A (f p) * x p) j i)
  refine ⟨Matrix.of fun j i => g i j, sections_of_col he hf _ _ ?_⟩
  intro p
  ext j i : 1
  rw [mul_fwd]
  exact congrFun (hg p i) j

end pack

omit [Fintype κ'] [Fintype ι] in
lemma line_col {e : ι → ι'} {f : κ → κ'} (σ : ι → κ) (t : ι' → κ')
    (g : ι → ((Frame.Gate _ A A))) (h : ι' → ((Frame.Gate _ A A)))
    (ht : ∀ i, t (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    line t h * fwd A e = fwd A f * line σ g := by
  rw [fwd, fwd, line_comp, line_comp]
  simp [ht, hg]

lemma section_line {e : ι → ι'} {f : κ → κ'} (σ : ι ≃ κ) (t : ι' ≃ κ')
    (g : ι → ((Frame.Gate _ A A))) (h : ι' → ((Frame.Gate _ A A)))
    (ht : ∀ i, t (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    Section e f (line σ g) (line t h) := by
  classical
  refine ⟨line_col σ t g h ht hg, ?_⟩
  ext j i' : 1
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [back_mul, line_mul _ σ.injective, line_apply, back_apply, ← ht]
  by_cases k : e i = i'
  · subst i'; simp [hg]
  · simp [k, Ne.symm k]

lemma section_fwd {e : ι → ι'} {f : κ → κ'} (σ : ι ≃ κ) (t : ι' ≃ κ')
    (ht : ∀ i, t (e i) = f (σ i)) : Section e f (fwd A σ) (fwd A t) :=
  section_line σ t _ _ ht (fun _ => rfl)

omit [Fintype ι] [Fintype ι'] in
lemma back_equiv (e : ι ≃ ι') : back A e = fwd A e.symm := by
  classical
  ext i j : 1
  rw [back_apply, fwd_apply]
  simp [e.eq_symm_apply, eq_comm]

omit [Fintype ι] [Fintype κ'] in
lemma fwd_mul_at (f : κ → κ') (hf : Function.Injective f) (x : Wire A ι κ)
    (j i) : (fwd A f * x) (f j) i = x j i := by
  rw [fwd, line_mul f hf, bead_id, one_mul]

lemma section_equiv (e : ι ≃ ι') (f : κ ≃ κ') (x : Wire A ι κ) (y : Wire A ι' κ') :
    Section e f x y ↔ ∀ j i, y (f j) (e i) = x j i := by
  constructor
  · intro h j i
    rw [h.column, fwd_mul_at _ f.injective]
  · intro h
    constructor
    · ext j i : 1
      obtain ⟨j,rfl⟩ := f.surjective j
      rw [mul_fwd, fwd_mul_at _ f.injective, h]
    · ext j i : 1
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [back_mul, h, back_equiv, mul_fwd, Equiv.symm_apply_apply]

end Wire
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowSection

/- C02.Window.Gate -/
noncomputable section FromC02WindowGate

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G SlotsLA

variable {F : Frame} {A B C : F} [Copies F] {W : Web F} [Lat W] [Blocks W]
  {d : Band} {I J : Slots}

lemma forall_write {ω : F.Ω} (p : F.L (F.copy I) ω → Prop) :
    (∀ x, p x) ↔ ∀ i, p (F.write I ω i) := (F.write I ω).forall_congr_right.symm

@[simp] lemma eval_rowsPerm (e : I ≃ J) (ω i a) :
    F.eval (F.rowsPerm A I J e) ω (F.pack (F.write I ω i, a)) =
      F.pack (F.write J ω (e i), a) := by simp [Frame.rowsPerm]

@[simp] lemma eval_rowsFuse (ω i j a) :
    F.eval (F.rowsFuse A I J) ω (F.pack (F.write I ω i, F.pack (F.write J ω j, a))) =
      F.pack (F.write (I.prod J) ω (i,j), a) := by simp [Frame.rowsFuse]

lemma ctrl_id (I : Slots) (A : F) : F.ctrl I (fun _ => F.id A) = F.id _ :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma ctrl_seq (I : Slots) (g : I → ((Frame.Gate _ A B))) (h : I → ((Frame.Gate _ B C))) :
    F.ctrl I (fun i => (Frame.seq _ (g i) (h i))) = (Frame.seq _ (F.ctrl I g) (F.ctrl I h)) :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

abbrev SlotPane (W : Web F) [Lat W] (A : F) (d : Band) (I : Slots) :=
  Pane (W ((Frame.box _ (F.copy I) A))) d

namespace Pane

def ord (g : (Frame.Gate _ A B)) : Pane (W A) d ≃o Pane (W B) d where
  toFun := act g
  invFun := act (Frame.inv _ g)
  left_inv x := Pane.ext (Web.inv_act g x.val)
  right_inv y := Pane.ext (Web.act_inv g y.val)
  map_rel_iff' {_ _} := (Web.ord (W := W) g).le_iff_le

abbrev ctrl (I : Slots) (g : I → ((Frame.Gate _ A B))) :
    SlotPane W A d I ≃o SlotPane W B d I := ord (F.ctrl I g)

omit [Blocks W] in
@[simp] lemma val_ctrl (I : Slots) (g : I → ((Frame.Gate _ A B))) (x : SlotPane W A d I) :
    (ctrl I g x).val = (Web.act _ (F.ctrl I g) x.val) := rfl

omit [Blocks W] in
lemma ctrl_id (x : SlotPane W A d I) : ctrl I (fun _ => F.id A) x = x := by
  exact Pane.ext (by simp [C02.ctrl_id])

omit [Blocks W] in
lemma ctrl_seq (g : I → ((Frame.Gate _ A B))) (h : I → ((Frame.Gate _ B C))) (x : SlotPane W A d I) :
    ctrl I (fun i => (Frame.seq _ (g i) (h i))) x = ctrl I h (ctrl I g x) :=
  Pane.ext (by simp [C02.ctrl_seq])

lemma ctrl_perm (e : I ≃ J) (g : J → ((Frame.Gate _ A B))) (x : SlotPane W A d I) :
    ctrl J g ((bandCell W A d).perm I J e x) =
      (bandCell W B d).perm I J e (ctrl I (fun i => g (e i)) x) := by
  apply Pane.ext
  simp only [val_ctrl, bandCell, val_act, ← Web.act_seq]
  congr 1
  exact F.faithful (by simp [Frame.forall_pack, forall_write])

lemma ctrl_stack (I J : Slots) (g : I.prod J → ((Frame.Gate _ A B))) (x : I → SlotPane W A d J) :
    ctrl (I.prod J) g ((bandCell W A d).stack I J x) =
      (bandCell W B d).stack I J (fun i => ctrl J (fun j => g (i,j)) (x i)) := by
  apply Pane.ext
  simp only [val_ctrl, bandCell, val_act, val_stack]
  rw [← Blocks.ctrl_stack, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  exact fun _ _ _ _ => F.eval_ctrl ..

end Pane

namespace Glass

variable (m : Glass W A d)

lemma injective (I : Slots) : Function.Injective (m.read (I := I)) :=
  fun x y h => le_antisymm ((m.read_le x y).mp h.le) ((m.read_le y x).mp h.ge)

lemma mem_perm (I J : Slots) (e : I ≃ J) (x) (y : J → m.V) :
    y ∈ m.read ((bandCell W A d).perm I J e x) ↔ (fun i => y (e i)) ∈ m.read x := by
  rw [m.read_perm, Submodule.mem_map_equiv]
  rw [show (relabel m.V e).symm y = (fun i => y (e i)) from by
    apply (relabel m.V e).injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    simp]

lemma mem_stripe (I J : Slots) (x) (y : I.prod J → m.V) :
    y ∈ m.read ((bandCell W A d).stack I J x) ↔
      ∀ i, (fun j => y (i,j)) ∈ m.read (x i) := by
  rw [m.read_stack]
  rfl

abbrev dbl (I : Slots) := Slots.two.prod I

def copyRoute (I : Slots) : Cell.Route I (dbl I) where
  toFun x i := x i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand_copyRoute (x : I → m.V) (i : dbl I) :
    expand m.V (copyRoute I) x i = x i.2 := by
  apply dual_ext
  intro f
  rw [eval_expand]
  rfl

def diag (I : Slots) := m.map (copyRoute I) ⊤

lemma mem_diag (x : dbl I → m.V) :
    x ∈ m.read (m.diag I) ↔ ∀ i, x (false,i) = x (true,i) := by
  rw [diag, m.read_map, m.read_top, Submodule.mem_map]
  constructor
  · rintro ⟨y, _, rfl⟩ i
    rw [m.expand_copyRoute, m.expand_copyRoute]
  · intro h
    refine ⟨fun i => x (false,i), trivial, ?_⟩
    funext ⟨b,i⟩
    rw [m.expand_copyRoute]
    cases b
    · rfl
    · exact h i

def pair (x y : SlotPane W A d I) : SlotPane W A d (dbl I) :=
  (bandCell W A d).stack .two I (fun b => cond b y x)

lemma mem_pair (x y : SlotPane W A d I) (v : dbl I → m.V) :
    v ∈ m.read (pair x y) ↔
      (fun i => v (false,i)) ∈ m.read x ∧ (fun i => v (true,i)) ∈ m.read y := by
  rw [pair, m.mem_stripe, Bool.forall_bool]
  rfl

def sndCtrl (I : Slots) (g : I → ((Frame.Gate _ A A))) : dbl I → ((Frame.Gate _ A A)) :=
  fun i => cond i.1 (g i.2) (F.id A)

lemma ctrl_pair (g : I → ((Frame.Gate _ A A))) (x y : SlotPane W A d I) :
    Pane.ctrl (dbl I) (sndCtrl I g) (pair x y) = pair x (Pane.ctrl I g y) := by
  rw [pair, Pane.ctrl_stack, pair]
  congr 1
  funext b
  cases b
  · exact Pane.ctrl_id x
  · rfl

def graph (I : Slots) (g : I → ((Frame.Gate _ A A))) :=
  Pane.ctrl (dbl I) (sndCtrl I g) (m.diag I)

lemma mem_graph_maps (g : I → ((Frame.Gate _ A A))) (x) (v : dbl I → m.V)
    (hv : v ∈ m.read (m.graph I g)) (hx : (fun i => v (false,i)) ∈ m.read x) :
    (fun i => v (true,i)) ∈ m.read (Pane.ctrl I g x) := by
  have h : m.diag I ⊓ pair x ⊤ ≤ pair ⊤ x := by
    rw [← m.read_le, m.read_inf]
    intro w hw
    rw [Submodule.mem_inf] at hw
    rcases hw with ⟨d, a⟩
    rw [m.mem_diag] at d
    rw [m.mem_pair, m.read_top] at a ⊢
    exact ⟨trivial, (funext d) ▸ a.1⟩
  replace h := (Pane.ctrl (dbl I) (sndCtrl I g)).monotone h
  rw [map_inf, ctrl_pair, ctrl_pair, map_top, ← m.read_le, m.read_inf] at h
  have hv' : v ∈ m.read (pair x ⊤) := by
    rw [m.mem_pair, m.read_top]
    exact ⟨hx, trivial⟩
  exact ((m.mem_pair ..).mp (h ⟨hv, hv'⟩)).2

lemma join_graph (I : Slots) (g : I → ((Frame.Gate _ A A))) :
    m.read (m.graph I g) ⊔ m.read (pair ⊥ ⊤) = ⊤ := by
  have h : m.diag I ⊔ pair ⊥ ⊤ = ⊤ := by
    apply m.injective
    rw [m.read_sup, m.read_top]
    apply top_unique
    intro v _
    let w : dbl I → m.V := fun i => v (false,i.2)
    rw [Submodule.mem_sup]
    refine ⟨w, (m.mem_diag _).mpr (fun _ => rfl), v - w, ?_, add_sub_cancel ..⟩
    rw [m.mem_pair, m.read_bot, m.read_top, Submodule.mem_bot]
    exact ⟨by ext; exact sub_self _, trivial⟩
  replace h := congrArg (Pane.ctrl (dbl I) (sndCtrl I g)) h
  rw [map_sup, ctrl_pair, map_top, map_top] at h
  rw [← m.read_sup, graph, h, m.read_top]

abbrev one := Slots.of Unit

abbrev single (g : (Frame.Gate _ A A)) := m.read (m.graph one (fun _ => g))

def fst (g : (Frame.Gate _ A A)) : m.single g →ₗ[ℚ] m.V where
  toFun v := v.val (false,())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bij_fst (g : (Frame.Gate _ A A)) : Function.Bijective (m.fst g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h
    change v (false,()) = 0 at h
    have hy := m.mem_graph_maps _ ⊥ v hv (by
      rw [m.read_bot, Submodule.mem_bot]
      exact funext fun _ => h)
    rw [map_bot, m.read_bot, Submodule.mem_bot] at hy
    apply Subtype.ext
    funext ⟨b,_⟩
    cases b
    · exact h
    · exact congrFun hy ()
  · intro x
    have h : (fun _ => x) ∈ m.single g ⊔ m.read (pair ⊥ ⊤) := by
      rw [single, m.join_graph]
      trivial
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [m.mem_pair, m.read_bot, Submodule.mem_bot] at hw
    exact (add_eq_left.mpr (show w (false,()) = 0 from congrFun hw.1 ())).symm.trans
      (congrFun e (false,()))

def fstEquiv (g : (Frame.Gate _ A A)) := LinearEquiv.ofBijective (m.fst g) (m.bij_fst g)

def operate (g : (Frame.Gate _ A A)) : m.V →ₗ[ℚ] m.V :=
  (LinearMap.proj (true,())).comp ((m.single g).subtype.comp (m.fstEquiv g).symm.toLinearMap)

lemma mem_single (g : (Frame.Gate _ A A)) (v : dbl one → m.V) :
    v ∈ m.single g ↔ m.operate g (v (false,())) = v (true,()) := by
  change _ ↔ ((m.fstEquiv g).symm (v (false,()))).val (true,()) = _
  constructor
  · intro h
    change ((m.fstEquiv g).symm (m.fstEquiv g ⟨v, h⟩)).val _ = _
    rw [LinearEquiv.symm_apply_apply]
  · intro h
    have e : ((m.fstEquiv g).symm (v (false,()))).val = v := by
      funext ⟨b,_⟩
      cases b
      · exact (m.fstEquiv g).apply_symm_apply _
      · exact h
    rw [← e]
    exact Subtype.property _

@[simp] lemma operate_id (v : m.V) : m.operate (F.id A) v = v := by
  apply (m.mem_single (F.id A) (fun _ => v)).mp
  have h : sndCtrl one (fun _ => F.id A) = fun _ => F.id A := by
    funext ⟨b,_⟩
    cases b <;> rfl
  rw [single, graph, h, Pane.ctrl_id, m.mem_diag]
  intro; rfl

def dblEq (I : Slots) : (I.prod (dbl one)).idx ≃ (dbl I).idx :=
  ⟨fun i => (i.2.1,i.1), fun i => (i.2,i.1,()), fun _ => rfl, fun _ => rfl⟩

lemma stripe_diag (I : Slots) :
    m.diag I = (bandCell W A d).perm (I.prod (dbl one)) (dbl I) (dblEq I)
      ((bandCell W A d).stack I (dbl one) (fun _ => m.diag one)) := by
  apply m.injective
  ext v
  rw [m.mem_diag, m.mem_perm, m.mem_stripe]
  apply forall_congr' fun i => ?_
  rw [m.mem_diag]
  exact ⟨fun h _ => h, fun h => h ()⟩

lemma stripe_graph (g : I → ((Frame.Gate _ A A))) :
    m.graph I g = (bandCell W A d).perm (I.prod (dbl one)) (dbl I) (dblEq I)
      ((bandCell W A d).stack I (dbl one) (fun i => m.graph one (fun _ => g i))) := by
  rw [graph, m.stripe_diag I, Pane.ctrl_perm, Pane.ctrl_stack]
  rfl

lemma mem_graph (g : I → ((Frame.Gate _ A A))) (v : dbl I → m.V) :
    v ∈ m.read (m.graph I g) ↔ ∀ i, m.operate (g i) (v (false,i)) = v (true,i) := by
  rw [m.stripe_graph g, m.mem_perm, m.mem_stripe]
  exact forall_congr' fun i => m.mem_single _ _

lemma operate_mem (g : I → ((Frame.Gate _ A A))) (x : SlotPane W A d I)
    (v : I → m.V) (hv : v ∈ m.read x) :
    (fun i => m.operate (g i) (v i)) ∈ m.read (Pane.ctrl I g x) :=
  m.mem_graph_maps g x (fun i => cond i.1 (m.operate (g i.2) (v i.2)) (v i.2))
    ((m.mem_graph ..).mpr (fun _ => rfl)) hv

lemma operate_seq (g h : (Frame.Gate _ A A)) (x : m.V) :
    m.operate ((Frame.seq _ g h)) x = m.operate h (m.operate g x) := by
  let v : dbl one → m.V := fun i => cond i.1 (m.operate g x) x
  have hv := (m.mem_graph (fun _ => g) v).mpr (fun _ => rfl)
  let k (f : (Frame.Gate _ A A)) := sndCtrl one (fun _ => f)
  have e : Pane.ctrl (dbl one) (k h) (m.graph one (fun _ => g)) =
      m.graph one (fun _ => (Frame.seq _ g h)) := by
    rw [graph, ← Pane.ctrl_seq, graph,
      show (fun i => (Frame.seq _ (k g i) (k h i))) = k ((Frame.seq _ g h)) by
        funext ⟨b,_⟩
        cases b
        · exact F.id_seq _
        · rfl]
  have hm := m.operate_mem (k h) _ v hv
  rw [e, m.mem_graph] at hm
  have hh : m.operate ((Frame.seq _ g h)) (m.operate (F.id A) x) = m.operate h (m.operate g x) := hm ()
  rwa [m.operate_id] at hh

def auto (g : (Frame.Gate _ A A)) : m.V ≃ₗ[ℚ] m.V where
  __ := m.operate g
  toFun := m.operate g
  invFun := m.operate (Frame.inv _ g)
  left_inv x := by rw [← m.operate_seq, F.seq_inv, m.operate_id]
  right_inv x := by rw [← m.operate_seq, F.inv_seq_self, m.operate_id]

def lanes {ι : Type} (g : ι → ((Frame.Gate _ A A))) : (ι → m.V) ≃ₗ[ℚ] ι → m.V :=
  LinearEquiv.piCongrRight (fun i => m.auto (g i))

lemma read_ctrl (g : I → ((Frame.Gate _ A A))) (x : SlotPane W A d I) :
    m.read (Pane.ctrl I g x) = (m.read x).map (m.lanes g).toLinearMap := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_map_equiv]
    have h := m.operate_mem (fun i => (Frame.inv _ (g i))) _ v hv
    rw [← Pane.ctrl_seq, show (fun i => (Frame.seq _ (g i) (Frame.inv _ (g i)))) = _ from
      funext fun _ => F.seq_inv _, Pane.ctrl_id] at h
    exact h
  · rintro v ⟨w, hw, rfl⟩
    exact m.operate_mem g x w hw

end Glass
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowGate

/- C02.Window.Action -/
noncomputable section FromC02WindowAction

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA Wire

variable {F : Frame} {A : F} [Copies F] {W : Web F} [Lat W] [Blocks W]
  {d : Band} {I J K : Slots}

namespace Glass

variable (m : Glass W A d)

def rep : Entry A →ₐ[ℚ] Module.End ℚ m.V :=
  lift m.operate (LinearMap.ext m.operate_id)
    (fun g h => LinearMap.ext (m.operate_seq g h))

@[simp] lemma rep_bead (g : (Frame.Gate _ A A)) : m.rep (bead g) = m.operate g :=
  lift_bead ..

section
variable {ι κ τ : Type} [Fintype ι]

def play : Wire A ι κ →+ (ι → m.V) →ₗ[ℚ] κ → m.V where
  toFun f :=
    { toFun v j := ∑ i, m.rep (f j i) (v i)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.smul_sum] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

lemma play_apply (f : Wire A ι κ) (v : ι → m.V) (j : κ) :
    m.play f v j = ∑ i, m.rep (f j i) (v i) := rfl

lemma play_mul [Fintype κ] (g : Wire A κ τ) (f : Wire A ι κ) :
    m.play (g * f) = (m.play g).comp (m.play f) := by
  apply LinearMap.ext
  intro v
  funext k
  simp only [LinearMap.comp_apply, play_apply, Matrix.mul_apply, map_sum,
    LinearMap.sum_apply, map_mul, Module.End.mul_apply]
  exact Finset.sum_comm

lemma play_one [DecidableEq ι] :
    m.play (1 : Wire A ι ι) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  rw [play_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma play_rat (x : Matrix κ ι ℚ) :
    m.play (rat A x) = expand m.V x.mulVecLin := by
  classical
  apply LinearMap.ext
  intro v
  funext j
  rw [play_apply, expand_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_apply, m.rep.commutes, Algebra.algebraMap_eq_smul_one]
  simp

lemma play_beads (g : ι → ((Frame.Gate _ A A))) :
    m.play (beads g) = (m.lanes g).toLinearMap := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  rw [play_apply, Finset.sum_eq_single i]
  · rw [beads_apply, ite_eq_left rfl, m.rep_bead]
    rfl
  · intro j _ h
    simp [beads_apply, Ne.symm h]
  · simp

@[simp] lemma play_back (e : κ → ι) (v : ι → m.V) (j : κ) :
    m.play (back A e) v j = v (e j) := by
  classical
  rw [play_apply, Finset.sum_eq_single (e j)]
  · simp [back_apply]
  · intro i _ h
    simp [back_apply, h]
  · simp

lemma play_fwd (e : ι → κ) (h : Function.Injective e) (v : ι → m.V) (i : ι) :
    m.play (fwd A e) v (e i) = v i := by
  classical
  rw [play_apply, Finset.sum_eq_single i]
  · simp [fwd_apply]
  · intro j _ hj
    simp [fwd_apply, h.eq_iff, Ne.symm hj]
  · simp

lemma play_fwd_off (e : ι → κ) (v : ι → m.V) (j : κ) (h : j ∉ Set.range e) :
    m.play (fwd A e) v j = 0 := by
  classical
  rw [play_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp [fwd_apply, show j ≠ e i from fun h' => h ⟨i, h'.symm⟩]

lemma play_relabel (e : ι ≃ κ) :
    m.play (fwd A e) = (relabel m.V e).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [m.play_fwd _ e.injective]
  simp

end

end Glass

omit [Copies F] in
lemma Wire.induction_slots (p : ∀ {I J : Slots}, Wire A I J → Prop)
    (rat : ∀ {I J : Slots} (x : Matrix J I ℚ), p (rat A x))
    (beads : ∀ {I : Slots} (g : I → ((Frame.Gate _ A A))), p (beads g))
    (mul : ∀ {I J K : Slots} (g : Wire A J K) (f : Wire A I J),
      p g → p f → p (g * f))
    (f : Wire A I J) : p f := by
  obtain ⟨τ, _, _, l, g, r, rfl⟩ := Wire.factor f
  exact mul (J := Slots.of τ) _ _ (rat _) (mul _ _ (beads _) (rat _))

namespace Glass

variable (m : Glass W A d)

lemma exists_push (f : Wire A I J) :
    ∀ x, ∃ y, m.read y = (m.read x).map (m.play f) := by
  refine Wire.induction_slots
    (fun f => ∀ x, ∃ y, m.read y = (m.read x).map (m.play f)) ?_ ?_ ?_ f
  · intro _ _ r x
    rw [m.play_rat]
    exact ⟨_, m.read_map _ x⟩
  · intro _ g x
    rw [m.play_beads]
    exact ⟨_, m.read_ctrl g x⟩
  · intro _ _ _ g h hg hh x
    obtain ⟨y, e⟩ := hh x
    rw [m.play_mul, Submodule.map_comp, ← e]
    exact hg y

lemma read_inv_ctrl (g : I → ((Frame.Gate _ A A))) (y) :
    m.read (Pane.ctrl I (fun i => (Frame.inv _ (g i))) y) =
      (m.read y).comap (m.lanes g).toLinearMap := by
  rw [m.read_ctrl]
  exact Submodule.map_equiv_eq_comap_symm (m.lanes g).symm _

lemma exists_pull (f : Wire A I J) :
    ∀ y, ∃ x, m.read x = (m.read y).comap (m.play f) := by
  refine Wire.induction_slots
    (fun f => ∀ y, ∃ x, m.read x = (m.read y).comap (m.play f)) ?_ ?_ ?_ f
  · intro _ _ r y
    rw [m.play_rat]
    exact ⟨_, m.read_comap _ y⟩
  · intro _ g y
    rw [m.play_beads]
    exact ⟨_, m.read_inv_ctrl g y⟩
  · intro _ _ _ g h hg hh y
    obtain ⟨x, e⟩ := hg y
    rw [m.play_mul, Submodule.comap_comp, ← e]
    exact hh x

def push (f : Wire A I J) (x : SlotPane W A d I) : SlotPane W A d J :=
  (m.exists_push f x).choose

def pull (f : Wire A I J) (y : SlotPane W A d J) : SlotPane W A d I :=
  (m.exists_pull f y).choose

lemma read_push (f : Wire A I J) (x) :
    m.read (m.push f x) = (m.read x).map (m.play f) :=
  (m.exists_push f x).choose_spec

lemma read_pull (f : Wire A I J) (y) :
    m.read (m.pull f y) = (m.read y).comap (m.play f) :=
  (m.exists_pull f y).choose_spec

lemma push_rat (f : Matrix J I ℚ) (x) :
    m.push (rat A f) x = m.map f.mulVecLin x := by
  apply m.injective
  rw [m.read_push, m.read_map, m.play_rat]

lemma pull_rat (f : Matrix J I ℚ) (y) :
    m.pull (rat A f) y = m.comap f.mulVecLin y := by
  apply m.injective
  rw [m.read_pull, m.read_comap, m.play_rat]

lemma push_beads (g : I → ((Frame.Gate _ A A))) (x) :
    m.push (beads g) x = Pane.ctrl I g x := by
  apply m.injective
  rw [m.read_push, m.play_beads, m.read_ctrl]

lemma pull_beads (g : I → ((Frame.Gate _ A A))) (y) :
    m.pull (beads g) y = Pane.ctrl I (fun i => (Frame.inv _ (g i))) y := by
  apply m.injective
  rw [m.read_pull, m.play_beads, m.read_inv_ctrl]

lemma push_mul (g : Wire A J K) (f : Wire A I J) (x) :
    m.push (g * f) x = m.push g (m.push f x) := by
  apply m.injective
  rw [m.read_push, m.read_push, m.read_push, m.play_mul, Submodule.map_comp]

lemma pull_mul (g : Wire A J K) (f : Wire A I J) (y) :
    m.pull (g * f) y = m.pull f (m.pull g y) := by
  apply m.injective
  rw [m.read_pull, m.read_pull, m.read_pull, m.play_mul, Submodule.comap_comp]

lemma push_relabel (e : I ≃ J) (x) :
    m.push (fwd A e) x = (bandCell W A d).perm I J e x := by
  apply m.injective
  rw [m.read_push, m.read_perm, m.play_relabel]

end Glass

namespace Invariant
variable [Cell.ExactTheory] {p : ∀ A, W A → Prop} (h : Invariant d p) (m : Glass W A d)
include h

lemma push (f : Wire A I J) :
    ∀ x, p _ x.val → p _ (m.push f x).val := by
  refine Wire.induction_slots (fun f => ∀ x, p _ x.val → p _ (m.push f x).val) ?_ ?_ ?_ f
  · intro _ _ r x hx; rw [m.push_rat]; exact h.map m _ x hx
  · intro _ g x hx; rw [m.push_beads]; exact h.act _ hx
  · intro _ _ _ _ _ hg hi x hx; rw [m.push_mul]; exact hg _ (hi _ hx)

lemma pull (f : Wire A I J) :
    ∀ y, p _ y.val → p _ (m.pull f y).val := by
  refine Wire.induction_slots (fun f => ∀ y, p _ y.val → p _ (m.pull f y).val) ?_ ?_ ?_ f
  · intro _ _ r y hy; rw [m.pull_rat]; exact h.comap m _ y hy
  · intro _ g y hy; rw [m.pull_beads]; exact h.act _ hy
  · intro _ _ _ _ _ hg hi y hy; rw [m.pull_mul]; exact hi _ (hg _ hy)

end Invariant
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowAction
