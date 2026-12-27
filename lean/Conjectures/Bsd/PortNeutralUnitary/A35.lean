import Conjectures.Bsd.PortNeutralUnitary.A34

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Hub.Expr.Studio.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
open Sheet
variable {I : Type 1} {C : Sheet} [C.Tensor] {x y z u : Expr I}

lemma Wire.src_eval (a : I → C.Ob) (w : Wire I) : (w.eval a).src = w.src.eval a := by
  induction w <;> simp [src, eval, *]

lemma Wire.tgt_eval (a : I → C.Ob) (w : Wire I) : (w.eval a).tgt = w.tgt.eval a := by
  induction w <;> simp [tgt, eval, *]

structure Wire.On (w : Wire I) (x y : Expr I) : Prop where
  valid : w.Valid
  src : w.src = x
  tgt : w.tgt = y

def Wire.eqv (x y : Expr I) : Setoid {w : Wire I // w.On x y} where
  r f g := ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.val.eval a = g.val.eval a
  iseqv := by
    constructor
    · intros; rfl
    · intro _ _ h _ _ a; exact (h a).symm
    · intro _ _ _ h k _ _ a; exact (h a).trans (k a)

def Hom (x y : Expr I) := Quotient (Wire.eqv x y)

def Wire.hom (w : Wire I) (hw : w.On x y) : Hom x y :=
  Quotient.mk _ ⟨w,hw⟩
namespace Hom

def rep (f : Hom x y) : Wire I := (Quotient.out f).val

lemma rep_on (f : Hom x y) : f.rep.On x y := (Quotient.out f).property

lemma rep_eq (f : Hom x y) : f.rep.hom f.rep_on = f := Quotient.out_eq _

def eval (a : I → C.Ob) (f : Hom x y) := f.rep.eval a

lemma eval_hom (a : I → C.Ob) (w : Wire I) (hw : w.On x y) :
    (w.hom hw).eval a = w.eval a :=
  Quotient.exact (rep_eq (w.hom hw)) a

lemma ext {f g : Hom x y}
    (h : ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.eval a = g.eval a) :
    f = g := by
  rw [← f.rep_eq, ← g.rep_eq]
  exact Quotient.sound h

@[simp] lemma src_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).src = x.eval a := by rw [eval, Wire.src_eval, f.rep_on.src]

@[simp] lemma tgt_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).tgt = y.eval a := by rw [eval, Wire.tgt_eval, f.rep_on.tgt]

instance : Add (Hom x y) :=
  ⟨fun f g => (f.rep.add g.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨f.rep_on.valid, g.rep_on.valid,
        f.rep_on.src.trans g.rep_on.src.symm, f.rep_on.tgt.trans g.rep_on.tgt.symm⟩,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact f.rep_on.tgt⟩⟩

@[simp] lemma eval_add (a : I → C.Ob) (f g : Hom x y) :
    eval a (f+g) = eval a f + eval a g := by
  change eval a ((f.rep.add g.rep).hom _) = _
  rw [eval_hom, Wire.eval]; rfl

instance : Neg (Hom x y) :=
  ⟨fun f => f.rep.neg.hom
    ⟨by rw [Wire.Valid]; exact f.rep_on.valid,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact f.rep_on.tgt⟩⟩

@[simp] lemma eval_neg (a : I → C.Ob) (f : Hom x y) : eval a (-f) = -(eval a f) := by
  change eval a (f.rep.neg.hom _) = _
  rw [eval_hom, Wire.eval]; rfl

def comp (g : Hom y z) (f : Hom x y) : Hom x z :=
  (g.rep.comp f.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨g.rep_on.valid, f.rep_on.valid,
        f.rep_on.tgt.trans g.rep_on.src.symm⟩,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact g.rep_on.tgt⟩

def mul (f : Hom x y) (g : Hom z u) : Hom (x*z) (y*u) :=
  (f.rep.mul g.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨f.rep_on.valid,g.rep_on.valid⟩,
     by rw [Wire.src, f.rep_on.src, g.rep_on.src],
     by rw [Wire.tgt, f.rep_on.tgt, g.rep_on.tgt]⟩

def id (x : Expr I) : Hom x x :=
  (Wire.id x).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_id (a : I → C.Ob) (x : Expr I) :
    eval a (id x) = (x.eval a).id := by rw [id, eval_hom, Wire.eval]

def zero (x y : Expr I) : Hom x y :=
  (Wire.zero x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_zero (a : I → C.Ob) (x y : Expr I) :
    eval a (zero x y) = (x.eval a).zero (y.eval a) := by rw [zero, eval_hom, Wire.eval]

def fst (x y : Expr I) : Hom ((Sheet.HasPlus.plus x y)) x :=
  (Wire.fst x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_fst (a : I → C.Ob) (x y : Expr I) :
    eval a (fst x y) = (x.eval a).fst (y.eval a) := by rw [fst, eval_hom, Wire.eval]

def snd (x y : Expr I) : Hom ((Sheet.HasPlus.plus x y)) y :=
  (Wire.snd x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_snd (a : I → C.Ob) (x y : Expr I) :
    eval a (snd x y) = (x.eval a).snd (y.eval a) := by rw [snd, eval_hom, Wire.eval]

def inl (x y : Expr I) : Hom x ((Sheet.HasPlus.plus x y)) :=
  (Wire.inl x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_inl (a : I → C.Ob) (x y : Expr I) :
    eval a (inl x y) = (x.eval a).inl (y.eval a) := by rw [inl, eval_hom, Wire.eval]

def inr (x y : Expr I) : Hom y ((Sheet.HasPlus.plus x y)) :=
  (Wire.inr x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_inr (a : I → C.Ob) (x y : Expr I) :
    eval a (inr x y) = (x.eval a).inr (y.eval a) := by rw [inr, eval_hom, Wire.eval]

def swap (x y : Expr I) : Hom (x * y) (y * x) :=
  (Wire.swap x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩

@[simp] lemma eval_swap (a : I → C.Ob) (x y : Expr I) :
    eval a (swap x y) = (x.eval a).swap (y.eval a) := by rw [swap, eval_hom, Wire.eval]

instance : Zero (Hom x y) := ⟨zero x y⟩

@[simp] lemma eval_zero' (a : I → C.Ob) : eval a (0 : Hom x y) = (x.eval a).zero (y.eval a) :=
  eval_zero a x y

@[simp] lemma eval_comp (a : I → C.Ob) (g : Hom y z) (f : Hom x y) :
    eval a (g.comp f) = (Sheet.Arr.comp (eval a g) (eval a f)) := by rw [comp, eval_hom, Wire.eval]; rfl

@[simp] lemma eval_mul (a : I → C.Ob) (f : Hom x y) (g : Hom z u) :
    eval a (f.mul g) = eval a f * eval a g := by rw [mul, eval_hom, Wire.eval]; rfl

instance : AddCommGroup (Hom x y) := {
  nsmul := nsmulRec
  zsmul := zsmulRec
  , add_assoc f g h := by apply ext; intros; simp; apply Arr.add_assoc_of <;> simp
  , add_zero f := by apply ext; intros; simp [Arr.add_zero_arr]
  zero_add f := by
    apply ext; intros; simp; rw [Arr.add_comm_of, Arr.add_zero_arr]; simp
  , add_comm f g := by apply ext; intros; simp; apply Arr.add_comm_of; simp
  neg_add_cancel f := by
    apply ext; intros; simp; rw [Arr.add_comm_of, Arr.add_neg_arr] <;> simp
}

abbrev pad (I : Type 1) : Builder.Preadd (Expr I) Hom where
  id := id
  comp := comp
  plus := ((Sheet.HasPlus.plus · ·))
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp f := by apply ext; intros; simp
  comp_id f := by apply ext; intros; simp
  comp_assoc f g h := by apply ext; intros; simp; rfl
  comp_add h f g := by apply ext; intros; simp; apply Arr.comp_add; simp
  sumComp f g h := by apply ext; intros; simp; apply Arr.add_comp; simp
  fst_inl x y := by apply ext; intros; simp
  fst_inr x y := by apply ext; intros; simp
  snd_inl x y := by apply ext; intros; simp
  snd_inr x y := by apply ext; intros; simp
  biprod x y := by
    apply ext; intros
    simp
    apply Arr.ext
    · rfl
    · rfl
    · intro z
      rw [Arr.add_apply]
      · exact Ob.zip_fst_sndP _ _ _
      · exact ⟨rfl,rfl⟩

@[simp] lemma eval_transport (a : I → C.Ob) (h : x = y) :
    eval a ((pad I).transport h) = (x.eval a).id := by
  cases h
  exact eval_id ..

@[simp] lemma eval_pad_comp (a : I → C.Ob) (g : Hom y z) (f : Hom x y) :
    eval a ((pad I).comp g f) = (Sheet.Arr.comp (eval a g) (eval a f)) := eval_comp ..

@[simp] lemma eval_pad_id (a : I → C.Ob) (x : Expr I) :
    eval a ((pad I).id x) = (x.eval a).id := eval_id ..
end Hom

abbrev studio (I : Type 1) : Studio where
  Obj := Expr I
  Hom := Hom
  toPreadd := Hom.pad I
  zero := 0
  tensor := Hom.mul
  braid := Hom.swap
  id_zero := by
    apply Hom.ext; intros; simp
    refine Arr.ext rfl rfl fun z => ?_
    simpa using (Ob.id 0).apply_mem z
  tensor_id x y := by apply Hom.ext; intros; simp [Ob.id_mul]
  tensor_comp f g h k := by
    apply Hom.ext; intros; simp; rw [Arr.comp_mul_comp] <;> simp
  tensor_add f g h := by apply Hom.ext; intros; simp; rw [Arr.mul_add_arr]; simp
  tensor_one f := by apply Hom.ext; intros; simp [Ob.id_one]
  one_tensor f := by apply Hom.ext; intros; simp [Ob.id_one]
  tensor_assoc f g h := by apply Hom.ext; intros; simp [mul_assoc]
  braid_braid x y := by apply Hom.ext; intros; simp
  braid_nat f g := by apply Hom.ext; intros; simp; apply Ob.swap_nat_on <;> simp
  braid_mul x y z := by
    apply Hom.ext; intros
    simp [mul_assoc]
    exact Tensor.braid_mul ..
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
end
end
end

-- Hub.Compare.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {I : Type 1} {W V : Coh}

structure Anchors (W : Coh) (I : Type 1) where
  val : I → W.C.Ob
  ok (i) : W.Bundle (val i)
namespace Anchors
variable (A : W.Anchors I) {x y : Expr I}

abbrev bun (x : Expr I) : W.C.Ob := x.eval A.val

abbrev host (x : Expr I) : W.G.Ob := W.η.ob (A.bun x)

abbrev top (x : Expr I) : W.G.Cut := (A.host x).full

abbrev arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : W.G.Arr := W.η.arr (f.eval A.val)

def Covers : Prop :=
  ∀ ⦃X⦄, W.Bundle X → ∃ x f, ((Sheet.Arr.On f (A.bun x) X)) ∧ f.Iso
end Anchors

structure Comparison (A : W.Anchors I) (B : V.Anchors I) where
  cut : Expr I → W.G.Cut → V.G.Cut
  le {x U} : U ≤ A.top x → cut x U ≤ B.top x
  top (x) : cut x (A.top x) = B.top x
  bot (x) : cut x ⊥ = ⊥
  inf {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊓ V) = cut x U ⊓ cut x V
  sup {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊔ V) = cut x U ⊔ cut x V
  map {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) {U} : U ≤ A.top x →
    cut y ((A.arr f).map U) = (B.arr f).map (cut x U)
  comap {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) {U} : U ≤ A.top y →
    cut x ((A.arr f).comap U) = (B.arr f).comap (cut y U)
  right {x U} (y) : U ≤ A.top x →
    cut (x * y) (U * A.top y) = cut x U * B.top y
  len_cut {x U} : U ≤ A.top x → len (cut x U) = len U
  reg {x U} : W.Reg (A.bun x) U → V.Reg (B.bun x) (cut x U)
  deg {x U} : W.Reg (A.bun x) U →
    V.deg (B.bun x) (cut x U) = W.deg (A.bun x) U
variable {A : W.Anchors I} {B : V.Anchors I}

structure Comparison.Via [W.Strict] [V.Strict] (P : Comparison A B) (F : W.Map V) where
  iso : Expr I → V.C.Arr
  on (x) : (Sheet.Arr.On (iso x) (F.c.ob (A.bun x)) (B.bun x))
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (iso x) (iso y))
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x →
    (V.η.arr (iso x)).map (F.g.cut U) = P.cut x U

def Comparison.Deep (P : Comparison A B) : Prop :=
  ∀ x {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ A.top x) →
    (V.D (B.bun x)).P (p.map (P.cut x)) t = (W.D (A.bun x)).P p t

class ComparisonTheory : Prop where
  extend {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers → ∃ F : W.Map V, Nonempty (P.Via F)
  strong {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers → P.Deep → ∃ F : W.Strong V, Nonempty (P.Via F.toMap)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Carpet.Render.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio}

structure Render (P : Carpet S) (G : Sheet) [G.Tensor] [G.Rectangle] [G.Length] where
  Link : S.Obj → Type 1
  ob {A} : Link A → G.Ob
  arr {A B} : Link A → Link B → S.Hom A B → G.Arr
  cut {A} : Link A → P.Cut A → G.Cut
  pick (A) : Link A
  zero : Link S.zero
  one : Link 1
  plus {A B} : Link A → Link B → Link (S.plus A B)
  mul {A B} : Link A → Link B → Link (A * B)
  ob_zero : ob zero = 0
  ob_one : ob one = 1
  ob_plus {A B} (l : Link A) (m : Link B) : ob (plus l m) = (Sheet.HasPlus.plus (ob l) (ob m))
  ob_mul {A B} (l : Link A) (m : Link B) : ob (mul l m) = ob l * ob m
  ext_link {A} {l m : Link A} : arr l m (S.id A) = (ob l).id → l = m
  lift_iso {A} (l : Link A) (g : G.Arr) :
    g.Iso → g.src = ob l → ∃ m, arr l m (S.id A) = g
  arr_on {A B} (l : Link A) (m : Link B) (f) :
    (Sheet.Arr.On (arr l m f) (ob l) (ob m))
  arr_id {A} (l : Link A) : arr l l (S.id A) = (ob l).id
  arr_comp {A B C} (m : Link B) (l : Link A) (n : Link C)
      (g : S.Hom B C) (f : S.Hom A B) :
    arr l n (S.comp g f) = (Sheet.Arr.comp (arr m n g) (arr l m f))
  arr_add {A B} (l : Link A) (m : Link B) (f g) :
    arr l m (f + g) = arr l m f + arr l m g
  arr_inl {A B} (l : Link A) (m : Link B) :
    arr l (plus l m) (S.inl A B) = (ob l).inl (ob m)
  arr_inr {A B} (l : Link A) (m : Link B) :
    arr m (plus l m) (S.inr A B) = (ob l).inr (ob m)
  arr_tensor {A B C D} (l : Link A) (m : Link B) (n : Link C) (p : Link D) (f g) :
    arr (mul l m) (mul n p) (S.tensor f g) = arr l n f * arr m p g
  arr_braid {A B} (l : Link A) (m : Link B) :
    arr (mul l m) (mul m l) (S.braid A B) = (ob l).swap (ob m)
  coherence_one_mul {A} (l : Link A) :
    arr (mul one l) l (S.transport (one_mul A)) = (ob l).id
  coherence_mul_one {A} (l : Link A) :
    arr (mul l one) l (S.transport (mul_one A)) = (ob l).id
  coherence_mul_assoc {A B C} (l : Link A) (m : Link B) (n : Link C) :
    arr (mul (mul l m) n) (mul l (mul m n)) (S.transport (mul_assoc A B C)) =
      (ob l * ob m * ob n).id
  cut_top {A} (l : Link A) : cut l ⊤ = (ob l).full
  cut_le_cut {A} (l : Link A) (x y) : cut l x ≤ cut l y ↔ x ≤ y
  cut_surj {A} (l : Link A) {u} : u ≤ (ob l).full → ∃ x, cut l x = u
  len_cut {A} (l : Link A) (x) : len (cut l x) = len x
  cut_map {A B} (l : Link A) (m : Link B) (f : S.Hom A B) (x) :
    cut m (P.map f x) = (arr l m f).map (cut l x)
  cut_box {A B} (l : Link A) (m : Link B) (x y) :
    cut (mul l m) (P.box x y) = cut l x * cut m y
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Standard.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
namespace Studio
variable (S : Studio)

def flip (A B) : S.Hom (S.plus A B) (S.plus B A) :=
  S.copair (S.inr B A) (S.inl B A)

def plusAssoc (A B C) : S.Hom (S.plus (S.plus A B) C) (S.plus A (S.plus B C)) :=
  S.copair
    (S.copair (S.inl _ _) (S.comp (S.inr _ _) (S.inl _ _)))
    (S.comp (S.inr _ _) (S.inr _ _))

def tailFlip (A B C) : S.Hom (S.plus A (S.plus B C)) (S.plus A (S.plus C B)) :=
  S.plusMap (S.id A) (S.flip B C)

def disLeft (A B C) : S.Hom (S.plus (A * B) (A * C)) (A * S.plus B C) :=
  S.copair (S.whisker A (S.inl B C)) (S.whisker A (S.inr B C))

def disRight (A B C) : S.Hom (S.plus (A * C) (B * C)) (S.plus A B * C) :=
  S.copair (S.tensor (S.inl A B) (S.id C)) (S.tensor (S.inr A B) (S.id C))
end Studio
namespace Carpet
variable {S : Studio} (P : Carpet S)

structure Integral {A B} (f : S.Hom A B) : Prop where
  reg : P.Reg (P.graph f)
  le : P.total A ≤ P.deg (P.graph f)

structure Standard : Prop where
  id (A) : P.Integral (S.id A)
  flip (A B) : P.Integral (S.flip A B)
  plusAssoc (A B C) : P.Integral (S.plusAssoc A B C)
  tailFlip (A B C) : P.Integral (S.tailFlip A B C)
  braid (A B) : P.Integral (S.braid A B)
  disLeft (A B C) : P.Integral (S.disLeft A B C)
  disRight (A B C) : P.Integral (S.disRight A B C)

structure Ready : Prop extends P.Pure, P.Grid, P.Standard where
  split (A B) : P.Split (S.inl A B) (S.inr A B)
  dense (A) : Dense {x : P.Cut A | P.Reg x}
end Carpet
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Carpet.Realization.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet
variable {S : Studio}

structure Realization (P : Carpet S) (W : Coh) extends Render P W.G where
  bun {A} : Link A → W.C.Ob
  bundle {A} (l : Link A) : W.Bundle (bun l)
  eta {A} (l : Link A) : W.η.ob (bun l) = ob l
  bun_zero : bun zero = 0
  bun_one : bun one = 1
  bun_plus {A B} (l : Link A) (m : Link B) : bun (plus l m) = (Sheet.HasPlus.plus (bun l) (bun m))
  bun_mul {A B} (l : Link A) (m : Link B) : bun (mul l m) = bun l * bun m
  d {A} (l : Link A) : W.d (bun l) = P.total A
  reg {A} (l : Link A) (x) : W.Reg (bun l) (cut l x) ↔ P.Reg x
  deg {A} (l : Link A) {x} : P.Reg x → W.deg (bun l) (cut l x) = P.deg x
  integral {A B} (l : Link A) (m : Link B) (f) :
    W.Integral (bun l) (bun m) (arr l m f) ↔ P.Integral f
variable {P : Carpet S}

def Render.Generated {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (R : P.Render G) : Prop :=
  ∀ X : G.Ob, ∃ A, ∃ (l : R.Link A), ∃ lo hi f, lo ≤ hi ∧ hi ≤ (R.ob l).full ∧
    ((Sheet.Arr.On f ((R.ob l).cell lo hi) X)) ∧ f.Iso

def Realization.Spans {W : Coh} (R : P.Realization W) : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, ∃ (l : R.Link A) (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧
    ((Sheet.Arr.On i K (R.bun l))) ∧ i.Mono ∧ W.Saturated (R.bun l) i.im ∧
    ((Sheet.Arr.On p K B)) ∧ p.Epi

class RealizationTheory : Prop where
  realize {S : Studio} {P : Carpet S} : P.Ready →
    ∃ (W : Coh) (_ : W.Strict), W.Metric ∧ W.Dense ∧ W.Trimmed ∧ W.G.FreeShape ∧
      (P.Upper → W.TensorCompat) ∧ ∃ R : P.Realization W, R.Generated ∧ R.Spans
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- Hub.Expr.API.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom
open Sheet
variable {I : Type 1} {x y z u : Expr I}

lemma induction
    {motive : (x y : Expr I) → Hom x y → Prop}
    (id : ∀ x, motive x x (.id x))
    (zero : ∀ x y, motive x y 0)
    (fst : ∀ x y, motive _ _ (.fst x y))
    (snd : ∀ x y, motive _ _ (.snd x y))
    (inl : ∀ x y, motive _ _ (.inl x y))
    (inr : ∀ x y, motive _ _ (.inr x y))
    (swap : ∀ x y, motive _ _ (.swap x y))
    (add : ∀ {x y} (f g : Hom x y), motive x y f → motive x y g → motive x y (f+g))
    (neg : ∀ {x y} (f : Hom x y), motive x y f → motive x y (-f))
    (comp : ∀ {x y z} (g : Hom y z) (f : Hom x y),
      motive y z g → motive x y f → motive x z (g.comp f))
    (mul : ∀ {x y z u} (f : Hom x y) (g : Hom z u),
      motive x y f → motive z u g → motive _ _ (f.mul g))
    {x y} (f : Hom x y) : motive x y f := by
  have repl {x y} {g f : Hom x y} (h : motive _ _ f) (e : g = f) : motive x y g := e.symm ▸ h
  suffices main : ∀ (w : Wire I) {x y} (h : w.On x y), motive x y (w.hom h) by
    rw [← f.rep_eq]; apply main
  intro w
  induction w <;> rintro _ _ ⟨h,rfl,rfl⟩
  case id => exact id _
  case zero => exact zero _ _
  case fst => exact fst _ _
  case snd => exact snd _ _
  case inl => exact inl _ _
  case inr => exact inr _ _
  case swap => exact swap _ _
  case add f g ih ig =>
    rw [Wire.Valid] at h
    have hf : f.On f.src f.tgt := ⟨h.1,rfl,rfl⟩
    have hg : g.On f.src f.tgt := ⟨h.2.1,h.2.2.1.symm,h.2.2.2.symm⟩
    dsimp only [Wire.src, Wire.tgt]
    refine repl (add _ _ (ih hf) (ig hg)) ?_
    apply Hom.ext; intros; erw [eval_hom]; simp [eval_hom, Wire.eval]
  case neg f ih =>
    rw [Wire.Valid] at h
    dsimp only [Wire.src, Wire.tgt]
    refine repl (neg _ (ih ⟨h,rfl,rfl⟩)) ?_
    apply Hom.ext; intros; erw [eval_hom]; simp [eval_hom, Wire.eval]
  case comp g f ig ih =>
    rw [Wire.Valid] at h
    dsimp only [Wire.src, Wire.tgt]
    refine repl (comp _ _ (ig ⟨h.1,rfl,rfl⟩) (ih ⟨h.2.1,rfl,h.2.2⟩)) ?_
    apply Hom.ext; intros; erw [eval_hom]; simp [eval_hom, Wire.eval]
  case mul f g ih ig =>
    rw [Wire.Valid] at h
    dsimp only [Wire.src, Wire.tgt]
    refine repl (mul _ _ (ih ⟨h.1,rfl,rfl⟩) (ig ⟨h.2,rfl,rfl⟩)) ?_
    apply Hom.ext; intros; erw [eval_hom]; simp [eval_hom, Wire.eval]
variable {C : Sheet} [C.Tensor] (a : I → C.Ob)

@[simp] lemma eval_pair (f : Hom x y) (g : Hom x z) :
    eval a ((pad I).pair f g) = (eval a f).pair (eval a g) := by
  simp [Builder.Preadd.pair, Arr.pair]

@[simp] lemma eval_copair (f : Hom x z) (g : Hom y z) :
    eval a ((pad I).copair f g) = (eval a f).copair (eval a g) := by
  simp [Builder.Preadd.copair, Arr.copair]

@[simp] lemma eval_plusMap (f : Hom x y) (g : Hom z u) :
    eval a ((pad I).plusMap f g) = (Sheet.HasPlus.plus (eval a f) (eval a g)) := by
  change _ = ((Sheet.Arr.comp ((eval a f)) ((eval a f).src.fst (eval a g).src))).pair
    ((Sheet.Arr.comp ((eval a g)) ((eval a f).src.snd (eval a g).src)))
  simp [Builder.Preadd.plusMap]

@[simp] lemma eval_whisker (f : Hom y z) :
    eval a ((studio I).whisker x f) = (x.eval a).id * eval a f := by
  simp [Studio.whisker]

lemma on_eval (f : Hom x y) : (Sheet.Arr.On (eval a f) (x.eval a) (y.eval a)) :=
  ⟨src_eval .., tgt_eval ..⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
open Sheet
variable {I J K : Type 1} {α : Type 1} [Zero α] [HasPlus α] [Monoid α]

def Expr.rename (f : I → J) (x : Expr I) : Expr J :=
  x.eval (fun i => .atom (f i))
namespace Expr
variable (f : I → J)

@[simp] lemma rename_atom (i : I) : rename f (atom i) = atom (f i) := rfl

@[simp] lemma rename_zero : rename f 0 = 0 := rfl

@[simp] lemma rename_one : rename f 1 = 1 := rfl

@[simp] lemma rename_plus (x y : Expr I) :
    rename f ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (x.rename f) (y.rename f)) := eval_plus ..

@[simp] lemma rename_mul (x y : Expr I) :
    rename f (x * y) = x.rename f * y.rename f := eval_mul ..

@[simp] lemma eval_rename (a : J → α) (x : Expr I) :
    (x.rename f).eval a = x.eval (a ∘ f) := eval_eval ..

@[simp] lemma rename_rename (g : J → K) (x : Expr I) :
    (x.rename f).rename g = x.rename (g ∘ f) := eval_rename ..

@[simp] lemma rename_id (x : Expr I) : x.rename id = x := eval_self ..

lemma eval_support (x : Expr I) :
    ∃ s : Finset I, ∀ {A : Type 1} [Zero A] [HasPlus A] [Monoid A]
      {f g : I → A}, Set.EqOn f g s → x.eval f = x.eval g := by
  classical
  induction x using Expr.induction with
  | atom i => exact ⟨{i}, by intros A _ _ _ f g h; exact h (Finset.mem_singleton_self _)⟩
  | zero | one => exact ⟨∅, by intros; rfl⟩
  | plus x y ih ig | mul x y ih ig =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ig
    refine ⟨s ∪ t, ?_⟩
    intro A _ _ _ f g h
    simp [hs (f:=f) (g:=g) (fun _ hx => h (Finset.mem_union_left t hx)),
      ht (f:=f) (g:=g) (fun _ hx => h (Finset.mem_union_right s hx))]

lemma rename_support (x : Expr I) :
    ∃ s : Finset I, ∀ {J : Type 1} {f g : I → J},
      Set.EqOn f g s → x.rename f = x.rename g := by
  obtain ⟨s,h⟩ := x.eval_support
  refine ⟨s, ?_⟩
  intro J f g e
  exact h (fun _ i => congrArg atom (e i))
end Expr
namespace Wire
variable (f : I → J)

def rename : Wire I → Wire J
  | .id x => .id (x.rename f)
  | .zero x y => .zero (x.rename f) (y.rename f)
  | .fst x y => .fst (x.rename f) (y.rename f)
  | .snd x y => .snd (x.rename f) (y.rename f)
  | .inl x y => .inl (x.rename f) (y.rename f)
  | .inr x y => .inr (x.rename f) (y.rename f)
  | .swap x y => .swap (x.rename f) (y.rename f)
  | .neg x => .neg (rename x)
  | .add x y => .add (rename x) (rename y)
  | .comp x y => .comp (rename x) (rename y)
  | .mul x y => .mul (rename x) (rename y)

@[simp] lemma rename_rename (g : J → K) (x : Wire I) :
    (x.rename f).rename g = x.rename (g ∘ f) := by
  induction x <;> simp [rename, *]

@[simp] lemma rename_id (x : Wire I) : x.rename (fun x => x) = x := by
  have eq (y : Expr I) : y.rename (fun i => i) = y := Expr.rename_id y
  induction x <;> simp [rename, *]

@[simp] lemma src_rename (x : Wire I) : (x.rename f).src = x.src.rename f := by
  induction x <;> simp [src, rename, *]

@[simp] lemma tgt_rename (x : Wire I) : (x.rename f).tgt = x.tgt.rename f := by
  induction x <;> simp [tgt, rename, *]

lemma Valid.rename {x : Wire I} (h : x.Valid) : (x.rename f).Valid := by
  induction x <;> simp only [Wire.rename, Valid, src_rename, tgt_rename] at *
  case add ih ig =>
    exact ⟨ih h.1, ig h.2.1, congrArg _ h.2.2.1, congrArg _ h.2.2.2⟩
  case neg ih => exact ih h
  case comp ih ig => exact ⟨ih h.1, ig h.2.1, congrArg _ h.2.2⟩
  case mul ih ig => exact ⟨ih h.1, ig h.2⟩

@[simp] lemma eval_rename {C : Sheet} [C.Tensor] (a : J → C.Ob) (x : Wire I) :
    (x.rename f).eval a = x.eval (a ∘ f) := by
  induction x <;> simp [rename, eval, *]

lemma rename_support (x : Wire I) :
    ∃ s : Finset I, ∀ {J : Type 1} {f g : I → J},
      Set.EqOn f g s → x.rename f = x.rename g := by
  classical
  induction x with
  | id x =>
    obtain ⟨s,h⟩ := x.rename_support
    exact ⟨s, fun e => by simp [rename, h e]⟩
  | neg x ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s, fun e => by simp [rename, h e]⟩
  | zero x y | fst x y | snd x y | inl x y | inr x y | swap x y =>
    obtain ⟨s,h⟩ := x.rename_support
    obtain ⟨t,k⟩ := y.rename_support
    refine ⟨s ∪ t, ?_⟩
    intro J f g e
    rw [Finset.coe_union, Set.eqOn_union] at e
    simp [rename, h e.1, k e.2]
  | add x y ih ig | comp x y ih ig | mul x y ih ig =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,k⟩ := ig
    refine ⟨s ∪ t, ?_⟩
    intro J f g e
    rw [Finset.coe_union, Set.eqOn_union] at e
    simp [rename, h e.1, k e.2]
end Wire
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
end
end
end

-- Hub.Compare.Anchors.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {x y : Expr I}
namespace Sheet.Map
variable {C D : Sheet} [C.Tensor] [D.Tensor] {F : C.Map D} [F.Sym]
namespace Link
variable (L : I → F.Link) {a : I → C.Ob} {b : I → D.Ob}

lemma src_eval (h : ∀ i, (L i).src = a i) (x : Expr I) :
    (x.eval L).src = x.eval a := by
  induction x using Expr.induction <;> simp [*]

lemma tgt_eval (h : ∀ i, (L i).tgt = b i) (x : Expr I) :
    (x.eval L).tgt = x.eval b := by
  induction x using Expr.induction <;> simp [*]

lemma arr_eval (h : ∀ i, (L i).src = a i) (k : ∀ i, (L i).tgt = b i)
    (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    (x.eval L).arr (y.eval L) (f.eval a) = f.eval b := by
  have ok {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
      (Sheet.Arr.On (f.eval a) ((x.eval L).src) ((y.eval L).src)) := by
    simp [src_eval L h]
  induction f using Log.Hom.induction with
  | id | zero | fst | snd | inl | inr | swap =>
    simp [← src_eval L h, ← tgt_eval L k, arr_swap]
  | add f g ih ig => rw [Hom.eval_add, Hom.eval_add, arr_add _ _ (ok f) (ok g), ih, ig]
  | neg f ih => rw [Hom.eval_neg, Hom.eval_neg, arr_neg _ _ (ok f), ih]
  | comp g f ig ih => rw [Hom.eval_comp, Hom.eval_comp, arr_comp _ _ _ (ok f) (ok g), ig, ih]
  | mul f g ih ig =>
    rw [Hom.eval_mul, Hom.eval_mul, Expr.eval_mul, Expr.eval_mul,
      arr_mul _ _ _ _ (ok f) (ok g), ih, ig]
end Link
section Strict
variable (F) [F.Total] [F.StrictAdd] [F.StrictMul]

lemma link_eval (a : I → C.Ob) (x : Expr I) :
    F.link (x.eval a) = x.eval (F.link ∘ a) := by
  induction x using Expr.induction <;> simp [*, link_zero, link_one, link_plus, link_mul, dom_all]

lemma ob_eval (a : I → C.Ob) (x : Expr I) :
    F.ob (x.eval a) = x.eval (F.ob ∘ a) := by
  rw [← F.tgt_link (F.dom_all (x.eval a)), F.link_eval]
  exact Link.tgt_eval _ (fun i => F.tgt_link (F.dom_all (a i))) x

lemma arr_eval (a : I → C.Ob) (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    F.arr (f.eval a) = f.eval (F.ob ∘ a) := by
  rw [← F.link_arr (f.on_eval a) (F.dom_all _) (F.dom_all _), F.link_eval, F.link_eval]
  exact Link.arr_eval _
    (fun i => F.src_link (F.dom_all (a i))) (fun i => F.tgt_link (F.dom_all (a i))) f

lemma arr_eval_wire (a : I → C.Ob) {f : Wire I} (h : f.Valid) :
    F.arr (f.eval a) = f.eval (F.ob ∘ a) := by
  simpa [Hom.eval_hom] using F.arr_eval a (f.hom ⟨h,rfl,rfl⟩)
end Strict
end Sheet.Map
namespace Coh.Anchors
variable {W V : Coh} (A : W.Anchors I)

lemma bundle (x : Expr I) : W.Bundle (A.bun x) := by
  induction x using Expr.induction with
  | atom i => exact A.ok i
  | zero => exact W.bundle_zero
  | one => exact W.bundle_one
  | plus x y hx hy => simpa [bun] using hx.plus hy
  | mul x y hx hy => simpa [bun] using hx.mul hy

lemma bun_atom (i : I) : A.bun (.atom i) = A.val i := rfl

lemma bun_zero : A.bun 0 = 0 := rfl

lemma bun_one : A.bun 1 = 1 := rfl

lemma bun_plus (x y) : A.bun ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (A.bun x) (A.bun y)) := Expr.eval_plus ..

lemma bun_mul (x y) : A.bun (x * y) = A.bun x * A.bun y := Expr.eval_mul ..

lemma src_arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : (A.arr f).src = A.host x := by
  simp [arr, host, bun]

lemma tgt_arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : (A.arr f).tgt = A.host y := by
  simp [arr, host, bun]

lemma on_arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : (Sheet.Arr.On (A.arr f) (A.host x) (A.host y)) :=
  ⟨A.src_arr _, A.tgt_arr _⟩

lemma integral (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : W.Integral (A.bun x) (A.bun y) (A.arr f) :=
  ⟨A.bundle x, A.bundle y, A.on_arr _, _, f.on_eval _, rfl⟩

lemma map_le (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) (U) : (A.arr f).map U ≤ A.top y := by
  rw [top, ← A.tgt_arr f]; exact Arr.map_le_full ..

lemma comap_le (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) (U) : (A.arr f).comap U ≤ A.top x := by
  rw [top, ← A.src_arr f]; exact Arr.comap_le_full ..

abbrev fiber : I → W.G.Ob := W.η.ob ∘ A.val
variable [W.Strict]

lemma host_eq (x : Expr I) : A.host x = x.eval A.fiber := W.η.ob_eval ..

lemma arr_eq (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : A.arr f = f.eval A.fiber := W.η.arr_eval ..

lemma host_zero : A.host 0 = 0 := A.host_eq _

lemma host_one : A.host 1 = 1 := A.host_eq _

lemma host_plus (x y) : A.host ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (A.host x) (A.host y)) := by simp [host_eq]

lemma host_mul (x y) : A.host (x * y) = A.host x * A.host y := by simp [host_eq]

lemma mul_le {U V} (h : U ≤ A.top x) (k : V ≤ A.top y) : U * V ≤ A.top (x * y) := by
  rw [top, host_mul]
  exact Cut.mul_le_full h k
variable [V.Strict]

def image (F : W.Map V) : V.Anchors I where
  val := F.c.ob ∘ A.val
  ok i := F.bundle (A.ok i)
variable (F : W.Map V)

lemma image_bun (x) : (A.image F).bun x = F.c.ob (A.bun x) := (F.c.ob_eval ..).symm

lemma image_host (x) : (A.image F).host x = F.g.ob (A.host x) := by
  rw [host, A.image_bun, F.eta_ob]

lemma image_arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : (A.image F).arr f = F.g.arr (A.arr f) := by
  change V.η.arr (f.eval (F.c.ob ∘ A.val)) = _
  rw [← F.c.arr_eval, F.eta_arr]

lemma image_top (x) : (A.image F).top x = F.g.cut (A.top x) := by
  rw [top, A.image_host, top, F.g.cut_full (F.g.dom_all _)]
end Coh.Anchors
namespace Sheet.Map.Link
variable {C D : Sheet} [C.Tensor] [D.Tensor] {F : C.Map D}

omit [C.Tensor] [D.Tensor] in
lemma plus_iso_strict [F.StrictAdd] (l m : F.Link) :
    ((Sheet.HasPlus.plus l m)).iso = (Sheet.HasPlus.plus l.iso m.iso) := by
  (focus (rewrite [iso_plus, F.addator_eq_id, Arr.comp_id]; rotate_left; exact Eq.trans (Arr.src_plusP l.iso m.iso) (Eq.trans (congrArg (fun x => HasPlus.plus x m.iso.src) (src_iso l)) (congrArg (fun x => HasPlus.plus (F.ob l.src) x) (src_iso m))); exact l.dom; exact m.dom; try with_reducible rfl))

lemma mul_iso_strict [F.Sym] [F.StrictMul] (l m : F.Link) :
    (l * m).iso = l.iso * m.iso := by
  (focus (rewrite [iso_mul, F.split_id, Arr.comp_id]; rotate_left; exact Eq.trans (Arr.src_mul l.iso m.iso) (Eq.trans (congrArg (fun x => x * m.iso.src) (src_iso l)) (congrArg (fun x => F.ob l.src * x) (src_iso m))); exact l.dom; exact m.dom; try with_reducible rfl))
end Sheet.Map.Link
namespace Coh.Comparison
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W V : Coh} {A : W.Anchors I} {B : V.Anchors I}
namespace Via
variable [W.Strict] [V.Strict] {F : W.Map V} {P : Comparison A B} (v : P.Via F)

def link (x : Expr I) : F.g.Link where
  src := A.host x
  tgt := B.host x
  dom := F.g.dom_all _
  iso := V.η.arr (v.iso x)
  iso_on := by
    rw [Anchors.host, ← F.eta_ob]
    simp [(v.on x).src,(v.on x).tgt, Anchors.host]
  isIso := by have := v.isIso x; exact Map.iso_arr V.η this (Map.dom_all V.η (v.iso x).src)

@[simp] lemma link_src (x) : (v.link x).src = A.host x := rfl

@[simp] lemma link_tgt (x) : (v.link x).tgt = B.host x := rfl

lemma link_iso (x) : (v.link x).iso = V.η.arr (v.iso x) := rfl
open Sheet.Map

lemma link_zero : v.link 0 = 0 :=
  Link.eq_zero A.host_zero B.host_zero

lemma link_one : v.link 1 = 1 := by
  apply Link.ext A.host_one
  rw [link_iso, v.one, V.η.arr_one, Link.iso_one, F.g.unit_eq_one]

lemma link_plus (x y) : v.link ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (v.link x) (v.link y)) := by
  apply Link.ext (A.host_plus x y)
  (focus (rewrite [Link.plus_iso_strict, link_iso, link_iso, link_iso, v.plus, V.η.arr_plusP]; rotate_left; exact dom_all V.η (v.iso x).src; exact dom_all V.η (v.iso x).tgt; exact dom_all V.η (v.iso y).src; exact dom_all V.η (v.iso y).tgt; try with_reducible rfl))

lemma link_mul (x y) : v.link (x * y) = v.link x * v.link y := by
  apply Link.ext (A.host_mul x y)
  (focus (rewrite [Link.mul_iso_strict, link_iso, link_iso, link_iso, v.mul, V.η.arr_mul]; rotate_left; exact dom_all V.η (v.iso x).src; exact dom_all V.η (v.iso x).tgt; exact dom_all V.η (v.iso y).src; exact dom_all V.η (v.iso y).tgt; try with_reducible rfl))

lemma link_eval (x) : v.link x = x.eval (v.link ∘ Expr.atom) := by
  induction x using Expr.induction <;> simp [*, link_zero, link_one, link_plus, link_mul]

lemma link_cut {U} (h : U ≤ A.top x) : (v.link x).cut U = P.cut x U := by
  rw [(v.link x).cut_eq h]
  exact v.cut h

lemma link_arr (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    (v.link x).arr (v.link y) (A.arr f) = B.arr f := by
  rw [v.link_eval, v.link_eval y, A.arr_eq, B.arr_eq]
  exact Link.arr_eval _ (fun _ => rfl) (fun _ => rfl) f
end Via
variable (P : Comparison A B) {U U' : W.G.Cut}

lemma gap_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    gap (P.cut x U) (P.cut x U') = gap U U' := by
  rw [gap_eq, gap_eq, ← P.inf h h', P.len_cut h, P.len_cut (inf_le_left.trans h)]

lemma dist_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    dist (P.cut x U) (P.cut x U') = dist U U' := by
  rw [Cut.dist_eq, Cut.dist_eq, d1, d1, P.gap_cut h h', P.gap_cut h' h]

lemma inj (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    P.cut x U = P.cut x U' ↔ U = U' := by
  rw [← dist_eq_zero, P.dist_cut h h', dist_eq_zero]

lemma cut_le_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    P.cut x U ≤ P.cut x U' ↔ U ≤ U' := by
  rw [← sup_eq_right, ← P.sup h h', P.inj (sup_le h h') h', sup_eq_right]

include P in
lemma rk (x) : (B.host x).rk = (A.host x).rk := by
  change len (B.top x) = len (A.top x)
  rw [← P.top, P.len_cut le_rfl]
variable [W.Strict] [V.Strict]

lemma left (x) (h : U ≤ A.top y) :
    P.cut (x*y) (A.top x * U) = B.top x * P.cut y U := by
  have a := P.map (.swap y x) (A.mul_le h le_rfl)
  have ea : A.arr (.swap y x) = (A.host y).swap (A.host x) := by
    simp [A.arr_eq, A.host_eq]
  have eb : B.arr (.swap y x) = (B.host y).swap (B.host x) := by
    simp [B.arr_eq, B.host_eq]
  rwa [P.right x h, ea, eb, Ob.map_swap_mul h le_rfl, Ob.map_swap_mul (P.le h) le_rfl] at a

lemma tensor (h : U ≤ A.top x) (h' : U' ≤ A.top y) :
    P.cut (x*y) (U * U') = P.cut x U * P.cut y U' := by
  have a := P.inf (A.mul_le (y:=y) h le_rfl) (A.mul_le le_rfl h')
  rwa [P.right y h, P.left x h', Cut.exchange h h', Cut.exchange (P.le h) (P.le h')] at a
end Coh.Comparison
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Split.Return.Mirror.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict] {B : W.C.Ob}
variable (R : Retention B) (A : W.Anchors I) (F : W.Map V)
namespace Mirror

abbrev image (x : Expr I) : V.C.Ob := F.c.ob (A.bun x)

abbrev fiber (x : Expr I) : V.G.Ob := F.g.ob (A.host x)

abbrev limitCut (x : Expr I) : V.G.Cut := (fiber A F x).full
end Mirror
open Mirror

structure Mirror where
  cut : Expr I → V.G.Cut → W.G.Cut
  limit {x u} : u ≤ limitCut A F x → cut x u ≤ (A.host x * gen B).full
  inf {x u v} : u ≤ limitCut A F x → v ≤ limitCut A F x →
    cut x (u ⊓ v) = cut x u ⊓ cut x v
  sup {x u v} : u ≤ limitCut A F x → v ≤ limitCut A F x →
    cut x (u ⊔ v) = cut x u ⊔ cut x v
  len_cut {x u} : u ≤ limitCut A F x → len (cut x u) = len u
  keep {x u} : V.Reg (image A F x) u → R.Keep (A.bun x) (cut x u)
  surj {x w} : R.Keep (A.bun x) w → ∃ u, V.Reg (image A F x) u ∧ cut x u = w
  deg {x u} : V.Reg (image A F x) u →
    V.deg (image A F x) u = W.deg (A.bun x * B) (cut x u)
  left {y u} (x) : u ≤ limitCut A F y →
    cut (x*y) (limitCut A F x * u) = A.top x * cut y u
  right {x u} (y) : u ≤ limitCut A F x →
    cut (x*y) (u * limitCut A F y) = gcyl B (A.bun x) (A.bun y) (cut x u)
  old {x w} : w ≤ A.top x → cut x (F.g.cut w) = w * (gen B).full
namespace Mirror

theorem bundle_image (x) : V.Bundle (image A F x) := F.bundle (A.bundle x)

theorem image_mul (x y) : image A F (x*y) = image A F x * image A F y := by
  (focus (rewrite [image, A.bun_mul, F.c.ob_mul]; rotate_left; exact Map.dom_all F.c (A.bun x); exact Map.dom_all F.c (A.bun y); try with_reducible rfl))

theorem eta_image (x) : V.η.ob (image A F x) = fiber A F x := F.eta_ob _

theorem fiber_mul (x y) : fiber A F (x*y) = fiber A F x * fiber A F y := by
  (focus (rewrite [fiber, A.host_mul, F.g.ob_mul]; rotate_left; exact Map.dom_all F.g (A.host x); exact Map.dom_all F.g (A.host y); try with_reducible rfl))

theorem limit_mul (x y) : limitCut A F (x*y) = limitCut A F x * limitCut A F y := by
  rw [limitCut, fiber_mul, Ob.full_mul]

theorem limit_top (x) : F.g.cut (A.top x) = limitCut A F x :=
  F.g.cut_full (by exact Map.dom_all F.g (A.host x))
variable {R A F} {x y : Expr I} {u v : V.G.Cut} {w : W.G.Cut}

theorem limit_reg (hu : V.Reg (image A F x) u) : u ≤ limitCut A F x := by
  rw [limitCut, ← eta_image]; exact hu.le

theorem reg_limit (A : W.Anchors I) (F : W.Map V) (x) :
    V.Reg (image A F x) (limitCut A F x) := by
  rw [← limit_top]
  exact F.reg (A.bundle x).reg_full

theorem limit_prod (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F y) :
    u * v ≤ limitCut A F (x*y) := by
  rw [limitCut, fiber_mul]
  exact Cut.mul_le_full hu hv

theorem reg_prod (hu : V.Reg (image A F x) u) (hv : V.Reg (image A F y) v) :
    V.Reg (image A F (x*y)) (u * v) := by
  rw [image_mul]
  exact hu.mul hv

theorem limit_old (F : W.Map V) (hw : w ≤ A.top x) :
    F.g.cut w ≤ limitCut A F x := F.g.cut_le_fullT hw
section
variable (m : Mirror R A F)

theorem dist_cut (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    dist (m.cut x u) (m.cut x v) = dist u v := by
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub,
    ← m.sup hu hv, ← m.inf hu hv,
    m.len_cut (sup_le hu hv), m.len_cut (inf_le_left.trans hu)]

theorem inj (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    m.cut x u = m.cut x v ↔ u = v := by
  rw [← dist_eq_zero, m.dist_cut hu hv, dist_eq_zero]

theorem le (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    m.cut x u ≤ m.cut x v ↔ u ≤ v := by
  rw [← sup_eq_right, ← m.sup hu hv, m.inj (sup_le hu hv) hv, sup_eq_right]

theorem mono (hv : v ≤ limitCut A F x) (h : u ≤ v) :
    m.cut x u ≤ m.cut x v := (m.le (h.trans hv) hv).mpr h

theorem mixed (hw : w ≤ A.top x) (hu : u ≤ limitCut A F y) :
    m.cut (x*y) (F.g.cut w * u) = w * m.cut y u := by
  have h := limit_old F hw
  rw [← Cut.exchange h hu, m.inf (limit_prod h le_rfl) (limit_prod le_rfl hu),
    m.left x hu, m.right y h, m.old hw, gcyl, cyl_prod hw le_rfl,
    mul_assoc, ← Ob.full_mul, Cut.exchange hw (m.limit hu)]

def lift (x : Expr I) (w : W.G.Cut) : V.G.Cut :=
  Classical.epsilon fun u => V.Reg (image A F x) u ∧ m.cut x u = w

theorem reg_lift (hw : R.Keep (A.bun x) w) : V.Reg (image A F x) (m.lift x w) :=
  (Classical.epsilon_spec (m.surj hw)).1

theorem cut_lift (hw : R.Keep (A.bun x) w) : m.cut x (m.lift x w) = w :=
  (Classical.epsilon_spec (m.surj hw)).2

theorem lift_cut (hu : V.Reg (image A F x) u) : m.lift x (m.cut x u) = u :=
  (m.inj (limit_reg (m.reg_lift (m.keep hu))) (limit_reg hu)).mp (m.cut_lift (m.keep hu))

theorem lift_len (hw : R.Keep (A.bun x) w) : len (m.lift x w) = len w := by
  rw [← m.len_cut (limit_reg (m.reg_lift hw)), m.cut_lift hw]

theorem lift_deg (hw : R.Keep (A.bun x) w) :
    V.deg (image A F x) (m.lift x w) = W.deg (A.bun x * B) w := by
  rw [m.deg (m.reg_lift hw), m.cut_lift hw]
variable {z : W.G.Cut}

theorem lift_inf (hw : R.Keep (A.bun x) w) (hz : R.Keep (A.bun x) z) :
    m.lift x (w ⊓ z) = m.lift x w ⊓ m.lift x z := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  obtain ⟨v,hv,rfl⟩ := m.surj hz
  rw [← m.inf (limit_reg hu) (limit_reg hv), m.lift_cut (hu.inf hv), m.lift_cut hu, m.lift_cut hv]

theorem lift_sup (hw : R.Keep (A.bun x) w) (hz : R.Keep (A.bun x) z) :
    m.lift x (w ⊔ z) = m.lift x w ⊔ m.lift x z := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  obtain ⟨v,hv,rfl⟩ := m.surj hz
  rw [← m.sup (limit_reg hu) (limit_reg hv), m.lift_cut (hu.sup hv), m.lift_cut hu, m.lift_cut hv]

theorem lift_old (hw : W.Reg (A.bun x) w) :
    m.lift x (w * (gen B).full) = F.g.cut w := by
  rw [← m.old hw.le]
  exact m.lift_cut (F.reg hw)

theorem lift_left (x) (hw : R.Keep (A.bun y) w) :
    m.lift (x*y) (A.top x * w) = limitCut A F x * m.lift y w := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  rw [← m.left x (limit_reg hu), m.lift_cut (reg_prod (reg_limit ..) hu), m.lift_cut hu]

theorem lift_right (y) (hw : R.Keep (A.bun x) w) :
    m.lift (x*y) (gcyl B (A.bun x) (A.bun y) w) = m.lift x w * limitCut A F y := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  rw [← m.right y (limit_reg hu), m.lift_cut (reg_prod hu (reg_limit ..)), m.lift_cut hu]
include m

theorem slope [W.Metric] [V.Metric] [W.TensorCompat] (h : R.Good) (x) :
    V.slope (image A F x) = W.slope (A.bun x) := by
  have a := A.bundle x
  have b := bundle_image A F x
  refine SLaw.call_ext (fun t => le_antisymm ?_ ?_)
  · have e : W.slope (A.bun x) = W.slope (A.bun x * B) := by
      rw [W.slope_mul a h.anchor, h.slope, mul_one]
    have c := a.mul h.anchor
    rw [e, c.slope_call, b.slope_call, b.fullOn.toGood.H_le_iff]
    intro u hu
    rw [Deg.score, D_deg, m.deg hu, ← m.len_cut (limit_reg hu)]
    exact c.fullOn.toGood.score_le_H t (h.reg (m.keep hu))
  · rw [a.slope_call, b.slope_call, a.fullOn.toGood.H_le_iff]
    intro w hw
    change W.Reg (A.bun x) w at hw
    rw [Deg.score, D_deg, ← F.deg hw, ← F.len_cut hw.le]
    exact b.fullOn.toGood.score_le_H t (F.reg hw)
end

def palette (W : Coh) : W.Anchors {X // W.Bundle X} := ⟨_, Subtype.property⟩

abbrev spot {W : Coh} {X} (h : W.Bundle X) : Expr {X // W.Bundle X} := .atom ⟨X,h⟩

omit [W.Strict] in
theorem palette_covers : (palette W).Covers := by
  intro X h
  exact ⟨spot h, X.id, show (Sheet.Arr.On X.id X X) by exact Arr.on_iff.mpr ⟨Ob.src_id X, Ob.tgt_id X⟩, by exact Ob.iso_id X⟩
end Mirror
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- Hub.Expr.Render.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {P : Carpet (studio I)}
namespace Render
variable {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length] (R : P.Render G)

private structure BoxLink where
  fst : Expr I
  snd : R.Link fst

private lemma box_eq {x y : Expr I} {l : R.Link x} {m : R.Link y} (h : x = y)
    (k : R.arr l m ((studio I).transport h) = (R.ob l).id) :
    (⟨x,l⟩ : R.BoxLink) = ⟨y,m⟩ := by
  subst y
  rw [R.ext_link k]

private instance : Zero R.BoxLink := ⟨⟨0,R.zero⟩⟩

private instance : HasPlus R.BoxLink :=
  ⟨fun l m => ⟨(Sheet.HasPlus.plus l.fst m.fst), R.plus l.snd m.snd⟩⟩

private instance : One R.BoxLink := ⟨⟨1,R.one⟩⟩

private instance : Mul R.BoxLink :=
  ⟨fun l m => ⟨l.fst * m.fst, R.mul l.snd m.snd⟩⟩

private instance : Monoid R.BoxLink where
  mul_assoc l m n := R.box_eq (mul_assoc ..) (by erw [R.coherence_mul_assoc, R.ob_mul, R.ob_mul])
  one_mul l := R.box_eq (one_mul _) (by erw [R.coherence_one_mul, R.ob_mul, R.ob_one, one_mul])
  mul_one l := R.box_eq (mul_one _) (by erw [R.coherence_mul_one, R.ob_mul, R.ob_one, mul_one])

private def boxes (x : Expr I) : R.BoxLink :=
  x.eval fun i => ⟨.atom i,R.pick _⟩

private lemma has_mark (x : Expr I) : ∃ l : R.Link x, R.boxes x = ⟨x,l⟩ := by
  unfold boxes
  induction x using Expr.induction with
  | atom _ => exact ⟨_,rfl⟩
  | zero | one => exact ⟨_,rfl⟩
  | plus x y hx hy | mul x y hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    simp only [Expr.eval_plus, Expr.eval_mul, hx, hy]
    exact ⟨_,rfl⟩

def mark (x : Expr I) : R.Link x :=
  (R.has_mark x).choose

private lemma boxes_eq (x : Expr I) : R.boxes x = ⟨x,R.mark x⟩ :=
  (R.has_mark x).choose_spec

private lemma mark_eq {x : Expr I} {l : R.Link x} (h : R.boxes x = ⟨x,l⟩) :
    R.mark x = l := by
  rw [R.boxes_eq] at h
  injection h

lemma mark_atom (i : I) : R.mark (.atom i) = R.pick _ := R.mark_eq rfl

lemma mark_zero : R.mark 0 = R.zero := R.mark_eq rfl

lemma mark_one : R.mark 1 = R.one := R.mark_eq rfl

lemma mark_plus (x y : Expr I) :
    R.mark ((Sheet.HasPlus.plus x y)) = R.plus (R.mark x) (R.mark y) := by
  apply R.mark_eq
  have h : R.boxes ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (R.boxes x) (R.boxes y)) := Expr.eval_plus ..
  rw [h, R.boxes_eq, R.boxes_eq]
  rfl

lemma mark_mul (x y : Expr I) :
    R.mark (x * y) = R.mul (R.mark x) (R.mark y) := by
  apply R.mark_eq
  have h : R.boxes (x * y) = R.boxes x * R.boxes y := Expr.eval_mul ..
  rw [h, R.boxes_eq, R.boxes_eq]
  rfl

def hosts (i : I) : G.Ob := R.ob (R.mark (.atom i))

@[simp] lemma ob_mark (x : Expr I) :
    R.ob (R.mark x) = x.eval R.hosts := by
  induction x using Expr.induction with
  | atom _ => rfl
  | zero => rw [R.mark_zero, R.ob_zero, Expr.eval_zero]
  | one => rw [R.mark_one, R.ob_one, Expr.eval_one]
  | plus x y hx hy => rw [R.mark_plus, R.ob_plus, hx, hy, Expr.eval_plus]
  | mul x y hx hy => rw [R.mark_mul, R.ob_mul, hx, hy, Expr.eval_mul]
variable {x y : Expr I}

private lemma ray_zero (l : R.Link x) (m : R.Link y) :
    R.arr l m 0 = (R.ob l).zero (R.ob m) := by
  refine Arr.ext (R.arr_on ..).src (R.arr_on ..).tgt fun z => ?_
  have h := R.arr_add l m 0 0
  rw [zero_add] at h
  replace h := congrArg (fun f : G.Arr => f z) h
  rw [Arr.add_apply (by exact ⟨rfl,rfl⟩)] at h
  simpa using h.symm

private lemma ray_neg (l : R.Link x) (m : R.Link y) (f : (studio I).Hom x y) :
    R.arr l m (-f) = - R.arr l m f := by
  have hs := (R.arr_on l m (-f)).src.trans (R.arr_on l m f).src.symm
  have ht := (R.arr_on l m (-f)).tgt.trans (R.arr_on l m f).tgt.symm
  refine Arr.ext hs ht fun z => ?_
  have h := R.arr_add l m (-f) f
  rw [neg_add_cancel, R.ray_zero] at h
  rw [Arr.neg_apply, eq_neg_iff_add_eq_zero, ← Arr.add_apply (show (R.arr l m (-f)).Par _ from ⟨hs,ht⟩), ← h]
  rfl

private lemma ray_fst (l : R.Link x) (m : R.Link y) :
    R.arr (R.plus l m) l ((studio I).fst x y) = (R.ob l).fst (R.ob m) := by
  refine Arr.src_plus_ext ((R.arr_on ..).src.trans (R.ob_plus l m)) rfl ?_ ?_
  · rw [Ob.fst_inl, ← R.arr_inl, ← R.arr_comp, (studio I).fst_inl, R.arr_id]
  · rw [Ob.fst_inr, ← R.arr_inr, ← R.arr_comp, (studio I).fst_inr, R.ray_zero]

private lemma ray_snd (l : R.Link x) (m : R.Link y) :
    R.arr (R.plus l m) m ((studio I).snd x y) = (R.ob l).snd (R.ob m) := by
  refine Arr.src_plus_ext ((R.arr_on ..).src.trans (R.ob_plus l m)) rfl ?_ ?_
  · rw [Ob.snd_inl, ← R.arr_inl, ← R.arr_comp, (studio I).snd_inl, R.ray_zero]
  · rw [Ob.snd_inr, ← R.arr_inr, ← R.arr_comp, (studio I).snd_inr, R.arr_id]

@[simp] lemma arr_mark (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    R.arr (R.mark x) (R.mark y) f = f.eval R.hosts := by
  induction f using Log.Hom.induction with
  | id => rw [Hom.eval_id, R.arr_id, R.ob_mark]
  | zero => rw [Hom.eval_zero', R.ray_zero, R.ob_mark, R.ob_mark]
  | fst => rw [Hom.eval_fst, R.mark_plus, R.ray_fst, R.ob_mark, R.ob_mark]
  | snd => rw [Hom.eval_snd, R.mark_plus, R.ray_snd, R.ob_mark, R.ob_mark]
  | inl => rw [Hom.eval_inl, R.mark_plus, R.arr_inl, R.ob_mark, R.ob_mark]
  | inr => rw [Hom.eval_inr, R.mark_plus, R.arr_inr, R.ob_mark, R.ob_mark]
  | swap => rw [Hom.eval_swap, R.mark_mul, R.mark_mul, R.arr_braid, R.ob_mark, R.ob_mark]
  | add f g ih ig => rw [Hom.eval_add, R.arr_add, ih, ig]
  | neg f ih => rw [Hom.eval_neg, R.ray_neg, ih]
  | comp g f ig ih => rw [Hom.eval_comp, ← ig, ← ih, ← R.arr_comp]
  | mul f g ih ig => rw [Hom.eval_mul, R.mark_mul, R.mark_mul, R.arr_tensor, ih, ig]
end Render
namespace Realization
variable {W : Coh} (R : P.Realization W)

def colors (i : I) : W.C.Ob := R.bun (R.mark (.atom i))

@[simp] lemma bun_mark (x : Expr I) :
    R.bun (R.mark x) = x.eval R.colors := by
  induction x using Expr.induction with
  | atom _ => rfl
  | zero => rw [R.mark_zero, R.bun_zero, Expr.eval_zero]
  | one => rw [R.mark_one, R.bun_one, Expr.eval_one]
  | plus x y hx hy => rw [R.mark_plus, R.bun_plus, hx, hy, Expr.eval_plus]
  | mul x y hx hy => rw [R.mark_mul, R.bun_mul, hx, hy, Expr.eval_mul]

@[simp] lemma eta_eval_colors (x : Expr I) :
    W.η.ob (x.eval R.colors) = x.eval R.hosts := by
  rw [← R.bun_mark, R.eta, R.ob_mark]

@[simp] lemma bundle_eval_colors (x : Expr I) :
    W.Bundle (x.eval R.colors) := by
  rw [← R.bun_mark]; exact R.bundle _

@[simp] lemma eta_colors (i : I) :
    W.η.ob (R.colors i) = R.hosts i :=
  R.eta_eval_colors (.atom i)

@[simp] lemma bundle_colors (i : I) : W.Bundle (R.colors i) := R.bundle _
end Realization
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end

-- C03.Carpet.Studio.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Studio
open Builder
variable (S : Studio) {A B C D : S.Obj}

@[simp] lemma transport_refl (h : A = A) : S.transport h = S.id A := rfl

@[simp] lemma comp_transport_transport (h : A = B) (h' : B = C) :
    S.comp (S.transport h') (S.transport h) =
      S.transport (h.trans h') := by
  subst h h'
  simp

lemma comp_transport_transport_assoc (h : B = C) (h' : C = D) (f : S.Hom A B) :
    S.comp (S.transport h') (S.comp (S.transport h) f) =
      S.comp (S.transport (h.trans h')) f := by
  rw [← S.comp_assoc, comp_transport_transport]

lemma tensor_transport_transport (h : A = B) (h' : C = D) :
    S.tensor (S.transport h) (S.transport h') =
      S.transport (congrArg₂ (· * ·) h h') := by
  subst h h'
  simp only [transport_refl, tensor_id]

lemma id_comp_tensor (f : S.Hom A B) (g : S.Hom C D) :
    S.comp (S.tensor (S.id B) g) (S.tensor f (S.id C)) = S.tensor f g := by
  rw [← S.tensor_comp, S.id_comp, S.comp_id]

lemma tensor_comp_id (f : S.Hom A B) (g : S.Hom C D) :
    S.comp (S.tensor f (S.id D)) (S.tensor (S.id A) g) = S.tensor f g := by
  rw [← S.tensor_comp, S.id_comp, S.comp_id]

@[simp] lemma whisker_id (H A) : S.whisker H (S.id A) = S.id (H * A) :=
  S.tensor_id H A

lemma whisker_comp (H) (g : S.Hom B C) (f : S.Hom A B) :
    S.whisker H (S.comp g f) = S.comp (S.whisker H g) (S.whisker H f) := by
  simp only [whisker, ← S.tensor_comp, S.id_comp]

lemma whisker_transport (H) (h : A = B) :
    S.whisker H (S.transport h) = S.transport (congrArg (H * ·) h) :=
  S.tensor_transport_transport rfl h

lemma whisker_one (f : S.Hom A B) :
    S.comp (S.transport (one_mul B)) (S.whisker 1 f) =
      S.comp f (S.transport (one_mul A)) :=
  S.one_tensor f

lemma whisker_assoc (H K) (f : S.Hom A B) :
    S.comp (S.transport (mul_assoc H K B)) (S.whisker (H * K) f) =
      S.comp (S.whisker H (S.whisker K f)) (S.transport (mul_assoc H K A)) := by
  simpa only [whisker, S.tensor_id] using S.tensor_assoc (S.id H) (S.id K) f

lemma id_iso (A) : S.IsIso (S.id A) := ⟨_, S.id_comp _, S.id_comp _⟩

lemma transport_iso (h : A = B) : S.IsIso (S.transport h) := by
  subst h
  exact S.id_iso _

lemma braid_iso (A B) : S.IsIso (S.braid A B) :=
  ⟨_, S.braid_braid A B, S.braid_braid B A⟩
namespace IsIso
variable {S} {f : S.Hom A B}

def inv (h : S.IsIso f) := Exists.choose h

@[simp] lemma inv_comp (h : S.IsIso f) :
    S.comp h.inv f = S.id A := (Exists.choose_spec h).1

@[simp] lemma comp_inv (h : S.IsIso f) :
    S.comp f h.inv = S.id B := (Exists.choose_spec h).2

lemma inv_iso (h : S.IsIso f) : S.IsIso h.inv := ⟨_, h.comp_inv, h.inv_comp⟩

lemma cancel_left (h : S.IsIso f) {x y : S.Hom C A}
    (e : S.comp f x = S.comp f y) : x = y := by
  simpa only [← S.comp_assoc, h.inv_comp, S.id_comp] using congrArg (S.comp h.inv) e

lemma cancel_right (h : S.IsIso f) {x y : S.Hom B C}
    (e : S.comp x f = S.comp y f) : x = y := by
  simpa only [S.comp_assoc, h.comp_inv, S.comp_id] using congrArg (S.comp · h.inv) e

lemma comp {g : S.Hom B C} (hg : S.IsIso g) (hf : S.IsIso f) :
    S.IsIso (S.comp g f) :=
  ⟨S.comp hf.inv hg.inv, by
    rw [S.comp_assoc, ← S.comp_assoc _ g, hg.inv_comp, S.id_comp, hf.inv_comp], by
    rw [S.comp_assoc, ← S.comp_assoc _ hf.inv, hf.comp_inv, S.id_comp, hg.comp_inv]⟩

lemma tensor {g : S.Hom C D} (hf : S.IsIso f) (hg : S.IsIso g) :
    S.IsIso (S.tensor f g) :=
  ⟨S.tensor hf.inv hg.inv, by rw [← S.tensor_comp, hf.inv_comp, hg.inv_comp, S.tensor_id],
    by rw [← S.tensor_comp, hf.comp_inv, hg.comp_inv, S.tensor_id]⟩

lemma whisker (H) (hf : S.IsIso f) : S.IsIso (S.whisker H f) :=
  (S.id_iso H).tensor hf
end IsIso

lemma add_tensor (f g : S.Hom A B) (h : S.Hom C D) :
    S.tensor (f + g) h = S.tensor f h + S.tensor g h := by
  apply (S.braid_iso B D).cancel_left
  rw [S.braid_nat, S.tensor_add, S.sumComp, S.comp_add, S.braid_nat, S.braid_nat]

def tensorHom (f : S.Hom A B) : S.Hom C D →+ S.Hom (A * C) (B * D) :=
  AddMonoidHom.mk' _ (S.tensor_add f)

@[simp] lemma tensor_zero (f : S.Hom A B) (C D) :
    S.tensor f (0 : S.Hom C D) = 0 := map_zero (S.tensorHom f)

lemma tensor_sub (f : S.Hom A B) (g h : S.Hom C D) :
    S.tensor f (g - h) = S.tensor f g - S.tensor f h := map_sub (S.tensorHom f) g h

@[simp] lemma zero_tensor (A B) (g : S.Hom C D) :
    S.tensor (0 : S.Hom A B) g = 0 := by
  apply (S.braid_iso B D).cancel_left
  rw [S.braid_nat, S.tensor_zero, S.zero_comp, S.comp_zero]

lemma whisker_add (H) (f g : S.Hom A B) :
    S.whisker H (f + g) = S.whisker H f + S.whisker H g := S.tensor_add _ _ _

lemma whisker_sub (H) (f g : S.Hom A B) :
    S.whisker H (f - g) = S.whisker H f - S.whisker H g := S.tensor_sub _ _ _

@[simp] lemma whisker_zero (H A B) : S.whisker H (0 : S.Hom A B) = 0 := S.tensor_zero _ _ _

lemma tensor_one_eq (f : S.Hom A B) :
    S.tensor f (S.id 1) = S.comp (S.transport (mul_one B).symm)
      (S.comp f (S.transport (mul_one A))) := by
  rw [← S.tensor_one, comp_transport_transport_assoc, transport_refl, S.id_comp]

lemma one_tensor_eq (f : S.Hom A B) :
    S.tensor (S.id 1) f = S.comp (S.transport (one_mul B).symm)
      (S.comp f (S.transport (one_mul A))) := by
  rw [← S.one_tensor, comp_transport_transport_assoc, transport_refl, S.id_comp]

lemma braid_transport (h : A = C) (h' : B = D) :
    S.braid C D = S.comp (S.transport (congrArg₂ (· * ·) h' h))
      (S.comp (S.braid A B) (S.transport (congrArg₂ (· * ·) h h').symm)) := by
  subst h h'
  simp

lemma braid_one_left (A) :
    S.braid 1 A = S.transport ((one_mul A).trans (mul_one A).symm) := by
  let h : A * 1 = 1 * A := (mul_one A).trans (one_mul A).symm
  have e : S.braid 1 A = S.comp (S.braid 1 A) (S.comp (S.transport h) (S.braid 1 A)) := by
    calc
      _ = _ := S.braid_transport (one_mul 1) (rfl : A = A)
      _ = _ := by
        rw [S.braid_mul, S.tensor_one_eq, S.one_tensor_eq]
        simp only [S.comp_assoc, comp_transport_transport_assoc, comp_transport_transport,
          transport_refl, S.comp_id, S.id_comp]
  apply (S.transport_iso h).cancel_left
  apply (S.braid_iso 1 A).cancel_left
  simpa using e.symm

lemma braid_one_right (A) :
    S.braid A 1 = S.transport ((mul_one A).trans (one_mul A).symm) := by
  apply (S.braid_iso 1 A).cancel_left
  rw [S.braid_braid, S.braid_one_left]
  simp

structure Double (i : S.Hom A C) (j : S.Hom B C)
    (p : S.Hom C A) (q : S.Hom C B) : Prop where
  pi : S.comp p i = S.id A
  pj : S.comp p j = 0
  qi : S.comp q i = 0
  qj : S.comp q j = S.id B
  sum : S.comp i p + S.comp j q = S.id C

lemma double (A B) : S.Double (S.inl A B) (S.inr A B) (S.fst A B) (S.snd A B) :=
  ⟨S.fst_inl .., S.fst_inr .., S.snd_inl .., S.snd_inr .., S.biprod ..⟩
namespace Double
variable {S}
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
variable (d : S.Double i j p q)
include d

lemma swap : S.Double j i q p :=
  ⟨d.qj, d.qi, d.pj, d.pi, (add_comm ..).trans d.sum⟩

lemma whisker (H) :
    S.Double (S.whisker H i) (S.whisker H j) (S.whisker H p) (S.whisker H q) := by
  constructor
  · rw [← S.whisker_comp, d.pi, whisker_id]
  · rw [← S.whisker_comp, d.pj, whisker_zero]
  · rw [← S.whisker_comp, d.qi, whisker_zero]
  · rw [← S.whisker_comp, d.qj, whisker_id]
  · rw [← S.whisker_comp, ← S.whisker_comp, ← S.whisker_add, d.sum, whisker_id]

lemma tensor (H) :
    S.Double (S.tensor i (S.id H)) (S.tensor j (S.id H))
      (S.tensor p (S.id H)) (S.tensor q (S.id H)) := by
  constructor
  · rw [← S.tensor_comp, S.id_comp, d.pi, tensor_id]
  · rw [← S.tensor_comp, d.pj, zero_tensor]
  · rw [← S.tensor_comp, d.qi, zero_tensor]
  · rw [← S.tensor_comp, S.id_comp, d.qj, tensor_id]
  · rw [← S.tensor_comp, ← S.tensor_comp, ← S.add_tensor, d.sum, S.id_comp, tensor_id]

lemma copair_iso : S.IsIso (S.copair i j) := by
  refine ⟨S.pair p q, ?_, ?_⟩
  · apply S.pair_ext <;> apply S.copair_ext <;>
      simp [S.comp_assoc, S.pair_comp, d.pi, d.pj, d.qi, d.qj]
  · rw [S.copair_pair, d.sum]
end Double

lemma flip_iso (A B) : S.IsIso (S.flip A B) :=
  (S.double B A).swap.copair_iso

variable {S} in
lemma IsIso.plusMap {f : S.Hom A B} {g : S.Hom C D}
    (hf : S.IsIso f) (hg : S.IsIso g) :
    S.IsIso (S.plusMap f g) :=
  ⟨S.plusMap hf.inv hg.inv, by simp [← S.plusMap_comp], by simp [← S.plusMap_comp]⟩

lemma tailFlip_iso (A B C) : S.IsIso (S.tailFlip A B C) :=
  (S.id_iso A).plusMap (S.flip_iso ..)

lemma disLeft_iso (A B C) : S.IsIso (S.disLeft A B C) :=
  ((S.double B C).whisker A).copair_iso

lemma disRight_iso (A B C) : S.IsIso (S.disRight A B C) :=
  ((S.double A B).tensor C).copair_iso

lemma plusAssoc_iso (A B C) : S.IsIso (S.plusAssoc A B C) := by
  refine ⟨S.copair (S.comp (S.inl _ _) (S.inl _ _))
    (S.copair (S.comp (S.inl _ _) (S.inr _ _)) (S.inr _ _)), ?_, ?_⟩
  · apply S.copair_ext
    · apply S.copair_ext <;> simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
    · simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
  · apply S.copair_ext
    · simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
    · apply S.copair_ext <;> simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Studio
end
end
end

-- C03.Carpet.Map.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} (P : Carpet S) {A B C : S.Obj}

lemma rk_nonneg (A) : 0 ≤ P.rk A := len_nonneg _

lemma len_le_rk (x : P.Cut A) : len x ≤ P.rk A := len_le_total _

@[simp] lemma rk_zero : P.rk S.zero = 0 := by
  rw [rk, ← P.map_id ⊤, S.id_zero, P.map_zero, len_bot_eq]

lemma reg_sup {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊔ y) :=
  (P.full A).sup hx hy

lemma reg_inf {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊓ y) :=
  (P.full A).inf hx hy

@[simp] lemma reg_top (A) : P.Reg (⊤ : P.Cut A) := (P.full A).top

@[simp] lemma reg_bot (A) : P.Reg (⊥ : P.Cut A) := (P.full A).bot

@[simp] lemma deg_bot (A) : P.deg (⊥ : P.Cut A) = 0 := (P.full A).deg_bot

lemma supermod {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) :
    P.deg x + P.deg y ≤ P.deg (x ⊓ y) + P.deg (x ⊔ y) :=
  (P.full A).supermod hx hy
section Wire
variable (f : S.Hom A B)

lemma gap_map (x y) : gap (P.map f x) y = gap x (P.comap f y) :=
  (P.rank_nullity f x y).symm

lemma map_comap_le (x) : P.map f (P.comap f x) ≤ x := (P.galois f).l_u_le _

lemma le_comap_map (x) : x ≤ P.comap f (P.map f x) := (P.galois f).le_u_l _

@[simp] lemma comap_id (x : P.Cut A) : P.comap (S.id A) x = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_id]

lemma comap_comp (g : S.Hom B C) (f : S.Hom A B) (x) :
    P.comap (S.comp g f) x = P.comap f (P.comap g x) :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_comp, P.gc, P.gc]

lemma comap_inf (x y) : P.comap f (x ⊓ y) = P.comap f x ⊓ P.comap f y :=
  (P.galois f).u_inf

lemma gap_map_le (x y) : gap (P.map f x) (P.map f y) ≤ gap x y := by
  rw [gap_map]
  exact gap_anti_right x (P.le_comap_map ..)

lemma gap_comap_le (x y) : gap (P.comap f x) (P.comap f y) ≤ gap x y := by
  rw [← gap_map]
  exact gap_mono_left (P.map_comap_le ..) y

lemma dist_map_le (x y) : dist (P.map f x) (P.map f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_map_le ..) (P.gap_map_le ..)

lemma dist_comap_le (x y) : dist (P.comap f x) (P.comap f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_comap_le ..) (P.gap_comap_le ..)

lemma lipschitz_map : LipschitzWith 1 (P.map f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_map_le f x y

lemma lipschitz_comap : LipschitzWith 1 (P.comap f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_comap_le f x y

lemma len_map (x) :
    len (P.map f x) = len x - len (x ⊓ P.comap f ⊥) := by
  simpa only [inf_bot_eq, len_bot_eq, sub_zero] using (P.rank_nullity f x ⊥).symm

lemma len_map_le (x) : len (P.map f x) ≤ len x := by
  rw [len_map]
  exact sub_le_self _ (len_nonneg _)

lemma map_inf_comap (x y) :
    P.map f (x ⊓ P.comap f y) = P.map f x ⊓ y := by
  refine eq_of_len_eq (le_inf (P.monotone_map f inf_le_left)
    ((P.gc ..).mpr inf_le_right)) ?_
  have h := P.rank_nullity f x y
  rw [P.len_map] at h ⊢
  rw [inf_assoc, inf_of_le_right (P.monotone_comap f bot_le)]
  linarith only [h]

lemma comap_sup_map (y x) :
    P.comap f (y ⊔ P.map f x) = P.comap f y ⊔ x := by
  symm
  refine eq_of_len (sup_le (P.monotone_comap f le_sup_left) ((P.gc ..).mp le_sup_right)) ?_
  have h := P.gap_comap_le f (y ⊔ P.map f x) y
  rw [gap_sup', gap_map, gap_eq_sup x, sup_comm x,
      gap_of_ge (P.monotone_comap f le_sup_left)] at h
  exact sub_le_sub_iff_right _ |>.mp h

lemma map_comap (y) : P.map f (P.comap f y) = P.map f ⊤ ⊓ y := by
  simpa using P.map_inf_comap f ⊤ y

lemma comap_map (x) : P.comap f (P.map f x) = P.comap f ⊥ ⊔ x := by
  simpa using P.comap_sup_map f ⊥ x
variable {f} {g : S.Hom B A}

lemma map_cancel (h : S.comp g f = S.id A) (x) : P.map g (P.map f x) = x := by
  rw [← P.map_comp, h, P.map_id]

lemma comap_cancel (h : S.comp g f = S.id A) (x) : P.comap f (P.comap g x) = x := by
  rw [← P.comap_comp, h, P.comap_id]

lemma len_map_cancel (h : S.comp g f = S.id A) (x) : len (P.map f x) = len x :=
  le_antisymm (P.len_map_le ..) (by nth_rw 1 [← P.map_cancel h x]; exact P.len_map_le ..)

lemma map_reflect (h : S.comp g f = S.id A) (x y) :
    P.map f x ≤ P.map f y ↔ x ≤ y :=
  ⟨fun he => by simpa only [P.map_cancel h] using P.monotone_map g he,
    fun he => P.monotone_map f he⟩

lemma comap_map_cancel (h : S.comp g f = S.id A) (x) :
    P.comap f (P.map f x) = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_reflect h]

lemma map_inf_cancel (h : S.comp g f = S.id A) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := by
  rw [← P.map_inf_comap, P.comap_map_cancel h]

lemma len_map_iso (h : S.IsIso f) (x) : len (P.map f x) = len x :=
  P.len_map_cancel h.inv_comp x

lemma map_inf (h : S.IsIso f) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := P.map_inf_cancel h.inv_comp x y

@[simp] lemma map_inv_map (h : S.IsIso f) (x) : P.map h.inv (P.map f x) = x :=
  P.map_cancel h.inv_comp x

@[simp] lemma map_map_inv (h : S.IsIso f) (x) : P.map f (P.map h.inv x) = x :=
  P.map_cancel h.comp_inv x

def mapEquiv (h : S.IsIso f) : P.Cut A ≃o P.Cut B where
  toFun := P.map f
  invFun := P.map h.inv
  left_inv := P.map_inv_map h
  right_inv := P.map_map_inv h
  map_rel_iff' := P.map_reflect h.inv_comp _ _

lemma map_top (h : S.IsIso f) : P.map f ⊤ = ⊤ :=
  (P.mapEquiv h).map_top

lemma rk_iso (h : S.IsIso f) : P.rk A = P.rk B := by
  rw [rk, rk, ← P.len_map_iso h, P.map_top h]

lemma comap_iso (h : S.IsIso f) (x) : P.comap f x = P.map h.inv x := by
  rw [← P.comap_map_cancel h.inv_comp (P.map h.inv x), P.map_map_inv]

lemma dist_map_iso (h : S.IsIso f) (x y) :
    dist (P.map f x) (P.map f y) = dist x y :=
  le_antisymm (P.dist_map_le ..) (by simpa using P.dist_map_le h.inv (P.map f x) (P.map f y))
end Wire
section Transport
variable (e : A = B)

@[simp] lemma map_transport_map_transport (e' : B = C) (x) :
    P.map (S.transport e') (P.map (S.transport e) x) =
      P.map (S.transport (e.trans e')) x := by
  rw [← P.map_comp, S.comp_transport_transport]

@[simp] lemma len_map_transport (x) : len (P.map (S.transport e) x) = len x :=
  P.len_map_iso (S.transport_iso e) x

@[simp] lemma reg_map_transport (x) : P.Reg (P.map (S.transport e) x) ↔ P.Reg x := by
  subst e
  simp

@[simp] lemma deg_map_transport (x) : P.deg (P.map (S.transport e) x) = P.deg x := by
  subst e
  simp

@[simp] lemma map_transport_top : P.map (S.transport e) ⊤ = ⊤ :=
  P.map_top (S.transport_iso e)

lemma map_transport_inf (x y) :
    P.map (S.transport e) (x ⊓ y) =
      P.map (S.transport e) x ⊓ P.map (S.transport e) y :=
  P.map_inf (S.transport_iso e) x y

@[simp] lemma comap_transport (x) :
    P.comap (S.transport e) x = P.map (S.transport e.symm) x := by
  subst e
  simp
end Transport
namespace Move
variable {P} {f : S.Hom A B} {k : ℝ}

lemma deg (h : P.Move f 0) {x : P.Cut A} (hx : P.Reg x) :
    P.deg (P.map f x) = P.deg x := by
  have h := h.lip hx (P.reg_bot A)
  simpa [sub_eq_zero] using h

lemma of_deg (reg : ∀ x, P.Reg (P.map f x) ↔ P.Reg x)
    (deg : ∀ x, P.Reg x → P.deg (P.map f x) = P.deg x) : P.Move f 0 where
  reg := reg
  lip hx hy := by simp only [deg _ hx, deg _ hy, sub_self, abs_zero, zero_mul, le_refl]

lemma cong (h : P.Move f k) {D} {g : S.Hom C D} (e : A = C) (e' : B = D)
    (comm : S.comp (S.transport e') f = S.comp g (S.transport e)) :
    P.Move g k := by
  subst e e'
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm
  exact comm ▸ h
end Move
namespace Glide
variable {P} {f : S.Hom A B} {k : ℝ}

lemma whisker (h : P.Glide f k) (H) : P.Glide (S.whisker H f) k where
  iso := h.iso.whisker H
  nonneg := h.nonneg
  move_whisker K := (h.move_whisker _).cong _ _ (S.whisker_assoc K H f)

lemma move (h : P.Glide f k) : P.Move f k :=
  (h.move_whisker 1).cong _ _ (S.whisker_one f)
end Glide

lemma Split.cong {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C}
    (h : P.Split i j) {A' B' C'} {i' : S.Hom A' C'} {j' : S.Hom B' C'}
    (e₁ : A = A') (e₂ : B = B') (e : C = C')
    (comm₁ : S.comp (S.transport e) i = S.comp i' (S.transport e₁))
    (comm₂ : S.comp (S.transport e) j = S.comp j' (S.transport e₂)) :
    P.Split i' j' := by
  subst e₁ e₂ e
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm₁ comm₂
  subst i' j'
  exact h
namespace Sym
variable {P}

lemma split (h : P.Sym) (A B) :
    P.Split (S.inl A B) (S.inr A B) :=
  (h.split_ctx 1 A B).cong _ _ _ (S.whisker_one _) (S.whisker_one _)

lemma glide_braid (h : P.Sym) (A B) :
    P.Glide (S.braid A B) 0 :=
  ⟨S.braid_iso _ _, le_rfl, fun H => h.braid_ctx H A B⟩
end Sym
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Block.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} (P : Carpet S) {A B C : S.Obj}
section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

lemma block_swap (x y) : P.block i j x y = P.block j i y x :=
  sup_comm ..

lemma block_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.block i j x y ≤ P.block i j x' y' :=
  sup_le_sup (P.monotone_map i hx) (P.monotone_map j hy)

@[simp] lemma block_bot_right (x) : P.block i j x ⊥ = P.map i x := by simp [block]

@[simp] lemma block_bot_left (y) : P.block i j ⊥ y = P.map j y := by simp [block]

lemma block_sup (x x' y y') :
    P.block i j (x ⊔ x') (y ⊔ y') = P.block i j x y ⊔ P.block i j x' y' := by
  simp only [block, P.map_sup]
  exact sup_sup_sup_comm ..
variable (d : S.Double i j p q)
include d

lemma map_block_fst (x y) : P.map p (P.block i j x y) = x := by
  rw [block, P.map_sup, ← P.map_comp, ← P.map_comp, d.pi, d.pj]
  simp

lemma map_block_snd (x y) : P.map q (P.block i j x y) = y := by
  rw [P.block_swap, P.map_block_fst d.swap]

lemma le_block (z x y) :
    z ≤ P.block i j x y ↔ P.map p z ≤ x ∧ P.map q z ≤ y := by
  constructor
  · intro h
    exact ⟨(P.monotone_map p h).trans_eq (P.map_block_fst d x y),
      (P.monotone_map q h).trans_eq (P.map_block_snd d x y)⟩
  · rintro ⟨h₁, h₂⟩
    apply le_trans _ (P.block_mono h₁ h₂)
    simpa only [block, d.sum, P.map_id, P.map_comp] using
      P.map_add (S.comp i p) (S.comp j q) z

lemma block_le_block (x x' y y') :
    P.block i j x y ≤ P.block i j x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [P.le_block d, P.map_block_fst d, P.map_block_snd d]

lemma block_top : P.block i j ⊤ ⊤ = ⊤ :=
  top_unique ((P.le_block d ..).mpr ⟨le_top, le_top⟩)

lemma block_inf (x x' y y') :
    P.block i j (x ⊓ x') (y ⊓ y') = P.block i j x y ⊓ P.block i j x' y' :=
  eq_of_forall_le_iff fun z => by
    simp only [P.le_block d, le_inf_iff]
    exact and_and_and_comm

lemma block_top_right (x) : P.block i j x ⊤ = P.comap p x :=
  eq_of_forall_le_iff fun z => by rw [P.le_block d, P.gc]; simp

lemma block_top_left (y) : P.block i j ⊤ y = P.comap q y := by
  rw [P.block_swap, P.block_top_right d.swap]

lemma map_left_top : P.map i ⊤ = P.comap q ⊥ := by
  simpa only [block_bot_right] using P.block_top_left d ⊥

lemma map_right_top : P.map j ⊤ = P.comap p ⊥ :=
  P.map_left_top d.swap

lemma len_block (x y) : len (P.block i j x y) = len x + len y := by
  have h := len_val (P.block i j x ⊥) (P.block i j ⊥ y)
  rw [← P.block_inf d, ← P.block_sup, inf_bot_eq, bot_inf_eq, sup_bot_eq, bot_sup_eq,
    block_bot_right, block_bot_right, block_bot_left, P.map_bot, len_bot_eq, zero_add,
    P.len_map_cancel d.pi, P.len_map_cancel d.qj] at h
  exact h

omit d in
lemma axis_inf (z) :
    P.map i ⊤ ⊓ z = P.block i j (P.comap i z) ⊥ := by
  rw [block_bot_right, P.map_comap]

lemma axis_sup (z) :
    P.map i ⊤ ⊔ z = P.block i j ⊤ (P.map q z) := by
  rw [P.block_top_left d, P.comap_map, P.map_left_top d]

lemma comap_left_block (x y) : P.comap i (P.block i j x y) = x :=
  eq_of_forall_le_iff fun z => by
    rw [← P.gc, ← P.block_bot_right (j := j), P.block_le_block d]
    simp

lemma comap_right_block (x y) : P.comap j (P.block i j x y) = y := by
  rw [P.block_swap, P.comap_left_block d.swap]

lemma separate (hs : P.Split i j) {z : P.Cut C} (hz : P.Reg z) :
    P.Reg (P.comap i z) ∧ P.Reg (P.map q z) ∧
      P.deg z ≤ P.deg (P.comap i z) + P.deg (P.map q z) := by
  have ha : P.Reg (P.map i ⊤) := by
    rw [← P.block_bot_right (j := j), hs.reg]
    exact ⟨P.reg_top _, P.reg_bot _⟩
  have hu := P.reg_inf ha hz
  rw [P.axis_inf (j := j), hs.reg] at hu
  have hv := P.reg_sup ha hz
  rw [P.axis_sup d, hs.reg] at hv
  refine ⟨hu.1, hv.2, ?_⟩
  have h := P.supermod ha hz
  rw [P.axis_inf (j := j), P.axis_sup d, ← P.block_bot_right (j := j),
    hs.deg hv.1 hu.2, hs.deg hu.1 hu.2, hs.deg hv.1 hv.2] at h
  linarith only [h]
end

lemma Split.swap {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C} (hs : P.Split i j) :
    P.Split j i where
  reg _ _ := by rw [P.block_swap, hs.reg, and_comm]
  deg hx hy := by rw [P.block_swap, hs.deg hy hx, add_comm]

lemma len_plusP (x : P.Cut A) (y : P.Cut B) :
    len (P.plus x y) = len x + len y :=
  P.len_block (S.double A B) x y

lemma rk_plusP (A B) : P.rk (S.plus A B) = P.rk A + P.rk B := by
  rw [rk, ← P.block_top (S.double A B), P.len_block (S.double ..)]

lemma total_block {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
    (d : S.Double i j p q) (hs : P.Split i j) : P.total C = P.total A + P.total B := by
  rw [total, ← P.block_top d, hs.deg (P.reg_top _) (P.reg_top _)]
section
variable (f : S.Hom A B)

lemma len_graph : len (P.graph f) = P.rk A :=
  P.len_map_cancel (S.fst_pair (S.id A) f) ⊤

lemma map_fst_graph : P.map (S.fst A B) (P.graph f) = ⊤ := by
  rw [graph, ← P.map_comp, S.fst_pair, P.map_id]

lemma map_snd_graph : P.map (S.snd A B) (P.graph f) = P.map f ⊤ := by
  rw [graph, ← P.map_comp, S.snd_pair]

lemma graph_snd (x) :
    P.map (S.snd A B) (P.graph f ⊓ P.comap (S.fst A B) x) = P.map f x := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.fst_pair, P.comap_id, ← P.map_comp, S.snd_pair]

lemma graph_fst (y) :
    P.map (S.fst A B) (P.graph f ⊓ P.comap (S.snd A B) y) = P.comap f y := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.snd_pair, ← P.map_comp, S.fst_pair, P.map_id]

lemma image_via_graph (x) :
    P.comap (S.inr A B) (P.comap (S.snd A B) ⊥ ⊔
      (P.graph f ⊓ P.comap (S.fst A B) x)) = P.map f x := by
  rw [← P.comap_map, ← P.comap_comp, S.snd_inr, P.comap_id, graph_snd]

lemma reg_map (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {x : P.Cut A} (hx : P.Reg x) :
    P.Reg (P.map f x) := by
  have h : P.Reg (P.comap (S.fst A B) x) := by
    rw [← P.block_top_right (S.double A B), hs.reg]
    exact ⟨hx, P.reg_top _⟩
  rw [← graph_snd]
  exact (P.separate (S.double A B) hs (P.reg_inf hf h)).2.1

lemma reg_comap (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {y : P.Cut B} (hy : P.Reg y) :
    P.Reg (P.comap f y) := by
  have h : P.Reg (P.comap (S.snd A B) y) := by
    rw [← P.block_top_left (S.double A B), hs.reg]
    exact ⟨P.reg_top _, hy⟩
  rw [← graph_fst]
  exact (P.separate (S.double A B).swap hs.swap (P.reg_inf hf h)).2.1
end
section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

lemma proj_bound (d : S.Double i j p q) (hs : P.Split i j)
    {z : P.Cut C} (hz : P.Reg z) (h : len (P.map q z) = len z) :
    P.deg z ≤ P.deg (P.map q z) := by
  rw [P.len_map, sub_eq_self] at h
  rw [← P.map_left_top d, inf_comm, ← P.map_comap, P.len_map_cancel d.pi, len_eq_zero] at h
  have h' := (P.separate d hs hz).2.2
  rwa [h, P.deg_bot, zero_add] at h'

private lemma via_relation (d : S.Double i j p q) (hs : P.Split i j)
    {r : P.Cut C} (hr : P.Reg r) (hd : P.total A ≤ P.deg r)
    (hp : P.map p r = ⊤) (hq : len (P.map q r) = len r)
    {x} (hx : P.Reg x) :
    P.deg x ≤ P.deg (P.map q (r ⊓ P.comap p x)) := by
  have hu : P.Reg (P.comap p x) := by
    rw [← P.block_top_right d, hs.reg]
    exact ⟨hx, P.reg_top _⟩
  have join : r ⊔ P.comap p x = ⊤ := by
    rw [sup_comm, ← P.comap_sup_map, hp, sup_top_eq, P.comap_top]
  have h := P.supermod hr hu
  rw [join] at h
  have h₁ : P.deg (P.comap p x) = P.deg x + P.total B := by
    rw [← P.block_top_right d]
    exact hs.deg hx (P.reg_top _)
  change _ ≤ _ + P.total C at h
  rw [h₁, P.total_block d hs] at h
  refine le_trans (by linarith only [hd, h]) (P.proj_bound d hs (P.reg_inf hr hu) ?_)
  rw [P.len_map, sub_eq_self, len_eq_zero] at hq ⊢
  exact bot_unique ((inf_le_inf inf_le_left le_rfl).trans hq.le)
end

lemma deg_graph_le {f : S.Hom A B} (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) : P.deg (P.graph f) ≤ P.total A := by
  rw [total, ← P.map_fst_graph f]
  exact P.proj_bound (S.double A B).swap hs.swap hf (by rw [map_fst_graph, len_graph])

lemma Integral.move {P : Carpet S} {f : S.Hom A B} (hf : P.Integral f)
    (hs : P.Split (S.inl A B) (S.inr A B))
    (h : S.IsIso f) (ht : P.total A = P.total B) : P.Move f 0 := by
  apply Move.of_deg
  · intro x
    refine ⟨fun hx => ?_, P.reg_map f hs hf.reg⟩
    rw [← P.comap_map_cancel h.inv_comp x]
    exact P.reg_comap f hs hf.reg hx
  intro x hx
  apply le_antisymm
  · have hi := P.via_relation (S.double A B).swap hs.swap hf.reg (ht.ge.trans hf.le)
      ((P.map_snd_graph f).trans (P.map_top h)) (by rw [map_fst_graph, len_graph])
      (P.reg_map f hs hf.reg hx)
    rwa [graph_fst, P.comap_map_cancel h.inv_comp] at hi
  · rw [← graph_snd]
    exact P.via_relation (S.double A B) hs hf.reg hf.le (P.map_fst_graph f)
      (by rw [map_snd_graph, P.len_map_iso h, len_graph]) hx

theorem weakPB : P.toSeed.WeakPB := by
  intro A B C f g x y hfg
  let w := S.comp f (S.fst A B) - S.comp g (S.snd A B)
  let z := P.block (S.inl A B) (S.inr A B) x y
  let v := P.map (S.inr A B) y
  refine ⟨_, S.fst A B, S.snd A B, z ⊓ P.comap w ⊥, ?_, ?_, ?_⟩
  · have wl : S.comp w (S.inl A B) = f := by simp [w, S.sub_comp, S.comp_assoc]
    have wr : S.comp w (S.inr A B) = -g := by simp [w, S.sub_comp, S.comp_assoc]
    have hw : z ≤ P.comap w ⊥ ⊔ v := by
      rw [← P.comap_map, ← P.gc]
      unfold v z block
      rw [P.map_sup, ← P.map_comp, ← P.map_comp, wl, wr, P.map_neg, sup_eq_right.mpr hfg]
    have hw' : z ⊓ P.comap w ⊥ ⊔ v = z := by
      rw [inf_sup_assoc_of_le _ (show v ≤ z from le_sup_right), inf_of_le_left hw]
    have hv : P.map (S.fst A B) v = ⊥ := by
      unfold v
      rw [← P.map_comp, S.fst_inr, P.map_zero]
    rw [← sup_bot_eq (P.map _ (_ ⊓ _)), ← hv, ← P.map_sup, hw']
    exact P.map_block_fst (S.double A B) x y
  · exact (P.monotone_map _ inf_le_left).trans_eq (P.map_block_snd (S.double A B) x y)
  · exact bot_unique ((P.gc ..).mpr inf_le_right)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end
