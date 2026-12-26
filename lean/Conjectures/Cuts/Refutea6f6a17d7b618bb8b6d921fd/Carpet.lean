import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.DegreeOps
import Conjectures.Bsd.ClosureShaTerminalSwitching
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Ledger
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Preadd

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.LedgerRank -/
noncomputable section FromC03CastingLedgerRank

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger
open Conjectures.Bsd.SeedC03.ShaFiniteness Filter Topology

def weight (X : Shape c) (a : X.live) : {r : ℝ // 0 < r} :=
  have : Nonempty (X.Slot a) := X.live_slot a
  ⟨c.g.weight a * Fintype.card (X.Slot a), mul_pos (c.g.weight_pos _) (Nat.cast_pos.mpr Fintype.card_pos)⟩

def register (X : Shape c) (a : X.live) : c.S.F :=
  (Frame.box _ (c.S.F.copy (tray _ (X.live_slot a))) (c.g.R a))

def row (x : Ledger X) (a : X.live) : c.S.X (register X a) :=
  (x a).tile.row (X.live_slot a)

lemma row_order {x y : Ledger X} :
    x ≤ y ↔ ∀ a, row x a ≤ row y a :=
  ⟨fun h a => h a _, fun h a i => h ⟨a,(X.mem_live a).mpr i⟩⟩

variable [RecognitionAPI.{1}]

abbrev L (X : Shape c) (a : X.live) := Obj (c.S.X (register X a))

abbrev Model (X : Shape c) := WProd (L X) (weight X)

def repr (x : Ledger X) : Model X :=
  WProd.mk fun a => cut (row x a) 1

variable [CutAPI.{1}]

lemma ind_repr (x : Ledger X) (a) :
    ind (repr x a) = row x a :=
  ind_cut_one ((x a).ind _)

lemma repr_order {x y : Ledger X} :
    repr x ≤ repr y ↔ x ≤ y := by
  rw [WProd.le_iff,row_order]
  exact forall_congr' fun _ => by rw [← ind_le_ind_iff,ind_repr,ind_repr]

lemma repr_surjective : Function.Surjective (repr (X := X)) := by
  classical
  intro u
  let f (a : X.live) : Chip c.S (c.g.R a) (X.Slot a) :=
    Chip.ofRow (X.live_slot a) (ind (u a)) (isInd_ind _)
  let x : Ledger X := mk fun a =>
    if h : a ∈ X.live then f ⟨a,h⟩ else ⊥
  refine ⟨x,WProd.ext fun a => ?_⟩
  have e : row x a = ind (u a) := by
    dsimp only [row,x,mk]
    rw [dite_eq_left a.2]
    rfl
  change cut (row x a) 1 = _
  rw [e,cut_ind_of_mem _ zero_lt_one le_rfl]

def iso (X : Shape c) : Ledger X ≃o Model X where
  toEquiv := Equiv.ofBijective repr ⟨fun _ _ e =>
    le_antisymm (repr_order.mp e.le) (repr_order.mp e.ge),repr_surjective⟩
  map_rel_iff' := repr_order

lemma iso_len (x : Ledger X) : len (iso X x) = len x := by
  rw [WProd.len_eq,(tally_len x).live X (fun _ _ => Chip.mass_empty _)]
  apply Finset.sum_congr rfl
  intro i _
  change (c.g.weight i * _) * len (repr x i) = _
  rw [mul_assoc,← len_ind,ind_repr,Chip.mass_eq _ (X.live_slot i)]
  rfl

section
local instance strictLedger : Strict (Ledger X) where
  strictMono_len x y h := by
    rw [← iso_len,← iso_len]
    exact strictMono_len ((iso X).lt_iff_lt.mpr h)

local instance metric : MetricSpace (Ledger X) := rankMetric _

lemma isometry : Isometry (iso X) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist _ _ = d1 x y
  rw [dist_eq_d1,d1_eq_sub,d1_eq_sub,← (iso X).map_sup,← (iso X).map_inf,iso_len,iso_len]

local instance : CompleteSpace (Ledger X) :=
  (completeSpace_congr (e := (iso X).toEquiv) isometry.isUniformEmbedding).mpr inferInstance

instance : RankLat (Ledger X) :=
  RankLat.of _ len_bot fun _ _ => rfl
end

def eval (i : X.live) (x : Ledger X) : L X i := iso X x i

def refs (p : Palette X) (i : X.live) : c.S.Ref (register X i) :=
  (p i).ref (X.live_slot i)

def subdegree (p : Palette X) (i : X.live) : Deg (Ledger X) ℝ :=
  (weight X i).val • (c.S.D (refs p i)).comap (eval i)

lemma subdegree_good (p : Palette X) (i : X.live) :
    (subdegree p i).Good := by
  have v : c.S.Valid (refs p i) := (p i).valid _
  unfold subdegree
  apply Deg.Good.smul _ (weight X i).property
  apply (c.S.full_D v).toGood.comap
  · rw [eval,(iso X).map_bot,WProd.bot_apply]
  · intro x y
    unfold eval
    rw [(iso X).map_sup,WProd.sup_apply]
  · intro x y
    unfold eval
    rw [(iso X).map_inf,WProd.inf_apply]
  · exact (WProd.uniformContinuous_apply i).continuous.comp isometry.continuous

lemma reg_repr (p : Palette X) (x : Ledger X) :
    x.Reg ↔ ∀ i : X.live, (c.S.D (refs p i)).Reg (repr x i) := by
  simp only [c.S.D_reg,ind_repr]
  exact ⟨fun h i => h i _,fun h a k => h ⟨a,(X.mem_live a).mpr k⟩⟩

lemma D_eq (p : Palette X) : D p = ∑ i, subdegree p i := by
  apply Deg.ext <;> intro x
  · simp only [Deg.reg_sum,Finset.mem_univ,true_implies]
    exact reg_repr p x
  · rw [Deg.deg_sum]
    change deg p x = _
    rw [(tally_deg p x).live X (fun _ _ => Chip.deg_empty ..)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Chip.deg_eq _ _ (X.live_slot i),← mul_assoc]
    change _ = _ * (c.S.D (refs p i)).deg (repr x i)
    rw [c.S.D_deg,ind_repr]
    rfl

lemma full (p : Palette X) : (D p).Full := by
  apply Deg.Good.full _ reg_top
  rw [D_eq]
  exact Deg.Good.sum fun i _ => subdegree_good p i

lemma dense : Dense {x : Ledger X | x.Reg} := by
  intro x
  choose u hu tu using fun i : X.live => mem_closure_iff_seq_limit.mp
    (c.S.dense_D c.trimmed (refs 0 i) (iso X x i))
  choose y e using fun n => (iso X).surjective (WProd.mk fun i => u i n)
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨y,fun n => (reg_repr 0 _).mpr (fun i => ?_),?_⟩
  · change (c.S.D (refs 0 i)).Reg (iso X (y n) i)
    rw [e]
    exact hu i n
  apply isometry.tendsto_nhds_iff.mpr
  rw [WProd.tendsto_iff]
  simp only [Function.comp_apply,e,WProd.mk_apply]
  exact tu

end Ledger
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingLedgerRank

/- C03.Carpet.Defs -/
noncomputable section FromC03CarpetDefs

section
noncomputable section
namespace Conjectures.Bsd.SeedC03

def Builder.Preadd.transport {O : Type*} {Hom : O → O → Type*}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    {A B : O} (h : A = B) : Hom A B := h ▸ P.id A

structure StudioData where
  Obj : Type 1
  [objMonoid : Monoid Obj]
  Hom : Obj → Obj → Type 1
  [homGroup : ∀ A B, AddCommGroup (Hom A B)]

instance studioMonoid (S : StudioData) : Monoid S.Obj := S.objMonoid
instance studioHom (S : StudioData) (A B) : AddCommGroup (S.Hom A B) := S.homGroup A B

structure Studio extends StudioData, Builder.Preadd Obj Hom where
  zero : Obj
  tensor {A B C D} : Hom A C → Hom B D → Hom (A * B) (C * D)
  braid (A B) : Hom (A * B) (B * A)

  id_zero : id zero = 0
  tensor_id (A B) : tensor (id A) (id B) = id (A * B)
  tensor_comp {A B C D E F}
      (f : Hom C E) (g : Hom D F) (h : Hom A C) (k : Hom B D) :
    tensor (comp f h) (comp g k) = comp (tensor f g) (tensor h k)
  tensor_add {A B C D} (f : Hom A C) (g h : Hom B D) :
    tensor f (g + h) = tensor f g + tensor f h
  tensor_one {A B} (f : Hom A B) :
    comp (toPreadd.transport (mul_one B)) (tensor f (id 1)) =
      comp f (toPreadd.transport (mul_one A))
  one_tensor {A B} (f : Hom A B) :
    comp (toPreadd.transport (one_mul B)) (tensor (id 1) f) =
      comp f (toPreadd.transport (one_mul A))
  tensor_assoc {A B C D E F} (f : Hom A D) (g : Hom B E) (h : Hom C F) :
    comp (toPreadd.transport (mul_assoc D E F)) (tensor (tensor f g) h) =
      comp (tensor f (tensor g h)) (toPreadd.transport (mul_assoc A B C))
  braid_braid (A B) : comp (braid B A) (braid A B) = id (A * B)
  braid_nat {A B C D} (f : Hom A C) (g : Hom B D) :
    comp (braid C D) (tensor f g) = comp (tensor g f) (braid A B)
  braid_mul (A B C) :
    braid (A * B) C =
      comp (toPreadd.transport (mul_assoc C A B))
        (comp (tensor (braid A C) (id B))
          (comp (toPreadd.transport (mul_assoc A C B).symm)
            (comp (tensor (id A) (braid B C))
              (toPreadd.transport (mul_assoc A B C)))))

namespace Studio
variable (S : Studio) {A B C : S.Obj}

def whisker (H : S.Obj) (f : S.Hom A B) := S.tensor (S.id H) f

def IsIso (f : S.Hom A B) : Prop :=
  ∃ g, S.comp g f = S.id A ∧ S.comp f g = S.id B
end Studio

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure CarpetData (S : Studio) where
  Cut : S.Obj → Type 1
  [rankLat : ∀ A, RankLat (Cut A)]

instance carpetRank {S : Studio} (P : CarpetData S) (A) : RankLat (P.Cut A) := P.rankLat A

structure Carpet (S : Studio) extends CarpetData S, Builder.Seed S.toPreadd Cut where

  right {A} (x : Cut A) (B : S.Obj) : Cut (A * B)
  D (A) : Deg (Cut A) ℝ

  full (A) : (D A).Full
  rank_nullity {A B} (f : S.Hom A B) (x y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y)
  rk_one : len (⊤ : Cut 1) = 1
  len_right {A} (x : Cut A) (B) : len (right x B) = len x * len (⊤ : Cut B)
  right_top (A B) : right (⊤ : Cut A) B = ⊤
  right_sup {A} (x y : Cut A) (B) : right (x ⊔ y) B = right x B ⊔ right y B
  right_one {A} (x : Cut A) : map (S.transport (mul_one A)) (right x 1) = x
  right_mul {A} (x : Cut A) (B C) :
    map (S.transport (mul_assoc A B C)) (right (right x B) C) = right x (B * C)
  right_map {A B} (f : S.Hom A B) (x) (C) :
    right (map f x) C = map (S.tensor f (S.id C)) (right x C)
  map_whisker_right_le {A B C} (x : Cut A) (g : S.Hom B C) :
    map (S.whisker A g) (right x B) ≤ right x C

namespace Carpet

variable {S : Studio} (P : Carpet S)

section
variable {A B C : S.Obj}

abbrev Reg (x : P.Cut A) := (P.D A).Reg x
abbrev deg (x : P.Cut A) := (P.D A).deg x
abbrev rk (A : S.Obj) := len (⊤ : P.Cut A)
abbrev total (A : S.Obj) := P.deg (⊤ : P.Cut A)

def graph (f : S.Hom A B) : P.Cut (S.plus A B) :=
  P.map (S.pair (S.id A) f) ⊤

def block (i : S.Hom A C) (j : S.Hom B C) (x : P.Cut A) (y : P.Cut B) :=
  P.map i x ⊔ P.map j y

def plus (x : P.Cut A) (y : P.Cut B) :=
  P.block (S.inl A B) (S.inr A B) x y

def left (A : S.Obj) (y : P.Cut B) := P.map (S.braid B A) (P.right y A)

def box (x : P.Cut A) (y : P.Cut B) := P.right x B ⊓ P.left A y

def elbow (x x' : P.Cut A) (y y' : P.Cut B) :=
  P.box x y' ⊔ P.box x' y

def prediction (x : P.Cut A) (y : P.Cut B) :=
  P.deg x * len y + len x * P.deg y

structure Split (i : S.Hom A C) (j : S.Hom B C) : Prop where
  reg (x y) : P.Reg (P.block i j x y) ↔ P.Reg x ∧ P.Reg y
  deg {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y →
    P.deg (P.block i j x y) = P.deg x + P.deg y

structure Move (f : S.Hom A B) (k : ℝ) : Prop where
  reg (x) : P.Reg (P.map f x) ↔ P.Reg x
  lip {x y : P.Cut A} : P.Reg x → P.Reg y →
    |(P.deg (P.map f x) - P.deg x) - (P.deg (P.map f y) - P.deg y)| ≤ k * dist x y

structure Glide (f : S.Hom A B) (k : ℝ) : Prop where
  iso : S.IsIso f
  nonneg : 0 ≤ k
  move_whisker (H) : P.Move (S.whisker H f) k

structure Neutral (A : S.Obj) : Prop where
  total : P.total A = 0
  nonpos {x : P.Cut A} : P.Reg x → P.deg x ≤ 0

end

structure Sym : Prop where
  split_ctx (H A B) :
    P.Split (S.whisker H (S.inl A B)) (S.whisker H (S.inr A B))
  braid_ctx (H A B) : P.Move (S.whisker H (S.braid A B)) 0

structure Pure : Prop where
  len_box {A B} (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len x * len y

structure Grid : Prop where
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.Reg (P.box x y)
  deg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.deg (P.box x y) = P.prediction x y
  deg_cylinders {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y →
    P.deg (P.right x B ⊔ P.left A y) =
      P.deg (P.right x B) + P.deg (P.left A y) - P.deg (P.box x y)

structure Input (N : S.Obj → Prop) : Prop extends P.Sym, P.Pure, P.Grid where
  reg_graph {A B} (f : S.Hom A B) : P.Reg (P.graph f)
  dense (A) : Dense {x : P.Cut A | P.Reg x}
  one : N 1
  mul {A B} : N A → N B → N (A * B)
  neutral {A} : N A → P.Neutral A
  vary (A) : ∃ B, N B ∧ ∃ (f : S.Hom A B) (k : ℝ), P.Glide f k

end Carpet

end Conjectures.Bsd.SeedC03

end
end
end FromC03CarpetDefs

/- C03.Carpet.Standard -/
noncomputable section FromC03CarpetStandard

section
noncomputable section
namespace Conjectures.Bsd.SeedC03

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

end Conjectures.Bsd.SeedC03

end
end
end FromC03CarpetStandard

/- C03.Carpet.Studio -/
noncomputable section FromC03CarpetStudio

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Studio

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
  rw [S.braid_nat, S.tensor_add, S.distributeAfter, S.comp_add, S.braid_nat, S.braid_nat]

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

end Conjectures.Bsd.SeedC03.Studio

end
end
end FromC03CarpetStudio

/- C03.Casting.Carpet -/
noncomputable section FromC03CastingCarpet

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ribbon
variable (X Y : Shape c)

def inl : Ribbon X (X.plus Y) :=
  mk fun a => Wire.fwd _ (X.inl Y a)

def inr : Ribbon Y (X.plus Y) :=
  mk fun a => Wire.fwd _ (X.inr Y a)

def fst : Ribbon (X.plus Y) X :=
  mk fun a => Wire.back _ (X.inl Y a)

def snd : Ribbon (X.plus Y) Y :=
  mk fun a => Wire.back _ (X.inr Y a)

lemma unit_zero : unit (0 : Shape c) = 0 :=
  ext fun _ => Matrix.ext fun i => isEmptyElim i

end Ribbon

namespace Loom

def preadd (c : Loom) :
    Builder.Preadd (Symbol c) (fun A B => Ribbon A.shape B.shape) :=
  { distributeAfter _ _ _ := Ribbon.ext fun _ => Matrix.add_mul ..
    id A := .unit A.shape
    comp := Ribbon.comp
    plus := Symbol.plus
    inl A B := .inl A.shape B.shape
    inr A B := .inr A.shape B.shape
    fst A B := .fst A.shape B.shape
    snd A B := .snd A.shape B.shape
    id_comp := Ribbon.unit_comp
    comp_id := Ribbon.comp_unit
    comp_assoc _ _ _ := Ribbon.ext fun _ => Matrix.mul_assoc ..
    comp_add _ _ _ := Ribbon.ext fun _ => Matrix.mul_add ..
    fst_inl A B := Ribbon.ext fun a => (A.shape.fork B.shape a).ll
    fst_inr A B := Ribbon.ext fun a => (A.shape.fork B.shape a).lr
    snd_inl A B := Ribbon.ext fun a => (A.shape.fork B.shape a).rl
    snd_inr A B := Ribbon.ext fun a => (A.shape.fork B.shape a).rr
    biprod A B := Ribbon.ext fun a => (A.shape.fork B.shape a).split }

lemma preadd_transport {A B : Symbol c} (h : A = B) :
    c.preadd.transport h = Ribbon.cast (congrArg Symbol.shape h) := by
  subst B; exact Ribbon.cast_rfl.symm

def studio (c : Loom) : Studio where
  Obj := Symbol c
  Hom A B := Ribbon A.shape B.shape
  toPreadd := c.preadd
  zero := Symbol.blank 0
  tensor := Ribbon.tensor
  braid A B := Ribbon.braid A.shape B.shape
  id_zero := Ribbon.unit_zero
  tensor_id A B := Ribbon.tensor_unit A.shape B.shape
  tensor_comp f g h k := Ribbon.tensor_comp h f k g
  tensor_add := Ribbon.tensor_add
  tensor_one f := by simp only [preadd_transport]; exact Ribbon.tensor_one f
  one_tensor f := by simp only [preadd_transport]; exact Ribbon.one_tensor f
  tensor_assoc f g h := by simp only [preadd_transport]; exact Ribbon.tensor_assoc f g h
  braid_braid A B := Ribbon.braid_braid A.shape B.shape
  braid_nat := Ribbon.braid_nat
  braid_mul A B C := by simp only [preadd_transport]; exact Ribbon.hex A.shape B.shape C.shape

lemma transport {A B : c.studio.Obj} (h : A = B) :
    c.studio.transport h = Ribbon.cast (congrArg Symbol.shape h) :=
  preadd_transport h

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

open Ledger

def carpet (c : Loom) : Carpet c.studio where
  Cut A := Ledger A.shape
  map := Ledger.map
  comap := Ledger.comap
  gc f := gc f
  map_id := map_unit
  map_comp := map_comp
  map_zero _ _ := map_zero
  map_sub := map_sub_le
  right x B := Ledger.right x B.shape
  D A := D A.pal
  full A := full A.pal
  rank_nullity := rank_nullity
  rk_one := (rk_dot (1 : c.g.G)).trans c.g.weight_one
  len_right x B := len_right x B.shape
  right_top A B := right_top A.shape B.shape
  right_sup x y B := right_sup x y B.shape
  right_one x := by rw [transport]; exact right_one x
  right_mul x B C := by rw [transport]; exact right_mul x B.shape C.shape
  right_map f x C := right_map f x C.shape
  map_whisker_right_le := passive

lemma left (A : c.studio.Obj) {B} (y : c.carpet.Cut B) :
    c.carpet.left A y = Ledger.left A.shape y :=
  swap y A.shape

lemma isPure (c : Loom) : c.carpet.Pure where
  len_box x y := by
    rw [Carpet.box,left]
    exact len_grid x y

lemma grid (c : Loom) [Stage.GridTheory] : c.carpet.Grid where
  reg_box {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).1
  deg_box {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).2.1
  deg_cylinders {A B} _ _ hx hy := by
    rw [Carpet.box,left]
    exact (Ledger.grid A.pal B.pal hx hy).2.2

lemma clean_graph {A B} (f : c.studio.Hom A B) :
    Clean (c.carpet.graph f) :=
  clean_top.map _

lemma reg_graph {A B} (f : c.studio.Hom A B) :
    c.carpet.Reg (c.carpet.graph f) :=
  (clean_graph f).reg

end Loom
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingCarpet
