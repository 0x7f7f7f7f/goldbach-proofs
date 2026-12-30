import Conjectures.Bsd.PortErStripZeroFree.L002
import Conjectures.Bsd.PortErStripZeroFree.L003

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Classes/LinearRelations.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι ι' κ κ' μ ν : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite ν]

namespace Lin.Sub
variable {R S : L.Sub (ι ⊕ κ)} {x x' : ι → L.M} {y y' : κ → L.M}

def Rel (R : L.Sub (ι ⊕ κ)) (x : ι → L.M) (y : κ → L.M) : Prop := Sum.elim x y ∈ R

theorem mem_iff_rel {v} : v ∈ R ↔ R.Rel (fun i => v (.inl i)) fun k => v (.inr k) := by rw [Rel]; congr!; ext (_ | _) <;> rfl
theorem rel_le_iff : R ≤ S ↔ ∀ x y, R.Rel x y → S.Rel x y := ⟨fun h _ _ r => h r, fun h _ m => mem_iff_rel.2 (h _ _ (mem_iff_rel.1 m))⟩
theorem rel_ext (h : ∀ x y, R.Rel x y ↔ S.Rel x y) : R = S := ext fun _ => by simp only [mem_iff_rel, h]
@[simp] theorem Rel.zero : R.Rel 0 0 := by simp [Rel]
theorem Rel.add (h : R.Rel x y) (h' : R.Rel x' y') : R.Rel (x + x') (y + y') := mem_iff_rel.1 (add_mem (s := R) h h')
theorem Rel.sub (h : R.Rel x y) (h' : R.Rel x' y') : R.Rel (x - x') (y - y') := mem_iff_rel.1 (sub_mem (H := R) h h')
theorem Rel.neg (h : R.Rel x y) : R.Rel (-x) (-y) := mem_iff_rel.1 (neg_mem (s := R) h)

theorem mem_map_fst : x ∈ R.map .fst ↔ ∃ y, R.Rel x y :=
  ⟨by rintro ⟨v, h, rfl⟩; exact ⟨_, by simpa using mem_iff_rel.1 h⟩, fun ⟨_, h⟩ => ⟨_, h, by simp⟩⟩
theorem mem_map_snd : y ∈ R.map .snd ↔ ∃ x, R.Rel x y :=
  ⟨by rintro ⟨v, h, rfl⟩; exact ⟨_, by simpa using mem_iff_rel.1 h⟩, fun ⟨_, h⟩ => ⟨_, h, by simp⟩⟩

def relImage (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : L.Sub κ := (X.comap .fst ⊓ R).map .snd
def relPreimage (R : L.Sub (ι ⊕ κ)) (Y : L.Sub κ) : L.Sub ι := (Y.comap .snd ⊓ R).map .fst
def relSymm (R : L.Sub (ι ⊕ κ)) : L.Sub (κ ⊕ ι) := R.comap (.pair .snd .fst)

def relComp (S : L.Sub (κ ⊕ μ)) (R : L.Sub (ι ⊕ κ)) : L.Sub (ι ⊕ μ) :=
  (R.comap (Mat.fst.prod 1) ⊓ S.relSymm.comap (Mat.snd.prod 1) : L.Sub ((ι ⊕ μ) ⊕ κ)).map .fst

def relProd (R : L.Sub (ι ⊕ κ)) (S : L.Sub (ι' ⊕ κ')) : L.Sub ((ι ⊕ ι') ⊕ (κ ⊕ κ')) := R.comap (.prod .fst .fst) ⊓ S.comap (.prod .snd .snd)

def relOfMat (f : Mat ι κ) : L.Sub (ι ⊕ κ) := ker (f.comp .fst - .snd)

@[simp] theorem rel_inf : (R ⊓ S).Rel x y ↔ R.Rel x y ∧ S.Rel x y := .rfl
@[simp] theorem rel_prod {X : L.Sub ι} {Y : L.Sub κ} : (X.prod Y).Rel x y ↔ x ∈ X ∧ y ∈ Y := by simp [Rel]
@[simp] theorem rel_comap_fst {X : L.Sub ι} : (X.comap .fst).Rel x y ↔ x ∈ X := by simp [Rel]
@[simp] theorem rel_comap_snd {Y : L.Sub κ} : (Y.comap .snd).Rel x y ↔ y ∈ Y := by simp [Rel]
@[simp] theorem rel_comap_prod {f : Mat ι' ι} {g : Mat κ' κ} {x y} : (R.comap (f.prod g)).Rel x y ↔ R.Rel (f.app x) (g.app y) := by simp [Rel]
@[simp] theorem rel_relSymm : R.relSymm.Rel y x ↔ R.Rel x y := by simp [Rel, relSymm]
@[simp] theorem rel_relOfMat {f : Mat ι κ} : (relOfMat f).Rel x y ↔ f.app x = y := by simp [Rel, relOfMat, sub_eq_zero]
@[simp] theorem rel_relComp {S : L.Sub (κ ⊕ μ)} {z} : (S.relComp R).Rel x z ↔ ∃ y, R.Rel x y ∧ S.Rel y z := mem_map_fst.trans (by simp)
@[simp] theorem rel_relProd {S : L.Sub (ι' ⊕ κ')} {x y} : (R.relProd S).Rel x y ↔
    R.Rel (fun i => x (.inl i)) (fun k => y (.inl k)) ∧ S.Rel (fun i => x (.inr i)) fun k => y (.inr k) := by simp [relProd]
@[simp] theorem mem_relImage {X : L.Sub ι} : y ∈ R.relImage X ↔ ∃ x ∈ X, R.Rel x y := mem_map_snd.trans (by simp)
@[simp] theorem mem_relPreimage {Y : L.Sub κ} : x ∈ R.relPreimage Y ↔ ∃ y ∈ Y, R.Rel x y := mem_map_fst.trans (by simp)

theorem relImage_mono {X Y : L.Sub ι} (h : R ≤ S) (h' : X ≤ Y) : R.relImage X ≤ S.relImage Y := by unfold relImage; exact map_mono _ (inf_le_inf (comap_mono _ h') h)
theorem relPreimage_mono {X Y : L.Sub κ} (h : R ≤ S) (h' : X ≤ Y) : R.relPreimage X ≤ S.relPreimage Y := by unfold relPreimage; exact map_mono _ (inf_le_inf (comap_mono _ h') h)

variable (R) (S : L.Sub (κ ⊕ μ)) (X : L.Sub ι) (Y : L.Sub κ)

@[simp] theorem relSymm_relSymm : R.relSymm.relSymm = R := rel_ext (by simp)
@[simp] theorem relImage_relSymm : R.relSymm.relImage Y = R.relPreimage Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem relPreimage_relSymm : R.relSymm.relPreimage X = R.relImage X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem relImage_relOfMat (f : Mat ι κ) : (relOfMat f).relImage X = X.map f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem relPreimage_relOfMat (f : Mat ι κ) : (relOfMat f).relPreimage Y = Y.comap f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem relImage_relComp : (S.relComp R).relImage X = S.relImage (R.relImage X) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp; grind
@[simp] theorem relPreimage_relComp (Z : L.Sub μ) : (S.relComp R).relPreimage Z = R.relPreimage (S.relPreimage Z) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp; grind
theorem relSymm_relComp : (S.relComp R).relSymm = R.relSymm.relComp S.relSymm := rel_ext (by simp [and_comm])
theorem relComp_assoc (T : L.Sub (μ ⊕ ν)) : (T.relComp S).relComp R = T.relComp (S.relComp R) := rel_ext fun _ _ => by simp; grind
theorem relImage_top : R.relImage ⊤ = R.map .snd := by simp [relImage]
theorem relPreimage_top : R.relPreimage ⊤ = R.map .fst := by simp [relPreimage]
theorem relImage_bot : R.relImage ⊥ = R.comap .inr := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Rel]
theorem relPreimage_bot : R.relPreimage ⊥ = R.comap .inl := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Rel]
@[simp] theorem relImage_relProd (S : L.Sub (ι' ⊕ κ')) (Y : L.Sub ι') : (R.relProd S).relImage (X.prod Y) = (R.relImage X).prod (S.relImage Y) := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_relImage, mem_prod, rel_relProd]
  exact ⟨fun ⟨a, h, h'⟩ => ⟨⟨_, h.1, h'.1⟩, _, h.2, h'.2⟩, fun ⟨⟨a, h, h'⟩, b, k, k'⟩ => ⟨Sum.elim a b, ⟨h, k⟩, h', k'⟩⟩

end Lin.Sub

section transport
variable {R : L.Sub (ι ⊕ κ)} {R' : L.Sub (ι' ⊕ κ')} {S : L.Sub (κ ⊕ μ)} {X : L.Sub ι} {Y : L.Sub κ} {f : Mat ι κ}

namespace Class
variable (P : Class L)
theorem relImage (h : P R) (h' : P X) : P (R.relImage X) := P.map (P.inf (P.comap h') h)
theorem relPreimage (h : P R) (h' : P Y) : P (R.relPreimage Y) := P.map (P.inf (P.comap h') h)
theorem relSymm (h : P R) : P R.relSymm := P.comap h
theorem relComp (h : P S) (h' : P R) : P (S.relComp R) := P.map (P.inf (P.comap h') (P.comap (P.comap h)))
theorem relProd (h : P R) (h' : P R') : P (R.relProd R') := P.inf (P.comap h) (P.comap h')
@[simp] theorem relOfMat : P (relOfMat f : L.Sub _) := P.comap P.bot
end Class

namespace PHom
variable {P : Class L} (φ : PHom P L')
@[simp] theorem map_relImage (h : P R) (h' : P X) : φ (R.relImage X) = (φ R).relImage (φ X) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [relImage]
@[simp] theorem map_relPreimage (h : P R) (h' : P Y) : φ (R.relPreimage Y) = (φ R).relPreimage (φ Y) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [relPreimage]
@[simp] theorem map_relSymm (h : P R) : φ R.relSymm = (φ R).relSymm := φ.map_comap _ h
@[simp] theorem map_relComp (h : P S) (h' : P R) : φ (S.relComp R) = (φ S).relComp (φ R) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [relComp, relSymm]
@[simp] theorem map_relProd (h : P R) (h' : P R') : φ (R.relProd R') = (φ R).relProd (φ R') := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [relProd]
@[simp] theorem map_relOfMat : φ (relOfMat f) = relOfMat f := by simp [relOfMat]
end PHom

namespace Hom
variable (φ : Hom L L')
@[simp] theorem map_relImage : φ (R.relImage X) = (φ R).relImage (φ X) := by simp [relImage]
@[simp] theorem map_relPreimage : φ (R.relPreimage Y) = (φ R).relPreimage (φ Y) := by simp [relPreimage]
@[simp] theorem map_relSymm : φ R.relSymm = (φ R).relSymm := φ.map_comap ..
@[simp] theorem map_relComp : φ (S.relComp R) = (φ S).relComp (φ R) := by simp [relComp]
@[simp] theorem map_relProd : φ (R.relProd R') = (φ R).relProd (φ R') := by simp [relProd]
@[simp] theorem map_relOfMat : φ (relOfMat f) = relOfMat f := by simp [relOfMat]
end Hom

end transport

variable [Ranked L] (R R' : L.Sub (ι ⊕ κ)) (X X' : L.Sub ι) (Y Y' : L.Sub κ)

theorem rk_map_fst_add : rk (R.map .fst) + rk (R.comap .inr) = rk R := by
  rw [← rk_exact .fst R, add_comm, ← rk_map_eq (f := (.inr : Mat κ (ι ⊕ κ))) fun x _ h => by simpa [funext_iff] using h,
    map_comap_eq, map_inr, ker, comap_fst, inf_comm]

theorem rk_map_snd_add : rk (R.map .snd) + rk (R.comap .inl) = rk R := by
  rw [← rk_exact .snd R, add_comm, ← rk_map_eq (f := (.inl : Mat ι (ι ⊕ κ))) fun x _ h => by simpa [funext_iff] using h,
    map_comap_eq, map_inl, ker, comap_snd, inf_comm]

theorem rk_relImage : rk (R.relImage X) = rk (X ⊓ R.map .fst) - rk (X ⊓ R.comap .inl) + rk (R.comap .inr) := by
  have a := rk_map_fst_add (X.comap .fst ⊓ R)
  have b := rk_map_snd_add (X.comap .fst ⊓ R)
  rw [show (X.comap .fst ⊓ R).comap .inl = X ⊓ R.comap .inl by apply GaussianFoundations.Lin.Sub.ext; intro; simp] at b
  rw [show (X.comap .fst ⊓ R).comap .inr = R.comap .inr by apply GaussianFoundations.Lin.Sub.ext; intro; simp] at a
  rw [inf_comm X, ← map_inf_comap, inf_comm R, relImage]; linarith

@[simp] theorem rk_relSymm : rk R.relSymm = rk R := by
  rw [← rk_map_fst_add, ← rk_map_snd_add R, ← relPreimage_top, ← relImage_bot, relPreimage_relSymm, relImage_relSymm, relImage_top, relPreimage_bot]

theorem exc_relImage_le₂ : exc (R.relImage X) (R'.relImage X') ≤ exc R R' + exc X X' := by
  unfold relImage; grw [excess_map_le₃, excess_inf_inf, excess_comap_le₄, add_comm]
theorem excess_relPreimage_le : exc (R.relPreimage Y) (R'.relPreimage Y') ≤ exc R R' + exc Y Y' := by
  unfold relPreimage; grw [excess_map_le₃, excess_inf_inf, excess_comap_le₄, add_comm]
theorem dist_relImage : dist (R.relImage X) (R'.relImage X') ≤ dist R R' + dist X X' := by
  unfold relImage; grw [dist_map_le, dist_inf_inf, dist_comap_le, add_comm]
theorem dist_relPreimage : dist (R.relPreimage Y) (R'.relPreimage Y') ≤ dist R R' + dist Y Y' := by
  unfold relPreimage; grw [dist_map_le, dist_inf_inf, dist_comap_le, add_comm]

namespace Lin.Sub
variable {T : Type*} [TopologicalSpace T] {R : T → L.Sub (ι ⊕ κ)} {S : T → L.Sub (κ ⊕ μ)} {X : T → L.Sub ι} {Y : T → L.Sub κ}

theorem continuous_relSymm : Continuous (relSymm : L.Sub (ι ⊕ κ) → _) := continuous_comap _
theorem continuous_relImage (h : Continuous R) (h' : Continuous X) : Continuous fun t => (R t).relImage (X t) := by
  unfold relImage; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; (have fRule := @Lin.Sub.continuous_comap; fun_prop))
theorem continuous_relPreimage (h : Continuous R) (h' : Continuous Y) : Continuous fun t => (R t).relPreimage (Y t) := by
  unfold relPreimage; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; (have fRule := @Lin.Sub.continuous_comap; fun_prop))
theorem continuous_relComp (h : Continuous S) (h' : Continuous R) : Continuous fun t => (S t).relComp (R t) := by
  unfold relComp; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; (have fRule := @Lin.Sub.continuous_comap; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_relSymm; fun_prop)))

end Lin.Sub
end GaussianFoundations
end
end

-- Classes/GraphMaps.lean
section
noncomputable section
abbrev GraphSubtraction (α : Type) := Sub α
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι ι' κ κ' μ ν α β : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite ν] [Finite α] [Finite β]

structure Lin.Map (L : Lin) (ι κ : Type) where
  toFun : (ι → L.M) → κ → L.M
  exists_graph : ∃ R : L.Sub (ι ⊕ κ), ∀ x y, R.Rel x y ↔ toFun x = y

namespace Lin.Map

instance : FunLike (L.Map ι κ) (ι → L.M) (κ → L.M) := ⟨toFun, by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl⟩

theorem ext {f g : L.Map ι κ} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

def graph (f : L.Map ι κ) : L.Sub (ι ⊕ κ) := f.exists_graph.choose

@[simp] theorem rel_graph {f : L.Map ι κ} {x y} : f.graph.Rel x y ↔ f x = y := f.exists_graph.choose_spec x y
theorem mem_graph {f : L.Map ι κ} {v} : v ∈ f.graph ↔ (f fun i => v (.inl i)) = fun k => v (.inr k) := mem_iff_rel.trans rel_graph
theorem graph_injective : Function.Injective (graph : L.Map ι κ → _) := fun f g h => ext fun x => by rw [← rel_graph, h, rel_graph]

instance : AddMonoidHomClass (L.Map ι κ) (ι → L.M) (κ → L.M) where
  map_add _ _ _ := rel_graph.1 ((rel_graph.2 rfl).add (rel_graph.2 rfl))
  map_zero _ := rel_graph.1 .zero

@[simp] theorem map_fun_zero (f : L.Map ι κ) : (f fun _ => 0) = 0 := map_zero f

def copy (f : L.Map ι κ) (F : (ι → L.M) → κ → L.M) (h : ∀ x, f x = F x) : L.Map ι κ := ⟨F, f.graph, by simp [h]⟩

def ofGraph (R : L.Sub (ι ⊕ κ)) (total : R.map .fst = ⊤) (functional : R.comap .inr = ⊥) : L.Map ι κ :=
  have h x : ∃ y, R.Rel x y := mem_map_fst.1 (total ▸ mem_top)
  ⟨fun x => (h x).choose, R, fun x y => ⟨fun r => by
    rw [← sub_eq_zero, ← mem_bot, ← functional, ← relImage_bot]; simpa using (h x).choose_spec.sub r, fun e => e ▸ (h x).choose_spec⟩⟩

@[simp] theorem graph_ofGraph (R : L.Sub (ι ⊕ κ)) (t u) : (ofGraph R t u).graph = R := by
  have h x : R.Rel x (ofGraph R t u x) := (mem_map_fst.1 (t ▸ mem_top)).choose_spec
  refine rel_ext fun x y => rel_graph.trans ⟨fun e => e ▸ h x, fun r => ?_⟩
  have := (h x).sub r
  rw [sub_self, Sub.Rel] at this
  exact sub_eq_zero.1 (u.le (by simpa using this))

@[simp] theorem graph_total (f : L.Map ι κ) : f.graph.map .fst = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [← relPreimage_top]
@[simp] theorem graph_functional (f : L.Map ι κ) : f.graph.comap .inr = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [← relImage_bot, eq_comm]

def ofMat (f : Mat ι κ) : L.Map ι κ := ⟨f.app, relOfMat f, by simp⟩
def comp (g : L.Map κ μ) (f : L.Map ι κ) : L.Map ι μ := ⟨fun x => g (f x), g.graph.relComp f.graph, by simp⟩

def prod (f : L.Map ι ι') (g : L.Map κ κ') : L.Map (ι ⊕ κ) (ι' ⊕ κ') :=
  ⟨fun x => Sum.elim (f fun i => x (.inl i)) (g fun k => x (.inr k)), f.graph.relProd g.graph, by simp [funext_iff]⟩

def tuple (f : α → L.Map ι κ) : L.Map ι (α × κ) :=
  ⟨fun x p => f p.1 x p.2, inter fun a => (f a).graph.comap (.prod 1 (.pull (a, ·))), fun x y => by simp [Sub.Rel, mem_graph, funext_iff]⟩

@[simp] theorem copy_apply (f : L.Map ι κ) (F h x) : f.copy F h x = F x := rfl
@[simp] theorem ofMat_apply (f : Mat ι κ) (x : ι → L.M) : ofMat f x = f.app x := rfl
@[simp] theorem comp_apply (g : L.Map κ μ) (f : L.Map ι κ) (x) : g.comp f x = g (f x) := rfl
@[simp] theorem prod_apply (f : L.Map ι ι') (g : L.Map κ κ') (x) : f.prod g x = Sum.elim (f fun i => x (.inl i)) (g fun k => x (.inr k)) := rfl
@[simp] theorem tuple_apply (f : α → L.Map ι κ) (x) : tuple f x = fun p => f p.1 x p.2 := rfl

def pair (f : L.Map ι κ) (g : L.Map ι μ) : L.Map ι (κ ⊕ μ) := (f.prod g).comp (ofMat (.pair 1 1))
def copair (f : L.Map ι μ) (g : L.Map κ μ) : L.Map (ι ⊕ κ) μ := (ofMat (.fst + .snd)).comp (f.prod g)

def pi (f : α → L.Map ι κ) : L.Map (α × ι) (α × κ) := tuple fun a => (f a).comp (ofMat (.pull (a, ·)))

def cotuple (f : α → L.Map ι κ) : L.Map (α × ι) κ := (ofMat (.sumFst α)).comp (pi f)

def matrix (f : β → α → L.Map ι κ) : L.Map (α × ι) (β × κ) := tuple fun b => cotuple (f b)

def right (α : Type) [Finite α] (f : L.Map ι κ) : L.Map (α × ι) (α × κ) := pi fun _ => f

def left (α : Type) [Finite α] (f : L.Map ι κ) : L.Map (ι × α) (κ × α) := (ofMat (.pull .swap)).comp ((f.right α).comp (ofMat (.pull .swap)))

@[simp] theorem pair_apply (f : L.Map ι κ) (g : L.Map ι μ) (x) : f.pair g x = Sum.elim (f x) (g x) := by simp [pair]
@[simp] theorem copair_apply (f : L.Map ι μ) (g : L.Map κ μ) (x) : f.copair g x = (f fun i => x (.inl i)) + g fun k => x (.inr k) := by
  simp [copair]
@[simp] theorem pi_apply (f : α → L.Map ι κ) (x) : pi f x = fun p => f p.1 (fun i => x (p.1, i)) p.2 := by simp [pi]
@[simp] theorem cotuple_apply [Fintype α] (f : α → L.Map ι κ) (x) : cotuple f x = fun k => ∑ a, f a (fun i => x (a, i)) k := by simp [cotuple]
@[simp] theorem matrix_apply [Fintype α] (f : β → α → L.Map ι κ) (x) : matrix f x = fun p => ∑ a, f p.1 a (fun i => x (a, i)) p.2 := by
  simp [matrix]
@[simp] theorem right_apply (f : L.Map ι κ) (x) : f.right α x = fun p => f (fun i => x (p.1, i)) p.2 := pi_apply ..
@[simp] theorem left_apply (f : L.Map ι κ) (x) : f.left α x = fun p => f (fun i => x (i, p.2)) p.1 := by simp [left]

instance instZero : Zero (L.Map ι κ) := ⟨(ofMat 0).copy (fun _ => 0) (by simp)⟩
instance instAdd : Add (L.Map ι κ) := ⟨fun f g => ((ofMat (.fst + .snd)).comp (f.pair g)).copy (fun x => f x + g x) (by simp)⟩
instance instSub : GraphSubtraction (L.Map ι κ) := ⟨fun f g => ((ofMat (.fst - .snd)).comp (f.pair g)).copy (fun x => f x - g x) (by simp)⟩
instance instNeg : Neg (L.Map ι κ) := ⟨fun f => ((ofMat (-1)).comp f).copy (fun x => -f x) (by simp)⟩
instance instSMulNat : SMul ℕ (L.Map ι κ) := ⟨fun n f => ((ofMat (n • 1)).comp f).copy (fun x => n • f x) (by simp)⟩
instance instSMulInt : SMul ℤ (L.Map ι κ) := ⟨fun n f => ((ofMat (n • 1)).comp f).copy (fun x => n • f x) (by simp)⟩
instance instAddCommGroup : AddCommGroup (L.Map ι κ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instRing : Ring (L.Map ι ι) where
  __ := (inferInstance : AddCommGroup (L.Map ι ι))
  one := (ofMat 1).copy (fun x => x) (by simp)
  mul := comp
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  zero_mul _ := rfl
  mul_zero f := ext fun _ => map_zero f
  left_distrib f _ _ := ext fun _ => map_add f ..
  right_distrib _ _ _ := rfl

section
variable (f f' : L.Map ι κ) (g g' : L.Map κ μ) (x : ι → L.M)

@[simp] theorem zero_apply : (0 : L.Map ι κ) x = 0 := rfl
@[simp] theorem add_apply : (f + f') x = f x + f' x := rfl
@[simp] theorem sub_apply : (f - f') x = f x - f' x := rfl
@[simp] theorem neg_apply : (-f) x = -f x := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) : (n • f) x = n • f x := rfl
@[simp] theorem one_apply : (1 : L.Map ι ι) x = x := rfl
@[simp] theorem mul_apply (f g : L.Map ι ι) : (f * g) x = f (g x) := rfl
@[simp] theorem sum_apply {β : Type*} (s : Finset β) (f : β → L.Map ι κ) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction <;> simp [*]

theorem mul_eq_comp (f g : L.Map ι ι) : f * g = f.comp g := rfl
theorem comp_assoc (h : L.Map μ ν) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] theorem comp_one : f.comp 1 = f := rfl
@[simp] theorem one_comp : comp 1 f = f := rfl
@[simp] theorem zero_comp : (0 : L.Map κ μ).comp f = 0 := rfl
@[simp] theorem comp_zero : g.comp (0 : L.Map ι κ) = 0 := by apply GaussianFoundations.Lin.Map.ext; intro; simp
theorem add_comp : (g + g').comp f = g.comp f + g'.comp f := rfl
theorem sub_comp : (g - g').comp f = g.comp f - g'.comp f := rfl
theorem comp_add : g.comp (f + f') = g.comp f + g.comp f' := by apply GaussianFoundations.Lin.Map.ext; intro; simp
theorem comp_sub : g.comp (f - f') = g.comp f - g.comp f' := by apply GaussianFoundations.Lin.Map.ext; intro; simp
@[simp] theorem ofMat_zero : (ofMat 0 : L.Map ι κ) = 0 := by apply GaussianFoundations.Lin.Map.ext; intro; simp
@[simp] theorem ofMat_one : (ofMat 1 : L.Map ι ι) = 1 := by apply GaussianFoundations.Lin.Map.ext; intro; simp

theorem graph_ofMat (f : Mat ι κ) : (ofMat f : L.Map ι κ).graph = relOfMat f := rel_ext (by simp)
theorem graph_comp : (g.comp f).graph = g.graph.relComp f.graph := rel_ext (by simp)
theorem graph_prod (g : L.Map ι' κ') : (f.prod g).graph = f.graph.relProd g.graph := rel_ext (by simp [funext_iff])
theorem graph_tuple (f : α → L.Map ι κ) : (tuple f).graph = inter fun a => (f a).graph.comap (.prod 1 (.pull (a, ·))) := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_graph, funext_iff]

def inv (h : Function.Bijective f) : L.Map κ ι :=
  ⟨(Equiv.ofBijective f h).symm, f.graph.relSymm, fun x y => by rw [Equiv.symm_apply_eq, eq_comm]; simp⟩

@[simp] theorem inv_apply_apply (h) : f.inv h (f x) = x := (Equiv.ofBijective f h).symm_apply_apply x
@[simp] theorem apply_inv_apply (h y) : f (f.inv h y) = y := (Equiv.ofBijective f h).apply_symm_apply y
@[simp] theorem inv_comp (h) : (f.inv h).comp f = 1 := by apply GaussianFoundations.Lin.Map.ext; intro; simp
@[simp] theorem comp_inv (h) : f.comp (f.inv h) = 1 := by apply GaussianFoundations.Lin.Map.ext; intro; simp
theorem graph_inv (h) : (f.inv h).graph = f.graph.relSymm := rel_ext fun _ _ => by simp; constructor <;> rintro rfl <;> simp
theorem isUnit_iff {f : L.Map ι ι} : IsUnit f ↔ Function.Bijective f := isUnit_iff_exists.trans
  ⟨fun ⟨g, a, b⟩ => Function.bijective_iff_has_inverse.2 ⟨g, DFunLike.congr_fun b, DFunLike.congr_fun a⟩, fun h => ⟨_, f.comp_inv h, f.inv_comp h⟩⟩

def image (X : L.Sub ι) : L.Sub κ := f.graph.relImage X
def preimage (Y : L.Sub κ) : L.Sub ι := f.graph.relPreimage Y
abbrev ker : L.Sub ι := f.preimage ⊥
abbrev range : L.Sub κ := f.image ⊤

@[simp] theorem mem_image {f : L.Map ι κ} {X y} : y ∈ f.image X ↔ ∃ x ∈ X, f x = y := by simp [image]
@[simp] theorem mem_preimage {f : L.Map ι κ} {Y x} : x ∈ f.preimage Y ↔ f x ∈ Y := by simp [preimage]

variable (X X' : L.Sub ι) (Y Y' : L.Sub κ)

theorem gc : GaloisConnection f.image f.preimage := fun X Y => by simp [SetLike.le_def]
theorem image_le_iff {f : L.Map ι κ} {X Y} : f.image X ≤ Y ↔ X ≤ f.preimage Y := f.gc X Y
theorem image_mono {X X'} (h : X ≤ X') : f.image X ≤ f.image X' := f.gc.monotone_l h
theorem preimage_mono {Y Y'} (h : Y ≤ Y') : f.preimage Y ≤ f.preimage Y' := f.gc.monotone_u h
theorem image_sup : f.image (X ⊔ X') = f.image X ⊔ f.image X' := f.gc.l_sup
theorem preimage_inf : f.preimage (Y ⊓ Y') = f.preimage Y ⊓ f.preimage Y' := f.gc.u_inf
@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_ofMat (f : Mat ι κ) : (ofMat f).image X = X.map f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_ofMat (f : Mat ι κ) : (ofMat f).preimage Y = Y.comap f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem image_one : image 1 X = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_one : preimage 1 X = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem image_zero : (0 : L.Map ι κ).image X = ⊥ := by rw [← ofMat_zero, image_ofMat, map_zero_mat]
@[simp] theorem image_comp : (g.comp f).image X = g.image (f.image X) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_comp (Z) : (g.comp f).preimage Z = f.preimage (g.preimage Z) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem image_inf_preimage : f.image (X ⊓ f.preimage Y) = f.image X ⊓ Y := by apply GaussianFoundations.Lin.Sub.ext; intro; aesop
theorem image_preimage : f.image (f.preimage Y) = f.range ⊓ Y := by simp [← image_inf_preimage]
theorem preimage_image : f.preimage (f.image X) = X ⊔ f.ker := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_sup, ← eq_sub_iff_add_eq']; simp [sub_eq_zero, eq_comm (a := f x)]
theorem image_inv (h) : (f.inv h).image Y = f.preimage Y := by simp [image, preimage, graph_inv]
theorem preimage_inv (h) : (f.inv h).preimage X = f.image X := by simp [image, preimage, graph_inv]
theorem injective_iff : Function.Injective f ↔ f.ker = ⊥ := by simp [injective_iff_map_eq_zero', SetLike.ext_iff]
theorem surjective_iff : Function.Surjective f ↔ f.range = ⊤ := by simp [Function.Surjective, SetLike.ext_iff]
theorem image_add_le : (f + f').image X ≤ f.image X ⊔ f'.image X :=
  image_le_iff.2 fun x h => mem_preimage.2 (mem_sup.2 ⟨_, mem_image.2 ⟨x, h, rfl⟩, _, mem_image.2 ⟨x, h, rfl⟩, rfl⟩)

@[simp] theorem image_prod (g : L.Map ι' κ') (Y) : (f.prod g).image (X.prod Y) = (f.image X).prod (g.image Y) := by simp [image, graph_prod]
@[simp] theorem image_pi (f : α → L.Map ι κ) (X : α → L.Sub ι) : (pi f).image (.pi X) = .pi fun a => (f a).image (X a) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_pi, mem_image]
  exact ⟨fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩, fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩⟩
@[simp] theorem image_right : (f.right α).image (X.right α) = (f.image X).right α := image_pi ..
@[simp] theorem image_left : (f.left α).image (X.left α) = (f.image X).left α := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_left, mem_image]
  exact ⟨fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩, fun h => by choose y h h' using h; exact ⟨fun p => y p.2 p.1, h, by simp [h']⟩⟩
@[simp] theorem preimage_prod (g : L.Map ι' κ') (Z) : (f.prod g).preimage (Y.prod Z) = (f.preimage Y).prod (g.preimage Z) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_pi (f : α → L.Map ι κ) (Y : α → L.Sub κ) : (pi f).preimage (.pi Y) = .pi fun a => (f a).preimage (Y a) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_right : (f.right α).preimage (Y.right α) = (f.preimage Y).right α := preimage_pi ..
@[simp] theorem preimage_left : (f.left α).preimage (Y.left α) = (f.preimage Y).left α := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

variable [Ranked L]

@[simp] theorem rk_graph : rk f.graph = Nat.card ι := by simp [← rk_map_fst_add f.graph]
theorem rk_exact : rk (X ⊓ f.ker) + rk (f.image X) = rk X := by simp [image, rk_relImage, ker, preimage, relPreimage_bot]
theorem rk_ker_add_range : rk f.ker + rk f.range = Nat.card ι := by simpa using f.rk_exact ⊤
theorem rk_image : rk (f.image X) = exc X f.ker := by rw [excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]
theorem rk_image_le : rk (f.image X) ≤ rk X := f.rk_image X ▸ excess_le_rk₂ ..
theorem rk_image_eq (h : Function.Injective f) : rk (f.image X) = rk X := by rw [rk_image, f.injective_iff.1 h, excess_bot₂]
theorem rk_preimage : rk (f.preimage Y) = Nat.card ι - exc f.range Y := by
  have h := f.rk_exact (f.preimage Y)
  rw [image_preimage, inf_eq_right.2 (f.preimage_mono bot_le)] at h; rw [excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_ker_add_range]
theorem excess_image_le₄ : exc (f.image X) (f.image X') ≤ exc X X' := (exc_relImage_le₂ ..).trans (by simp)
theorem excess_preimage_le₄ : exc (f.preimage Y) (f.preimage Y') ≤ exc Y Y' := (excess_relPreimage_le ..).trans (by simp)
theorem dist_image_le : dist (f.image X) (f.image X') ≤ dist X X' := (dist_relImage ..).trans (by simp)
theorem dist_preimage_le : dist (f.preimage Y) (f.preimage Y') ≤ dist Y Y' := (dist_relPreimage ..).trans (by simp)
theorem continuous_image : Continuous f.image := (LipschitzWith.mk_one (f.dist_image_le · ·)).continuous
theorem continuous_preimage : Continuous f.preimage := (LipschitzWith.mk_one (f.dist_preimage_le · ·)).continuous
theorem rk_image_add_le : rk ((f + f').image X) ≤ rk (f.image X) + rk (f'.image X) := (rk_mono (image_add_le f f' X)).trans (rk_sup_le ..)
theorem excess_image_le_rk_sub : exc (f.image X) (f'.image X) ≤ rk ((f - f').image X) := by
  have := excess_mono₃ (image_add_le (f - f') f' X) (le_refl (f'.image X))
  rw [sub_add_cancel] at this; grw [this, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂]

theorem injective_iff_surjective (h : Nat.card ι = Nat.card κ) : Function.Injective f ↔ Function.Surjective f := by
  rw [injective_iff, surjective_iff, ← rk_eq_zero, ← rk_eq_card, ← h, ← f.rk_ker_add_range, right_eq_add]

theorem dist_graph : dist f.graph f'.graph = 2 * rk (f - f').range := by
  have h := rk_map_fst_add (f.graph ⊓ f'.graph)
  rw [comap_inf, graph_functional, bot_inf_eq, rk_bot, rk_inf_eq_dist f.graph, rk_graph, rk_graph,
    show (f.graph ⊓ f'.graph).map .fst = (f - f').ker by apply GaussianFoundations.Lin.Sub.ext; intro x; rw [mem_map_fst]; simp [sub_eq_zero, eq_comm (a := f' x)]] at h
  linarith [(f - f').rk_ker_add_range]

end
end Lin.Map
end GaussianFoundations
end
end

-- Classes/Transport.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Map
variable {L L' : Lin} {ι ι' κ κ' μ α β : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite α] [Finite β]
variable {P Q : Class L} {f f' : L.Map ι κ} {g : L.Map κ μ} {X : L.Sub ι} {Y : L.Sub κ}

theorem Lin.Map.add_eq (f f' : L.Map ι κ) : f + f' = (ofMat (.fst + .snd)).comp (f.pair f') := by apply GaussianFoundations.Lin.Map.ext; intro; simp
theorem Lin.Map.zsmul_eq (n : ℤ) (f : L.Map ι κ) : n • f = (ofMat (n • 1)).comp f := by apply GaussianFoundations.Lin.Map.ext; intro; simp

def Class.HasMap (P : Class L) (f : L.Map ι κ) : Prop := P f.graph

namespace Class.HasMap

theorem mono (h : P.HasMap f) (l : P ≤ Q) : Q.HasMap f := l h
@[simp] theorem top : (⊤ : Class L).HasMap f := trivial
theorem image (h : P.HasMap f) (x : P X) : P (f.image X) := P.relImage h x
theorem preimage (h : P.HasMap f) (y : P Y) : P (f.preimage Y) := P.relPreimage h y
@[simp] theorem ofMat (m : Mat ι κ) : P.HasMap (ofMat m) := by simp [HasMap, graph_ofMat]
theorem comp (h : P.HasMap g) (h' : P.HasMap f) : P.HasMap (g.comp f) := by rw [HasMap, graph_comp]; exact P.relComp h h'
theorem prod {g : L.Map ι' κ'} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.prod g) := by rw [HasMap, graph_prod]; exact P.relProd h h'
theorem inv (h : P.HasMap f) (b) : P.HasMap (f.inv b) := by rw [HasMap, graph_inv]; exact P.relSymm h
theorem tuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (tuple f) := by
  rw [HasMap, graph_tuple]; exact P.inter fun a => P.comap (h a)
theorem pair {g : L.Map ι μ} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.pair g) := (h.prod h').comp (ofMat _)
theorem copair {g : L.Map μ κ} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.copair g) := (ofMat _).comp (h.prod h')
theorem pi {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (.pi f) := tuple fun a => (h a).comp (ofMat _)
theorem cotuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (.cotuple f) := (ofMat _).comp (pi h)
theorem matrix {f : β → α → L.Map ι κ} (h : ∀ b a, P.HasMap (f b a)) : P.HasMap (.matrix f) := tuple fun b => cotuple (h b)
theorem right (h : P.HasMap f) : P.HasMap (f.right α) := pi fun _ => h
theorem left (h : P.HasMap f) : P.HasMap (f.left α) := (ofMat _).comp (h.right.comp (ofMat _))
@[simp] theorem zero : P.HasMap (0 : L.Map ι κ) := ofMat_zero (L := L) (ι := ι) (κ := κ) ▸ ofMat 0
@[simp] theorem one : P.HasMap (1 : L.Map ι ι) := ofMat_one (L := L) (ι := ι) ▸ ofMat 1
theorem add (h : P.HasMap f) (h' : P.HasMap f') : P.HasMap (f + f') := add_eq f f' ▸ (ofMat _).comp (h.pair h')
theorem zsmul (h : P.HasMap f) (n : ℤ) : P.HasMap (n • f) := zsmul_eq n f ▸ (ofMat _).comp h
theorem neg (h : P.HasMap f) : P.HasMap (-f) := by simpa using h.zsmul (-1)
theorem sub (h : P.HasMap f) (h' : P.HasMap f') : P.HasMap (f - f') := sub_eq_add_neg f f' ▸ h.add h'.neg
theorem sum {β : Type*} {s : Finset β} {f : β → L.Map ι κ} (h : ∀ a ∈ s, P.HasMap (f a)) : P.HasMap (∑ a ∈ s, f a) :=
  Finset.sum_induction f P.HasMap (fun _ _ => add) zero h

end Class.HasMap

def Class.subring (P : Class L) (ι : Type) [Finite ι] : Subring (L.Map ι ι) :=
  { carrier := {f | P.HasMap f}
    mul_mem' := HasMap.comp
    one_mem' := HasMap.one, add_mem' := HasMap.add
    zero_mem' := HasMap.zero
    neg_mem' := HasMap.neg }

@[simp] theorem Class.mem_subring {f : L.Map ι ι} : f ∈ P.subring ι ↔ P.HasMap f := .rfl

namespace PHom
variable (φ : PHom P L')

open Classical in
def onMap (f : L.Map ι κ) : L'.Map ι κ :=
  if h : P.HasMap f then .ofGraph (φ f.graph) (by rw [← φ.map_map _ h]; simp) (by rw [← φ.map_comap _ h]; simp) else 0

theorem graph_onMap (h : P.HasMap f) : (φ.onMap f).graph = φ f.graph := by simp [onMap, h]
@[simp] theorem map_image (h : P.HasMap f) (x : P X) : φ (f.image X) = (φ.onMap f).image (φ X) := by
  rw [image, φ.map_relImage h x, ← φ.graph_onMap h]; rfl
@[simp] theorem map_preimage (h : P.HasMap f) (y : P Y) : φ (f.preimage Y) = (φ.onMap f).preimage (φ Y) := by
  rw [Lin.Map.preimage, φ.map_relPreimage h y, ← φ.graph_onMap h]; rfl
@[simp] theorem onMap_ofMat (m : Mat ι κ) : φ.onMap (ofMat m) = ofMat m := graph_injective (by simp [graph_onMap, graph_ofMat])
@[simp] theorem onMap_comp (h : P.HasMap g) (h' : P.HasMap f) : φ.onMap (g.comp f) = (φ.onMap g).comp (φ.onMap f) :=
  graph_injective (by simp only [graph_onMap, graph_comp, h, h', h.comp h', φ.map_relComp h h'])
@[simp] theorem onMap_prod {g : L.Map ι' κ'} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.prod g) = (φ.onMap f).prod (φ.onMap g) :=
  graph_injective (by simp only [graph_onMap, graph_prod, h, h', h.prod h', φ.map_relProd h h'])
@[simp] theorem onMap_tuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (tuple f) = tuple fun a => φ.onMap (f a) :=
  graph_injective (by simp only [graph_onMap, graph_tuple, h, Class.HasMap.tuple h, φ.map_inter fun a => P.comap (f := .prod 1 (.pull (a, ·))) (h a), φ.map_comap _ (h _)])
@[simp] theorem onMap_pair {g : L.Map ι μ} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.pair g) = (φ.onMap f).pair (φ.onMap g) := by
  simp [pair, h, h', h.prod h']
@[simp] theorem onMap_copair {g : L.Map μ κ} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.copair g) = (φ.onMap f).copair (φ.onMap g) := by
  simp [copair, h, h', h.prod h']
@[simp] theorem onMap_pi {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (pi f) = pi fun a => φ.onMap (f a) := by
  simp [pi, h, Class.HasMap.comp]
@[simp] theorem onMap_cotuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (cotuple f) = cotuple fun a => φ.onMap (f a) := by
  simp [cotuple, h, Class.HasMap.pi]
@[simp] theorem onMap_matrix {f : β → α → L.Map ι κ} (h : ∀ b a, P.HasMap (f b a)) : φ.onMap (matrix f) = matrix fun b a => φ.onMap (f b a) := by
  simp [matrix, h, Class.HasMap.cotuple]
@[simp] theorem onMap_right (h : P.HasMap f) : φ.onMap (f.right α) = (φ.onMap f).right α := φ.onMap_pi fun _ => h
@[simp] theorem onMap_left (h : P.HasMap f) : φ.onMap (f.left α) = (φ.onMap f).left α := by simp [left, h, h.right, Class.HasMap.comp]
@[simp] theorem onMap_zero : φ.onMap (0 : L.Map ι κ) = 0 := by simpa only [ofMat_zero] using φ.onMap_ofMat (0 : Mat ι κ)
@[simp] theorem onMap_one : φ.onMap (1 : L.Map ι ι) = 1 := by simpa only [ofMat_one] using φ.onMap_ofMat (1 : Mat ι ι)
@[simp] theorem onMap_add (h : P.HasMap f) (h' : P.HasMap f') : φ.onMap (f + f') = φ.onMap f + φ.onMap f' := by simp [add_eq, h, h', h.pair h']
@[simp] theorem onMap_zsmul (h : P.HasMap f) (n : ℤ) : φ.onMap (n • f) = n • φ.onMap f := by simp [zsmul_eq, h]
@[simp] theorem onMap_neg (h : P.HasMap f) : φ.onMap (-f) = -φ.onMap f := by simpa only [neg_one_zsmul] using φ.onMap_zsmul h (-1)
@[simp] theorem onMap_sub (h : P.HasMap f) (h' : P.HasMap f') : φ.onMap (f - f') = φ.onMap f - φ.onMap f' := by
  simp [sub_eq_add_neg, h, h', h'.neg]

theorem onMap_bijective (h : P.HasMap f) (b : Function.Bijective f) : Function.Bijective (φ.onMap f) := by
  simp only [Function.Bijective, injective_iff, surjective_iff] at *
  exact ⟨by simpa [h] using congrArg (fun X => φ X) b.1, by simpa [h] using congrArg (fun X => φ X) b.2⟩
@[simp] theorem onMap_inv (h : P.HasMap f) (b) : φ.onMap (f.inv b) = (φ.onMap f).inv (φ.onMap_bijective h b) :=
  graph_injective (by simp only [graph_onMap, graph_inv, h, h.inv b, φ.map_relSymm h])

theorem onMap_eq_self (φ : PHom P L) (h : P.HasMap f) (e : φ f.graph = f.graph) : φ.onMap f = f := graph_injective ((φ.graph_onMap h).trans e)

end PHom

namespace Hom
variable (φ : Hom L L')

def onMap (f : L.Map ι κ) : L'.Map ι κ := (φ.toPHom ⊤).onMap f

@[simp] theorem map_graph : φ f.graph = (φ.onMap f).graph := ((φ.toPHom ⊤).graph_onMap .top).symm
@[simp] theorem map_image : φ (f.image X) = (φ.onMap f).image (φ X) := by simp [image]
@[simp] theorem map_preimage : φ (f.preimage Y) = (φ.onMap f).preimage (φ Y) := by simp [preimage]
@[simp] theorem onMap_ofMat (m : Mat ι κ) : φ.onMap (ofMat m) = ofMat m := by simp [onMap]
@[simp] theorem onMap_comp : φ.onMap (g.comp f) = (φ.onMap g).comp (φ.onMap f) := by simp [onMap]
@[simp] theorem onMap_mul {f g : L.Map ι ι} : φ.onMap (g * f) = φ.onMap g * φ.onMap f := φ.onMap_comp
@[simp] theorem onMap_prod {g : L.Map ι' κ'} : φ.onMap (f.prod g) = (φ.onMap f).prod (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_pair {g : L.Map ι μ} : φ.onMap (f.pair g) = (φ.onMap f).pair (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_copair {g : L.Map μ κ} : φ.onMap (f.copair g) = (φ.onMap f).copair (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_tuple {f : α → L.Map ι κ} : φ.onMap (tuple f) = tuple fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_cotuple {f : α → L.Map ι κ} : φ.onMap (cotuple f) = cotuple fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_pi {f : α → L.Map ι κ} : φ.onMap (pi f) = pi fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_matrix {f : β → α → L.Map ι κ} : φ.onMap (matrix f) = matrix fun b a => φ.onMap (f b a) := by simp [onMap]
@[simp] theorem onMap_right : φ.onMap (f.right α) = (φ.onMap f).right α := by simp [onMap]
@[simp] theorem onMap_left : φ.onMap (f.left α) = (φ.onMap f).left α := by simp [onMap]
@[simp] theorem onMap_zero : φ.onMap (0 : L.Map ι κ) = 0 := by simp [onMap]
@[simp] theorem onMap_one : φ.onMap (1 : L.Map ι ι) = 1 := by simp [onMap]
@[simp] theorem onMap_add : φ.onMap (f + f') = φ.onMap f + φ.onMap f' := by simp [onMap]
@[simp] theorem onMap_sub : φ.onMap (f - f') = φ.onMap f - φ.onMap f' := by simp [onMap]
@[simp] theorem onMap_neg : φ.onMap (-f) = -φ.onMap f := by simp [onMap]
@[simp] theorem onMap_zsmul (n : ℤ) : φ.onMap (n • f) = n • φ.onMap f := by simp [onMap]
@[simp] theorem onMap_sum {β : Type*} (s : Finset β) (f : β → L.Map ι κ) : φ.onMap (∑ a ∈ s, f a) = ∑ a ∈ s, φ.onMap (f a) := by
  induction s using Finset.cons_induction <;> simp [*]
theorem onMap_bijective (b : Function.Bijective f) : Function.Bijective (φ.onMap f) := PHom.onMap_bijective _ .top b
@[simp] theorem onMap_inv (b) : φ.onMap (f.inv b) = (φ.onMap f).inv (φ.onMap_bijective b) := PHom.onMap_inv _ .top b

def onEnd (ι : Type) [Finite ι] : L.Map ι ι →+* L'.Map ι ι := ⟨⟨⟨φ.onMap, φ.onMap_one⟩, fun _ _ => φ.onMap_mul⟩, φ.onMap_zero, fun _ _ => φ.onMap_add⟩

@[simp] theorem onEnd_apply (f : L.Map ι ι) : φ.onEnd ι f = φ.onMap f := rfl

end Hom

theorem Emb.onMap_injective [Ranked L] [Ranked L'] (φ : Emb L L') : Function.Injective (φ.onMap : L.Map ι κ → _) :=
  fun f g h => graph_injective (φ.eq_iff.1 (by simp [h]))

end GaussianFoundations
end
end

-- Classes/NormalForm.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {C : Class L} {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)]

structure GaussianFoundations.Expr (C : Class L) (σ : G → Type) [∀ g, Finite (σ g)] (κ : Type) [Finite κ] where
  α : Type
  [finite : Finite α]
  g : α → G
  K : L.Sub ((Σ a, σ (g a)) ⊕ κ)
  const : C K

namespace GaussianFoundations.Expr
end GaussianFoundations.Expr
section
open GaussianFoundations GaussianFoundations.Expr
instance fgx234_1 : FoundationFieldType (@finite) := @finite

def GaussianFoundations.Expr.eval (e : Expr C σ κ) (φ : PHom C L') (A : ∀ g, L'.Sub (σ g)) : L'.Sub κ := (φ e.K).relImage (sigma fun a => A (e.g a))

variable (σ) in
theorem GaussianFoundations.Expr.exists_const {X : L.Sub κ} (h : C X) : ∃ e : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e.eval φ A = φ X :=
  ⟨⟨Empty, Empty.elim, X.comap .snd, C.comap h⟩, fun φ A => by
    apply GaussianFoundations.Lin.Sub.ext; intro; simp only [eval, φ.map_comap _ h, mem_relImage, rel_comap_snd]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩⟩

variable (C σ) in
theorem GaussianFoundations.Expr.exists_gen (g : G) : ∃ e : Expr C σ (σ g), ∀ {L' : Lin} (φ : PHom C L') A, e.eval φ A = A g :=
  ⟨⟨Unit, fun _ => g, relOfMat (.pull (⟨(), ·⟩)), C.relOfMat⟩, fun φ A => by
    simpa [eval] using map_pull_sigma (fun _ => A g) ()⟩

theorem GaussianFoundations.Expr.exists_relImage (e : Expr C σ ι) {R : L.Sub (ι ⊕ κ)} (h : C R) :
    ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (φ R).relImage (e.eval φ A) :=
  ⟨⟨e.α, e.g, R.relComp e.K, C.relComp h e.const⟩, fun φ A => by simp [eval, h, e.const]⟩

theorem GaussianFoundations.Expr.exists_map (e : Expr C σ ι) (f : Mat ι κ) : ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (e.eval φ A).map f := by
  simpa using e.exists_relImage (C.relOfMat (f := f))

theorem GaussianFoundations.Expr.exists_comap (e : Expr C σ ι) (f : Mat κ ι) : ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (e.eval φ A).comap f := by
  simpa using e.exists_relImage (C.relSymm (C.relOfMat (f := f)))

theorem GaussianFoundations.Expr.exists_prod (e : Expr C σ ι) (e' : Expr C σ κ) :
    ∃ p : Expr C σ (ι ⊕ κ), ∀ {L' : Lin} (φ : PHom C L') A, p.eval φ A = (e.eval φ A).prod (e'.eval φ A) := by
  have key (g : e.α ⊕ e'.α → G) : ∃ m : Mat _ _, ∀ {L' : Lin} (A : ∀ g, L'.Sub (σ g)),
      (sigma fun a => A (g a)).map m = (sigma fun a => A (g (.inl a))).prod (sigma fun a => A (g (.inr a))) :=
    ⟨.pull (Equiv.sumSigmaDistrib fun a => σ (g a)).symm, fun A => by rw [← reindex_eq_map]; apply GaussianFoundations.Lin.Sub.ext; intro; simp⟩
  obtain ⟨γ, _, g, m, h⟩ : ∃ (γ : Type) (_ : Finite γ) (g : γ → G) (m : Mat _ _), ∀ {L' : Lin} (A : ∀ g, L'.Sub (σ g)),
      (sigma fun a => A (g a)).map m = (sigma fun a => A (e.g a)).prod (sigma fun a => A (e'.g a)) := ⟨_, _, _, key (Sum.elim e.g e'.g)⟩
  have c := C.relProd e.const e'.const
  exact ⟨⟨γ, g, (e.K.relProd e'.K).relComp (relOfMat m), C.relComp c C.relOfMat⟩, fun φ A => by simp [eval, c, h, e.const, e'.const]⟩

theorem GaussianFoundations.Expr.exists_inf (e e' : Expr C σ ι) : ∃ p : Expr C σ ι, ∀ {L' : Lin} (φ : PHom C L') A, p.eval φ A = e.eval φ A ⊓ e'.eval φ A := by
  obtain ⟨p, h⟩ := e.exists_prod e'
  simpa only [h, ← inf_eq_comap] using p.exists_comap (κ := ι) (.pair 1 1)

variable (e : Expr C σ κ) {A : ∀ g, L.Sub (σ g)}

theorem GaussianFoundations.Expr.eval_mem {P : Class L'} {φ : PHom C L'} {A : ∀ g, L'.Sub (σ g)} (c : φ.range ≤ P) (h : ∀ g, P (A g)) : P (e.eval φ A) :=
  P.relImage (c (φ.range_self e.const)) (P.sigma fun _ => h _)

theorem GaussianFoundations.Expr.rk_eval [Ranked L'] (φ : PHom C L') (A : ∀ g, L'.Sub (σ g)) : rk (e.eval φ A) =
    rk ((sigma fun a => A (e.g a)) ⊓ φ (e.K.map .fst)) - rk ((sigma fun a => A (e.g a)) ⊓ φ (e.K.comap .inl)) + rk (φ (e.K.comap .inr)) := by
  simp only [eval, rk_relImage, φ.map_map _ e.const, φ.map_comap _ e.const]

theorem GaussianFoundations.Expr.dist_eval [Ranked L'] [Fintype e.α] (φ ψ : PHom C L') (A B : ∀ g, L'.Sub (σ g)) :
    dist (e.eval φ A) (e.eval ψ B) ≤ dist (φ e.K) (ψ e.K) + ∑ a, dist (A (e.g a)) (B (e.g a)) := (dist_relImage ..).trans (by simp)

theorem GaussianFoundations.Expr.continuous_eval [Ranked L'] (φ : PHom C L') : Continuous (e.eval φ) := by unfold eval; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_relImage; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_sigmaSub; fun_prop))

end

namespace GaussianFoundations.Class
end GaussianFoundations.Class
section
open GaussianFoundations GaussianFoundations.Class
variable {A : ∀ g, L.Sub (σ g)} {X : L.Sub κ}

theorem GaussianFoundations.Class.adjoin_iff_expr : C.adjoin A X ↔ ∃ e : Expr C σ κ, e.eval (.id C) A = X := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => h ▸ relImage _ (C.le_adjoin A e.const) (Class.sigma _ fun _ => C.adjoin_self A _)⟩
  apply adjoin_induction (p := fun {ι} _ X => ∃ e : Expr C σ ι, e.eval (.id C) A = X) h
  · exact fun X h => (Expr.exists_const σ h).imp fun _ h => by exact h _ _
  · exact fun g => (Expr.exists_gen C σ g).imp fun _ h => by exact h _ _
  · rintro _ _ _ _ - - ⟨e, rfl⟩ ⟨e', rfl⟩; exact (e.exists_inf e').imp fun _ h => by exact h _ _
  · rintro _ _ _ _ f _ - ⟨e, rfl⟩; exact (e.exists_map f).imp fun _ h => by exact h _ _
  · rintro _ _ _ _ f _ - ⟨e, rfl⟩; exact (e.exists_comap f).imp fun _ h => by exact h _ _

theorem GaussianFoundations.exists_sigma_eq_pi (α ι : Type) [Finite α] [Finite ι] : ∃ (n : ℕ) (k : Fin n → α) (e : Fin n × ι ≃ Σ _ : α, ι),
    ∀ {L : Lin} (X : α → L.Sub ι), Lin.Sub.sigma X = (Lin.Sub.pi fun i => X (k i)).reindex e := by
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨n, k.symm, (k.symm.prodCongr (.refl ι)).trans (Equiv.sigmaEquivProd α ι).symm, fun X => by apply GaussianFoundations.Lin.Sub.ext; intro; simpa using k.symm.surjective.forall⟩

theorem GaussianFoundations.Class.adjoin_iff_pi {A : G → L.Sub ι} :
    C.adjoin A X ↔ ∃ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι ⊕ κ)), C K ∧ K.relImage (.pi fun k => A (g k)) = X := by
  refine ⟨fun h => ?_, fun ⟨n, g, K, c, h⟩ => h ▸ relImage _ (C.le_adjoin A c) (Class.pi _ fun _ => C.adjoin_self A _)⟩
  obtain ⟨e, rfl⟩ := adjoin_iff_expr.1 h
  obtain ⟨n, k, r, h⟩ := exists_sigma_eq_pi e.α ι
  exact ⟨n, fun i => e.g (k i), e.K.relComp (.relOfMat (.pull r.symm)), C.relComp e.const C.relOfMat, by simp [Expr.eval, h, reindex_eq_map]⟩

end
end
end
end

-- Classes/Extension.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] {P C : Class L} {X : L.Sub κ}

structure Matching (L L' : Lin) [Ranked L] [Ranked L'] where
  Rel : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι → Prop
  top {ι : Type} [Finite ι] : Rel (⊤ : L.Sub ι) ⊤
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} {X' Y'} : Rel X X' → Rel Y Y' → Rel (X ⊓ Y) (X' ⊓ Y')
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.map f) (X'.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.comap f) (X'.comap f)
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} {X'} : Rel X X' → rk X' = rk X

namespace Matching
variable (m : Matching L L') {Y : L.Sub κ} {X' Y' : L'.Sub κ}

def dom : Class L :=
  ⟨fun X => ∃ X', m.Rel X X', ⟨_, m.top⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, m.inf h h'⟩, fun ⟨_, h⟩ => ⟨_, m.map _ h⟩, fun ⟨_, h⟩ => ⟨_, m.comap _ h⟩⟩

theorem dist_eq (h : m.Rel X X') (h' : m.Rel Y Y') : dist X' Y' = dist X Y := by
  linarith [rk_inf_eq_dist X Y, rk_inf_eq_dist X' Y', m.rk_eq h, m.rk_eq h', m.rk_eq (m.inf h h')]

theorem unique (h : m.Rel X X') (h' : m.Rel X Y') : X' = Y' := by simpa using m.dist_eq h h'

theorem exists_pEmb (l : P ≤ m.dom) : ∃ φ : PartialRankEmbedding P L', ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {X'}, m.Rel X X' → φ X = X' := by
  have e {ι : Type} [Finite ι] {X : L.Sub ι} {X'} (h : m.Rel X X') : Classical.epsilon (m.Rel X) = X' :=
    m.unique (Classical.epsilon_spec ⟨_, h⟩) h
  exact ⟨PartialRankEmbedding.restrict (P := m.dom) ⟨⟨fun X => Classical.epsilon (m.Rel X), fun ⟨_, h⟩ ⟨_, h'⟩ => by rw [e h, e h', e (m.inf h h')],
    fun f _ ⟨_, h⟩ => by rw [e h, e (m.map f h)], fun f _ ⟨_, h⟩ => by rw [e h, e (m.comap f h)]⟩,
    fun h => m.rk_eq (Classical.epsilon_spec h)⟩ l, e⟩

end Matching

theorem PartialRankEmbedding.exists_closure [Complete L'] (φ : PartialRankEmbedding P L') :
    ∃ ψ : PartialRankEmbedding P.closure L', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → ψ X = φ X := by
  let m : Matching L L' :=
  { Rel X X' := ∃ Y : ℕ → L.Sub _, (∀ n, P (Y n)) ∧ Tendsto Y atTop (𝓝 X) ∧ Tendsto (fun n => φ (Y n)) atTop (𝓝 X')
    top := ⟨fun _ => ⊤, by simp⟩
    inf := fun ⟨Y, h, s, t⟩ ⟨Y', h', s', t'⟩ =>
      ⟨_, fun n => P.inf (h n) (h' n), s.inf_nhds s', (t.inf_nhds t').congr fun n => (φ.map_inf (h n) (h' n)).symm⟩
    map := fun f _ _ ⟨Y, h, s, t⟩ => ⟨_, fun n => P.map (h n), tendsto_mapSub f s, (tendsto_mapSub f t).congr fun n => (φ.map_map f (h n)).symm⟩
    comap := fun f _ _ ⟨Y, h, s, t⟩ =>
      ⟨_, fun n => P.comap (h n), tendsto_comapSub f s, (tendsto_comapSub f t).congr fun n => (φ.map_comap f (h n)).symm⟩
    rk_eq := fun ⟨Y, h, s, t⟩ =>
      tendsto_nhds_unique (((continuous_rk.tendsto _).comp t).congr fun n => φ.rk_eq (h n)) ((continuous_rk.tendsto _).comp s) }
  refine (m.exists_pEmb fun ι _ X h => ?_).imp fun ψ e _ _ X h => e ⟨fun _ => X, by simpa⟩
  obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h
  refine (cauchySeq_tendsto_of_complete ?_).imp fun _ t => ⟨Y, h, s, t⟩
  simpa only [Metric.cauchySeq_iff, φ.dist_eq (h _) (h _)] using s.cauchySeq

def PartialRankEmbedding.closure [Complete L'] (φ : PartialRankEmbedding P L') : PartialRankEmbedding P.closure L' := φ.exists_closure.choose

@[simp] theorem PartialRankEmbedding.closure_apply [Complete L'] (φ : PartialRankEmbedding P L') (h : P X) : φ.closure X = φ X := φ.exists_closure.choose_spec h

variable {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)} {A' : ∀ g, L'.Sub (σ g)}

def SameRanks (φ : PartialRankEmbedding C L') (A : ∀ g, L.Sub (σ g)) (A' : ∀ g, L'.Sub (σ g)) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (g : α → G) (K : L.Sub (Σ a, σ (g a))), C K → rk ((sigma fun a => A' (g a)) ⊓ φ K) = rk ((sigma fun a => A (g a)) ⊓ K)

namespace SameRanks
variable {φ : PartialRankEmbedding C L'}

theorem of_pi {A : G → L.Sub ι} {A' : G → L'.Sub ι} (h : ∀ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι)), C K →
    rk ((pi fun k => A' (g k)) ⊓ φ K) = rk ((pi fun k => A (g k)) ⊓ K)) : SameRanks φ A A' := fun α _ g K c => by
  obtain ⟨n, k, e, r⟩ := exists_sigma_eq_pi α ι
  have := h n (fun i => g (k i)) (K.reindex e.symm) (C.reindex c)
  rw [← rk_reindex e, ← rk_reindex e (L := L), reindex_inf, reindex_inf] at this
  simpa [r, c] using this

theorem of_dist {A : G → L.Sub ι} {A' : G → L'.Sub ι} (h : ∀ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι)), C K →
    dist (pi fun k => A' (g k)) (φ K) = dist (pi fun k => A (g k)) K) : SameRanks φ A A' := of_pi fun n g K c => by
  have := h n g ⊥ C.bot
  rw [φ.map_bot, dist_bot, dist_bot] at this
  rw [rk_inf_eq_dist, rk_inf_eq_dist, h n g K c, this, φ.rk_eq c]

theorem of_tendsto {T : Type*} {l : Filter T} [l.NeBot] {B : T → ∀ g, L.Sub (σ g)} {B' : T → ∀ g, L'.Sub (σ g)} (h : ∀ t, SameRanks φ (B t) (B' t))
    (s : ∀ g, Tendsto (B · g) l (𝓝 (A g))) (s' : ∀ g, Tendsto (B' · g) l (𝓝 (A' g))) : SameRanks φ A A' := fun _ _ g K c =>
  tendsto_nhds_unique (((continuous_rk.tendsto _).comp ((tendsto_sigma fun a => s' (g a)).inf_nhds tendsto_const_nhds)).congr fun t => h t g K c)
    ((continuous_rk.tendsto _).comp ((tendsto_sigma fun a => s (g a)).inf_nhds tendsto_const_nhds))

theorem of_dense [TopologicalSpace G] {H : Type*} {e : H → G} {A : G → L.Sub ι} {A' : G → L'.Sub ι} (d : DenseRange e) (c : Continuous A)
    (c' : Continuous A') (h : SameRanks φ (fun h => A (e h)) fun h => A' (e h)) : SameRanks φ A A' := fun α _ g K k => by
  refine (DenseRange.piMap fun _ : α => d).induction_on (p := fun g : α → G => rk ((sigma fun a => A' (g a)) ⊓ φ K) = rk ((sigma fun a => A (g a)) ⊓ K))
    g (isClosed_eq (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_sigmaSub; fun_prop))) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_sigmaSub; fun_prop)))) fun g => h g K k

theorem comp {H : Type*} (h : SameRanks φ A A') (e : H → G) : SameRanks φ (fun h => A (e h)) fun h => A' (e h) := fun _ _ g => h fun a => e (g a)

theorem rk_eval (h : SameRanks φ A A') (e : Expr C σ κ) : rk (e.eval φ.toPHom A') = rk (e.eval (.id C) A) := by
  rw [e.rk_eval, e.rk_eval, h e.g _ (C.map e.const), h e.g _ (C.comap e.const), φ.rk_eq (C.comap e.const)]; rfl

theorem exists_adjoin (h : SameRanks φ A A') :
    ∃ ψ : PartialRankEmbedding (C.adjoin A) L', (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → ψ X = φ X) ∧ ∀ g, ψ (A g) = A' g := by
  let m : Matching L L' :=
  { Rel {ι} _ X X' := ∃ e : Expr C σ ι, e.eval (.id C) A = X ∧ e.eval φ.toPHom A' = X'
    top := (Expr.exists_const σ C.top).imp fun _ h => by simp [h]
    inf := fun ⟨e, a⟩ ⟨e', b⟩ => (e.exists_inf e').imp fun _ h => by simp only [h, a, b, and_self]
    map := fun f _ _ ⟨e, a⟩ => (e.exists_map f).imp fun _ h => by simp only [h, a, and_self]
    comap := fun f _ _ ⟨e, a⟩ => (e.exists_comap f).imp fun _ h => by simp only [h, a, and_self]
    rk_eq := fun ⟨e, a, b⟩ => a ▸ b ▸ h.rk_eval e }
  exact (m.exists_pEmb fun _ _ X x => (Class.adjoin_iff_expr.1 x).elim fun e a => ⟨_, e, a, rfl⟩).imp fun ψ e =>
    ⟨fun c => e ((Expr.exists_const σ c).imp fun _ h => by simp [h]), fun g => e ((Expr.exists_gen C σ g).imp fun _ h => by simp [h])⟩

variable [Complete L'] (h : SameRanks φ A A')

def extend : PartialRankEmbedding (C.span A) L' := h.exists_adjoin.choose.closure

@[simp] theorem extend_const (c : C X) : h.extend X = φ X := (PartialRankEmbedding.closure_apply _ (C.le_adjoin A c)).trans (h.exists_adjoin.choose_spec.1 c)
@[simp] theorem extend_gen (g : G) : h.extend (A g) = A' g := (PartialRankEmbedding.closure_apply _ (C.adjoin_self A g)).trans (h.exists_adjoin.choose_spec.2 g)

end SameRanks

namespace PartialRankEmbedding

theorem sameRanks (φ : PartialRankEmbedding P L') (l : C ≤ P) (h : ∀ g, P (A g)) : SameRanks (φ.restrict l) A fun g => φ (A g) := fun _ _ g K c => by
  have s := P.sigma fun a => h (g a)
  rw [← φ.rk_eq (P.inf s (l c)), φ.map_inf s (l c), φ.map_sigma fun a => h (g a)]; rfl

variable {T : Type*} {l : Filter T}

theorem tendsto_dist_span (φ ψ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Tendsto (fun t => dist (φ t X) (ψ t X)) l (𝓝 0))
    (gen : ∀ g, Tendsto (fun t => dist (φ t (A g)) (ψ t (A g))) l (𝓝 0)) (h : C.span A X) : Tendsto (fun t => dist (φ t X) (ψ t X)) l (𝓝 0) := by
  have s := C.adjoin_le_span A
  have key {Y : L.Sub κ} (y : C.adjoin A Y) : Tendsto (fun t => dist (φ t Y) (ψ t Y)) l (𝓝 0) := by
    refine Class.adjoin_induction (p := fun Y => Tendsto (fun t => dist (φ t Y) (ψ t Y)) l (𝓝 0)) y const gen
      (fun X Y x y a b => squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (add_zero (0 : ℝ) ▸ a.add b))
      (fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => ?_) fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => ?_
    · simp only [PHom.map_inf _ (s x) (s y), dist_inf_inf]
    · simp only [PHom.map_map _ f (s x), dist_map_le]
    · simp only [PHom.map_comap _ f (s x), dist_comap_le]
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 h (ε / 3) (by positivity)
  filter_upwards [(key y).eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with t e
  rw [Real.dist_0_eq_abs, abs_dist]
  linarith [dist_triangle4 (φ t X) (φ t Y) (ψ t Y) (ψ t X), (φ t).dist_eq h (s y), (ψ t).dist_eq (s y) h, dist_comm X Y]

theorem ext_span (φ ψ : PartialRankEmbedding (C.span A) L') (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → φ X = ψ X) (gen : ∀ g, φ (A g) = ψ (A g))
    (h : C.span A X) : φ X = ψ X := by
  simpa using tendsto_dist_span (l := atTop) (fun _ : ℕ => φ) (fun _ => ψ) (fun X c => by simp [const X c]) (by simp [gen]) h

theorem ext_closure (φ ψ : PartialRankEmbedding P.closure L') (e : ∀ X : L.Sub κ, P X → φ X = ψ X) (h : P.closure X) : φ X = ψ X :=
  Set.EqOn.of_subset_closure (s := {X | P X}) e φ.continuousOn ψ.continuousOn subset_closure le_rfl h

theorem tendsto_span (φ : T → PartialRankEmbedding (C.span A) L') (ψ : PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Tendsto (fun t => φ t X) l (𝓝 (ψ X)))
    (gen : ∀ g, Tendsto (fun t => φ t (A g)) l (𝓝 (ψ (A g)))) (h : C.span A X) : Tendsto (fun t => φ t X) l (𝓝 (ψ X)) :=
  tendsto_iff_dist_tendsto_zero.2 <| tendsto_dist_span φ (fun _ => ψ) (fun X c => tendsto_iff_dist_tendsto_zero.1 (const X c))
    (fun g => tendsto_iff_dist_tendsto_zero.1 (gen g)) h

theorem continuous_span [TopologicalSpace T] (φ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Continuous fun t => φ t X) (gen : ∀ g, Continuous fun t => φ t (A g))
    (h : C.span A X) : Continuous fun t => φ t X :=
  continuous_iff_continuousAt.2 fun t => tendsto_span φ (φ t) (fun X c => (const X c).tendsto t) (fun g => (gen g).tendsto t) h

theorem uniformContinuous_span [UniformSpace T] (φ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → UniformContinuous fun t => φ t X) (gen : ∀ g, UniformContinuous fun t => φ t (A g))
    (h : C.span A X) : UniformContinuous fun t => φ t X := by
  simp only [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
  exact tendsto_dist_span (fun p : T × T => φ p.1) (fun p => φ p.2) const gen h

theorem mem_of_span (φ : PartialRankEmbedding (C.span A) L') {P' : Class L'} (c : P'.Closed) (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → P' (φ X))
    (gen : ∀ g, P' (φ (A g))) (h : C.span A X) : P' (φ X) :=
  ((φ.closed_preimage (C.closed_span A) c).span_le.2 ⟨fun _ _ X x => ⟨C.le_span A x, const X x⟩, fun g => ⟨C.span_self A g, gen g⟩⟩ h).2

theorem range_span [Complete L] (φ : PartialRankEmbedding (C.span A) L') : φ.range = (φ.restrict (C.le_span A)).range.span fun g => φ (A g) := by
  refine le_antisymm ?_ ((φ.closed_range (C.closed_span A)).span_le.2
    ⟨fun _ _ _ ⟨X, x, e⟩ => ⟨X, C.le_span A x, e⟩, fun g => φ.range_self (C.span_self A g)⟩)
  rintro _ _ _ ⟨X, x, rfl⟩
  exact φ.mem_of_span (Class.closed_span _ _) (fun X x => Class.le_span _ _ ⟨X, x, rfl⟩) (Class.span_self _ fun g => φ (A g)) x

end PartialRankEmbedding

namespace SameRanks
variable [Complete L'] {φ : PartialRankEmbedding C L'} {T : Type*} {B : T → ∀ g, L'.Sub (σ g)} (h : ∀ t, SameRanks φ A (B t))

theorem continuous_extend [TopologicalSpace T] (c : ∀ g, Continuous (B · g)) (x : C.span A X) : Continuous fun t => (h t).extend X :=
  PartialRankEmbedding.continuous_span _ (fun X x => by simp [x, continuous_const]) (by simpa using c) x

theorem uniformContinuous_extend [UniformSpace T] (c : ∀ g, UniformContinuous (B · g)) (x : C.span A X) :
    UniformContinuous fun t => (h t).extend X :=
  PartialRankEmbedding.uniformContinuous_span _ (fun X x => by simp [x, uniformContinuous_const]) (by simpa using c) x

end SameRanks
end GaussianFoundations
end
end

-- Sheaves/Reduction/Specialisation.lean
section
noncomputable section
namespace GaussianFoundations.Reduction
open Lin.Sub
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {φ : Spec L L'} {f : Mat ι κ} {N X X' : L.Sub ι}
  {Y : L.Sub κ} {R : L.Sub (ι ⊕ κ)}

def Keeps (φ : Spec L L') (f : Mat ι κ) (X : L.Sub ι) : Prop := rk (X.map f) ≤ rk ((φ X).map f)

theorem inf_comap_le (φ : Spec L L') : φ (X ⊓ Y.comap f) ≤ φ X ⊓ (φ Y).comap f := le_inf (φ.mono inf_le_left) (φ.le_comap inf_le_right)

theorem rk_inf_comap (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : rk (X ⊓ Y.comap f) = rk X - exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem keeps_iff : Keeps φ f X ↔ rk (φ X ⊓ ker f) ≤ rk (X ⊓ ker f) := by
  have := rk_exact f X; have := rk_exact f (φ X); have := φ.rk_eq X
  unfold Keeps; constructor <;> intro <;> linarith

namespace Keeps

theorem map_eq (h : Keeps φ f X) : φ (X.map f) = (φ X).map f := (eq_of_le_of_rk_le (φ.map_le ..) (by rwa [φ.rk_eq])).symm

theorem inf_comap (h : Keeps φ f X) (l : Y ≤ X.map f) : φ (X ⊓ Y.comap f) = φ X ⊓ (φ Y).comap f := by
  refine eq_of_le_of_rk_le (inf_comap_le φ) ?_
  rw [φ.rk_eq, rk_inf_comap, rk_inf_comap, ← h.map_eq, excess_of_ge₂ l, excess_of_ge₂ (φ.mono l)]; simp

theorem inf_ker (h : Keeps φ f X) : φ (X ⊓ ker f) = φ X ⊓ ker f := by simpa using h.inf_comap bot_le

theorem of_le (h : Keeps φ f N) (k : N ⊓ ker f ≤ X) (l : X ≤ N) : Keeps φ f X := by
  refine keeps_iff.2 ((rk_mono (inf_le_inf_right _ (φ.mono l))).trans ?_)
  rw [← h.inf_ker, φ.rk_eq]; exact rk_mono (le_inf k inf_le_right)

theorem relImage_le (h : Keeps φ .fst R) (l : X ≤ R.map .fst) : (φ R).relImage (φ X) ≤ φ (R.relImage X) := by
  rw [relImage, relImage, inf_comm _ R, inf_comm, ← h.inf_comap l]; exact φ.map_le ..

theorem relImage (h : Keeps φ .fst R) (h' : Keeps φ .snd R) (k : R.comap .inl ≤ X) (l : X ≤ R.map .fst) :
    φ (R.relImage X) = (φ R).relImage (φ X) := by
  rw [Lin.Sub.relImage, Lin.Sub.relImage, inf_comm, inf_comm _ (φ R), ← h.inf_comap l]
  refine (h'.of_le (X := R ⊓ X.comap .fst) (fun x m => ⟨m.1, k ?_⟩) inf_le_left).map_eq
  have e : (fun k => x (.inr k)) = 0 := by simpa using m.2
  simpa [e, Lin.Sub.Rel] using mem_iff_rel.1 m.1

theorem comap_inl (h : Keeps φ .snd R) : φ (R.comap .inl) = (φ R).comap .inl :=
  eq_of_le_of_rk_le (φ.comap_le ..) (by unfold Keeps at h; linarith [rk_map_snd_add R, rk_map_snd_add (φ R), φ.rk_eq R, φ.rk_eq (R.comap .inl)])

end Keeps

theorem dist_relImage_eq (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst)) (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) :
    dist (R.relImage X) (R.relImage X') = dist X X' := by
  have e {X} (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst)) : R.relPreimage (R.relImage X) = X := by
    apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_relPreimage, mem_relImage]
    refine ⟨fun ⟨y, ⟨z, m, r⟩, r'⟩ => ?_, fun m => (mem_map_fst.1 (h.2 m)).imp fun y r => ⟨⟨x, m, r⟩, r⟩⟩
    simpa using add_mem (@h.1 (x - z) (by simpa [Lin.Sub.Rel] using r'.sub r)) m
  exact le_antisymm (by simpa using dist_relImage R R X X') (by simpa [e h, e h'] using dist_relPreimage R R (R.relImage X) (R.relImage X'))

theorem Keeps.dist_relImage (k : Keeps φ .fst R) (k' : Keeps φ .snd R) (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst))
    (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) : dist (φ (R.relImage X)) (φ (R.relImage X')) = dist (φ X) (φ X') := by
  rw [k.relImage k' h.1 h.2, k.relImage k' h'.1 h'.2, dist_relImage_eq] <;> rw [← k'.comap_inl, ← k.map_eq]
  exacts [h.imp φ.mono φ.mono, h'.imp φ.mono φ.mono]

def Reduces (φ : Spec L L') (u : (ι → L.M) → κ → L.M) (u' : (ι → L'.M) → κ → L'.M) : Prop :=
  ∃ R : L.Sub (ι ⊕ κ), (∀ x y, R.Rel x y ↔ u x = y) ∧ ∀ x y, (φ R).Rel x y ↔ u' x = y

variable {u v : (ι → L.M) → κ → L.M} {u' v' : (ι → L'.M) → κ → L'.M}

omit [Ranked L] in
theorem graph_map_fst (h : ∀ x y, R.Rel x y ↔ u x = y) : R.map .fst = ⊤ := top_unique fun _ _ => mem_map_fst.2 ⟨_, (h ..).2 rfl⟩

theorem rk_graph (h : ∀ x y, R.Rel x y ↔ u x = y) : rk R = Nat.card ι := by
  have : R.comap .inr = ⊥ := bot_unique fun y m => ((h 0 y).1 (by simpa [Lin.Sub.Rel] using m)).symm.trans ((h 0 0).1 .zero)
  simp [← rk_map_fst_add R, graph_map_fst h, this]

theorem Keeps.reduces (k : Keeps φ .fst R) (h : ∀ x y, R.Rel x y ↔ u x = y) : ∃ u' : (ι → L'.M) →+ κ → L'.M, Reduces φ u u' := by
  have t : (φ R).map .fst = ⊤ := by simp [← k.map_eq, graph_map_fst h]
  have b : (φ R).comap .inr = ⊥ := by simpa [t, rk_graph h] using rk_map_fst_add (φ R)
  choose u' r using fun x => mem_map_fst.1 (t.ge (mem_top (x := x)))
  have e {x y} (r' : (φ R).Rel x y) : u' x = y := sub_eq_zero.1 (b.le (by simpa [Lin.Sub.Rel] using (r x).sub r'))
  exact ⟨.mk' u' fun x y => e ((r x).add (r y)), R, h, fun x y => ⟨e, fun e => e ▸ r x⟩⟩

namespace Reduces

theorem of_rel (h : ∀ x y, R.Rel x y ↔ u x = y) (h' : ∀ x, (φ R).Rel x (u' x)) : Reduces φ u u' := by
  have t : (φ R).map .fst = ⊤ := top_unique fun x _ => mem_map_fst.2 ⟨_, h' x⟩
  obtain ⟨v, S, s, s'⟩ := Keeps.reduces (φ := φ) (by simp [Keeps, t, graph_map_fst h]) h
  obtain rfl : S = R := rel_ext (by simp [s, h])
  exact ⟨S, s, fun x y => by rw [s', (s' ..).1 (h' x)]⟩

theorem rel_iff (r : Reduces φ u u') (h : ∀ x y, R.Rel x y ↔ u x = y) (x y) : (φ R).Rel x y ↔ u' x = y := by
  obtain ⟨S, s, s'⟩ := r
  rw [← s', show S = R from rel_ext (by simp [s, h])]

theorem unique (r : Reduces φ u u') (r' : Reduces φ u v') : u' = v' :=
  let ⟨_, s, s'⟩ := r'; funext fun _ => (r.rel_iff s ..).1 ((s' ..).2 rfl)

theorem keeps (r : Reduces φ u u') (h : ∀ x y, R.Rel x y ↔ u x = y) : Keeps φ .fst R := by
  simp [Keeps, graph_map_fst h, graph_map_fst (r.rel_iff h)]

theorem mapsTo (r : Reduces φ u u') (h : ∀ x ∈ X, u x ∈ Y) : ∀ x ∈ φ X, u' x ∈ φ Y := fun x m => by
  have ⟨R, s, s'⟩ := r
  refine φ.mono (X := R.relImage X) (fun y m => ?_) ((r.keeps s).relImage_le (by simp [graph_map_fst s]) (mem_relImage.2 ⟨x, m, (s' ..).2 rfl⟩))
  obtain ⟨x, m, e⟩ := mem_relImage.1 m
  exact (s ..).1 e ▸ h x m

theorem mat (f : Mat ι κ) : Reduces φ f.app f.app :=
  of_rel (R := relOfMat f) (by simp) fun x => by
    simpa [Lin.Sub.Rel] using φ.le_comap (f := .pair (1 : Mat ι ι) f) (X := ⊤) (Y := relOfMat f) (fun x _ => by simp [relOfMat])
      (show x ∈ φ ⊤ by simp)

theorem comp {w : (κ → L.M) → μ → L.M} {w'} (s : Reduces φ w w') (r : Reduces φ u u') : Reduces φ (fun x => w (u x)) fun x => w' (u' x) := by
  have ⟨R, a, a'⟩ := r
  have ⟨S, b, b'⟩ := s
  have t {L : Lin} {R : L.Sub (ι ⊕ κ)} {S : L.Sub (κ ⊕ μ)} {w : (κ → L.M) → μ → L.M} (b : ∀ x y, S.Rel x y ↔ w x = y) :
      (R.prod S).map (Mat.fst.comp .snd - Mat.snd.comp .fst) = ⊤ :=
    top_unique fun y _ => ⟨Sum.elim 0 (Sum.elim y (w y)), by simpa [Lin.Sub.Rel] using (b y _).2 rfl, by ext; simp⟩
  have k : Keeps φ (Mat.fst.comp .snd - Mat.snd.comp .fst) (R.prod S) := by simp [Keeps, t b, t b']
  refine of_rel (R := S.relComp R) (by simp [a, b]) fun x => ?_
  have := φ.le_comap (f := .prod .fst .snd) (X := R.prod S ⊓ ker (Mat.fst.comp .snd - Mat.snd.comp .fst)) (Y := S.relComp R) fun z m => by
    have e : (fun k => z (.inr (.inl k))) = fun k => z (.inl (.inr k)) := by simpa [sub_eq_zero] using m.2
    rw [mem_comap, Mat.prod_app, Mat.pull_app, Mat.pull_app]
    exact rel_relComp.2 ⟨_, mem_iff_rel.1 (mem_prod.1 m.1).1, e ▸ mem_iff_rel.1 (mem_prod.1 m.1).2⟩
  rw [k.inf_ker] at this
  simpa [Lin.Sub.Rel] using @this (Sum.elim (Sum.elim x (u' x)) (Sum.elim (u' x) (w' (u' x)))) (by simpa using ⟨(a' ..).2 rfl, (b' ..).2 rfl⟩)

theorem prod {ν : Type} [Finite ν] {w : (μ → L.M) → ν → L.M} {w'} (r : Reduces φ u u') (s : Reduces φ w w') :
    Reduces φ (fun x => Sum.elim (u fun i => x (.inl i)) (w fun i => x (Sum.inr i)))
      fun x => Sum.elim (u' fun i => x (.inl i)) (w' fun i => x (.inr i)) := by
  obtain ⟨⟨R, a, a'⟩, S, b, b'⟩ := And.intro r s
  have e {L : Lin} (R : L.Sub (ι ⊕ κ)) (S : L.Sub (μ ⊕ ν)) : R.relProd S = (R.prod S).reindex (.sumSumSumComm ..) := by
    refine rel_ext fun x y => rel_relProd.trans (Iff.symm ?_)
    rw [Lin.Sub.Rel, mem_reindex, mem_prod, mem_iff_rel, mem_iff_rel]; rfl
  refine ⟨R.relProd S, by simp [a, b, funext_iff], ?_⟩
  rw [e, Lax.map_reindex, Lax.map_prod, ← e]; simp [a', b', funext_iff]

theorem pair {w : (ι → L.M) → μ → L.M} {w'} (r : Reduces φ u u') (s : Reduces φ w w') :
    Reduces φ (fun x => Sum.elim (u x) (w x)) fun x => Sum.elim (u' x) (w' x) := by simpa using (r.prod s).comp (mat (.pair (1 : Mat ι ι) (1 : Mat ι ι)))

theorem add (r : Reduces φ u u') (s : Reduces φ v v') : Reduces φ (fun x => u x + v x) fun x => u' x + v' x := by
  simpa using (mat (.fst + .snd)).comp (r.pair s)

theorem sub (r : Reduces φ u u') (s : Reduces φ v v') : Reduces φ (fun x => u x - v x) fun x => u' x - v' x := by
  simpa using (mat (.fst - .snd)).comp (r.pair s)

theorem zero : Reduces φ (fun (_ : ι → _) => (0 : κ → _)) fun _ => 0 := by simpa using (mat (φ := φ) (0 : Mat ι κ)).comp (mat 1)
theorem id : Reduces φ (fun x : ι → _ => x) fun x => x := by simpa using (mat (φ := φ) (1 : Mat ι ι)).comp (mat (1 : Mat ι ι))

theorem sum {β : Type*} {s : Finset β} {u : β → (ι → L.M) → κ → L.M} {u' : β → _} (r : ∀ a ∈ s, Reduces φ (u a) (u' a)) :
    Reduces φ (fun x => ∑ a ∈ s, u a x) fun x => ∑ a ∈ s, u' a x := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa using (r a (by simp)).add (ih fun b m => r b (by simp [m]))

theorem blocks {ι κ : Type} [Fintype ι] [Fintype κ] {u : κ → ι → L.M → L.M} {u' : κ → ι → L'.M → L'.M}
    (r : ∀ k i, Reduces φ (fun x (_ : Unit) => u k i (x ())) fun x _ => u' k i (x ())) :
    Reduces φ (fun x k => ∑ i, u k i (x i)) fun x k => ∑ i, u' k i (x i) := by
  classical
  convert sum (s := .univ) fun k _ => sum (s := .univ) fun i _ =>
    (mat (.of fun x l => if l = k then x () else 0)).comp ((r k i).comp (mat (.pull fun _ => i))) <;> simp

end Reduces

open Classical in
def act (φ : Spec L L') (u : (ι → L.M) → κ → L.M) : (ι → L'.M) →+ κ → L'.M :=
  if h : ∃ u' : (ι → L'.M) →+ κ → L'.M, Reduces φ u u' then h.choose else 0

theorem Reduces.act_eq (r : Reduces φ u u') : act φ u = u' := by
  have ⟨_, s, _⟩ := r
  have h := (r.keeps s).reduces s
  rw [act, dite_eq_left h]; exact h.choose_spec.unique r

theorem Reduces.to_act (r : Reduces φ u u') : Reduces φ u (act φ u) := r.act_eq ▸ r

end GaussianFoundations.Reduction
end
end

-- Sheaves/Defs.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

namespace GaussianFoundations.Sheaf
end GaussianFoundations.Sheaf
section
open GaussianFoundations GaussianFoundations.Sheaf

def GaussianFoundations.Sheaf.box (Q : ι → L.Sub Unit) : L.Sub ι := inter fun i => (Q i).comap (.pull fun _ => i)

@[simp] theorem GaussianFoundations.Sheaf.mem_box {Q : ι → L.Sub Unit} {x} : x ∈ box Q ↔ ∀ i, (fun _ => x i) ∈ Q i := by simp [box]

class GaussianFoundations.Sheaf.Core (L : Lin) [World L] where
  lin : Lin
  sat : Hom lin L
  sheaf {ι : Type} [Finite ι] : L.Sub ι → lin.Sub ι
  height {ι : Type} [Finite ι] : lin.Sub ι → ℝ
  ideal : L.Div → lin.Sub Unit
  isBundle_sat {ι : Type} [Finite ι] (F : lin.Sub ι) : Bdl (sat F)
  sat_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → sat (sheaf X) = X
  le_sheaf {ι : Type} [Finite ι] {F : lin.Sub ι} {X : L.Sub ι} : Bdl X → sat F ≤ X → F ≤ sheaf X
  sheaf_of_not_isBundle {ι : Type} [Finite ι] {X : L.Sub ι} : ¬Bdl X → sheaf X = ⊥
  height_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : lin.Sub ι) : height (F ⊓ ker f) + height (F.map f) = height F
  height_lt {ι : Type} [Finite ι] {F G : lin.Sub ι} : F < G → sat G ≤ sat F → height G < height F
  sat_ideal (V) : sat (ideal V) = ⊤
  ideal_zero : ideal 0 = ⊤
  ideal_sup (V V') : ideal (V ⊔ V') = ideal V ⊓ ideal V'
  height_sheaf_inf_box {ι : Type} [Finite ι] {V : ι → L.Div} {X : L.Sub ι} :
    (∀ i, 0 ≤ V i) → Bdl X → height (sheaf X ⊓ box fun i => ideal (V i)) = -deg (fun i => -V i) X
  exists_image {ι : Type} [Finite ι] (F : lin.Sub ι) : ∃ (κ : Type) (_ : Finite κ) (V : κ → L.Div) (X : L.Sub κ) (f : Mat κ ι),
    (∀ k, 0 ≤ V k) ∧ Bdl X ∧ (sheaf X ⊓ box fun k => ideal (V k)).map f = F

export GaussianFoundations.Sheaf.Core (sat sheaf height ideal isBundle_sat sat_sheaf le_sheaf sheaf_of_not_isBundle height_exact height_lt sat_ideal ideal_zero ideal_sup)
@[simp] alias fgx12_1 := isBundle_sat
@[simp] alias fgx12_2 := sat_sheaf
@[simp] alias fgx12_3 := sat_ideal
@[simp] alias fgx12_4 := ideal_zero

variable [World L]

abbrev GaussianFoundations.Lin.Sheaf (L : Lin) [World L] [Core L] (ι : Type) := (Core.lin L).Sub ι

def GaussianFoundations.Sheaf.ideals [Core L] (V : ι → L.Div) : L.Sheaf ι := box fun i => ideal (V i)

def GaussianFoundations.Sheaf.len [Core L] (F G : L.Sheaf ι) : ℝ := height G - height (F ⊔ G)

class GaussianFoundations.Sheaf.Moves (L : Lin) [World L] extends Core L where
  move : Equiv.Perm Site → Hom (Core.lin L) (Core.lin L)
  move_sheaf {ι : Type} [Finite ι] (g) (X : L.Sub ι) : move g (sheaf X) = sheaf (perm g X)
  move_ideal (g) (V : L.Div) : move g (ideal V) = ideal V

export GaussianFoundations.Sheaf.Moves (move move_sheaf move_ideal)
@[simp] alias fgx12_5 := move_sheaf
@[simp] alias fgx12_6 := move_ideal

def GaussianFoundations.Sheaf.Lies [Moves L] (S : Set Site) : Class (Core.lin L) where
  Mem F := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → move g F = F
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

def GaussianFoundations.Sheaf.Apart [Moves L] (F : L.Sheaf ι) (G : L.Sheaf κ) : Prop := ∃ S, Lies S F ∧ Lies Sᶜ G

end
open Sheaf

class GaussianFoundations.Sheaves (L : Lin) [World L] extends Moves L where
  product {ι κ : Type} [Finite ι] [Finite κ] : L.Sheaf ι → L.Sheaf κ → L.Sheaf (ι × κ)
  product_of_not_apart {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : ¬Sheaf.Apart F G → product F G = ⊥
  product_comm {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) :
    product F G = (product G F).reindex (Equiv.prodComm κ ι)
  product_assoc {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (F : L.Sheaf ι) (G : L.Sheaf κ) (H : L.Sheaf μ) :
    product F (product G H) = (product (product F G) H).reindex (Equiv.prodAssoc ι κ μ)
  move_product {ι κ : Type} [Finite ι] [Finite κ] (g) (F : L.Sheaf ι) (G : L.Sheaf κ) :
    move g (product F G) = product (move g F) (move g G)
  sat_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → sat (product F G) = (sat F).tens (sat G)
  height_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Sheaf.Apart F G → height (product F G) = rk (sat G) * height F + rk (sat F) * height G
  product_mono_left {ι κ : Type} [Finite ι] [Finite κ] {F F' : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F' G → F ≤ F' → product F G ≤ product F' G
  map_product {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] (f : Mat ι ι') {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Sheaf.Apart F G → product (F.map f) G = (product F G).map (f.left κ)
  sheaf_product {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {G : L.Sheaf κ} : Sheaf.Apart (sheaf X) G → product (sheaf X) G = (sheaf X).tens G
  ideal_product {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → product (ideal V) (ideal V') = (ideal (V + V')).pow (Unit × Unit)

namespace GaussianFoundations.Sheaf
end GaussianFoundations.Sheaf
section
open GaussianFoundations GaussianFoundations.Sheaf
export GaussianFoundations.Sheaves (product product_of_not_apart product_comm product_assoc move_product sat_product height_product product_mono_left
  map_product sheaf_product ideal_product)
@[simp] alias fgx12_7 := move_product

variable [World L] [Sheaves L]

def GaussianFoundations.Sheaf.times (I : L.Sheaf Unit) (F : L.Sheaf ι) : L.Sheaf ι := (Sheaves.product I F).reindex (Equiv.punitProd ι)

instance : SMul (L.Sheaf Unit) (L.Sheaf ι) := ⟨times⟩
instance : Mul (L.Sheaf Unit) := ⟨times⟩
instance : One (L.Sheaf Unit) := ⟨⊤⟩

end
end
end
end

-- Sheaves/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
end GaussianFoundations.Sheaf
section
open GaussianFoundations GaussianFoundations.Sheaf
open Lin.Sub
variable {L L' : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ]

@[simp] theorem GaussianFoundations.Sheaf.box_const (Q : L.Sub Unit) : (box fun _ : ι => Q) = Q.pow ι := rfl
@[simp] theorem GaussianFoundations.Hom.map_box (φ : Hom L L') (Q : ι → L.Sub Unit) : φ (box Q) = box fun i => φ (Q i) := by simp [box]
theorem GaussianFoundations.Sheaf.box_mono {Q Q' : ι → L.Sub Unit} (h : ∀ i, Q i ≤ Q' i) : box Q ≤ box Q' := inter_mono fun i => comap_mono _ (h i)
theorem GaussianFoundations.Sheaf.box_eq_pi (Q : ι → L.Sub Unit) : box Q = (pi Q).reindex (.prodPUnit ι) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

variable [World L] [Core L] {F F' G G' H : L.Sheaf ι} {X Y : L.Sub ι} {V V' : L.Div}

theorem GaussianFoundations.Sheaf.le_sheaf_iff (h : Bdl X) : F ≤ sheaf X ↔ sat F ≤ X := ⟨fun l => sat_sheaf h ▸ sat.mono l, le_sheaf h⟩
theorem GaussianFoundations.Sheaf.le_sheaf_sat (F : L.Sheaf ι) : F ≤ sheaf (sat F) := le_sheaf (isBundle_sat F) le_rfl
theorem GaussianFoundations.Sheaf.sheaf_le_sheaf (h : Bdl X) (h' : Bdl Y) : sheaf X ≤ sheaf Y ↔ X ≤ Y := by rw [le_sheaf_iff h', sat_sheaf h]
theorem GaussianFoundations.Sheaf.sheaf_inj (h : Bdl X) (h' : Bdl Y) : sheaf X = sheaf Y ↔ X = Y := by simp only [le_antisymm_iff, sheaf_le_sheaf, h, h']
theorem GaussianFoundations.Sheaf.sat_sheaf_le (X : L.Sub ι) : sat (sheaf X) ≤ X := by by_cases h : Bdl X <;> simp [h, sheaf_of_not_isBundle]
theorem GaussianFoundations.Sheaf.sheaf_mono (h : Bdl Y) (l : X ≤ Y) : sheaf X ≤ sheaf Y := le_sheaf h ((sat_sheaf_le X).trans l)

@[simp] theorem GaussianFoundations.Sheaf.sheaf_top : sheaf (⊤ : L.Sub ι) = ⊤ := top_le_iff.1 (le_sheaf Bdl.top le_top)
theorem GaussianFoundations.Sheaf.sheaf_inf (h : Bdl X) (h' : Bdl Y) : sheaf (X ⊓ Y) = sheaf X ⊓ sheaf Y :=
  eq_of_forall_le_iff fun F => by simp only [le_inf_iff, le_sheaf_iff, h, h', Bdl.inf h h']
theorem GaussianFoundations.Sheaf.sheaf_comap (f : Mat κ ι) (h : Bdl X) : sheaf (X.comap f) = (sheaf X).comap f :=
  eq_of_forall_le_iff fun F => by simp only [← map_le_iff, le_sheaf_iff, h, Bdl.comap h, Hom.map_map]

theorem GaussianFoundations.Sheaf.sheaf_finsetInf {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : sheaf (s.inf X) = s.inf fun a => sheaf (X a) :=
  eq_of_forall_le_iff fun F => by simp +contextual only [Finset.le_inf_iff, le_sheaf_iff, h, Bdl.finsetInf h]
theorem GaussianFoundations.Sheaf.sheaf_inter [Finite α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : sheaf (inter X) = inter fun a => sheaf (X a) :=
  sheaf_finsetInf fun a _ => h a

private theorem GaussianFoundations.Sheaf.sheaf_sum [Finite α] {κ : α → Type} [∀ a, Finite (κ a)] {X : ∀ a, L.Sub (κ a)} {f : ∀ a, Mat ι (κ a)} (h : ∀ a, Bdl (X a)) :
    sheaf (inter fun a => (X a).comap (f a)) = inter fun a => (sheaf (X a)).comap (f a) := by
  rw [sheaf_inter fun a => Bdl.comap (h a)]; simp only [sheaf_comap, h]

theorem GaussianFoundations.Sheaf.sheaf_reindex (e : ι ≃ κ) (h : Bdl X) : sheaf (X.reindex e) = (sheaf X).reindex e := sheaf_comap _ h
theorem GaussianFoundations.Sheaf.sheaf_prod {Y : L.Sub κ} (h : Bdl X) (h' : Bdl Y) : sheaf (X.prod Y) = (sheaf X).prod (sheaf Y) := by
  rw [prod, sheaf_inf (Bdl.comap h) (Bdl.comap h'), sheaf_comap _ h, sheaf_comap _ h', prod]
theorem GaussianFoundations.Sheaf.sheaf_sigma [Finite α] {κ : α → Type} [∀ a, Finite (κ a)] {X : ∀ a, L.Sub (κ a)} (h : ∀ a, Bdl (X a)) :
    sheaf (sigma X) = sigma fun a => sheaf (X a) := sheaf_sum h
theorem GaussianFoundations.Sheaf.sheaf_pi [Finite α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : sheaf (pi X) = pi fun a => sheaf (X a) := sheaf_sum h
theorem GaussianFoundations.Sheaf.sheaf_left (h : Bdl X) : sheaf (X.left κ) = (sheaf X).left κ := sheaf_sum fun _ => h
theorem GaussianFoundations.Sheaf.sheaf_right (h : Bdl X) : sheaf (X.right κ) = (sheaf X).right κ := sheaf_sum fun _ => h
theorem GaussianFoundations.Sheaf.sheaf_pow {Q : L.Sub Unit} (h : Bdl Q) : sheaf (Q.pow κ) = (sheaf Q).pow κ := sheaf_sum fun _ => h
theorem GaussianFoundations.Sheaf.sheaf_tens {Y : L.Sub κ} (h : Bdl X) (h' : Bdl Y) : sheaf (X.tens Y) = (sheaf X).tens (sheaf Y) := by
  rw [tens, sheaf_inf (Bdl.left h) (Bdl.right h'), sheaf_left h, sheaf_right h', tens]

@[simp] theorem GaussianFoundations.Sheaf.height_bot : height (⊥ : L.Sheaf ι) = 0 := by simpa using height_exact (1 : Mat ι ι) (⊥ : L.Sheaf ι)

@[simp] theorem GaussianFoundations.Sheaf.height_sheaf (h : Bdl X) : height (sheaf X) = ht X := by
  simpa [deg, Degrees.vol_zero] using Core.height_sheaf_inf_box (V := fun _ => 0) (fun _ => le_rfl) h

@[simp] theorem GaussianFoundations.Sheaf.height_top : height (⊤ : L.Sheaf ι) = 0 := by rw [← sheaf_top, height_sheaf Bdl.top, Degrees.ht_top]

theorem GaussianFoundations.Sheaf.height_anti (h : F ≤ G) (s : sat G ≤ sat F) : height G ≤ height F := h.eq_or_lt.elim (· ▸ le_rfl) fun l => (height_lt l s).le

theorem GaussianFoundations.Sheaf.eq_of_le (h : F ≤ G) (s : sat G ≤ sat F) (e : height F ≤ height G) : F = G := h.eq_of_not_lt fun l => (height_lt l s).not_ge e
theorem GaussianFoundations.Sheaf.sat_eq_of_rk_le (h : F ≤ G) (r : rk (sat G) ≤ rk (sat F)) : sat F = sat G := eq_of_le_of_rk_le (sat.mono h) r

theorem GaussianFoundations.Sheaf.ht_sat_le (F : L.Sheaf ι) : ht (sat F) ≤ height F := by simpa using height_anti (le_sheaf_sat F)
@[simp] theorem GaussianFoundations.Sheaf.height_nonneg (F : L.Sheaf ι) : 0 ≤ height F := (Degrees.ht_nonneg (isBundle_sat F)).trans (ht_sat_le F)

theorem GaussianFoundations.Sheaf.sheaf_sat_eq_iff : sheaf (sat F) = F ↔ height F ≤ ht (sat F) :=
  ⟨fun h => by simpa using (congrArg height h).ge, fun h => (eq_of_le (le_sheaf_sat F) (by simp) (by simpa)).symm⟩

@[simp] theorem GaussianFoundations.Sheaf.sheaf_bot : sheaf (⊥ : L.Sub ι) = ⊥ := by simpa using sheaf_sat_eq_iff (F := (⊥ : L.Sheaf ι))
@[simp] theorem GaussianFoundations.Sheaf.sheaf_ker (f : Mat ι κ) : sheaf (ker f : L.Sub ι) = ker f := by rw [sheaf_comap _ Bdl.bot, sheaf_bot]
@[simp] theorem GaussianFoundations.Sheaf.sat_eq_bot : sat F = ⊥ ↔ F = ⊥ := by simpa using (le_sheaf_iff (F := F) Bdl.bot).symm

theorem GaussianFoundations.Sheaf.height_map_eq {f : Mat ι κ} (h : ∀ x ∈ F, f.app x = 0 → x = 0) : height (F.map f) = height F := by
  have : F ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this] using height_exact f F

@[simp] theorem GaussianFoundations.Sheaf.height_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : height (F.reindex e) = height F := by
  rw [reindex_eq_map]; exact height_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

@[simp] theorem GaussianFoundations.Sheaf.height_prod (F : L.Sheaf ι) (G : L.Sheaf κ) : height (F.prod G) = height F + height G := by
  rw [← height_exact .fst, map_fst_prod, ker, comap_fst, ← prod_inf, inf_bot_eq, inf_top_eq, ← map_inr, add_comm,
    height_map_eq fun x _ h => by simpa [funext_iff] using h]

theorem GaussianFoundations.Sheaf.height_fibre (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) : height (F ⊓ G.comap f) + height (F.map f ⊔ G) = height F + height G := by
  rw [← height_prod F G, ← height_exact (f.copair 1) (F.prod G), map_copair_prod, Lin.Sub.map_one,
    ← height_map_eq (f := .pair (1 : Mat ι ι) (-f)) (F := F ⊓ _) fun x _ h => by simp_all [funext_iff]]
  congr 2
  refine le_antisymm (map_le_iff.2 fun x h => by simp_all [funext_iff]) fun x h => ?_
  have e : f.app (fun i => x (.inl i)) = -fun k => x (.inr k) := by simp_all [eq_neg_iff_add_eq_zero]
  exact ⟨fun i => x (.inl i), by simpa [e] using mem_prod.1 h.1, by simp [e, funext_iff]⟩

theorem GaussianFoundations.Sheaf.height_sup_add_inf (F G : L.Sheaf ι) : height (F ⊔ G) + height (F ⊓ G) = height F + height G := by
  simpa [add_comm] using height_fibre 1 F G

theorem GaussianFoundations.Sheaf.height_comap (f : Mat κ ι) (F : L.Sheaf ι) : height (F.comap f) = height F - height (map f ⊤ ⊔ F) :=
  eq_sub_of_add_eq (by simpa using height_fibre f ⊤ F)

theorem GaussianFoundations.Sheaf.height_map_le (f : Mat ι κ) (F : L.Sheaf ι) : height (F.map f) ≤ height F := by simp [← height_exact f F]
theorem GaussianFoundations.Sheaf.height_comap_le (f : Mat κ ι) (F : L.Sheaf ι) : height (F.comap f) ≤ height F := by simp [height_comap]
theorem GaussianFoundations.Sheaf.height_sup_le (F G : L.Sheaf ι) : height (F ⊔ G) ≤ height F + height G := by simp [← height_sup_add_inf F G]
theorem GaussianFoundations.Sheaf.height_inf_le (F G : L.Sheaf ι) : height (F ⊓ G) ≤ height F + height G := by simp [← height_sup_add_inf F G]

theorem GaussianFoundations.Sheaf.height_finsetSup_le (s : Finset β) (F : β → L.Sheaf ι) : height (s.sup F) ≤ ∑ a ∈ s, height (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [Finset.sup_cons, Finset.sum_cons]; linarith [height_sup_le (F a) (s.sup F)]

theorem GaussianFoundations.Sheaf.height_finsetInf_le (s : Finset β) (F : β → L.Sheaf ι) : height (s.inf F) ≤ ∑ a ∈ s, height (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [Finset.inf_cons, Finset.sum_cons]; linarith [height_inf_le (F a) (s.inf F)]

@[simp] theorem GaussianFoundations.Sheaf.height_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (F : ∀ a, L.Sheaf (ι a)) :
    height (sigma F) = ∑ a, height (F a) :=
  sigma_sum (T := Unit) ⟨fun _ => True, trivial, fun _ => id, id, id⟩ (fun _ F => height (L := L) F) (by simp) (by simp) (by simp)
    (fun _ => ()) F fun _ => trivial

@[simp] theorem GaussianFoundations.Sheaf.height_pi [Fintype α] (F : α → L.Sheaf ι) : height (pi F) = ∑ a, height (F a) := by simp [pi_eq_sigma]
@[simp] theorem GaussianFoundations.Sheaf.height_box [Fintype α] (I : α → L.Sheaf Unit) : height (box I) = ∑ a, height (I a) := by simp [box_eq_pi]
@[simp] theorem GaussianFoundations.Sheaf.height_right (F : L.Sheaf ι) : height (F.right κ) = Nat.card κ * height F := by have := Fintype.ofFinite κ; simp [right]
@[simp] theorem GaussianFoundations.Sheaf.height_left (F : L.Sheaf ι) : height (F.left κ) = Nat.card κ * height F := by simp [left_eq_right]
@[simp] theorem GaussianFoundations.Sheaf.height_pow (I : L.Sheaf Unit) : height (I.pow κ) = Nat.card κ * height I := by simp [pow_eq_right]

theorem GaussianFoundations.Sheaf.height_eq_zero : height F = 0 ↔ ∃ X, Neutral X ∧ sheaf X = F :=
  ⟨fun h => ⟨_, neutral_iff_le.2 ⟨isBundle_sat F, h ▸ ht_sat_le F⟩, sheaf_sat_eq_iff.2 (h ▸ Degrees.ht_nonneg (isBundle_sat F))⟩,
    by rintro ⟨X, h, rfl⟩; rw [height_sheaf h.1, h.2]⟩

theorem GaussianFoundations.Sheaf.height_neutral (h : Neutral X) : height (sheaf X) = 0 := height_eq_zero.2 ⟨X, h, rfl⟩
theorem GaussianFoundations.Sheaf.sheaf_sat_of_height (h : height F ≤ 0) : sheaf (sat F) = F := sheaf_sat_eq_iff.2 (h.trans (Degrees.ht_nonneg (isBundle_sat F)))

theorem GaussianFoundations.Sheaf.sheaf_map (f : Mat ι κ) (h : Neutral X) : sheaf (X.map f) = (sheaf X).map f := by
  simpa [h.1] using sheaf_sat_of_height ((height_map_le f _).trans (height_neutral h).le)

theorem GaussianFoundations.Sheaf.sheaf_sup (h : Neutral X) (h' : Neutral Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  rw [Lin.Sub.sup_eq_map, sheaf_map _ (Neutral.prod h h'), sheaf_prod h.1 h'.1, ← Lin.Sub.sup_eq_map]

theorem GaussianFoundations.Sheaf.height_map_sheaf (f : Mat ι κ) (h : Bdl X) : height ((sheaf X).map f) = ht X - ht (X ⊓ ker f) := by
  rw [← height_sheaf h, ← height_exact f (sheaf X), ← sheaf_ker, ← sheaf_inf h (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), height_sheaf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]; ring

theorem GaussianFoundations.Sheaf.height_sheaf_sup (h : Bdl X) (h' : Bdl Y) : height (sheaf X ⊔ sheaf Y) = ht X + ht Y - ht (X ⊓ Y) :=
  eq_sub_of_add_eq (by simpa [← sheaf_inf, h, h', Bdl.inf h h'] using height_sup_add_inf (sheaf X) (sheaf Y))

theorem GaussianFoundations.Sheaf.len_eq (F G : L.Sheaf ι) : len F G = height (F ⊓ G) - height F := by unfold len; linarith [height_sup_add_inf F G]
theorem GaussianFoundations.Sheaf.len_of_ge (h : G ≤ F) : len F G = height G - height F := by simp [len, h]
theorem GaussianFoundations.Sheaf.len_of_le (h : F ≤ G) : len F G = 0 := by simp [len, h]
@[simp] theorem GaussianFoundations.Sheaf.len_self (F : L.Sheaf ι) : len F F = 0 := len_of_le le_rfl
@[simp] theorem GaussianFoundations.Sheaf.len_top (F : L.Sheaf ι) : len F ⊤ = 0 := len_of_le le_top
@[simp] theorem GaussianFoundations.Sheaf.bot_len (F : L.Sheaf ι) : len ⊥ F = 0 := len_of_le bot_le
@[simp] theorem GaussianFoundations.Sheaf.top_len (F : L.Sheaf ι) : len ⊤ F = height F := by simp [len]
theorem GaussianFoundations.Sheaf.len_swap (F G : L.Sheaf ι) : len G F = len F G + height F - height G := by simp only [len, sup_comm]; ring
theorem GaussianFoundations.Sheaf.len_sup_self (F G : L.Sheaf ι) : len (F ⊔ G) G = len F G := by simp [len]
theorem GaussianFoundations.Sheaf.len_self_inf (F G : L.Sheaf ι) : len F (F ⊓ G) = len F G := by simp [len_eq]
theorem GaussianFoundations.Sheaf.len_le_height (F G : L.Sheaf ι) : len F G ≤ height G := by simp [len]

theorem GaussianFoundations.Sheaf.len_sup_eq (F F' G : L.Sheaf ι) : len (F ⊔ F') G = len F (F' ⊔ G) + len F' G := by simp [len, sup_assoc]
theorem GaussianFoundations.Sheaf.len_inf_eq (F G G' : L.Sheaf ι) : len F (G ⊓ G') = len F G + len (F ⊓ G) G' := by simp [len_eq, inf_assoc]
theorem GaussianFoundations.Sheaf.len_add_len (h : G ≤ F) (h' : H ≤ G) : len F G + len G H = len F H := by simp [len_of_ge, h, h', h'.trans h]

theorem GaussianFoundations.Sheaf.len_map (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) : len (F.map f) G = len F (G.comap f) := by
  rw [len, len_eq]; linarith [height_fibre f F G]

theorem GaussianFoundations.Sheaf.len_nonneg (s : sat F ≤ sat G) : 0 ≤ len F G := sub_nonneg.2 (height_anti le_sup_right (by simpa))
theorem GaussianFoundations.Sheaf.le_of_len_le (s : sat F ≤ sat G) (h : len F G ≤ 0) : F ≤ G := sup_eq_right.1 (eq_of_le le_sup_right (by simpa) (sub_nonpos.1 h)).symm
theorem GaussianFoundations.Sheaf.le_iff_len : F ≤ G ↔ sat F ≤ sat G ∧ len F G = 0 := ⟨fun h => ⟨sat.mono h, len_of_le h⟩, fun h => le_of_len_le h.1 h.2.le⟩

theorem GaussianFoundations.Sheaf.len_le_torsion (s : sat F ≤ sat G) : len F G ≤ height G - ht (sat G) := sub_le_sub_left (by simpa [s] using ht_sat_le (F ⊔ G)) _

theorem GaussianFoundations.Sheaf.len_mono_left (h : F ≤ F') (s : sat F' ≤ sat F ⊔ sat G) : len F G ≤ len F' G :=
  sub_le_sub_left (height_anti (sup_le_sup_right h G) (by simpa)) _

theorem GaussianFoundations.Sheaf.len_anti_right (h : G' ≤ G) (s : sat F ⊓ sat G ≤ sat G') : len F G ≤ len F G' := by
  rw [len_eq, len_eq]; exact sub_le_sub_right (height_anti (inf_le_inf_left F h) (by simpa)) _

theorem GaussianFoundations.Sheaf.len_mono (h : F ≤ F') (h' : G' ≤ G) (s : sat F' ≤ sat G') : len F G ≤ len F' G' :=
  (len_anti_right h' (inf_le_left.trans ((sat.mono h).trans s))).trans (len_mono_left h (s.trans le_sup_right))

theorem GaussianFoundations.Sheaf.len_triangle (s : sat F ≤ sat G) (s' : sat G ≤ sat H) : len F H ≤ len F G + len G H := by
  linarith [len_sup_eq F G H, len_mono (le_refl F) (le_sup_left : G ≤ G ⊔ H) s,
    len_mono (le_sup_left : F ≤ F ⊔ G) (le_refl H) (by simp [s', s.trans s'])]

theorem GaussianFoundations.Sheaf.len_sup_right (s : sat F ≤ sat G) (H : L.Sheaf ι) : len (F ⊔ H) (G ⊔ H) ≤ len F G := by
  refine le_trans (le_of_eq ?_) (len_mono (le_refl F) (le_sup_left : G ≤ G ⊔ H) s)
  unfold len; congr 2; order

theorem GaussianFoundations.Sheaf.len_inf_right (s : sat F ≤ sat G) (H : L.Sheaf ι) : len (F ⊓ H) (G ⊓ H) ≤ len F G := by
  refine le_trans (le_of_eq ?_) (len_mono (inf_le_left : F ⊓ H ≤ F) (le_refl G) s)
  rw [len_eq, len_eq]; congr 2; order

theorem GaussianFoundations.Sheaf.len_sup_sup (s : sat F ≤ sat G) (s' : sat F' ≤ sat G') : len (F ⊔ F') (G ⊔ G') ≤ len F G + len F' G' :=
  (len_triangle (G := G ⊔ F') (by simp only [Hom.map_sup]; gcongr) (by simp only [Hom.map_sup]; gcongr)).trans
    (add_le_add (len_sup_right s _) (by simpa only [sup_comm G] using len_sup_right s' G))

theorem GaussianFoundations.Sheaf.len_inf_inf (s : sat F ≤ sat G) (s' : sat F' ≤ sat G') : len (F ⊓ F') (G ⊓ G') ≤ len F G + len F' G' :=
  (len_triangle (G := G ⊓ F') (by simp only [Hom.map_inf]; gcongr) (by simp only [Hom.map_inf]; gcongr)).trans
    (add_le_add (len_inf_right s _) (by simpa only [inf_comm G] using len_inf_right s' G))

theorem GaussianFoundations.Sheaf.len_sup_le (s : sat F ≤ sat G) (s' : sat F' ≤ sat G) : len (F ⊔ F') G ≤ len F G + len F' G := by simpa using len_sup_sup s s'
theorem GaussianFoundations.Sheaf.len_inf_le (s : sat F ≤ sat G) (s' : sat F ≤ sat G') : len F (G ⊓ G') ≤ len F G + len F G' := by simpa using len_inf_inf s s'

theorem GaussianFoundations.Sheaf.len_finsetSup_le {s : Finset β} {F G : β → L.Sheaf ι} (h : ∀ a ∈ s, sat (F a) ≤ sat (G a)) :
    len (s.sup F) (s.sup G) ≤ ∑ a ∈ s, len (F a) (G a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.sup_cons, Finset.sup_cons, Finset.sum_cons]
    exact (len_sup_sup h.1 (by simpa only [Hom.map_finsetSup] using Finset.sup_mono_fun h.2)).trans (add_le_add le_rfl (ih h.2))

theorem GaussianFoundations.Sheaf.len_finsetInf_le {s : Finset β} {F G : β → L.Sheaf ι} (h : ∀ a ∈ s, sat (F a) ≤ sat (G a)) :
    len (s.inf F) (s.inf G) ≤ ∑ a ∈ s, len (F a) (G a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons]
    exact (len_inf_inf h.1 (by simpa only [Hom.map_finsetInf] using Finset.inf_mono_fun h.2)).trans (add_le_add le_rfl (ih h.2))

theorem GaussianFoundations.Sheaf.len_map_le (f : Mat ι κ) (s : sat F ≤ sat G) : len (F.map f) (G.map f) ≤ len F G :=
  (len_map ..).trans_le (len_mono le_rfl ((gc f).le_u_l G) s)
theorem GaussianFoundations.Sheaf.len_comap_le (f : Mat κ ι) (s : sat F ≤ sat G) : len (F.comap f) (G.comap f) ≤ len F G :=
  (len_map ..).symm.trans_le (len_mono ((gc f).l_u_le F) le_rfl s)

@[simp] theorem GaussianFoundations.Sheaf.len_reindex (e : ι ≃ κ) (F G : L.Sheaf ι) : len (F.reindex e) (G.reindex e) = len F G := by simp [len, ← reindex_sup]
@[simp] theorem GaussianFoundations.Sheaf.len_prod (F G : L.Sheaf ι) (F' G' : L.Sheaf κ) : len (F.prod F') (G.prod G') = len F G + len F' G' := by
  simp only [len, ← prod_sup, height_prod]; ring
@[simp] theorem GaussianFoundations.Sheaf.len_pi [Fintype α] (F G : α → L.Sheaf ι) : len (pi F) (pi G) = ∑ a, len (F a) (G a) := by simp [len, ← pi_sup]
@[simp] theorem GaussianFoundations.Sheaf.len_left (F G : L.Sheaf ι) : len (F.left κ) (G.left κ) = Nat.card κ * len F G := by simp [len, ← left_sup, mul_sub]
@[simp] theorem GaussianFoundations.Sheaf.len_right (F G : L.Sheaf ι) : len (F.right κ) (G.right κ) = Nat.card κ * len F G := by simp [len, ← right_sup, mul_sub]
@[simp] theorem GaussianFoundations.Sheaf.len_pow (I J : L.Sheaf Unit) : len (I.pow κ) (J.pow κ) = Nat.card κ * len I J := by simp [len, ← Lin.Sub.pow_sup, mul_sub]

theorem GaussianFoundations.Sheaf.ideal_anti (h : V ≤ V') : ideal V' ≤ ideal (L := L) V := by rw [← inf_eq_right, ← ideal_sup, sup_eq_right.2 h]

@[simp] theorem GaussianFoundations.Sheaf.mem_ideals {V : ι → L.Div} {x} : x ∈ ideals V ↔ ∀ i, (fun _ => x i) ∈ ideal (V i) := mem_box
@[simp] theorem GaussianFoundations.Sheaf.ideals_const (V : L.Div) : (ideals fun _ : ι => V) = (ideal V).pow ι := rfl
@[simp] theorem GaussianFoundations.Sheaf.sat_ideals (V : ι → L.Div) : sat (ideals V) = ⊤ := by simp [ideals]
theorem GaussianFoundations.Sheaf.ideals_anti {V V' : ι → L.Div} (h : ∀ i, V i ≤ V' i) : ideals V' ≤ ideals V := box_mono fun i => ideal_anti (h i)
theorem GaussianFoundations.Sheaf.ideals_elim (V : ι → L.Div) (V' : κ → L.Div) : ideals (Sum.elim V V') = (ideals V).prod (ideals V') := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem GaussianFoundations.Sheaf.height_inf_ideals {V : ι → L.Div} (hV : ∀ i, 0 ≤ V i) (h : Bdl X) : height (sheaf X ⊓ ideals V) = -deg (fun i => -V i) X :=
  Core.height_sheaf_inf_box hV h

theorem GaussianFoundations.Sheaf.height_inf_ideal (hV : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊓ (ideal V).pow ι) = ht X + rk X * ddeg V := by
  have : vol (fun _ => -V) X = rk X * ddeg (-V) := by simpa [Degrees.vol_zero, ddeg] using Degrees.vol_add (fun _ => 0) (-V) X
  rw [← ideals_const, height_inf_ideals (fun _ => hV) h, deg, this]; simp

theorem GaussianFoundations.Sheaf.height_ideal (hV : 0 ≤ V) : height (ideal V) = ddeg V := by
  simpa [Degrees.ht_top] using height_inf_ideal (ι := Unit) hV Bdl.top

theorem GaussianFoundations.Sheaf.ideal_inf (hV : 0 ≤ V) (hV' : 0 ≤ V') : ideal (V ⊓ V') = ideal V ⊔ ideal V' := by
  refine (eq_of_le (sup_le (ideal_anti inf_le_left) (ideal_anti inf_le_right)) (by simp) ?_).symm
  have := height_sup_add_inf (ideal V) (ideal V')
  rw [← ideal_sup, height_ideal hV, height_ideal hV', height_ideal (hV.trans le_sup_left), ← map_add, ← inf_add_sup V V', map_add] at this
  rw [height_ideal (le_inf hV hV')]; linarith

theorem GaussianFoundations.Sheaf.ideals_le_comap {V : ι → L.Div} {V' : κ → L.Div} {f : Mat ι κ} (h : f.Integral (fun i => -V i) fun k => -V' k) :
    ideals V ≤ (ideals V').comap f := by
  classical
  have := Fintype.ofFinite ι
  intro x hx
  simp only [mem_comap, mem_ideals, Mat.app_eq_sum] at hx ⊢
  refine fun k => fun_sum_mem (x := fun i _ => f.row k i • x i) fun i _ => ?_
  by_cases l : V' k ≤ V i
  · exact zsmul_mem (ideal_anti l (hx i)) (f.row k i)
  · have := h k (Pi.single i 1) fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact l (neg_le_neg_iff.1 hj)) _
    simp_all [Mat.app_single]

end
end
end

-- Sheaves/Presentations.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L L' : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

structure Pres (L : Lin) [World L] (ι : Type) where
  κ : Type
  [finite : Finite κ]
  V : κ → L.Div
  X : L.Sub κ
  f : Mat κ ι
  nonneg (k) : 0 ≤ V k
  bdl : Bdl X

instance fgx21_1 : FoundationFieldType (@Pres.finite) := @Pres.finite

namespace Pres
variable (p q : Pres L ι)

abbrev map (f : Mat ι κ) : Pres L κ := ⟨p.κ, p.V, p.X, f.comp p.f, p.nonneg, p.bdl⟩

abbrev sup : Pres L ι :=
  ⟨p.κ ⊕ q.κ, Sum.elim p.V q.V, p.X.prod q.X, p.f.copair q.f, Sum.rec p.nonneg q.nonneg, Bdl.prod p.bdl q.bdl⟩

abbrev copy (g : Equiv.Perm Site) : Pres L ι := ⟨p.κ, p.V, perm g p.X, p.f, p.nonneg, Invariant.bdl_perm g p.bdl⟩

abbrev K : L.Sub p.κ := p.X ⊓ ker p.f

theorem bundle_presentation_subspace : Bdl p.K := Bdl.inf p.bdl (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))

variable [Core L]

def val : L.Sheaf ι := (sheaf p.X ⊓ ideals p.V).map p.f

@[simp] theorem sat_val : sat p.val = p.X.map p.f := by simp [val, p.bdl]

theorem height_val : height p.val = deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) p.X := by
  have := height_exact p.f (sheaf p.X ⊓ ideals p.V)
  rw [inf_right_comm, ← sheaf_ker, ← sheaf_inf p.bdl (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), height_inf_ideals p.nonneg p.bundle_presentation_subspace,
    height_inf_ideals p.nonneg p.bdl] at this
  unfold val; linarith

@[simp] theorem val_map (f : Mat ι κ) : (p.map f).val = p.val.map f := (Lin.Sub.map_map ..).symm

@[simp] theorem val_sup : (p.sup q).val = p.val ⊔ q.val := by
  simp only [val]; rw [sheaf_prod p.bdl q.bdl, ideals_elim, ← prod_inf, map_copair_prod]

end Pres

variable [Core L] {F : L.Sheaf ι} {X : L.Sub ι}

theorem exists_pres (F : L.Sheaf ι) : ∃ p : Pres L ι, p.val = F :=
  let ⟨κ, _, V, X, f, n, b, e⟩ := Core.exists_image F; ⟨⟨κ, V, X, f, n, b⟩, e⟩

theorem hom_ext (φ ψ : Hom (Core.lin L) L') (h : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Bdl X → φ (sheaf X) = ψ (sheaf X))
    (h' : ∀ V : L.Div, φ (ideal V) = ψ (ideal V)) (F : L.Sheaf ι) : φ F = ψ F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  simp [Pres.val, ideals, h', h _ p.bdl]

def images (P : Class L) : Class (Core.lin L) :=
  let Mem {ι : Type} [Finite ι] (F : L.Sheaf ι) := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F
  have top {ι : Type} [Finite ι] : Mem (⊤ : L.Sheaf ι) := ⟨ι, ‹_›, ⊤, 1, by simp⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (g : Mat ι κ) {F G} : Mem F → Mem G → Mem (F ⊓ comap g G) := by
    rintro ⟨_, _, X, f, h, b, rfl⟩ ⟨_, _, Y, f', h', b', rfl⟩
    refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_⟩
    rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_prod b b', sheaf_ker]
    apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  { Mem, top
    inf := fun h h' => by simpa using fibre 1 h h'
    comap := fun {_ _ _ _ f _} h => by simpa using fibre f top h
    map := fun {_ _ _ _ g _} ⟨_, _, X, f, h, b, e⟩ => ⟨_, _, X, g.comp f, h, b, by rw [← e, Lin.Sub.map_map]⟩ }

variable {P Q : Class L}

theorem images_iff : images P F ↔ ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F := .rfl

theorem images_sheaf (h : P X) : images P (sheaf X) := by
  by_cases b : Bdl X
  · exact ⟨ι, ‹_›, X, 1, h, b, by simp⟩
  · simp [sheaf_of_not_isBundle b]

theorem sat_of_images : images P F → P (sat F) := by rintro ⟨_, _, X, f, h, b, rfl⟩; simpa [b] using P.map h
theorem images_mono (l : P ≤ Q) : images P ≤ images Q := fun _ _ _ ⟨_, _, X, f, h, e⟩ => ⟨_, _, X, f, l h, e⟩

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Supports.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Set Function Equiv
variable {L : Lin} [World L] [Moves L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {α β : Type*} {S T A : Set Site}
  {g h : Perm Site} {F F' : L.Sheaf ι} {G G' : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

@[simp] theorem move_ideals (g : Perm Site) (V : ι → L.Div) : move g (ideals V) = ideals V := by simp [ideals]
@[simp] theorem move_one (F : L.Sheaf ι) : move 1 F = F := hom_ext (move 1) (.id _) (by simp) (by simp) F
theorem move_mul (g h : Perm Site) (F : L.Sheaf ι) : move (g * h) F = move g (move h F) :=
  hom_ext (move (g * h)) ((move g).comp (move h)) (by simp [perm_mul]) (by simp) F
@[simp] theorem sat_move (g : Perm Site) (F : L.Sheaf ι) : sat (move g F) = perm g (sat F) :=
  hom_ext (sat.comp (move g)) ((perm g).toHom.comp sat) (by simp +contextual) (by simp) F

@[simp] theorem move_inv_move (g : Perm Site) (F : L.Sheaf ι) : move g⁻¹ (move g F) = F := by simp [← move_mul]
@[simp] theorem move_move_inv (g : Perm Site) (F : L.Sheaf ι) : move g (move g⁻¹ F) = F := by simp [← move_mul]
@[simp] theorem move_le_move : move g F ≤ move g F' ↔ F ≤ F' := ⟨fun h => by simpa using (move g⁻¹).mono h, (move g).mono⟩
@[simp] theorem move_inj : move g F = move g F' ↔ F = F' := by simp only [le_antisymm_iff, move_le_move]

@[simp] theorem Pres.val_copy (p : Pres L ι) (g : Perm Site) : (p.copy g).val = move g p.val := by simp [Pres.val]

@[simp] theorem height_move (g : Perm Site) (F : L.Sheaf ι) : height (move g F) = height F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  have : (p.copy g).K = perm g p.K := by simp [Pres.K]
  rw [← p.val_copy, Pres.height_val, p.height_val, this]
  simp only [deg, Invariant.vol_perm, Invariant.ht_perm, p.bdl, p.bundle_presentation_subspace]

@[simp] theorem len_move (g : Perm Site) (F F' : L.Sheaf ι) : len (move g F) (move g F') = len F F' := by
  simp only [len, ← Hom.map_sup, height_move]

namespace Lies

theorem mono (hF : Lies S F) (h : S ⊆ T) : Lies T F := let ⟨A, hA, e⟩ := hF; ⟨A, hA.trans h, e⟩
theorem inl (hF : Lies S F) : Lies (S ∪ T) F := mono hF subset_union_left
theorem inr (hF : Lies T F) : Lies (S ∪ T) F := mono hF subset_union_right
theorem compl (hF : Lies T F) (h : Disjoint S T) : Lies Sᶜ F := mono hF h.subset_compl_left
theorem fixed (hF : Lies S F) (hg : ∀ s ∈ S, g s = s) : move g F = F := let ⟨_, hA, _, e⟩ := hF; e g fun s h => hg s (hA h)

theorem congr (hF : Lies S F) (e : ∀ s ∈ S, g s = h s) : move g F = move h F := by
  simpa [move_mul] using congrArg (move h ·) (fixed hF (g := h⁻¹ * g) fun s hs => by simp [e s hs])

theorem image (hF : Lies S F) (g : Perm Site) : Lies (g '' S) (move g F) := by
  obtain ⟨A, hA, c, e⟩ := hF
  refine ⟨g '' A, image_mono hA, c.image _, fun k hk => ?_⟩
  rw [← move_mul]; exact congr (S := A) ⟨A, le_rfl, c, e⟩ fun s hs => hk _ ⟨s, hs, rfl⟩

theorem copy (hF : Lies (S ∪ T) F) (hg : ∀ s ∈ S, g s = s) : Lies (S ∪ g '' T) (move g F) := by
  simpa only [image_union, Site.image_of_fix hg] using image hF g

theorem exists_countable (hF : Lies S F) : ∃ T ⊆ S, T.Countable ∧ Lies T F := let ⟨A, hA, c, e⟩ := hF; ⟨A, hA, c, A, le_rfl, c, e⟩

theorem inter (hS : Lies S F) (hT : Lies T F) : Lies (S ∩ T) F := by
  obtain ⟨A, hA, cA, oA⟩ := exists_countable hS
  obtain ⟨B, hB, cB, oB⟩ := exists_countable hT
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← congr oA k1]
  refine fixed (fixed oA fix ▸ image oB h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem of_copy (hF : Lies (S ∪ T) F) (hg : ∀ s ∈ S, g s = s) (hd : Disjoint T (g '' T)) (e : move g F = F) : Lies S F := by
  have := inter hF (e ▸ copy hF hg)
  rwa [← union_inter_distrib_left, hd.inter_eq, union_empty] at this

theorem exists_move (hF : Lies S F) (hA : A.Countable) (d : Disjoint S A) (hT : T.Countable) :
    ∃ g : Perm Site, move g F = F ∧ Disjoint A (g '' T) := by
  obtain ⟨B, l, c, hF⟩ := exists_countable hF
  obtain ⟨g, fix, e⟩ := exists_copy (T := T \ B) c (hT.mono fun _ h => h.1) hA disjoint_sdiff_right
  refine ⟨g, fixed hF fix, Disjoint.mono_right (image_mono (show T ⊆ B ∪ T \ B by simp)) ?_⟩
  rw [image_union, Site.image_of_fix fix]; exact (d.mono_left l).symm.union_right e

theorem on_sat : Lies S F → On S (sat F) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← sat_move, e g h]⟩

end Lies

theorem lies_sheaf : On S X → Lies S (sheaf X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [move_sheaf, e g h]⟩
@[simp] theorem lies_ideal (V : L.Div) : Lies S (ideal V) := ⟨∅, by simp⟩
@[simp] theorem lies_ideals (V : ι → L.Div) : Lies S (ideals V) := ⟨∅, by simp⟩
theorem Pres.lies {p : Pres L ι} (h : On S p.X) : Lies S p.val := (Lies S).map ((Lies S).inf (lies_sheaf h) (lies_ideals _))

theorem lies_iff (hS : S.Countable) : Lies S F ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → move g F = F :=
  ⟨fun h _ => Lies.fixed h, fun h => ⟨S, le_rfl, hS, h⟩⟩

theorem exists_lies (F : L.Sheaf ι) : ∃ S : Set Site, S.Countable ∧ Lies S F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  exact (exists_on p.X).imp fun _ => .imp_right Pres.lies

@[simp] theorem lies_univ (F : L.Sheaf ι) : Lies univ F := let ⟨_, _, h⟩ := exists_lies F; Lies.mono h (subset_univ _)

theorem eventually_lies (F : L.Sheaf ι) : ∀ᶠ S in Site.large, Lies S F :=
  let ⟨_, c, h⟩ := exists_lies F; (Site.eventually_subset c).mono fun _ => Lies.mono h

theorem exists_lies_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (F : ∀ a, L.Sheaf (ι a)) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, Lies S (F a) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_lies _)

theorem Lies.apart_compl (hF : Lies S F) (hG : Lies Sᶜ G) : Apart F G := ⟨S, hF, hG⟩
theorem Lies.apart (hF : Lies S F) (hG : Lies T G) (h : Disjoint S T) : Apart F G := ⟨S, hF, Lies.compl hG h⟩
theorem Apart.symm (h : Apart F G) : Apart G F := let ⟨_, hF, hG⟩ := h; Lies.apart hG hF disjoint_compl_left
theorem apart_comm : Apart F G ↔ Apart G F := ⟨.symm, .symm⟩

protected theorem Apart.move (h : Apart F G) (g : Perm Site) : Apart (move g F) (move g G) :=
  let ⟨_, hF, hG⟩ := h; Lies.apart (Lies.image hF g) (Lies.image hG g) ((disjoint_image_iff g.injective).2 disjoint_compl_right)

@[simp] theorem apart_move : Apart (move g F) (move g G) ↔ Apart F G := ⟨fun h => by simpa using h.move g⁻¹, (·.move g)⟩

theorem Apart.exists_countable (h : Apart F G) : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ Lies S F ∧ Lies T G := by
  obtain ⟨A, hF, hG⟩ := h
  obtain ⟨S, lS, cS, hF⟩ := Lies.exists_countable hF
  obtain ⟨T, lT, cT, hG⟩ := Lies.exists_countable hG
  exact ⟨S, T, cS, cT, disjoint_compl_right.mono lS lT, hF, hG⟩

def ApartFrom (G : L.Sheaf κ) : Class (Core.lin L) where
  Mem F := Apart F G
  top := ⟨∅, by simp, by simp⟩
  inf := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, (Lies _).inf (Lies.inl h) (Lies.inr h'), compl_union .. ▸ Lies.inter k k'⟩
  map := fun ⟨S, h, k⟩ => ⟨S, (Lies _).map h, k⟩
  comap := fun ⟨S, h, k⟩ => ⟨S, (Lies _).comap h, k⟩

namespace Apart

theorem mem (h : Apart F G) : ApartFrom G F := h
theorem of_mem (h : ApartFrom G F) : Apart F G := h

@[simp] theorem top_left : Apart (⊤ : L.Sheaf ι) G := (ApartFrom G).top
@[simp] theorem bot_left : Apart (⊥ : L.Sheaf ι) G := (ApartFrom G).bot
@[simp] theorem ideal_left {V : L.Div} : Apart (ideal V) G := ⟨∅, by simp⟩
@[simp] theorem ideals_left {V : ι → L.Div} : Apart (ideals V) G := ⟨∅, by simp⟩
@[simp] theorem top_right : Apart F (⊤ : L.Sheaf κ) := top_left.symm
@[simp] theorem bot_right : Apart F (⊥ : L.Sheaf κ) := bot_left.symm
@[simp] theorem ideal_right {V : L.Div} : Apart F (ideal V) := ideal_left.symm
@[simp] theorem ideals_right {V : κ → L.Div} : Apart F (ideals V) := ideals_left.symm
theorem inf_left (h : Apart F G) (h' : Apart F' G) : Apart (F ⊓ F') G := (ApartFrom G).inf h h'
theorem sup_left (h : Apart F G) (h' : Apart F' G) : Apart (F ⊔ F') G := (ApartFrom G).sup h h'
theorem inf_right (h : Apart F G) (h' : Apart F G') : Apart F (G ⊓ G') := (h.symm.inf_left h'.symm).symm
theorem sup_right (h : Apart F G) (h' : Apart F G') : Apart F (G ⊔ G') := (h.symm.sup_left h'.symm).symm

theorem indep : Apart F G → Indep (sat F) (sat G) := .imp fun _ => .imp Lies.on_sat Lies.on_sat

theorem exists_indep (h : Apart F G) (X : L.Sub μ) (Y : L.Sub ν) :
    ∃ g g' : Perm Site, move g F = F ∧ move g' G = G ∧ Indep (perm g X) (perm g' Y) := by
  obtain ⟨S, T, -, cT, d, hF, hG⟩ := h.exists_countable
  obtain ⟨A, cA, hX⟩ := exists_on X
  obtain ⟨B, cB, hY⟩ := exists_on Y
  obtain ⟨g, e, d⟩ := Lies.exists_move hF cT d cA
  obtain ⟨g', e', d⟩ := Lies.exists_move hG (cA.image g) d cB
  exact ⟨g, g', e, e', On.indep (On.image hX g) (On.image hY g') d⟩

theorem exists_pres (h : Apart F G) : ∃ (p : Pres L ι) (q : Pres L κ), p.val = F ∧ q.val = G ∧ Indep p.X q.X := by
  obtain ⟨p, rfl⟩ := Sheaf.exists_pres F
  obtain ⟨q, rfl⟩ := Sheaf.exists_pres G
  obtain ⟨g, g', e, e', i⟩ := h.exists_indep p.X q.X
  exact ⟨p.copy g, q.copy g', (p.val_copy g).trans e, (q.val_copy g').trans e', i⟩

theorem exists_pres_left (h : Apart F G) : ∃ p : Pres L ι, p.val = F ∧ Apart (sheaf p.X) G := by
  obtain ⟨p, rfl⟩ := Sheaf.exists_pres F
  obtain ⟨S, T, -, cT, d, hF, hG⟩ := h.exists_countable
  obtain ⟨A, cA, hX⟩ := exists_on p.X
  obtain ⟨g, e, d⟩ := Lies.exists_move hF cT d cA
  exact ⟨p.copy g, (p.val_copy g).trans e, Lies.apart (lies_sheaf (On.image hX g)) hG d.symm⟩

theorem val_left {p : Pres L ι} (h : Apart (sheaf p.X) G) : Apart p.val G := (ApartFrom G).map ((ApartFrom G).inf h ideals_left)

end Apart

theorem apart_sheaf : Indep X Y → Apart (sheaf X) (sheaf Y) := .imp fun _ => .imp lies_sheaf lies_sheaf
theorem apart_sheaf_iff (h : Bdl X) (h' : Bdl Y) : Apart (sheaf X) (sheaf Y) ↔ Indep X Y := ⟨fun a => by simpa [h, h'] using a.indep, apart_sheaf⟩
theorem Pres.apart {p : Pres L ι} {q : Pres L κ} : Indep p.X q.X → Apart p.val q.val := .imp fun _ => .imp Pres.lies Pres.lies

theorem exists_apart (F : L.Sheaf ι) (G : L.Sheaf κ) : ∃ g : Perm Site, Apart F (move g G) :=
  let ⟨_, c, h⟩ := exists_lies F; let ⟨_, c', h'⟩ := exists_lies G
  (Site.exists_disjoint c' c).imp fun g => Lies.apart h (Lies.image h' g)

theorem images_move {P : Class L} (hP : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → P (perm g X)) : images P F → images P (move g F) := by
  rintro ⟨_, _, X, f, h, b, rfl⟩; simpa using (images P).map (images_sheaf (hP X h))

end GaussianFoundations.Sheaf
end
end

-- Ultralimits/Diagonal.lean
section
namespace GaussianFoundations
open Filter Topology
variable {I : Type*} {l : Filter I}

class Unbounded (l : Filter I) : Prop where
  out : ∃ N : I → ℕ, Tendsto N l atTop

theorem Unbounded.of_le_cofinite [Countable I] (h : l ≤ cofinite) : Unbounded l :=
  ⟨(Countable.exists_injective_nat I).imp fun _ i => Nat.cofinite_eq_atTop ▸ i.tendsto_cofinite.mono_left h⟩

theorem Unbounded.of_le_atTop {l : Filter ℕ} (h : l ≤ atTop) : Unbounded l := ⟨id, h⟩

theorem Unbounded.of_tendsto {J : Type*} {l' : Filter J} [u : Unbounded l'] {f : I → J} (h : Tendsto f l l') : Unbounded l :=
  let ⟨_, t⟩ := u; ⟨_, t.comp h⟩

instance : Unbounded (atTop : Filter ℕ) := .of_le_atTop le_rfl
instance : Unbounded (atTop : Filter ℝ) := ⟨_, tendsto_nat_floor_atTop⟩
instance [Countable I] : Unbounded (cofinite : Filter I) := .of_le_cofinite le_rfl
instance [Countable I] [Infinite I] : Unbounded (hyperfilter I : Filter I) := .of_le_cofinite hyperfilter_le_cofinite
instance [l.NeBot] [Unbounded l] : Unbounded (Ultrafilter.of l : Filter I) := .of_tendsto (f := id) (Ultrafilter.of_le l)

variable [Unbounded l]

theorem exists_slow {p : ℕ → I → Prop} (h : ∀ k, ∀ᶠ i in l, p k i) : ∃ k : I → ℕ, Tendsto k l atTop ∧ ∀ᶠ i in l, ∀ j ≤ k i, p j i := by
  classical
  obtain ⟨N, t⟩ := Unbounded.out (l := l)
  have h k : ∀ᶠ i in l, ∀ j ≤ k, p j i := (Set.finite_Iic k).eventually_all.2 fun j _ => h j
  refine ⟨fun i => Nat.findGreatest (fun k => ∀ j ≤ k, p j i) (N i), tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [t.eventually_ge_atTop k, h k] with i a b using Nat.le_findGreatest a b
  · filter_upwards [h 0] with i a using Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, p j i) (Nat.zero_le _) a

theorem exists_diagonal {C : Type*} [Countable C] {A : I → Type*} [∀ i, Nonempty (A i)] {p : C → ∀ i, A i → Prop}
    (h : ∀ s : Finset C, ∀ᶠ i in l, ∃ a, ∀ c ∈ s, p c i a) : ∃ a : ∀ i, A i, ∀ c, ∀ᶠ i in l, p c i (a i) := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat C
  obtain ⟨k, t, h⟩ := exists_slow fun k => h ((Finset.Iic k).preimage e inj.injOn)
  obtain ⟨a, h⟩ := skolem.1 (h.mono fun i h => h _ le_rfl)
  refine ⟨a, fun c => ?_⟩
  filter_upwards [h, t.eventually_ge_atTop (e c)] with i h m using h c (by simpa using m)

theorem exists_diagonal_nat {A : I → Type*} [∀ i, Nonempty (A i)] {p : ℕ → ∀ i, A i → Prop}
    (h : ∀ k, ∀ᶠ i in l, ∃ a, ∀ j ≤ k, p j i a) : ∃ a : ∀ i, A i, ∀ k, ∀ᶠ i in l, p k i (a i) :=
  exists_diagonal fun s => (h (s.sup id)).mono fun _ ⟨a, h⟩ => ⟨a, fun c m => h c (s.le_sup (f := id) m)⟩

theorem exists_diagonal_pos {A : I → Type*} [∀ i, Nonempty (A i)] {p : ℝ → ∀ i, A i → Prop} (h : ∀ ε > 0, ∀ᶠ i in l, ∃ a, p ε i a)
    (mono : ∀ {ε δ i a}, 0 < ε → ε ≤ δ → p ε i a → p δ i a) : ∃ a : ∀ i, A i, ∀ ε > 0, ∀ᶠ i in l, p ε i (a i) := by
  obtain ⟨a, h⟩ := exists_diagonal_nat (l := l) (p := fun k => p (1 / (k + 1))) fun k =>
    (h (1 / (k + 1)) (by positivity)).mono fun _ ⟨a, h⟩ => ⟨a, fun j m => mono (by positivity) (by gcongr) h⟩
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (h k).mono fun _ => mono (by positivity) hk.le

theorem exists_slow_pos {p : ℝ → I → Prop} (h : ∀ ε > 0, ∀ᶠ i in l, p ε i) :
    ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0) ∧ ∀ᶠ i in l, p (ε i) i := by
  obtain ⟨k, t, h⟩ := exists_slow fun k : ℕ => h (1 / (k + 1)) (by positivity)
  exact ⟨fun i => 1 / (k i + 1), fun _ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp t, h.mono fun _ h => h _ le_rfl⟩

end GaussianFoundations
end

-- Defs/Code.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology
variable {Z : Flow}

structure Primes (Z : Flow) where
  P : Type
  cls : P → Z
  pos_pos (p) : 0 < Z.pos (cls p)
  tendsto_pos : Tendsto (fun p => Z.pos (cls p)) cofinite atTop
  equidistributed (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' p, Z.pos (cls p) / Z.exp (cls p) * f (cls p * z⁻¹)) (comap Z.pos atTop) (𝓝 (∫ z, f z))

def Primes.Independent (π : Primes Z) : Prop := ∀ p q (m n : ℕ), 0 < m → π.cls p ^ m = π.cls q ^ n → p = q

structure PrimeDivisors (L : Lin) [Ranked L] [Degrees L] (P : Type) where
  div : P → L.Div
  div_nonneg (p) : 0 ≤ div p
  divisorDegree_div (p) : ddeg (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0

structure Code (L : Lin) [World L] (π : Primes Z) extends PrimeDivisors L π.P where
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • div p) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

variable {L : Lin} [World L] {π : Primes Z}

def Code.Lipschitz (c : Code L π) : Prop := ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  distAt ((h * Z.exp z * Z.pos (π.cls p)) • c.div p) (c.A (z * π.cls p ^ j)) (c.A z) ≤ C * h

def Code.Faithful (c : Code L π) : Prop := ∀ u, Z.pos u = 0 → (∀ z, c.A (z * u) = c.A z) → u = 1

def Primes.Weil (π : Primes Z) (ψ : Z → ℝ) : Prop := ∃ C, ∀ᶠ z in comap Z.pos atTop,
  ∑' p, Z.pos (π.cls p) * ∫ σ, Z.exp σ * ψ σ * ψ (σ * (π.cls p * z⁻¹)) ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z)

def Primes.WeilInequality (π : Primes Z) : Prop := ∀ V ∈ 𝓝 (1 : Z), ∃ ψ : Z → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧
  tsupport ψ ⊆ V ∧ 0 < ∫ σ, ψ σ ∧ ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ ∧ π.Weil ψ

class CodesGiveWeil : Prop where
  out {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {L : Lin} [World L] (c : Code L π) :
    Z.Lie → π.Independent → c.Lipschitz → c.Faithful → π.WeilInequality

end GaussianFoundations
end
end

