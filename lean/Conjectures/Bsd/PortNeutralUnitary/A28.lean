import Conjectures.Bsd.PortNeutralUnitary.A27

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.TensorReflect.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)
variable [F.PP] [F.Sym] [F.Total]
section
variable [F.Reflects]

theorem Link.flat_of_tgt {F : C.Map D} [F.PP] [F.Sym] [F.Total] [F.Reflects]
    (l : F.Link) (h : l.tgt.Flat) : l.src.Flat := by
  intro f g ex
  have m := ex.mid
  (focus (rewrite [← Link.exact_arr_iff (F.link f.src * l) (F.link f.tgt * l) (F.link g.tgt * l),
    Link.arr_mul, Link.arr_mul, Link.arr_id]; rotate_left; exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨src_id l.src, tgt_id l.src⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.trans m (Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m))⟩; exact on_iff.mpr ⟨src_id l.src, tgt_id l.src⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul f l.src.id) (congrArg (fun x => f.src * x) (src_id l.src))) (Eq.symm (Eq.trans (src_mul (link F f.src) l) (congrArg (fun x => x * l.src) (src_link F (dom_all F f.src))))), Eq.trans (Eq.trans (Arr.tgt_mul f l.src.id) (Eq.trans (congrArg (fun x => x * l.src.id.tgt) m) (congrArg (fun x => g.src * x) (tgt_id l.src)))) (Eq.symm (Eq.trans (src_mul (link F f.tgt) l) (congrArg (fun x => x * l.src) (Eq.trans (src_link F (dom_all F f.tgt)) m))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul g l.src.id) (congrArg (fun x => g.src * x) (src_id l.src))) (Eq.symm (Eq.trans (src_mul (link F f.tgt) l) (congrArg (fun x => x * l.src) (Eq.trans (src_link F (dom_all F f.tgt)) m)))), Eq.trans (Eq.trans (Arr.tgt_mul g l.src.id) (congrArg (fun x => g.tgt * x) (tgt_id l.src))) (Eq.symm (Eq.trans (src_mul (link F g.tgt) l) (congrArg (fun x => x * l.src) (src_link F (dom_all F g.tgt)))))⟩; try with_reducible rfl))
  exact h (Link.exact_arr _ _ _ (by exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.trans m (Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m))⟩) (by exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m), Eq.symm (src_link F (dom_all F g.tgt))⟩) ex)

theorem flat_of_ob {X : C.Ob} (h : (F.ob X).Flat) : X.Flat := by
  simpa using (F.link X).flat_of_tgt (by simpa using h)
include F

theorem reflect_biexact [D.Biexact] : C.Biexact where
  flat _ := F.flat_of_ob (Biexact.flat _)

theorem reflect_rightExact [D.RightExact] : C.RightExact where
  epi X f _ := by
    (focus (rewrite [← Link.epi_arr_iff (F.link f.src * F.link X) (F.link f.tgt * F.link X),
      Link.arr_mul, Link.arr_id_of]; rotate_left; exact Eq.symm (src_link F (dom_all F X)); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_id X) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f X.id) (congrArg (fun x => f.src * x) (src_id X))) (Eq.symm (Eq.trans (Link.src_mul (link F f.src) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F X)))))), Eq.trans (Eq.trans (tgt_mul f X.id) (congrArg (fun x => f.tgt * x) (tgt_id X))) (Eq.symm (Eq.trans (Link.src_mul (link F f.tgt) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F X))))))⟩; try with_reducible rfl))
    exact RightExact.epi _ (by (expose_names; exact Link.epi_arr (link F f.src) (link F f.tgt) (on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩) h))
  exact X f g ex e := by
    have m := ex.mid
    (focus (rewrite [← Link.exact_arr_iff (F.link f.src * F.link X)
      (F.link f.tgt * F.link X) (F.link g.tgt * F.link X),
      Link.arr_mul, Link.arr_mul, Link.arr_id_of]; rotate_left; exact Eq.symm (src_link F (dom_all F X)); exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_id X) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.trans m (Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m))⟩; exact on_iff.mpr ⟨Eq.trans (src_id X) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_id X) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f X.id) (congrArg (fun x => f.src * x) (src_id X))) (Eq.symm (Eq.trans (Link.src_mul (link F f.src) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F X)))))), Eq.trans (Eq.trans (tgt_mul f X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) m) (congrArg (fun x => g.src * x) (tgt_id X)))) (Eq.symm (Eq.trans (Link.src_mul (link F f.tgt) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (Eq.trans (src_link F (dom_all F f.tgt)) m)) (congrArg (fun x => g.src * x) (src_link F (dom_all F X))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g X.id) (congrArg (fun x => g.src * x) (src_id X))) (Eq.symm (Eq.trans (Link.src_mul (link F f.tgt) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (Eq.trans (src_link F (dom_all F f.tgt)) m)) (congrArg (fun x => g.src * x) (src_link F (dom_all F X)))))), Eq.trans (Eq.trans (tgt_mul g X.id) (congrArg (fun x => g.tgt * x) (tgt_id X))) (Eq.symm (Eq.trans (Link.src_mul (link F g.tgt) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F g.tgt))) (congrArg (fun x => g.tgt * x) (src_link F (dom_all F X))))))⟩; try with_reducible rfl))
    exact RightExact.exact _ (Link.exact_arr _ _ _ (by exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.trans m (Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m))⟩) (by exact on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m), Eq.symm (src_link F (dom_all F g.tgt))⟩) ex) (by exact Link.epi_arr (link F f.tgt) (link F g.tgt) (on_iff.mpr ⟨Eq.symm (Eq.trans (src_link F (dom_all F f.tgt)) m), Eq.symm (src_link F (dom_all F g.tgt))⟩) e)
end
variable [D.Rectangle]

class RectLiftable : Prop where
  lift {X Y : C.Ob} {U V : C.Cut} : U ≤ X.full → V ≤ Y.full →
    ∃ W, W ≤ (X * Y).full ∧ F.cut W = (F.split X Y).comap (F.cut U * F.cut V)

instance [F.CutSurj] : F.RectLiftable where
  lift _ _ := F.cut_surj (by (expose_names; exact dom_mul F (dom_all F X) (dom_all F Y))) (by (expose_names; exact le_trans (comap_le_full (F.split X Y) (F.cut U * F.cut V)) (Eq.mpr (congrArg (fun x => x.full ≤ (F.ob (X * Y)).full) (src_split F X Y)) (le_refl (F.ob (X * Y)).full))))

instance (priority := 100) [C.Reg] : F.RectLiftable where
  lift {X Y U V} u v := by
    refine ⟨(X.incl U * Y.incl V).im, by exact le_trans (im_le_full (X.incl U * Y.incl V)) (Eq.mpr (congrArg (fun x => x.full ≤ (X * Y).full) (Eq.trans (tgt_mul (X.incl U) (Y.incl V)) (Eq.trans (congrArg (fun x => x * (Y.incl V).tgt) (tgt_incl X U)) (congrArg (fun x => X * x) (tgt_incl Y V))))) (le_refl (X * Y).full)), ?_⟩
    apply (Mono.map_inj (f := F.split X Y) (by exact Iso.mono (iso_split F (dom_all F X) (dom_all F Y)))
      (by rw [src_split]; exact cut_le_full F (dom_mul F (dom_all F X) (dom_all F Y)) (le_trans (im_le_full (X.incl U * Y.incl V)) (Eq.mpr (congrArg (fun x => x.full ≤ (X * Y).full) (Eq.trans (tgt_mul (X.incl U) (Y.incl V)) (Eq.trans (congrArg (fun x => x * (Y.incl V).tgt) (tgt_incl X U)) (congrArg (fun x => X * x) (tgt_incl Y V))))) (le_refl (X * Y).full)))) (by exact comap_le_full (F.split X Y) (F.cut U * F.cut V))).mp
    (focus (rewrite [Epi.map_comap, cut_im, ← im_comp,
      ← F.split_nat_tgt (tgt_incl ..) (tgt_incl ..), Epi.im_comp,
      im_mul, ← cut_im, ← cut_im, im_incl, im_incl]; rotate_left; exact v; exact u; exact dom_all F (Y.incl V).src; exact dom_all F (Y.incl V).tgt; exact dom_all F (X.incl U).src; exact dom_all F (X.incl U).tgt; exact Iso.epi (iso_split F (dom_all F (X.incl U).src) (dom_all F (Y.incl V).src)); exact Eq.trans (Eq.trans (tgt_split F (X.incl U).src (Y.incl V).src) (Eq.trans (congrArg (fun x => F.5 x * F.ob (Y.incl V).src) (src_incl X U)) (congrArg (fun x => F.5 (X.sub U) * F.5 x) (src_incl Y V)))) (Eq.symm (Eq.trans (src_mul (F.arr (X.incl U)) (F.arr (Y.incl V))) (Eq.trans (congrArg (fun x => x * (F.arr (Y.incl V)).src) (Eq.trans (F.src_arr (X.incl U)) (congrArg (fun x => F.5 x) (src_incl X U)))) (congrArg (fun x => F.5 (X.sub U) * x) (Eq.trans (F.src_arr (Y.incl V)) (congrArg (fun x => F.5 x) (src_incl Y V))))))); exact dom_all F (X.incl U).src; exact dom_all F X; exact dom_all F (Y.incl V).src; exact dom_all F Y; exact dom_all F (X.incl U * Y.incl V).src; exact dom_all F (X.incl U * Y.incl V).tgt; exact Iso.epi (iso_split F (dom_all F X) (dom_all F Y)); exact Eq.mpr (congrArg (fun x => F.cut U * F.cut V ≤ x.full) (tgt_split F X Y)) (Cut.mul_le_full (cut_le_full F (dom_all F X) u) (cut_le_full F (dom_all F Y) v)); try with_reducible rfl))
variable {X Y : C.Ob} {U V : C.Cut}
namespace RectLiftable

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  F.liftCut (X * Y) ((F.split X Y).comap (F.cut U * F.cut V))

omit [F.Total] in
theorem product_le_full (X Y : C.Ob) (U V : C.Cut) :
    product F X Y U V ≤ (X * Y).full := F.liftCut_le_full ..
variable [F.RectLiftable]

theorem split_product (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (product F X Y U V)) = F.cut U * F.cut V := by
  (focus (rewrite [product, F.cut_liftCut_of_exists (RectLiftable.lift u v), Epi.map_comap]; rotate_left; exact Iso.epi (iso_split F (dom_all F X) (dom_all F Y)); exact Eq.mpr (congrArg (fun x => F.cut U * F.cut V ≤ x.full) (tgt_split F X Y)) (Cut.mul_le_full (cut_le_full F (dom_all F X) u) (cut_le_full F (dom_all F Y) v)); try with_reducible rfl))

theorem link_product (l m : F.Link) (x : X = l.src) (y : Y = m.src)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (l * m).cut (product F X Y U V) = l.cut U * m.cut V := by
  subst X Y
  (focus (rewrite [Link.cut_eq, Link.cut_eq, Link.cut_eq, Link.iso_mul, map_comp, split_product, map_mul_cut]; rotate_left; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (Link.src_iso l)) (cut_le_full F l.dom u); exact Eq.mpr (congrArg (fun x => F.cut V ≤ x.full) (Link.src_iso m)) (cut_le_full F m.dom v); exact u; exact v; exact v; exact u; exact le_trans (product_le_full F l.src m.src U V) (Eq.mpr (congrArg (fun x => (l.src * m.src).full ≤ x.full) (Link.src_mul l m)) (le_refl (l.src * m.src).full)); try with_reducible rfl))
variable [F.Reflects]

def template : C.RectTemplate where
  op := product F
  unit {X _} _ := by
    (focus (rewrite [← (F.link X * 1).cut_inj, link_product, Link.cut_full_of, Link.tgt_one,
      full_one, mul_one, mul_one]; rotate_left; exact Eq.symm (Link.src_one F); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (Link.src_one F); (expose_names; exact h); exact le_refl (full 1); (expose_names; exact le_trans (product_le_full F X 1 x (full 1)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (link F X * 1).src.full) (mul_one X)) (congrArg (fun x => X.full ≤ x.full) (Eq.trans (Link.src_mul (link F X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (Link.src_one F))) (mul_one X))))) (le_refl X.full))); (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Eq.trans (Link.src_mul (link F X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (Link.src_one F))) (mul_one X)))) (le_refl X.full))); try with_reducible rfl))
  assoc {X Y Z _ _ _} _ _ _ := by
    (focus (rewrite [← (F.link X * F.link Y * F.link Z).cut_inj,
      link_product, link_product, mul_assoc (F.link X), link_product, link_product, mul_assoc]; rotate_left; exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F Z)); (expose_names; exact h_1); (expose_names; exact h_2); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (Eq.trans (Link.src_mul (link F Y) (link F Z)) (Eq.trans (congrArg (fun x => x * (link F Z).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F Z))))); (expose_names; exact h); (expose_names; exact product_le_full F Y Z x_1 x_2); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact h); (expose_names; exact h_1); exact Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))); exact Eq.symm (src_link F (dom_all F Z)); (expose_names; exact product_le_full F X Y x x_1); (expose_names; exact h_2); (expose_names; exact le_trans (product_le_full F (X * Y) Z (product F X Y x x_1) x_2) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (link F X * link F Y * link F Z).src.full) (mul_assoc X Y Z)) (congrArg (fun x => (X * (Y * Z)).full ≤ x.full) (Eq.trans (Link.src_mul (link F X * link F Y) (link F Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Z).src) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (congrArg (fun x => X * Y * x) (src_link F (dom_all F Z)))) (mul_assoc X Y Z))))) (le_refl (X * (Y * Z)).full))); (expose_names; exact le_trans (product_le_full F X (Y * Z) x (product F Y Z x_1 x_2)) (Eq.mpr (congrArg (fun x => (X * (Y * Z)).full ≤ x.full) (Eq.trans (Link.src_mul (link F X * link F Y) (link F Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (link F Z).src) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (congrArg (fun x => X * Y * x) (src_link F (dom_all F Z)))) (mul_assoc X Y Z)))) (le_refl (X * (Y * Z)).full))); try with_reducible rfl))
  full X Y := by
    (focus (rewrite [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_full_of,
      Link.cut_full_of, Link.cut_full_of, Link.tgt_mul, full_mul]; rotate_left; exact Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); exact le_refl X.full; exact le_refl Y.full; exact le_trans (product_le_full F X Y X.full Y.full) (Eq.mpr (congrArg (fun x => (X * Y).full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (le_refl (X * Y).full)); exact Eq.mpr (congrArg (fun x => (X * Y).full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (le_refl (X * Y).full); try with_reducible rfl))
  sup {X Y _ _ _} _ _ _ := by
    (focus (rewrite [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_sup,
      Link.cut_sup, link_product, link_product, Cut.sup_mul_cut]; rotate_left; exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact h_1); (expose_names; exact h_2); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact h); (expose_names; exact h_2); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact sup_le h h_1); (expose_names; exact h_2); (expose_names; exact le_trans (product_le_full F X Y (x ⊔ x_1) x_2) (Eq.mpr (congrArg (fun x => (X * Y).full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (le_refl (X * Y).full))); (expose_names; exact sup_le (le_trans (product_le_full F X Y x x_2) (Eq.mpr (congrArg (fun x => (X * Y).full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (le_refl (X * Y).full))) (le_trans (product_le_full F X Y x_1 x_2) (Eq.mpr (congrArg (fun x => (X * Y).full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (le_refl (X * Y).full)))); try with_reducible rfl))
  map {f g _ _} _ _ := by
    (focus (rewrite [← (F.link f.tgt * F.link g.tgt).cut_inj,
      Link.cut_map (F.link f.src * F.link g.src), link_product, link_product,
      Link.arr_mul, map_mul_cut, Link.cut_map (F.link f.src), Link.cut_map (F.link g.src)]; rotate_left; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; (expose_names; exact le_trans (Link.cut_le_full (link F f.src) x) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (Link.arr (link F f.src) (link F f.tgt) f).src.full) (tgt_link F (dom_all F f.src))) (congrArg (fun x => (F.ob f.src).full ≤ x.full) (Eq.trans (Link.src_arr (link F f.src) (link F f.tgt) f) (tgt_link F (dom_all F f.src))))) (le_refl (F.ob f.src).full))); (expose_names; exact le_trans (Link.cut_le_full (link F g.src) x_1) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (Link.arr (link F g.src) (link F g.tgt) g).src.full) (tgt_link F (dom_all F g.src))) (congrArg (fun x => (F.ob g.src).full ≤ x.full) (Eq.trans (Link.src_arr (link F g.src) (link F g.tgt) g) (tgt_link F (dom_all F g.src))))) (le_refl (F.ob g.src).full))); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F g.src)), Eq.symm (src_link F (dom_all F g.tgt))⟩; exact Eq.symm (src_link F (dom_all F f.tgt)); exact Eq.symm (src_link F (dom_all F g.tgt)); (expose_names; exact map_le_full f x); (expose_names; exact map_le_full g x_1); exact Eq.symm (src_link F (dom_all F f.src)); exact Eq.symm (src_link F (dom_all F g.src)); (expose_names; exact h); (expose_names; exact h_1); exact on_iff.mpr ⟨Eq.trans (src_mul f g) (Eq.symm (Eq.trans (Link.src_mul (link F f.src) (link F g.src)) (Eq.trans (congrArg (fun x => x * (link F g.src).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F g.src)))))), Eq.trans (tgt_mul f g) (Eq.symm (Eq.trans (Link.src_mul (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt))))))⟩; (expose_names; exact le_trans (map_le_full (f * g) (product F f.src g.src x x_1)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (link F f.tgt * link F g.tgt).src.full) (tgt_mul f g)) (congrArg (fun x => (f.tgt * g.tgt).full ≤ x.full) (Eq.trans (Link.src_mul (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt))))))) (le_refl (f.tgt * g.tgt).full))); (expose_names; exact le_trans (product_le_full F f.tgt g.tgt (f.map x) (g.map x_1)) (Eq.mpr (congrArg (fun x => (f.tgt * g.tgt).full ≤ x.full) (Eq.trans (Link.src_mul (link F f.tgt) (link F g.tgt)) (Eq.trans (congrArg (fun x => x * (link F g.tgt).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F g.tgt)))))) (le_refl (f.tgt * g.tgt).full))); try with_reducible rfl))
  swap {X Y _ _} _ _ := by
    (focus (rewrite [← (F.link Y * F.link X).cut_inj, Link.cut_map (F.link X * F.link Y),
      link_product, link_product, Link.arr_swap_of, map_swap_mul]; rotate_left; (expose_names; exact Link.cut_le_full (link F X) x); (expose_names; exact Link.cut_le_full (link F Y) x_1); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F X)); (expose_names; exact h_1); (expose_names; exact h); exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact h); (expose_names; exact h_1); exact on_iff.mpr ⟨Eq.trans (src_swap X Y) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (tgt_swap X Y) (Eq.symm (Eq.trans (Link.src_mul (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))))⟩; (expose_names; exact le_trans (map_le_full (X.swap Y) (product F X Y x x_1)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (link F Y * link F X).src.full) (tgt_swap X Y)) (congrArg (fun x => (Y * X).full ≤ x.full) (Eq.trans (Link.src_mul (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X))))))) (le_refl (Y * X).full))); (expose_names; exact le_trans (product_le_full F Y X x_1 x) (Eq.mpr (congrArg (fun x => (Y * X).full ≤ x.full) (Eq.trans (Link.src_mul (link F Y) (link F X)) (Eq.trans (congrArg (fun x => x * (link F X).src) (src_link F (dom_all F Y))) (congrArg (fun x => Y * x) (src_link F (dom_all F X)))))) (le_refl (Y * X).full))); try with_reducible rfl))
end RectLiftable
variable [F.Reflects]

abbrev liftRectangle [F.RectLiftable] : C.Rectangle :=
  (RectLiftable.template F).rectangle

theorem liftRect [F.RectLiftable] : let := F.liftRectangle; F.Rect := by
  let := F.liftRectangle
  constructor
  intro X Y _ _ U V u v
  rw [(RectLiftable.template F).mul_eq u v]
  exact RectLiftable.split_product F u v
variable [C.Rectangle] [F.Rect]
include F

theorem reflect_flatRects [D.FlatRects] : C.FlatRects where
  inf_mul {X Y U V W} _ _ _ := by
    (focus (rewrite [← (F.link X * F.link Y).cut_inj, Link.cut_mul, Link.cut_inf, Link.cut_inf,
      Link.cut_mul, Link.cut_mul]; rotate_left; (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full))); (expose_names; exact le_trans h_2 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full))); (expose_names; exact le_trans h_2 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); (expose_names; exact le_trans inf_le_left (le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full)))); (expose_names; exact le_trans h_2 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); (expose_names; exact Eq.mpr (congrArg (fun x => (U ⊓ V) * W ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full (le_trans inf_le_left h) h_2)); (expose_names; exact le_trans inf_le_left (Eq.mpr (congrArg (fun x => U * W ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full h h_2))); try with_reducible rfl))
    exact Cut.inf_mul_cut (Link.cut_le_full ..) (Link.cut_le_full ..) (Link.cut_le_full ..)
  comap_mul {f Y _ _} _ _ := by
    (focus (rewrite [← (F.link f.src * F.link Y).cut_inj,
      Link.cut_mul, Link.cut_comap _ (F.link f.tgt), Link.cut_inf,
      Link.cut_mul, Link.cut_full_of,
      Link.cut_comap _ (F.link f.tgt * F.link Y), Link.cut_mul, Link.arr_mul, Link.arr_id_of]; rotate_left; exact Eq.symm (src_link F (dom_all F Y)); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; exact on_iff.mpr ⟨Eq.trans (src_id Y) (Eq.symm (src_link F (dom_all F Y))), Eq.trans (tgt_id Y) (Eq.symm (src_link F (dom_all F Y)))⟩; (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => f.tgt.full ≤ x.full) (src_link F (dom_all F f.tgt))) (le_refl f.tgt.full))); (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y))) (Eq.symm (Eq.trans (Link.src_mul (link F f.src) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F Y)))))), Eq.trans (Eq.trans (tgt_mul f Y.id) (congrArg (fun x => f.tgt * x) (tgt_id Y))) (Eq.symm (Eq.trans (Link.src_mul (link F f.tgt) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F f.tgt))) (congrArg (fun x => f.tgt * x) (src_link F (dom_all F Y))))))⟩; exact Eq.symm (src_link F (dom_all F f.src)); exact Eq.mpr (congrArg (fun x => f.src.full ≤ x.full) (src_link F (dom_all F f.src))) (le_refl f.src.full); (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); exact on_iff.mpr ⟨Eq.symm (src_link F (dom_all F f.src)), Eq.symm (src_link F (dom_all F f.tgt))⟩; (expose_names; exact le_trans (comap_le_full f x) (Eq.mpr (congrArg (fun x => f.src.full ≤ x.full) (src_link F (dom_all F f.src))) (le_refl f.src.full))); (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); (expose_names; exact Eq.mpr (congrArg (fun x_2 => f.comap x * x_1 ≤ x_2.full) (Eq.trans (Link.src_mul (link F f.src) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full (comap_le_full f x) h_1)); (expose_names; exact le_trans inf_le_left (Eq.mpr (congrArg (fun x => f.src.full * x_1 ≤ x.full) (Eq.trans (Link.src_mul (link F f.src) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F f.src))) (congrArg (fun x => f.src * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full (le_refl f.src.full) h_1))); try with_reducible rfl))
    (focus (rewrite [comap_mul_cut _ (Link.cut_le_full ..), Link.src_arr]; rotate_left; (expose_names; exact le_trans (Link.cut_le_full (link F f.tgt) x) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (Link.arr (link F f.src) (link F f.tgt) f).tgt.full) (tgt_link F (dom_all F f.tgt))) (congrArg (fun x => (F.ob f.tgt).full ≤ x.full) (Eq.trans (Link.tgt_arr (link F f.src) (link F f.tgt) f) (tgt_link F (dom_all F f.tgt))))) (le_refl (F.ob f.tgt).full))); try with_reducible rfl))

theorem reflect_pureRects [D.PureRects] : C.PureRects where
  toFlatRects := F.reflect_flatRects
  exchange {X Y U V} _ _ := by
    (focus (rewrite [← (F.link X * F.link Y).cut_inj, Link.cut_inf, Link.cut_mul, Link.cut_mul,
      Link.cut_mul, Link.cut_full_of, Link.cut_full_of]; rotate_left; exact Eq.symm (src_link F (dom_all F X)); exact Eq.symm (src_link F (dom_all F Y)); (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full))); (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); exact Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full); (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full))); (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_link F (dom_all F X))) (le_refl X.full))); exact Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (src_link F (dom_all F Y))) (le_refl Y.full); (expose_names; exact le_trans inf_le_left (Eq.mpr (congrArg (fun x => U * Y.full ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full h (le_refl Y.full)))); (expose_names; exact Eq.mpr (congrArg (fun x => U * V ≤ x.full) (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))) (Cut.mul_le_full h h_1)); try with_reducible rfl))
    exact Cut.exchange (Link.cut_le_full ..) (Link.cut_le_full ..)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Strict.Lift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
namespace New
variable (W : Coh) [Std W]
section
local instance : Monoid (D W).Ob := monoid W

instance : (D W).Tensor := (splits W).liftTensor

instance : (J W).Sym := (splits W).liftSym
end

instance : (D W).RightExact := (J W).reflect_rightExact

instance : (D W).Rectangle := (J W).liftRectangle
variable {W}

theorem J_unit : (J W).unit = Label.unit := rfl
variable (X Y : (D W).Ob)

theorem J_split : (J W).split X Y = Label.split (lab X) (lab Y) := rfl

theorem lab_mul : lab (X * Y) = lab X * lab Y := rfl

theorem lab_one : lab (1 : (D W).Ob) = 1 := rfl

theorem obj_mul (x y : Label W) : obj (x * y) = obj x * obj y := rfl

theorem roof_mul (nb : ¬W.Bundle ((J W).ob (X * Y))) :
    roof (X * Y) = roof X * roof Y := by
  rw [J_ob,lab_mul] at nb
  obtain ⟨e,s⟩ := Label.roof_mul _ _ nb
  have : obj (lab (X * Y)).top = obj (lab X).top * obj (lab Y).top := by
    rw [lab_mul,e,obj_mul]
  apply Map.Faithful.inj (F := J W) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_roof (X * Y)) this) (Eq.symm (Eq.trans (src_mul (roof X) (roof Y)) (Eq.trans (congrArg (fun x => x * (roof Y).src) (src_roof X)) (congrArg (fun x => obj (lab X).top * x) (src_roof Y))))), Eq.trans (tgt_roof (X * Y)) (Eq.symm (Eq.trans (tgt_mul (roof X) (roof Y)) (Eq.trans (congrArg (fun x => x * (roof Y).tgt) (tgt_roof X)) (congrArg (fun x => X * x) (tgt_roof Y)))))⟩) (by exact Map.dom_all (J W) (roof (X * Y)).src) (by exact Map.dom_all (J W) (roof (X * Y)).tgt)
  apply ((J W).iso_split (X := X) (Y := Y) (by exact Map.dom_all (J W) X) (by exact Map.dom_all (J W) Y)).mono.cancel (by exact Eq.trans ((J W).tgt_arr (roof (X * Y))) (Eq.symm (Eq.trans (Map.src_split (J W) X Y) (congrArg (fun x => (J W).5 x) (Eq.symm (tgt_roof (X * Y))))))) (by exact Eq.trans ((J W).tgt_arr (roof X * roof Y)) (Eq.symm (Eq.trans (Map.src_split (J W) X Y) (congrArg (fun x => (J W).5 x) (Eq.symm (Eq.trans (tgt_mul (roof X) (roof Y)) (Eq.trans (congrArg (fun x => x * (roof Y).tgt) (tgt_roof X)) (congrArg (fun x => X * x) (tgt_roof Y)))))))))
  (focus (rewrite [← Map.split_nat_tgt,J_roof,J_roof,J_roof,J_split,J_split,src_roof,src_roof,
    lab_obj,lab_obj,lab_mul,s]; rotate_left; exact tgt_roof X; exact tgt_roof Y; exact Map.dom_all (J W) (roof X).src; exact Map.dom_all (J W) X; exact Map.dom_all (J W) (roof Y).src; exact Map.dom_all (J W) Y; try with_reducible rfl))

def bridge : (W.η.comp (J W)).Link where
  src := X
  tgt := (lab X).l.tgt
  dom := by exact (Map.comp_dom W.η (J W) X).mpr ⟨Map.dom_all (J W) X, Map.dom_all W.η ((J W).ob X)⟩
  iso := (lab X).l.iso
  iso_on := by exact on_iff.mpr ⟨Eq.trans (Map.Link.src_iso (lab X).l) (Eq.symm (Eq.trans (Map.comp_ob W.η (J W) X) (congrArg (fun x => W.η.5 x) (J_ob X)))), Map.Link.tgt_iso (lab X).l⟩
  isIso := by exact (lab X).l.isIso

theorem bridge_src : (bridge X).src = X := rfl

theorem bridge_tgt : (bridge X).tgt = (lab X).l.tgt := rfl

theorem bridge_iso : (bridge X).iso = (lab X).l.iso := rfl

theorem bridge_arr (f : (D W).Arr) :
    (bridge f.src).arr (bridge f.tgt) f = generic f := rfl

theorem bridge_one : bridge (1 : (D W).Ob) = 1 := by
  apply Map.Link.ext (by exact Eq.trans (bridge_src 1) (Eq.symm (Map.Link.src_one (Sheet.Map.comp W.η (J W)))))
  rw [bridge_iso,lab_one,Map.Link.iso_one,Map.comp_unit,J_unit,← Map.Link.iso_one]
  exact Label.cmp_unit.iso_sq.symm

theorem bridge_mul : bridge (X * Y) = bridge X * bridge Y := by
  apply Map.Link.ext (by exact Eq.trans (bridge_src (X * Y)) (Eq.symm (Eq.trans (Map.Link.src_mul (bridge X) (bridge Y)) (Eq.trans (congrArg (fun x => x * (bridge Y).src) (bridge_src X)) (congrArg (fun x => X * x) (bridge_src Y))))))
  rw [bridge_iso,lab_mul,Map.Link.iso_mul,bridge_iso,bridge_iso,bridge_src,bridge_src,
    Map.comp_split,J_ob,J_ob,J_split,← comp_assoc,← Map.Link.iso_mul]
  exact (Label.cmp_split ..).iso_sq.symm
end New
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Proof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

local instance (W : Coh) : Std W where
  sub t m b := b.of_mono t m
  faithful p b := b.ext ⟨rfl,rfl⟩ (by exact on_iff.mpr ⟨Eq.symm (par_iff.mp p).left, Eq.symm (par_iff.mp p).right⟩)
  plus _ _ := W.bundle_plus
  of_zero := W.bundle_of_full
  of_mul h := h.of_mul
namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] [D.RightExact] [D.Rectangle]

theorem present (R : Draft W D) (h : R.bridge.Monoidal) :
    Nonempty (Replacement W) := by
  choose l t g using R.exists_inverseLink
  let s : W.C.idMap.LiftData R.J := ⟨l, fun _ => t _⟩
  suffices z : R.GoodCounit s.compare from z.replacement h
  refine ⟨s.isIso_compare, s.monoidal_compare, fun A => ?_⟩
  (focus (rewrite [s.compare_app]; rotate_left; exact (Map.inclusion_dom (fun x => True) A).mpr True.intro; try with_reducible rfl))
  exact g A
end Draft
namespace New
variable (W : Coh)

def adjust : (W.η.comp (J W)).Section where
  l := bridge
  src _ := bridge_src _

theorem ob (X : (D W).Ob) : (adjust W).replace.ob X = (lab X).l.tgt := rfl

theorem arr (f : (D W).Arr) : (adjust W).replace.arr f = generic f := by
  (focus (rewrite [(adjust W).replace_arr (by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩ : (Sheet.Arr.On f f.src f.tgt))]; rotate_left; exact (Map.comp_dom W.η (J W) f.src).mpr ⟨Map.dom_all (J W) f.src, Map.dom_all W.η ((J W).ob f.src)⟩; exact (Map.comp_dom W.η (J W) f.tgt).mpr ⟨Map.dom_all (J W) f.tgt, Map.dom_all W.η ((J W).ob f.tgt)⟩; try with_reducible rfl))
  exact bridge_arr f

theorem eta_add : (adjust W).replace.StrictAdd where
  zero := (ob W _).trans generic_zero
  fst _ _ _ _ := by rw [arr, generic_fst, ob, ob]
  snd _ _ _ _ := by rw [arr, generic_snd, ob, ob]

def draft : Draft W (D W) where
  J := J W
  eta := (adjust W).replace
  eta_add := eta_add W
  eta_mul := (adjust W).strictMul bridge_one (fun _ _ _ _ => bridge_mul ..)
  bridge := (adjust W).compare
  bridge_iso := (adjust W).isIso_compare
  roof := roof
  roof_tgt := tgt_roof
  roof_src := roof_src
  roof_epi := roof_epi
  roof_id := roof_id _
  rename e b hi s := by
    rw [ob] at s
    simp only [arr]
    exact rename e b hi s
  compare i e := by
    rw [arr, ob] at e
    exact compare i e
  roof_mul := roof_mul _ _
  roof_plus := roof_add

theorem present : Nonempty (Replacement W) :=
  (draft W).present (adjust W).monoidal_compare
end New
namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V)

def sec : P.c.Section where
  l := P.link
  src _ := P.src_link _

theorem strict : P.sec.IsStrict where
  zero := P.link_zero
  one := P.link_one
  plus _ _ _ _ := P.link_plus ..
  mul _ _ _ _ := P.link_mul ..
  tag _ _ _ := P.link_tag ..
  sub _ _ _ _ := P.link_sub _
  quot _ _ _ _ := P.link_quot _

theorem ob (A) : P.sec.replace.ob A = (P.link A).tgt := rfl

theorem arr {A B} {f : W.C.Arr} (t : (Sheet.Arr.On f A B)) :
    P.sec.replace.arr f = (P.link A).arr (P.link B) f :=
  P.sec.replace_arr t (by exact Map.dom_all P.c A) (by exact Map.dom_all P.c B)

def adjusted : W.Map V where
  c := P.sec.replace
  g := P.g
  cs' := P.sec.strict P.strict
  rk := P.can.rk
  eta_ob A := by rw [ob, (P.aligned_link A).tgt, src_link]
  eta_arr f := by
    rw [P.arr (by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩ : (Sheet.Arr.On f f.src f.tgt))]
    exact (P.aligned_link _).arr (P.aligned_link _) (by exact on_iff.mpr ⟨Eq.symm (src_link P f.src), Eq.symm (src_link P f.tgt)⟩)
  d A := by
    rw [ob, ← V.d_iso (P.link A).iso_on (P.link A).isIso, P.can.d, src_link]
  bundle b := by rw [ob, ← P.link_bundle, src_link]; exact b
  roof A := by
    rw [P.arr (show (Sheet.Arr.On (W.roof A) ((W.roof A).src) A) from ⟨rfl, Strict.roof_tgt _⟩), ob]
    exact P.roof_link _

theorem adjust :
    ∃ (F : W.Map V) (τ : P.c.Trans F.c), F.Over P.g ∧ τ.IsIso ∧ τ.Monoidal ∧
      ∀ A, V.η.arr (τ.app A) = P.i A := by
  refine ⟨P.adjusted, P.sec.compare, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    P.sec.isIso_compare, P.sec.monoidal_compare, fun A => ?_⟩
  change V.η.arr (P.sec.compare.app A) = _
  (focus (rewrite [P.sec.compare_app]; rotate_left; exact Map.dom_all P.c A; try with_reducible rfl))
  change V.η.arr (P.link A).iso = _
  rw [(P.aligned_link A).eqn, src_link]
end Adjustment

theorem strictifier : Strictifier where
  present := New.present
  adjust h := Adjustment.adjust ⟨_,_,_,h⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end

-- C06.Label.Defs.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

export Conjectures.Bsd.RadcomMegaC07C08 (rr)

class RankedRing (R : Type*) [Ring R] [MetricSpace R] : Prop where
  rr_sub_eq_dist (x y : R) : rr (x - y) = dist x y
  rr_mul_le_left (x y : R) : rr (x * y) ≤ rr x
  rr_mul_le_right (x y : R) : rr (x * y) ≤ rr y
  rr_add_of_orthogonal {x y : R} : IsIdempotentElem x → IsIdempotentElem y →
    x * y = 0 → y * x = 0 → rr (x + y) = rr x + rr y
export PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.RankedRing (rr_sub_eq_dist rr_mul_le_left rr_mul_le_right rr_add_of_orthogonal)

abbrev Label (R α : Type*) [Ring R] [MetricSpace R] [MeasurableSpace α] := Conjectures.Bsd.RadcomMegaC07C08.Label R α
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
section

@[simp] lemma rr_zero : rr (0 : R) = 0 := dist_self _

lemma rr_nonneg (x : R) : 0 ≤ rr x := dist_nonneg

@[simp] lemma rr_eq_zero {x : R} : rr x = 0 ↔ x = 0 := dist_eq_zero
end
namespace Label
@[simp] alias event_univP := Conjectures.Bsd.RadcomMegaC07C08.Label.event_univ
variable (L : Label R α) {s t : Set α}

instance : IsFiniteMeasure L.law where
  measure_univ_lt_top := by rw [L.law_apply .univ]; exact ENNReal.ofReal_lt_top

def prob : Measure α := (L.law univ)⁻¹ • L.law

@[simp] lemma law_univ : L.law univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply .univ, L.event_univ]

lemma law_real (hs : MeasurableSet s) : L.law.real s = rr (L.event s) := by
  rw [Measure.real, L.law_apply hs, ENNReal.toReal_ofReal (rr_nonneg _)]

@[simp] lemma law_real_univ : L.law.real univ = rr (1 : R) := by
  rw [L.law_real .univ, L.event_univ]

lemma ext {L M : Label R α}
    (h : ∀ s, MeasurableSet s → L.event s = M.event s) : L = M := by
  have h₁ : L.event = M.event := by
    ext s
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [L.event_nonmeas hs, M.event_nonmeas hs]
  have h₂ : L.law = M.law := by
    ext s hs
    rw [L.law_apply hs, M.law_apply hs, h₁]
  cases L; cases M; cases h₁; cases h₂; rfl

instance [Subsingleton R] : Subsingleton (Label R α) :=
  ⟨fun _ _ ↦ ext fun _ _ ↦ Subsingleton.elim _ _⟩

@[simp] lemma event_empty : L.event ∅ = 0 := by
  simpa using L.event_compl .univ

@[simp] lemma event_mul_self (s) : L.event s * L.event s = L.event s := by
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs, inter_self]
  · rw [L.event_nonmeas hs, mul_zero]

lemma event_idem (s) : IsIdempotentElem (L.event s) := L.event_mul_self s

lemma event_commute (s t) : Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, inter_comm]
    · rw [L.event_nonmeas ht]; exact .zero_right _
  · rw [L.event_nonmeas hs]; exact .zero_left _

def Commutes (M : Label R β) : Prop :=
  ∀ s t, Commute (L.event s) (M.event t)

@[simp] lemma Commutes.refl : L.Commutes L := L.event_commute

lemma Commutes.symm {L : Label R α} {M : Label R β}
    (h : L.Commutes M) : M.Commutes L := fun _ _ ↦ (h _ _).symm

lemma mkCommutes {L : Label R α} {M : Label R β}
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → Commute (L.event s) (M.event t)) :
    L.Commutes M := by
  intro s t
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · exact h s t hs ht
    · rw [M.event_nonmeas ht]; exact .zero_right _
  · rw [L.event_nonmeas hs]; exact .zero_left _

def ofEvent (e : Set α → R) (μ : Measure α) (h1 : e univ = 1)
    (hc : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t)
    (hm : ∀ {s}, MeasurableSet s → μ s = ENNReal.ofReal (rr (e s))) : Label R α where
  event s := if MeasurableSet s then e s else 0
  law := μ
  event_univ := by rw [ite_eq_left .univ, h1]
  event_compl hs := by rw [ite_eq_left hs.compl, ite_eq_left hs, hc hs]
  event_inter hs ht := by rw [ite_eq_left (hs.inter ht), ite_eq_left hs, ite_eq_left ht, hi hs ht]
  event_nonmeas hs := ite_eq_right hs
  law_apply hs := by rw [ite_eq_left hs]; exact hm hs

lemma event_ofEvent {e : Set α → R} {μ : Measure α} (hs : MeasurableSet s)
    {h1 hc hi hm} : (ofEvent e μ h1 hc hi hm).event s = e s := ite_eq_left hs

def mapMeasurable (f : α → β) (hf : Measurable f) : Label R β :=
  ofEvent (fun s ↦ L.event (f ⁻¹' s)) (L.law.map f) L.event_univ
    (fun hs ↦ L.event_compl (hf hs)) (fun hs ht ↦ L.event_inter (hf hs) (hf ht))
    (fun hs ↦ (Measure.map_apply hf hs).trans (L.law_apply (hf hs)))

def map (f : α → β) : Label R β :=
  if h : Measurable f then L.mapMeasurable f h else by
    have ne : Nonempty α := by
      by_contra! hn
      exact h (.of_discrete)
    exact L.mapMeasurable (fun _ ↦ f ne.some) measurable_const

lemma event_map {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  rw [map, dite_eq_left hf, mapMeasurable] <;> simp only [ofEvent, hs, ↓reduceIte]

lemma law_map {f : α → β} (hf : Measurable f) :
    (L.map f).law = L.law.map f := by
  rw [map, dite_eq_left hf]
  rfl

@[simp] lemma map_id : L.map id = L := ext fun _ hs ↦ L.event_map measurable_id hs

lemma map_map {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  ext fun _ hs ↦ by rw [event_map _ hg hs, L.event_map hf (hg hs),
    L.event_map (hg.comp hf) hs, preimage_comp]

lemma event_map_mem (f : α → β) (s : Set β) : (L.map f).event s ∈ range L.event := by
  by_cases hs : MeasurableSet s
  · rw [map]
    split <;> rw [mapMeasurable] <;> simp only [ofEvent, hs, ↓reduceIte] <;> exact mem_range_self _
  · exact ⟨∅, by rw [event_empty, Conjectures.Bsd.RadcomMegaC07C08.Label.event_nonmeas _ hs]⟩

lemma Commutes.map_left {L : Label R α} {M : Label R β}
    (h : L.Commutes M) (f : α → γ) : (L.map f).Commutes M := by
  intro s t
  obtain ⟨_, he⟩ := L.event_map_mem f s
  rw [← he]
  exact h _ _

lemma Commutes.map_right {L : Label R α} {M : Label R β}
    (h : L.Commutes M) (f : β → γ) : L.Commutes (M.map f) :=
  (h.symm.map_left f).symm

lemma commutes_map (f : α → β) (g : α → γ) : (L.map f).Commutes (L.map g) :=
  ((Commutes.refl L).map_left f).map_right g

def fst (J : Label R (α × β)) : Label R α := J.map Prod.fst

def snd (J : Label R (α × β)) : Label R β := J.map Prod.snd
section Prod
variable (J : Label R (α × β))

lemma commutes_fst_snd : J.fst.Commutes J.snd := J.commutes_map _ _

lemma event_fst {s : Set α} (hs : MeasurableSet s) :
    J.fst.event s = J.event (Prod.fst ⁻¹' s) := J.event_map measurable_fst hs

lemma event_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.event s = J.event (Prod.snd ⁻¹' s) := J.event_map measurable_snd hs

lemma event_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.event (s ×ˢ t) = J.fst.event s * J.snd.event t := by
  rw [J.event_fst hs, J.event_snd ht]
  exact J.event_inter (measurable_fst hs) (measurable_snd ht)

@[simp] lemma law_fst : J.fst.law = J.law.map Prod.fst := J.law_map measurable_fst

@[simp] lemma law_snd : J.snd.law = J.law.map Prod.snd := J.law_map measurable_snd
end Prod

variable (R) in
def const (x : α) : Label R α :=
  ofEvent (fun s ↦ if x ∈ s then 1 else 0)
    (ENNReal.ofReal (rr (1 : R)) • Measure.dirac x) (by simp)
    (fun {s} _ ↦ by by_cases x ∈ s <;> simp [*])
    (fun {s t} _ _ ↦ by by_cases x ∈ s <;> by_cases x ∈ t <;> simp [*])
    (fun {s} hs ↦ by
      rw [Measure.smul_apply, Measure.dirac_apply' _ hs]; by_cases x ∈ s <;> simp [*])

lemma event_const (x : α) (hs : MeasurableSet s) :
    (const R x).event s = if x ∈ s then 1 else 0 := by rw [const, event_ofEvent hs]

lemma law_const (x : α) :
    (const R x).law = ENNReal.ofReal (rr (1 : R)) • Measure.dirac x := rfl

instance [Nonempty α] : Nonempty (Label R α) :=
  ⟨const R (Classical.arbitrary _)⟩

instance [Subsingleton R] : Nonempty (Label R α) :=
  ⟨{ event := fun _ ↦ 0
     law := 0
     event_univ := Subsingleton.elim _ _
     event_compl := fun _ ↦ Subsingleton.elim _ _
     event_inter := fun _ _ ↦ Subsingleton.elim _ _
     event_nonmeas := fun _ ↦ rfl
     law_apply := fun _ ↦ by simp }⟩

lemma nonempty_of_nontrivial (h : Nontrivial R) (L : Label R α) : Nonempty α := by
  by_contra! hn
  apply (zero_ne_one' R)
  rw [← L.event_univ, univ_eq_empty_iff.mpr hn, event_empty]

def pick (p : Label R α → Prop) (ne : Nontrivial R → Nonempty α) : Label R α :=
  if h : ∃ x, p x then h.choose else Classical.choice (by
    rcases subsingleton_or_nontrivial R with h'|h'
    · infer_instance
    · have := ne h'; infer_instance)

lemma pick_spec {p : Label R α → Prop} {ne} (h : ∃ x, p x) : p (pick p ne) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

def post (f : R →+* S) : Label S α :=
  pick (fun J ↦ ∀ s, J.event s = f (L.event s))
    (fun _ ↦ L.nonempty_of_nontrivial f.domain_nontrivial)

def pair (M : Label R β) : Label R (α × β) :=
  pick (fun J ↦ J.fst = L ∧ J.snd = M)
    (fun h ↦ (L.nonempty_of_nontrivial h).elim fun x ↦
      (M.nonempty_of_nontrivial h).elim fun y ↦ ⟨(x, y)⟩)
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

def coord (J : Label R (∀ i, X i)) (i : ι) : Label R (X i) := J.map (fun x ↦ x i)

def pi (M : ∀ i, Label R (X i)) : Label R (∀ i, X i) :=
  pick (fun J ↦ ∀ i, J.coord i = M i)
    (fun h ↦ ⟨fun i ↦ ((M i).nonempty_of_nontrivial h).some⟩)
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.ArrMetric.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Filter Conjectures.Bsd.SeedC03.Sheet.Ob.Hom
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Topology
variable {C : Sheet} [C.Length] {X Y : C.Ob}
namespace Arr
variable {f g : C.Arr}
open scoped Classical

private lemma dist_def (f g : C.Arr) :
    dist f g = dist f.graph g.graph / 2 + if f.Par g then 0 else 1 := rfl

lemma par_of_dist_lt (h : dist f g < 1) : f.Par g := by
  by_contra hn
  rw [dist_def, ite_eq_right hn] at h
  exact h.not_ge (le_add_of_nonneg_left (by positivity))

lemma dist_eq_graph (h : f.Par g) : dist f g = dist f.graph g.graph / 2 := by
  rw [dist_def, ite_eq_left h, add_zero]

lemma lipschitz_graph : LipschitzWith 2 (graph : C.Arr → _) :=
  .of_dist_le_mul fun x y ↦ by
    rw [dist_def, NNReal.coe_ofNat]
    split <;> linarith

lemma continuous_graph : Continuous (graph : C.Arr → _) :=
  lipschitz_graph.continuous

lemma eventually_par (f : C.Arr) : ∀ᶠ g in 𝓝 f, g.Par f :=
  (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun _ h ↦ par_of_dist_lt h⟩)

lemma On.eventually (h : (Sheet.Arr.On f X Y)) : ∀ᶠ g in 𝓝 f, (Sheet.Arr.On g X Y) :=
  (eventually_par f).mono fun _ e ↦ ⟨e.src.trans h.src, e.tgt.trans h.tgt⟩

lemma isOpen_on (X Y : C.Ob) : IsOpen {f | (Sheet.Arr.On f X Y)} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ On.eventually h

lemma isClosed_on (X Y : C.Ob) : IsClosed {f | (Sheet.Arr.On f X Y)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  change ∀ᶠ g in 𝓝 f, ¬ (Sheet.Arr.On g X Y)
  filter_upwards [eventually_par f] with g hg e
  exact hf ⟨hg.symm.src.trans e.src, hg.symm.tgt.trans e.tgt⟩
end Arr
namespace Ob.Hom

lemma dist_eq_arr (f g : X.Hom Y) : dist f g = dist f.arr g.arr := rfl

lemma isometry_arr : Isometry (arr : X.Hom Y → _) := fun _ _ ↦ rfl

lemma continuous_arr : Continuous (arr : X.Hom Y → _) :=
  isometry_arr.continuous

omit [C.Length] in
lemma range_arr : range (arr : X.Hom Y → _) = {f | (Sheet.Arr.On f X Y)} := by
  ext
  exact ⟨by rintro ⟨f, rfl⟩; exact f.on, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

lemma isClosedEmbedding_arr : IsClosedEmbedding (arr : X.Hom Y → _) where
  toIsInducing := ⟨rfl⟩
  injective := arr_injective
  isClosed_range := by rw [range_arr]; exact Arr.isClosed_on ..
end Ob.Hom
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C06.Label.SheetDefs.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (L : Label X.End α)

def proj (s : Set α) : C.Arr := (L.event s).arr

def cut (s : Set α) : C.Cut := (L.proj s).im

structure Stable (U : C.Cut) : Prop where
  le_full : U ≤ X.full
  map_le (s) : (L.proj s).map U ≤ U

abbrev Intertwines (M : Label Y.End α) (f : C.Arr) := Conjectures.Bsd.RadcomMegaC07C08.Label.Intertwines L M f
abbrev Same (M : Label Y.End α) := Conjectures.Bsd.RadcomMegaC07C08.Label.Same L M
section Ops
variable [Nonempty α]

def rehost (Y : C.Ob) : Label Y.End α :=
  pick (fun J ↦ L.Same J) (fun _ ↦ inferInstance)

def pull (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ J.Intertwines L f) (fun _ ↦ inferInstance)

def push (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ L.Intertwines J f) (fun _ ↦ inferInstance)

def sub [C.Reg] (U : C.Cut) : Label (X.sub U).End α :=
  L.pull _ (X.incl U)

def quot [C.Coker] (U : C.Cut) : Label (X.quot U).End α :=
  L.push _ (X.proj U)

def cell [C.Ab] (lo hi : C.Cut) : Label (X.cell lo hi).End α :=
  (L.sub hi).quot ((X.incl hi).comap lo)

def tensorRight [C.Tensor] (Y : C.Ob) : Label (X * Y).End α :=
  pick (fun J ↦ ∀ s, J.proj s = L.proj s * Y.id) (fun _ ↦ inferInstance)

def tensorLeft [C.Tensor] (Y : C.Ob) : Label (Y * X).End α :=
  pick (fun J ↦ ∀ s, J.proj s = Y.id * L.proj s) (fun _ ↦ inferInstance)

def tensor [C.Tensor] [Nonempty β] (M : Label Y.End β) : Label (X * Y).End (α × β) :=
  (L.tensorRight Y).pair (M.tensorLeft X)
end Ops

@[simp] lemma arr_event (s) : (L.event s).arr = L.proj s := rfl

lemma on_proj (s) : (Sheet.Arr.On (L.proj s) X X) := (L.event s).on

@[simp] lemma src_proj (s) : (L.proj s).src = X := (L.on_proj s).src

@[simp] lemma tgt_proj (s) : (L.proj s).tgt = X := (L.on_proj s).tgt

@[simp] lemma im_proj (s) : (L.proj s).im = L.cut s := rfl

lemma ext_proj {L M : Label X.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L = M :=
  ext fun s hs ↦ Ob.Hom.ext (h s hs)

lemma ext_proj' {L M : Label X.End α}
    (h : ∀ s, L.proj s = M.proj s) : L = M :=
  ext_proj fun s _ ↦ h s
namespace Same

lemma refl : L.Same L := ⟨rfl, fun _ ↦ rfl⟩
variable {L} {M : Label Y.End α} {N : Label Z.End α}

lemma symm (h : L.Same M) : M.Same L :=
  ⟨h.obj.symm, fun _ ↦ (h.proj_eq _).symm⟩

lemma trans (h : L.Same M) (h' : M.Same N) : L.Same N :=
  ⟨h.obj.trans h'.obj, fun _ ↦ (h.proj_eq _).trans (h'.proj_eq _)⟩

instance : Trans (Same (X := X) (Y := Y) (α := α)) (Same (Y := Z)) Same := ⟨trans⟩

lemma eq {M : Label X.End α} (h : L.Same M) : L = M := ext_proj' h.proj_eq

lemma of_eq {M : Label X.End α} (h : L = M) : L.Same M := h ▸ refl _

@[simp] lemma iff_eq {M : Label X.End α} : L.Same M ↔ L = M :=
  ⟨eq, of_eq⟩

lemma mk' (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L.Same M := by
  have : X = Y := by simpa using congrArg Arr.src (h _ .univ)
  subst Y
  exact of_eq (ext_proj h)

lemma cut_eq (h : L.Same M) (s) : L.cut s = M.cut s :=
  congrArg Arr.im (h.proj_eq _)

lemma law_eq (h : L.Same M) : L.law = M.law := by
  cases h.obj
  rw [h.eq]

lemma recRefl
    {motive : (Y : C.Ob) → (M : Label Y.End α) → L.Same M → Prop}
    (refl : motive X L (.refl _)) (h : L.Same M) : motive Y M h := by
  cases h.obj
  cases h.eq
  exact refl
end Same
variable [Nonempty α]

lemma rehost_same (h : X = Y) : (L.rehost Y).Same L := by
  subst Y
  apply Same.symm
  exact pick_spec ⟨L, .refl _⟩

lemma proj_rehost (h : X = Y) (s) : (L.rehost Y).proj s = L.proj s :=
  (L.rehost_same h).proj_eq s

@[simp] lemma rehost_self : L.rehost X = L := (L.rehost_same rfl).eq
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Split.Defs.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open TopologicalSpace
namespace Label

def IsProd {R G : Type*} [Ring R] [MetricSpace R] [Mul G] [MeasurableSpace G]
    (L M N : Label R G) : Prop :=
  ∃ J : Label R (G × G), J.fst = L ∧ J.snd = M ∧ J.map (fun x => x.1 * x.2) = N

def inv {R G : Type*} [Ring R] [MetricSpace R] [Inv G] [MeasurableSpace G]
    (L : Label R G) : Label R G := L.map (fun x => x⁻¹)
section
variable {R G : Type*} [Ring R] [MetricSpace R] [MeasurableSpace G]
variable {L M N : Label R G}

theorem IsProd.commutes [Mul G] (h : IsProd L M N) : L.Commutes M := by
  obtain ⟨J, rfl, rfl, _⟩ := h
  exact J.commutes_fst_snd

theorem IsProd.commutes_left [Mul G] (h : IsProd L M N) : L.Commutes N := by
  obtain ⟨J, rfl, -, rfl⟩ := h
  exact J.commutes_map _ _

theorem IsProd.commutes_right [Mul G] (h : IsProd L M N) : M.Commutes N := by
  obtain ⟨J, -, rfl, rfl⟩ := h
  exact J.commutes_map _ _

theorem isProd_map [Mul G] [MeasurableMul₂ G] {α : Type*} [MeasurableSpace α]
    (J : Label R α) {f g k : α → G} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x * g x = k x) :
    IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   J.map_map measurable_fst (hf.prodMk hg),
   J.map_map measurable_snd (hf.prodMk hg),
   (J.map_map measurable_mul (hf.prodMk hg)).trans (congrArg J.map (funext h))⟩

theorem IsProd.map [Mul G] [MeasurableMul₂ G] {H : Type*} [MeasurableSpace H]
    [Mul H] [MeasurableMul₂ H] (h : IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ x y, f x * g y = k (x * y)) :
    IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [fst, snd, map_map _ hf measurable_fst, map_map _ hg measurable_snd,
    map_map _ hk measurable_mul]
  exact J.isProd_map (hf.comp measurable_fst) (hg.comp measurable_snd) (fun _ => he _ _)

theorem event_inv [Inv G] [MeasurableInv G] (L : Label R G) {s : Set G} (hs : MeasurableSet s) :
    L.inv.event s = L.event ((·⁻¹) ⁻¹' s) :=
  L.event_map measurable_inv hs

@[simp]
theorem inv_inv_label [InvolutiveInv G] [MeasurableInv G] (L : Label R G) : L.inv.inv = L := by
  unfold inv
  rw [map_map _ measurable_inv measurable_inv, Function.Involutive.comp_self inv_involutive, map_id]
variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

theorem IsProd.inv_left (h : IsProd L M N) : IsProd L.inv N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [inv, fst, map_map _ measurable_inv measurable_fst]
  exact J.isProd_map (measurable_inv.comp measurable_fst) measurable_mul
    (fun x => inv_mul_cancel_left _ _)

theorem IsProd.inv_right (h : IsProd L M N) : IsProd N M.inv L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  rw [inv, snd, map_map _ measurable_inv measurable_snd]
  exact J.isProd_map measurable_mul (measurable_inv.comp measurable_snd)
    (fun x => mul_inv_cancel_right _ _)

theorem IsProd.inv_all (h : IsProd L M N) : IsProd M.inv L.inv N.inv :=
  h.inv_left.inv_right.inv_left

theorem isProd_inv_left_iff : IsProd L.inv M N ↔ IsProd L N M :=
  ⟨fun h => by simpa only [inv_inv_label] using h.inv_left, IsProd.inv_left⟩

theorem isProd_inv_right_iff : IsProd L M.inv N ↔ IsProd N M L :=
  ⟨fun h => by simpa only [inv_inv_label] using h.inv_right, IsProd.inv_right⟩
end
variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob}
variable {G : Type*} [MeasurableSpace G]

def insertFactor [Nonempty G] (N : Label (X * Z).End G) (Y : C.Ob) :
    Label (X * Y * Z).End G :=
  (N.tensorRight Y).push _ (X.id * Z.swap Y)
variable [Group G]

def Triangle (L : Label (X * Y).End G) (M : Label (Y * Z).End G)
    (N : Label (X * Z).End G) : Prop :=
  IsProd (L.tensorRight Z) ((M.tensorLeft X).rehost _) (N.insertFactor Y)

def IsCocycle (L : Label (X * X).End G) : Prop :=
  L.Triangle L L

def Splits (L : Label (X * X).End G) (U : Label X.End G) : Prop :=
  IsProd (U.tensorRight X) L (U.tensorLeft X)

theorem splits_iff [MeasurableMul₂ G] [MeasurableInv G]
    (L : Label (X * X).End G) (U : Label X.End G) :
    L.Splits U ↔ IsProd (U.tensorRight X).inv (U.tensorLeft X) L :=
  isProd_inv_left_iff.symm
end Label

class Splitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] {X : C.Ob}
    (h : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U : Label X.End G, L.Splits U
  descent {X A : C.Ob} {u : C.Cut} (hu : u ≤ (X * A).full) :
    ∃ v : C.Cut, v ≤ X.full ∧
      dist u (v * A.full) * A.rk ≤
        dist (u * A.full) ((X.id * A.swap A).map (u * A.full))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Slope.Narrow.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Ab]

class Wide (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P ((Sheet.HasPlus.plus X Y))
  kernel (f : C.Arr) : P f.src → P f.tgt → P (f.src.sub f.ker)
  cokernel (f : C.Arr) : P f.src → P f.tgt → P (f.tgt.quot f.im)

abbrev Cut.Narrow (P : C.Ob → Prop) (U : C.Cut) := Conjectures.Bsd.RadcomMegaC07C08.CutNarrow P U
variable {P : C.Ob → Prop} [Wide P]
  {X Y : C.Ob} {U V : C.Cut}

private theorem incl_tgt (X : C.Ob) (U) : (X.incl U).tgt = X := Reg.incl_tgt ..

private theorem proj_src (X : C.Ob) (U) : (X.proj U).src = X := Coker.proj_src ..

private theorem incl_im (X : C.Ob) (U) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..

private theorem proj_ker (X : C.Ob) (U) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

private theorem incl_restrict (X : C.Ob) (U) : X.incl (U ⊓ X.full) = X.incl U := by
  unfold Ob.incl
  congr 1
  exact inf_of_le_left inf_le_right

private theorem proj_restrict (X : C.Ob) (U) : X.proj (U ⊓ X.full) = X.proj U := by
  unfold Ob.proj
  congr 1
  exact inf_of_le_left inf_le_right

theorem Wide.sub_iff_quot (p : P X) : P (X.sub U) ↔ P (X.quot U) := by
  constructor <;> intro h
  · have := Wide.cokernel (X.incl U) h (by rwa [incl_tgt])
    rwa [incl_tgt, incl_im, quot, proj_restrict] at this
  · have := Wide.kernel (X.proj U) (by rwa [proj_src]) h
    rwa [proj_src, proj_ker, Ob.sub, incl_restrict] at this
namespace Cut

theorem Narrow.quot (h : U.Narrow P) (p : P X) : P (X.quot U) :=
  (Wide.sub_iff_quot p).mp (h.sub p)

private theorem sub_bot (p : P X) : P (X.sub ⊥) := by
  simpa using Wide.kernel X.id p p

theorem narrow_bot : (⊥ : C.Cut).Narrow P where
  out _ _ := bot_inf_eq _
  sub := sub_bot

private theorem sub_restrict (X : C.Ob) (U) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_restrict X U)

theorem narrow_iff (p : P X) (hu : U ≤ X.full) : U.Narrow P ↔ P (X.sub U) := by
  refine ⟨fun h => h.sub p, fun h => ⟨?_, ?_⟩⟩
  · exact fun Y hn => inf_full_ne hu (by rintro rfl; contradiction)
  · intro Y q
    by_cases e : X = Y
    · subst Y; exact h
    · rw [← sub_restrict, inf_full_ne hu e]
      exact sub_bot q

theorem narrow_full (p : P X) : X.full.Narrow P :=
  (narrow_iff p le_rfl).mpr (by simpa using Wide.kernel (X.zero X) p p)

theorem narrow_im (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.im.Narrow P := by
  rw [narrow_iff pt f.im_le_full, Wide.sub_iff_quot pt]
  exact Wide.cokernel _ ps pt

theorem narrow_ker (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.ker.Narrow P :=
  (narrow_iff ps f.ker_le_full).mpr (Wide.kernel _ ps pt)
namespace Narrow

theorem map (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.map U).Narrow P := by
  have := narrow_im ((Sheet.Arr.comp f (f.src.incl U))) (h.sub ps) pt
  rwa [im_comp, incl_im, map_inf_src] at this

theorem comap (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.comap U).Narrow P := by
  have := narrow_ker ((Sheet.Arr.comp (f.tgt.proj U) f)) ps (h.quot pt)
  rwa [ker_comp (proj_src _ _).symm, proj_ker, comap_inf_tgt] at this

theorem inf (h : U.Narrow P) (k : V.Narrow P) : (U ⊓ V).Narrow P where
  out X hn := by rw [inf_right_comm, h.out _ hn, bot_inf_eq]
  sub {X} p := by
    have ps : P (X.incl U).src := h.sub p
    have pt : P (X.incl U).tgt := by rwa [incl_tgt]
    have := ((k.comap _ ps pt).map _ ps pt).sub p
    rwa [map_comap, incl_im, inf_right_comm, sub_restrict] at this

theorem sup (h : U.Narrow P) (k : V.Narrow P) : (U ⊔ V).Narrow P where
  out X hn := by rw [sup_inf_full_distrib, h.out _ hn, k.out _ hn, sup_idem]
  sub {X} p := by
    have ps : P (X.proj U).src := by rwa [proj_src]
    have pt : P (X.proj U).tgt := h.quot p
    have := ((k.map _ ps pt).comap _ ps pt).sub p
    rwa [comap_map, proj_src, proj_ker, ← sup_inf_full_distrib, sub_restrict] at this

omit [Wide P] in
theorem finite (h : U.Narrow P) :
    ∃ s : Finset (Subtype P), ∀ x ∈ U, ∑ X ∈ s, C.pr X.val x = x := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.subtype P, fun x hx => ?_⟩
  rw [Finset.sum_subtype_eq_sum_filter (fun X => C.pr X x), Finset.sum_filter_of_ne, hs x hx]
  intro X _ ne
  by_contra hn
  exact ne <| mem_bot.mp <| (h.out X hn).le (mem_inf.mpr ⟨X.id_mem_of_mem hx, X.id_mem x⟩)
end Narrow
end Cut

def narrow (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : Sheet where
  Ob := Subtype P
  El := C.El
  adm U := ∃ h : C.adm U, Cut.Narrow P ⟨U, h⟩
  fiber X := C.fiber X.val
  pr X := C.pr X.val
  arrows X Y := C.arrows X.val Y.val
  zero := ⟨0, Wide.zero⟩
  plus X Y := ⟨(Sheet.HasPlus.plus X.val Y.val), Wide.plus X.property Y.property⟩
  fst X Y := C.fst X.val Y.val
  snd X Y := C.snd X.val Y.val
  inl X Y := C.inl X.val Y.val
  inr X Y := C.inr X.val Y.val
  adm_bot := ⟨C.adm_bot, narrow_bot⟩
  adm_inf := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.inf k
    exact ⟨C.adm_inf a b, hh⟩
  adm_sup := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.sup k
    exact ⟨C.adm_sup a b, hh⟩
  adm_fiber X := ⟨C.adm_fiber _, narrow_full X.property⟩
  pr_mem X := C.pr_mem _
  pr_self X := C.pr_self _
  pr_ne h := C.pr_ne (fun e => h <| Subtype.ext e)
  adm_closed hu X := C.adm_closed hu.choose _
  adm_finite hu := hu.choose_spec.finite
  src_rule := C.src_rule
  tgt_rule := C.tgt_rule
  adm_map := by
    rintro X Y f U hf ⟨a, h⟩
    have hh := h.map ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_map hf a, hh⟩
  adm_comap := by
    rintro X Y f V hf ⟨a, h⟩
    have hh := h.comap ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_comap hf a, hh⟩
  id_rule _ := C.id_rule _
  comp_rule := C.comp_rule
  fiber_zero := C.fiber_zero
  fst_rule _ _ := C.fst_rule ..
  snd_rule _ _ := C.snd_rule ..
  inl_rule _ _ := C.inl_rule ..
  inr_rule _ _ := C.inr_rule ..
  fst_pair _ _ := C.fst_pair _ _
  snd_pair _ _ := C.snd_pair _ _
  pair_fst_snd _ _ := C.pair_fst_snd _ _
  graph_rule X Y f s t h := C.graph_rule _ _ f s t h.choose

def Ob.widen (X : ((C.narrow P)).Ob) : C.Ob := X.1

def Arr.widen (f : ((C.narrow P)).Arr) : C.Arr := ⟨f.src.widen, f.tgt.widen, f.run, f.good⟩

def Cut.widen (U : ((C.narrow P)).Cut) : C.Cut := ⟨U.sg, U.adm.choose⟩

def Ob.narrow (X : C.Ob) (p : P X) : ((C.narrow P)).Ob := ⟨X, p⟩

def Arr.narrow (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : ((C.narrow P)).Arr :=
  ⟨f.src.narrow ps, f.tgt.narrow pt, f.run, f.good⟩

def Cut.narrow (U : C.Cut) (h : U.Narrow P) : ((C.narrow P)).Cut := ⟨U.sg, ⟨U.adm, h⟩⟩

theorem Ob.widen_property (X : ((C.narrow P)).Ob) : P X.widen := X.2

theorem Cut.widen_property (U : ((C.narrow P)).Cut) : U.widen.Narrow P := U.adm.choose_spec

@[simp] theorem Ob.widen_zero : (0 : ((C.narrow P)).Ob).widen = 0 := rfl

@[simp] theorem Ob.widen_plus (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) : ((Sheet.HasPlus.plus X Y)).widen = (Sheet.HasPlus.plus X.widen Y.widen) := rfl

@[simp] theorem Ob.widen_full (X : ((C.narrow P)).Ob) : X.full.widen = X.widen.full := rfl

@[simp] theorem Ob.widen_id (X : ((C.narrow P)).Ob) : X.id.widen = X.widen.id := rfl

@[simp] theorem Ob.widen_zero_arr (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.zero Y).widen = X.widen.zero Y.widen := rfl

@[simp] theorem Ob.widen_fst (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.fst Y).widen = X.widen.fst Y.widen := rfl

@[simp] theorem Ob.widen_snd (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.snd Y).widen = X.widen.snd Y.widen := rfl

@[simp] theorem Ob.widen_inl (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.inl Y).widen = X.widen.inl Y.widen := rfl

@[simp] theorem Ob.widen_inr (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.inr Y).widen = X.widen.inr Y.widen := rfl

@[simp] theorem Ob.widen_box (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.box Y U V).widen = X.widen.box Y.widen U.widen V.widen := rfl

@[simp] theorem Cut.widen_bot : (⊥ : ((C.narrow P)).Cut).widen = ⊥ := rfl

@[simp] theorem Cut.widen_inf (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (U ⊓ V).widen = U.widen ⊓ V.widen := rfl

@[simp] theorem Cut.widen_sup (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (U ⊔ V).widen = U.widen ⊔ V.widen := rfl

@[simp] theorem Arr.widen_src (f : ((C.narrow P)).Arr) : f.src.widen = f.widen.src := rfl

@[simp] theorem Arr.widen_tgt (f : ((C.narrow P)).Arr) : f.tgt.widen = f.widen.tgt := rfl

@[simp] theorem Arr.widen_comp (g : ((C.narrow P)).Arr) (f : ((C.narrow P)).Arr) :
    ((Sheet.Arr.comp g f)).widen = (Sheet.Arr.comp g.widen f.widen) := rfl

@[simp] theorem Arr.widen_plus (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    ((Sheet.HasPlus.plus f g)).widen = (Sheet.HasPlus.plus f.widen g.widen) := rfl

@[simp] theorem Arr.widen_pair (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f.pair g).widen = f.widen.pair g.widen := rfl

@[simp] theorem Arr.widen_copair (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f.copair g).widen = f.widen.copair g.widen := rfl

@[simp] theorem Arr.widen_add (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f + g).widen = f.widen + g.widen := rfl

@[simp] theorem Arr.widen_neg (f : ((C.narrow P)).Arr) : (-f).widen = -f.widen := rfl

@[simp] theorem Arr.widen_sub (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f - g).widen = f.widen - g.widen := rfl

@[simp] theorem Arr.widen_map (f : ((C.narrow P)).Arr) (U : ((C.narrow P)).Cut) :
    (f.map U).widen = f.widen.map U.widen := rfl

@[simp] theorem Arr.widen_comap (f : ((C.narrow P)).Arr) (U : ((C.narrow P)).Cut) :
    (f.comap U).widen = f.widen.comap U.widen := rfl

@[simp] theorem Arr.widen_ker (f : ((C.narrow P)).Arr) : f.ker.widen = f.widen.ker := rfl

@[simp] theorem Arr.widen_im (f : ((C.narrow P)).Arr) : f.im.widen = f.widen.im := rfl

@[simp] theorem Arr.widen_graph (f : ((C.narrow P)).Arr) : f.graph.widen = f.widen.graph := rfl

@[simp] theorem Ob.widen_narrow (p : P X) : (X.narrow p).widen = X := rfl

@[simp] theorem Cut.widen_narrow (h : U.Narrow P) : (U.narrow h).widen = U := rfl

@[simp] theorem Arr.widen_narrow (f : C.Arr) (ps : P f.src) (pt) :
    (f.narrow ps pt).widen = f := rfl
variable {A B : (C.narrow P).Ob} {S T : (C.narrow P).Cut} {f g : (C.narrow P).Arr}

@[simp] theorem Ob.narrow_widen (p : P A.widen) : A.widen.narrow p = A := rfl

@[simp] theorem Cut.narrow_widen (h : S.widen.Narrow P) : S.widen.narrow h = S := rfl

@[simp] theorem Arr.narrow_widen (ps : P f.widen.src) (pt : P f.widen.tgt) :
    f.widen.narrow ps pt = f := rfl

theorem Ob.widen_injective : Function.Injective (Ob.widen (P := P)) :=
  Subtype.val_injective

theorem Cut.widen_injective : Function.Injective (Cut.widen (P := P)) :=
  fun _ _ h => sg_injective (congrArg (Cut.sg (C := C)) h)

theorem Arr.widen_injective : Function.Injective (Arr.widen (P := P)) :=
  fun _ _ h => Arr.ext (Ob.widen_injective (congrArg (Arr.src (C := C)) h))
    (Ob.widen_injective (congrArg (Arr.tgt (C := C)) h)) (Arr.congr_apply (C := C) h)

@[simp] theorem Ob.widen_inj : A.widen = B.widen ↔ A = B := (Ob.widen_injective (P := P)).eq_iff

@[simp] theorem Cut.widen_inj : S.widen = T.widen ↔ S = T := (Cut.widen_injective (P := P)).eq_iff

@[simp] theorem Arr.widen_inj : f.widen = g.widen ↔ f = g := (Arr.widen_injective (P := P)).eq_iff

@[simp] theorem Cut.widen_le_widen : S.widen ≤ T.widen ↔ S ≤ T := Iff.rfl

theorem Cut.mem_widen (x : C.El) : x ∈ S.widen ↔ (show ((C.narrow P)).El from x) ∈ S := Iff.rfl

theorem Arr.widen_on :
    ((Sheet.Arr.On f.widen A.widen B.widen)) ↔ ((Sheet.Arr.On f A B)) := by
  rw [on_iff, on_iff, ← widen_src, ← widen_tgt, Ob.widen_inj, Ob.widen_inj]

@[simp] theorem Arr.widen_mono : f.widen.Mono ↔ f.Mono := by
  rw [Mono, Mono, ← widen_ker, ← Cut.widen_bot (P := P), Cut.widen_inj]

@[simp] theorem Arr.widen_epi : f.widen.Epi ↔ f.Epi := by
  rw [Epi, Epi, ← widen_im, ← widen_tgt, ← widen_full, Cut.widen_inj]

@[simp] theorem Arr.widen_iso : f.widen.Iso ↔ f.Iso := and_congr widen_mono widen_epi

@[simp] theorem widen_exact : Exact f.widen g.widen ↔ Exact f g :=
  ⟨fun h => ⟨Ob.widen_injective h.mid, Cut.widen_injective h.eq⟩,
    fun h => ⟨congrArg Ob.widen h.mid, congrArg Cut.widen h.eq⟩⟩

@[simp] theorem widen_shortExact : ShortExact f.widen g.widen ↔ ShortExact f g :=
  ⟨fun h => ⟨widen_exact.mp h.toExact, widen_mono.mp h.mono, widen_epi.mp h.epi⟩,
    fun h => ⟨widen_exact.mpr h.toExact, widen_mono.mpr h.mono, widen_epi.mpr h.epi⟩⟩

theorem reg_narrow (A : ((C.narrow P)).Ob) (S : ((C.narrow P)).Cut) (h : S ≤ A.full) :
    P (Reg.incl A.widen S.widen h).src ∧ P (Reg.incl A.widen S.widen h).tgt := by
  constructor
  · have := S.widen_property.sub A.widen_property
    unfold Ob.sub Ob.incl at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this
  · erw [Reg.incl_tgt]
    exact A.widen_property

theorem coker_narrow (A : ((C.narrow P)).Ob) (S : ((C.narrow P)).Cut) (h : S ≤ A.full) :
    P (Coker.proj A.widen S.widen h).src ∧ P (Coker.proj A.widen S.widen h).tgt := by
  constructor
  · erw [Coker.proj_src]
    exact A.widen_property
  · have := S.widen_property.quot A.widen_property
    unfold Ob.quot Ob.proj at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this

instance : ((C.narrow P)).Ab where
  incl A S h := (Reg.incl A.widen S.widen h).narrow (reg_narrow A S h).1 (reg_narrow A S h).2
  incl_tgt A S h := Ob.widen_injective (Reg.incl_tgt A.widen S.widen h)
  incl_mono A S h := widen_mono.mp (Reg.incl_mono A.widen S.widen h)
  incl_im A S h := Cut.widen_injective (Reg.incl_im A.widen S.widen h)
  proj A S h :=
    (Coker.proj A.widen S.widen h).narrow (coker_narrow A S h).1 (coker_narrow A S h).2
  proj_src A S h := Ob.widen_injective (Coker.proj_src A.widen S.widen h)
  proj_epi A S h := widen_epi.mp (Coker.proj_epi A.widen S.widen h)
  proj_ker A S h := Cut.widen_injective (Coker.proj_ker A.widen S.widen h)

@[simp] theorem Ob.widen_incl (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.incl U).widen = X.widen.incl U.widen := rfl

@[simp] theorem Ob.widen_sub (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.sub U).widen = X.widen.sub U.widen := rfl

@[simp] theorem Ob.widen_proj (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.proj U).widen = X.widen.proj U.widen := rfl

@[simp] theorem Ob.widen_quot (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.quot U).widen = X.widen.quot U.widen := rfl

@[simp] theorem Ob.widen_cell (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.cell U V).widen = X.widen.cell U.widen V.widen := rfl

@[simp] theorem Ob.widen_cls (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.cls U V).widen = X.widen.cls U.widen V.widen := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

theorem Charge.ext {C : Sheet} {q r : C.Charge} (h : q.eval = r.eval) : q = r := by
  cases q
  cases r
  congr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

-- C03.Slope.Balanced.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Charge
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Charge
variable {C : Sheet}

structure Balanced (q : C.Charge) (A : C.Ob) : Prop where
  obj : q.obj A = 0
  le {U} : U ≤ A.full → q U ≤ 0
variable {q : C.Charge} {A B : C.Ob} {f g : C.Arr} {U : C.Cut}

theorem balanced_zero (q : C.Charge) : q.Balanced 0 :=
  ⟨q.obj_zero, fun h => by simp at h; simp [h]⟩
namespace Balanced

theorem mono (h : q.Balanced f.tgt) (m : f.Mono) (e : q.obj f.src = 0) :
    q.Balanced f.src :=
  ⟨e, fun le => by rw [← q.map_mono_arr m le]; exact h.le (f.map_le_full _)⟩

theorem epi (h : q.Balanced f.src) (m : f.Epi) (e : q.obj f.tgt = 0) :
    q.Balanced f.tgt := by
  have p := q.arr_add_ker f
  rw [h.obj, q.arr_epi m, e, zero_add] at p
  refine ⟨e, ?_⟩
  intro U hu
  simpa [q.comap, m.im, inf_eq_right.mpr hu, p] using h.le (f.comap_le_full U)

theorem iso (h : q.Balanced f.src) (i : f.Iso) :
    q.Balanced f.tgt :=
  h.epi i.epi ((q.obj_iso i).symm.trans h.obj)

theorem ses (h : q.Balanced f.src) (k : q.Balanced g.tgt) (s : ShortExact f g) :
    q.Balanced f.tgt := by
  refine ⟨by rw [q.shortExact s, h.obj, k.obj, add_zero], ?_⟩
  intro U hu
  rw [← q.map g (s.mid ▸ hu), ← s.eq]
  refine add_nonpos (k.le (g.map_le_full U)) ?_
  rw [inf_comm, ← q.comap_mono_arr s.mono]
  exact h.le (f.comap_le_full _)

theorem plus (h : q.Balanced A) (k : q.Balanced B) :
    q.Balanced ((Sheet.HasPlus.plus A B)) :=
  h.ses k (A.shortExact_inl_sndP B)

theorem im_ker (h : q.Balanced f.src) (k : q.Balanced f.tgt) :
    q f.im = 0 ∧ q f.ker = 0 := by
  have p := q.arr_add_ker f
  rw [h.obj, arr] at p
  constructor <;> linarith [h.le f.ker_le_full, k.le f.im_le_full]

theorem sub_iff [C.Reg] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.sub U) ↔ q U = 0 :=
  ⟨fun p => (q.obj_sub _ _ hu).symm.trans p.obj,
    fun e => mono (by simpa) (A.mono_incl U) ((q.obj_sub _ _ hu).trans e)⟩

theorem quot_iff [C.Coker] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.quot U) ↔ q U = 0 := by
  have e : q.obj (A.quot U) = 0 ↔ q U = 0 := by rw [q.obj_quot _ _ hu, h.obj, sub_eq_zero, eq_comm]
  exact ⟨fun p => e.mp p.obj, fun p => epi (by simpa) (A.epi_proj U) (e.mpr p)⟩
end Balanced

instance [C.Ab] (q : C.Charge) : Wide q.Balanced where
  zero := q.balanced_zero
  plus := Balanced.plus
  kernel f h k := (h.sub_iff f.ker_le_full).mpr (h.im_ker k).2
  cokernel f h k := (k.quot_iff f.im_le_full).mpr (h.im_ker k).1
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Charge
end
end
end

-- Cat.Length.Build.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Filter Conjectures.Bsd.SeedC03.Sheet.Charge
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}
namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum]
include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)
end Cut
namespace Charge
open Cut
section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  simpa using hm X.id ⊥ bot_le

def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]
variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

@[simp] theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl
end
variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

theorem ext_fiber {q r : C.Charge}
    (h : ∀ (X : C.Ob) U, U ≤ X.full → q U = r U) : q = r := by
  apply Charge.ext
  funext U
  rw [q.eq_sum, r.eq_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _ inf_le_right

theorem ext_obj [C.Reg] {q r : C.Charge}
    (h : ∀ X, q.obj X = r.obj X) : q = r := by
  apply ext_fiber
  intro X U hu
  rw [← q.obj_sub _ _ hu, ← r.obj_sub _ _ hu, h]

theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩

theorem mono_of_nonneg [C.Ab] (h : ∀ X, 0 ≤ q.obj X) : Monotone q := by
  apply q.mono_of_fiber
  intro X U V huv hv
  rw [← sub_nonneg, ← q.obj_cell _ _ _ huv hv]
  exact h _

theorem strict_of_pos [C.Ab]
    (h : ∀ X, X.full ≠ ⊥ → 0 < q.obj X) : StrictMono q := by
  apply q.strict_of_fiber
  intro X U V huv hv
  have hu := huv.le.trans hv
  let p := X.proj U
  have hm : p.map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by simpa [p] using hv)]
    simpa [p, Ob.ker_proj hu] using huv.not_ge
  have hq : q (p.map V) = q V - q U := by
    rw [show p = X.proj U from rfl, q.map_proj _ _ hu _ hv, Charge.gap, inf_of_le_right huv.le]
  rw [← sub_pos, ← hq, ← q.obj_sub _ _ (p.map_le_full V)]
  apply h
  intro hx
  apply hm
  have e := (p.tgt.incl (p.map V)).map_full (p.tgt.src_incl (p.map V))
  rw [hx, Arr.map_bot, Ob.im_incl (p.map_le_full V)] at e
  exact e.symm

abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩
end Charge
variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Ranked.ofPos [C.Ab]
    (h : ∀ X : C.Ob, X.full ≠ ⊥ → 0 < X.rk) : C.Ranked :=
  ⟨(Length.charge C).strict_of_pos h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U
open Topology

theorem Complete.ofFiber [C.Ranked]
    (h : ∀ X : C.Ob, IsComplete (Iic X.full)) : C.Complete := by
  constructor
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  have := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (· ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (· ⊓ X.full) :=
      (show LipschitzWith 1 (· ⊓ X.full) from .of_dist_le_mul
        (fun A B => by simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V, -, hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V, hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (U.support.sup V)) :=
    (hlim U.support).congr' (hu.mono fun _ ha =>
      Cut.sup_inf_full_of_subset (Cut.support_mono ha))
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Length.Pull.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]

def pullCharge (q : D.Charge) : C.Charge := Conjectures.Bsd.RadcomMegaC07C08.pullCharge F q

theorem pullCharge_apply (q : D.Charge) {A : C.Ob} {U} (h : U ≤ A.full) :
    F.pullCharge q U = q (F.cut U) :=
  Conjectures.Bsd.RadcomMegaC07C08.pullCharge_apply F q h

theorem pullCharge_preserves (q : D.Charge) : F.Preserves (F.pullCharge q) q :=
  fun _ _ _ h => (F.pullCharge_apply q h).symm

@[simp] theorem obj_pullCharge (q : D.Charge) (A : C.Ob) :
    (F.pullCharge q).obj A = q.obj (F.ob A) := by
  rw [Charge.obj, Charge.obj, F.pullCharge_apply q le_rfl, F.cut_fullT]
variable [D.Length]

abbrev pullLength : C.Length :=
  ⟨F.pullCharge (Length.charge D), Charge.mono_of_fiber _ fun _ _ _ hu hv => by
    rw [F.pullCharge_apply _ (hu.trans hv), F.pullCharge_apply _ hv]
    exact Length.mono (F.cut_mono hu)⟩

theorem pullLength_lengthPreserving :
    letI := F.pullLength
    F.LengthPreserving :=
  let := F.pullLength
  ⟨fun h k => F.pullCharge_preserves _ h k⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Slope.Semi.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Neutral
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut} {t : ℝ}

private def rankQ : W.C.Charge := W.η.pullCharge (Length.charge W.G)

private def scoreQ (t : ℝ) : W.C.Charge where
  eval U := W.charge U - t * rankQ W U
  zero := by simp
  val U V := by rw [sub_add_sub_comm, sub_add_sub_comm (W.charge U), ← mul_add,
    W.charge.val, (rankQ W).val, mul_add]
  map f _ h := by rw [sub_add_sub_comm, ← mul_add, W.charge.map _ h, (rankQ W).map _ h]

private theorem score_eq (t : ℝ) (hu : U ≤ A.full) :
    scoreQ W t U = W.charge U - t * len (W.η.cut U) := by
  change _ - t * rankQ W U = _
  rw [rankQ, W.η.pullCharge_apply _ hu]
  rfl

private theorem obj_score (t : ℝ) (A) :
    (scoreQ W t).obj A = W.d A - t * W.r A := by
  rw [Charge.obj, score_eq _ _ le_rfl, W.η.cut_fullT]
  rfl

theorem semi_iff_charge :
    W.Semi A t ↔ W.d A = t * W.r A ∧
      ∀ ⦃U⦄, U ≤ A.full → W.charge U ≤ t * len (W.η.cut U) := by
  refine ⟨fun h => ⟨h.eq, fun U hu => (W.charge_le_deg hu rfl).trans (h.le ?_)⟩, ?_⟩
  · exact ⟨⟨h.bundle, W.η.cut_le_fullT hu⟩, U, hu, rfl⟩
  · rintro ⟨e, k⟩
    refine ⟨(W.bundle_iff A).mpr ?_, e, ?_⟩
    · intro U hu u
      have z := k hu
      rw [u, Cut.len_bot, mul_zero] at z
      by_contra hne
      exact z.not_gt (W.charge_pos hu u hne)
    · intro X hx
      simpa [deg, hx.eta_sat] using k hx.sat_le

private theorem semi_iff_balanced : W.Semi A t ↔ (scoreQ W t).Balanced A := by
  rw [semi_iff_charge]
  refine ⟨fun ⟨e,k⟩ => ⟨by rw [obj_score, e, sub_self], fun hu => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [score_eq _ _ hu]
    exact sub_nonpos.mpr (k hu)
  · have p := h.obj
    rwa [obj_score, sub_eq_zero] at p
  · intro U hu
    have p := h.le hu
    rwa [score_eq _ _ hu, sub_nonpos] at p
section

instance wide_semi (t : ℝ) : Wide (fun A => W.Semi A t) := by
  have e : (fun A => W.Semi A t) = (scoreQ W t).Balanced :=
    funext fun _ => propext (semi_iff_balanced W)
  rw [e]
  infer_instance

instance wide_neutral : Wide W.Neutral := W.wide_semi 0

theorem semi_zero (t : ℝ) : W.Semi 0 t := (W.wide_semi t).zero

theorem neutral_zero : W.Neutral 0 := W.semi_zero 0
variable {W} {f g : W.C.Arr}

theorem Semi.of_iso (h : W.Semi A t) (hf : (Sheet.Arr.On f A B)) (i : f.Iso) : W.Semi B t := by
  rw [semi_iff_balanced, ← hf.src] at h
  rw [semi_iff_balanced, ← hf.tgt]
  exact h.iso i

theorem Semi.shortExact (h : W.Semi f.src t) (k : W.Semi g.tgt t)
    (s : ShortExact f g) : W.Semi f.tgt t := by
  rw [semi_iff_balanced] at *
  exact h.ses k s

theorem Semi.plus (h : W.Semi A t) (k : W.Semi B t) : W.Semi ((Sheet.HasPlus.plus A B)) t :=
  (W.wide_semi t).plus h k

theorem Semi.le_charge (h : W.Semi A t) (hu : U ≤ A.full) :
    W.charge U ≤ t * len (W.η.cut U) :=
  ((W.semi_iff_charge).mp h).2 hu

theorem Semi.sub_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.sub U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.sub_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.quot_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.quot U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.quot_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.pre_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.pre A X) t ↔ W.deg A X = t * len X := by
  rw [pre, h.sub_iff hx.sat_le, deg, hx.eta_sat]

theorem Semi.post_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.post A X) t ↔ W.deg A X = t * len X := by
  rw [post, h.quot_iff hx.sat_le, deg, hx.eta_sat]
namespace Neutral

theorem of_iso (h : W.Neutral A) (hf : (Sheet.Arr.On f A B)) (i : f.Iso) : W.Neutral B :=
  h.semi.of_iso hf i

theorem plus (h : W.Neutral A) (k : W.Neutral B) : W.Neutral ((Sheet.HasPlus.plus A B)) :=
  h.semi.plus k.semi

theorem charge_nonpos (h : W.Neutral A) (hu : U ≤ A.full) :
    W.charge U ≤ 0 := by simpa using h.semi.le_charge hu

theorem sub_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.sub U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.sub_iff hu, zero_mul]

theorem quot_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.quot U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.quot_iff hu, zero_mul]

theorem pre_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.pre A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.pre_iff hx, zero_mul, h.clear_iff, and_iff_right hx]

theorem post_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.post A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.post_iff hx, zero_mul, h.clear_iff, and_iff_right hx]
end Neutral

theorem Clear.neutral_pre (h : W.Clear A X) : W.Neutral (W.pre A X) :=
  (h.neutral.pre_iff h.reg).mpr h

theorem Clear.neutral_post (h : W.Clear A X) : W.Neutral (W.post A X) :=
  (h.neutral.post_iff h.reg).mpr h
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.NarrowTensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet}

class WideTensor [C.Tensor] (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X*Y)

class WideTag [C.Tensor] [C.Tag] (P : C.Ob → Prop) : Prop where
  tag {X} : P X → ∀ r, P (X.tag r)
variable [C.Ab] {P : C.Ob → Prop} [Wide P]

instance [C.StrictZero] : ((C.narrow P)).StrictZero where
  eq_zero X h := Ob.widen_injective (StrictZero.eq_zero X.widen (congrArg Cut.widen h))
  incl_full X := Arr.widen_injective (StrictZero.incl_full X.widen)
  proj_bot X := Arr.widen_injective (StrictZero.proj_bot X.widen)
variable [C.Tensor] [WideTensor P]
section Monoid

local instance : Monoid ((C.narrow P)).Ob where
  one := (1 : C.Ob).narrow WideTensor.one
  mul a b := (a.widen*b.widen).narrow (WideTensor.mul a.widen_property b.widen_property)
  one_mul a := Ob.widen_injective (one_mul a.widen)
  mul_one a := Ob.widen_injective (mul_one a.widen)
  mul_assoc a b c := Ob.widen_injective (mul_assoc a.widen b.widen c.widen)

local instance : Monoid ((C.narrow P)).Arr where
  one := (1 : C.Arr).narrow
    (by rw [← Tensor.id_one]; exact WideTensor.one)
    (by rw [← Tensor.id_one]; exact WideTensor.one)
  mul a b := (a.widen*b.widen).narrow
    (by rw [Tensor.src_mul]; exact (a.src*b.src).widen_property)
    (by rw [Tensor.tgt_mul]; exact (a.tgt*b.tgt).widen_property)
  one_mul a := Arr.widen_injective (one_mul a.widen)
  mul_one a := Arr.widen_injective (mul_one a.widen)
  mul_assoc a b c := Arr.widen_injective (mul_assoc a.widen b.widen c.widen)

instance : ((C.narrow P)).Tensor where
  braid X Y := (Tensor.braid X.widen Y.widen).narrow
    (by rw [(Tensor.braid_on _ _).src]; exact (X*Y).widen_property)
    (by rw [(Tensor.braid_on _ _).tgt]; exact (Y*X).widen_property)
  src_mul f g := Ob.widen_injective (Tensor.src_mul f.widen g.widen)
  tgt_mul f g := Ob.widen_injective (Tensor.tgt_mul f.widen g.widen)
  id_one := Arr.widen_injective (Tensor.id_one (C := C))
  id_mul X Y := Arr.widen_injective (Tensor.id_mul X.widen Y.widen)
  comp_mul_comp {f g h k} h₁ h₂ := by
    have := Tensor.comp_mul_comp (f := f.widen) (g := g.widen) (h := h.widen) (k := k.widen)
      (congrArg Ob.widen h₁) (congrArg Ob.widen h₂)
    exact Arr.widen_injective this
  addMul {f g} par h := by
    have := Tensor.add_mul (f := f.widen) (g := g.widen) (widen_on.mpr par) h.widen
    exact Arr.widen_injective this
  braid_on X Y := widen_on.mp (Tensor.braid_on X.widen Y.widen)
  braid_braid X Y := Arr.widen_injective (Tensor.braid_braid X.widen Y.widen)
  braid_nat f g := Arr.widen_injective (Tensor.braid_nat f.widen g.widen)
  braid_mul X Y Z := Arr.widen_injective (Tensor.braid_mul X.widen Y.widen Z.widen)
end Monoid

@[simp] theorem Ob.widen_one : (1 : ((C.narrow P)).Ob).widen = 1 := rfl

@[simp] theorem Arr.widen_one : (1 : ((C.narrow P)).Arr).widen = 1 := rfl

@[simp] theorem Ob.widen_mul (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) : (X * Y).widen = X.widen * Y.widen := rfl

@[simp] theorem Arr.widen_mul (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f * g).widen = f.widen * g.widen := rfl

@[simp] theorem Ob.widen_swap (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.swap Y).widen = X.widen.swap Y.widen := rfl

instance [C.RightExact] : ((C.narrow P)).RightExact where
  epi X _ e := widen_epi.mp (RightExact.epi X.widen (widen_epi.mpr e))
  exact X _ _ h e := widen_exact.mp (RightExact.exact X.widen (widen_exact.mpr h) (widen_epi.mpr e))

theorem Ob.flat_of_widen {X : ((C.narrow P)).Ob} (h : X.widen.Flat) : X.Flat :=
  fun _ _ e => widen_exact.mp (h (widen_exact.mpr e))

instance [C.Biexact] : ((C.narrow P)).Biexact where
  flat X := flat_of_widen (Biexact.flat X.widen)

theorem apart_widen {X Y : ((C.narrow P)).Ob} : X.widen.Apart Y.widen ↔ X.Apart Y := by
  rw [Apart, Apart, ← widen_swap, ← Ob.widen_mul, ← widen_id, Arr.widen_inj]
section Tag
variable [C.Tag] [WideTag P]

instance : ((C.narrow P)).Tag where
  tagged X r := (X.widen.tag r).narrow (WideTag.tag X.widen_property r)
  enter X r := (Tag.enter X.widen r).narrow
    (by rw [(Tag.enter_on _ _).src]; exact X.widen_property)
    (by rw [(Tag.enter_on _ _).tgt]; exact WideTag.tag X.widen_property r)
  enter_on X r := widen_on.mp (Tag.enter_on X.widen r)
  enter_iso X r := widen_iso.mp (Tag.enter_iso X.widen r)
  apart X Y _ _ h := apart_widen.mp (Tag.apart X.widen Y.widen h)

@[simp] theorem Ob.widen_tag (X : ((C.narrow P)).Ob) (r) : (X.tag r).widen = X.widen.tag r := rfl

@[simp] theorem Ob.widen_enter (X : ((C.narrow P)).Ob) (r) :
    (X.enter r).widen = X.widen.enter r := rfl
end Tag
variable [C.Rectangle]

private theorem narrow_im_mul (f g : ((C.narrow P)).Arr) :
    (f.im.widen * g.im.widen).Narrow P := by
  have h := (f*g).im.widen_property
  rw [widen_im, Arr.widen_mul, im, Tensor.src_mul, Rectangle.full_mul,
    Rectangle.map_mul le_rfl le_rfl] at h
  exact h

theorem narrow_mul_widen (U V : ((C.narrow P)).Cut) : (U.widen * V.widen).Narrow P := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [widen_sup, Rectangle.sup_mul]; exact h.sup k
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [widen_sup, Rectangle.mul_sup]; exact h.sup k
    | single Y V v =>
      rw [← Reg.incl_im X U u, ← Reg.incl_im Y V v]
      exact narrow_im_mul _ _

theorem Cut.Narrow.mul {U V : C.Cut} (u : U.Narrow P) (v : V.Narrow P) :
    (U * V).Narrow P :=
  narrow_mul_widen (U.narrow u) (V.narrow v)
section Rectangle

local instance : Monoid ((C.narrow P)).Cut where
  one := (1 : C.Cut).narrow (by rw [← Rectangle.full_one]; exact narrow_full WideTensor.one)
  mul a b := (a.widen*b.widen).narrow (narrow_mul_widen a b)
  one_mul a := Cut.widen_injective (one_mul a.widen)
  mul_one a := Cut.widen_injective (mul_one a.widen)
  mul_assoc a b c := Cut.widen_injective (mul_assoc a.widen b.widen c.widen)

@[simp] theorem Cut.widen_one : (1 : ((C.narrow P)).Cut).widen = 1 := rfl

@[simp] theorem Cut.widen_mul (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (U * V).widen = U.widen * V.widen := rfl

instance : ((C.narrow P)).Rectangle where
  full_one := Cut.widen_injective (Rectangle.full_one (C := C))
  full_mul X Y := Cut.widen_injective (Rectangle.full_mul X.widen Y.widen)
  bot_mul U := Cut.widen_injective (Rectangle.bot_mul U.widen)
  mul_bot U := Cut.widen_injective (Rectangle.mul_bot U.widen)
  sup_mul U V W := by
    apply Cut.widen_injective
    simp only [Cut.widen_mul, widen_sup, Rectangle.sup_mul]
  mul_sup U V W := by
    apply Cut.widen_injective
    simp only [Cut.widen_mul, widen_sup, Rectangle.mul_sup]
  map_mul {f g U V} u v := by
    have := Rectangle.map_mul (f := f.widen) (g := g.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this
  map_swap {X Y U V} u v := by
    have := Rectangle.map_swap (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this
end Rectangle

instance [C.FlatRects] : ((C.narrow P)).FlatRects where
  inf_mul {X Y U V W} u v w := by
    have := FlatRects.inf_mul (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) (W := W.widen) u v w
    exact Cut.widen_injective this
  comap_mul {f Y U V} u v := by
    have := FlatRects.comap_mul (f := f.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this

instance [C.PureRects] : ((C.narrow P)).PureRects where
  exchange {X Y U V} u v := by
    have := PureRects.exchange (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Slope.NarrowMap.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Ab]

def narrowIncl (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : (C.narrow P).Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := Ob.widen
  arr := Arr.widen
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl
variable {P : C.Ob → Prop} [Wide P]

instance : ((C.narrowIncl P)).Total := ⟨fun _ => trivial⟩

instance : ((C.narrowIncl P)).PP where
  cut := Cut.widen
  bot := rfl
  sup := widen_sup
  full X _ := widen_full X
  inf U V _ _ _ _ := widen_inf U V
  map f U _ _ _ := widen_map f U
  comap f U _ _ _ := widen_comap f U

@[simp] theorem narrowIncl_ob (X : ((C.narrow P)).Ob) : ((C.narrowIncl P)).ob X = X.widen := rfl

@[simp] theorem narrowIncl_arr (f : ((C.narrow P)).Arr) : ((C.narrowIncl P)).arr f = f.widen := rfl

@[simp] theorem narrowIncl_cut (U : ((C.narrow P)).Cut) : ((C.narrowIncl P)).cut U = U.widen := rfl

instance : ((C.narrowIncl P)).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl

instance : ((C.narrowIncl P)).StrictSub := ⟨fun _ _ _ _ _ => rfl⟩

instance : ((C.narrowIncl P)).StrictQuot := ⟨fun _ _ _ _ _ => rfl⟩

instance : ((C.narrowIncl P)).Faithful := ⟨fun _ _ _ h => Arr.widen_injective h⟩

instance : ((C.narrowIncl P)).Reflects := ⟨fun _ _ _ _ _ => id⟩

instance : ((C.narrowIncl P)).Full where
  surj X Y _ _ g h :=
    ⟨g.narrow (by rw [h.src]; exact X.widen_property) (by rw [h.tgt]; exact Y.widen_property),
     widen_on.mp h, rfl⟩

theorem narrowIncl_embeds_of_sub
    (sub : ∀ X U, P X → P (X.sub U)) : ((C.narrowIncl P)).Embeds := by
  refine { cut_surj := ?_ }
  intro X _ U u
  have h := (narrow_iff X.widen_property u).mpr (sub _ _ X.widen_property)
  exact ⟨U.narrow h, u, rfl⟩
variable [C.Tensor] [WideTensor P]

theorem narrowIncl_strictData : ((C.narrowIncl P)).StrictData :=
  ((C.narrowIncl P)).strictData rfl Arr.widen_mul widen_swap

instance : ((C.narrowIncl P)).Sym := narrowIncl_strictData.sym

instance : ((C.narrowIncl P)).StrictMul := narrowIncl_strictData.strictMul
variable [C.Tag] [WideTag P]

instance : ((C.narrowIncl P)).StrictTag := ⟨fun _ _ _ => rfl⟩

instance : ((C.narrowIncl P)).Strict where
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end
