import Conjectures.Bsd.PortNeutralUnitary.A12

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Tensor.Reg.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Reg
open Conjectures.Bsd.SeedC03.Sheet.Rectangle
open Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut
variable {C : Sheet} [C.Tensor]
  {f g : C.Arr} {X Y : C.Ob} {U V W : C.Cut}
omit [C.Tensor] in
theorem Cut.exists_im [C.Reg] (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

namespace Reg
variable [C.Reg]

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im
variable (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi)
include e

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by exact Eq.trans hf (Eq.symm (tgt_incl X f.im))) (im_incl (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) hf) (le_refl X.full)))).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by exact Eq.trans hg (Eq.symm (tgt_incl Y g.im))) (im_incl (by exact le_trans (im_le_full g) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) hg) (le_refl Y.full)))).symm
  conv => rhs; rw [← c, ← d]
  (focus (rewrite [comp_mul_comp, (e _ _ a b).im_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul u v) (Eq.trans (congrArg (fun x => x * v.tgt) (Eq.trans t (src_incl X f.im))) (congrArg (fun x => X.sub f.im * x) (Eq.trans s (src_incl Y g.im))))) (Eq.symm (Eq.trans (src_mul (X.incl f.im) (Y.incl g.im)) (Eq.trans (congrArg (fun x => x * (Y.incl g.im).src) (src_incl X f.im)) (congrArg (fun x => X.sub f.im * x) (src_incl Y g.im))))); exact Eq.trans (Eq.trans t (src_incl X f.im)) (Eq.symm (src_incl X f.im)); exact Eq.trans (Eq.trans s (src_incl Y g.im)) (Eq.symm (src_incl Y g.im)); try with_reducible rfl))
  rfl

def template : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    (focus (rewrite [← im_id, product_im e, id_one, mul_one]; rotate_left; exact tf; exact tgt_id 1; try with_reducible rfl))
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    (focus (rewrite [product_im e, product_im e, product_im e, product_im e, mul_assoc]; rotate_left; exact tf; exact Eq.trans (tgt_mul g h) (Eq.trans (congrArg (fun x => x * h.tgt) tg) (congrArg (fun x => Y * x) th)); exact tg; exact th; exact Eq.trans (tgt_mul f g) (Eq.trans (congrArg (fun x => x * g.tgt) tf) (congrArg (fun x => X * x) tg)); exact th; exact tf; exact tg; try with_reducible rfl))
  full X Y := by
    (focus (rewrite [← im_id X, ← im_id Y, product_im e, ← Ob.id_mul, im_id]; rotate_left; exact tgt_id X; exact tgt_id Y; try with_reducible rfl))
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    (focus (rewrite [← im_copair, product_im e, product_im e, product_im e, im_copair_mul]; rotate_left; exact Eq.trans tf (Eq.symm tg); exact tg; exact th; exact tf; exact th; exact Eq.trans (tgt_copair f g) tf; exact th; exact Eq.trans tf (Eq.symm tg); try with_reducible rfl))
  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ := exists_im hu
    obtain ⟨v,tv,rfl⟩ := exists_im hv
    (focus (rewrite [product_im e, ← Arr.im_comp, ← Arr.im_comp, ← Arr.im_comp, product_im e, comp_mul_comp]; rotate_left; exact tu; exact tv; exact tgt_comp f u; exact tgt_comp g v; exact tu; exact tv; try with_reducible rfl))
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    (focus (rewrite [product_im e, ← Arr.im_comp, swap_nat_of_tgt, product_im e, (epi_swap ..).im_comp]; rotate_left; exact Eq.trans (tgt_swap f.src g.src) (Eq.symm (src_mul g f)); exact tg; exact tf; exact tf; exact tg; exact tf; exact tg; try with_reducible rfl))
end Reg

abbrev regRectangleOfEpi [C.Reg]
    (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi) : C.Rectangle :=
  (Reg.template e).rectangle

abbrev regRectangle (C : Sheet) [C.Tensor] [C.RightExact] [C.Reg] : C.Rectangle :=
  regRectangleOfEpi fun _ _ => Epi.mul
namespace Rectangle

def mul (r : C.Rectangle) (U V : C.Cut) : C.Cut :=
  let := r
  U * V

theorem ext (r s : C.Rectangle)
    (h : ∀ (X Y : C.Ob) (U V : C.Cut), U ≤ X.full → V ≤ Y.full →
      r.mul U V = s.mul U V) : r = s := by
  suffices hc : @Rectangle.cutMonoid _ _ r = @Rectangle.cutMonoid _ _ s by
    cases r; cases s; cases hc; rfl
  apply Monoid.ext
  funext U V
  induction U using induction_sup with
  | sup A B ih ik =>
    exact (@Rectangle.sup_mul _ _ r A B V).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
      (@Rectangle.sup_mul _ _ s A B V).symm)
  | single X U hu =>
    induction V using induction_sup with
    | sup A B ih ik =>
      exact (@Rectangle.mul_sup _ _ r U A B).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
        (@Rectangle.mul_sup _ _ s U A B).symm)
    | single Y V hv => exact h _ _ _ _ hu hv

instance [C.Reg] : Subsingleton C.Rectangle where
  allEq r s := by
    apply ext
    intro X Y U V hu hv
    obtain ⟨f,_,rfl⟩ := exists_im hu
    obtain ⟨g,_,rfl⟩ := exists_im hv
    exact (@im_mul _ _ r f g).symm.trans (@im_mul _ _ s f g)
end Rectangle

omit [C.Tensor] in
theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  refine Cut.ext fun x => ?_
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,_,e⟩ := mem_im.mp hy
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨zip_memP .., ?_⟩, ?_⟩
    · rw [copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [fst_zip, id_apply hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fst_memP .., ?_⟩
    obtain ⟨_,e⟩ := mem_ker.mp hz
    rw [copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem _ (apply_mem_im ..)
variable [C.Reg] [C.Rectangle]

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by exact ker_le_full f)⟩
  rw [← (s p).eq, im_mul, p.eq, im_id]

theorem Ob.Flat.ker_id_mul (s : Y.Flat) (f : C.Arr) :
    (Y.id * f).ker = Y.full * f.ker := by
  rw [← swap_map_ker_mul, s.ker_mul_id, src_id]
  (focus (rewrite [map_swap_mul]; rotate_left; exact ker_le_full f; exact le_refl Y.full; try with_reducible rfl))
namespace Ob.Flat

theorem comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g,t,rfl⟩ := exists_im hu
  have h : g.im * Y.full = (g * Y.id).im := by rw [im_mul, im_id]
  (focus (rewrite [h, comap_im_via_ker t.symm, ← map_mul_id _ le_rfl, ← s.ker_mul_id,
       copair_mul rfl rfl (src_id _) t.symm, ← fst_plusMul, map_comp,
       ker_comp, (epi_plusMul ..).map_comap, comap_im_via_ker]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul f Y.id) (congrArg (fun x => f.tgt * x) (tgt_id Y))) (Eq.symm (Eq.trans (tgt_mul g Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) t) (congrArg (fun x => f.tgt * x) (tgt_id Y))))); exact le_trans (ker_le_full ((f * Y.id).copair (g * Y.id))) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (plusMul f.src g.src Y).tgt.full) (Eq.trans (src_copairP (f * Y.id) (g * Y.id)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g * Y.id).src) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))) (congrArg (fun x => HasPlus.plus (f.src * Y) x) (Eq.trans (src_mul g Y.id) (congrArg (fun x => g.src * x) (src_id Y))))))) (congrArg (fun x => (HasPlus.plus (f.src * Y) (g.src * Y)).full ≤ x.full) (tgt_plusMul f.src g.src Y))) (le_refl (HasPlus.plus (f.src * Y) (g.src * Y)).full)); exact Eq.trans (tgt_plusMul f.src g.src Y) (Eq.symm (Eq.trans (src_copairP (f * Y.id) (g * Y.id)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g * Y.id).src) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))) (congrArg (fun x => HasPlus.plus (f.src * Y) x) (Eq.trans (src_mul g Y.id) (congrArg (fun x => g.src * x) (src_id Y))))))); exact le_trans (ker_le_full (f.copair g)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (f.src.fst g.src).src.full) (src_copairP f g)) (congrArg (fun x => (HasPlus.plus f.src g.src).full ≤ x.full) (src_fstP f.src g.src))) (le_refl (HasPlus.plus f.src g.src).full)); try with_reducible rfl))
  rw [src_mul, src_mul, src_id]

theorem comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  have h := swap_map_comap_mul f X.id (U * X.full)
  rw [s.comap_mul_id hu, src_id, tgt_id, map_swap_mul (by exact comap_le_full f U) le_rfl,
      map_swap_mul hu le_rfl] at h
  exact h.symm

theorem inf_mul_full (s : Y.Flat) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f,t,rfl⟩ := exists_im hu
  (focus (rewrite [← Arr.map_comap, ← map_mul_id _ le_rfl, ← s.comap_mul_id, Arr.map_comap, im_mul, im_id]; rotate_left; exact le_trans hv (Eq.mpr (congrArg (fun x => X.full ≤ x.full) t) (le_refl X.full)); exact comap_le_full f V; try with_reducible rfl))

theorem full_mul_inf (s : X.Flat) (hu : U ≤ Y.full) (hv : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  rw [← map_swap_mul (inf_le_left.trans hu) le_rfl, s.inf_mul_full hu hv,
      (mono_swap ..).map_inf, map_swap_mul hu le_rfl, map_swap_mul hv le_rfl]
end Ob.Flat

omit [C.Reg] in
theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [map_id_mul hu le_rfl, map_full rfl]

omit [C.Reg] in
theorem Arr.map_mul_id_full (f : C.Arr) (hv : V ≤ Y.full) :
    (f * Y.id).map (f.src.full * V) = f.im * V := by
  rw [map_mul_id le_rfl hv, map_full rfl]

theorem Arr.inf_mul_im (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V)*g.im = U*g.im ⊓ V*g.im := by
  rw [← map_id_mul_full g (inf_le_left.trans hu),
      s.inf_mul_full hu hv, m.map_inf, map_id_mul_full g hu, map_id_mul_full g hv]

theorem Arr.comap_mul_im (s : g.src.Flat) (m : (f.tgt.id * g).Mono)
    (hu : U ≤ f.tgt.full) :
    f.comap U * g.im =
      f.src.full * g.im ⊓ (f * g.tgt.id).comap (U * g.im) := by
  have h : f.src.full * g.im = (f.src.id * g).im := by rw [im_mul, im_id]
  (focus (rewrite [h, ← Arr.map_comap, ← comap_comp, cylinder_comm, comap_comp,
       ← map_id_mul_full g hu, m.comap_map, s.comap_mul_id, map_id_mul_full]; rotate_left; exact comap_le_full f U; exact hu; exact Eq.mpr (congrArg (fun x => U * g.src.full ≤ x.full) (Eq.trans (src_mul f.tgt.id g) (congrArg (fun x => x * g.src) (src_id f.tgt)))) (mul_le_full hu (le_refl g.src.full)); exact Eq.trans (Eq.trans (tgt_mul f g.src.id) (congrArg (fun x => f.tgt * x) (tgt_id g.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id g) (congrArg (fun x => x * g.src) (src_id f.tgt)))); exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))); try with_reducible rfl))

instance [C.Biexact] : C.FlatRects where
  inf_mul {X Y U V W} hu hv hw := by
    rw [← im_incl hw]
    exact inf_mul_im (by exact flat (Y.incl W).src) (by exact Mono.mul (Iso.mono (iso_id X)) (mono_incl Y W)) hu hv
  comap_mul {f Y U V} hu hv := by
    rw [← im_incl hv, comap_mul_im (by exact flat (Y.incl V).src) (by exact Mono.mul (Iso.mono (iso_id f.tgt)) (mono_incl Y V)) hu, tgt_incl]

omit [C.Reg] in
theorem pureRects_of_coker [C.Coker] [C.FlatRects] : C.PureRects where
  exchange {X Y U V} hu hv := by
    have h := comap_mul_cut (f := X.proj U) bot_le hv
    rw [comap_bot, bot_mul_cut, comap_bot, ker_mul_id, ker_proj hu, src_proj] at h
    exact (inf_comm ..).trans h.symm

instance [C.Biexact] [C.Coker] : C.PureRects := pureRects_of_coker

omit [C.Reg] in
theorem Arr.ker_mul_le (f g : C.Arr) :
    f.ker * g.src.full ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g ⊥ g.tgt.full
  rwa [comap_full rfl, bot_mul_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem Arr.mul_ker_le (f g : C.Arr) :
    f.src.full * g.ker ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g f.tgt.full ⊥
  rwa [comap_full rfl, mul_bot_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem rightExact_of_ker_mul_id
    (h : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).ker ≤ g.ker * X.full) :
    C.RightExact where
  epi X _ e := e.mul_of_rectangle X.epi_id
  exact X f g p e := by
    refine ⟨by simp [p.mid], ?_⟩
    rw [im_mul, p.eq, im_id]
    exact le_antisymm (ker_mul_le g X.id) (h g e X)

omit [C.Reg] in
theorem Ob.flat_of_ker_mul_id
    (h : ∀ g : C.Arr, (g * X.id).ker ≤ g.ker * X.full) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], ?_⟩
  rw [im_mul, p.eq, im_id]
  exact le_antisymm (ker_mul_le g X.id) (h g)

theorem Arr.Epi.ker_mul_id [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by exact ker_le_full f)⟩
  rw [← (p.mul_id_of_epi e X).eq, im_mul, p.eq, im_id]

theorem Arr.Epi.ker_id_mul [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← swap_map_ker_mul, e.ker_mul_id, src_id]
  (focus (rewrite [map_swap_mul]; rotate_left; exact ker_le_full f; exact le_refl X.full; try with_reducible rfl))
namespace Arr.Epi
variable [C.RightExact]

theorem comap_mul_id_mul (e : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (U*V) = f.ker * Y.full ⊔ f.comap U * V := by
  have h : U*V = (f * Y.id).map (f.comap U * V) := by
    (focus (rewrite [map_mul_id, e.map_comap]; rotate_left; exact hu; exact comap_le_full f U; exact hv; try with_reducible rfl))
  (focus (rewrite [h, comap_map, e.ker_mul_id, inf_of_le_left]; rotate_left; exact Eq.mpr (congrArg (fun x => f.comap U * V ≤ x.full) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))) (mul_le_full (comap_le_full f U) hv); try with_reducible rfl))

theorem comap_id_mul_mul (e : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (U*V) = X.full * g.ker ⊔ U * g.comap V := by
  have h : U*V = (X.id * g).map (U * g.comap V) := by
    (focus (rewrite [map_id_mul, e.map_comap]; rotate_left; exact hv; exact hu; exact comap_le_full g V; try with_reducible rfl))
  (focus (rewrite [h, comap_map, e.ker_id_mul, inf_of_le_left]; rotate_left; exact Eq.mpr (congrArg (fun x => U * g.comap V ≤ x.full) (Eq.trans (src_mul X.id g) (congrArg (fun x => x * g.src) (src_id X)))) (mul_le_full hu (comap_le_full g V)); try with_reducible rfl))

theorem comap_mul_id (e : f.Epi) (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [e.comap_mul_id_mul hu le_rfl,
      sup_of_le_right (mul_le_mul_left (ker_le_comap ..) _)]

theorem comap_id_mul (e : g.Epi) (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [e.comap_id_mul_mul le_rfl hv,
      sup_of_le_right (mul_le_mul_right (ker_le_comap ..) _)]
end Arr.Epi
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Coh.Gap.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable {Z : W.C.Cut}

theorem gap_nonneg (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) : 0 ≤ W.charge.gap U V := by
  rw [Charge.gap, sub_nonneg]
  apply W.charge_le inf_le_left u
  rw [W.η.cut_infT u v, inf_eq_left.mpr e]

theorem gap_le_gap_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : V ≤ Z) :
    W.charge.gap U Z ≤ W.charge.gap U V := by
  have h : U ⊓ V ≤ U ⊓ Z := inf_le_inf le_rfl l
  have eq : W.η.cut (U ⊓ V) = W.η.cut U := by rw [W.η.cut_infT u v, inf_eq_left.mpr e]
  exact sub_le_sub_left (W.charge_le h (inf_le_left.trans u)
    (le_antisymm (W.η.cut_mono h) ((W.η.cut_mono inf_le_left).trans_eq eq.symm))) _

theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup]
  apply sub_le_sub_right
  apply W.charge_le (sup_le_sup_right l V) (sup_le u v)
  rw [W.η.cut_sup, W.η.cut_sup, sup_eq_right.mpr e,
    sup_eq_right.mpr ((W.η.cut_mono l).trans e)]

theorem gap_map_le (u : U ≤ f.src.full) (v : V ≤ f.src.full)
    (e : W.η.cut U ≤ W.η.cut V) :
    W.charge.gap (f.map U) (f.map V) ≤ W.charge.gap U V := by
  rw [W.charge.gap_map f u]
  exact W.gap_le_gap_right u v e ((Arr.map_le_iff_le_comap v).mp le_rfl)

theorem gap_triangle (u : U ≤ A.full) (v : V ≤ A.full) (z : Z ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut V ≤ W.η.cut Z) :
    W.charge.gap U Z ≤ W.charge.gap U V + W.charge.gap V Z := by
  calc
    _ ≤ W.charge.gap U (V ⊓ Z) :=
      W.gap_le_gap_right u (inf_le_left.trans v)
        (by rw [W.η.cut_infT v z, inf_eq_left.mpr d]; exact e) inf_le_right
    _ = W.charge.gap U V + W.charge.gap (U ⊓ V) Z := by
      unfold Charge.gap
      rw [sub_add_sub_cancel, inf_assoc]
    _ ≤ _ := add_le_add le_rfl (W.gap_le_gap_left v z d inf_le_right)

theorem gap_mul_full (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (U * B.full) (V * B.full) = W.charge.gap U V * W.r B := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup, ← Cut.sup_mul_cut,
    W.charge_mul_full (sup_le u v) b, W.charge_mul_full v b, W.η.cut_sup,
    sup_eq_right.mpr e, add_sub_add_left_eq_sub, sub_mul]

theorem gap_mul_swap (u : U ≤ A.full) (v : V ≤ A.full)
    {P Q : W.C.Cut} (p : P ≤ B.full) (q : Q ≤ B.full) :
    W.charge.gap (U * P) (V * Q) = W.charge.gap (P * U) (Q * V) := by
  rw [← Ob.map_swap_mul u p, ← Ob.map_swap_mul v q,
    W.charge.gap_map _ (by exact Eq.mpr (congrArg (fun x => U * P ≤ x.full) (Ob.src_swap A B)) (Cut.mul_le_full u p)), (A.mono_swap B).comap_map (by exact Eq.mpr (congrArg (fun x => V * Q ≤ x.full) (Ob.src_swap A B)) (Cut.mul_le_full v q))]

theorem gap_full_mul (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (B.full * U) (B.full * V) = W.r B * W.charge.gap U V := by
  rw [W.gap_mul_swap le_rfl le_rfl u v, W.gap_mul_full u v e b, mul_comm]

theorem eta_mul_le {P Q : W.C.Cut} (u : U ≤ A.full) (v : V ≤ A.full)
    (p : P ≤ B.full) (q : Q ≤ B.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut P ≤ W.η.cut Q) :
    W.η.cut (U * P) ≤ W.η.cut (V * Q) := by
  have bound := W.η.cut_le_fullT (Cut.mul_le_full u p)
  apply ((W.η.iso_splitT A B).mono.map_le_map_iff (by exact le_trans bound (Eq.mpr (congrArg (fun x => (W.η.ob (A * B)).full ≤ x.full) (Map.src_split W.η A B)) (le_refl (W.η.ob (A * B)).full)))).mp
  rw [W.η.split_cutT u p, W.η.split_cutT v q]
  exact mul_le_mul' e d

theorem gap_mul_im (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle f.src) :
    W.charge.gap (U * f.im) (V * f.im) ≤ W.charge.gap U V * W.r f.src := by
  have le := W.eta_mul_le u v (le_refl f.src.full) le_rfl e le_rfl
  rw [← W.gap_mul_full u v e b, ← Arr.map_id_mul_full f u, ← Arr.map_id_mul_full f v]
  exact W.gap_map_le (by exact Eq.mpr (congrArg (fun x => U * f.src.full ≤ x.full) (Eq.trans (Arr.src_mul A.id f) (congrArg (fun x => x * f.src) (Ob.src_id A)))) (Cut.mul_le_full u (le_refl f.src.full))) (by exact Eq.mpr (congrArg (fun x => V * f.src.full ≤ x.full) (Eq.trans (Arr.src_mul A.id f) (congrArg (fun x => x * f.src) (Ob.src_id A)))) (Cut.mul_le_full v (le_refl f.src.full))) le
variable {D : W.C.Ob} {p : W.C.Arr}
variable (hp : (Sheet.Arr.On p D B)) (d : W.Bundle D) (ep : p.Epi)
include hp d ep

theorem gap_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (U * Z) (V * Z) ≤ W.charge.gap U V * W.r D := by
  let f := (Sheet.Arr.comp p (D.incl (p.comap Z)))
  have s : f.src = D.sub (p.comap Z) := by simp [f]
  have b : W.Bundle f.src := by rw [s]; exact d.sub _
  have im : f.im = Z := by
    unfold f
    (focus (rewrite [ Arr.im_comp_incl hp.src, ep.map_comap]; rotate_left; exact le_trans z (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hp).right) (le_refl B.full)); try with_reducible rfl))
  rw [← im]
  apply (W.gap_mul_im u v e b).trans
  rw [s]
  exact mul_le_mul_of_nonneg_left (W.r_mono (D.incl_on _) (by exact Ob.mono_incl D (p.comap Z))) (W.gap_nonneg u v e)

theorem gap_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (Z * U) (Z * V) ≤ W.r D * W.charge.gap U V := by
  rw [W.gap_mul_swap z z u v, mul_comm]
  exact W.gap_mul_right hp d ep u v e z

theorem d1_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (U * Z) (V * Z) ≤ W.charge.d1 U V * W.r D := by
  rw [Charge.d1, Charge.d1, add_mul]
  exact add_le_add (W.gap_mul_right hp d ep u v e.le z) (W.gap_mul_right hp d ep v u e.ge z)

theorem d1_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (Z * U) (Z * V) ≤ W.r D * W.charge.d1 U V := by
  rw [Charge.d1, Charge.d1, mul_add]
  exact add_le_add (W.gap_mul_left hp d ep u v e.le z) (W.gap_mul_left hp d ep v u e.ge z)

theorem charge_mul_right (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (U * Z) ≤ W.charge U * W.r D := by
  simpa only [Cut.bot_mul_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_right hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

theorem charge_mul_left (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (Z * U) ≤ W.r D * W.charge U := by
  simpa only [Cut.mul_bot_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_left hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.Domain.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Below
open Conjectures.Bsd.SeedC03.Coh.Rational
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {p q : W.G.Arr}
  {X Y : W.G.Cut} {f g : W.C.Arr}

theorem pair_im_le_graph {S : Sheet} {L M N : S.Ob} {p f g : S.Arr}
    (hp : (Sheet.Arr.On p M N)) (hf : (Sheet.Arr.On f L M)) (hg : (Sheet.Arr.On g L N)) :
    (f.pair g).im ≤ p.graph ↔ (Sheet.Arr.comp p f) = g := by
  constructor
  · intro h
    refine Arr.ext (by exact Eq.trans (Eq.trans (Arr.src_comp p f) (Arr.on_iff.mp hf).left) (Eq.symm (Arr.on_iff.mp hg).left)) (by exact Eq.trans (Eq.trans (Arr.tgt_comp p f) (Arr.on_iff.mp hp).right) (Eq.symm (Arr.on_iff.mp hg).right)) fun x => ?_
    have hx := h ((f.pair g).apply_mem_im x)
    rwa [hf.pair_apply hg, hp.zip_mem_graph (by exact Cut.wt_mem (Arr.apply_mem g x) (Eq.mpr (congrArg (fun x => x.full ≤ N.full) (Arr.on_iff.mp hg).right) (le_refl N.full)))] at hx
  · rintro rfl
    rw [Arr.graph, hp.src]
    have le := Arr.im_comp_le_im (M.id.pair p) f
    (focus (rewrite [Arr.pair_comp, Arr.id_comp] at le; rotate_left; exact (Arr.on_iff.mp hf).right; exact Eq.trans (Ob.src_id M) (Eq.symm (Arr.on_iff.mp hp).left); try with_reducible rfl))
    exact le
namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i

omit [W.Strict] in
theorem on_extension : (Sheet.Arr.On p (W.η.ob A) (W.η.ob B)) := by
  rw [← b.eta]; exact i.on

theorem eta_im_pair :
    W.η.cut ((W.incl C A).pair (W.lift C B p)).im = p.graph := by
  (focus (rewrite [W.η.cut_imT, W.η.arr_pairT, b.eta_incl, i.eta_lift, Arr.graph, i.on.src]; rotate_left; exact Eq.trans (src_incl_bundle W C A) (Eq.symm (src_lift W C B p)); try with_reducible rfl))

theorem rational : W.Rational A B p :=
  ⟨b.right, i.right, b.on_extension i,
    (b.right.plus i.right).reg_of_eq (by exact le_trans (Arr.im_le_full ((W.incl C A).pair (W.lift C B p))) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus A B).full) (Eq.trans (Arr.tgt_pairP (W.incl C A) (W.lift C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C B p).tgt) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (HasPlus.plus A B).full))) (b.eta_im_pair i)⟩

theorem im_pair_le :
    ((W.incl C A).pair (W.lift C B p)).im ≤ W.sat ((Sheet.HasPlus.plus A B)) p.graph :=
  (b.rational i).graph.le_sat (by exact le_trans (Arr.im_le_full ((W.incl C A).pair (W.lift C B p))) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus A B).full) (Eq.trans (Arr.tgt_pairP (W.incl C A) (W.lift C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C B p).tgt) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (HasPlus.plus A B).full))) (b.eta_im_pair i).le

theorem pole_le : W.pole A B p ≤ W.d A - W.d C := by
  rw [pole]
  apply sub_le_sub_left
  have m := b.mono_incl.pair_left (W.lift C B p)
  rw [← W.d_im (by exact Eq.trans (Arr.src_pair (W.incl C A) (W.lift C B p)) (src_incl_bundle W C A)) m]
  exact W.charge_le_deg (by exact le_trans (Arr.im_le_full ((W.incl C A).pair (W.lift C B p))) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus A B).full) (Eq.trans (Arr.tgt_pairP (W.incl C A) (W.lift C B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C B p).tgt) (tgt_incl_bundle W C A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W C B p))))) (le_refl (HasPlus.plus A B).full))) (b.eta_im_pair i)
end Below

theorem Integral.rational (h : W.Integral A B p) : W.Rational A B p :=
  h.left.below.rational h
namespace Rational
variable (h : W.Rational A B p)
include h

theorem fullCut_fst :
    W.FullCut A ((A.fst B).map (W.sat ((Sheet.HasPlus.plus A B)) p.graph)) := by
  have on := h.on
  refine ⟨h.left, by exact le_trans (Arr.map_le_full (A.fst B) (W.sat (HasPlus.plus A B) p.graph)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Ob.tgt_fst A B)) (le_refl A.full)), ?_⟩
  (focus (rewrite [h.graph.eta_map_sat, W.η.arr_fstT, Arr.graph, on.src, ← Arr.im_comp,
    Arr.fst_comp_pairP, Ob.im_id]; rotate_left; exact Ob.tgt_id (W.η.ob A); exact (Arr.on_iff.mp on).right; exact Ob.src_fstP A B; try with_reducible rfl))

theorem below : W.Below (W.domain A B p) A :=
  h.fullCut_fst.below

theorem im_domain :
    (W.incl (W.domain A B p) A).im = (A.fst B).map (W.sat ((Sheet.HasPlus.plus A B)) p.graph) :=
  h.fullCut_fst.im_incl

theorem pair_le (hf : (Sheet.Arr.On f C A)) (hg : (Sheet.Arr.On g C B)) :
    (f.pair g).im ≤ W.sat ((Sheet.HasPlus.plus A B)) p.graph ↔ (Sheet.Arr.comp p (W.η.arr f)) = W.η.arr g := by
  (focus (rewrite [h.graph.le_sat_iff, W.η.cut_imT, W.η.arr_pairT,
    pair_im_le_graph h.on (W.η.arr_on hf) (W.η.arr_on hg)]; rotate_left; exact Eq.trans (Arr.on_iff.mp hf).left (Eq.symm (Arr.on_iff.mp hg).left); exact le_trans (Arr.im_le_full (f.pair g)) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus A B).full) (Eq.trans (Arr.tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (Arr.on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp hg).right)))) (le_refl (HasPlus.plus A B).full)); try with_reducible rfl))

theorem im_fst_inc :
    ((Sheet.Arr.comp (A.fst B) (W.inc ((Sheet.HasPlus.plus A B)) p.graph))).im = (W.incl (W.domain A B p) A).im := by
  rw [Arr.im_comp, h.graph.im_inc, h.im_domain]

theorem mono_fst_inc : ((Sheet.Arr.comp (A.fst B) (W.inc ((Sheet.HasPlus.plus A B)) p.graph))).Mono := by
  apply h.graph.bundle_pre.mono (by exact Eq.trans (Arr.src_comp (A.fst B) (W.inc (HasPlus.plus A B) p.graph)) (src_inc W (HasPlus.plus A B) p.graph))
  apply Arr.mono_of_le
  rw [← Arr.len_im, ← W.η.cut_imT, h.im_fst_inc, h.below.fullCut.eta, Ob.len_full,
    W.η.src_arr, Arr.src_comp, W.src_inc, W.rk_eta, h.graph.r_pre, Arr.len_graph, h.on.src]

theorem pole_eq : W.pole A B p = W.d A - W.d (W.domain A B p) := by
  rw [pole, ← h.graph.d_pre]
  apply congrArg (W.d A - ·)
  rw [← W.d_im (by exact Eq.trans (Arr.src_comp (A.fst B) (W.inc (HasPlus.plus A B) p.graph)) (src_inc W (HasPlus.plus A B) p.graph)) h.mono_fst_inc, h.im_fst_inc, h.below.charge_im]

theorem integral_comp_iff (i : W.Integral C A q) :
    W.Integral C B ((Sheet.Arr.comp p q)) ↔ W.Integral C (W.domain A B p) q := by
  rw [h.below.integral_iff i]
  constructor
  · intro j
    have k := (h.pair_le (W.lift_on C A q) (W.lift_on C B ((Sheet.Arr.comp p q)))).mpr
      (by rw [i.eta_lift, j.eta_lift])
    have le := (A.fst B).map_mono k
    (focus (rewrite [← Arr.im_comp, Arr.fst_comp_pairP, ← h.im_domain] at le; rotate_left; exact tgt_lift W C A q; exact tgt_lift W C B (p.comp q); try with_reducible rfl))
    exact le
  · intro le
    rw [← h.im_fst_inc] at le
    obtain ⟨s,on,sq⟩ := (Arr.exists_comp_eq_iff h.mono_fst_inc (by exact Eq.trans (tgt_lift W C A q) (Eq.symm (Eq.trans (Arr.tgt_comp (A.fst B) (W.inc (HasPlus.plus A B) p.graph)) (Ob.tgt_fst A B))))).mpr le
    let y := (Sheet.Arr.comp (W.inc ((Sheet.HasPlus.plus A B)) p.graph) s)
    have hy : (Sheet.Arr.On y C ((Sheet.HasPlus.plus A B))) := by unfold y; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (W.inc (HasPlus.plus A B) p.graph) s) (Eq.trans (Arr.on_iff.mp on).left (src_lift W C A q)), Eq.trans (Arr.tgt_comp (W.inc (HasPlus.plus A B) p.graph) s) (tgt_inc W (HasPlus.plus A B) p.graph)⟩
    have k : (Sheet.Arr.comp (A.fst B) y) = W.lift C A q := sq
    apply W.integral i.left h.right (i := (Sheet.Arr.comp (A.snd B) y)) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (A.snd B) y) (Eq.trans (Arr.src_comp (W.inc (HasPlus.plus A B) p.graph) s) (Eq.trans (Arr.on_iff.mp on).left (src_lift W C A q))), Eq.trans (Arr.tgt_comp (A.snd B) y) (Ob.tgt_snd A B)⟩)
    symm
    rw [← i.eta_lift, ← k]
    apply (h.pair_le (C := C) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (A.fst B) y) (Eq.trans (Arr.src_comp (W.inc (HasPlus.plus A B) p.graph) s) (Eq.trans (Arr.on_iff.mp on).left (src_lift W C A q))), Eq.trans (Arr.tgt_comp (A.fst B) y) (Ob.tgt_fst A B)⟩) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (A.snd B) y) (Eq.trans (Arr.src_comp (W.inc (HasPlus.plus A B) p.graph) s) (Eq.trans (Arr.on_iff.mp on).left (src_lift W C A q))), Eq.trans (Arr.tgt_comp (A.snd B) y) (Ob.tgt_snd A B)⟩)).mp
    rw [Arr.pair_eta hy.tgt, ← h.graph.im_inc]
    exact Arr.im_comp_le_im ..

theorem integral : W.Integral (W.domain A B p) B p := by
  have on := h.on
  have := (h.integral_comp_iff h.below.toIntegral).mpr (W.integral_id h.below.left)
  rwa [h.below.eta, Arr.comp_id on.src] at this

theorem integral_iff (b : W.Below C A) :
    W.Integral C B p ↔ W.Below C (W.domain A B p) := by
  have on := h.on
  have k := h.integral_comp_iff b.toIntegral
  rw [Arr.comp_id (on.src.trans b.eta.symm)] at k
  exact k.trans ⟨Below.mk, Below.toIntegral⟩

theorem pole_nonneg : 0 ≤ W.pole A B p := by
  rw [h.pole_eq]
  exact sub_nonneg.mpr h.below.d_le

theorem pole_le_iff : W.pole A B p ≤ 0 ↔ W.Integral A B p := by
  rw [h.pole_eq, sub_nonpos, h.integral_iff h.left.below]
  refine ⟨fun le => ?_, Below.d_le⟩
  rw [h.below.eq_of_d le]
  exact h.left.below

theorem pole_zero_iff : W.pole A B p = 0 ↔ W.Integral A B p :=
  ⟨fun e => h.pole_le_iff.mp e.le,
    fun i => le_antisymm (h.pole_le_iff.mpr i) h.pole_nonneg⟩

theorem sat_graph :
    W.sat ((Sheet.HasPlus.plus A B)) p.graph =
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p)).im := by
  apply W.sat_eq_of_le (by exact le_trans (Arr.im_le_full ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p))) (Eq.mpr (congrArg (fun x => x.full ≤ (HasPlus.plus A B).full) (Eq.trans (Arr.tgt_pairP (W.incl (W.domain A B p) A) (W.lift (W.domain A B p) B p)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift (W.domain A B p) B p).tgt) (tgt_incl_bundle W (W.domain A B p) A)) (congrArg (fun x => HasPlus.plus A x) (tgt_lift W (W.domain A B p) B p))))) (le_refl (HasPlus.plus A B).full))) (h.below.eta_im_pair h.integral)
  have eq := h.pole_eq
  rw [pole, sub_right_inj] at eq
  rw [eq]
  exact (W.d_im (by exact Eq.trans (Arr.src_pair (W.incl (W.domain A B p) A) (W.lift (W.domain A B p) B p)) (src_incl_bundle W (W.domain A B p) A)) (h.below.mono_incl.pair_left _)).ge
end Rational

theorem Integral.pole_zero (i : W.Integral A B p) : W.pole A B p = 0 :=
  i.rational.pole_zero_iff.mpr i

theorem Integral.domain_eq (i : W.Integral A B p) : W.domain A B p = A :=
  i.rational.below.antisymm ((i.rational.integral_iff i.left.below).mp i)
namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i

theorem below_domain : W.Below C (W.domain A B p) :=
  ((b.rational i).integral_iff b).mp i

theorem domain_eq_iff :
    W.domain A B p = C ↔ W.d A - W.d C ≤ W.pole A B p := by
  rw [(b.rational i).pole_eq, sub_le_sub_iff_left]
  exact ⟨fun e => (congrArg _ e).le, fun l => ((b.below_domain i).eq_of_d l).symm⟩

theorem domain_eq (s : W.Saturated ((Sheet.HasPlus.plus A B)) ((W.incl C A).pair (W.lift C B p)).im) :
    W.domain A B p = C := by
  rw [b.domain_eq_iff i, pole, s.deg_eq (b.eta_im_pair i),
    W.d_im (show _ = C by exact Eq.trans (Arr.src_pair (W.incl C A) (W.lift C B p)) (src_incl_bundle W C A)) (b.mono_incl.pair_left _)]
end Below

theorem rational_iff :
    W.Rational A B p ↔ ∃ C, W.Below C A ∧ W.Integral C B p :=
  ⟨fun h => ⟨_, h.below, h.integral⟩, fun ⟨_, b, i⟩ => b.rational i⟩
namespace Rational
variable (h : W.Rational A B p)
include h
section
variable (i : W.Integral C A q)
include i

theorem integral_comap_iff (d : W.Below D C) :
    W.Integral D B ((Sheet.Arr.comp p q)) ↔
      (W.incl D C).im ≤ (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  (focus (rewrite [h.integral_comp_iff (i.shrink d), d.integral_between h.below i,
    Arr.map_le_iff_le_comap]; rotate_left; exact le_trans (Arr.im_le_full (W.incl D C)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.lift C A q).src.full) (tgt_incl_bundle W D C)) (congrArg (fun x => C.full ≤ x.full) (src_lift W C A q))) (le_refl C.full)); try with_reducible rfl))

theorem precomp : W.Rational C B ((Sheet.Arr.comp p q)) := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  apply k.below.rational
  rw [h.integral_comap_iff i k.below, k.im_incl]

theorem im_domain_precomp :
    (W.incl (W.domain C B ((Sheet.Arr.comp p q))) C).im =
      (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  have g := h.precomp i
  apply le_antisymm ((h.integral_comap_iff i g.below).mp g.integral)
  rw [← k.im_incl, ← k.below.below_iff g.below, ← g.integral_iff k.below,
    h.integral_comap_iff i k.below, k.im_incl]

theorem pole_precomp :
    W.pole C B ((Sheet.Arr.comp p q)) = W.charge.gap (W.lift C A q).im (W.incl (W.domain A B p) A).im := by
  have g := h.precomp i
  (focus (rewrite [g.pole_eq, ← Arr.map_full (W.src_lift C A q), W.charge.gap_map,
    ← h.im_domain_precomp i, Charge.gap, inf_eq_right.mpr (Below.im_le ..),
    W.charge_full, g.below.charge_im]; rotate_left; exact Eq.mpr (congrArg (fun x => C.full ≤ x.full) (src_lift W C A q)) (le_refl C.full); try with_reducible rfl))

theorem pole_precomp_le : W.pole C B ((Sheet.Arr.comp p q)) ≤ W.pole A B p := by
  rw [h.pole_precomp i, h.pole_eq]
  have le := W.gap_le_gap_left (le_refl A.full) h.below.fullCut.le
    (by rw [h.below.fullCut.eta, W.η.cut_fullT])
    (show (W.lift C A q).im ≤ _ by exact le_trans (Arr.im_le_full (W.lift C A q)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (tgt_lift W C A q)) (le_refl A.full)))
  apply le.trans
  rw [Charge.gap, inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im]
end

theorem extend (b : W.Below A C) : W.Rational C B p :=
  (h.below.trans b).rational h.integral

theorem pole_extend (b : W.Below A C) :
    W.pole C B p ≤ W.pole A B p + (W.d C - W.d A) := by
  rw [h.pole_eq, add_comm, sub_add_sub_cancel]
  exact (h.below.trans b).pole_le h.integral

theorem comp (k : W.Rational C A q) : W.Rational C B ((Sheet.Arr.comp p q)) :=
  (h.precomp k.integral).extend k.below

theorem pole_comp (k : W.Rational C A q) :
    W.pole C B ((Sheet.Arr.comp p q)) ≤ W.pole A B p + W.pole C A q := by
  rw [k.pole_eq]
  exact ((h.precomp k.integral).pole_extend k.below).trans
    (add_le_add (h.pole_precomp_le k.integral) le_rfl)

theorem shrink (b : W.Below C A) : W.Rational C B p := by
  have := h.precomp b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem pole_shrink (b : W.Below C A) :
    W.pole C B p ≤ W.pole A B p := by
  have := h.pole_precomp_le b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem neg : W.Rational A B (-p) :=
  h.below.rational h.integral.neg

private theorem pole_neg_le : W.pole A B (-p) ≤ W.pole A B p :=
  h.pole_eq.symm ▸ h.below.pole_le h.integral.neg

theorem pole_neg : W.pole A B (-p) = W.pole A B p := by
  have e : - -p = p := Arr.ext (by exact Eq.refl (- -p).src) (by exact Eq.refl (- -p).tgt) fun x => by simp
  exact le_antisymm h.pole_neg_le (by simpa only [e] using h.neg.pole_neg_le)

theorem add_integral (k : W.Integral A B q) : W.Rational A B (p + q) :=
  h.below.rational (h.integral.add (k.shrink h.below))

theorem add (k : W.Rational A B q) : W.Rational A B (p + q) :=
  ((h.shrink k.below).add_integral k.integral).extend k.below

theorem pole_add (k : W.Rational A B q) :
    W.pole A B (p + q) ≤ W.pole A B p + W.pole A B q := by
  have g := h.shrink k.below
  have step := (g.add_integral k.integral).pole_extend k.below
  rw [k.pole_eq]
  apply step.trans
  apply add_le_add _ le_rfl
  apply le_trans _ (h.pole_shrink k.below)
  rw [g.pole_eq]
  exact g.below.pole_le (g.integral.add (k.integral.shrink g.below))

theorem sub (k : W.Rational A B q) : W.Rational A B (p - q) :=
  h.add k.neg

theorem pole_sub (k : W.Rational A B q) :
    W.pole A B (p - q) ≤ W.pole A B p + W.pole A B q :=
  (h.pole_add k.neg).trans_eq (by rw [k.pole_neg])
end Rational
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.IntervalIntegral.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
open Conjectures.Bsd.SeedC03.Coh.Integral
open Conjectures.Bsd.SeedC03.Coh.Below
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {i p : W.C.Arr}

variable (W) in
theorem integral_cancel_mono (hd : W.Bundle D)
    (hi : (Sheet.Arr.On i B D)) (hm : i.Mono) (hs : W.Saturated D i.im)
    (ht : f.tgt = W.η.ob B) :
    W.Integral A D ((Sheet.Arr.comp (W.η.arr i) f)) ↔ W.Integral A B f := by
  have hb := hd.of_mono hi hm
  refine ⟨fun h => ?_, fun h => (W.integral_eta hb hd hi).comp h⟩
  obtain ⟨j, hj, he⟩ := h.lift
  have : j.im ≤ i.im := by
    (focus (rewrite [hs.le_iff, W.η.cut_imT, W.η.cut_imT, he]; rotate_left; exact le_trans (Arr.im_le_full j) (Eq.mpr (congrArg (fun x => x.full ≤ D.full) (Arr.on_iff.mp hj).right) (le_refl D.full)); try with_reducible rfl))
    exact Arr.im_comp_le_im ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_comp_eq_iff hm (by exact Eq.trans (Arr.on_iff.mp hj).right (Eq.symm (Arr.on_iff.mp hi).right))).mpr this
  refine W.integral h.left hb (show (Sheet.Arr.On k A B) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.on_iff.mp hk).left (Arr.on_iff.mp hj).left, Eq.trans (Arr.on_iff.mp hk).right (Arr.on_iff.mp hi).left⟩)
    ((W.η.mono_arrT hm).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr k) (congrArg (fun x => W.η.5 x) (Eq.trans (Arr.on_iff.mp hk).right (Arr.on_iff.mp hi).left))) (Eq.symm (Eq.trans (W.η.src_arr i) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hi).left)))) (by exact Eq.trans ht (Eq.symm (Eq.trans (W.η.src_arr i) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hi).left)))) ?_)
  (focus (rewrite [← W.η.arr_compT, hk', he]; rotate_left; exact Eq.trans (Eq.trans (Arr.on_iff.mp hk).right (Arr.on_iff.mp hi).left) (Eq.symm (Arr.on_iff.mp hi).left); try with_reducible rfl))

variable (W) in
theorem integral_cancel_epi (ha : W.Bundle A) (hb : W.Bundle B)
    (hp : (Sheet.Arr.On p A B)) (he : p.Epi) (hs : f.src = W.η.ob B) :
    W.Integral A D ((Sheet.Arr.comp f (W.η.arr p))) ↔ W.Integral B D f := by
  refine ⟨fun h => ?_, fun h => h.comp (W.integral_eta ha hb hp)⟩
  obtain ⟨j, hj, hj'⟩ := h.lift
  have : p.ker ≤ j.ker := by
    (focus (rewrite [(h.right.saturated_ker hj).le_iff, W.η.cut_kerT, W.η.cut_kerT, hj']; rotate_left; exact le_trans (Arr.ker_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp hp).left) (le_refl A.full)); try with_reducible rfl))
    exact Arr.ker_le_ker_comp ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_eq_comp_iff he (by exact Eq.trans (Arr.on_iff.mp hj).left (Eq.symm (Arr.on_iff.mp hp).left))).mpr this
  refine W.integral hb h.right (show (Sheet.Arr.On k B D) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.on_iff.mp hk).left (Arr.on_iff.mp hp).right, Eq.trans (Arr.on_iff.mp hk).right (Arr.on_iff.mp hj).right⟩)
    ((W.η.epi_arrT he).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hp).right)) (Eq.symm (Eq.trans (W.η.src_arr k) (congrArg (fun x => W.η.5 x) (Eq.trans (Arr.on_iff.mp hk).left (Arr.on_iff.mp hp).right))))) (by exact Eq.trans (Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hp).right)) (Eq.symm hs)) ?_)
  (focus (rewrite [← W.η.arr_compT, hk', hj']; rotate_left; exact Eq.trans (Arr.on_iff.mp hp).right (Eq.symm (Eq.trans (Arr.on_iff.mp hk).left (Arr.on_iff.mp hp).right)); try with_reducible rfl))

theorem Integral.reg_map (h : W.Integral A B f) (hx : W.Reg A X) :
    W.Reg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.map h.right hj

theorem Integral.reg_comap (h : W.Integral A B f) (hy : W.Reg B Y) :
    W.Reg A (f.comap Y) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hy.comap h.left hj

theorem Integral.le_deg_map (h : W.Integral A B f) (m : f.Mono) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.le_deg_map hj (h.left.mono hj.src m)

theorem Isom.deg_map (h : W.Isom A B f) (hx : W.Reg A X) :
    W.deg B (f.map X) = W.deg A X :=
  (congrArg (fun g : W.G.Arr => W.deg B (g.map X)) h.eta_lift.symm).trans
    (hx.deg_map_of_iso (W.lift_on ..) h.iso_lift)

theorem Below.host_iff (h : W.Below A B) : W.Host A X ↔ W.Host B X :=
  ⟨fun hx => ⟨h.right, h.eta ▸ hx.le⟩, fun hx => ⟨h.left, h.eta.symm ▸ hx.le⟩⟩

theorem Below.reg_iff (h : W.Below A B) : W.Reg A X ↔ W.Reg B X := by
  constructor
  · intro hx
    have := h.reg_map hx
    rwa [Ob.map_id, inf_of_le_left hx.le] at this
  · intro hx
    have := h.reg_comap hx
    rwa [h.eta, Ob.comap_id, inf_of_le_left hx.le] at this

theorem Below.visible_iff (h : W.Below A B) : W.Visible A X ↔ W.Visible B X := by
  have e : {Y | W.Reg A Y} = {Y | W.Reg B Y} := Set.ext fun _ => h.reg_iff
  exact ⟨fun hx => ⟨h.host_iff.mp hx.toHost, e ▸ hx.mem_closure⟩,
    fun hx => ⟨h.host_iff.mpr hx.toHost, e.symm ▸ hx.mem_closure⟩⟩

theorem Below.deg_le (h : W.Below A B) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B X := by
  have := h.le_deg_map (by exact Arr.Iso.mono (Ob.iso_id (W.η.ob A))) hx
  rwa [Ob.map_id, inf_of_le_left hx.le] at this
variable [W.Strict]
namespace Reg
variable (hx : W.Reg A X)
include hx

theorem integral_incl :
    W.Integral (W.pre A X) A ((W.η.ob A).incl X) :=
  W.integral hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem integral_proj :
    W.Integral A (W.post A X) ((W.η.ob A).proj X) :=
  W.integral hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem lift_incl : W.lift (W.pre A X) A ((W.η.ob A).incl X) = W.inc A X :=
  W.lift_eq hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem lift_proj : W.lift A (W.post A X) ((W.η.ob A).proj X) = W.proj A X :=
  W.lift_eq hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem integral_incl_comp (ht : f.tgt = (W.η.ob A).sub X) :
    W.Integral B A ((Sheet.Arr.comp ((W.η.ob A).incl X) f)) ↔ W.Integral B (W.pre A X) f := by
  rw [← hx.eta_inc]
  exact W.integral_cancel_mono hx.bundle (W.inc_on ..) (by exact mono_inc W A X) hx.saturated_inc
    (ht.trans hx.eta_pre.symm)

theorem integral_comp_proj (hs : f.src = (W.η.ob A).quot X) :
    W.Integral A B ((Sheet.Arr.comp f ((W.η.ob A).proj X))) ↔ W.Integral (W.post A X) B f := by
  rw [← hx.eta_proj]
  exact W.integral_cancel_epi hx.bundle hx.bundle_post (W.proj_on ..)
    (by exact epi_proj W A X) (hs.trans hx.eta_post.symm)
end Reg
namespace Integral
variable (h : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y)
  (le : f.map X ≤ Y)
include h hx hy le

theorem eta_preMap_lift :
    W.η.arr (W.preMap (W.lift A B f) X Y) = f.subMap X Y := by
  rw [W.eta_preMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem eta_postMap_lift :
    W.η.arr (W.postMap (W.lift A B f) X Y) = f.quotMap X Y := by
  rw [W.eta_postMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem subMap : W.Integral (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  W.integral hx.bundle_pre hy.bundle_pre (by exact Arr.on_iff.mpr ⟨Eq.trans (src_preMap W (W.lift A B f) X Y) (congrArg (fun x => W.pre x X) (src_lift W A B f)), Eq.trans (tgt_preMap W (W.lift A B f) X Y) (congrArg (fun x => W.pre x Y) (tgt_lift W A B f))⟩) (h.eta_preMap_lift hx hy le)

theorem lift_subMap :
    W.lift (W.pre A X) (W.pre B Y) (f.subMap X Y) = W.preMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_pre hy.bundle_pre (by exact Arr.on_iff.mpr ⟨Eq.trans (src_preMap W (W.lift A B f) X Y) (congrArg (fun x => W.pre x X) (src_lift W A B f)), Eq.trans (tgt_preMap W (W.lift A B f) X Y) (congrArg (fun x => W.pre x Y) (tgt_lift W A B f))⟩) (h.eta_preMap_lift hx hy le)

theorem quotMap : W.Integral (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  W.integral hx.bundle_post hy.bundle_post (by exact Arr.on_iff.mpr ⟨Eq.trans (src_postMap W (W.lift A B f) X Y) (congrArg (fun x => W.post x X) (src_lift W A B f)), Eq.trans (tgt_postMap W (W.lift A B f) X Y) (congrArg (fun x => W.post x Y) (tgt_lift W A B f))⟩) (h.eta_postMap_lift hx hy le)

theorem lift_quotMap :
    W.lift (W.post A X) (W.post B Y) (f.quotMap X Y) = W.postMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_post hy.bundle_post (by exact Arr.on_iff.mpr ⟨Eq.trans (src_postMap W (W.lift A B f) X Y) (congrArg (fun x => W.post x X) (src_lift W A B f)), Eq.trans (tgt_postMap W (W.lift A B f) X Y) (congrArg (fun x => W.post x Y) (tgt_lift W A B f))⟩) (h.eta_postMap_lift hx hy le)
end Integral
namespace Isom

theorem subMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.pre A X) (W.pre B Y) (f.subMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.subMap hx hy le_rfl).isom (h.iso.subMap rfl)
  rw [hy.d_pre, hx.d_pre, h.deg_map hx]

theorem quotMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.post A X) (W.post B Y) (f.quotMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.quotMap hx hy le_rfl).isom
    (h.iso.quotMap (by rw [h.on.src]; exact hx.le) rfl)
  rw [hy.d_post, hx.d_post, h.deg_map hx, h.d]
end Isom
namespace Below
variable (h : W.Below A B) (hx : W.Reg A X)
include h hx

theorem eta_preMap_incl :
    W.η.arr (W.preMap (W.incl A B) X X) = (W.η.ob (W.pre A X)).id := by
  rw [W.eta_preMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.subMap_id, hx.eta_pre]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem pre : W.Below (W.pre A X) (W.pre B X) :=
  W.below hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by exact Arr.on_iff.mpr ⟨Eq.trans (src_preMap W (W.incl A B) X X) (congrArg (fun x => W.pre x X) (src_incl_bundle W A B)), Eq.trans (tgt_preMap W (W.incl A B) X X) (congrArg (fun x => W.pre x X) (tgt_incl_bundle W A B))⟩) (h.eta_preMap_incl hx)

theorem incl_pre :
    W.incl (W.pre A X) (W.pre B X) = W.preMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by exact Arr.on_iff.mpr ⟨Eq.trans (src_preMap W (W.incl A B) X X) (congrArg (fun x => W.pre x X) (src_incl_bundle W A B)), Eq.trans (tgt_preMap W (W.incl A B) X X) (congrArg (fun x => W.pre x X) (tgt_incl_bundle W A B))⟩) (h.eta_preMap_incl hx)

theorem eta_postMap_incl :
    W.η.arr (W.postMap (W.incl A B) X X) = (W.η.ob (W.post A X)).id := by
  rw [W.eta_postMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.quotMap_id, hx.eta_post]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem post : W.Below (W.post A X) (W.post B X) :=
  W.below hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by exact Arr.on_iff.mpr ⟨Eq.trans (src_postMap W (W.incl A B) X X) (congrArg (fun x => W.post x X) (src_incl_bundle W A B)), Eq.trans (tgt_postMap W (W.incl A B) X X) (congrArg (fun x => W.post x X) (tgt_incl_bundle W A B))⟩) (h.eta_postMap_incl hx)

theorem incl_post :
    W.incl (W.post A X) (W.post B X) = W.postMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by exact Arr.on_iff.mpr ⟨Eq.trans (src_postMap W (W.incl A B) X X) (congrArg (fun x => W.post x X) (src_incl_bundle W A B)), Eq.trans (tgt_postMap W (W.incl A B) X X) (congrArg (fun x => W.post x X) (tgt_incl_bundle W A B))⟩) (h.eta_postMap_incl hx)

theorem deg_diff_le :
    W.deg B X - W.deg A X ≤ W.d B - W.d A := by
  have := (h.post hx).d_le
  rw [hx.d_post, (h.reg_iff.mp hx).d_post] at this
  rw [sub_le_sub_iff, add_comm]
  exact sub_le_sub_iff.mp this
end Below
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.IntAdd.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Integral
open Conjectures.Bsd.SeedC03.Coh.Below
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable (W : Coh) [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

theorem integral_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((Sheet.HasPlus.plus A B)) A ((W.η.ob A).fst (W.η.ob B)) :=
  W.integral (ha.plus hb) ha (by exact on_iff.mpr ⟨src_fstP A B, tgt_fst A B⟩) (W.η.arr_fstT A B)

theorem lift_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((Sheet.HasPlus.plus A B)) A ((W.η.ob A).fst (W.η.ob B)) = A.fst B :=
  W.lift_eq (ha.plus hb) ha (by exact on_iff.mpr ⟨src_fstP A B, tgt_fst A B⟩) (W.η.arr_fstT A B)

theorem integral_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((Sheet.HasPlus.plus A B)) B ((W.η.ob A).snd (W.η.ob B)) :=
  W.integral (ha.plus hb) hb (by exact on_iff.mpr ⟨src_sndP A B, tgt_snd A B⟩) (W.η.arr_sndT A B)

theorem lift_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((Sheet.HasPlus.plus A B)) B ((W.η.ob A).snd (W.η.ob B)) = A.snd B :=
  W.lift_eq (ha.plus hb) hb (by exact on_iff.mpr ⟨src_sndP A B, tgt_snd A B⟩) (W.η.arr_sndT A B)

theorem integral_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A ((Sheet.HasPlus.plus A B)) ((W.η.ob A).inl (W.η.ob B)) :=
  W.integral ha (ha.plus hb) (by exact on_iff.mpr ⟨src_inl A B, tgt_inlP A B⟩) (W.η.arr_inlT A B)

theorem lift_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A ((Sheet.HasPlus.plus A B)) ((W.η.ob A).inl (W.η.ob B)) = A.inl B :=
  W.lift_eq ha (ha.plus hb) (by exact on_iff.mpr ⟨src_inl A B, tgt_inlP A B⟩) (W.η.arr_inlT A B)

theorem integral_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral B ((Sheet.HasPlus.plus A B)) ((W.η.ob A).inr (W.η.ob B)) :=
  W.integral hb (ha.plus hb) (by exact on_iff.mpr ⟨src_inr A B, tgt_inrP A B⟩) (W.η.arr_inrT A B)

theorem lift_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift B ((Sheet.HasPlus.plus A B)) ((W.η.ob A).inr (W.η.ob B)) = A.inr B :=
  W.lift_eq hb (ha.plus hb) (by exact on_iff.mpr ⟨src_inr A B, tgt_inrP A B⟩) (W.η.arr_inrT A B)
variable {W}
namespace Integral

private theorem pair_both (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((Sheet.HasPlus.plus B D)) (f.pair g) ∧
      W.lift A ((Sheet.HasPlus.plus B D)) (f.pair g) = (W.lift A B f).pair (W.lift A D g) := by
  apply W.integral_and_lift h.left (h.right.plus k.right) (by exact on_iff.mpr ⟨Eq.trans (src_pair (W.lift A B f) (W.lift A D g)) (src_lift W A B f), Eq.trans (tgt_pairP (W.lift A B f) (W.lift A D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift A D g).tgt) (tgt_lift W A B f)) (congrArg (fun x => HasPlus.plus B x) (tgt_lift W A D g)))⟩)
  (focus (rewrite [W.η.arr_pair, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A D g)); exact Map.dom_all W.η (W.lift A B f).src; exact Map.dom_all W.η (W.lift A B f).tgt; exact Map.dom_all W.η (W.lift A D g).tgt; try with_reducible rfl))

theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((Sheet.HasPlus.plus B D)) (f.pair g) :=
  (pair_both h k).1

theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A ((Sheet.HasPlus.plus B D)) (f.pair g) = (W.lift A B f).pair (W.lift A D g) :=
  (pair_both h k).2

private theorem copair_both (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((Sheet.HasPlus.plus A C)) B (f.copair g) ∧
      W.lift ((Sheet.HasPlus.plus A C)) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) := by
  apply W.integral_and_lift (h.left.plus k.left) h.right (by exact on_iff.mpr ⟨Eq.trans (src_copairP (W.lift A B f) (W.lift C B g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C B g).src) (src_lift W A B f)) (congrArg (fun x => HasPlus.plus A x) (src_lift W C B g))), Eq.trans (tgt_copair (W.lift A B f) (W.lift C B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_copair, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W C B g)); exact Map.dom_all W.η (W.lift A B f).src; exact Map.dom_all W.η (W.lift C B g).src; exact Map.dom_all W.η (W.lift A B f).tgt; try with_reducible rfl))

theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((Sheet.HasPlus.plus A C)) B (f.copair g) :=
  (copair_both h k).1

theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift ((Sheet.HasPlus.plus A C)) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) :=
  (copair_both h k).2

private theorem plus_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) ∧
      W.lift ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus ((W.lift A B f)) ((W.lift C D g))) := by
  apply W.integral_and_lift (h.left.plus k.left) (h.right.plus k.right) (by exact on_iff.mpr ⟨Eq.trans (src_plusP (W.lift A B f) (W.lift C D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C D g).src) (src_lift W A B f)) (congrArg (fun x => HasPlus.plus A x) (src_lift W C D g))), Eq.trans (tgt_plusP (W.lift A B f) (W.lift C D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (W.lift C D g).tgt) (tgt_lift W A B f)) (congrArg (fun x => HasPlus.plus B x) (tgt_lift W C D g)))⟩)
  (focus (rewrite [W.η.arr_plusP, h.eta_lift, k.eta_lift]; rotate_left; exact Map.dom_all W.η (W.lift A B f).src; exact Map.dom_all W.η (W.lift A B f).tgt; exact Map.dom_all W.η (W.lift C D g).src; exact Map.dom_all W.η (W.lift C D g).tgt; try with_reducible rfl))

theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) :=
  (plus_both h k).1

theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus ((W.lift A B f)) ((W.lift C D g))) :=
  (plus_both h k).2
end Integral

theorem Isom.plus (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) := by
  refine ⟨h.toIntegral.plus k.toIntegral, ?_⟩
  rw [h.lift_plus k.toIntegral]
  exact h.iso_lift.plus k.iso_lift
namespace Below

theorem plus (h : W.Below A B) (k : W.Below C D) : W.Below ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) := by
  refine ⟨?_⟩
  rw [W.η.ob_plusT, ← id_plus_id]
  exact h.toIntegral.plus k.toIntegral

theorem incl_plus (h : W.Below A B) (k : W.Below C D) :
    W.incl ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) = (Sheet.HasPlus.plus (W.incl A B) (W.incl C D)) := by
  rw [Coh.incl, W.η.ob_plusT, ← id_plus_id]
  exact h.lift_plus k.toIntegral
end Below
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Structural.Plus.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Arr.On
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet}
section
variable {X Y Z : C.Ob} {f g : C.Arr}

theorem Arr.ext_zip (hf : (Sheet.Arr.On f ((Sheet.HasPlus.plus X Y)) Z)) (hg : (Sheet.Arr.On g ((Sheet.HasPlus.plus X Y)) Z))
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full, f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine ext (by exact Eq.trans (on_iff.mp hf).left (Eq.symm (on_iff.mp hg).left)) (by exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right)) fun x => ?_
  rw [← apply_id hf.src x, ← apply_id hg.src x, ← zip_fst_sndP]
  exact he _ (by exact Cut.wt_mem (apply_mem (X.fst Y) x) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (tgt_fst X Y)) (le_refl X.full))) _ (by exact Cut.wt_mem (apply_mem (X.snd Y) x) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (tgt_snd X Y)) (le_refl Y.full)))

theorem Ob.zip_eq_zero_iff {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [zip_zero_zero] using zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)
end
namespace Ob
variable (X Y Z : C.Ob)

@[simp] theorem src_plusSwap : (X.plusSwap Y).src = (Sheet.HasPlus.plus X Y) := rfl

@[simp] theorem tgt_plusSwap : (X.plusSwap Y).tgt = (Sheet.HasPlus.plus Y X) := rfl

@[simp] theorem fst_plusSwap : (Sheet.Arr.comp (Y.fst X) (X.plusSwap Y)) = X.snd Y :=
  fst_comp_pairP rfl rfl

@[simp] theorem snd_plusSwap : (Sheet.Arr.comp (Y.snd X) (X.plusSwap Y)) = X.fst Y :=
  snd_comp_pair rfl rfl rfl

@[simp] theorem plusSwap_zip (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  simp [plusSwap, Arr.pair_apply'] <;> rfl

@[simp] theorem plusSwap_inl : (Sheet.Arr.comp (X.plusSwap Y) (X.inl Y)) = Y.inr X := by
  refine Arr.ext rfl rfl fun x => ?_
  simpa [comp_apply] using X.plusSwap_zip Y x 0

@[simp] theorem plusSwap_inr : (Sheet.Arr.comp (X.plusSwap Y) (X.inr Y)) = Y.inl X := by
  refine Arr.ext rfl rfl fun y => ?_
  simpa [comp_apply] using X.plusSwap_zip Y 0 y

@[simp] theorem plusSwap_plusSwap : (Sheet.Arr.comp (Y.plusSwap X) (X.plusSwap Y)) = ((Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext_zip ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_
  intros
  rw [comp_apply, plusSwap_zip, plusSwap_zip, id_zipP]

@[simp] theorem iso_plusSwap : (X.plusSwap Y).Iso :=
  ⟨mono_of_left_inv (X.plusSwap_plusSwap Y), epi_of_right_inv (Y.plusSwap_plusSwap X)⟩

@[simp] theorem inv_plusSwap : (X.plusSwap Y).inv = Y.plusSwap X :=
  (X.iso_plusSwap Y).inv_eq_of_right rfl (Y.plusSwap_plusSwap X)

@[simp] theorem map_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).map (X.box Y U V) = Y.box X V U := by
  simp only [box, map_sup, ← map_comp, plusSwap_inl, plusSwap_inr]
  exact sup_comm ..

@[simp] theorem comap_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).comap (Y.box X V U) = X.box Y U V := by
  rw [← (iso_plusSwap ..).map_inv, inv_plusSwap, map_plusSwap_box]

@[simp] theorem src_plusAssoc : (X.plusAssoc Y Z).src = (Sheet.HasPlus.plus (((Sheet.HasPlus.plus X Y))) Z) := rfl

@[simp] theorem tgt_plusAssoc : (X.plusAssoc Y Z).tgt = (Sheet.HasPlus.plus X ((Sheet.HasPlus.plus Y Z))) := rfl

@[simp] theorem plusAssoc_zip (x y z : C.El) :
    X.plusAssoc Y Z (((Sheet.HasPlus.plus X Y)).zip Z (X.zip Y x y) z) =
      X.zip ((Sheet.HasPlus.plus Y Z)) x (Y.zip Z y z) := by
  simp [plusAssoc, Arr.pair_apply'] <;> rfl

@[simp] theorem iso_plusAssoc : (X.plusAssoc Y Z).Iso := by
  constructor
  · rw [mono_iff, src_plusAssoc]
    intro a ha e
    obtain ⟨b,hb,z,hz,rfl⟩ := exists_zip ha
    obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hb
    rw [plusAssoc_zip, zip_eq_zero_iff hx (zip_memP ..), zip_eq_zero_iff hy hz] at e
    rw [e.1, e.2.1, e.2.2, zip_zero_zero, zip_zero_zero]
  · rw [epi_iff, src_plusAssoc, tgt_plusAssoc]
    intro a ha
    obtain ⟨x,-,b,hb,rfl⟩ := exists_zip ha
    obtain ⟨y,-,z,-,rfl⟩ := exists_zip hb
    exact ⟨_, zip_memP .., plusAssoc_zip ..⟩

@[simp] theorem inv_plusAssoc_zip (x y z : C.El) :
    (X.plusAssoc Y Z).inv (X.zip ((Sheet.HasPlus.plus Y Z)) x (Y.zip Z y z)) =
      ((Sheet.HasPlus.plus X Y)).zip Z (X.zip Y x y) z := by
  rw [← plusAssoc_zip, (iso_plusAssoc ..).inv_apply_apply (zip_memP ..)]

@[simp] theorem map_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).map (((Sheet.HasPlus.plus X Y)).box Z (X.box Y U V) W) =
      X.box ((Sheet.HasPlus.plus Y Z)) U (Y.box Z V W) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_box_iff_exists.mp hb
    rw [plusAssoc_zip]
    exact zip_mem_box_of_mem _ _ hx (zip_mem_box_of_mem _ _ hy hz)
  · intro a ha
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_box_iff_exists.mp hb
    exact ⟨_, zip_mem_box_of_mem _ _ (zip_mem_box_of_mem _ _ hx hy) hz, plusAssoc_zip ..⟩

@[simp] theorem comap_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).comap (X.box ((Sheet.HasPlus.plus Y Z)) U (Y.box Z V W)) =
      ((Sheet.HasPlus.plus X Y)).box Z (X.box Y U V) W := by
  rw [← map_plusAssoc_box, comap_map_of_le]
  · rw [(iso_plusAssoc ..).mono.ker]; exact bot_le
  · exact box_le_full ..
end Ob
namespace Arr.On
variable {X Y Z X' Y' Z' : C.Ob} {f g h : C.Arr}

theorem plusSwap_nat (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y Y')) :
    (Sheet.Arr.comp (X'.plusSwap Y') (((Sheet.HasPlus.plus f g)))) = (Sheet.Arr.comp (((Sheet.HasPlus.plus g f))) (X.plusSwap Y)) := by
  refine Arr.ext_zip (X := X) (Y := Y) (Z := (Sheet.HasPlus.plus Y' X')) (by exact on_iff.mpr ⟨Eq.trans (src_comp (plusSwap X' Y') (HasPlus.plus f g)) (Eq.trans (src_plusP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (on_iff.mp hg).left))), Eq.trans (tgt_comp (plusSwap X' Y') (HasPlus.plus f g)) (tgt_plusSwap X' Y')⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus g f) (plusSwap X Y)) (src_plusSwap X Y), Eq.trans (tgt_comp (HasPlus.plus g f) (plusSwap X Y)) (Eq.trans (tgt_plusP g f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp hg).right) (congrArg (fun x => HasPlus.plus Y' x) (on_iff.mp hf).right)))⟩)
    (fun x _ y _ => ?_)
  rw [comp_apply, hf.plus_zip hg, plusSwap_zip, comp_apply, plusSwap_zip, hg.plus_zip hf]

theorem plusAssoc_nat
    (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y Y')) (hh : (Sheet.Arr.On h Z Z')) :
    (Sheet.Arr.comp (X'.plusAssoc Y' Z') (((Sheet.HasPlus.plus (((Sheet.HasPlus.plus f g))) h)))) = (Sheet.Arr.comp (((Sheet.HasPlus.plus f ((Sheet.HasPlus.plus g h))))) (X.plusAssoc Y Z)) := by
  refine Arr.ext_zip (X := (Sheet.HasPlus.plus X Y)) (Y := Z) (Z := (Sheet.HasPlus.plus X' ((Sheet.HasPlus.plus Y' Z'))))
    (by exact on_iff.mpr ⟨Eq.trans (src_comp (plusAssoc X' Y' Z') (HasPlus.plus (HasPlus.plus f g) h)) (Eq.trans (src_plusP (HasPlus.plus f g) h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.src) (Eq.trans (src_plusP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (on_iff.mp hg).left)))) (congrArg (fun x => HasPlus.plus (HasPlus.plus X Y) x) (on_iff.mp hh).left))), Eq.trans (tgt_comp (plusAssoc X' Y' Z') (HasPlus.plus (HasPlus.plus f g) h)) (tgt_plusAssoc X' Y' Z')⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus f (HasPlus.plus g h)) (plusAssoc X Y Z)) (src_plusAssoc X Y Z), Eq.trans (tgt_comp (HasPlus.plus f (HasPlus.plus g h)) (plusAssoc X Y Z)) (Eq.trans (tgt_plusP f (HasPlus.plus g h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (HasPlus.plus g h).tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus X' x) (Eq.trans (tgt_plusP g h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.tgt) (on_iff.mp hg).right) (congrArg (fun x => HasPlus.plus Y' x) (on_iff.mp hh).right))))))⟩) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rw [comp_apply, (hf.plus hg).plus_zip hh, hf.plus_zip hg, plusAssoc_zip, comp_apply,
    plusAssoc_zip, hf.plus_zip (hg.plus hh), hg.plus_zip hh]

theorem plusSwap_pair (hf : (Sheet.Arr.On f Z X)) (hg : (Sheet.Arr.On g Z Y)) :
    (Sheet.Arr.comp (X.plusSwap Y) (f.pair g)) = g.pair f := by
  refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp (plusSwap X Y) (f.pair g)) (Eq.trans (src_pair f g) (on_iff.mp hf).left)) (Eq.symm (Eq.trans (src_pair g f) (on_iff.mp hg).left))) (by exact Eq.trans (Eq.trans (tgt_comp (plusSwap X Y) (f.pair g)) (tgt_plusSwap X Y)) (Eq.symm (Eq.trans (tgt_pairP g f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp hg).right) (congrArg (fun x => HasPlus.plus Y x) (on_iff.mp hf).right))))) (fun z => ?_)
  rw [comp_apply, hf.pair_apply hg, plusSwap_zip, hg.pair_apply hf]

theorem plusAssoc_pair (hf : (Sheet.Arr.On f X' X)) (hg : (Sheet.Arr.On g X' Y)) (hh : (Sheet.Arr.On h X' Z)) :
    (Sheet.Arr.comp (X.plusAssoc Y Z) ((f.pair g).pair h)) = f.pair (g.pair h) := by
  refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp (plusAssoc X Y Z) ((f.pair g).pair h)) (Eq.trans (src_pair (f.pair g) h) (Eq.trans (src_pair f g) (on_iff.mp hf).left))) (Eq.symm (Eq.trans (src_pair f (g.pair h)) (on_iff.mp hf).left))) (by exact Eq.trans (Eq.trans (tgt_comp (plusAssoc X Y Z) ((f.pair g).pair h)) (tgt_plusAssoc X Y Z)) (Eq.symm (Eq.trans (tgt_pairP f (g.pair h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g.pair h).tgt) (on_iff.mp hf).right) (congrArg (fun x => HasPlus.plus X x) (Eq.trans (tgt_pairP g h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.tgt) (on_iff.mp hg).right) (congrArg (fun x => HasPlus.plus Y x) (on_iff.mp hh).right)))))))) (fun w => ?_)
  rw [comp_apply, (hf.pair hg).pair_apply hh, hf.pair_apply hg, plusAssoc_zip,
    hf.pair_apply (hg.pair hh), hg.pair_apply hh]

theorem copair_plusSwap (hf : (Sheet.Arr.On f X Z)) (hg : (Sheet.Arr.On g Y Z)) :
    (Sheet.Arr.comp (f.copair g) (Y.plusSwap X)) = g.copair f := by
  refine Arr.ext_zip (by exact on_iff.mpr ⟨Eq.trans (src_comp (f.copair g) (plusSwap Y X)) (src_plusSwap Y X), Eq.trans (tgt_comp (f.copair g) (plusSwap Y X)) (Eq.trans (tgt_copair f g) (on_iff.mp hf).right)⟩) (hg.copair hf) (fun y _ x _ => ?_)
  (focus (rewrite [comp_apply, plusSwap_zip, copair_zip, copair_zip, add_comm]; rotate_left; exact (on_iff.mp hg).left; exact (on_iff.mp hf).left; exact Eq.trans (on_iff.mp hg).right (Eq.symm (on_iff.mp hf).right); exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right); try with_reducible rfl))

theorem copair_plusAssoc (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y X')) (hh : (Sheet.Arr.On h Z X')) :
    (Sheet.Arr.comp (f.copair (g.copair h)) (X.plusAssoc Y Z)) = (f.copair g).copair h := by
  refine Arr.ext_zip (by exact on_iff.mpr ⟨Eq.trans (src_comp (f.copair (g.copair h)) (plusAssoc X Y Z)) (src_plusAssoc X Y Z), Eq.trans (tgt_comp (f.copair (g.copair h)) (plusAssoc X Y Z)) (Eq.trans (tgt_copair f (g.copair h)) (on_iff.mp hf).right)⟩) ((hf.copair hg).copair hh) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  (focus (rewrite [comp_apply, plusAssoc_zip, copair_zip, copair_zip, copair_zip, copair_zip, add_assoc]; rotate_left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right); exact Eq.trans (src_copairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.src) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (on_iff.mp hg).left)); exact (on_iff.mp hh).left; exact Eq.trans (Eq.trans (tgt_copair f g) (on_iff.mp hf).right) (Eq.symm (on_iff.mp hh).right); exact (on_iff.mp hg).left; exact (on_iff.mp hh).left; exact Eq.trans (on_iff.mp hg).right (Eq.symm (on_iff.mp hh).right); exact (on_iff.mp hf).left; exact Eq.trans (src_copairP g h) (Eq.trans (congrArg (fun x => HasPlus.plus x h.src) (on_iff.mp hg).left) (congrArg (fun x => HasPlus.plus Y x) (on_iff.mp hh).left)); exact Eq.trans (on_iff.mp hf).right (Eq.symm (Eq.trans (tgt_copair g h) (on_iff.mp hg).right)); try with_reducible rfl))

theorem map_plusSwap_graph (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) :
    (X.plusSwap Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = (Sheet.Arr.comp (f.tgt.id.pair f.inv) f) := by
    (focus (rewrite [pair_comp, id_comp, hi.inv_comp]; rotate_left; exact Eq.refl f.tgt; exact Eq.trans (src_id f.tgt) (Eq.symm (src_inv f)); try with_reducible rfl))
  have hid : (Sheet.Arr.On f.src.id f.src f.src) := by exact on_iff.mpr ⟨src_id f.src, tgt_id f.src⟩
  rw [graph, ← im_comp, plusSwap_pair hid (on_self f), e, im_comp,
    hi.epi.im, map_full (by exact Eq.trans (src_pair f.tgt.id f.inv) (src_id f.tgt)), graph, src_inv]
end Arr.On
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Coh.Rational.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Rational
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}

omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (by exact Arr.on_iff.mpr ⟨src_lift W A B f, tgt_lift W A B f⟩) x y
namespace Rational

private theorem plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom ((Sheet.HasPlus.plus A B)) ((Sheet.HasPlus.plus B A)) ((W.η.ob A).plusSwap (W.η.ob B)) :=
  W.isom (a.plus b) (by exact Arr.on_iff.mpr ⟨Ob.src_plusSwap A B, Ob.tgt_plusSwap A B⟩) (A.iso_plusSwap B)
    (by (focus (rewrite [Ob.plusSwap, Ob.plusSwap, W.η.arr_pairT, W.η.arr_fstT, W.η.arr_sndT]; rotate_left; exact Eq.trans (Ob.src_sndP A B) (Eq.symm (Ob.src_fstP A B)); try with_reducible rfl)))
variable (h : W.Rational A B f)
include h

theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right,h.left,by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp on).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp on).left⟩, ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg ((Sheet.HasPlus.plus B A)) f.inv.graph = W.deg ((Sheet.HasPlus.plus A B)) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem d_domain_inv (i : f.Iso) :
    W.d (W.domain B A f.inv) = W.d (W.domain A B f) := by
  have e := h.pole_inv i
  rw [(h.inv i).pole_eq, h.pole_eq] at e
  linarith

theorem isom_domain (i : f.Iso) :
    W.Isom (W.domain A B f) (W.domain B A f.inv) f := by
  apply Integral.isom _ i (h.d_domain_inv i).le
  rw [← (h.inv i).integral_comp_iff h.integral, i.inv_comp, h.integral.on.src]
  exact h.below.toIntegral

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem le_deg_map (m : f.Mono) (x : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.below.deg_diff_le x', h.integral.le_deg_map m x']

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

theorem d_le (i : f.Iso) : W.d A ≤ W.d B + W.pole A B f := by
  linarith [(h.inv i).pole_nonneg, h.pole_inv i]
section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le

theorem subMap : W.Rational (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  (h.below.pre (h.below.reg_iff.mpr x)).rational
    (h.integral.subMap (h.below.reg_iff.mpr x) y le)

theorem quotMap : W.Rational (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  (h.below.post (h.below.reg_iff.mpr x)).rational
    (h.integral.quotMap (h.below.reg_iff.mpr x) y le)

theorem pole_pre_post :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) +
      W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  have l := (h.below.pre x').pole_le (h.integral.subMap x' y le)
  have r := (h.below.post x').pole_le (h.integral.quotMap x' y le)
  refine (add_le_add l r).trans_eq ?_
  rw [h.pole_eq, x.d_pre, x.d_post, x'.d_pre, x'.d_post]
  ring

theorem pole_subMap :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_right (h.quotMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)

theorem pole_quotMap :
    W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_left (h.subMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)
end

theorem pole_precomp_epi (k : W.Integral C A g) (e : (W.lift C A g).Epi) :
    W.pole C B ((Sheet.Arr.comp f g)) = W.pole A B f := by
  rw [h.pole_precomp k, e.im, W.tgt_lift, Charge.gap,
    inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im, h.pole_eq]

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C ((Sheet.Arr.comp g f)) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

theorem below_domain_postcomp (k : W.Integral B C g) :
    W.Below (W.domain A B f) (W.domain A C ((Sheet.Arr.comp g f))) :=
  h.below.below_domain (k.comp h.integral)

theorem domain_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.domain A C ((Sheet.Arr.comp g f)) = W.domain A B f := by
  refine Eq.symm ((h.below_domain_postcomp k).antisymm ?_)
  have r := k.rational.comp h
  rw [← h.integral_iff r.below,
    ← W.integral_cancel_mono k.right (W.lift_on _ _ g) (k.mono_lift.mpr m) s h.on.tgt,
    k.eta_lift]
  exact r.integral

theorem pole_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.pole A C ((Sheet.Arr.comp g f)) = W.pole A B f := by
  rw [(k.rational.comp h).pole_eq, h.domain_postcomp k m s, h.pole_eq]

theorem pole_postcomp_isom (k : W.Isom B C g) :
    W.pole A C ((Sheet.Arr.comp g f)) = W.pole A B f := by
  apply h.pole_postcomp k.toIntegral k.iso.mono
  rw [k.iso_lift.epi.im, W.tgt_lift]
  exact W.saturated_full C
section
variable (k : W.Rational C D g)
include k

theorem plus : W.Rational ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

theorem domain_plus :
    W.domain ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (W.domain A B f) (W.domain C D g)) := by
  refine Below.antisymm ?_
    ((h.below.plus k.below).below_domain (h.integral.plus k.integral))
  have hf := h.on
  have hg := k.on
  have r := h.plus k
  have l₁ := (W.integral_fst h.right k.right).comp r.integral
  have l₂ := (W.integral_snd h.right k.right).comp r.integral
  (focus (rewrite [Arr.fst_plusP, hf.src, hg.src, h.integral_comp_iff
    ((W.integral_fst h.left k.left).shrink r.below)] at l₁; rotate_left; exact (Arr.on_iff.mp hf).right; exact (Arr.on_iff.mp hg).right; try with_reducible rfl))
  (focus (rewrite [Arr.snd_plusP, hf.src, hg.src, k.integral_comp_iff
    ((W.integral_snd h.left k.left).shrink r.below)] at l₂; rotate_left; exact (Arr.on_iff.mp hf).right; exact (Arr.on_iff.mp hg).right; try with_reducible rfl))
  constructor
  rw [r.below.eta, W.η.ob_plusT, ← Arr.pair_fst_snd_id]
  exact l₁.pair l₂

theorem pole_plus :
    W.pole ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) ((Sheet.HasPlus.plus f g)) = W.pole A B f + W.pole C D g := by
  rw [(h.plus k).pole_eq, h.domain_plus k, W.d_plus, W.d_plus, h.pole_eq, k.pole_eq]
  ring
end

theorem pair (k : W.Rational A D g) : W.Rational A ((Sheet.HasPlus.plus B D)) (f.pair g) := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).precomp (i.pair i)
  rwa [Arr.plus_pair (by exact Eq.trans (Ob.tgt_id (W.η.ob A)) (Eq.symm (Arr.on_iff.mp hf).left)) (by exact Eq.trans (Ob.tgt_id (W.η.ob A)) (Eq.symm (Arr.on_iff.mp hg).left)), Arr.comp_id hf.src, Arr.comp_id hg.src] at r

theorem pole_pair (k : W.Rational A D g) :
    W.pole A ((Sheet.HasPlus.plus B D)) (f.pair g) ≤ W.pole A B f + W.pole A D g := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).pole_precomp_le (i.pair i)
  rwa [Arr.plus_pair (by exact Eq.trans (Ob.tgt_id (W.η.ob A)) (Eq.symm (Arr.on_iff.mp hf).left)) (by exact Eq.trans (Ob.tgt_id (W.η.ob A)) (Eq.symm (Arr.on_iff.mp hg).left)), Arr.comp_id hf.src, Arr.comp_id hg.src, h.pole_plus k] at r

theorem copair (k : W.Rational C B g) : W.Rational ((Sheet.HasPlus.plus A C)) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

theorem pole_copair (k : W.Rational C B g) :
    W.pole ((Sheet.HasPlus.plus A C)) B (f.copair g) ≤ W.pole A B f + W.pole C B g := by
  refine ((h.below.plus k.below).pole_le (h.integral.copair k.integral)).trans_eq ?_
  rw [h.pole_eq, k.pole_eq, W.d_plus, W.d_plus]
  ring

theorem cancel_epi (e : f.Epi) (hs : g.src = W.η.ob B) :
    W.Rational A C ((Sheet.Arr.comp g f)) ↔ W.Rational B C g := by
  refine ⟨fun r => ⟨h.right,r.right,⟨hs,r.on.tgt⟩,?_⟩,fun k => k.comp h⟩
  have k := (h.pair r).reg_im
  have hf := h.on
  (focus (rewrite [Arr.graph, hs, ← Arr.map_full (show _ = W.η.ob B by exact Eq.trans (Arr.src_pair (W.η.ob B).id g) (Ob.src_id (W.η.ob B))), ← hf.tgt, ← e.im,
    ← Arr.im_comp, Arr.pair_comp, Arr.id_comp]; rotate_left; exact Eq.refl f.tgt; exact Eq.trans (Eq.trans (Ob.src_id f.tgt) (Arr.on_iff.mp hf).right) (Eq.symm hs); try with_reducible rfl))
  exact k

theorem cancel_mono (m : f.Mono) (ht : g.tgt = W.η.ob A) :
    W.Rational C B ((Sheet.Arr.comp f g)) ↔ W.Rational C A g := by
  refine ⟨fun r => ?_, h.comp⟩
  have on : (Sheet.Arr.On g (W.η.ob C) (W.η.ob A)) := ⟨r.on.src, ht⟩
  refine ⟨r.left,h.left,on,?_⟩
  have k := ((W.integral_id r.left).rational.plus h).reg_comap r.graph
  have hf := h.on
  have eq : ((Sheet.HasPlus.plus ((W.η.ob C).id) f)).map g.graph = ((Sheet.Arr.comp f g)).graph := by
    (focus (rewrite [Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.graph, Arr.src_comp]; rotate_left; exact Eq.trans (Ob.tgt_id g.src) (Arr.on_iff.mp on).left; exact Eq.trans (Eq.trans (Ob.tgt_id g.src) (Arr.on_iff.mp on).left) (Eq.symm (Ob.src_id (W.η.ob C))); exact Eq.trans (Arr.on_iff.mp on).right (Eq.symm (Arr.on_iff.mp hf).left); try with_reducible rfl))
  have mm : ((Sheet.HasPlus.plus ((W.η.ob C).id) f)).Mono := by exact Arr.Mono.plus (Arr.Iso.mono (Ob.iso_id (W.η.ob C))) m
  rwa [← eq, mm.comap_map (by exact le_trans (Arr.graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (HasPlus.plus (W.η.ob C).id f).src.full) (Eq.trans (congrArg (fun x => x.plus g.tgt) (Arr.on_iff.mp on).left) (congrArg (fun x => (W.η.ob C).plus x) (Arr.on_iff.mp on).right))) (congrArg (fun x => ((W.η.ob C).plus (W.η.ob A)).full ≤ x.full) (Eq.trans (Arr.src_plusP (W.η.ob C).id f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.src) (Ob.src_id (W.η.ob C))) (congrArg (fun x => HasPlus.plus (W.η.ob C) x) (Arr.on_iff.mp hf).left))))) (le_refl ((W.η.ob C).plus (W.η.ob A)).full)))] at k
end Rational
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
