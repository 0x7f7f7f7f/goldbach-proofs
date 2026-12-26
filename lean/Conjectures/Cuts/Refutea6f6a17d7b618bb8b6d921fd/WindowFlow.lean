import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows4
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.DupBlocks
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Replicate

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.Window.Preserve -/
noncomputable section FromC02WindowPreserve

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

open AR Dup Filter Conjectures.Bsd.BookModel.C02

variable {F : Frame} [Copies F] {A T : F}
  {W : Web F} [Lat W] [Blocks W]

private lemma split_stack (K I : Slots)
    {x : K → W (F.box (F.copy I) (F.box A T))} {a : K → web W (F.box (F.copy I) A)}
    (h : ∀ i, SplitRep (x i) (a i)) :
    SplitRep ((W.cell (F.box A T)).stack K I x) (((web W).cell A).stack K I a) :=
  Dup.split_rows K I h

theorem windows_dup [Rich F] (h : W.Windows) : (web W).Windows := by
  intro A a b hab
  let z (T : F) := view b T ⊔ view a T
  refine Cell.Win.of_sim (d := fun T : F => W.cell (F.box A T))
    (fun T => h (view a T) (z T) le_sup_right) ?_
  refine {
    rel := fun x y => ∀ᶠ T in atTop, SplitRep (y T) x
    total := fun {I} x _ _ =>
      ⟨fun T => W.act (F.assoc (F.copy I) A T) (view x T),
        (ev x).mono fun _ hx => hx.split⟩
    uniq := ?_
    bot := fun I => (ev a).mono fun _ e => st I fun _ => e
    top := ?_
    inf := fun hx hy => (hx.and hy).mono fun _ e => e.1.inf e.2
    sup := fun hx hy => (hx.and hy).mono fun _ e => e.1.sup e.2
    stack := ?_
    perm := ?_
    mix := fun I g {_ _} hx => hx.mono fun _ e => e.mix I g
  }
  · intro I x y _ hx hy
    obtain ⟨_, ex, ey⟩ := (hx.and hy).exists
    exact ex.eq ey rfl
  · intro I
    filter_upwards [ev a, ev b] with T ea eb
    have t := eb.sup ea
    rw [sup_eq_left.mpr hab] at t
    exact st I fun _ => t
  · intro K I x y hx
    filter_upwards [eventually_all.mpr hx] with T hT
    exact split_stack K I (x := fun k => y k T) (a := x) hT
  · intro I J p x y hx
    filter_upwards [hx] with T hT
    have t := hT.act (F.perm I J p) (F.id A)
    rw [Frame.par_id A T] at t
    exact t

theorem Windows.sub (h : W.Windows) (s : ∀ A, Set (W A))
    [∀ A, Region.Pointed (s A)] [Subweb s] [∀ A, Region.Lat (s A)]
    [∀ A, Region.Geo (s A)] [∀ A, Region.ShiftClosed (s A)] [Subweb.ArrayClosed s] :
    (W.sub s).Windows := by
  intro A a b hab
  refine Cell.Win.of_injective (e := W.cell A) (fun _ x => x.val)
    (h a.val b.val (Region.le_val.mpr hab)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro I x y e
    exact Region.ext e
  · intro I x y
    exact Subweb.val_inf (W := W) (s := s) (A := F.box (F.copy I) A) x y
  · intro I x y
    exact Subweb.val_sup (W := W) (s := s) (A := F.box (F.copy I) A) x y
  · intro K I x
    rfl
  · intro I J p x
    rfl
  · intro I g x
    exact Subweb.val_mix (W := W) (s := s) (A := A) I g x

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL
open Conjectures.Bsd.BookModel.C02

variable {ι : Type 1} (U : Ultrafilter ι) [Free U]
variable {Fs : ι → Frame} [∀ i, Copies (Fs i)] {W : ∀ i, Web (Fs i)}
variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

theorem windows (h : ∀ i, (W i).Windows) : (web U W).Windows := by
  intro A a b hab
  let rows (I : Slots) : frame U Fs := (frame U Fs).box ((frame U Fs).copy I) A
  have high : UL.Lim (U := U) (fun i => a.rep i ⊔ b.rep i) b := by
    simpa only [sup_eq_right.mpr hab] using a.lim_rep.sup b.lim_rep
  refine Cell.Win.of_sim (d := fun i => (W i).cell (A i))
    (fun i => h i (a.rep i) (a.rep i ⊔ b.rep i) le_sup_left) ?_
  refine {
    rel := fun x y => UL.Lim (U := U) y x
    total := fun x _ _ => ⟨x.rep, x.lim_rep⟩
    uniq := fun hx hy => hx.unique hy
    bot := fun I => lim_stack (U := U) (F := Fs) (W := W) (A := A) I
      (x := fun i _ => a.rep i) (a := fun _ => a) (fun _ => a.lim_rep)
    top := fun I => lim_stack (U := U) (F := Fs) (W := W) (A := A) I
      (x := fun i _ => a.rep i ⊔ b.rep i) (a := fun _ => b) (fun _ => high)
    inf := fun hx hy => hx.inf hy
    sup := fun hx hy => hx.sup hy
    stack := ?_
    perm := ?_
    mix := fun I g {_ _} hx => lim_gmix (U := U) (F := Fs) (W := W) (A := A) I g hx
  }
  · intro K I x z hx
    have hs := lim_stack (U := U) (F := Fs) (W := W) (A := rows I) K
      (a := x) (x := fun i k => z k i) hx
    change UL.Lim (U := U) (fun i => (W i).act ((Fs i).rowsFuse (A i) K I)
      (stack K fun j => z j i)) ((web U W).act ((frame U Fs).rowsFuse A K I) (stack K x))
    unfold Frame.rowsFuse
    rw [assoc_total, inv_total, fuse_total, id_total, par_total, seq_total]
    exact UL.Lim.gact (U := U) (F := Fs) (W := W)
      (A := (frame U Fs).box ((frame U Fs).copy K) (rows I)) (B := rows (K.prod I))
      hs (fun i => (Fs i).rowsFuse (A i) K I)
  · intro I J p x z hx
    change UL.Lim (U := U) (fun i => (W i).act ((Fs i).rowsPerm (A i) I J p) (z i))
      ((web U W).act ((frame U Fs).rowsPerm A I J p) x)
    unfold Frame.rowsPerm
    rw [perm_total, id_total, par_total]
    exact UL.Lim.gact (U := U) (F := Fs) (W := W) (A := rows I) (B := rows J)
      hx (fun i => (Fs i).rowsPerm (A i) I J p)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon

open AR Tra Conjectures.Bsd.BookModel.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]

theorem windows (H : Horizon W) [CopyZero H] (h : W.Windows) : H.web.Windows := by
  intro A a b hab
  have high : Tra.Lim (fun t => a.rep t ⊔ b.rep t) b := by
    simpa only [sup_eq_right.mpr hab] using a.lim_rep.sup b.lim_rep
  refine Cell.Win.of_sim (d := fun _ : ℝ => W.cell A)
    (fun t => h (a.rep t) (a.rep t ⊔ b.rep t) le_sup_left) ?_
  refine {
    rel := fun x y => Tra.Lim y x
    total := fun x _ _ => ⟨x.rep, x.lim_rep⟩
    uniq := fun hx hy => hx.unique hy
    bot := fun I => H.lim_stack (A := A) I
      (x := fun t _ => a.rep t) (a := fun _ => a) (fun _ => a.lim_rep)
    top := fun I => H.lim_stack (A := A) I
      (x := fun t _ => a.rep t ⊔ b.rep t) (a := fun _ => b) (fun _ => high)
    inf := fun hx hy => hx.inf hy
    sup := fun hx hy => hx.sup hy
    stack := fun K I {x z} hx =>
      (H.lim_stack (A := F.box (F.copy I) A) K (a := x) (x := fun t k => z k t) hx).gact
        H (F.rowsFuse A K I)
    perm := fun I J p {_ _} hx => hx.gact H (F.rowsPerm A I J p)
    mix := fun I g {_ _} hx => H.lim_gmix (A := A) I g hx
  }

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon

end
end FromC02WindowPreserve
