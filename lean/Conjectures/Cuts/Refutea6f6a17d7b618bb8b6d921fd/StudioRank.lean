import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Quasi
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.TagTuple
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.RankCharge
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Rendering

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.StudioRank -/
noncomputable section FromExtraStudioRank

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Carpet.Render

open Sheet Sheet.Map Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {C D G : Sheet}

private theorem spansAfter (j : C.Map D) [j.Spans]
    (k : D.Map G) [k.Total] [k.PP] [k.EssSurj] : (k.comp j).Spans where
  presents X := by
    obtain ⟨l, rfl⟩ := EssSurj.ess_surj (F := k) X
    obtain ⟨Z, hz, A, i, p, ion, im, pon, pe⟩ := j.presents l.src
    exact ⟨Z, ⟨hz, k.dom_all _⟩, k.ob A, k.arr i, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp l.iso (k.arr p)),
      k.arr_on ion, k.mono_arr im (k.dom_all _) (k.dom_all _),
      l.iso_on.comp (k.arr_on pon),
      l.isIso.epi.comp (k.epi_arr pe (k.dom_all _) (k.dom_all _))
        ((k.arr_on pon).tgt.trans l.iso_on.src.symm)⟩

def viaDisplay
    [C.Tensor] [C.Rectangle] [C.PureRects] [C.Length]
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (F : P.toSeed.Display C) (sim : F.Simulation)
    (z : F.obj S.zero = 0) (t : P.Realizes F) (r : P.PreservesLen F)
    (j : C.Map G) [j.Total] [j.PP] [j.Sym] [j.Rect] [j.Embeds]
    [j.LengthPreserving] : P.Render G := by
  have transport_id {A B : S.Obj} (e : A = B) :
      F.arr (S.transport e) = (F.obj A).id := by
    subst B
    exact F.arr_id A
  let L (A) := {l : j.Link // F.obj A = l.src}
  have on {A B} (l : L A) (m : L B) (f : S.Hom A B) :
      (Conjectures.Bsd.SeedC03.Sheet.Arr.On (F.arr f) l.val.src m.val.src) := by
    rw [← l.property, ← m.property]
    exact F.arr_on f
  have le {A} (x : P.Cut A) : F.cut x ≤ (F.obj A).full := by
    rw [← F.cut_top, sim.cut_le]
    exact le_top
  have le' {A} (l : L A) (x : P.Cut A) : F.cut x ≤ l.val.src.full := by
    rw [← l.property]
    exact le x
  exact {
    Link := L
    ob := fun l => l.val.tgt
    arr := fun l m f => l.val.arr m.val (F.arr f)
    cut := fun l x => l.val.cut (F.cut x)
    pick := fun A => ⟨j.link (F.obj A), (j.src_link (j.dom_all _)).symm⟩
    zero := ⟨0, z⟩
    one := ⟨1, t.obj_one⟩
    plus := fun l m => ⟨(Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus l.val m.val), by
      rw [sim.obj_plus, Link.src_plus, ← l.property, ← m.property]⟩
    mul := fun l m => ⟨l.val * m.val, by
      rw [t.obj_mul, Link.src_mul, ← l.property, ← m.property]⟩

    ob_zero := rfl
    ob_one := rfl
    ob_plus := fun _ _ => rfl
    ob_mul := fun _ _ => rfl
    ext_link := fun {A} {l m} h => by
      rw [F.arr_id, Link.arr_id_cmp _ _ l.property] at h
      exact Subtype.ext (Link.eq_of_cmp (l.property.symm.trans m.property) h)
    lift_iso := fun {A} l g i s => by
      rw [F.arr_id]
      have h : (F.obj A).id.src = l.val.src := l.property
      exact ⟨⟨l.val.step (F.obj A).id g,
        (Link.src_step _ h s (Ob.iso_id _) i).symm⟩,
        Link.arr_step _ h s (Ob.iso_id _) i⟩

    arr_on := fun _ _ _ => Link.arr_on ..
    arr_id := fun l => by rw [F.arr_id, Link.arr_id_of _ l.property]
    arr_comp := fun m l n g f => by
      rw [F.arr_comp, Link.arr_comp _ _ _ (on l m f) (on m n g)]
    arr_add := fun l m f g => by
      rw [F.arr_add, Link.arr_add _ _ (on l m f) (on l m g)]
    arr_inl := fun l m => by
      rw [sim.arr_inl]
      exact Link.arr_inl_of _ _ l.property m.property
    arr_inr := fun l m => by
      rw [sim.arr_inr]
      exact Link.arr_inr_of _ _ l.property m.property
    arr_tensor := fun l m n p f g => by
      rw [t.arr_tensor]
      exact Link.arr_mul _ _ _ _ (on l n f) (on m p g)
    arr_braid := fun l m => by
      rw [t.arr_braid]
      exact Link.arr_swap_of _ _ l.property m.property
    coherence_one_mul := fun l => by
      dsimp only
      rw [transport_id, one_mul, one_mul, Link.arr_id_of _ l.property]
    coherence_mul_one := fun l => by
      dsimp only
      rw [transport_id, mul_one, mul_one, Link.arr_id_of _ l.property]
    coherence_mul_assoc := fun l m n => by
      dsimp only
      rw [transport_id, ← mul_assoc, t.obj_mul, t.obj_mul, ← Link.tgt_mul, ← Link.tgt_mul]
      apply Link.arr_id_of
      rw [Link.src_mul, Link.src_mul, ← l.property, ← m.property, ← n.property]

    cut_top := fun l => by rw [F.cut_top, Link.cut_full_of _ l.property]
    cut_le_cut := fun l x y => by rw [Link.cut_le_cut _ (le' l x), sim.cut_le]
    cut_surj := fun l _ h => by
      obtain ⟨U, hu, rfl⟩ := l.val.cut_surj h
      rw [← l.property] at hu
      obtain ⟨x, rfl⟩ := sim.cut_surj hu
      exact ⟨x, rfl⟩
    len_cut := fun l x => by rw [Link.len_cut _ (le' l x), r]
    cut_map := fun l m f x => by rw [F.cut_map, Link.cut_map _ _ _ (on l m f)]
    cut_box := fun l m x y => by
      rw [box, F.cut_inf, left, F.cut_map, t.arr_braid, t.cut_right, t.cut_right,
        map_swap_mul (le y) le_rfl, Cut.exchange (le x) (le y)]
      exact Link.cut_mul _ _ (le' l x) (le' m y) }

private theorem taggedStrictZero (D : Sheet) [D.Ab] [D.Tensor] :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Tag) (_ : G.StrictZero)
      (k : G.Map D) (_ : k.Total) (_ : k.PP) (_ : k.Sym), k.IsEquiv := by
  obtain ⟨E, _, _, _, u, _, _, _, _⟩ := Sheet.exists_tagged D
  obtain ⟨G, ga, gt, tag, gz, v, _, _, _, _⟩ := Sheet.exists_tagged_strictZero E
  exact ⟨G, ga, gt, tag, gz, u.comp v,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem exists_render_of_simulation (hs : P.HasSimulation) :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Biexact)
      (_ : G.Rectangle) (_ : G.Tag) (_ : G.StrictZero)
      (_ : G.Length) (_ : G.Complete) (_ : G.ProductLength), Nonempty (P.Render G) := by
  obtain ⟨C, _, _, _, F, h, _, _, sim, z, t, r⟩ := hs
  obtain ⟨D, _, _, _, _, j, _, _, _, _, _, -, -, _, -, -, bi⟩ := Sheet.Abel.tensor C
  have := bi h
  obtain ⟨G, ga, gt, tag, gz, k, _, _, _, _⟩ := taggedStrictZero D
  let gr := k.liftRectangle
  have : k.Rect := k.liftRect
  have gb := k.reflect_biexact
  have := spansAfter j k.quasi
  obtain ⟨gl, _⟩ := Sheet.Abel.length (k.quasi.comp j)
  exact ⟨G, ga, gt, gb, gr, tag, gz, gl,
    Sheet.Abel.complete (k.quasi.comp j),
    Sheet.Abel.product_length (k.quasi.comp j),
    ⟨viaDisplay F sim z t r (k.quasi.comp j)⟩⟩

end Conjectures.Bsd.SeedC03.Carpet.Render

end
end
end FromExtraStudioRank
