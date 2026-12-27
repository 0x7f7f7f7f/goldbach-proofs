import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureC04RfTransport


open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.W28RackMapTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] (f : W.Strong V) [f.toMap.Here], ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), (∀ X, Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ ∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) := by
  classical
  intro W V _ _ P _ _ f _
  letI : RFTransport := ClosureC04RfTransport
  have ho (X : (R W P).Ob) : ∃ Y : (R V P).Ob, rf V Y = f.c.table (rf W X) :=
    ((rack V P).range _).mpr (RFTransport.map f (((rack W P).range (rf W X)).mp ⟨X,rfl⟩))
  choose O hO using ho
  let D (i : SlotV) := mapComp f.c (rVertexStrict W P i)
  have ha (g : (R W P).Arr) : ∃ a : (R V P).Arr, a.On (O g.src) (O g.tgt) ∧
      ∀ i, (rVertexStrict V P i).arr a = (D i).arr g := by
    apply (rack V P).full (X := O g.src) (Y := O g.tgt) (f := fun i => (D i).arr g)
    change (rf V (O g.src)).IsHom (rf V (O g.tgt)) _
    rw [hO,hO]
    refine ⟨fun i => ⟨(D i).src_arr g, (D i).tgt_arr g⟩, ?_⟩
    intro e
    let t := (rack W P).edge e
    have k := t.natural' g (((rack W P).total _).all _) (((rack W P).total _).all _)
    have u := t.on g.src
    have v := t.on g.tgt
    have h := congrArg f.c.arr k
    rw [f.c.arr_comp' _ _ (u.tgt.trans (((rack W P).pt _).src_arr g).symm)
        (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      f.c.arr_comp' _ _ ((((rack W P).pt _).tgt_arr g).trans v.src.symm)
        (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)] at h
    exact h
  choose A ha hb using ha
  have hobj (i : SlotV) (X : (R W P).Ob) : (rVertexStrict V P i).ob (O X) = (D i).ob X :=
    congrArg (fun T : V.C.RF => T.obj i) (hO X)
  refine ⟨{ Dom := fun _ => True
            dom_zero := trivial
            dom_plus := fun _ _ => trivial
            dom_iso := fun _ _ => trivial
            ob := O
            arr := A
            src_arr := fun g => (ha g).src
            tgt_arr := fun g => (ha g).tgt
            arr_id' := ?_
            arr_add' := ?_
            arr_comp' := ?_ }, hO, hb⟩
  · intro X _
    apply (rack V P).faithful (ha X.id).src (ha X.id).tgt
    intro i
    change (rVertexStrict V P i).arr (A X.id) = (rVertexStrict V P i).arr (O X).id
    rw [hb, (D i).arr_id' X (Map.Total.all _), (rVertexStrict V P i).arr_id' _ (Map.Total.all _), hobj]
  · intro g h p _ _
    apply (rack V P).faithful (g := A g + A h) ((ha (g+h)).src.trans (ha g).src.symm)
      ((ha (g+h)).tgt.trans (ha g).tgt.symm)
    intro i
    change (rVertexStrict V P i).arr (A (g+h)) = (rVertexStrict V P i).arr (A g + A h)
    have q : (A g).Par (A h) := ⟨(ha g).src.trans ((congrArg O p.src).trans (ha h).src.symm),
      (ha g).tgt.trans ((congrArg O p.tgt).trans (ha h).tgt.symm)⟩
    rw [hb, (D i).arr_add' _ _ p (Map.Total.all _) (Map.Total.all _),
      (rVertexStrict V P i).arr_add' _ _ q (Map.Total.all _) (Map.Total.all _), hb,hb]
  · intro g h e _ _ _
    apply (rack V P).faithful (g := (A g).comp (A h)) ((ha (g.comp h)).src.trans (ha h).src.symm)
      ((ha (g.comp h)).tgt.trans (ha g).tgt.symm)
    intro i
    change (rVertexStrict V P i).arr (A (g.comp h)) = (rVertexStrict V P i).arr ((A g).comp (A h))
    have q := (ha h).tgt.trans ((congrArg O e).trans (ha g).src.symm)
    rw [hb, (D i).arr_comp' _ _ e (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      (rVertexStrict V P i).arr_comp' _ _ q (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),hb,hb]
