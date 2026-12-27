import Conjectures.Bsd.PortNeutralUnitary.A55

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.Structural.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet} {F : C.Map D} {X Y Z : C.Ob}
namespace Link

theorem arr_plusSwap (l m : F.Link) :
    ((Sheet.HasPlus.plus l m)).arr ((Sheet.HasPlus.plus m l)) (l.src.plusSwap m.src) = l.tgt.plusSwap m.tgt := by
  (focus (rewrite [plusSwap, arr_pair, arr_snd, arr_fst, plusSwap]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_sndP l.src m.src) (Eq.symm (src_plusP l m)), tgt_snd l.src m.src⟩; exact on_iff.mpr ⟨Eq.trans (src_fstP l.src m.src) (Eq.symm (src_plusP l m)), tgt_fst l.src m.src⟩; try with_reducible rfl))

theorem arr_plusAssoc (l m n : F.Link) :
    ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus l m))) n)).arr ((Sheet.HasPlus.plus l (((Sheet.HasPlus.plus m n))))) (l.src.plusAssoc m.src n.src) =
      l.tgt.plusAssoc m.tgt n.tgt := by
  (focus (rewrite [plusAssoc, arr_pair, arr_pair, arr_comp _ ((Sheet.HasPlus.plus l m)), arr_comp _ ((Sheet.HasPlus.plus l m)), arr_fst, arr_fst_of, arr_snd, arr_snd_of, tgt_plusP, plusAssoc]; rotate_left; exact Eq.refl (HasPlus.plus l.src m.src); exact Eq.refl n.src; exact Eq.refl (HasPlus.plus l.src m.src); exact Eq.refl n.src; exact on_iff.mpr ⟨Eq.trans (src_fstP (HasPlus.plus l.src m.src) n.src) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), Eq.trans (tgt_fst (HasPlus.plus l.src m.src) n.src) (Eq.symm (src_plusP l m))⟩; exact on_iff.mpr ⟨Eq.trans (src_sndP l.src m.src) (Eq.symm (src_plusP l m)), tgt_snd l.src m.src⟩; exact on_iff.mpr ⟨Eq.trans (src_fstP (HasPlus.plus l.src m.src) n.src) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), Eq.trans (tgt_fst (HasPlus.plus l.src m.src) n.src) (Eq.symm (src_plusP l m))⟩; exact on_iff.mpr ⟨Eq.trans (src_fstP l.src m.src) (Eq.symm (src_plusP l m)), tgt_fst l.src m.src⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (l.src.snd m.src) ((HasPlus.plus l.src m.src).fst n.src)) (src_fstP (HasPlus.plus l.src m.src) n.src)) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), Eq.trans (Arr.tgt_comp (l.src.snd m.src) ((HasPlus.plus l.src m.src).fst n.src)) (tgt_snd l.src m.src)⟩; exact on_iff.mpr ⟨Eq.trans (src_sndP (HasPlus.plus l.src m.src) n.src) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), tgt_snd (HasPlus.plus l.src m.src) n.src⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (l.src.fst m.src) ((HasPlus.plus l.src m.src).fst n.src)) (src_fstP (HasPlus.plus l.src m.src) n.src)) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), Eq.trans (Arr.tgt_comp (l.src.fst m.src) ((HasPlus.plus l.src m.src).fst n.src)) (tgt_fst l.src m.src)⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_pair ((l.src.snd m.src).comp ((HasPlus.plus l.src m.src).fst n.src)) ((HasPlus.plus l.src m.src).snd n.src)) (Eq.trans (Arr.src_comp (l.src.snd m.src) ((HasPlus.plus l.src m.src).fst n.src)) (src_fstP (HasPlus.plus l.src m.src) n.src))) (Eq.symm (Eq.trans (src_plusP (HasPlus.plus l m) n) (congrArg (fun x => HasPlus.plus x n.src) (src_plusP l m)))), Eq.trans (Eq.trans (tgt_pairP ((l.src.snd m.src).comp ((HasPlus.plus l.src m.src).fst n.src)) ((HasPlus.plus l.src m.src).snd n.src)) (Eq.trans (congrArg (fun x => HasPlus.plus x ((HasPlus.plus l.src m.src).snd n.src).tgt) (Eq.trans (Arr.tgt_comp (l.src.snd m.src) ((HasPlus.plus l.src m.src).fst n.src)) (tgt_snd l.src m.src))) (congrArg (fun x => HasPlus.plus m.src x) (tgt_snd (HasPlus.plus l.src m.src) n.src)))) (Eq.symm (src_plusP m n))⟩; try with_reducible rfl))

theorem arr_plusSwap_of (l m : F.Link) (x : X = l.src) (y : Y = m.src) :
    ((Sheet.HasPlus.plus l m)).arr ((Sheet.HasPlus.plus m l)) (X.plusSwap Y) = l.tgt.plusSwap m.tgt := by
  rw [x, y, arr_plusSwap]

theorem arr_plusAssoc_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus l m))) n)).arr ((Sheet.HasPlus.plus l (((Sheet.HasPlus.plus m n))))) (X.plusAssoc Y Z) =
      l.tgt.plusAssoc m.tgt n.tgt := by
  rw [x, y, z, arr_plusAssoc]
variable [C.Tensor] [D.Tensor] [F.Sym]

theorem arr_plusMul (l m n : F.Link) :
    (((Sheet.HasPlus.plus l m)) * n).arr ((Sheet.HasPlus.plus (l * n) (m * n))) (l.src.plusMul m.src n.src) =
      l.tgt.plusMul m.tgt n.tgt := by
  (focus (rewrite [plusMul, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, plusMul]; rotate_left; exact on_iff.mpr ⟨Eq.trans (src_sndP l.src m.src) (Eq.symm (src_plusP l m)), tgt_snd l.src m.src⟩; exact on_iff.mpr ⟨src_id n.src, tgt_id n.src⟩; exact on_iff.mpr ⟨Eq.trans (src_fstP l.src m.src) (Eq.symm (src_plusP l m)), tgt_fst l.src m.src⟩; exact on_iff.mpr ⟨src_id n.src, tgt_id n.src⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (l.src.fst m.src) n.src.id) (Eq.trans (congrArg (fun x => x * n.src.id.src) (src_fstP l.src m.src)) (congrArg (fun x => HasPlus.plus l.src m.src * x) (src_id n.src)))) (Eq.symm (Eq.trans (src_mul (HasPlus.plus l m) n) (congrArg (fun x => x * n.src) (src_plusP l m)))), Eq.trans (Eq.trans (Arr.tgt_mul (l.src.fst m.src) n.src.id) (Eq.trans (congrArg (fun x => x * n.src.id.tgt) (tgt_fst l.src m.src)) (congrArg (fun x => l.src * x) (tgt_id n.src)))) (Eq.symm (src_mul l n))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (l.src.snd m.src) n.src.id) (Eq.trans (congrArg (fun x => x * n.src.id.src) (src_sndP l.src m.src)) (congrArg (fun x => HasPlus.plus l.src m.src * x) (src_id n.src)))) (Eq.symm (Eq.trans (src_mul (HasPlus.plus l m) n) (congrArg (fun x => x * n.src) (src_plusP l m)))), Eq.trans (Eq.trans (Arr.tgt_mul (l.src.snd m.src) n.src.id) (Eq.trans (congrArg (fun x => x * n.src.id.tgt) (tgt_snd l.src m.src)) (congrArg (fun x => m.src * x) (tgt_id n.src)))) (Eq.symm (src_mul m n))⟩; try with_reducible rfl))

theorem arr_plusMul_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    (((Sheet.HasPlus.plus l m)) * n).arr ((Sheet.HasPlus.plus (l * n) (m * n))) (X.plusMul Y Z) =
      l.tgt.plusMul m.tgt n.tgt := by
  rw [x, y, z, arr_plusMul]

theorem arr_mulPlus (l m n : F.Link) :
    (l * ((Sheet.HasPlus.plus m n))).arr ((Sheet.HasPlus.plus (l * m) (l * n))) (l.src.mulPlus m.src n.src) =
      l.tgt.mulPlus m.tgt n.tgt := by
  (focus (rewrite [mulPlus, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, mulPlus]; rotate_left; exact on_iff.mpr ⟨src_id l.src, tgt_id l.src⟩; exact on_iff.mpr ⟨Eq.trans (src_sndP m.src n.src) (Eq.symm (src_plusP m n)), tgt_snd m.src n.src⟩; exact on_iff.mpr ⟨src_id l.src, tgt_id l.src⟩; exact on_iff.mpr ⟨Eq.trans (src_fstP m.src n.src) (Eq.symm (src_plusP m n)), tgt_fst m.src n.src⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul l.src.id (m.src.fst n.src)) (Eq.trans (congrArg (fun x => x * (m.src.fst n.src).src) (src_id l.src)) (congrArg (fun x => l.src * x) (src_fstP m.src n.src)))) (Eq.symm (Eq.trans (src_mul l (HasPlus.plus m n)) (congrArg (fun x => l.src * x) (src_plusP m n)))), Eq.trans (Eq.trans (Arr.tgt_mul l.src.id (m.src.fst n.src)) (Eq.trans (congrArg (fun x => x * (m.src.fst n.src).tgt) (tgt_id l.src)) (congrArg (fun x => l.src * x) (tgt_fst m.src n.src)))) (Eq.symm (src_mul l m))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul l.src.id (m.src.snd n.src)) (Eq.trans (congrArg (fun x => x * (m.src.snd n.src).src) (src_id l.src)) (congrArg (fun x => l.src * x) (src_sndP m.src n.src)))) (Eq.symm (Eq.trans (src_mul l (HasPlus.plus m n)) (congrArg (fun x => l.src * x) (src_plusP m n)))), Eq.trans (Eq.trans (Arr.tgt_mul l.src.id (m.src.snd n.src)) (Eq.trans (congrArg (fun x => x * (m.src.snd n.src).tgt) (tgt_id l.src)) (congrArg (fun x => l.src * x) (tgt_snd m.src n.src)))) (Eq.symm (src_mul l n))⟩; try with_reducible rfl))

theorem arr_mulPlus_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    (l * ((Sheet.HasPlus.plus m n))).arr ((Sheet.HasPlus.plus (l * m) (l * n))) (X.mulPlus Y Z) =
      l.tgt.mulPlus m.tgt n.tgt := by
  rw [x, y, z, arr_mulPlus]
end Link
variable (F) [F.StrictAdd]

theorem arr_plusSwap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.plusSwap Y) = (F.ob X).plusSwap (F.ob Y) := by
  (focus (rewrite [plusSwap, arr_pair, arr_snd, arr_fst, plusSwap]; rotate_left; exact d; exact e; exact d; exact e; exact Eq.trans (src_sndP X Y) (Eq.symm (src_fstP X Y)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_sndP X Y)) (F.dom_plus d e); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_snd X Y)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst X Y)) d; try with_reducible rfl))

theorem arr_plusAssoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusAssoc Y Z) = (F.ob X).plusAssoc (F.ob Y) (F.ob Z) := by
  (focus (rewrite [plusAssoc, arr_pair, arr_pair, arr_comp, arr_comp, arr_fst, arr_fst, arr_snd, arr_snd, ob_plus, plusAssoc]; rotate_left; exact d; exact e; exact F.dom_plus d e; exact k; exact d; exact e; exact F.dom_plus d e; exact k; exact d; exact e; exact Eq.trans (tgt_fst (HasPlus.plus X Y) Z) (Eq.symm (src_sndP X Y)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_fstP (HasPlus.plus X Y) Z)) (F.dom_plus (F.dom_plus d e) k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst (HasPlus.plus X Y) Z)) (F.dom_plus d e); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_snd X Y)) e; exact Eq.trans (tgt_fst (HasPlus.plus X Y) Z) (Eq.symm (src_fstP X Y)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_fstP (HasPlus.plus X Y) Z)) (F.dom_plus (F.dom_plus d e) k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst (HasPlus.plus X Y) Z)) (F.dom_plus d e); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst X Y)) d; exact Eq.trans (Eq.trans (src_comp (X.snd Y) ((HasPlus.plus X Y).fst Z)) (src_fstP (HasPlus.plus X Y) Z)) (Eq.symm (src_sndP (HasPlus.plus X Y) Z)); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_comp (X.snd Y) ((HasPlus.plus X Y).fst Z)) (src_fstP (HasPlus.plus X Y) Z))) (F.dom_plus (F.dom_plus d e) k); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_comp (X.snd Y) ((HasPlus.plus X Y).fst Z)) (tgt_snd X Y))) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_snd (HasPlus.plus X Y) Z)) k; exact Eq.trans (Eq.trans (src_comp (X.fst Y) ((HasPlus.plus X Y).fst Z)) (src_fstP (HasPlus.plus X Y) Z)) (Eq.symm (Eq.trans (src_pair ((X.snd Y).comp ((HasPlus.plus X Y).fst Z)) ((HasPlus.plus X Y).snd Z)) (Eq.trans (src_comp (X.snd Y) ((HasPlus.plus X Y).fst Z)) (src_fstP (HasPlus.plus X Y) Z)))); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_comp (X.fst Y) ((HasPlus.plus X Y).fst Z)) (src_fstP (HasPlus.plus X Y) Z))) (F.dom_plus (F.dom_plus d e) k); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_comp (X.fst Y) ((HasPlus.plus X Y).fst Z)) (tgt_fst X Y))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_pairP ((X.snd Y).comp ((HasPlus.plus X Y).fst Z)) ((HasPlus.plus X Y).snd Z)) (Eq.trans (congrArg (fun x => HasPlus.plus x ((HasPlus.plus X Y).snd Z).tgt) (Eq.trans (tgt_comp (X.snd Y) ((HasPlus.plus X Y).fst Z)) (tgt_snd X Y))) (congrArg (fun x => HasPlus.plus Y x) (tgt_snd (HasPlus.plus X Y) Z))))) (F.dom_plus e k); try with_reducible rfl))
variable [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul]

theorem arr_plusMul (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusMul Y Z) = (F.ob X).plusMul (F.ob Y) (F.ob Z) := by
  (focus (rewrite [plusMul, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, plusMul]; rotate_left; exact k; exact d; exact e; exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_sndP X Y)) (F.dom_plus d e); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_snd X Y)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id Z)) k; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id Z)) k; exact Eq.mpr (congrArg (fun x => F.1 x) (src_fstP X Y)) (F.dom_plus d e); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst X Y)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id Z)) k; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id Z)) k; exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))) (dom_mul F (F.dom_plus d e) k); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))))) (dom_mul F d k); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))))) (dom_mul F e k); try with_reducible rfl))

theorem arr_mulPlus (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.mulPlus Y Z) = (F.ob X).mulPlus (F.ob Y) (F.ob Z) := by
  (focus (rewrite [mulPlus, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, mulPlus]; rotate_left; exact d; exact e; exact k; exact e; exact k; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_sndP Y Z)) (F.dom_plus e k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_snd Y Z)) k; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_fstP Y Z)) (F.dom_plus e k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_fst Y Z)) e; exact Eq.trans (Eq.trans (src_mul X.id (Y.fst Z)) (Eq.trans (congrArg (fun x => x * (Y.fst Z).src) (src_id X)) (congrArg (fun x => X * x) (src_fstP Y Z)))) (Eq.symm (Eq.trans (src_mul X.id (Y.snd Z)) (Eq.trans (congrArg (fun x => x * (Y.snd Z).src) (src_id X)) (congrArg (fun x => X * x) (src_sndP Y Z))))); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_mul X.id (Y.fst Z)) (Eq.trans (congrArg (fun x => x * (Y.fst Z).src) (src_id X)) (congrArg (fun x => X * x) (src_fstP Y Z))))) (dom_mul F d (F.dom_plus e k)); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_mul X.id (Y.fst Z)) (Eq.trans (congrArg (fun x => x * (Y.fst Z).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_fst Y Z))))) (dom_mul F d e); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_mul X.id (Y.snd Z)) (Eq.trans (congrArg (fun x => x * (Y.snd Z).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_snd Y Z))))) (dom_mul F d k); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Envelope.ChartTheory.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Ob Sheet.Arr
section
variable {W : Coh} {A B : W.C.Ob} {U U' V V' : W.C.Cut}

theorem Saturated.strips (h : W.Saturated A U) (k : W.Saturated B V)
    (h' : W.Saturated A U') (k' : W.Saturated B V') (hu : U' ≤ U) (kv : V' ≤ V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U' * V ⊔ U * V') :=
  h'.bend h hu k' k kv a b
variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem Reg.sat_strips (x : W.Reg A X) (y : W.Reg B Y)
    (x' : W.Reg A X') (y' : W.Reg B Y') (hx : X' ≤ X) (hy : Y' ≤ Y) :
    W.sat (A * B) (X' * Y ⊔ X * Y') =
      W.sat (A * B) (X' * Y) ⊔ W.sat (A * B) (X * Y') := by
  rw [x'.sat_mul y, x.sat_mul y']
  exact x'.sat_bend x hx y' y hy

theorem Reg.strips (x : W.Reg A X) (y : W.Reg B Y)
    (x' : W.Reg A X') (y' : W.Reg B Y') (hx : X' ≤ X) (hy : Y' ≤ Y) :
    W.deg (A * B) (X' * Y') + W.deg (A * B) (X' * Y ⊔ X * Y') =
      W.deg (A * B) (X' * Y) + W.deg (A * B) (X * Y') := by
  rw [x'.deg_bend x hx y' y hy, add_comm, sub_add_cancel]
end
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {g : W.G.Arr}

def tautological :
    Envelope.Realization W W.chart W.shellBox (1 : W.C.Ob) where
  send := id
  bundle := id
  eta _ := rfl
  plus _ _ := rfl
  box _ _ := rfl
  unit := rfl
  reg _ := Iff.rfl
  deg _ := rfl

theorem chart_integral_iff :
    W.chart.Integral A B g ↔ W.Integral A B g :=
  ⟨W.tautological.integral,
   fun h => (W.tautological.integral_iff h.left h.right).mp h⟩

theorem chart_rational_iff :
    W.chart.Rational A B g ↔ W.Rational A B g :=
  ⟨W.tautological.rational,
   fun h => (W.tautological.rational_iff h.left h.right).mp h⟩

theorem chart_pole (A B g) : W.chart.pole A B g = W.pole A B g := by
  change W.deg A (W.η.ob A).full - W.deg ((Sheet.HasPlus.plus A B)) g.graph = _
  rw [deg_full]; rfl

theorem chart_tight_iff :
    W.chart.Tight A B g ↔ W.Integral A B g ∧ W.Saturated B (W.lift A B g).im :=
  ⟨fun h => (W.tautological.tight_iff h.ok_src h.ok_tgt).mp h,
   fun h => (W.tautological.tight_iff h.1.left h.1.right).mpr h⟩

theorem chart_isom_iff :
    W.chart.Isom A B g ↔ W.Isom A B g :=
  ⟨W.tautological.isom,
   fun h => (W.tautological.isom_iff h.left h.right).mp h⟩

theorem tight {f : W.C.Arr} (a : W.Bundle A) (b : W.Bundle B)
    (hf : (Sheet.Arr.On f A B)) (e : W.η.arr f = g) (s : W.Saturated B f.im) :
    W.chart.Tight A B g :=
  W.chart_tight_iff.mpr ⟨W.integral a b hf e, by rwa [W.lift_eq a b hf e]⟩

theorem Isom.chart_match {W : Coh} [W.Strict] {A B g} (h : W.Isom A B g) :
    W.chart.Match A B g := by
  refine ⟨h.left, h.right, h.on, h.iso, ?_, ?_⟩
  · intro X x
    refine ⟨h.reg_map, fun y => ?_⟩
    have s := h.reg_comap y
    rw [h.iso.mono.comap_map (by rw [h.on.src]; exact x)] at s
    exact s
  · intro X x
    have e := Reg.deg_map_of_iso x (W.lift_on ..) h.iso_lift
    rw [h.eta_lift] at e; exact e

theorem bundle_law : W.chart.Law where
  ok := fun x => Reg.toHost x |>.bundle
  le := fun x => Reg.toHost x |>.le
  full := Bundle.reg_full
  law := Bundle.law
  reg_box_iff _ _ := W.reg_box_iff
  deg_box := Reg.deg_box
  integral_id a := W.chart_integral_iff.mpr (W.integral_id a)
  match_swap {A B} a b := by
    simp only at *
    exact (W.isom (a.plus b) (by exact on_iff.mpr ⟨src_plusSwap A B, tgt_plusSwap A B⟩) (iso_plusSwap A B) (W.η.arr_plusSwap (by exact Map.dom_all W.η A) (by exact Map.dom_all W.η B))).chart_match
  match_assoc {A B C} a b c := by
    simp only at *
    exact (W.isom ((a.plus b).plus c) (by exact on_iff.mpr ⟨src_plusAssoc A B C, tgt_plusAssoc A B C⟩) (iso_plusAssoc A B C)
      (W.η.arr_plusAssoc (by exact Map.dom_all W.η A) (by exact Map.dom_all W.η B) (by exact Map.dom_all W.η C))).chart_match
  match_swap23 {A B C} a b c := by
    simp only at *
    exact (W.isom (a.plus (b.plus c)) (by exact on_iff.mpr ⟨Eq.trans (src_plusP (Ob.id A) (plusSwap B C)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap B C).src) (src_id A)) (congrArg (fun x => HasPlus.plus A x) (src_plusSwap B C))), Eq.trans (tgt_plusP (Ob.id A) (plusSwap B C)) (Eq.trans (congrArg (fun x => HasPlus.plus x (plusSwap B C).tgt) (tgt_id A)) (congrArg (fun x => HasPlus.plus A x) (tgt_plusSwap B C)))⟩)
      ((iso_id A).plus (iso_plusSwap B C))
      (by (focus (rewrite [W.η.arr_plusT, W.η.arr_idT, W.η.arr_plusSwap]; rotate_left; exact Map.dom_all W.η B; exact Map.dom_all W.η C; try with_reducible rfl)))).chart_match

theorem bundle_full : W.chart.Full W.shapes where
  incl {A X} x := by
    change W.Reg A X at x
    exact W.tight x.bundle_pre x.bundle (W.inc_on ..) x.eta_inc x.saturated_inc
  proj {A X} x := by
    change W.Reg A X at x
    apply W.tight x.bundle x.bundle_post (W.proj_on ..) x.eta_proj
    rw [(W.epi_proj ..).im, tgt_proj]; exact W.saturated_full _
  move a s i := W.chart_isom_iff.mpr (W.transport_isom a s i)

theorem bundle_closed [W.Metric] : W.chart.Closed :=
  fun _ a => Bundle.good a

theorem bundle_monoidal : W.chart.Monoidal W.shellBox (1 : W.C.Ob) where
  reg_mul := Reg.mul
  deg_mul h k := (Reg.deg_mul h k).trans (add_comm ..)
  strips x' x hx y' y hy := Reg.strips x y x' y' hx hy
  plusMul {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom ((a.plus b).mul c) (by exact on_iff.mpr ⟨src_plusMul A B C, tgt_plusMul A B C⟩) (iso_plusMul A B C)
      (W.η.arr_plusMul (by exact Map.dom_all W.η A) (by exact Map.dom_all W.η B) (by exact Map.dom_all W.η C))).chart_match
  mulPlus {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom (a.mul (b.plus c)) (by exact on_iff.mpr ⟨src_mulPlus A B C, tgt_mulPlus A B C⟩) (iso_mulPlus A B C)
      (W.η.arr_mulPlus (by exact Map.dom_all W.η A) (by exact Map.dom_all W.η B) (by exact Map.dom_all W.η C))).chart_match
  ok := W.bundle_one
  eta := W.η.ob_one
  left a := by
    simp only [shellBox_box, one_mul]
    exact W.chart_isom_iff.mpr (W.isom_id a)
  right a := by
    simp only [shellBox_box, mul_one]
    exact W.chart_isom_iff.mpr (W.isom_id a)
  swap {A B} a b := by
    simp only [shellBox_box] at *
    exact W.chart_isom_iff.mpr
      (W.isom (a.mul b) (by exact on_iff.mpr ⟨src_swap A B, tgt_swap A B⟩) (iso_swap A B) (W.η.arr_swapT _ _))
  assoc {A B C} a b c := by
    simp only [shellBox_box] at *
    rw [← mul_assoc, ← W.η.ob_mulT, ← W.η.ob_mulT]
    exact W.chart_isom_iff.mpr (W.isom_id ((a.mul b).mul c))

theorem chartTheory : ChartTheory where
  chart_law := bundle_law
  chart_full := bundle_full
  chart_closed := bundle_closed
  chart_monoidal := bundle_monoidal
  chart_integral W := W.chart_integral_iff
  chart_tight W := W.chart_tight_iff
  chart_isom_eq W _ _ _ h := (W.chart_isom_iff.mp h).eq
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Envelope.Move.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Arr Sheet.Ob
namespace Move
variable {W V : Coh} [W.Strict] [V.Strict]
  (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop}

structure Route where
  rel : W.C.Ob → V.C.Ob → Prop
  book : Logbook W V g rel
  deg {A B X} : rel A B → W.Reg A X →
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X
  total {A} : W.Bundle A → ∃ B, rel A B
variable {g}

theorem enlarge (h : Logbook W V g R)
    (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
      V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ r : Route g, ∀ ⦃A B⦄, R A B → r.rel A B := by
  let t (A B) := ∃ P Q i, R P Q ∧ W.Isom P A i ∧ V.Isom Q B (g.arr i)
  have incl {A B} (a : R A B) : t A B := by
    refine ⟨_,_,_,a,W.isom_id (h.left a),?_⟩
    rw [g.arr_idT, ← h.eta a]
    exact V.isom_id (h.right a)
  have book : Logbook W V g t := by
    refine ⟨?_, ?_, ?_, incl h.one, ?_, ?_, ?_⟩
    · rintro A B ⟨_,_,_,_,m,_⟩; exact m.right
    · rintro A B ⟨_,_,_,_,_,n⟩; exact n.right
    · rintro A B ⟨_,_,_,_,m,n⟩
      rw [← n.on.tgt, g.tgt_arr, m.on.tgt]
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.mul p q,m.mul k, by rw [g.arr_mulT]; exact n.mul l⟩
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.plus p q,m.plus k, by rw [g.arr_plusT]; exact n.plus l⟩
    · intro A a
      obtain ⟨P,Q,p,i⟩ := h.covers a
      exact ⟨P,Q,incl p,i⟩
  refine ⟨⟨t,book,?_,?_⟩, fun _ _ => incl⟩
  · rintro A B X ⟨P,Q,i,p,m,n⟩ x
    have u := m.reg_comap x
    have e := m.iso.epi.map_comap (m.on.tgt.symm ▸ x.le)
    obtain ⟨y,d⟩ := pres p u
    have f : (g.arr i).map (g.cut (i.comap X)) = g.cut X := by
      (focus (rewrite [← g.cut_mapT, e]; rotate_left; exact comap_le_full i X; try with_reducible rfl))
    refine ⟨f ▸ n.reg_map y, ?_⟩
    rw [← f, n.deg_map y, d, ← m.deg_map u, e]
  · intro A a
    obtain ⟨P,Q,p,f,hf,i⟩ := h.covers a
    have m := (W.isom_eta a hf i).inv
    exact ⟨_, P, Q, _, p, m, V.transport_isom (h.right p)
      (by rw [g.src_arr, m.on.src, h.eta p]) (g.iso_arrT m.iso)⟩
namespace Route
variable (r : Route g)
  {A C : W.C.Ob} {B D : V.C.Ob}

theorem d (a : r.rel A B) : V.d B = W.d A := by
  have e := (r.deg a (r.book.left a).reg_full).2
  rwa [g.cut_fullT, ← r.book.eta a, V.deg_full, W.deg_full] at e

theorem integral (a : r.rel A B) (c : r.rel C D) {f} (h : W.Integral A C f) :
    V.Integral B D (g.arr f) := by
  have ⟨x,e⟩ := r.deg (r.book.plus a c) h.rational.graph
  rw [g.cut_graphT] at x e
  have hf := h.on
  have q : V.Rational B D (g.arr f) :=
    ⟨r.book.right a, r.book.right c, by rw [r.book.eta a, r.book.eta c]; exact on_iff.mpr ⟨Eq.trans (g.src_arr f) (congrArg (fun x => g.5 x) (on_iff.mp hf).left), Eq.trans (g.tgt_arr f) (congrArg (fun x => g.5 x) (on_iff.mp hf).right)⟩, x⟩
  apply q.pole_zero_iff.mp
  rw [Coh.pole, e, r.d a]
  exact h.pole_zero

theorem uniq (a : r.rel A B) (b : r.rel A D) : B = D := by
  have i := r.integral a b (W.integral_id (r.book.left a))
  rw [g.arr_idT, ← r.book.eta a] at i
  exact (i.isom (iso_id _) (by rw [r.d a, r.d b])).eq

def obj (A : W.C.Ob) : V.C.Ob :=
  have : Nonempty V.C.Ob := ⟨0⟩
  Classical.epsilon (r.rel A)

theorem graph (a : W.Bundle A) : r.rel A (r.obj A) :=
  Classical.epsilon_spec (r.total a)

theorem bundle (a : W.Bundle A) : V.Bundle (r.obj A) :=
  r.book.right (r.graph a)

theorem eta (a : W.Bundle A) : V.η.ob (r.obj A) = g.ob (W.η.ob A) :=
  r.book.eta (r.graph a)

theorem eq (a : r.rel A B) : r.obj A = B :=
  r.uniq (r.graph (r.book.left a)) a

theorem mul (a : W.Bundle A) (c : W.Bundle C) :
    r.obj (A * C) = r.obj A * r.obj C :=
  r.eq (r.book.mul (r.graph a) (r.graph c))

def arr (f : W.C.Arr) : V.C.Arr :=
  V.lift (r.obj f.src) (r.obj f.tgt) (g.arr (W.η.arr f))

theorem src (f) : (r.arr f).src = r.obj f.src := V.src_lift ..

theorem tgt (f) : (r.arr f).tgt = r.obj f.tgt := V.tgt_lift ..

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt) :
    V.η.arr (r.arr f) = g.arr (W.η.arr f) :=
  (r.integral (r.graph a) (r.graph c) (W.integral_eta a c (by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩))).eta_lift

theorem arr_eq {f : W.C.Arr} {i : V.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt)
    (hi : (Sheet.Arr.On i (r.obj f.src) (r.obj f.tgt)))
    (e : V.η.arr i = g.arr (W.η.arr f)) :
    r.arr f = i :=
  V.lift_eq (r.bundle a) (r.bundle c) hi e

def F : W.C.Map V.C where
  Dom := W.Bundle
  dom_zero := W.bundle_zero
  dom_plus := Coh.Bundle.plus
  dom_iso i a := a.of_iso (by (expose_names; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩)) i
  ob := r.obj
  arr := r.arr
  src_arr := r.src
  tgt_arr := r.tgt
  arr_id' A a := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (src_id A)) a) (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (tgt_id A)) a) (by exact on_iff.mpr ⟨Eq.trans (src_id (r.obj A)) (Eq.symm (congrArg (fun x => r.obj x) (src_id A))), Eq.trans (tgt_id (r.obj A)) (Eq.symm (congrArg (fun x => r.obj x) (tgt_id A)))⟩)
    rw [V.η.arr_idT, W.η.arr_idT, g.arr_idT, r.eta a]
  arr_add' f l p a c := by
    apply r.arr_eq (by exact a) (by exact c) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_add (r.arr f) (r.arr l)) (Eq.trans (src r f) (congrArg (fun x => r.obj x) (par_iff.mp p).left))) (Eq.symm (congrArg (fun x => r.obj x) (Eq.trans (src_add f l) (par_iff.mp p).left))), Eq.trans (Eq.trans (tgt_add (r.arr f) (r.arr l)) (Eq.trans (tgt r f) (congrArg (fun x => r.obj x) (par_iff.mp p).right))) (Eq.symm (congrArg (fun x => r.obj x) (Eq.trans (tgt_add f l) (par_iff.mp p).right)))⟩)
    have la : W.Bundle l.src := p.1 ▸ a
    have lc : W.Bundle l.tgt := p.2 ▸ c
    (focus (rewrite [V.η.arr_addT, r.shadow, r.shadow, W.η.arr_addT, g.arr_addT]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (par_iff.mp p).left)) (Eq.symm (W.η.src_arr l)), Eq.trans (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (par_iff.mp p).right)) (Eq.symm (W.η.tgt_arr l))⟩; exact par_iff.mpr ⟨(par_iff.mp p).left, (par_iff.mp p).right⟩; exact la; exact lc; exact a; exact c; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src r f) (congrArg (fun x => r.obj x) (par_iff.mp p).left)) (Eq.symm (src r l)), Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => r.obj x) (par_iff.mp p).right)) (Eq.symm (tgt r l))⟩; try with_reducible rfl))
  arr_comp' f l p a b c := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (src_comp f l)) a) (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (tgt_comp f l)) c) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (r.arr f) (r.arr l)) (src r l)) (Eq.symm (congrArg (fun x => r.obj x) (src_comp f l))), Eq.trans (Eq.trans (tgt_comp (r.arr f) (r.arr l)) (tgt r f)) (Eq.symm (congrArg (fun x => r.obj x) (tgt_comp f l)))⟩)
    have fb : W.Bundle f.src := p ▸ b
    (focus (rewrite [V.η.arr_compT, r.shadow, r.shadow, W.η.arr_compT, g.arr_compT]; rotate_left; exact Eq.trans (Eq.trans (W.η.tgt_arr l) (congrArg (fun x => W.η.5 x) p)) (Eq.symm (W.η.src_arr f)); exact p; exact a; exact b; exact fb; exact c; exact Eq.trans (Eq.trans (tgt r l) (congrArg (fun x => r.obj x) p)) (Eq.symm (src r f)); try with_reducible rfl))

theorem strictData : r.F.StrictData where
  dom_one := W.bundle_one
  dom_mul := Coh.Bundle.mul
  ob_one := r.eq r.book.one
  arr_mul f l a b c d := by
    change W.Bundle _ at a b c d
    change r.arr _ = r.arr f * r.arr l
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (src_mul f l)) (Coh.Bundle.mul a c)) (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (tgt_mul f l)) (Coh.Bundle.mul b d))
    · rw [src_mul, tgt_mul, r.mul a c, r.mul b d]; exact on_iff.mpr ⟨Eq.trans (src_mul (r.arr f) (r.arr l)) (Eq.trans (congrArg (fun x => x * (r.arr l).src) (src r f)) (congrArg (fun x => r.obj f.src * x) (src r l))), Eq.trans (tgt_mul (r.arr f) (r.arr l)) (Eq.trans (congrArg (fun x => x * (r.arr l).tgt) (tgt r f)) (congrArg (fun x => r.obj f.tgt * x) (tgt r l)))⟩
    (focus (rewrite [V.η.arr_mulT, r.shadow, r.shadow, W.η.arr_mulT, g.arr_mulT]; rotate_left; exact c; exact d; exact a; exact b; try with_reducible rfl))
  arr_swap X Y x y := by
    change W.Bundle _ at x y
    change r.arr _ = (r.obj _).swap (r.obj _)
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (src_swap X Y)) (Coh.Bundle.mul x y)) (by exact Eq.mpr (congrArg (fun x => W.Bundle x) (tgt_swap X Y)) (Coh.Bundle.mul y x))
    · rw [src_swap, tgt_swap, r.mul x y, r.mul y x]; exact on_iff.mpr ⟨src_swap (r.obj X) (r.obj Y), tgt_swap (r.obj X) (r.obj Y)⟩
    rw [V.η.arr_swapT, W.η.arr_swapT, g.arr_swapT, r.eta x, r.eta y]

local instance : r.F.Sym := r.strictData.sym

local instance : r.F.StrictMul := r.strictData.strictMul

theorem saturated {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt)
    (s : W.Saturated f.tgt f.im) :
    V.Saturated (r.obj f.tgt) (r.arr f).im := by
  rw [W.saturated_im_iff (show (Sheet.Arr.On f f.src f.tgt) by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩) b] at s
  rw [V.saturated_im_iff (show (Sheet.Arr.On (r.arr f) (r.obj f.src) _) by exact on_iff.mpr ⟨src r f, tgt r f⟩) (r.bundle b),
    r.shadow a b, ← g.cut_kerT, ← g.cut_imT,
    (r.deg (r.graph a) (a.reg_ker rfl)).2, (r.deg (r.graph b) (b.reg_im rfl)).2, r.d (r.graph a)]
  exact s

local instance : r.F.MidExact where
  mid {f l} h a b c := by
    change W.Bundle _ at a b c
    have m := h.mid
    have lb : W.Bundle l.src := m ▸ b
    have s : W.Saturated f.tgt f.im := by
      rw [m, h.eq]; exact c.saturated_ker (by exact on_iff.mpr ⟨Eq.refl l.src, Eq.refl l.tgt⟩)
    change Exact (r.arr f) (r.arr l)
    refine ⟨by exact Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => r.obj x) m)) (Eq.symm (src r l)), (r.saturated a b s).eq_of_eta ((r.bundle c).saturated_ker (by exact on_iff.mpr ⟨Eq.trans (src r l) (Eq.symm (congrArg (fun x => r.obj x) m)), tgt r l⟩)) ?_⟩
    rw [V.η.cut_imT, V.η.cut_kerT, r.shadow a b, r.shadow lb c]
    exact (g.exact_arrT (W.η.exact_arrT h)).eq

local instance : r.F.ClosedSub where
  sub_closed m b := Coh.Bundle.of_mono b (by (expose_names; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩)) m

local instance : r.F.PP := r.F.regPP

local instance : r.F.FlatImage where
  flat_sub a hi m := ((r.bundle a).of_mono hi m).flat

local instance : AdditiveDomain W.Bundle :=
  ⟨W.bundle_zero, Coh.Bundle.plus, fun i a => a.of_iso (by (expose_names; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩)) i⟩

local instance : TensorDomain W.Bundle := ⟨W.bundle_one, Coh.Bundle.mul⟩

abbrev j (W : Coh) [W.Strict] := Map.inclusion W.Bundle

local instance : (j W).Spans where
  presents A := by
    obtain ⟨p, rfl, a, e⟩ := W.exists_cover A
    exact ⟨p.src, a, p.src, p.src.id, p, ⟨src_id _, tgt_id _⟩, by exact Iso.mono (iso_id p.src), by exact on_iff.mpr ⟨Eq.refl p.src, Eq.refl p.tgt⟩, e⟩

local instance : (j W).FlatImage where
  flat_sub a hi m := (Coh.Bundle.of_mono a hi m).flat

structure Good (H : W.C.Map V.C) [H.Sym] : Prop where
  obj {A : W.C.Ob} : W.Bundle A → H.ob A = r.obj A
  arr {f : W.C.Arr} : W.Bundle f.src → W.Bundle f.tgt → H.arr f = r.arr f
  unit : H.unit = 1
  split {A B : W.C.Ob} : W.Bundle A → W.Bundle B → H.split A B = (H.ob A * H.ob B).id
open AbelTheory

theorem good [AbelTheory] :
    ∃ (H : W.C.Map V.C) (_ : H.Total) (_ : H.PP) (_ : H.Sym), r.Good H := by
  obtain ⟨H, _, _, h⟩ := AbelTheory.extend (j W) r.F
    (fun _ _ _ _ e => e) (fun _ d => d)
  obtain ⟨_, k⟩ := AbelTheory.extend_sym h
  have o {A : W.C.Ob} (a : W.Bundle A) : H.ob A = r.F.ob A := h.ob A a
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    ⟨o, fun {f} => h.arr f, ?_, ?_⟩⟩
  · have e := k.unit
    rw [(j W).unit_eq_one, ← id_one] at e
    rwa [H.arr_idT, comp_id (by exact Eq.trans (Eq.trans (Map.src_unit H) (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one r.F))) (Eq.symm (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one r.F)))), r.F.unit_eq_one] at e
  · intro A B a b
    have e := k.split A B a b
    change (Sheet.Arr.comp (H.split A B) (H.arr (A * B).id)) = _ at e
    rw [o a, o b]
    rwa [H.arr_idT, comp_id (by exact Eq.trans (Eq.trans (Map.src_split H A B) (o (Coh.Bundle.mul a b))) (Eq.symm (o (Coh.Bundle.mul a b)))), r.F.split_id a b] at e
namespace Good
variable {r} {H : W.C.Map V.C} [H.Total] [H.PP] [H.Sym] (h : r.Good H)
include h

theorem bundle (a : W.Bundle A) : V.Bundle (H.ob A) := by
  rw [h.obj a]; exact r.bundle a

theorem d0 (a : W.Bundle A) : V.d (H.ob A) = W.d A := by
  rw [h.obj a]; exact r.d (r.graph a)

theorem d (A) : V.d (H.ob A) = W.d A := by
  obtain ⟨p, rfl, b, e⟩ := W.exists_cover A
  let i := p.src.incl p.ker
  have s : ShortExact i p := ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., e⟩
  have l := V.d_shortExact (H.shortExact_arrT s)
  have t : W.Bundle i.tgt := s.mid.symm ▸ b
  have x := t.of_mono (show (Sheet.Arr.On i i.src i.tgt) by exact on_iff.mpr ⟨Eq.refl i.src, Eq.refl i.tgt⟩) s.mono
  rw [H.tgt_arr, H.src_arr, H.tgt_arr, h.d0 t, h.d0 x, W.d_shortExact s] at l
  exact add_left_cancel l.symm

theorem eta (a : W.Bundle A) :
    (V.η.comp H).ob A = (g.comp W.η).ob A := by
  rw [Map.comp_ob, h.obj a]; exact r.eta a

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt) :
    (V.η.comp H).arr f = (g.comp W.η).arr f := by
  rw [Map.comp_arr, h.arr a b]; exact r.shadow a b

theorem genIso : (j W).GeneratorIso (V.η.comp H) (g.comp W.η)
    (fun X => ((V.η.comp H).ob X).id) where
  on X a := ⟨src_id _, (tgt_id _).trans (h.eta a)⟩
  iso _ _ := iso_id _
  natural f a b := by
    change (Sheet.Arr.comp ((g.comp W.η).arr f) _) = (Sheet.Arr.comp _ ((V.η.comp H).arr f))
    (focus (rewrite [← h.shadow a b, comp_id, id_comp]; rotate_left; exact Eq.trans (Eq.trans ((Map.comp V.η H).tgt_arr f) (Map.comp_ob V.η H f.tgt)) (Eq.symm (Map.comp_ob V.η H f.tgt)); exact Eq.trans (Eq.trans ((Map.comp V.η H).src_arr f) (Map.comp_ob V.η H f.src)) (Eq.symm (Map.comp_ob V.η H f.src)); try with_reducible rfl))
  cuts X x U u := by
    change U ≤ X.full at u
    change W.Bundle X at x
    have a : W.Bundle (X.incl U).src := (src_incl X U).symm ▸ x.sub U
    have b : W.Bundle (X.incl U).tgt := (tgt_incl X U).symm ▸ x
    rw [map_id, inf_eq_left.mpr ((V.η.comp H).cut_le_fullT u),
      ← im_incl u, Map.cut_imT, Map.cut_imT, h.shadow a b]

omit h in
theorem unit_eta : (V.η.comp H).unit = V.η.arr H.unit := by
  (focus (rewrite [Map.comp_unit, V.η.unit_eq_one, ← id_one, id_comp]; rotate_left; exact Eq.trans (V.η.tgt_arr H.unit) (Eq.trans (congrArg (fun x => V.η.5 x) (Map.tgt_unit H)) (Map.ob_one V.η)); try with_reducible rfl))

omit h in
theorem split_eta (A B : W.C.Ob) :
    (V.η.comp H).split A B = V.η.arr (H.split A B) := by
  (focus (rewrite [Map.comp_split, V.η.split_idT, id_comp]; rotate_left; exact Eq.trans (V.η.tgt_arr (H.split A B)) (Eq.trans (congrArg (fun x => V.η.5 x) (Map.tgt_split H A B)) (Map.ob_mul V.η (Map.dom_all V.η (H.ob A)) (Map.dom_all V.η (H.ob B)))); try with_reducible rfl))

theorem unit_one : (V.η.comp H).unit = 1 := by
  rw [unit_eta, h.unit, V.η.arr_one]

theorem split_id {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B) :
    (V.η.comp H).split A B = ((V.η.comp H).ob A * (V.η.comp H).ob B).id := by
  rw [split_eta, h.split a b, V.η.arr_idT, V.η.ob_mulT]
  rfl

theorem monoidal [AbelTheory] (n : (V.η.comp H).Trans (g.comp W.η))
    (e : ∀ A, W.Bundle A → n.app A = ((V.η.comp H).ob A).id) :
    n.Monoidal := by
  apply AbelTheory.monoidal (j W) n
  · rw [e _ W.bundle_one, h.eta W.bundle_one, (g.comp W.η).unit_eq_one,
      (g.comp W.η).ob_one, h.unit_one, ← id_one, comp_id (by exact src_id 1)]
  · intro X Y x y
    rw [show (j W).ob X = X from rfl, show (j W).ob Y = Y from rfl]
    change W.Bundle X at x
    change W.Bundle Y at y
    rw [(g.comp W.η).split_idT, h.split_id x y, e _ (x.mul y), e _ x, e _ y,
      h.eta (x.mul y), h.eta x, h.eta y, (g.comp W.η).ob_mulT, ← id_mul]

theorem adjust [AbelTheory] (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ i, Coh.CanAdjust H g i ∧ ∀ A, W.Bundle A → i A = (V.η.ob (H.ob A)).id := by
  obtain ⟨n, iso, e⟩ := AbelTheory.extend_iso h.genIso
  have m := h.monoidal n e
  refine ⟨n.app, ⟨rk, h.bundle, h.d, n.on, fun A => iso _ (by exact (Map.comp_dom V.η H A).mpr ⟨Map.dom_all H A, Map.dom_all V.η (H.ob A)⟩),
    fun f => (n.natural' f (by exact (Map.comp_dom V.η H f.src).mpr ⟨Map.dom_all H f.src, Map.dom_all V.η (H.ob f.src)⟩) (by exact (Map.comp_dom V.η H f.tgt).mpr ⟨Map.dom_all H f.tgt, Map.dom_all V.η (H.ob f.tgt)⟩)).symm, ?_, ?_⟩, e⟩
  · rw [← unit_eta, ← m.unit]
    rw [(g.comp W.η).unit_eq_one, ← id_one,
      id_comp ((n.on _).tgt.trans (g.comp W.η).ob_one)]
  · intro A B
    (focus (rewrite [← split_eta, ← m.split, (g.comp W.η).split_idT, id_comp ((n.on _).tgt.trans ((g.comp W.η).ob_mulT _ _))]; rotate_left; exact (Map.comp_dom V.η H A).mpr ⟨Map.dom_all H A, Map.dom_all V.η (H.ob A)⟩; exact (Map.comp_dom V.η H B).mpr ⟨Map.dom_all H B, Map.dom_all V.η (H.ob B)⟩; try with_reducible rfl))
end Good

theorem move [AbelTheory] [Coh.Strictifier] (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ K : W.Map V, K.Over g ∧ ∀ ⦃A B⦄, r.rel A B → K.c.ob A = B := by
  obtain ⟨H, _, _, _, h⟩ := r.good
  obtain ⟨i, k, id⟩ := h.adjust rk
  obtain ⟨K, τ, passesOver, iso, _, e⟩ := Coh.Strictifier.adjust k
  refine ⟨K, passesOver, ?_⟩
  intro A B p
  have a := r.book.left p
  rw [← r.eq p, ← h.obj a]
  exact (V.isom (h.bundle a) (τ.on A) (iso A (by exact Map.dom_all H A))
    ((e A).trans (id A a))).eq.symm
end Route
end Move
section

theorem transports [Sheet.AbelTheory] [Coh.Strictifier] : Transports where
  extend h rk pres := by
    obtain ⟨r, incl⟩ := Move.enlarge h pres
    obtain ⟨K, passesOver, eq⟩ := r.move rk
    exact ⟨K, passesOver, fun _ _ p => eq (incl p)⟩
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end

-- Cat.Builder.Wires.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet

structure Wires (C : Sheet) where
  Has : C.Arr → Prop
  id (X : C.Ob) : Has X.id
  zero (X Y : C.Ob) : Has (X.zero Y)
  neg {f} : Has f → Has (-f)
  add {f g : C.Arr} : f.Par g → Has f → Has g → Has (f + g)
  comp {g f : C.Arr} : f.tgt = g.src → Has g → Has f → Has ((Sheet.Arr.comp g f))
  inl (X Y : C.Ob) : Has (X.inl Y)
  inr (X Y : C.Ob) : Has (X.inr Y)
  fst (X Y : C.Ob) : Has (X.fst Y)
  snd (X Y : C.Ob) : Has (X.snd Y)
namespace Wires
variable {C D : Sheet} (w : Wires C)

structure Laws (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr)
    (cut : C.Ob → C.Cut → D.Cut) : Prop where
  arr_on {f} : w.Has f → (Sheet.Arr.On (arr f) (ob f.src) (ob f.tgt))
  arr_id (X : C.Ob) : arr X.id = (ob X).id
  arr_add {f g : C.Arr} : f.Par g → w.Has f → w.Has g → arr (f + g) = arr f + arr g
  arr_comp {g f : C.Arr} :
    f.tgt = g.src → w.Has g → w.Has f → arr ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (arr g) (arr f))
  cut_bot (X) : cut X ⊥ = ⊥
  cut_full (X) : cut X X.full = (ob X).full
  cut_inf {X : C.Ob} {U V} :
    U ≤ X.full → V ≤ X.full → cut X (U ⊓ V) = cut X U ⊓ cut X V
  cut_map {f U} : w.Has f → U ≤ f.src.full →
    cut f.tgt (f.map U) = (arr f).map (cut f.src U)
  cut_comap {f U} : w.Has f → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (arr f).comap (cut f.tgt U)

structure Action (D : Sheet) where
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  cut : C.Ob → C.Cut → D.Cut
  laws : w.Laws ob arr cut

structure Action.Extends {w} (a : Action w D) (F : C.Map D) [F.PP] : Prop where
  ob (X) : F.ob X = a.ob X
  arr {f} : w.Has f → F.arr f = a.arr f
  cut {X : C.Ob} {U} : U ≤ X.full → F.cut U = a.cut X U

def all (C : Sheet) : Wires C where
  Has _ := True
  id _ := trivial
  zero _ _ := trivial
  neg _ := trivial
  add _ _ _ := trivial
  comp _ _ _ := trivial
  inl _ _ := trivial
  inr _ _ := trivial
  fst _ _ := trivial
  snd _ _ := trivial
end Wires
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Whiskering.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet
variable {C : Sheet}

structure Whiskering (C : Sheet) where
  unit : C.Ob
  prod : C.Ob → C.Ob → C.Ob
  braid : C.Ob → C.Ob → C.Arr
  left : C.Ob → C.Arr → C.Arr
  cyl : C.Ob → C.Ob → C.Cut → C.Cut
namespace Whiskering
variable (t : Whiskering C)

def right (f : C.Arr) (Y : C.Ob) :=
  (Sheet.Arr.comp (t.braid Y f.tgt) ((Sheet.Arr.comp (t.left Y f) (t.braid f.src Y))))

def cylR (X Y) (U) :=
  (t.braid Y X).map (t.cyl Y X U)

def rect (X Y) (U V) :=
  t.cylR X Y U ⊓ t.cyl X Y V

structure Laws (w : Wires C) : Prop where
  unit_prod (X) : t.prod t.unit X = X
  prod_unit (X) : t.prod X t.unit = X
  prod_assoc (X Y Z) : t.prod (t.prod X Y) Z = t.prod X (t.prod Y Z)
  act (X) : w.Laws (t.prod X) (t.left X) (t.cyl X)
  left_wire (X) {f} : w.Has f → w.Has (t.left X f)
  left_unit {f} : w.Has f → t.left t.unit f = f
  left_prod (X Y) {f} : w.Has f → t.left (t.prod X Y) f = t.left X (t.left Y f)
  cyl_unit {X : C.Ob} {U} : U ≤ X.full → t.cyl t.unit X U = U
  cyl_prod (X Y) {Z : C.Ob} {U} : U ≤ Z.full →
    t.cyl (t.prod X Y) Z U = t.cyl X (t.prod Y Z) (t.cyl Y Z U)
  braid_on (X Y) : (Sheet.Arr.On (t.braid X Y) (t.prod X Y) (t.prod Y X))
  braid_wire (X Y) : w.Has (t.braid X Y)
  braid_braid (X Y) : (Sheet.Arr.comp (t.braid Y X) (t.braid X Y)) = (t.prod X Y).id
  braid_prod (X Y Z) :
    t.braid (t.prod X Y) Z = (Sheet.Arr.comp (t.right (t.braid X Z) Y) (t.left X (t.braid Y Z)))
  interchange {f g} : w.Has f → w.Has g →
    (Sheet.Arr.comp (t.left f.tgt g) (t.right f g.src)) = (Sheet.Arr.comp (t.right f g.tgt) (t.left f.src g))
  slide {f} {Y : C.Ob} {V} : w.Has f → V ≤ Y.full →
    (t.right f Y).map (t.cyl f.src Y V) ≤ t.cyl f.tgt Y V

def RankTest (len : C.Cut → ℝ) : Prop :=
  ∀ ⦃X Y : C.Ob⦄ ⦃U V⦄, U ≤ X.full → V ≤ Y.full →
    len (t.rect X Y U V) = len U * len V

structure Extended (w : Wires C) [C.Tensor] [C.Rectangle] : Prop where
  one : 1 = t.unit
  mul (X Y) : X * Y = t.prod X Y
  swap (X Y : C.Ob) : X.swap Y = t.braid X Y
  left (X : C.Ob) {g} : w.Has g → X.id * g = t.left X g
  right {f} (Y : C.Ob) : w.Has f → f * Y.id = t.right f Y
  cyl (X : C.Ob) {Y : C.Ob} {V} : V ≤ Y.full → X.full * V = t.cyl X Y V
  cylR {X : C.Ob} {U} (Y : C.Ob) : U ≤ X.full → U * Y.full = t.cylR X Y U
  rect {X Y : C.Ob} {U V} : U ≤ X.full → V ≤ Y.full → U * V = t.rect X Y U V

def HasExtension (w : Wires C) : Prop :=
  ∃ (_ : C.Tensor) (_ : C.Rectangle), C.PureRects ∧ t.Extended w
end Whiskering
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskeringTask.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

class Whiskering.Available : Prop where
  hasExtension {C : Sheet} [C.Length] [C.Ranked]
    {t : Whiskering C} {w : Wires C} :
    t.Laws w → t.RankTest len → t.HasExtension w
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Test.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

structure Test (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop where
  mid : a.src = b.src
  src : a.tgt = f.src
  tgt : b.tgt = f.tgt
  full : U ≤ a.src.full
  eq (x) : x ∈ U → f (a x) = b x

structure Cover (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop extends Test f U a b where
  surj : a.map U = f.src.full

theorem Test.graph (h : Test f U a b) : (a.pair b).map U ≤ f.graph := by
  rw [map_le_iff]
  intro x hx
  rw [pair_apply h.mid, h.src, h.tgt, ← h.eq x hx]
  exact mem_graph_apply ..

theorem Test.ker (h : Test f U a b) : U ⊓ a.ker ≤ b.ker := by
  intro x hx
  rw [mem_ker, ← h.mid, ← h.eq x hx.1, (mem_ker.mp hx.2).2, map_zero]
  exact ⟨h.full hx.1,rfl⟩
namespace Cover
variable (h : Cover f U a b)
include h

theorem lift {y} (hy : y ∈ f.src.full) : ∃ x ∈ U, a x = y := by
  rw [← h.surj] at hy; exact hy

theorem ext (p : f.Par g) (e : ∀ x ∈ U, g (a x) = b x) : f = g := by
  refine Arr.ext_mem p ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.lift hy
  exact (h.eq x hx).trans (e x hx).symm

theorem unique (t : Test g U a b) : f = g :=
  h.ext ⟨h.src.symm.trans t.src,h.tgt.symm.trans t.tgt⟩ t.eq

theorem map (hv : V ≤ f.src.full) : f.map V = b.map (U ⊓ a.comap V) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := h.lift (hv hy)
    exact ⟨x, ⟨hx,h.full hx,hy⟩, (h.eq x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨a x,hx.2.2,h.eq x hx.1⟩

theorem comap (V) : f.comap V = a.map (U ⊓ b.comap V) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.lift hy.1
    refine ⟨x, ⟨hx,?_⟩, rfl⟩
    change x ∈ b.comap V
    rw [mem_comap, ← h.mid, ← h.eq x hx]
    exact ⟨h.full hx,hy.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_comap, ← h.src, h.eq x hx.1]
    exact ⟨a.apply_mem x,hx.2.2⟩
omit h

theorem graph (f : C.Arr) : Cover f f.graph (f.src.fst f.tgt) (f.src.snd f.tgt) where
  mid := rfl
  src := rfl
  tgt := rfl
  full := f.graph_le_full
  eq _ hx := (mem_graph.mp hx).2
  surj := f.isGraph.total

theorem self (f : C.Arr) : Cover f f.src.full f.src.id f where
  mid := rfl
  src := rfl
  tgt := rfl
  full := le_rfl
  eq _ _ := apply_id rfl _
  surj := im_id _

theorem exists_of_ker (mid : a.src = b.src) (hu : U ≤ a.src.full)
    (surj : a.map U = a.tgt.full) (ker : U ⊓ a.ker ≤ b.ker) :
    ∃ f, Cover f U a b := by
  have hg : a.tgt.IsGraph b.tgt ((a.pair b).map U) := by
    refine ⟨map_le_full .., ?_, le_bot_iff.mp ?_⟩
    · rw [← map_comp, fst_comp_pairP rfl rfl, surj]
    · intro y hy
      obtain ⟨hy, x,hx,e⟩ := mem_comap.mp hy
      have ea : a x = 0 := by simpa using congrArg (a.tgt.fst b.tgt) e
      change y ∈ b.tgt.full at hy
      have eb : b x = y := by simpa [mid, id_apply hy] using congrArg (a.tgt.snd b.tgt) e
      exact eb ▸ (mem_ker.mp (ker ⟨hx,hu hx,ea⟩)).2
  obtain ⟨f,hf,he⟩ := hg.exists_arr
  refine ⟨f, ⟨mid,hf.src.symm,hf.tgt.symm,hu,?_⟩, by rw [surj, hf.src]⟩
  intro x hx
  rw [← hf.zip_mem_graph (b.apply_mem x), he]
  exact ⟨x,hx,pair_apply mid x⟩
end Cover
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WireTests.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

theorem comp_any (wg : w.Has g) (wf : w.Has f) : w.Has ((Sheet.Arr.comp g f)) := by
  by_cases e : g.src = f.tgt
  · exact w.comp e.symm wg wf
  · rw [comp_of_ne e]; exact w.zero ..

theorem pair (mid : a.src = b.src) (wa : w.Has a) (wb : w.Has b) : w.Has (a.pair b) :=
  w.add ⟨mid,rfl⟩ (w.comp_any (w.inl ..) wa) (w.comp_any (w.inr ..) wb)

theorem exists_cover (f : C.Arr) :
    ∃ U a b, w.Has a ∧ w.Has b ∧ Cover f U a b :=
  ⟨_,_,_, w.fst .., w.snd .., Cover.graph f⟩

theorem simultaneous (mid : f.src = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ Cover f U a b ∧ Cover g U a c := by
  obtain ⟨U,a,d,wa,wd,h⟩ := w.exists_cover (f.pair g)
  refine ⟨U, a, (Sheet.Arr.comp (f.tgt.fst g.tgt) d), (Sheet.Arr.comp (f.tgt.snd g.tgt) d), wa,
    w.comp_any (w.fst ..) wd, w.comp_any (w.snd ..) wd,
    ⟨⟨h.mid,h.src,rfl,h.full,?_⟩, h.surj⟩,
    ⟨⟨h.mid,h.src.trans mid,rfl,h.full,?_⟩, by rw [← mid]; exact h.surj⟩⟩
  · intro x hx
    rw [comp_apply, ← h.eq x hx, fst_comp_pair_apply rfl rfl]
  · intro x hx
    rw [comp_apply, ← h.eq x hx, snd_comp_pair_apply rfl rfl mid]

theorem add_cover (p : f.Par g) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ b.Par c ∧
      Cover f U a b ∧ Cover g U a c ∧ Cover (f + g) U a (b + c) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous p.src
  have q : b.Par c := ⟨h.mid.symm.trans k.mid,h.tgt.trans (p.tgt.trans k.tgt.symm)⟩
  refine ⟨_,_,_,_,wa,wb,wc,q,h,k, ⟨h.mid,h.src,h.tgt,h.full,?_⟩, h.surj⟩
  intro x hx
  rw [add_apply p, h.eq x hx, k.eq x hx, add_apply q]

theorem comp_cover (mid : f.tgt = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧
      Cover f U a b ∧ Test g U b c ∧ Cover ((Sheet.Arr.comp g f)) U a c := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous (show f.src = ((Sheet.Arr.comp g f)).src from rfl)
  refine ⟨_,_,_,_,wa,wb,wc,h,
    ⟨h.mid.symm.trans k.mid, h.tgt.trans mid, k.tgt, h.mid ▸ h.full, ?_⟩, k⟩
  intro x hx
  rw [← h.eq x hx]
  exact k.eq x hx
end Wires
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WireUnique.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}
variable {D : Sheet} (F G : C.Map D) [F.Total] [F.PP] [G.Total] [G.PP]

theorem Test.pp (h : Test f U a b) : Test (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨by simp [h.mid], by simp [h.src], by simp [h.tgt],
    F.cut_le_src (F.dom_all _) h.full, ?_⟩
  have p : ((Sheet.Arr.comp f a)).Par b := ⟨h.mid,h.tgt.symm⟩
  have le : U ≤ (((Sheet.Arr.comp f a)) - b).ker := by
    intro x hx
    rw [mem_ker, sub_apply p, comp_apply, h.eq x hx, sub_self]
    exact ⟨h.full hx,rfl⟩
  intro x hx
  have e := F.cut_mono le hx
  rw [F.cut_ker (F.dom_all _) (F.dom_all _), F.arr_sub p (F.dom_all _) (F.dom_all _),
    mem_ker, sub_apply (F.arr_par p), Base.sub_eq_zero,
    F.arr_comp h.src (F.dom_all _) (F.dom_all _) (F.dom_all _)] at e
  exact e.2

theorem Cover.pp (h : Cover f U a b) : Cover (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨h.toTest.pp F, ?_⟩
  rw [← F.cut_map (F.dom_all _) (F.dom_all _) h.full, h.surj, F.cut_full (F.dom_all _), F.src_arr]
namespace Wires
variable (w : Wires C)

theorem arr_eq (wire : ∀ f, w.Has f → F.arr f = G.arr f)
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (f : C.Arr) : F.arr f = G.arr f := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply (h.pp F).unique
  rw [cut _ _ h.full, wire _ wa, wire _ wb]
  exact (h.pp G).toTest

theorem natural (app : C.Ob → D.Arr)
    (on : ∀ X, (Sheet.Arr.On (app X) (F.ob X) (G.ob X)))
    (wire : ∀ f, w.Has f → (Sheet.Arr.comp (G.arr f) (app f.src)) = (Sheet.Arr.comp (app f.tgt) (F.arr f)))
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → (app X).map (F.cut U) ≤ G.cut U)
    (f : C.Arr) : (Sheet.Arr.comp (G.arr f) (app f.src)) = (Sheet.Arr.comp (app f.tgt) (F.arr f)) := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply Arr.ext_mem
  · constructor
    · exact (on _).src.trans (F.src_arr _).symm
    · exact (G.tgt_arr _).trans (on _).tgt.symm
  intro y hy
  rw [src_comp, (on _).src, ← F.src_arr] at hy
  obtain ⟨x,hx,rfl⟩ := (h.pp F).lift hy
  have hx' : app a.src x ∈ G.cut U := cut _ _ h.full ⟨x,hx,rfl⟩
  rw [comp_apply, comp_apply, (h.pp F).eq x hx, ← h.src, ← comp_apply (app _),
    ← wire _ wa, comp_apply, (h.pp G).eq _ hx', h.mid]
  rw [← h.tgt]
  exact congr_apply (wire _ wb) x
end Wires
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskerLift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Whiskering
variable {C : Sheet}

structure Lift (t : Whiskering C) (w : Wires C) extends t.Laws w where
  L : C.Ob → C.Map C
  R : C.Ob → C.Map C
  [totalL : ∀ X, (L X).Total]
  [totalR : ∀ X, (R X).Total]
  [ppL : ∀ X, (L X).PP]
  [ppR : ∀ X, (R X).PP]
  obL (X Y) : (L X).ob Y = t.prod X Y
  obR (X Y) : (R Y).ob X = t.prod X Y
  arrL (X) {f} : w.Has f → (L X).arr f = t.left X f
  arrR (Y) (f) :
    (R Y).arr f = (Sheet.Arr.comp (t.braid Y f.tgt) ((Sheet.Arr.comp ((L Y).arr f) (t.braid f.src Y))))
  cutL (X) {Y : C.Ob} {V} : V ≤ Y.full → (L X).cut V = t.cyl X Y V
  cutR (Y) {X : C.Ob} {U} : U ≤ X.full → (R Y).cut U = t.cylR X Y U
@[simp] alias portLeftObject := Lift.obL
@[simp] alias portRightObject := Lift.obR
instance instLifttotalLPort {t : Whiskering C} {w : Wires C} (z : Lift t w) (X : C.Ob) : (z.L X).Total := z.totalL X
instance instLifttotalRPort {t : Whiskering C} {w : Wires C} (z : Lift t w) (X : C.Ob) : (z.R X).Total := z.totalR X
instance instLiftppLPort {t : Whiskering C} {w : Wires C} (z : Lift t w) (X : C.Ob) : (z.L X).PP := z.ppL X
instance instLiftppRPort {t : Whiskering C} {w : Wires C} (z : Lift t w) (X : C.Ob) : (z.R X).PP := z.ppR X
namespace Laws
variable {t : Whiskering C} {w : Wires C} (h : t.Laws w)
include h

theorem src_braid (X Y) : (t.braid X Y).src = t.prod X Y := (h.braid_on X Y).src

theorem tgt_braid (X Y) : (t.braid X Y).tgt = t.prod Y X := (h.braid_on X Y).tgt

theorem iso_braid (X Y) : (t.braid X Y).Iso :=
  ⟨mono_of_left_inv (g := t.braid Y X) (by rw [h.braid_braid, h.src_braid]),
   epi_of_right_inv (g := t.braid Y X) (by rw [h.braid_braid, h.tgt_braid])⟩

theorem inv_braid (X Y) : (t.braid X Y).inv = t.braid Y X := by
  apply (h.iso_braid X Y).inv_eq_of_left
  · simp [h.src_braid, h.tgt_braid]
  · rw [h.braid_braid, h.src_braid]

theorem braid_cancel {X Y} {a b : C.Arr} (ha : a.tgt = t.prod X Y)
    (hb : b.tgt = t.prod X Y)
    (e : (Sheet.Arr.comp (t.braid X Y) a) = (Sheet.Arr.comp (t.braid X Y) b)) : a = b := by
  replace e := congrArg (fun f => (Sheet.Arr.comp (t.braid Y X) f)) e
  simpa [← comp_assoc, h.braid_braid, ha, hb] using e

theorem braid_map {X Y} {U} (hu : U ≤ (t.prod X Y).full) :
    (t.braid Y X).map ((t.braid X Y).map U) = U := by
  rw [← map_comp, h.braid_braid, map_id, inf_eq_left.mpr hu]
end Laws
namespace Lift
variable {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

theorem fullL (X Y : C.Ob) : (l.L X).cut Y.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obL]

theorem fullR (X Y : C.Ob) : (l.R Y).cut X.full = (t.prod X Y).full := by
  rw [Map.cut_fullT, l.obR]

theorem leL (X) (hv : V ≤ Y.full) : (l.L X).cut V ≤ (t.prod X Y).full := by
  rw [← l.fullL]; exact Map.cut_mono _ hv

theorem leR (Y) (hu : U ≤ X.full) : (l.R Y).cut U ≤ (t.prod X Y).full := by
  rw [← l.fullR]; exact Map.cut_mono _ hu

theorem right (Y) (wf : w.Has f) : (l.R Y).arr f = t.right f Y := by
  rw [l.arrR, l.arrL Y wf]; rfl

theorem braidL (X) (f) : (Sheet.Arr.comp (t.braid X f.tgt) ((l.L X).arr f)) =
    (Sheet.Arr.comp ((l.R X).arr f) (t.braid X f.src)) := by
  rw [l.arrR, comp_assoc, comp_assoc, l.braid_braid, comp_id (by simp)]

theorem braidR (Y) (f) : (Sheet.Arr.comp (t.braid f.tgt Y) ((l.R Y).arr f)) =
    (Sheet.Arr.comp ((l.L Y).arr f) (t.braid f.src Y)) := by
  rw [l.arrR, ← comp_assoc, l.braid_braid, id_comp (by simp)]

theorem swapL (X) (hv : V ≤ Y.full) :
    (t.braid X Y).map ((l.L X).cut V) = (l.R X).cut V := by
  rw [l.cutL X hv, l.cutR X hv]; rfl

theorem swapR (Y) (hu : U ≤ X.full) :
    (t.braid X Y).map ((l.R Y).cut U) = (l.L Y).cut U := by
  rw [← l.swapL Y hu, l.braid_map (l.leL Y hu)]

theorem hex (X Y Z) : t.braid (t.prod X Y) Z =
    (Sheet.Arr.comp ((l.R Y).arr (t.braid X Z)) ((l.L X).arr (t.braid Y Z))) := by
  rw [l.braid_prod, l.right Y (l.braid_wire ..), l.arrL X (l.braid_wire ..)]

theorem hex' (X Y Z) : t.braid Z (t.prod X Y) =
    (Sheet.Arr.comp ((l.L X).arr (t.braid Z Y)) ((l.R Y).arr (t.braid Z X))) := by
  have i := l.iso_braid X Z
  have j := l.iso_braid Y Z
  rw [← l.inv_braid, l.hex,
    inv_comp_eq ((l.R Y).iso_arrT i) ((l.L X).iso_arrT j),
    ← (l.L X).arr_invT j, ← (l.R Y).arr_invT i, l.inv_braid, l.inv_braid]
  simp [l.tgt_braid, l.src_braid, l.prod_assoc]

def Inter (f g : C.Arr) : Prop :=
  (Sheet.Arr.comp ((l.L f.tgt).arr g) ((l.R g.src).arr f)) = (Sheet.Arr.comp ((l.R g.tgt).arr f) ((l.L f.src).arr g))

theorem inter_symm (h : l.Inter g f) : l.Inter f g := by
  unfold Inter at *
  apply l.braid_cancel (X := f.tgt) (Y := g.tgt) (by simp) (by simp)
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR]
  conv => rhs; rw [← comp_assoc, l.braidR, comp_assoc, l.braidL]
  rw [← comp_assoc, ← h, comp_assoc]

def Slides (f : C.Arr) : Prop :=
  ∀ ⦃Y : C.Ob⦄ ⦃V⦄, V ≤ Y.full →
    ((l.R Y).arr f).map ((l.L f.src).cut V) ≤ (l.L f.tgt).cut V

theorem inter_of (slide : l.Slides f) (wire : ∀ g, w.Has g → l.Inter f g) (g) :
    l.Inter f g :=
  w.natural (l.L f.src) (l.L f.tgt) (fun Y => (l.R Y).arr f)
    (fun _ => by simp) wire (fun _ _ hv => slide hv) g

theorem slides_wire (wf : w.Has f) : l.Slides f := by
  intro Y V hv
  rw [l.right Y wf, l.cutL _ hv, l.cutL _ hv]
  exact l.slide wf hv

theorem inter_wire (wf : w.Has f) (g) : l.Inter f g := by
  refine l.inter_of (l.slides_wire wf) ?_ g
  intro a wa
  unfold Inter
  rw [l.right _ wf, l.right _ wf, l.arrL _ wa, l.arrL _ wa]
  exact l.interchange wf wa

theorem inter_of_slides (hf : l.Slides f) (g) : l.Inter f g :=
  l.inter_of hf (fun _ wa => l.inter_symm (l.inter_wire wa _)) g
end Lift
end Whiskering
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WireAction.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}
namespace Action
variable {w} (A : w.Action D)

theorem src_arr (wf : w.Has f) : (A.arr f).src = A.ob f.src := (A.laws.arr_on wf).src

theorem tgt_arr (wf : w.Has f) : (A.arr f).tgt = A.ob f.tgt := (A.laws.arr_on wf).tgt

theorem arr_par (p : f.Par g) (wf : w.Has f) (wg : w.Has g) :
    (A.arr f).Par (A.arr g) := by
  constructor
  · rw [A.src_arr wf, A.src_arr wg, p.src]
  · rw [A.tgt_arr wf, A.tgt_arr wg, p.tgt]

theorem cut_mono (h : U ≤ V) (hv : V ≤ X.full) : A.cut X U ≤ A.cut X V :=
  inf_eq_left.mp (by rw [← A.laws.cut_inf (h.trans hv) hv, inf_eq_left.mpr h])

theorem cut_le (hu : U ≤ X.full) : A.cut X U ≤ (A.ob X).full :=
  (A.cut_mono hu le_rfl).trans (A.laws.cut_full _).le

theorem cut_le_src (wf : w.Has f) (hu : U ≤ f.src.full) :
    A.cut f.src U ≤ (A.arr f).src.full := by
  rw [A.src_arr wf]; exact A.cut_le hu

theorem cut_ker (wf : w.Has f) : A.cut f.src f.ker = (A.arr f).ker := by
  rw [Arr.ker, A.laws.cut_comap wf bot_le, A.laws.cut_bot]; rfl

theorem surj (wf : w.Has f) (hu : U ≤ f.src.full) (hs : f.map U = f.tgt.full) :
    (A.arr f).map (A.cut f.src U) = (A.arr f).tgt.full := by
  rw [← A.laws.cut_map wf hu, hs, A.laws.cut_full, A.tgt_arr wf]

theorem exists_cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    ∃ g, Cover g (A.cut a.src U) (A.arr a) (A.arr b) := by
  apply Cover.exists_of_ker _ (A.cut_le_src wa h.full)
    (A.surj wa h.full (by rw [h.surj, h.src]))
  · rw [← A.cut_ker wa, ← A.laws.cut_inf h.full a.ker_le_full, ← A.cut_ker wb, h.mid]
    exact A.cut_mono h.ker b.ker_le_full
  · rw [A.src_arr wa, A.src_arr wb, h.mid]

theorem cut_sup (hu : U ≤ X.full) (hv : V ≤ X.full) :
    A.cut X (U ⊔ V) = A.cut X U ⊔ A.cut X V := by
  have huv := sup_le hu hv
  refine le_antisymm ?_ (sup_le (A.cut_mono le_sup_left huv) (A.cut_mono le_sup_right huv))
  let p := X.fst X
  let q := X.snd X
  have wp : w.Has p := w.fst ..
  have wq : w.Has q := w.snd ..
  have par : p.Par q := ⟨rfl,rfl⟩
  have le : U ⊔ V ≤ (p + q).map (p.comap U ⊓ q.comap V) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Cut.mem_sup.mp hz
    rw [mem_map]
    refine ⟨X.zip X x y, ?_⟩
    simpa [Cut.mem_inf, mem_comap, p, q, id_apply (hu hx), id_apply (hv hy)] using And.intro hx hy
  refine (A.cut_mono le (map_le_full ..)).trans ?_
  rw [A.laws.cut_map (w.add par wp wq) (inf_le_left.trans (p.comap_le_full _)),
    A.laws.arr_add par wp wq, src_add, A.laws.cut_inf (p.comap_le_full _) (q.comap_le_full _),
    A.laws.cut_comap wp hu, par.src, A.laws.cut_comap wq hv]
  rintro _ ⟨z,hz,rfl⟩
  rw [add_apply (A.arr_par par wp wq)]
  exact Cut.add_mem_sup hz.1.2 hz.2.2
end Action
end Wires
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Extend.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}
namespace Action
variable {w} (A : w.Action D)

def extArr (f : C.Arr) : D.Arr :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose

theorem graph (f : C.Arr) : Cover (A.extArr f) (A.cut ((Sheet.HasPlus.plus f.src f.tgt)) f.graph)
    (A.arr (f.src.fst f.tgt)) (A.arr (f.src.snd f.tgt)) :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose_spec

@[simp] theorem src_extArr (f : C.Arr) : (A.extArr f).src = A.ob f.src :=
  (A.graph f).src.symm.trans (A.tgt_arr (w.fst ..))

@[simp] theorem tgt_extArr (f : C.Arr) : (A.extArr f).tgt = A.ob f.tgt :=
  (A.graph f).tgt.symm.trans (A.tgt_arr (w.snd ..))

theorem test (wa : w.Has a) (wb : w.Has b) (h : Test f U a b) :
    Test (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  refine ⟨?_, ?_, ?_, A.cut_le_src wa h.full, ?_⟩
  · rw [A.src_arr wa, A.src_arr wb, h.mid]
  · rw [A.tgt_arr wa, h.src, src_extArr]
  · rw [A.tgt_arr wb, h.tgt, tgt_extArr]
  have wp := w.pair h.mid wa wb
  have tgt : (a.pair b).tgt = (Sheet.HasPlus.plus f.src f.tgt) := by rw [tgt_pairP, h.src, h.tgt]
  have map : (A.arr (a.pair b)).map (A.cut (a.pair b).src U) ≤
      A.cut ((Sheet.HasPlus.plus f.src f.tgt)) f.graph := by
    rw [← A.laws.cut_map wp h.full, tgt]
    exact A.cut_mono h.graph f.graph_le_full
  intro x hx
  have e := (A.graph f).eq _ (map ⟨x,hx,rfl⟩)
  rw [← comp_apply (A.arr _) _ x, ← comp_apply (A.arr _) _ x,
    ← A.laws.arr_comp _ (w.fst ..) wp, ← A.laws.arr_comp _ (w.snd ..) wp,
    fst_comp_pairP h.src h.tgt, snd_comp_pair h.src h.tgt h.mid] at e
  · exact e
  all_goals exact tgt

theorem cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    Cover (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  have t := A.test wa wb h.toTest
  refine ⟨t, ?_⟩
  rw [← t.src]
  exact A.surj wa h.full (by rw [h.surj, h.src])

theorem agrees (wf : w.Has f) : A.extArr f = A.arr f := by
  have h : Cover (A.extArr f) (A.cut f.src f.src.full)
      (A.arr f.src.id) (A.arr f) :=
    A.cover (w.id _) wf (Cover.self f)
  rw [A.laws.cut_full, A.laws.arr_id, ← A.src_arr wf] at h
  exact h.unique (Cover.self _).toTest

theorem extArr_par (p : f.Par g) : (A.extArr f).Par (A.extArr g) := by
  simp [p.src, p.tgt]

theorem extArr_add (p : f.Par g) :
    A.extArr (f + g) = A.extArr f + A.extArr g := by
  obtain ⟨U,a,b,c,wa,wb,wc,q,h,k,L⟩ := w.add_cover p
  refine (A.cover wa (w.add q wb wc) L).ext (by simp) ?_
  intro x hx
  rw [add_apply (A.extArr_par p),
    (A.cover wa wb h).eq x hx, (A.cover wa wc k).eq x hx,
    A.laws.arr_add q wb wc, add_apply (A.arr_par q wb wc)]

theorem extArr_comp (mid : f.tgt = g.src) :
    A.extArr ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (A.extArr g) (A.extArr f)) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k,L⟩ := w.comp_cover mid
  refine (A.cover wa wc L).ext (by simp) ?_
  intro x hx
  rw [comp_apply, (A.cover wa wb h).eq x hx]
  exact (A.test wb wc k).eq x (h.mid ▸ hx)

def extend : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := A.ob
  arr := A.extArr
  src_arr := A.src_extArr
  tgt_arr := A.tgt_extArr
  arr_id' X _ := (A.agrees (w.id X)).trans (A.laws.arr_id X)
  arr_add' _ _ p _ _ := A.extArr_add p
  arr_comp' _ _ mid _ _ _ := A.extArr_comp mid

instance : A.extend.Total := ⟨fun _ => trivial⟩

theorem cut_map_all (hu : U ≤ f.src.full) :
    A.cut f.tgt (f.map U) = (A.extArr f).map (A.cut f.src U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  have le : A.cut f.src U ≤ (A.extArr f).src.full := by
    rw [src_extArr]; exact A.cut_le hu
  rw [h.map hu, (A.cover wa wb h).map le, ← h.tgt,
    A.laws.cut_map wb (inf_le_left.trans (h.mid ▸ h.full)), ← h.mid,
    A.laws.cut_inf h.full (a.comap_le_full _),
    A.laws.cut_comap wa (h.src.symm ▸ hu), h.src]

theorem cut_comap_all (hu : U ≤ f.tgt.full) :
    A.cut f.src (f.comap U) = (A.extArr f).comap (A.cut f.tgt U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  rw [h.comap, (A.cover wa wb h).comap, ← h.src,
    A.laws.cut_map wa (inf_le_left.trans h.full),
    A.laws.cut_inf h.full (h.mid.symm ▸ b.comap_le_full U), h.mid,
    A.laws.cut_comap wb (h.tgt.symm ▸ hu), h.tgt]

def data : A.extend.PPData where
  cut := A.cut
  bot _ := A.laws.cut_bot _
  full _ := A.laws.cut_full _
  sup _ := A.cut_sup
  inf _ := A.laws.cut_inf
  map _ _ := A.cut_map_all
  comap _ _ := A.cut_comap_all

instance : A.extend.PP := A.data.pp

theorem extends_extend : A.Extends A.extend where
  ob _ := rfl
  arr := A.agrees
  cut hu := A.data.cut_eq trivial hu
end Action
end Wires
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskerExist.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Whiskering.Laws
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (h : t.Laws w)

def action (h : t.Laws w) (X : C.Ob) : w.Action C where
  ob := t.prod X
  arr := t.left X
  cut := t.cyl X
  laws := h.act X

def link (Y X : C.Ob) : (h.action Y).extend.Link where
  src := X
  tgt := t.prod X Y
  dom := trivial
  iso := t.braid Y X
  iso_on := h.braid_on ..
  isIso := h.iso_braid ..

def rightMap (h : t.Laws w) (Y : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := t.prod X Y
  arr f := (h.link Y f.src).arr (h.link Y f.tgt) f
  src_arr _ := Map.Link.src_arr ..
  tgt_arr _ := Map.Link.tgt_arr ..
  arr_id' X _ := (h.link Y X).arr_id
  arr_add' f g p _ _ := by
    rw [← p.src, ← p.tgt]
    exact Map.Link.arr_add _ _ f.on_self p.symm
  arr_comp' g f mid _ _ _ := by
    rw [← mid]
    exact Map.Link.arr_comp _ _ _ f.on_self ⟨mid.symm,rfl⟩

instance (Y) : (h.rightMap Y).Total := ⟨fun _ => trivial⟩

def rightData (Y) : (h.rightMap Y).PPData where
  cut X := (h.link Y X).cut
  bot _ := Map.Link.cut_bot _
  full {X} _ := (h.link Y X).cut_full
  sup _ _ _ := Map.Link.cut_sup ..
  inf _ _ _ := Map.Link.cut_inf ..
  map {f _} _ _ _ := (h.link Y f.src).cut_map (h.link Y f.tgt) _ f.on_self
  comap {f _} _ _ _ := (h.link Y f.src).cut_comap (h.link Y f.tgt) _ f.on_self

instance (Y) : (h.rightMap Y).PP := (h.rightData Y).pp

theorem exists_lift : t.Laws w → Nonempty (t.Lift w) := fun h =>
  ⟨{
    toLaws := h
    L X := (h.action X).extend
    R := h.rightMap
    obL _ _ := rfl
    obR _ _ := rfl
    arrL X := (h.action X).extends_extend.arr
    arrR Y f := by
      change (Sheet.Arr.comp (t.braid _ _) ((Sheet.Arr.comp ((h.action Y).extend.arr f) ((t.braid _ _).inv)))) = _
      rw [h.inv_braid]
    cutL X := (h.action X).extends_extend.cut
    cutR Y X U hu := by
      refine ((h.rightData Y).cut_eq trivial hu).trans ?_
      refine ((h.link Y X).cut_eq hu).trans ?_
      exact congrArg (t.braid Y X).map ((h.action Y).extends_extend.cut hu)
  }⟩
end Whiskering.Laws
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskerCoherence.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

theorem LLcut (X Y) (hu : U ≤ Z.full) :
    (l.L (t.prod X Y)).cut U = (l.L X).cut ((l.L Y).cut U) := by
  rw [l.cutL _ hu, l.cutL _ (l.leL Y hu), l.cutL _ hu, l.cyl_prod X Y hu]

theorem LL (X Y f) :
    (l.L (t.prod X Y)).arr f = (l.L X).arr ((l.L Y).arr f) := by
  refine w.arr_eq (l.L (t.prod X Y)) ((l.L X).comp (l.L Y)) ?_ (fun _ _ => l.LLcut X Y) f
  intro a wa
  rw [Map.comp_arr, l.arrL _ wa, l.arrL _ wa, l.arrL X (l.left_wire Y wa), l.left_prod X Y wa]

theorem RLcut_slide_one (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) ≤
      (l.L (t.prod X Z)).cut V := by
  have h := l.slides_wire (l.braid_wire Z X) hv
  rw [l.src_braid, l.tgt_braid] at h
  exact h

theorem RLcut_slide (X Z) (hv : V ≤ Y.full) :
    ((l.R Y).arr (t.braid Z X)).map ((l.L (t.prod Z X)).cut V) =
      (l.L (t.prod X Z)).cut V := by
  refine le_antisymm (l.RLcut_slide_one X Z hv) (le_trans ?_
    (map_mono _ (l.RLcut_slide_one Z X hv)))
  rw [← map_comp, ← Map.arr_compT, l.braid_braid, Map.arr_idT, map_id, l.obR,
    inf_eq_left.mpr (l.leL _ hv)]
  simp [l.src_braid, l.tgt_braid]

theorem RLcut (X Z) (hv : V ≤ Y.full) :
    (l.R Z).cut ((l.L X).cut V) = (l.L X).cut ((l.R Z).cut V) := by
  have le : (l.L Z).cut V ≤ (t.braid Z Y).src.full := by
    rw [l.src_braid]; exact l.leL _ hv
  rw [← l.swapL Z (l.leL X hv), l.hex', map_comp, ← l.LLcut Z X hv,
    l.RLcut_slide X Z hv, l.LLcut X Z hv,
    ← (l.L X).cut_mapT le, l.swapL Z hv]

theorem RL_square (X Z f) :
    (Sheet.Arr.comp (t.braid Z (t.prod X f.tgt)) ((l.L Z).arr ((l.L X).arr f))) =
    (Sheet.Arr.comp ((l.L X).arr ((l.R Z).arr f)) (t.braid Z (t.prod X f.src))) := by
  have e := l.inter_wire (l.braid_wire Z X) f
  unfold Inter at e
  rw [l.src_braid, l.tgt_braid] at e
  rw [l.hex', l.hex', ← l.LL, comp_assoc, ← e, l.LL, ← comp_assoc,
    ← Map.arr_compT, l.braidL, Map.arr_compT, comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

theorem RL (X Z f) :
    (l.R Z).arr ((l.L X).arr f) = (l.L X).arr ((l.R Z).arr f) := by
  rw [l.arrR, Map.src_arr, Map.tgt_arr, l.obL, l.obL, ← comp_assoc, l.RL_square,
    comp_assoc, l.braid_braid, comp_id]
  simp [l.prod_assoc]

theorem RRcut (Y Z) (hu : U ≤ X.full) :
    (l.R Z).cut ((l.R Y).cut U) = (l.R (t.prod Y Z)).cut U := by
  have le (T) : (l.L T).cut U ≤ (t.braid T X).src.full := by
    rw [l.src_braid]; exact l.leL _ hu
  rw [← l.swapL Y hu, (l.R Z).cut_mapT (le Y), l.RLcut Y Z hu,
    ← l.swapL Z hu, (l.L Y).cut_mapT (le Z), ← l.LLcut Y Z hu, ← map_comp,
    ← l.hex, l.swapL _ hu]

theorem RR (Y Z f) :
    (l.R Z).arr ((l.R Y).arr f) = (l.R (t.prod Y Z)).arr f := by
  rw [l.arrR Y, Map.arr_compT, Map.arr_compT, l.RL,
    l.arrR Z f, Map.arr_compT, Map.arr_compT, ← l.LL, l.arrR (t.prod Y Z),
    l.hex Y Z f.tgt, l.hex' Y Z f.src]
  · simp only [comp_assoc]
  all_goals simp [l.src_braid, l.tgt_braid]

theorem unitLcut (hu : U ≤ X.full) : (l.L t.unit).cut U = U := by
  rw [l.cutL _ hu, l.cyl_unit hu]

theorem unitL (f) : (l.L t.unit).arr f = f := by
  refine w.arr_eq (l.L t.unit) C.idMap ?_ (fun _ _ => l.unitLcut) f
  intro a wa
  rw [l.arrL _ wa, l.left_unit wa]; rfl

include l in
theorem unit_braid (X : C.Ob) : t.braid X t.unit = X.id := by
  have r : (l.R t.unit).arr (t.braid X t.unit) = t.braid X t.unit := by
    rw [l.arrR, l.src_braid, l.tgt_braid, l.prod_unit, l.unit_prod, l.unitL,
      ← comp_assoc, l.braid_braid, id_comp]
    rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  have s : (t.braid X t.unit).src = X := by rw [l.src_braid, l.prod_unit]
  refine l.braid_cancel (X := X) (Y := t.unit) ?_ ?_ ?_
  · rw [l.tgt_braid, l.unit_prod, l.prod_unit]
  · rw [tgt_id, l.prod_unit]
  · rw [comp_id s]
    have e := l.hex' t.unit t.unit X
    rw [l.unit_prod, l.unitL, r] at e
    exact e.symm

theorem unitRcut (hu : U ≤ X.full) : (l.R t.unit).cut U = U := by
  have e := l.swapR t.unit hu
  have le := l.leR t.unit hu
  rw [l.prod_unit] at le
  rwa [l.unit_braid, map_id, inf_eq_left.mpr le, l.unitLcut hu] at e

theorem unitR (f) : (l.R t.unit).arr f = f := by
  have e := l.braidR t.unit f
  rwa [l.unit_braid, l.unit_braid,
    id_comp (by simp [l.prod_unit]), l.unitL, comp_id rfl] at e
end Whiskering.Lift
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskerRects.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def box (X Y) (U V) := (l.R Y).cut U ⊓ (l.L X).cut V

theorem box_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    l.box X Y U V = t.rect X Y U V := by
  rw [box, l.cutR _ hu, l.cutL _ hv]; rfl

theorem box_full_left (X) (hv : V ≤ Y.full) :
    l.box X Y X.full V = (l.L X).cut V := by
  rw [box, l.fullR, inf_eq_right.mpr (l.leL X hv)]

theorem box_full_right (hu : U ≤ X.full) (Y) :
    l.box X Y U Y.full = (l.R Y).cut U := by
  rw [box, l.fullL, inf_eq_left.mpr (l.leR Y hu)]

theorem box_le (hu : U ≤ X.full) (Y V) :
    l.box X Y U V ≤ (t.prod X Y).full :=
  inf_le_left.trans (l.leR Y hu)

theorem box_mono (X Y) (h : U ≤ V) (W) : l.box X Y U W ≤ l.box X Y V W :=
  inf_le_inf (Map.cut_mono _ h) le_rfl

theorem swap_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (t.braid X Y).map (l.box X Y U V) = l.box Y X V U := by
  rw [box, box, map_inf, l.swapR Y hu, l.swapL X hv, inf_comm]
  rw [(l.iso_braid X Y).1]; exact bot_le

theorem box_inf (hu : U ≤ X.full) (hv : V ≤ X.full) (Y W) :
    l.box X Y (U ⊓ V) W = l.box X Y U W ⊓ l.box X Y V W := by
  rw [box, Map.cut_infT _ hu hv, box, box, inf_inf_inf_comm, inf_idem]

theorem box_assoc (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Z.full) :
    l.box (t.prod X Y) Z (l.box X Y U V) W =
      l.box X (t.prod Y Z) U (l.box Y Z V W) := by
  unfold box
  rw [Map.cut_infT _ (l.leR Y hu) (l.leL X hv), Map.cut_infT _ (l.leR Z hv) (l.leL Y hw),
    l.RRcut Y Z hu, l.RLcut X Z hv, l.LLcut X Y hw, inf_assoc]

theorem ker_box (hu : U ≤ f.src.full) (Y V) :
    l.box f.src Y U V ⊓ ((l.R Y).arr f).ker = l.box f.src Y (U ⊓ f.ker) V := by
  rw [box, box, ← Map.cut_kerT, Map.cut_infT _ hu (ker_le_full _),
    inf_right_comm]

theorem comap_box (hf : l.Slides f) (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    l.box f.src Y (f.comap U) V = (l.L f.src).cut V ⊓
      ((l.R Y).arr f).comap (l.box f.tgt Y U V) := by
  have le : (l.L f.src).cut V ≤ ((l.R Y).arr f).src.full := by
    rw [Map.src_arr, l.obR]
    exact l.leL _ hv
  rw [box, box, Map.cut_comapT _ hu, comap_inf, inf_left_comm ((l.L f.src).cut V),
    inf_eq_left.mpr ((map_le_iff_le_comap le).mp (hf hv))]
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [C.Length] (r : t.RankTest len)
include r

theorem box_len (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (l.box X Y U V) = len U * len V := by rw [l.box_eq hu hv, r hu hv]
variable [C.Ranked]

omit r in
private theorem eq (h : U ≤ V) (e : len U = len V) : U = V :=
  h.eq_or_lt.resolve_right fun h => (Ranked.strict h).ne e

theorem box_sup (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    l.box X Y (U ⊔ V) W = l.box X Y U W ⊔ l.box X Y V W := by
  symm
  refine eq (sup_le (l.box_mono X Y le_sup_left W) (l.box_mono X Y le_sup_right W)) ?_
  apply add_left_cancel (a := len (l.box X Y U W ⊓ l.box X Y V W))
  rw [len_val, ← l.box_inf hu hv, l.box_len r hu hw, l.box_len r hv hw,
    l.box_len r (inf_le_left.trans hu) hw, l.box_len r (sup_le hu hv) hw,
    ← add_mul, ← add_mul, len_val]

omit [C.Ranked] r in
private theorem nullity (hu : U ≤ f.src.full) : len (f.map U) + len (U ⊓ f.ker) = len U :=
  (Length.charge C).map f hu

theorem map_box_of (hf : l.Slides f) (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V := by
  apply eq
  · apply le_inf
    · rw [Map.cut_mapT _ hu]
      exact map_mono _ inf_le_left
    · exact (map_mono _ inf_le_right).trans (hf hv)
  · have le : l.box f.src Y U V ≤ ((l.R Y).arr f).src.full := by
      rw [Map.src_arr, l.obR]; exact l.box_le hu Y V
    apply add_right_cancel (b := len (l.box f.src Y U V ⊓ ((l.R Y).arr f).ker))
    rw [nullity le, l.ker_box hu, l.box_len r hu hv, l.box_len r (map_le_full ..) hv,
      l.box_len r (inf_le_left.trans hu) hv, ← add_mul, nullity hu]

theorem slides (f) : l.Slides f := by
  intro Y V hv
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  have e := l.map_box_of r (l.slides_wire wa) h.full hv
  rw [h.surj, h.src, l.box_full_left _ hv] at e
  rw [← e]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [(h.pp (l.R Y)).eq x hx.1, ← h.tgt]
  have hx' : x ∈ (l.L b.src).cut V := by rw [← h.mid]; exact hx.2
  exact l.slides_wire wb hv ⟨x,hx',rfl⟩

theorem inter (f g) : l.Inter f g :=
  l.inter_of_slides (l.slides r f) g

theorem mapR_box (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V :=
  l.map_box_of r (l.slides r _) hu hv

theorem mapL_box (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    ((l.L X).arr g).map (l.box X g.src U V) = l.box X g.tgt U (g.map V) := by
  rw [← l.swap_box hv hu, ← map_comp, ← l.braidR, map_comp, l.mapR_box r hv hu,
    l.swap_box (map_le_full ..) hu]
end Whiskering.Lift
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskerTensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def tensorArr (f g : C.Arr) :=
  (Sheet.Arr.comp ((l.L f.tgt).arr g) ((l.R g.src).arr f))

@[simp] theorem src_tensorArr (f g) : (l.tensorArr f g).src = t.prod f.src g.src := by
  simp [tensorArr]

@[simp] theorem tgt_tensorArr (f g) : (l.tensorArr f g).tgt = t.prod f.tgt g.tgt := by
  simp [tensorArr]

@[simp] theorem tensorL (X : C.Ob) (g) : l.tensorArr X.id g = (l.L X).arr g := by
  simp [tensorArr, Map.arr_idT]

@[simp] theorem tensorR (f) (Y : C.Ob) : l.tensorArr f Y.id = (l.R Y).arr f := by
  simp [tensorArr, Map.arr_idT]

theorem tensorAssoc (f g h) :
    l.tensorArr (l.tensorArr f g) h = l.tensorArr f (l.tensorArr g h) := by
  rw [tensorArr, tgt_tensorArr]
  conv => rhs; rw [tensorArr, src_tensorArr]
  unfold tensorArr
  rw [l.LL, Map.arr_compT, l.RL, l.RR, Map.arr_compT, comp_assoc]
  all_goals simp

theorem tensorAdd (p : f.Par g) (h) :
    l.tensorArr (f + g) h = l.tensorArr f h + l.tensorArr g h := by
  unfold tensorArr
  rw [tgt_add, Map.arr_addT _ p, comp_add _ (Map.arr_par _ p), p.tgt]
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [C.Length] [C.Ranked] (r : t.RankTest len)
include r

theorem tensorBraid (f g) :
    (Sheet.Arr.comp (t.braid f.tgt g.tgt) (l.tensorArr f g)) =
      (Sheet.Arr.comp (l.tensorArr g f) (t.braid f.src g.src)) := by
  have e := l.inter r g f
  unfold Inter at e
  unfold tensorArr
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR, ← comp_assoc, e]

theorem tensorComp {h k : C.Arr} (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    l.tensorArr ((Sheet.Arr.comp f g)) ((Sheet.Arr.comp h k)) = (Sheet.Arr.comp (l.tensorArr f h) (l.tensorArr g k)) := by
  have i := l.inter r f k
  unfold Inter at i
  unfold tensorArr
  rw [tgt_comp, src_comp, Map.arr_compT _ e', Map.arr_compT _ e, comp_assoc]
  rw [← comp_assoc ((l.L f.tgt).arr k), i, e', e]
  simp only [comp_assoc]

abbrev tensor : C.Tensor where
  obMonoid := {
    one := t.unit
    mul := t.prod
    one_mul := l.unit_prod
    mul_one := l.prod_unit
    mul_assoc := l.prod_assoc
  }
  arrMonoid := {
    one := t.unit.id
    mul := l.tensorArr
    one_mul f := (l.tensorL _ f).trans (l.unitL f)
    mul_one f := (l.tensorR f _).trans (l.unitR f)
    mul_assoc := l.tensorAssoc
  }
  braid := t.braid
  src_mul := l.src_tensorArr
  tgt_mul := l.tgt_tensorArr
  id_one := rfl
  id_mul X Y := by
    change (t.prod X Y).id = l.tensorArr X.id Y.id
    rw [l.tensorL, Map.arr_idT, l.obL]
  comp_mul_comp := l.tensorComp r
  addMul := l.tensorAdd
  braid_on := l.braid_on
  braid_braid X Y := l.braid_braid Y X
  braid_nat := l.tensorBraid r
  braid_mul X Y Z := by
    change t.braid (t.prod X Y) Z =
      (Sheet.Arr.comp (l.tensorArr (t.braid X Z) Y.id) (l.tensorArr X.id (t.braid Y Z)))
    rw [l.tensorR, l.tensorL]; exact l.hex ..

def template : @RectTemplate C (l.tensor r) :=
  let := l.tensor r
  {
    op := l.box
    unit hu := (l.box_full_right hu t.unit).trans (l.unitRcut hu)
    assoc := l.box_assoc
    full X Y := (l.box_full_left X le_rfl).trans (l.fullL X Y)
    sup := l.box_sup r
    map {f g _ _} hu hv := by
      change (l.tensorArr f g).map _ = _
      rw [tensorArr, map_comp, l.mapR_box r hu hv, l.mapL_box r (map_le_full ..) hv]
    swap := l.swap_box
  }
include l

theorem hasExtension : t.HasExtension w := by
  let := l.tensor r
  let := (l.template r).rectangle
  have mul {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      U * V = l.box X Y U V := (l.template r).mul_eq hu hv
  have left (X : C.Ob) {Y : C.Ob} {V} (hv : V ≤ Y.full) :
      X.full * V = (l.L X).cut V := (mul le_rfl hv).trans (l.box_full_left X hv)
  have right {X : C.Ob} {U} (Y : C.Ob) (hu : U ≤ X.full) :
      U * Y.full = (l.R Y).cut U := (mul hu le_rfl).trans (l.box_full_right hu Y)
  refine ⟨l.tensor r, (l.template r).rectangle, ?_, ?_⟩
  · exact {
      inf_mul := fun hu hv hw => by
        rw [mul (inf_le_left.trans hu) hw, mul hu hw, mul hv hw, l.box_inf hu hv]
      comap_mul := fun {f Y _ _} hu hv => by
        rw [mul (comap_le_full ..) hv, mul hu hv, left _ hv,
          show f * Y.id = _ from l.tensorR f Y, l.comap_box (l.slides r f) hu hv]
      exchange := fun hu hv => by rw [right _ hu, left _ hv, mul hu hv]; rfl
    }
  · exact {
      one := rfl
      mul _ _ := rfl
      swap _ _ := rfl
      left X _ wg := (l.tensorL X _).trans (l.arrL X wg)
      right Y wf := (l.tensorR _ Y).trans (l.right Y wf)
      cyl X _ _ hv := (left X hv).trans (l.cutL X hv)
      cylR Y hu := (right Y hu).trans (l.cutR Y hu)
      rect hu hv := (mul hu hv).trans (l.box_eq hu hv)
    }
end Whiskering.Lift
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.WhiskeringService.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder

theorem whiskering_available : Whiskering.Available where
  hasExtension h r := by
    obtain ⟨l⟩ := h.exists_lift
    exact l.hasExtension r
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end
