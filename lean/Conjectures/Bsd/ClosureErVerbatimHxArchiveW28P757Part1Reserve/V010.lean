import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V009
import Mathlib.Basic.Finite.Sum

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

-- OAI.NumberTheory.RankCircuits.Rectangle.Manifest
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace NF
open Classical

instance (k : NF) (P I : Obj.{0}) : Zero (Arr P (mat k I I)) := ⟨iconst P 0⟩

instance (k : NF) (P I : Obj.{0}) : One (Arr P (mat k I I)) := ⟨iconst P 1⟩

def brAdd (k : NF) (P I : Obj.{0}) (x y : Arr P (mat k I I)) : Arr P (mat k I I) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2+ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aI, hI⟩ := (rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3, ax, hx⟩ := (rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))


instance (k : NF) (P I : Obj.{0}) : Add (Arr P (mat k I I)) := ⟨brAdd k P I⟩

def brSub (k : NF) (P I : Obj.{0}) (x y : Arr P (mat k I I)) : Arr P (mat k I I) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2-ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aI, hI⟩ := (rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3, ax, hx⟩ := (rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))


instance (k : NF) (P I : Obj.{0}) : Sub (Arr P (mat k I I)) := ⟨brSub k P I⟩

def brNeg (k : NF) (P I : Obj.{0}) (x : Arr P (mat k I I)) : Arr P (mat k I I) :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) (Arr P (mat k I I)) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aI, hI⟩ := (rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3, ax, hx⟩ := (rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hP.reidx r2).reidx r3)) (hI.reidx r3)) hx) (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))))


instance (k : NF) (P I : Obj.{0}) : Neg (Arr P (mat k I I)) := ⟨brNeg k P I⟩

def brSMul (k : NF) (P I : Obj.{0}) (x : K k) (y : Arr P (mat k I I)) : Arr P (mat k I I) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (push _ _ (Arr P (mat k I I)) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) (Arr P (mat k I I)) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aI, hI⟩ := (rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3, ax, hx⟩ := (rep_K ((hk.reidx r1).reidx r2)).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hI.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hI.reidx r3).reidx r4) ((hI.reidx r3).reidx r4))))


instance (k : NF) (P I : Obj.{0}) : SMul (K k) (Arr P (mat k I I)) := ⟨brSMul k P I⟩

def brMul (k : NF) (P I : Obj.{0}) (x y : Arr P (mat k I I)) (h : IsHFinite I) : Arr P (mat k I I) :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) // Finite ρ.1.1.2 } (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => (letI := ρ.2; letI := Fintype.ofFinite ρ.1.1.1.2; ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) (push _ _ (Arr P (mat k I I)) (push _ _ (Arr P (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) I) x) y) h) (Arr P (mat k I I)) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aI, hI⟩ := (rep_std r1.stage (Type 0)).exists_rep I
    obtain ⟨r3, ax, hx⟩ := (rep_arr (hP.reidx r2) (rep_mat ((hk.reidx r1).reidx r2) hI hI)).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) (hI.reidx r3) (hI.reidx r3))).exists_rep y
    obtain ⟨r5, _, ah⟩ := reindex_of_eventually ((rep_finite ((hI.reidx r3).reidx r4)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hI.reidx r3).reidx r4).reidx r5)) ((hx.reidx r4).reidx r5)) (hy.reidx r5))) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((hI.reidx r3).reidx r4).reidx r5) (((hI.reidx r3).reidx r4).reidx r5))))


instance (k : NF) (P I : Obj.{0}) [h : HFinite I] : Mul (Arr P (mat k I I)) := ⟨fun x y => brMul k P I x y h.out⟩

instance (k : NF) (P Q I : Obj.{0}) : Zero (Arr P (Arr Q (mat k I I))) := ⟨iconst P (iconst Q 0)⟩

instance (k : NF) (P Q I : Obj.{0}) : One (Arr P (Arr Q (mat k I I))) := ⟨iconst P (iconst Q 1)⟩

def locAdd (k : NF) (P Q I : Obj.{0}) (x y : Arr P (Arr Q (mat k I I))) : Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.2+ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aQ, hQ⟩ := (rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3, aI, hI⟩ := (rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4, ax, hx⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5, ay, hy⟩ := (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))


instance (k : NF) (P Q I : Obj.{0}) : Add (Arr P (Arr Q (mat k I I))) := ⟨locAdd k P Q I⟩

def locSub (k : NF) (P Q I : Obj.{0}) (x y : Arr P (Arr Q (mat k I I))) : Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.2-ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aQ, hQ⟩ := (rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3, aI, hI⟩ := (rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4, ax, hx⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5, ay, hy⟩ := (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))


instance (k : NF) (P Q I : Obj.{0}) : Sub (Arr P (Arr Q (mat k I I))) := ⟨locSub k P Q I⟩

def locNeg (k : NF) (P Q I : Obj.{0}) (x : Arr P (Arr Q (mat k I I))) : Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aQ, hQ⟩ := (rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3, aI, hI⟩ := (rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4, ax, hx⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hP.reidx r2).reidx r3).reidx r4)) ((hQ.reidx r3).reidx r4)) (hI.reidx r4)) hx) (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))))


instance (k : NF) (P Q I : Obj.{0}) : Neg (Arr P (Arr Q (mat k I I))) := ⟨locNeg k P Q I⟩

def locSMul (k : NF) (P Q I : Obj.{0}) (x : K k) (y : Arr P (Arr Q (mat k I I))) : Arr P (Arr Q (mat k I I)) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aQ, hQ⟩ := (rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3, aI, hI⟩ := (rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4, ax, hx⟩ := (rep_K (((hk.reidx r1).reidx r2).reidx r3)).exists_rep x
    obtain ⟨r5, ay, hy⟩ := (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hP.reidx r2).reidx r3).reidx r4).reidx r5)) (((hQ.reidx r3).reidx r4).reidx r5)) ((hI.reidx r4).reidx r5)) (hx.reidx r5)) hy) (rep_arr ((((hP.reidx r2).reidx r3).reidx r4).reidx r5) (rep_arr (((hQ.reidx r3).reidx r4).reidx r5) (rep_mat (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hI.reidx r4).reidx r5) ((hI.reidx r4).reidx r5)))))


instance (k : NF) (P Q I : Obj.{0}) : SMul (K k) (Arr P (Arr Q (mat k I I))) := ⟨locSMul k P Q I⟩

def locMul (k : NF) (P Q I : Obj.{0}) (x y : Arr P (Arr Q (mat k I I))) (h : IsHFinite I) : Arr P (Arr Q (mat k I I)) :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 } (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (fun ρ => (letI := ρ.2; letI := Fintype.ofFinite ρ.1.1.1.2; ρ.1.1.2*ρ.1.2)) (assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (Arr P (Arr Q (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) P) Q) I) x) y) h) (Arr P (Arr Q (mat k I I))) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aP, hP⟩ := (rep_std j (Type 0)).exists_rep P
    obtain ⟨r2, aQ, hQ⟩ := (rep_std r1.stage (Type 0)).exists_rep Q
    obtain ⟨r3, aI, hI⟩ := (rep_std r2.stage (Type 0)).exists_rep I
    obtain ⟨r4, ax, hx⟩ := (rep_arr ((hP.reidx r2).reidx r3) (rep_arr (hQ.reidx r3) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) hI hI))).exists_rep x
    obtain ⟨r5, ay, hy⟩ := (rep_arr (((hP.reidx r2).reidx r3).reidx r4) (rep_arr ((hQ.reidx r3).reidx r4) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (hI.reidx r4) (hI.reidx r4)))).exists_rep y
    obtain ⟨r6, _, ah⟩ := reindex_of_eventually ((rep_finite ((hI.reidx r4).reidx r5)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.1.1.2 → ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.1.2.K))) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r6.stage)) ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) (((((hP.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((hQ.reidx r3).reidx r4).reidx r5).reidx r6)) (((hI.reidx r4).reidx r5).reidx r6)) ((hx.reidx r5).reidx r6)) (hy.reidx r6))) (rep_arr (((((hP.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (rep_arr ((((hQ.reidx r3).reidx r4).reidx r5).reidx r6) (rep_mat ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((hI.reidx r4).reidx r5).reidx r6) (((hI.reidx r4).reidx r5).reidx r6)))))


instance (k : NF) (P Q I : Obj.{0}) [h : HFinite I] : Mul (Arr P (Arr Q (mat k I I))) := ⟨fun x y => locMul k P Q I x y h.out⟩

def diff (k : NF) (p : HPrime) : fixed Real :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes)) (fun ρ => ℝ) (fun ρ => diffLog ρ.1.2.K ρ.2) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ap, hp⟩ := (rep_std j Nat.Primes).exists_rep p
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hp) (rep_std r1.stage Real))


def IntegralAt (k : NF) (p : HPrime) {I J : Obj.{0}} (A : k.mat I J) : Prop :=
  readProp ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K)) (fun ρ => ∀ (v : FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2) i j, ‖v (ρ.2 i j)‖ ≤ 1) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) J) A)


def asHigh (k : NF) {p : HPrime} (v : k.fin p) (e : Hy ℕ) (g : k.Gal) : Gal k :=
  Prog.read ((ρ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (FinEmb ρ.1.2.K ρ.2))) × (Nat))) × (ρ.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.2.K) (fun ρ => (frobeniusAt ρ.1.1.2)^ρ.1.2 * ρ.2) (push _ _ (Gal k) (push _ _ (fixed Nat) (push _ _ (fin k p) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) v) e) g) (Gal k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ap, hp⟩ := (rep_std j Nat.Primes).exists_rep p
    obtain ⟨r2, av, hv⟩ := (rep_fin (hk.reidx r1) hp).exists_rep v
    obtain ⟨r3, ae, he⟩ := (rep_std r2.stage Nat).exists_rep e
    obtain ⟨r4, ag, hg⟩ := (rep_Gal (((hk.reidx r1).reidx r2).reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hp.reidx r2).reidx r3).reidx r4)) ((hv.reidx r3).reidx r4)) (he.reidx r4)) hg) (rep_Gal ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)))


def primePow (k : NF) (p : HPrime) (e : Hy ℤ) : K k :=
  Prog.read ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (Int)) (fun ρ => ρ.1.1.2.K) (fun ρ => (ρ.1.2.val : ρ.1.1.2.K)^ρ.2) (push _ _ (fixed Int) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) e) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ap, hp⟩ := (rep_std j Nat.Primes).exists_rep p
    obtain ⟨r2, ae, he⟩ := (rep_std r1.stage Int).exists_rep e
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hp.reidx r2)) he) (rep_K ((hk.reidx r1).reidx r2)))


def heightAll {k : NF} {I : Obj.{0}} (A : Arr k.Gal (k.mat I I)) : fixed Real :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × ((ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ u, rowHt (ρ.2 u)) (push _ _ (Arr (Gal k) (mat k I I)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aA, hA⟩ := (rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hI.reidx r2)) hA) (rep_std r2.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_heightAll {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {A : Arr (Gal k) (mat k I I)} {aA : (i : Sample) → ((ak i).K ≃ₐ[ℚ] (ak i).K) → Matrix (aI i) (aI i) (ak i).K} (hA : Rep j A aA) :
    Rep j (heightAll A) (fun i => ⨆ u, rowHt ((aA i) u)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hA)

def localCore (k : NF) {p : HPrime} {I : Obj.{0}} (A : Arr (k.fin p) (Arr k.Gal (k.mat I I))) : Prop :=
  readProp ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (Type 0))) × (FinEmb ρ.1.1.2.K ρ.1.2 → (ρ.1.1.2.K ≃ₐ[ℚ] ρ.1.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (σ : ρ.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.2.K) i j, ‖v (σ (ρ.2 v σ i j))‖ ≤ 1) (push _ _ (Arr (fin k p) (Arr (Gal k) (mat k I I))) (push _ _ (fixed (Type 0)) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) I) A)


variable {k : NF} {I : Obj.{0}}
theorem row_nonneg (A : k.mat I I) : 0 ≤ ht A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  exact (ple (pz _) (rep_ht hk hI hI hA)).mpr (Eventually.of_forall fun _ => rowHt_nonneg _)

theorem price_le_row {A : k.mat I I} (h : OK A) : price A ≤ ht A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  apply (ple (rep_price hk hI hI hA) (rep_ht hk hI hI hA)).mpr
  exact ((rep_OK hk hI hI hA).mp h).mono fun _ he => he.rowPrice_le

theorem total_nonneg [hf : HFinite I] (A : Arr k.Gal (k.mat I I)) : 0 ≤ total A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  apply (ple (pz _) (rep_total hk hI hI (rep_Gal hk) hA)).mpr
  filter_upwards [(rep_finite hI).mp hf.out] with i hi
  exact commonPrice_nonneg _

theorem all_nonneg (A : Arr k.Gal (k.mat I I)) : 0 ≤ heightAll A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_arr (rep_Gal (hk.reidx r1)) (rep_mat (hk.reidx r1) hI hI)).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  apply (ple (pz _) (rep_heightAll hk hI hA)).mpr
  exact Eventually.of_forall fun i => Real.iSup_nonneg (fun x => rowHt_nonneg (aA i x))

theorem total_const (A : k.mat I I) : total (iconst k.Gal A) = price A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  have hg := rep_Gal hk
  have hc := rep_iconst hg (rep_mat hk hI hI) hA
  apply ((rep_total hk hI hI hg hc).eq_iff (rep_price hk hI hI hA)).mpr
  exact Eventually.of_forall fun _ => commonPrice_const _ _

theorem height_const (A : k.mat I I) : heightAll (iconst k.Gal A) = ht A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aA, hA⟩ := (rep_mat (hk.reidx r1) hI hI).exists_rep A
  have hk := ((hk.reidx r1).reidx r2)
  have hI := (hI.reidx r2)
  have hc := rep_iconst (rep_Gal hk) (rep_mat hk hI hI) hA
  apply ((rep_heightAll hk hI hc).eq_iff (rep_ht hk hI hI hA)).mpr
  exact Eventually.of_forall fun _ => ciSup_const

theorem total_le_all {A : Arr k.Gal (k.mat I I)} (h : ∀ σ, OK (A σ)) : total A ≤ heightAll A := by
  obtain ⟨j,ak,aI,hk,hI⟩ := pair_rep_hy k I
  have hg := rep_Gal hk
  have hm := rep_mat hk hI hI
  obtain ⟨r,aA,hA⟩ := (rep_arr hg hm).exists_rep A
  have v := tr_all k.Gal _ (fun σ => OK (A σ)) (fun i σ => Integral (aA i σ)) (hg.reidx r) (by
    intro σ t b hb
    exact rep_OK ((hk.reidx r).reidx t) ((hI.reidx r).reidx t) ((hI.reidx r).reidx t)
      (rep_ieval ((hg.reidx r).reidx t) ((hm.reidx r).reidx t) (hA.reidx t) hb))
  apply (ple (rep_total (hk.reidx r) (hI.reidx r) (hI.reidx r) (hg.reidx r) hA)
    (rep_heightAll (hk.reidx r) (hI.reidx r) hA)).mpr
  filter_upwards [v.mp h] with i hi
  apply commonPrice_le
  intro b
  exact (hi b).clear.mono <| le_ciSup (Set.finite_range (fun u => rowHt (aA i u))).bddAbove b

end NF

namespace Params
variable (z : Params)

abbrev branch : NSA.Obj := Arr z.k.Gal z.mat

abbrev localMat (p : HPrime) : NSA.Obj := Arr (z.k.fin p) z.branch

def vert (A : z.mat) : z.branch := iconst z.k.Gal A

def atPrime (p : HPrime) (A : z.branch) : z.localMat p := iconst (z.k.fin p) A

def scalar (c : z.k.K) : z.mat := c • 1

def powMat (p : HPrime) (e : (fixed Int)) : z.mat :=
  z.scalar (z.k.primePow p e)

def fare (p : HPrime) (e : (fixed Int)) : (fixed Real) := e * p.log / (z.n : (fixed Real))

def ht (A : z.mat) : (fixed Real) := NF.ht A / z.n

def price (A : z.mat) : (fixed Real) := NF.price A / z.n

def htB (A : z.branch) : (fixed Real) := NF.heightAll A / z.n

def priceB (A : z.branch) : (fixed Real) := NF.total A / z.n

def OK (A : z.mat) := NF.OK A

def OkB (A : z.branch) := ∀ σ, z.OK (A σ)

def Full (A : z.mat) := NF.Full A

def OkLocal {p : HPrime} (A : z.localMat p) :=
  NF.localCore z.k A

def Cheap (A : z.mat) := z.d.Mod (z.price A)

def CheapB (A : z.branch) := z.d.Mod (z.priceB A)

structure Pass (x y : (fixed Real)) (A : z.mat) : Prop where
  left : z.Width x
  right : z.Width y
  ok : z.OK A
  covers : AlmostLE z.sharp.v (x + z.ht A) y


theorem ht_nonneg (A : z.mat) : 0 ≤ z.ht A :=
  div_nonneg (NF.row_nonneg _) z.on_n.1.le

theorem price_nonneg (A : z.mat) : 0 ≤ z.price A :=
  div_nonneg (NF.price_nonneg _) z.on_n.1.le

theorem priceB_nonneg (A : z.branch) : 0 ≤ z.priceB A :=
  div_nonneg (NF.total_nonneg _) z.on_n.1.le

theorem htB_nonneg (A : z.branch) : 0 ≤ z.htB A :=
  div_nonneg (NF.all_nonneg _) z.on_n.1.le

theorem price_le {A : z.mat} (h : z.OK A) : z.price A ≤ z.ht A :=
  div_le_div_of_nonneg_right (NF.price_le_row h) z.on_n.1.le

theorem priceB_le {A : z.branch} (h : z.OkB A) : z.priceB A ≤ z.htB A :=
  div_le_div_of_nonneg_right (NF.total_le_all h) z.on_n.1.le

@[simp] theorem vert_apply (A : z.mat) (σ) : z.vert A σ = A := iconst_apply A σ
@[simp] theorem atPrime_apply (p) (A : z.branch) (v) : z.atPrime p A v = A := iconst_apply A v

@[simp] theorem okB_vert (A : z.mat) : z.OkB (z.vert A) ↔ z.OK A := by
  simp [OkB]

@[simp] theorem priceB_vert (A : z.mat) : z.priceB (z.vert A) = z.price A := by
  unfold priceB vert price
  rw [NF.total_const]

@[simp] theorem htB_vert (A : z.mat) : z.htB (z.vert A) = z.ht A := by
  unfold htB vert ht
  rw [NF.height_const]

@[simp] theorem cheapB_vert (A : z.mat) : z.CheapB (z.vert A) ↔ z.Cheap A := by
  unfold CheapB Cheap
  rw [priceB_vert]

theorem Pass.cheap {z} {x y : (fixed Real)} {A} (h : Pass z x y A) : z.Cheap A := by
  have c : |max (x + z.ht A - y) 0| < |(1 : Hy ℝ)| := Much.abs_lt h.covers
  rw [abs_one] at c
  have v := (le_max_left (x + z.ht A - y) 0).trans (le_abs_self _)
  exact (h.right.2.add z.d.mod_one).of_between (z.price_nonneg A)
    (by linarith only [v.trans_lt c,h.left.1,z.price_le h.ok])

end Params
end OAI.NumberTheory.RankCircuits.Square
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Mode
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth Filter NSA.Lift NSA.ShelfModel NSA.Transfer

structure Gauge where

  shape : Fin 3

  shift : ℤ

abbrev Mode := Hy Gauge

namespace Mode

def shape (m : Mode) : Hy (Fin 3) := Lift.map Gauge.shape m
def shift (m : Mode) : Hy ℤ := Lift.map Gauge.shift m

def shiftGauge (m : Gauge) (e : ℤ) : Gauge := ⟨m.shape, m.shift + e⟩
def twist (m : Mode) (e : Hy ℤ) : Mode := Lift.map₂ shiftGauge m e
def canon : Mode := std ⟨0,0⟩
def sep : Mode := std ⟨1,0⟩
def ratio : Mode := std ⟨2,0⟩

def IsSep (m : Mode) := sep.shape ≤ m.shape
def IsRatio (m : Mode) := m.shape = ratio.shape

variable (m : Mode)


@[simp] theorem shape_twist (e) : (m.twist e).shape = m.shape := by
  obtain ⟨_,_,_,h,k⟩ := pair_rep_hy m e
  exact ((rep_map Gauge.shape (rep_map₂ shiftGauge h k)).eq_iff (rep_map Gauge.shape h)).mpr
    (Eventually.of_forall fun _ => rfl)
@[simp] theorem shift_twist (e) : (m.twist e).shift = m.shift + e := by
  obtain ⟨_,_,_,h,k⟩ := pair_rep_hy m e
  exact (rep_map Gauge.shift (rep_map₂ shiftGauge h k)).unique (pa (rep_map Gauge.shift h) k)

@[simp] theorem shift_canon : canon.shift = 0 :=
  (rep_map Gauge.shift (rep_std .first (⟨0,0⟩ : Gauge))).unique (pz .first)

@[simp] theorem shift_sep : sep.shift = 0 :=
  (rep_map Gauge.shift (rep_std .first (⟨1,0⟩ : Gauge))).unique (pz .first)

@[simp] theorem shift_ratio : ratio.shift = 0 :=
  (rep_map Gauge.shift (rep_std .first (⟨2,0⟩ : Gauge))).unique (pz .first)

theorem shape_min : canon.shape ≤ m.shape := by
  obtain ⟨j,a,h⟩ := exists_rep_hy m
  exact (ple (rep_map Gauge.shape (rep_std j (⟨0,0⟩ : Gauge))) (rep_map Gauge.shape h)).mpr
    (Eventually.of_forall fun _ => Fin.zero_le _)
theorem shape_max : m.shape ≤ ratio.shape := by
  obtain ⟨j,a,h⟩ := exists_rep_hy m
  exact (ple (rep_map Gauge.shape h) (rep_map Gauge.shape (rep_std j (⟨2,0⟩ : Gauge)))).mpr
    (Eventually.of_forall fun _ => Fin.le_last _)

theorem ext {m n : Mode} (h : m.shape = n.shape) (e : m.shift = n.shift) : m = n := by
  obtain ⟨_,a,b,h₁,h₂⟩ := pair_rep_hy m n
  apply (h₁.eq_iff h₂).mpr
  filter_upwards [((rep_map Gauge.shape h₁).eq_iff (rep_map Gauge.shape h₂)).mp h,
    ((rep_map Gauge.shift h₁).eq_iff (rep_map Gauge.shift h₂)).mp e] with i hi ht
  exact (show ∀ x y : Gauge, x.shape = y.shape → x.shift = y.shift → x = y from by
    rintro ⟨x,s⟩ ⟨y,t⟩ h e
    cases h; cases e; rfl) (a i) (b i) hi ht

@[simp] theorem twist_zero : m.twist 0 = m := by apply Mode.ext <;> simp

theorem twist_add (e e') : m.twist (e+e') = (m.twist e).twist e' := by
  apply Mode.ext <;> simp [add_assoc]

theorem by_cases {P : Mode → Prop}
    (hc : ∀ e, P (canon.twist e)) (hs : ∀ e, P (sep.twist e))
    (hr : ∀ e, P (ratio.twist e)) (m) : P m := by
  have h : m = canon.twist m.shift ∨ m = sep.twist m.shift ∨ m = ratio.twist m.shift := by

    obtain ⟨j,a,hm⟩ := exists_rep_hy m
    have hs := rep_map Gauge.shift hm
    apply (tr_or _ _ _ _ (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨0,0⟩ : Gauge)) hs))
      (tr_or _ _ _ _ (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨1,0⟩ : Gauge)) hs))
        (hm.eq_iff (rep_map₂ shiftGauge (rep_std j (⟨2,0⟩ : Gauge)) hs)))).mpr
    apply Eventually.of_forall
    intro i
    change a i = shiftGauge ⟨0,0⟩ (a i).shift ∨ a i = shiftGauge ⟨1,0⟩ (a i).shift ∨
      a i = shiftGauge ⟨2,0⟩ (a i).shift
    obtain ⟨k,s⟩ := a i
    fin_cases k <;> simp [shiftGauge]
  rcases h with h|h|h
  · exact h.symm ▸ hc _
  · exact h.symm ▸ hs _
  · exact h.symm ▸ hr _

end Mode

namespace Params
variable (z : Params)

def load (e : (fixed Int)) : (fixed Real) := e / (z.n : (fixed Real))

def Valid (m : Mode) := z.d.Mod (z.load m.shift)

@[simp] theorem load_zero : z.load 0 = 0 := by simp [load]
theorem load_add (e e') : z.load (e+e') = z.load e + z.load e' := by simp [load, hintCast_add, add_div]

theorem fare_eq (p : HPrime) (e : (fixed Int)) : z.fare p e = z.load e * p.log := by
  unfold fare load
  ring

theorem cast_shift_twist (m : Mode) (e : (fixed Int)) :
    ((m.twist e).shift : (fixed Real)) = (m.shift : (fixed Real)) + (e : (fixed Real)) := by simp [hintCast_add]
theorem cast_shift_canon : (Mode.canon.shift : (fixed Real)) = 0 := by simp
theorem cast_shift_sep : (Mode.sep.shift : (fixed Real)) = 0 := by simp
theorem cast_shift_ratio : (Mode.ratio.shift : (fixed Real)) = 0 := by simp

theorem valid_canon : z.Valid .canon := by simpa [Valid] using z.d.mod_zero
theorem valid_sep : z.Valid .sep := by simpa [Valid] using z.d.mod_zero
theorem valid_ratio : z.Valid .ratio := by simpa [Valid] using z.d.mod_zero

theorem Valid.twist {z} {m : Mode} {e} (hm : Valid z m) (he : z.d.Mod (z.load e)) :
    z.Valid (m.twist e) := by
  unfold Valid at hm ⊢
  rw [Mode.shift_twist,load_add]
  exact hm.add he

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.HX.Roll
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

class Rolls {G : Scale} {kx : Sig G} (C : HX G kx) where
  run : ∀ {s A}, C.Pin s A → G.R → C.Pin s A
  push : ∀ {A}, C.Zone A → G.R → C.Zone A
  pull : ∀ {A}, C.Zone A → G.R → C.Zone A → C.Zone A

  run_nonpos {s A} (x : C.Pin s A) (t) : t ≤ 0 → run x t = x
  run_run {s A} (x : C.Pin s A) (t u) :
    0 ≤ t → 0 ≤ u → run (run x t) u = run x (t+u)
  run_add {s A} (x y : C.Pin s A) (t) : run (x+y) t = run x t + run y t
  act_run {s A B} (f : kx.Arr A B) (x : C.Pin s A) (t) :
    C.act f (run x t) = run (C.act f x) t

  run_mem {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    (U).contains (x) → (U).contains (run x t)

  mem_push {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    (push U t).contains (x) ↔ ∃ y, (U).contains (y) ∧ run y t = x
  mem_pull {s A} (x : C.Pin s A) (t) (U V : C.Zone A) :
    (pull U t V).contains (x) ↔ (U).contains (x) ∧ (V).contains (run x t)
  dim_pull {A} (t) (U V : C.Zone A) :
    (pull U t V).dim = U.dim - (push U t).leak V

  legal_run (s) (t) : Legal (fun A (x : C.Pin s A) => run x t)
  legal_push : Legal (@push)
  legal_pull : Legal (@pull)

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}

namespace Pin

def roll (x : C.Pin s A) (t : G.R) : C.Pin s A := Rolls.run x t

theorem legal_roll (t : G.R) :
    Legal (fun A (x : C.Pin s A) => x.roll t) := Rolls.legal_run s t

variable (x y : C.Pin s A)

theorem roll_nonpos (h : t ≤ 0) : x.roll t = x := Rolls.run_nonpos _ _ h
@[simp] theorem roll_zero : x.roll 0 = x := x.roll_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (x.roll t).roll u = x.roll (t+u) := Rolls.run_run _ _ _ ht hu

variable (t)
@[simp] theorem add_roll : (x+y).roll t = x.roll t + y.roll t := Rolls.run_add ..

@[simp] theorem zero_roll : (0 : C.Pin s A).roll t = 0 := by
  simpa using add_roll (C := C) (A := A) (s := s) (x := 0) (y := 0) t

@[simp] theorem neg_roll : (-x).roll t = -(x.roll t) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_roll]; simp)

@[simp] theorem sub_roll : (x-y).roll t = x.roll t - y.roll t := by
  simp [sub_eq_add_neg]

@[simp] theorem act_roll (f : kx.Arr A B) : C.act f (x.roll t) = (C.act f x).roll t :=
  Rolls.act_run ..

end Pin

namespace Zone

def roll (U : C.Zone A) (t : G.R) : C.Zone A := Rolls.push U t

def rollPre (U : C.Zone A) (t : G.R) (V : C.Zone A) : C.Zone A := Rolls.pull U t V

theorem legal_roll : Legal (@roll G kx C _) := Rolls.legal_push
theorem legal_rollPre : Legal (@rollPre G kx C _) := Rolls.legal_pull

variable {U V : C.Zone A} {x : C.Pin s A}

theorem roll_mem (U : C.Zone A) (t : G.R) (h : (U).contains (x)) : (U).contains (x.roll t) := Rolls.run_mem _ _ _ h

theorem mem_roll :
    (U.roll t).contains (x) ↔ ∃ y, (U).contains (y) ∧ y.roll t = x := Rolls.mem_push ..

@[simp] theorem mem_rollPre :
    (U.rollPre t V).contains (x) ↔ (U).contains (x) ∧ (V).contains (x.roll t) := Rolls.mem_pull ..

theorem dim_rollPre (U : C.Zone A) (t : G.R) (V : C.Zone A) :
    (U.rollPre t V).dim = U.dim - (U.roll t).leak V := Rolls.dim_pull ..

theorem roll_mem_roll (U : C.Zone A) (t : G.R) (h : (U).contains (x)) :
    (U.roll t).contains (x.roll t) :=
  mem_roll.mpr ⟨x,h,rfl⟩

theorem roll_le_self (U : C.Zone A) (t : G.R) : U.roll t ≤ U := by
  intro s x hx
  obtain ⟨_,h,rfl⟩ := mem_roll.mp hx
  exact U.roll_mem t h

theorem roll_mono (h : U ≤ V) (t : G.R) : U.roll t ≤ V.roll t := by
  intro s x hx
  obtain ⟨_,h',rfl⟩ := mem_roll.mp hx
  exact V.roll_mem_roll t (h h')

end Zone

namespace Obj.El

def roll (x : X.El s) (t : G.R) : X.El s :=
  Obj.lift (fun p hp => X.view (p.roll t) (X.num.roll_mem t hp))
    (fun _ _ _ _ e => view_eq.mpr (by rw [← Pin.sub_roll]; exact X.den.roll_mem t e)) x

@[simp] theorem view_roll (p : C.Pin s X.wire) (hp : (X.num).contains (p)) (t : G.R) :
    (X.view p hp).roll t = X.view (p.roll t) (X.num.roll_mem t hp) := rfl

theorem legal_roll (t : G.R) :
    Legal (fun (X : C.Obj) (x : X.El s) => x.roll t) := by
  refine legal_fun fun T1 X hX =>
    plot_fun fun I r2 x hx => ?_
  have hX := (hX.reindex r2)
  let X := fun j => X (r2 j)
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  simp only [view_roll]; rename_i hx1; exact (Plot.app (Plot.app (Plot.app (legal_view I) hX) (Plot.app (Plot.app (Pin.legal_roll t I) (Plot.app (legal_wire I) hX)) hp)) (plot_proof fun i => Zone.roll_mem (X i).num t (k i)))

variable (x y : X.El s)

theorem roll_nonpos (h : t ≤ 0) : x.roll t = x := by
  induction x using El.ind; simp [Pin.roll_nonpos _ h]

@[simp] theorem roll_zero : x.roll 0 = x := x.roll_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (x.roll t).roll u = x.roll (t+u) := by
  induction x using El.ind; simp [Pin.roll_roll _ ht hu]

variable (t)
@[simp] theorem add_roll : (x+y).roll t = x.roll t + y.roll t := by
  induction x using El.ind; induction y using El.ind; simp
@[simp] theorem zero_roll : (0 : X.El s).roll t = 0 := by
  simpa using add_roll (x := (0 : X.El s)) (y := 0) t
@[simp] theorem neg_roll : (-x).roll t = -(x.roll t) := by induction x using El.ind; simp
@[simp] theorem sub_roll : (x-y).roll t = x.roll t - y.roll t := by simp [sub_eq_add_neg]

theorem roll_comm (u : G.R) : (x.roll t).roll u = (x.roll u).roll t := by
  rcases le_total t 0 with h|h
  · simp [roll_nonpos _ h]
  rcases le_total u 0 with k|k
  · simp [roll_nonpos _ k]
  rw [roll_roll _ h k,roll_roll _ k h,add_comm]

end Obj.El

namespace Obj.Sub

def roll (U : X.Sub) (t : G.R) : X.Sub :=
  ⟨U.zone.roll t ⊔ X.den, le_sup_right,
    sup_le ((U.zone.roll_le_self t).trans U.hi) X.le⟩

def back (U : X.Sub) (t : G.R) : X.Sub :=
  ⟨X.num.rollPre t U.zone,
    by intro s x hx; exact Zone.mem_rollPre.mpr ⟨X.le hx,U.lo (X.den.roll_mem t hx)⟩,
    by intro s x hx; exact (Zone.mem_rollPre.mp hx).1⟩

theorem legal_roll : Legal (@roll G kx C _) := by unfold roll; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (Plot.app (Zone.legal_roll J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1))) a_2)) (Plot.app (legal_den J_2) (Plot.reindex (Plot.reindex a r) r_1)))) (plot_proof fun i => roll._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i => roll._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))
theorem legal_back : Legal (@back G kx C _) := by unfold back; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_rollPre J_2) (Plot.app (legal_wire J_2) (Plot.reindex (Plot.reindex a r) r_1))) (Plot.app (legal_num J_2) (Plot.reindex (Plot.reindex a r) r_1))) a_2) (Plot.app (Plot.app (legal_zone J_2) (Plot.reindex (Plot.reindex a r) r_1)) (Plot.reindex a_1 r_1)))) (plot_proof fun i => back._proof_1 (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i => back._proof_2 (x_1 (ieval r_1 i)) (x_2 i)))

theorem zone_roll (U : X.Sub) (t : G.R) :
    (U.roll t).zone = U.zone.roll t ⊔ X.den := rfl

theorem zone_back (U : X.Sub) (t : G.R) :
    (U.back t).zone = X.num.rollPre t U.zone := rfl

variable {U V : X.Sub} {x : X.El s}

theorem roll_mem (U : X.Sub) (t : G.R) (h : (U).contains (x)) : (U).contains (x.roll t) := by
  obtain ⟨p,k,rfl⟩ := h
  rw [El.view_roll,view_mem]
  exact U.zone.roll_mem t k

theorem roll_mem_roll (U : X.Sub) (t : G.R) (h : (U).contains (x)) :
    (U.roll t).contains (x.roll t) := by
  obtain ⟨p,k,rfl⟩ := h
  rw [El.view_roll,view_mem]
  exact (show U.zone.roll t ≤ (U.roll t).zone from le_sup_left)
    (U.zone.roll_mem_roll t k)

theorem mem_roll :
    (U.roll t).contains (x) ↔ ∃ y, (U).contains (y) ∧ y.roll t = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp
      (show (U.zone.roll t ⊔ X.den).contains (p) from h)
    obtain ⟨q,k,rfl⟩ := Zone.mem_roll.mp hq
    exact ⟨X.view q (U.hi k),view_mem.mpr k,by simpa⟩
  · rintro ⟨_,h,rfl⟩; exact U.roll_mem_roll t h

@[simp] theorem mem_back : (U.back t).contains (x) ↔ (U).contains (x.roll t) := by
  induction x using El.ind with | view p hp => simp [zone_back,hp]

theorem zone_inf_back (U V : X.Sub) (t : G.R) :
    (U ⊓ V.back t).zone = U.zone.rollPre t V.zone := by
  apply Zone.ext; intro x; simp [zone_back]; exact fun hx _ => U.hi hx

theorem leak_roll (U V : X.Sub) (t : G.R) :
    (U.roll t).leak V = U.leak (V.back t) := by
  rw [← leak_zone, zone_roll, Zone.leak_eq, sup_assoc, sup_eq_right.mpr V.lo]
  simp [-zone_inf,leak,dim,zone_inf_back, Zone.dim_rollPre, Zone.leak_eq]

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.HX.RollOps
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}

namespace Obj.Sub

variable {U V : X.Sub}

theorem roll_leAt : LeAt s (U.roll t) V ↔ LeAt s U (V.back t) := by
  simp [leAt_iff,mem_roll]

theorem roll_le : U.roll t ≤ V ↔ U ≤ V.back t := by
  rw [← leAt_top,roll_leAt,leAt_top]

theorem roll_gc (X : C.Obj) (t : G.R) :
    GaloisConnection (fun U : X.Sub => U.roll t) (fun V => V.back t) :=
  fun _ _ => roll_le

theorem roll_mono (t : G.R) (h : U ≤ V) : U.roll t ≤ V.roll t :=
  (roll_gc X t).monotone_l h

theorem back_mono (t : G.R) (h : U ≤ V) : U.back t ≤ V.back t :=
  (roll_gc X t).monotone_u h

variable (U V)

@[simp] theorem roll_bot : (⊥ : X.Sub).roll t = ⊥ := (roll_gc X t).l_bot
@[simp] theorem back_top : (⊤ : X.Sub).back t = ⊤ := (roll_gc X t).u_top

theorem le_back (t : G.R) : U ≤ U.back t :=
  fun _ _ hx => mem_back.mpr (U.roll_mem t hx)
theorem roll_le_self (t : G.R) : U.roll t ≤ U := roll_le.mpr (U.le_back t)

theorem roll_sup (t : G.R) : (U ⊔ V).roll t = U.roll t ⊔ V.roll t :=
  (roll_gc X t).l_sup
theorem back_inf (t : G.R) : (U ⊓ V).back t = U.back t ⊓ V.back t :=
  (roll_gc X t).u_inf

theorem roll_inf_back (t : G.R) : (U ⊓ V.back t).roll t = U.roll t ⊓ V := by
  apply Obj.Sub.ext; intro x; simp [mem_roll]
  exact ⟨by rintro ⟨_,⟨h,k⟩,rfl⟩; exact ⟨⟨_,h,rfl⟩,k⟩,
    by rintro ⟨⟨_,h,rfl⟩,k⟩; exact ⟨_,⟨h,k⟩,rfl⟩⟩

theorem back_sup_roll (t : G.R) : (U ⊔ V.roll t).back t = U.back t ⊔ V := by
  apply Obj.Sub.ext; intro x; simp only [mem_back,mem_sup,mem_roll]
  constructor
  · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩
    exact ⟨x-z,by simp [← e,hy],z,hz,sub_add_cancel ..⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨_,hy,_,⟨z,hz,rfl⟩,by simp⟩

theorem roll_nonpos (h : t ≤ 0) : U.roll t = U := by
  apply Obj.Sub.ext; intro x; simp [mem_roll,El.roll_nonpos _ h]
theorem back_nonpos (h : t ≤ 0) : U.back t = U := by
  apply Obj.Sub.ext; intro x; simp [El.roll_nonpos _ h]
@[simp] theorem roll_zero : U.roll 0 = U := U.roll_nonpos le_rfl
@[simp] theorem back_zero : U.back 0 = U := U.back_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (U.roll t).roll u = U.roll (t+u) := by
  apply Obj.Sub.ext; intro x; simp [mem_roll,El.roll_roll _ ht hu]

theorem back_back (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (U.back t).back u = U.back (t+u) := by
  apply Obj.Sub.ext; intro x; simp [El.roll_roll _ hu ht,add_comm]

theorem roll_anti (h : t ≤ u) : U.roll u ≤ U.roll t := by
  rcases le_total t 0 with ht|ht
  · rw [roll_nonpos _ ht]; exact roll_le_self ..
  · rw [← add_sub_cancel t u, ← roll_roll _ ht (sub_nonneg.mpr h)]
    exact roll_le_self ..

theorem back_mono_time (h : t ≤ u) : U.back t ≤ U.back u :=
  roll_le.mp ((roll_anti _ h).trans (roll_le.mpr le_rfl))

theorem leak_roll_le (t : G.R) : (U.roll t).leak (V.roll t) ≤ U.leak V := by
  rw [leak_roll]
  exact leak_anti_right _ (roll_le.mp le_rfl)

theorem leak_back_le (t : G.R) : (U.back t).leak (V.back t) ≤ U.leak V := by
  rw [← leak_roll]
  exact leak_mono_left (roll_le.mpr le_rfl) _

end Obj.Sub

namespace Obj

def rollKer (X : C.Obj) (t : G.R) : X.Sub := (⊥ : X.Sub).back t
def rollIm (X : C.Obj) (t : G.R) : X.Sub := (⊤ : X.Sub).roll t

theorem legal_rollKer : Legal (@rollKer G kx C _) := by unfold rollKer; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_back J_1) (Plot.reindex a r)) (Plot.app (Sub.legal_bot J_1) (Plot.reindex a r))) a_1)
theorem legal_rollIm : Legal (@rollIm G kx C _) := by unfold rollIm; rename_i hx1; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_roll J_1) (Plot.reindex a r)) (Plot.app (Sub.legal_top J_1) (Plot.reindex a r))) a_1)

@[simp] theorem mem_rollKer {x : X.El s} :
    (X.rollKer t).contains (x) ↔ x.roll t = 0 := by simp [rollKer]
theorem mem_rollIm {x : X.El s} :
    (X.rollIm t).contains (x) ↔ ∃ y : X.El s, y.roll t = x := by simp [rollIm,Obj.Sub.mem_roll]
theorem roll_mem_rollIm (x : X.El s) (t : G.R) : (X.rollIm t).contains (x.roll t) :=
  mem_rollIm.mpr ⟨_,rfl⟩

theorem rollIm_anti (X : C.Obj) (h : t ≤ u) : X.rollIm u ≤ X.rollIm t :=
  Sub.roll_anti _ h
theorem rollKer_mono (X : C.Obj) (h : t ≤ u) : X.rollKer t ≤ X.rollKer u :=
  Sub.back_mono_time _ h

@[simp] theorem rollIm_zero : X.rollIm 0 = ⊤ := by simp [rollIm]
@[simp] theorem rollKer_zero : X.rollKer 0 = ⊥ := by simp [rollKer]

namespace Sub

variable (U : X.Sub) (t : G.R)

theorem roll_top : (⊤ : X.Sub).roll t = X.rollIm t := rfl
theorem back_bot : (⊥ : X.Sub).back t = X.rollKer t := rfl

theorem roll_le_rollIm : U.roll t ≤ X.rollIm t := roll_mono t le_top
theorem rollKer_le_back : X.rollKer t ≤ U.back t := back_mono t bot_le

theorem roll_back : (U.back t).roll t = X.rollIm t ⊓ U := by
  simpa using! roll_inf_back ⊤ U t
theorem back_roll : (U.roll t).back t = X.rollKer t ⊔ U := by
  simpa using! back_sup_roll ⊥ U t

theorem dim_roll : (U.roll t).dim = U.dim - (U ⊓ X.rollKer t).dim := by
  rw [← leak_bot, leak_roll]
  rfl

theorem dim_back : (U.back t).dim = X.dim - (X.rollIm t).leak U := by
  rw [rollIm,leak_roll,leak]; simp

end Sub

theorem dim_rollKer_add_rollIm (X : C.Obj) (t : G.R) :
    (X.rollKer t).dim + (X.rollIm t).dim = X.dim := by
  rw [rollIm,Sub.dim_roll]; simp

end Obj

theorem Descends.hom_roll {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)
    (x : X.El s) (t : G.R) :
    h.hom (x.roll t) = (h.hom x).roll t := by
  induction x using Obj.El.ind; simp

namespace Obj.El

variable (z : ((Obj.prod X Y)).El s) (t : G.R)

@[simp] theorem fst_roll : (z.roll t).fst = z.fst.roll t := by
  rw [← Hom.fst_apply, ← Hom.fst_apply z]
  exact (Descends.fst X Y).hom_roll z t

@[simp] theorem snd_roll : (z.roll t).snd = z.snd.roll t := by
  rw [← Hom.snd_apply, ← Hom.snd_apply z]
  exact (Descends.snd X Y).hom_roll z t

theorem pair_roll (x : X.El s) (y : Y.El s) :
    (x.pair y).roll t = (x.roll t).pair (y.roll t) := by apply Obj.El.ext <;> simp

end Obj.El

namespace Hom
open Obj

@[simp] theorem apply_roll (f : (Hom X Y)) (x : X.El s) (t : G.R) :
    f (x.roll t) = (f x).roll t := by
  simpa using f.graph.roll_mem t (x := x.pair (f x)) (by simp)

theorem image_roll (f : (Hom X Y)) (U : X.Sub) (t : G.R) :
    f.image (U.roll t) = (f.image U).roll t := by
  apply Obj.Sub.ext; intro x; simp [mem_image, Obj.Sub.mem_roll]

theorem preimage_back (f : (Hom X Y)) (V : Y.Sub) (t : G.R) :
    f.preimage (V.back t) = (f.preimage V).back t := by
  apply Obj.Sub.ext; intro x; simp

theorem image_rollIm (f : (Hom X Y)) (t : G.R) :
    f.image (X.rollIm t) = f.range.roll t :=
  f.image_roll ⊤ t

theorem preimage_rollKer (f : (Hom X Y)) (t : G.R) :
    f.preimage (Y.rollKer t) = f.ker.back t :=
  f.preimage_back ⊥ t

theorem apply_mem_rollKer (f : (Hom X Y)) {x : X.El s} (h : (X.rollKer t).contains (x)) :
    (Y.rollKer t).contains (f x) := by
  rw [mem_rollKer, ← apply_roll, mem_rollKer.mp h]; simp

theorem apply_mem_rollIm (f : (Hom X Y)) {x : X.El s} (h : (X.rollIm t).contains (x)) :
    (Y.rollIm t).contains (f x) := by
  obtain ⟨_,rfl⟩ := mem_rollIm.mp h; rw [apply_roll]; exact roll_mem_rollIm ..

end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Cash.Field
section
namespace OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules
open OAI.NumberTheory.RankCircuits.Cash OAI.NumberTheory.RankCircuits.Cash.Rules

open Proof

local instance {K : Type*} [Setup K] : Field K := Setup.f
local instance {K : Type*} [Setup K] : LinearOrder K := Setup.o
local instance h {K} [Setup K] : IsStrictOrderedRing K := Setup.h

universe u

variable {K : Type u} [Setup K]

theorem div_rule (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y

theorem abs_rule (x : K) : 0 ≤ |x| ∧ x ≤ |x| ∧ -x ≤ |x| ∧ (|x| = x ∨ |x| = -x) :=
  ⟨abs_nonneg _, le_abs_self _, neg_le_abs _, abs_choice x⟩

theorem max_rule (x y : K) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice x y⟩

theorem min_rule (x y : K) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left _ _, min_le_right _ _, min_choice x y⟩

theorem inv_rule (x : K) :
    (0 ≤ x⁻¹ ∨ x < 0) ∧ (x⁻¹ ≤ 0 ∨ 0 < x) ∧
    (0 < x⁻¹ ∨ x ≤ 0) ∧ (x⁻¹ < 0 ∨ 0 ≤ x) ∧
    (x = 0 ∨ x*x⁻¹ = 1) := by
  rw [inv_nonneg, inv_nonpos, inv_pos, inv_neg'']
  refine ⟨le_or_gt _ _, le_or_gt _ _, lt_or_ge _ _, lt_or_ge _ _, ?_⟩
  exact or_iff_not_imp_left.mpr fun hx => mul_inv_cancel₀ hx

theorem zpowOfNat (x : K) (n : Nat) :
    x ^ (OfNat.ofNat n : ℤ) = x ^ n :=
  zpow_natCast _ _

theorem zpowCast (x : K) (n : Nat) :
    x ^ (n : ℤ) = x ^ n := zpow_natCast _ _

theorem zpowNeg (x : K) (n : ℤ) :
    x ^ (-n) = (x ^ n)⁻¹ := zpow_neg _ _

theorem smulN (n : Nat) (x : K) :
    n • x = n*x := nsmul_eq_mul _ _

theorem castNatAdd (x y : Nat) :
    (↑(x+y) : K) = (x : K) + y := Nat.cast_add _ _

theorem castNatMul (x y : Nat) :
    (↑(x*y) : K) = (x : K) * y := Nat.cast_mul _ _

theorem castNatPow (x : Nat) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Nat.cast_pow _ _

theorem castNatMax (x y : Nat) :
    (↑(max x y) : K) = max (x : K) y := Nat.cast_max _ _

theorem castNatMin (x y : Nat) :
    (↑(min x y) : K) = min (x : K) y := Nat.cast_min _ _

theorem castNatSucc (x : Nat) :
    (↑(x.succ) : K) = (x : K) + 1 := Nat.cast_succ _

theorem castNatSub (x y : Nat) :
    (↑(x-y) : K) = max ((x : K) - y) 0 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem castIntAdd (x y : Int) :
    (↑(x+y) : K) = (x : K) + y := Int.cast_add _ _

theorem castIntMul (x y : Int) :
    (↑(x*y) : K) = (x : K) * y := Int.cast_mul _ _

theorem castIntPow (x : Int) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Int.cast_pow _ _

theorem castIntMax (x y : Int) :
    (↑(max x y) : K) = max (x : K) y := Int.cast_max

theorem castIntMin (x y : Int) :
    (↑(min x y) : K) = min (x : K) y := Int.cast_min

theorem castIntNeg (x : Int) :
    (↑(-x) : K) = -(x : K) := Int.cast_neg _

theorem castIntSub (x y : Int) :
    (↑(x-y) : K) = (x : K) - y := Int.cast_sub _ _

theorem castIntAbs (x : Int) :
    (↑(|x|) : K) = |(x : K)| := Int.cast_abs

theorem castIntNum (n : Nat) :
    ((OfNat.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntOfNat (n : Nat) :
    ((Int.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntNat (n : Nat) :
    ((n : Int) : K) = n := Int.cast_natCast n

theorem castIntToNat (x : Int) :
    (x.toNat : K) = max (x : K) 0 := by
  rw [← castIntNat, Int.toNat_eq_max, castIntMax, Int.cast_zero]

theorem natNonneg (x : Nat) : 0 ≤ (x : K) := Nat.cast_nonneg _

theorem natCastAlt (x : Nat) : NatCast.natCast x = (x : K) := rfl

theorem intCastAlt (x : Int) : IntCast.intCast x = (x : K) := rfl

theorem castIntNatAbs (x : Int) :
    (x.natAbs : K) = |(x : K)| := by
  rw [← castIntNat, Int.natCast_natAbs, castIntAbs]

theorem castNatPred (x : Nat) :
    (x.pred : K) = ↑(x - 1) := rfl

theorem castNatMod (x y : Nat) :
    (↑(x % y) : K) = x - y*↑(x / y) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

theorem castNatDiv (x y : Nat) :
    (↑(x / y) : K) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  refine ⟨Nat.cast_le.mpr (Nat.div_le_self x y), Nat.div_mul_le_self x y, ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ⟨.inl rfl, .inl (Nat.div_zero _)⟩
  · exact ⟨.inr ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)), .inr hy⟩

theorem powAdd (x : K) (m n : Nat) :
    x ^ (m+n) = x^m * x^n := pow_add _ _ _

theorem powSucc (x : K) (n : Nat) :
    x ^ n.succ = x^n * x := pow_succ _ _

theorem powFacts (x : K) (n : Nat) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) :=
  ⟨(le_or_gt 0 x).imp_left fun h => pow_nonneg h _,
   (lt_or_ge 0 x).imp_left fun h => pow_pos h _,
   (le_or_gt 1 x).imp_left fun h => one_le_pow₀ h⟩

theorem smulK (x y : K) :
    x • y = x * y := rfl

theorem smulZ (n : Int) (x : K) :
    n • x = n*x := by simp

theorem fin_bound {n : Nat} (x : Fin n) :
    0 ≤ (x.val : K) ∧ x.val < n := ⟨Nat.cast_nonneg _, x.isLt⟩

instance {n : Nat} (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding (Fin n) K where
  order := inferInstance
  send x := x.val
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt (show x.val < y.val from h)

theorem decimalNeg (m d : Nat) :
    (OfScientific.ofScientific m true d : K) = m / 10^d := by
  rw [← Rat.cast_ofScientific]; change ((Rat.ofScientific m true d : ℚ) : K) = _; rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]; push_cast; rfl

theorem decimalPos (m d : Nat) :
    (OfScientific.ofScientific m false d : K) = m * 10^d := by
  rw [← Rat.cast_ofScientific]; change ((Rat.ofScientific m false d : ℚ) : K) = _; rw [Rat.ofScientific_false_def]; push_cast; rfl
end OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules
end

-- OAI.NumberTheory.RankCircuits.Cash
section
namespace OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules
open OAI.NumberTheory.RankCircuits.Cash OAI.NumberTheory.RankCircuits.Cash.Rules

theorem realSqrt (x : ℝ) :
    0 ≤ √x ∧
    x ≤ √x^2 ∧
    (x < 0 ∨ √x^2 = x) ∧
    (√x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < √x) :=
  ⟨Real.sqrt_nonneg _,
   by rw [Real.sq_sqrt']; exact le_max_left _ _,
   (lt_or_ge x 0).imp_right Real.sq_sqrt,
   (le_or_gt x 0).imp_left Real.sqrt_eq_zero_of_nonpos,
   (le_or_gt x 0).imp_right Real.sqrt_pos.mpr⟩

theorem realFloor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem realCeil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

theorem realNFloor (x : ℝ) :
    (⌊x⌋₊ : ℝ) = ⌊x⌋.toNat := rfl

theorem realNCeil (x : ℝ) :
    (⌈x⌉₊ : ℝ) = ⌈x⌉.toNat := rfl

theorem realNorm (x : ℝ) : ‖x‖ = |x| := rfl

theorem realDist (x y : ℝ) : dist x y = |x-y| := rfl
end OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules
end

-- OAI.NumberTheory.RankCircuits.HX.Bar
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj

def Sub.depth (U : X.Sub) (t : G.R) := U.dim - (U.roll t).dim

theorem Sub.legal_depth : Legal (@Sub.depth G kx C _) := by
  unfold Sub.depth
  refine legal_fun fun I X hX => plot_fun fun J r U hU => plot_fun fun K s t ht => ?_
  have hX' := (hX.reindex r).reindex s
  have hU' := hU.reindex s
  exact Plot.app (Plot.app (Scale.legal_sub K) (Plot.app (Plot.app (Sub.legal_dim K) hX') hU'))
    (Plot.app (Plot.app (Sub.legal_dim K) hX') (Plot.app (Plot.app (Plot.app (Sub.legal_roll K) hX') hU') ht))

def depth (X : C.Obj) (t : G.R) := X.dim - (X.rollIm t).dim

theorem legal_depth : Legal (@depth G kx C _) := by
  unfold depth
  refine legal_fun fun I X hX => plot_fun fun J r t ht => ?_
  have h := hX.reindex r
  exact Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (legal_dim J) h))
    (Plot.app (Plot.app (Sub.legal_dim J) h) (Plot.app (Plot.app (legal_rollIm J) h) ht))

theorem Sub.depth_top (t : G.R) : (⊤ : X.Sub).depth t = X.depth t := rfl

theorem Sub.depth_ker (U : X.Sub) (t : G.R) :
    U.depth t = (U ⊓ X.rollKer t).dim := by rw [Sub.depth,Sub.dim_roll,sub_sub_cancel]

theorem depth_ker (X : C.Obj) (t : G.R) : X.depth t = (X.rollKer t).dim := by
  rw [← Sub.depth_top,Sub.depth_ker,top_inf_eq]

structure Sub.Free (U : X.Sub) (B m : G.R) : Prop where
  nonneg : 0 ≤ B
  dim_roll (t : G.R) : (U.roll t).dim = max (B - max t 0) 0 * m

abbrev Free (X : C.Obj) (B m : G.R) := (⊤ : X.Sub).Free B m

variable {s t : G.R}
namespace Sub.Free

theorem dim (h : U.Free B m) : U.dim = B * m := by
  simpa [max_eq_left h.nonneg] using h.dim_roll 0

theorem mass_nonneg (h : U.Free B m) (b : 0 < B) : 0 ≤ m := by
  exact nonneg_of_mul_nonneg_right (h.dim ▸ U.dim_nonneg : 0 ≤ B*m) b

theorem depth (h : U.Free B m) (t : G.R) :
    U.depth t = min (max t 0) B * m := by
  rw [Sub.depth,h.dim,h.dim_roll]
  rw [← sub_mul]
  congr 1
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem kill (h : U.Free B m) : U.roll B = ⊥ := by
  rw [← Sub.dim_eq_zero,h.dim_roll,max_eq_left h.nonneg,sub_self,max_self,zero_mul]

theorem inf_ker (h : U.Free B m) (t : G.R) :
    U ⊓ X.rollKer t = U.roll (B - t) := by
  symm
  apply eq_of_le_of_dim_ge
  · have deeper (z : G.R) (e : B ≤ z) : U.roll z ≤ ⊥ :=
      le_trans (U.roll_anti e) (by rw [h.kill])
    refine le_inf (U.roll_le_self _) ?_
    rw [rollKer,← roll_le]
    rcases le_total t 0 with e|e
    · exact le_trans (roll_le_self ..) (deeper (B-t) (by linarith))
    rcases le_total B t with g|g
    · exact le_trans (roll_mono _ (roll_le_self ..)) (deeper t g)
    rw [roll_roll _ (sub_nonneg.mpr g) e,sub_add_cancel,h.kill]
  · rw [h.dim_roll, ← Sub.depth_ker, h.depth]
    apply le_of_eq
    congr 1
    simp only [max_def,min_def]
    split_ifs <;> linarith [h.nonneg]

theorem roll (h : U.Free B m) (t : G.R) :
    (U.roll t).Free (max (B-max t 0) 0) m := by
  have e (U : X.Sub) (t : G.R) : U.roll t = U.roll (max t 0) := by
    rcases le_total t 0 with g|g
    · rw [roll_nonpos _ g,max_eq_right g,roll_zero]
    rw [max_eq_left g]
  refine ⟨le_max_right .., ?_⟩
  intro z
  rw [e _ z,e _ t,roll_roll _ (le_max_right ..) (le_max_right ..),h.dim_roll]
  rw [max_eq_left (add_nonneg (le_max_right t 0) (le_max_right z 0))]
  congr 1
  have h1 := le_max_right t 0
  have h2 := le_max_right z 0
  generalize max t 0 = a at *
  generalize max z 0 = b at *
  simp only [max_def]
  split_ifs <;> linarith

end Sub.Free

namespace Free

theorem dim (h : X.Free B m) : X.dim = B * m := Sub.Free.dim h

theorem dim_rollIm (h : X.Free B m) (t : G.R) :
    (X.rollIm t).dim = max (B - max t 0) 0 * m := h.dim_roll t

theorem depth (h : X.Free B m) (t : G.R) :
    X.depth t = min (max t 0) B * m := Sub.Free.depth h t

theorem kill (h : X.Free B m) : X.rollIm B = ⊥ := Sub.Free.kill h

theorem ker (h : X.Free B m) (t : G.R) : X.rollKer t = X.rollIm (B - t) := by
  simpa only [top_inf_eq] using! h.inf_ker t

theorem im (h : X.Free B m) (t : G.R) : X.rollIm t = X.rollKer (B - t) := by
  rw [h.ker,sub_sub_cancel]

end Free

namespace Sub.Free

theorem inf_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U ⊓ X.rollIm t = U.roll t := by
  rw [h.im,u.inf_ker,sub_sub_cancel]

theorem leak_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U.leak (X.rollIm t) = min (max t 0) B * m := by
  rw [leak, u.inf_rollIm h, ← u.depth, Sub.depth]

end Sub.Free
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.NSA.IPredSum
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u
open Growth IPred

namespace IPred
open Classical

variable {I : Obj.{u}} {G : Scale} [G.Small I]

def cost (f : I → G.R) (s : IPred I) : G.R :=
  Scale.sum fun i => if i ∈ s then f i else 0

theorem legal_cost :
    Legal (fun (I : Obj.{u}) [G.Small I] => cost (I:=I) (G:=G)) := by
  unfold cost
  refine legal_fun fun W A ha => plot_fun fun V r h hh => plot_fun fun U t f hf =>
    plot_fun fun T u s hs => ?_
  have hA := ((ha.reindex r).reindex t).reindex u
  have hsum := (Scale.legal_sum (G:=G) |>.map hA).app ((hh.reindex t).reindex u)
  apply hsum.app
  refine plot_fun fun L q i hi => ?_
  have v := (((legal_ieval.map (hA.reindex q)).app (legal_auto (fixed Prop) L)).app (hs.reindex q)).app hi
  exact plot_ite (legal_truth.map v) (((hf.reindex u).reindex q).app hi) (legal_auto (0 : G.R) L)

theorem cost_legal {f : I → G.R} (hf : Legal f) : Legal (cost f) :=
  fun J => ((legal_cost.map (legal_auto I J)).app (plot_proof fun _ => inferInstanceAs (G.Small I))).app (hf J)

@[simp] theorem cost_fullP (f : I → G.R) : cost f fullP = Scale.sum f := by
  simp [cost, Scale.sum_const]

@[simp] theorem cost_emptyP (f : I → G.R) : cost f emptyP = 0 := by
  simp [cost, Scale.sum_const]

theorem cost_plus {s : IPred I} {i : I} (hi : i ∉ s)
    (f : I → G.R) (hf : Legal f := by assumption) :
    cost f (plus i s) = cost f s + f i := by
  have h := Scale.sum_add
    (f:=fun j => if j ∈ s then f j else 0)
    (g:=fun j => if i = j then f i else 0)
    (legal_fun fun J _ hj => plot_ite (legal_truth.map ((legal_ieval_const s).map hj))
      (hf.map hj) (legal_auto (0 : G.R) J)) (Scale.legal_spike i (f i))
  unfold cost
  rw [Scale.sum_spike] at h
  rw [← h]
  congr 1; funext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj, Ne.symm hj]

end IPred

variable {I : Obj.{u}} {G g : Scale} [G.Small I]


theorem ipred_le_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → AlmostLE g.v (μ (plus i s)) (μ s + f i))
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    AlmostLE g.v (μ fullP) (μ emptyP + Scale.sum f) := by
  have hk := ipred_telescope_thru hg (fun s => μ s - cost f s) (fun s i hi => by
    rw [cost_plus hi f hf]
    have u := h s i hi
    unfold AlmostLE at u ⊢
    simp only [Scale.R.val_add,Scale.R.val_sub] at u ⊢
    convert u using 2 <;> ring) (legal_bin Scale.legal_sub hμ (cost_legal hf))
  rw [cost_fullP, cost_emptyP f] at hk
  unfold AlmostLE at hk ⊢
  simp only [Scale.R.val_add, Scale.R.val_sub, Scale.R.val_zero] at hk ⊢
  convert hk using 2 <;> ring

theorem ipred_ge_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → AlmostLE g.v (μ s + f i) (μ (plus i s)))
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    AlmostLE g.v (μ emptyP + Scale.sum f) (μ fullP) := by
  have hk := ipred_telescope_thru hg (fun s => cost f s - μ s) (fun s i hi => by
    rw [cost_plus hi f hf]
    have u := h s i hi
    unfold AlmostLE at u ⊢
    simp only [Scale.R.val_add,Scale.R.val_sub] at u ⊢
    convert u using 2 <;> ring) (legal_bin Scale.legal_sub (cost_legal hf) hμ)
  rw [cost_fullP, cost_emptyP f] at hk
  unfold AlmostLE at hk ⊢
  simp only [Scale.R.val_add, Scale.R.val_sub, Scale.R.val_zero] at hk ⊢
  convert hk using 2 <;> ring

theorem ipred_eq_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → AlmostEq g.v (μ (plus i s)) (μ s + f i))
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    AlmostEq g.v (μ fullP) (μ emptyP + Scale.sum f) := by
  exact AlmostLE.antisymm
    (ipred_le_sum_thru hg μ f (fun s i hi => (h s i hi).le) hμ hf)
    (ipred_ge_sum_thru hg μ f (fun s i hi => (h s i hi).symm.le) hμ hf)

theorem ipred_le_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s + f i)
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    μ fullP ≤ μ emptyP + Scale.sum f := by
  rw [Scale.R.le_iff]
  exact ipred_le_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.le_iff (x := μ (plus i s)) (y := μ s + f i)).mp (h s i hi)) hμ hf

theorem ipred_ge_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ s + f i ≤ μ (plus i s))
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    μ emptyP + Scale.sum f ≤ μ fullP := by
  rw [Scale.R.le_iff]
  exact ipred_ge_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.le_iff (x := μ s + f i) (y := μ (plus i s))).mp (h s i hi)) hμ hf

theorem ipred_eq_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) = μ s + f i)
    (hμ : Legal μ := by assumption) (hf : Legal f := by assumption) :
    μ fullP = μ emptyP + Scale.sum f := by
  rw [Scale.R.eq_iff]
  exact ipred_eq_sum_thru (le_refl G) μ f (fun s i hi =>
    (Scale.R.eq_iff (x := μ (plus i s)) (y := μ s + f i)).mp (h s i hi)) hμ hf

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.HX.Weight
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

structure IsWeight {G : Scale} {kx : Sig G} {C : HX G kx} (w : ∀ {A}, C.Zone A → G.R) : Prop where
  isLegal : Legal (@w)
  nonneg {A} (U : C.Zone A) : 0 ≤ w U
  grade {A B} (U : C.Zone A) (f : kx.Arr A B) : w (U.ker f) + w (U.image f) ≤ w U
  prod_le {A B} (U : C.Zone A) (V : C.Zone B) : w (U.prod V) ≤ w U + w V

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

namespace IsWeight
variable {w : ∀ {A}, C.Zone A → G.R}
variable (hw : IsWeight (@w))
include hw

theorem bot : w (⊥ : C.Zone A) = 0 := by
  have g := hw.grade ⊥ (Knobs.id A)
  rw [Zone.image_bot, Zone.ker_bot] at g
  linarith [hw.nonneg (⊥ : C.Zone A)]

theorem image_le (U : C.Zone A) (f : kx.Arr A B) : w (U.image f) ≤ w U := by
  linarith [hw.grade U f, hw.nonneg (U.ker f)]

theorem prod (U : C.Zone A) (V : C.Zone B) :
    w (U.prod V) = w U + w V := by
  apply le_antisymm (hw.prod_le U V)
  let K := (U.prod V).ker (Knobs.snd A B)
  have g : K.image (Knobs.fst A B) = U := by
    apply Zone.ext; intro x
    simp [K,Zone.mem_image,Pin.exists_pair,and_assoc]
  apply le_trans _ (hw.grade (U.prod V) (Knobs.snd A B))
  rw [Zone.prod_image_snd]
  exact add_le_add_left (by simpa only [g] using hw.image_le K (Knobs.fst A B)) _

theorem split (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) (g : kx.Arr B A)
    (hf : U.image f ≤ V)
    (hg : ∀ y : C.Pin ⊤ B, (V).contains (y) → (U).contains (C.act g y) ∧ C.act f (C.act g y) = y) :
    w U = w (U.ker f) + w V := by
  apply le_antisymm
  · let p := Knobs.fst A B + g.comp (Knobs.snd A B)
    have e : ((U.ker f).prod V).image p = U := by
      apply Zone.ext; intro x
      simp [p,Zone.mem_image,Pin.exists_pair]
      constructor
      · rintro ⟨a,b,⟨⟨ha,-⟩,hb⟩,rfl⟩
        exact U.add_mem ha (hg b hb).1
      · intro hx
        have hb := hf (Zone.act_mem_image f hx)
        obtain ⟨ha,eq⟩ := hg _ hb
        exact ⟨_,_,⟨⟨U.sub_mem hx ha,by simp [eq]⟩,hb⟩, by simp⟩
    simpa [e, hw.prod] using hw.image_le ((U.ker f).prod V) p
  · have e : U.image f = V := by
      refine le_antisymm hf (Zone.le_iff.mpr fun y hy => Zone.mem_image.mpr ⟨_, hg _ hy⟩)
    simpa [e] using hw.grade U f

variable {I : NSA.Obj.{0}} [G.Small I] {W : I → kx.Wire}

open IPred

theorem pi (U : ∀ i, C.Zone (W i))
    (hW : Legal W := by assumption) (hU : Legal U := by assumption) :
    w (Zone.pi U) = Scale.sum (fun i => w (U i)) := by
  classical
  have hwL := hw.isLegal
  let P (s : IPred I) := Zone.pi fun i => if i ∈ s then U i else ⊥
  have step (s) (i : I) (hi : i ∉ s) :
      w (P (plus i s)) = w (P s) + w (U i) := by
    let S := plus i s
    have hiS : i ∈ S := by simp [S]
    have k : (P S).ker (Knobs.eval W i) = P s := by
      apply Zone.ext; intro x
      have p4l_1 : Legal W := hW
      have p4l_2 : Legal fun i_1 => if i_1 = i ∨ i_1 ∈ s then U i_1 else ⊥ := legal_fun fun J x a => plot_ite (Plot.app (Plot.app (legal_or J) (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a)
        (legal_auto i J))) (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a))) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app (hW J) a))
      have p4l_3 : Legal fun i => if i ∈ s then U i else ⊥ := legal_fun fun J x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a)) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app
        (hW J) a))
      simp (disch := assumption) only [P,S,Zone.mem_ker,Zone.mem_pi,mem_plus,Pin.act_eval]
      constructor
      · rintro ⟨hx,he⟩ j
        by_cases h : j = i
        · subst j; simp [he]
        simpa [h] using hx j
      · intro hx
        have e : x.eval i = 0 := by simpa [hi] using hx i
        refine ⟨fun j => ?_,e⟩
        by_cases h : j = i
        · subst j; simp [e]
        simpa [h] using hx j
    rw [← k]
    refine hw.split (P S) (U i) (Knobs.eval W i) (Knobs.single W i) ?_ ?_
    · simpa [hiS] using Zone.image_eval_pi_le (fun j => if j ∈ S then U j else ⊥) i
    · intro y hy
      have p4l_1 : Legal W := hW
      have p4l_2 : Legal fun i => if i ∈ S then U i else ⊥ := legal_fun fun J x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const S J) a)) (Plot.app (hU J) a) (Plot.app (Zone.legal_bot J) (Plot.app
        (hW J) a))
      simp (disch := assumption) [P]
      intro j
      by_cases h : j = i
      · subst j; simpa [hW,hiS]
      rw [Pin.eval_act_single_of_ne (hW := by exact fun I => hW I) h]
      exact Zone.zero_mem _
  simpa [P, hw.bot] using ipred_eq_sum (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hwL J) (legal_auto (Knobs.pi W) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (legal_auto I J)) (plot_proof
    fun i => ‹Scale.Small G I›)) (hW J)) (plot_fun fun J_1 r x_1 a_1 => plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.reindex a r)) a_1)) (Plot.app (hU J_1) a_1) (Plot.app (Zone.legal_bot J_1) (Plot.app (hW J_1) a_1)))))
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hwL J) (Plot.app (hW J) a)) (Plot.app (hU J) a)) (fun s => w (P s)) (fun i => w (U i)) step

end IsWeight

theorem dim_isWeight : IsWeight (@Zone.dim G kx C) where
  isLegal := by exact fun I => Zone.legal_dim I
  nonneg U := U.dim_nonneg
  grade U f := (U.dim_ker_add_image f).le
  prod_le U V := (U.dim_prod V).le

theorem Zone.dim_pi {I : NSA.Obj.{0}} [G.Small I] {W : I → kx.Wire}
    (U : ∀ i, C.Zone (W i))
    (hW : Legal W := by assumption) (hU : Legal U := by assumption) :
    (Zone.pi U).dim = Scale.sum (fun i => (U i).dim) :=
  dim_isWeight.pi (hW := by exact fun I => hW I) (hU := by exact fun I => hU I) U

end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.NSA.RSumMore
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog

open HMeasure Growth Classical

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace HFinset


def filter (p : IPred I) (s : HFinset I) : HFinset I :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop))) × (Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.2.filter ρ.1.2) (push _ _ (HFinset I) (push _ _ (IPred I) (push _ _ (fixed (Type u)) empty I) p) s) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ap, hp⟩ := (rep_arr hI (rep_std j Prop)).exists_rep p
    obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hp.reidx r2)) hs) (rep_hFinset ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_filter {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {p : IPred I} {ap : (i : Sample) → (aI i) → Prop} (hp : Rep j p ap)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as) :
    Rep j (filter p s) (fun i => (as i).filter (ap i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hp) hs)

def ofPredCore (p : IPred I) (h : IsHFinite (ISub p)) : HFinset I :=
  Prog.read { ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) // Finite (Subtype ρ.2) } (fun ρ => Finset ρ.1.1.2) (fun ρ => (show Set.Finite {k | ρ.1.2 k} from ρ.2).toFinset) (assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Finite (Subtype ρ.2)) (IsHFinite (ISub p)) (push _ _ (IPred I) (push _ _ (fixed (Type u)) empty I) p) h) (HFinset I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ap, hp⟩ := (rep_arr hI (rep_std j Prop)).exists_rep p
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((rep_finite (rep_isubtype (hI.reidx r1) hp)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Finite (Subtype ρ.2)) (IsHFinite (ISub p)) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hp.reidx r2))) (rep_hFinset ((hI.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_ofPredCore {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {p : IPred I} {ap : (i : Sample) → (aI i) → Prop} (hp : Rep j p ap)
    (h : IsHFinite (ISub p)) (ah : ∀ i, Finite (Subtype (ap i))) :
    Rep j (ofPredCore p h) (fun i => (show Set.Finite {k | (ap i) k} from (ah i)).toFinset) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Prop)) (fun ρ => Finite (Subtype ρ.2)) (IsHFinite (ISub p)) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hp))

def ofPred (p : IPred I) [h : HFinite (ISub p)] : HFinset I := ofPredCore p h.out
set_option maxHeartbeats 1500000 in
theorem rep_binary (f : ∀ X : Type u, Finset X → Finset X → Finset X) {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {s : HFinset I} {as : (i : Sample) → Finset (aI i)} (hs : Rep j s as)
    {t : HFinset I} {aT : (i : Sample) → Finset (aI i)} (ht : Rep j t aT) :
    Rep j (binary f s t) (fun i => f (aI i) (as i) (aT i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hs) ht)

@[simp] theorem mem_ofPred {p : IPred I} [F : HFinite (ISub p)] {i : I} :
    i ∈ ofPred p ↔ i ∈ p := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ap, hp⟩ := (rep_arr hI (rep_std j Prop)).exists_rep p
  obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
  obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((rep_finite (rep_isubtype ((hI.reidx r1).reidx r2) (hp.reidx r2))).mp F.out)
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hp := ((hp.reidx r2).reidx r3)
  have hk := (hk.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_ofPredCore hI hp F.out ah) hk)
    (rep_truth (rep_ieval hI (rep_std r3.stage Prop) hp hk))).mpr
  exact Eventually.of_forall fun _ => by simp

@[simp] theorem mem_filter {p : IPred I} {s : HFinset I} {i : I} :
    i ∈ filter p s ↔ i ∈ s ∧ i ∈ p := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ap, hp⟩ := (rep_arr hI (rep_std j Prop)).exists_rep p
  obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep i
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hp := ((hp.reidx r2).reidx r3)
  have hs := (hs.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_filter hI hp hs) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (rep_truth (rep_ieval hI (rep_std r3.stage Prop) hp hk)))).mpr
  exact Eventually.of_forall fun _ => by simp

@[simp] theorem mem_union {s t : HFinset I} {i : I} :
    i ∈ s ∪ t ↔ i ∈ s ∨ i ∈ t := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  obtain ⟨r2, aT, ht⟩ := (rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep i
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hs := ((hs.reidx r2).reidx r3)
  have ht := (ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b => a ∪ b) hI hs ht) hk)
    (tr_or _ _ _ _ (rep_mem hI hs hk) (rep_mem hI ht hk))).mpr
  exact Eventually.of_forall fun _ => by simp

@[simp] theorem mem_inter {s t : HFinset I} {i : I} :
    i ∈ s ∩ t ↔ i ∈ s ∧ i ∈ t := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  obtain ⟨r2, aT, ht⟩ := (rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep i
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hs := ((hs.reidx r2).reidx r3)
  have ht := (ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b => a ∩ b) hI hs ht) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (rep_mem hI ht hk))).mpr
  exact Eventually.of_forall fun _ => by simp

@[simp] theorem mem_sdiff {s t : HFinset I} {i : I} :
    i ∈ s \ t ↔ i ∈ s ∧ i ∉ t := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
  obtain ⟨r2, aT, ht⟩ := (rep_hFinset (hI.reidx r1)).exists_rep t
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep i
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hs := ((hs.reidx r2).reidx r3)
  have ht := (ht.reidx r3)
  apply (tr_iff _ _ _ _ (rep_mem hI (rep_binary (fun _ a b => a \ b) hI hs ht) hk)
    (tr_and _ _ _ _ (rep_mem hI hs hk) (tr_not _ _ (rep_mem hI ht hk)))).mpr
  exact Eventually.of_forall fun _ => by simp

end HFinset


def completeOn (p : IPred I) (d : Arr I J) (g : Arr (ISub p) J) : Arr I J :=
  Prog.read ((ρ : ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (Type u))) × (Type v))) × (ρ.1.2 → Prop))) × (ρ.1.1.2 → ρ.1.2))) × (Subtype ρ.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => fun k => if e : ρ.1.1.2 k then ρ.2 ⟨k,e⟩ else ρ.1.2 k) (push _ _ (Arr (ISub p) J) (push _ _ (Arr I J) (push _ _ (IPred I) (push _ _ (fixed (Type v)) (push _ _ (fixed (Type u)) empty I) J) p) d) g) (Arr I J) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aJ, hJ⟩ := (rep_std j (Type v)).exists_rep J
    obtain ⟨r2, ap, hp⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
    obtain ⟨r3, ad, hd⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hJ.reidx r2)).exists_rep d
    obtain ⟨r4, ag, hg⟩ := (rep_arr (rep_isubtype (((hI.reidx r1).reidx r2).reidx r3) (hp.reidx r3)) ((hJ.reidx r2).reidx r3)).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)) (((hJ.reidx r2).reidx r3).reidx r4)) ((hp.reidx r3).reidx r4)) (hd.reidx r4)) hg) (rep_arr ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (((hJ.reidx r2).reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_completeOn {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {J : Obj.{v}} {aJ : (i : Sample) → Type v} (hJ : Rep j J aJ)
    {p : IPred I} {ap : (i : Sample) → (aI i) → Prop} (hp : Rep j p ap)
    {d : Arr I J} {ad : (i : Sample) → (aI i) → (aJ i)} (hd : Rep j d ad)
    {g : Arr (ISub p) J} {ag : (i : Sample) → Subtype (ap i) → (aJ i)} (hg : Rep j g ag) :
    Rep j (completeOn p d g) (fun i => fun k => if e : (ap i) k then (ag i) ⟨k,e⟩ else (ad i) k) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hJ) hp) hd) hg)

theorem completeOn_apply (p : IPred I) (d : Arr I J) (g : Arr (ISub p) J) (k : I) (h : k ∈ p) :
    completeOn p d g k = g (isub k h) := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aJ, hJ⟩ := (rep_std j (Type v)).exists_rep J
  obtain ⟨r2, ap, hp⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep p
  obtain ⟨r3, ad, hd⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hJ.reidx r2)).exists_rep d
  obtain ⟨r4, ag, hg⟩ := (rep_arr (rep_isubtype (((hI.reidx r1).reidx r2).reidx r3) (hp.reidx r3)) ((hJ.reidx r2).reidx r3)).exists_rep g
  obtain ⟨r5, ak, hk⟩ := (((((hI.reidx r1).reidx r2).reidx r3).reidx r4)).exists_rep k
  obtain ⟨r6, _, ah⟩ := reindex_of_eventually ((rep_truth (rep_ieval (((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (rep_std r5.stage Prop) (((hp.reidx r3).reidx r4).reidx r5) hk)).mp h)
  have hI := ((((((hI.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hJ := (((((hJ.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hp := ((((hp.reidx r3).reidx r4).reidx r5).reidx r6)
  have hd := (((hd.reidx r4).reidx r5).reidx r6)
  have hg := ((hg.reidx r5).reidx r6)
  have hk := (hk.reidx r6)
  have hc := rep_completeOn hI hJ hp hd hg
  apply ((rep_ieval hI hJ hc hk).eq_iff (rep_ieval (rep_isubtype hI hp) hJ hg (rep_isub hI hp hk h ah))).mpr
  exact Eventually.of_forall fun i => dif_pos (ah i)

theorem Legal.extend_on {k : I → J} (h : Legal k) (p : IPred I) [Testable (ISub p)] :
    ∃ f : (Arr I J), ∀ i ∈ p, f i = k i := by
  obtain ⟨g,hg⟩ := Legal.internal (f := fun i : ISub p => k (ival i)) (legal_subfun h)
  obtain ⟨d⟩ := arr_nonempty k
  refine ⟨completeOn p d g,fun i hi => ?_⟩
  rw [completeOn_apply p d g i hi,← hg]
  exact congrArg _ (ival_isub ..)

namespace Scale
open HFinset

instance (s t : HFinset I) [G.Light s] [G.Light t] : G.Light (s ∪ t) := by
  have e : (HFinset.card (s ∪ t) : (fixed Real)) ≤ HFinset.card s + HFinset.card t := by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, aT, ht⟩ := (rep_hFinset (hI.reidx r1)).exists_rep t
    have hI := ((hI.reidx r1).reidx r2)
    have hs := (hs.reidx r2)
    apply (ple (phnat (α := ℝ) (rep_card hI (rep_binary (fun _ a b => a ∪ b) hI hs ht)))
        (pa (phnat (α := ℝ) (rep_card hI hs)) (phnat (α := ℝ) (rep_card hI ht)))).mpr
    apply Eventually.of_forall
    intro i
    exact_mod_cast Finset.card_union_le ..
  exact ⟨((G.light_mod s).add (G.light_mod t)).of_between (trop_hnatCast _) e⟩

instance (s t : HFinset I) [G.Light s] : G.Light (s ∩ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_inter.mp h).1

instance (s t : HFinset I) [G.Light s] : G.Light (s \ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_sdiff.mp h).1

instance (p : IPred I) (s : HFinset I) [G.Light s] : G.Light (HFinset.filter p s) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_filter.mp h).1

instance (p : IPred I) [HFinite (ISub p)] [G.Small (ISub p)] : G.Light (HFinset.ofPred p) := by
  have e : HFinset.pred (HFinset.ofPred p) = p := ipred_ext (by simp)
  exact ⟨by rw [← HFinset.hcard_sub, e]; exact G.small_mod _⟩

private theorem tr_arrow {j : Stage} {p q : Prop} {a b : Sample → Prop}
    (h : Tr j p a) (e : Tr j q b) : Tr j (p → q) (fun i => a i → b i) := by
  simp only [imp_iff_not_or]
  exact tr_or _ _ _ _ (tr_not _ _ h) e

private theorem hsum_change {s : HFinset I} {t : HFinset J} (k : Arr I J) (b : Arr J (fixed Real))
    (into : ∀ i ∈ s, k i ∈ t)
    (inj : ∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i')
    (surj : ∀ j ∈ t, ∃ i ∈ s, k i = j) :
    hsumOn s (fun i => b (k i)) = hsumOn t b := by
  obtain ⟨j,a,c,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩ := (rep_hFinset (hj.reidx r)).exists_rep t
  have hI := (hi.reidx r).reidx u
  have hJ := (hj.reidx r).reidx u
  obtain ⟨v,K,hk⟩ := (rep_arr hI hJ).exists_rep k
  obtain ⟨w,B,hb⟩ := (rep_arr (hJ.reidx v) (rep_std _ ℝ)).exists_rep b
  have hI := (hI.reidx v).reidx w
  have hJ := (hJ.reidx v).reidx w
  have hs := ((hs.reidx u).reidx v).reidx w
  have ht := (ht.reidx v).reidx w
  have hk := hk.reidx w
  have h1 := (tr_all I _ (fun x => x ∈ s → k x ∈ t)
      (fun i x => x ∈ S (u (v (w i))) → K (w i) x ∈ T (v (w i))) hI (by
    intro x m X hx
    exact tr_arrow (rep_mem (hI.reidx m) (hs.reidx m) hx)
      (rep_mem (hJ.reidx m) (ht.reidx m) (rep_ieval (hI.reidx m) (hJ.reidx m) (hk.reidx m) hx)))).mp into
  have h2 := (tr_all I _ (fun x => x ∈ s → ∀ y ∈ s, k x = k y → x = y)
      (fun i x => x ∈ S (u (v (w i))) → ∀ y ∈ S (u (v (w i))), K (w i) x = K (w i) y → x = y) hI (by
    intro x m X hx
    apply tr_arrow (rep_mem (hI.reidx m) (hs.reidx m) hx)
    have hi := hI.reidx m
    have hj := hJ.reidx m
    have hh := hk.reidx m
    refine tr_all I _ _ _ hi ?_
    intro y n Y hy
    apply tr_arrow (rep_mem (hi.reidx n) ((hs.reidx m).reidx n) hy)
    exact tr_arrow (((rep_ieval hi hj hh hx).reidx n).eq_iff
      (rep_ieval (hi.reidx n) (hj.reidx n) (hh.reidx n) hy)) ((hx.reidx n).eq_iff hy))).mp inj
  have h3 := (tr_all J _ (fun y => y ∈ t → ∃ x ∈ s, k x = y)
      (fun i y => y ∈ T (v (w i)) → ∃ x ∈ S (u (v (w i))), K (w i) x = y) hJ (by
    intro y m Y hy
    apply tr_arrow (rep_mem (hJ.reidx m) (ht.reidx m) hy)
    refine tr_ex I _ _ _ (hI.reidx m) ?_
    intro x n X hx
    have hi := (hI.reidx m).reidx n
    exact tr_and _ _ _ _ (rep_mem hi ((hs.reidx m).reidx n) hx)
      ((rep_ieval hi ((hJ.reidx m).reidx n) ((hk.reidx m).reidx n) hx).eq_iff (hy.reidx n)))).mp surj
  have left := rep_heval hI (rep_count hI hs) (fun i => b (k i)) (fun i x => B i (K (w i) x))
    (fun x r X hx => rep_ieval (hJ.reidx r) (rep_std _ ℝ) (hb.reidx r)
      (rep_ieval (hI.reidx r) (hJ.reidx r) (hk.reidx r) hx))
  have right := rep_heval hJ (rep_count hJ ht) (fun x => b x) B
    (fun x r X hx => rep_ieval (hJ.reidx r) (rep_std _ ℝ) (hb.reidx r) hx)
  apply (left.eq_iff right).mpr
  filter_upwards [h1,h2,h3] with i e1 e2 e3
  simp only [FMeasure.eval_count]
  exact Finset.sum_bij (fun x _ => K (w i) x) e1 e2
    (fun y hy => let ⟨x,hx,e⟩ := e3 y hy; ⟨x,hx,e⟩) (fun _ _ => rfl)

section
variable {s : HFinset I} {t : HFinset J} [G.Light s] [G.Light t]

theorem sumOn_bij (k : I → J) (hk : Legal k)
    (into : ∀ i ∈ s, k i ∈ t)
    (inj : ∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i')
    (surj : ∀ j ∈ t, ∃ i ∈ s, k i = j)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i ∈ s, f i = g (k i)) :
    sumOn s f = sumOn t g := by
  wlog internal : IsInternal k generalizing k
  · have testableS := Small.testable G (ISub (HFinset.pred s))
    obtain ⟨f,hf⟩ := hk.extend_on (HFinset.pred s)
    simp only [HFinset.mem_pred] at hf
    exact this f (legal_ieval_const f) (fun i hi => hf i hi ▸ into i hi)
      (fun i hi j hj => by rw [hf i hi, hf j hj]; exact inj i hi j hj)
      (fun j hj => by obtain ⟨i,hi,e⟩ := surj j hj; exact ⟨i,hi,(hf i hi).trans e⟩)
      (fun i hi => by rw [hf i hi]; exact eq i hi) ⟨_,rfl⟩
  obtain ⟨k,rfl⟩ := internal
  have := count_slim G t
  obtain ⟨b,h⟩ := hg.approxRes_on (count t)
  rw [supp_count] at h
  have a := sumOn_approx s (f:=f) (g:=fun i => b (k i)) (legal_fun fun _ _ hx => (legal_ieval_const b).map ((legal_ieval_const k).map hx))
    (fun i hi => by rw [eq i hi]; exact h _ (into _ hi))

  rw [hsum_change k b into inj surj] at a
  exact R.eq_iff.mpr (a.symm.trans (sumOn_approx t (legal_ieval_const b) h))

theorem sum_bij [G.Small I] [G.Small J] (k : I → J) (hk : Legal k)
    (bij : Function.Bijective k)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i, f i = g (k i)) :
    sum f = sum g := by
  exact sumOn_bij k hk (by simp) (fun _ _ _ _ h => bij.1 h)
    (by simpa using (fun j => bij.2 j)) hg (fun i _ => eq i)

end

theorem sum_subtype
    {p : IPred I} [G.Small (ISub p)]
    {s : HFinset I} [G.Light s]
    (e : ∀ i, i ∈ p ↔ i ∈ s) {f : I → G.R} (hf : Legal f) :
    sum (fun x : ISub p => f (ival x)) = sumOn s f := by
  have := G.small_hFinite (ISub p)
  exact sumOn_bij ival legal_ival (fun x _ => (e _).mp (ival_mem x))
    (fun _ _ _ _ => ival_inj)
    (fun i hi => ⟨isub i ((e i).mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
    hf (fun _ _ => rfl)

section
variable {s t : HFinset I} [G.Light s] [G.Light t] {f : I → G.R}

theorem sumOn_union (hf : Legal f) (h : ∀ i ∈ s, i ∉ t) :
    sumOn (s ∪ t) f = sumOn s f + sumOn t f := by
  have := count_slim G (s ∪ t)
  obtain ⟨a,ha⟩ := hf.approxRes_on (count (s ∪ t))
  rw [supp_count] at ha
  have A := sumOn_approx s (legal_ieval_const a) (fun i hi => ha i (HFinset.mem_union.mpr (.inl hi)))
  have B := sumOn_approx t (legal_ieval_const a) (fun i hi => ha i (HFinset.mem_union.mpr (.inr hi)))
  have C := sumOn_approx (s ∪ t) (legal_ieval_const a) ha
  have e : hsumOn (s ∪ t) a = hsumOn s a + hsumOn t a := by

    rw [hsumOn,hsumOn,hsumOn,heval_arr,heval_arr,heval_arr]
    obtain ⟨j,X,hi⟩ := exists_rep_hy I
    obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
    obtain ⟨u,T,ht⟩ := (rep_hFinset (hi.reidx r)).exists_rep t
    obtain ⟨v,A,ha'⟩ := (rep_arr ((hi.reidx r).reidx u) (rep_std _ ℝ)).exists_rep a
    have hi := ((hi.reidx r).reidx u).reidx v
    have hs := (hs.reidx u).reidx v
    have ht := ht.reidx v
    have he := (tr_all _ _ (fun x => x ∈ s → x ∉ t)
      (fun i x => x ∈ S (u (v i)) → x ∉ T (v i)) hi (fun x m X hx =>
        tr_arrow (rep_mem (hi.reidx m) (hs.reidx m) hx)
          (tr_not _ _ (rep_mem (hi.reidx m) (ht.reidx m) hx)))).mp h
    have hu := rep_binary (fun _ x y => x ∪ y) hi hs ht
    apply ((rep_eval hi (rep_count hi hu) ha').eq_iff
      (pa (rep_eval hi (rep_count hi hs) ha') (rep_eval hi (rep_count hi ht) ha'))).mpr
    filter_upwards [he] with i hi'
    simp only [FMeasure.eval_count]
    exact Finset.sum_union (Finset.disjoint_left.mpr hi')
  rw [e] at C
  exact R.eq_iff.mpr (C.symm.trans (A.add B))

theorem sumOn_sdiff (hf : Legal f) (h : s ⊆ t) :
    sumOn (t \ s) f + sumOn s f = sumOn t f := by
  have e : t \ s ∪ s = t := by
    apply HFinset.ext
    intro i
    simp only [HFinset.mem_union,HFinset.mem_sdiff]
    exact ⟨fun e => e.elim And.left (fun v => h v), fun u => or_iff_not_imp_right.mpr fun v => ⟨u,v⟩⟩
  simpa only [e] using
    (sumOn_union (s:=t \ s) (t:=s) hf (fun i hi => (HFinset.mem_sdiff.mp hi).2)).symm

theorem sumOn_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → f i = 0) :
    sumOn s f = sumOn t f := by
  rw [← sumOn_sdiff hf h]
  rw [sumOn_congr (t \ s) hf (g:=fun _ => 0) (legal_fun fun _ _ _ => legal_auto (0 : G.R) _)
    (fun i hi => (HFinset.mem_sdiff.mp hi).elim (z i)),sumOn_const,mul_zero,zero_add]

theorem sumOn_le_of_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → 0 ≤ f i) :
    sumOn s f ≤ sumOn t f := by
  rw [← sumOn_sdiff hf h]
  exact le_add_of_nonneg_left (sumOn_nonneg _ hf (fun i hi =>
    (HFinset.mem_sdiff.mp hi).elim (z i)))

theorem sumOn_mask {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ i ∈ t ∧ p i) (hf : Legal f) :
    sumOn t (fun i => if p i then f i else 0) = sumOn s f := by
  have l : Legal (fun i => if p i then f i else 0) :=
    legal_fun fun W _ h => plot_ite (hp.map h) (hf.map h) (legal_auto (0 : G.R) W)
  exact (sumOn_subset l
      (show s ⊆ t from fun i hi => ((e i).mp hi).1)
      (fun i hi n => ite_eq_right (fun pi => n ((e i).mpr ⟨hi,pi⟩)))).symm.trans
    (sumOn_congr s l hf (fun i hi => ite_eq_left (((e i).mp hi).2)))

theorem sum_mask [G.Small I] {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ p i) (hf : Legal f) :
    sum (fun i => if p i then f i else 0) = sumOn s f :=
  sumOn_mask hp (by simpa) hf

end


private theorem mem_pair {s : HFinset I} {t : HFinset J} (i : I) (k : J) (e : i ∈ s) (g : k ∈ t) :
    ipair i k ∈ HFinset.product s t := by
  obtain ⟨j,X,Y,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩ := (rep_hFinset (hj.reidx r)).exists_rep t
  have hi := (hi.reidx r).reidx u
  have hj := (hj.reidx r).reidx u
  have hs := hs.reidx u
  obtain ⟨v,A,ha⟩ := hi.exists_rep i
  obtain ⟨w,B,hb⟩ := (hj.reidx v).exists_rep k
  have hi := (hi.reidx v).reidx w
  have hj := (hj.reidx v).reidx w
  have hs := (hs.reidx v).reidx w
  have ht := (ht.reidx v).reidx w
  have ha := ha.reidx w
  apply (rep_mem (rep_prod hi hj) (rep_product hi hj hs ht) (rep_ipair hi hj ha hb)).mpr
  filter_upwards [(rep_mem hi hs ha).mp e, (rep_mem hj ht hb).mp g] with l h₁ h₂
  exact Finset.mem_product.mpr ⟨h₁,h₂⟩

private theorem card_prod (s : HFinset I) (t : HFinset J) :
    (HFinset.card (HFinset.product s t) : Hy ℝ) = (HFinset.card s : Hy ℝ) * HFinset.card t := by
  obtain ⟨j,X,Y,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩ := (rep_hFinset (hj.reidx r)).exists_rep t
  have hi := (hi.reidx r).reidx u
  have hj := (hj.reidx r).reidx u
  have hs := hs.reidx u
  apply ((phnat (α := ℝ) (rep_card (rep_prod hi hj) (rep_product hi hj hs ht))).eq_iff
    (pm (phnat (α := ℝ) (rep_card hi hs)) (phnat (α := ℝ) (rep_card hj ht)))).mpr
  exact Eventually.of_forall fun _ => by simp

private theorem hsum_prod (s : HFinset I) (t : HFinset J) (a : Arr (ProdObj I J) (fixed ℝ)) :
    hsumOn (HFinset.product s t) a = hsumOn s (fun i => hsumOn t (fun j => a (ipair i j))) := by
  obtain ⟨j,X,Y,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
  obtain ⟨u,T,ht⟩ := (rep_hFinset (hj.reidx r)).exists_rep t
  have hi := (hi.reidx r).reidx u
  have hj := (hj.reidx r).reidx u
  have hs := hs.reidx u
  obtain ⟨v,A,ha⟩ := (rep_arr (rep_prod hi hj) (rep_std _ ℝ)).exists_rep a
  have hi := hi.reidx v
  have hj := hj.reidx v
  have hs := hs.reidx v
  have ht := ht.reidx v
  have hp := rep_prod hi hj
  have left := rep_heval hp (rep_count hp (rep_product hi hj hs ht)) (fun x => a x) A
    (fun x w X hx => rep_ieval (hp.reidx w) (rep_std _ ℝ) (ha.reidx w) hx)
  have right := rep_heval hi (rep_count hi hs) (fun i => hsumOn t (fun j => a (ipair i j)))
    (fun i x => (FMeasure.count (T (v i))).eval (fun y => A i (x,y))) (by
      intro x w X hx
      refine rep_heval (hj.reidx w) ((rep_count hj ht).reidx w) _
        (fun i y => A (w i) (X i,y)) ?_
      intro y q Y hy
      exact rep_ieval ((hp.reidx w).reidx q) (rep_std _ ℝ) ((ha.reidx w).reidx q)
        (rep_ipair ((hi.reidx w).reidx q) ((hj.reidx w).reidx q) (hx.reidx q) hy))
  apply (left.eq_iff right).mpr
  apply Eventually.of_forall
  intro i
  simp only [FMeasure.eval_count]
  exact Finset.sum_product _ _ _

instance (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t] :
    G.Light (HFinset.product s t) := by
  have e : (HFinset.card (HFinset.product s t) : (fixed Real)) =
      (HFinset.card s : (fixed Real)) * HFinset.card t := card_prod s t
  exact ⟨by rw [e]; exact (G.light_mod s).mul (G.light_mod t)⟩

theorem sumOn_product
    (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t]
    {f : ((ProdObj I J)) → G.R} (hf : Legal f) :
    sumOn (HFinset.product s t) f = sumOn s (fun i => sumOn t (fun j => f (ipair i j))) := by
  have := count_slim G (HFinset.product s t)
  have := count_slim G t
  obtain ⟨a,h⟩ := hf.approxRes_on (count (HFinset.product s t))
  rw [supp_count] at h

  have l := (legal_ieval_const a).curryPair
  have q := sumOn_approx (HFinset.product s t) (legal_ieval_const a) h
  rw [hsum_prod] at q
  exact R.eq_iff.mpr (q.symm.trans (sumOn_approx s (l.innerEval (count t))
    (fun i hi => sumOn_approx t (l.app (legal_auto i)) (fun k hk => h _ (mem_pair i k hi hk)))))

theorem sum_prod
    [G.Small I] [G.Small J]
    {f : ((ProdObj I J)) → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ipair i j))) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  have e : HFinset.product (HFinset.univ I) (HFinset.univ J) = HFinset.univ _ := by
    apply HFinset.ext
    intro x
    rw [← ipair_eta x]
    exact iff_of_true (mem_pair _ _ (mem_univ _) (mem_univ _)) (mem_univ _)
  simpa only [e] using sumOn_product (HFinset.univ I) (HFinset.univ J) hf


private theorem rep_hsumFin {j : Stage} {X : Obj.{u}} [fin : HFinite X]
    {Y : Sample → Type u} (hi : Rep j X Y) (fi : ∀ i, Finite (Y i))
    (f : X → Hy ℝ) (F : ∀ i, Y i → ℝ)
    (h : ∀ (k : X) (r : Reidx j) (x : ∀ i, Y (r i)), Rep r.stage k x →
      Rep r.stage (f k) (fun i => F (r i) (x i))) :
    Rep j (hsum f) (fun i => letI := fi i; letI := Fintype.ofFinite (Y i); ∑ x, F i x) := by
  have m := rep_heval hi (rep_count hi (rep_allS hi fin.out fi)) f F h
  simpa only [FMeasure.eval_count] using! m

private theorem family_finite {j : Stage} {X : Sample → Type u} (hi : Rep j I X)
    {B : Arr I (fixed (Type v))} {Y : ∀ i, X i → Type v} (hb : Rep j B Y)
    (h : ∀ i, HFinite (B i)) : ∀ᶠ i in base j, ∀ x, Finite (Y i x) :=
  (tr_all _ _ (fun k => IsHFinite (B k)) (fun i => fun k => Finite (Y i k)) hi
    (fun k r y hy => rep_finite (rep_ieval (hi.reidx r) (rep_std _ (Type v)) (hb.reidx r) hy))).mp
    (fun i => (h i).out)

section
variable [G.Small I] {B : Arr I (fixed (Type v))}
  [h : ∀ i, G.Small (B i)]

instance : G.Small (ISigma B) := by
  have fi := G.small_hFinite I
  have fb : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  obtain ⟨j,X,hi⟩ := exists_rep_hy I
  obtain ⟨r,Y,hb⟩ := (rep_arr hi (rep_std _ (Type v))).exists_rep B
  have hi := hi.reidx r
  obtain ⟨u,_,e⟩ := reindex_of_eventually (((rep_finite hi).mp fi.out).and (family_finite hi hb fb))
  have hi := hi.reidx u
  have hb := hb.reidx u
  constructor
  · refine ⟨(rep_finite (rep_sigma hi hb)).mpr (Eventually.of_forall fun i => ?_)⟩
    have := (e i).1
    have := (e i).2
    infer_instance
  · have E : (hcard (ISigma B) : Hy ℝ) = hsum (fun i => hcard (B i)) := by
      have l := phnat (α := ℝ) (rep_hcard (rep_sigma hi hb))
      have m := rep_hsumFin hi (fun i => (e i).1) (fun i => hcard (B i))
        (fun i x => (Nat.card (Y (u i) x) : ℝ))
        (fun k v K hk => phnat (rep_hcard (rep_ieval (hi.reidx v) (rep_std _ (Type _)) (hb.reidx v) hk)))
      apply (l.eq_iff m).mpr
      apply Eventually.of_forall
      intro i
      have := (e i).1
      have := (e i).2
      letI := Fintype.ofFinite (X (r (u i)))
      rw [Nat.card_sigma, Nat.cast_sum]
    rw [E]
    have l : Legal (fun i => (hcard (B i) : Hy ℝ)) := by
      apply legal_fun
      intro W k hk
      have b := (legal_ieval_const B).map hk
      have a : Plot (fun i => hcard (B (k i))) := plot_read _ _ _ (plot_push _ _ (legal_auto empty W) b)
      exact Lift.plot_map (fun n : ℕ => (n : ℝ)) a
    have c := count_slim G (HFinset.univ I)
    exact heval_mod _ l (fun i _ => G.small_mod _)

theorem sum_sigma
    {f : ISigma B → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ISigma.mk i j))) := by
  have fi := G.small_hFinite I
  have fb : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  have fs := G.small_hFinite (ISigma B)
  have tt := Small.testable G (ISigma B)
  obtain ⟨a,ha⟩ := hf.approxRes
  have eq : hsum a = hsum (fun i => hsum (fun j => a (ISigma.mk i j))) := by
    obtain ⟨j,X,hi⟩ := exists_rep_hy I
    obtain ⟨r,Y,hb⟩ := (rep_arr hi (rep_std _ (Type v))).exists_rep B
    have hi := hi.reidx r
    obtain ⟨u,_,e⟩ := reindex_of_eventually (((rep_finite hi).mp fi.out).and (family_finite hi hb fb))
    have hi := hi.reidx u
    have hb := hb.reidx u
    obtain ⟨w,A,ha⟩ := (rep_arr (rep_sigma hi hb) (rep_std _ ℝ)).exists_rep a
    have hi := hi.reidx w
    have hb := hb.reidx w
    have hs := rep_sigma hi hb
    have hs' : ∀ i, Finite (Sigma (Y (u (w i)))) := by
      intro i
      have := (e (w i)).1
      have := (e (w i)).2
      infer_instance
    have l := rep_hsumFin hs hs' (fun z => a z) A (fun z q Z hz =>
      rep_ieval (hs.reidx q) (rep_std _ ℝ) (ha.reidx q) hz)
    have m := rep_hsumFin hi (fun i => (e (w i)).1)
      (fun i => hsum (fun y => a (ISigma.mk i y)))
      (fun i x => letI := (e (w i)).2 x; letI := Fintype.ofFinite (Y (u (w i)) x)
                  ∑ y, A i ⟨x,y⟩) (by
      intro x q XX hx
      have hY := rep_ieval (hi.reidx q) (rep_std _ (Type v)) (hb.reidx q) hx
      refine rep_hsumFin hY (fun i => (e (w (q i))).2 (XX i)) _ (fun i y => A (q i) ⟨XX i,y⟩) ?_
      intro y v YY hy
      exact rep_ieval ((hs.reidx q).reidx v) (rep_std _ ℝ) ((ha.reidx q).reidx v)
        (rep_smk ((hi.reidx q).reidx v) ((hb.reidx q).reidx v) (hx.reidx v) hy))
    apply (l.eq_iff m).mpr
    apply Eventually.of_forall
    intro i
    have := (e (w i)).1
    have := (e (w i)).2
    letI := Fintype.ofFinite (X (r (u (w i))))
    letI (x : X (r (u (w i)))) := Fintype.ofFinite (Y (u (w i)) x)
    rw [Finset.sum_sigma' (f:=fun x y => A i ⟨x,y⟩)]
    congr 1
    ext
    simp
  have l : Legal (fun i => hsum (fun j => a (ISigma.mk i j))) := by
    simp only [← eval_curry a, hsum, hsumOn, heval_arr]
    refine legal_fun fun W k hk => ?_
    have hb := (legal_ieval_const B).map hk
    have : ∀ i, HFinite (B (k i)) := fun _ => fb _
    exact plot_eval hb (plot_count hb (plot_univ hb)) ((legal_curry a).map hk)
  have q := sum_approx (legal_ieval_const a) ha
  rw [eq] at q
  exact R.eq_iff.mpr (q.symm.trans (sum_approx l (fun i =>
    sum_approx (by simpa only [← eval_curry a] using legal_ieval_const (curryISigma a i))
      (fun j => ha (ISigma.mk i j)))))

end

end Scale

section
variable [Testable I] (μ : HMeasure I) [G.ModMass μ]

theorem mass_mul_rexpect_normalize (h : 0 < mass μ) {f : I → G.R} (hf : Legal f) :
    G.res (mass μ) * rexpect (normalize μ h) f = reval μ f := by
  obtain ⟨a,ha,rfl⟩ := hf.liftRes
  let P := normalize μ h
  have m := heval_mod (HDist.measure P) (legal_ieval_const a) (fun i _ => ha i)
  have e : mass μ * heval (HDist.measure P) a = heval μ a := by
    rw [show heval (HDist.measure P) a = _ from heval_normalize μ h (legal_ieval_const a)]
    exact mul_div_cancel₀ _ h.ne'
  change G.res _ * reval (HDist.measure P) _ = _
  rw [reval_res _ (legal_ieval_const a) ha, reval_res μ (legal_ieval_const a) ha, ← Scale.res_mul (G.mod_mass μ) m, e]

theorem rexpect_normalize (h : 0 < mass μ) (m : G.res (mass μ) ≠ 0)
    {f : I → G.R} (hf : Legal f) :
    rexpect (normalize μ h) f = reval μ f / G.res (mass μ) := by
  rw [eq_div_iff m,mul_comm]; exact mass_mul_rexpect_normalize μ h hf

end

theorem Scale.light_card_pos (G : Scale) {s : HFinset I} [G.Light s] (h : ∃ i, i ∈ s) :
    0 < G.res (HFinset.card s) := by
  have e : 1 ≤ (HFinset.card s : (fixed Real)) := by
    obtain ⟨j,a,hi⟩ := exists_rep_hy I
    obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
    have hi := hi.reidx r
    apply (ple (po _) (phnat (α := ℝ) (HFinset.rep_card hi hs))).mpr
    filter_upwards [(tr_nemp hi hs).mp h] with i he
    exact_mod_cast Finset.card_pos.mpr he
  have h1 := (Scale.res_le_iff G.mod_one (G.light_mod s)).mpr (AlmostLE.of_le e)
  rw [Scale.res_one] at h1
  exact zero_lt_one.trans_le h1

theorem Scale.small_card_pos (G : Scale) (I : Obj) [G.Small I] [Nonempty I] :
    0 < G.res (hcard I) := by
  have := G.small_hFinite I
  rw [← HFinset.card_univ]
  exact G.light_card_pos ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

theorem rexpect_uniform [Testable I] (s : HFinset I) [G.Light s] (h)
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.uniform s h) f = Scale.sumOn s f / G.res (HFinset.card s) := by
  have m : 0 < mass (count s) := exists_mem_supp.mp (by simpa)
  have e : HDist.uniform s h = normalize (count s) m := by
    obtain ⟨j,a,hi⟩ := exists_rep_hy I
    obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
    have hi := hi.reidx r
    obtain ⟨u,_,he⟩ := reindex_of_eventually ((tr_nemp hi hs).mp h)
    have l := HDist.rep_uniform (hi.reidx u) (hs.reidx u) h he
    have k := rep_normalize (hi.reidx u) ((rep_count hi hs).reidx u) m (fun i => by
      rw [FMeasure.mass_count]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (he i)))
    exact (l.eq_iff k).mpr (Eventually.of_forall fun _ => rfl)
  rw [e, rexpect_normalize _ _ _ hf, mass_count]
  rw [mass_count]; exact (G.light_card_pos h).ne'

theorem rexpect_unif [Testable I] [G.Small I] [HFinite I] [Nonempty I]
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.unif I) f = Scale.sum f / G.res (hcard I) := by
  rw [HDist.unif, rexpect_uniform _ _ hf, HFinset.card_univ]

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.QBar.Base
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA HX Growth

structure QBar (G : Scale) (P : NSA.Obj.{0}) (labels : HFinset P) (D : G.R) (sigX : Sig G) where

  C : HX G sigX

  H : HX G sigX
  [rolls : H.Rolls]
  red (p : P) {A} (U : C.Zone A) : H.Zone A
  legal_red : Legal (@red)
  depth_nonneg : 0 ≤ D
  free_red {p} (hp : p ∈ labels) {A} (U : C.Zone A) :
    (red p U).obj.Free D U.dim
  red_off {p} (hp : p ∉ labels) {A} (U : C.Zone A) :
    red p U = ⊥
  red_carries (p) {A B} (U : C.Zone A) (f : sigX.Arr A B) (V : C.Zone B) :
    U.image f ≤ V → (red p U).image f ≤ red p V

instance QBar.hasRolls {G P labels D sigX} (q : QBar G P labels D sigX) : q.H.Rolls := q.rolls

structure QGauge (G : Scale) (P : NSA.Obj.{0}) (labels : HFinset P) [G.Light labels]
    (D : G.R) (sigX : Sig G) extends QBar G P labels D sigX where
  δ : G.R
  δ_nonneg : 0 ≤ δ
  lip : G.R
  lip_nonneg : 0 ≤ lip

  ht {A} (U : C.Zone A) : G.R
  ht_isWeight : IsWeight (@ht)
  ht_change {A} (U V : C.Zone A) :
    ht U ≤ ht V + lip * (U.leak V + V.leak U)

  ht_grade {A B} (U : C.Zone A) (f : sigX.Arr A B) :
    ht (U.ker f) + ht (U.image f) +
      Scale.sumOn labels (fun p => D * (U.image f).dim - ((red p U).image f).dim) ≤
    (1 + δ) * ht U

theorem QGauge.legal_ht {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} [G.Light labels] {D sigX} (q : QGauge G P labels D sigX) :
    Legal (@QGauge.ht _ _ _ _ _ _ q) := q.ht_isWeight.isLegal

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.EllipticRank.QBar.Reduction
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.QBar
open NSA HX Growth

variable {G P labels D sigX} (q : QBar G P labels D sigX) {A B : sigX.Wire}

@[simp] theorem dim_red_pos {p} (h : p ∈ labels) (U : q.C.Zone A) :
    (q.red p U).dim = D * U.dim :=
  by simpa using (q.free_red h U).dim

variable (p : P)

open Classical in

def active (_q : QBar G P labels D sigX) (p : P) : G.R := if p ∈ labels then D else 0

theorem legal_active : Legal (q.active) := by
  classical
  unfold active
  exact legal_fun fun J j hp => plot_ite
    (legal_truth.map ((legal_ieval_const (HFinset.pred labels)).map hp) |>
      fun w => by simpa only [HFinset.mem_pred] using (show Plot (fun i => j i ∈ HFinset.pred labels) from w))
    (legal_auto D J) (legal_auto (0 : G.R) J)

theorem active_nonneg : 0 ≤ q.active p := by unfold active; split; exact q.depth_nonneg; exact le_rfl

theorem dim_red (U : q.C.Zone A) : (q.red p U).dim = q.active p * U.dim := by
  unfold active
  split
  · exact q.dim_red_pos ‹_› _
  rw [q.red_off ‹_›]; simp

@[simp] theorem red_bot : q.red p (⊥ : q.C.Zone A) = ⊥ := by
  rw [← Zone.dim_eq_zero, q.dim_red]; simp

theorem image_red_le (U : q.C.Zone A) (f : sigX.Arr A B) :
    (q.red p U).image f ≤ q.red p (U.image f) :=
  q.red_carries p U f _ le_rfl

theorem red_mono {U V : q.C.Zone A} (h : U ≤ V) : q.red p U ≤ q.red p V := by
  have H := q.red_carries p U (Knobs.id A) V
  rw [Zone.image_le_iff,Zone.image_le_iff] at H
  simp only [HX.act_id] at H
  exact Zone.le_iff.mpr (H fun _ hx => h hx)

theorem red_whereIn_le (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    q.red p (U.whereIn f V) ≤ (q.red p U).whereIn f (q.red p V) := by
  have h : U.whereIn f V ≤ U := fun _ _ hx => (Zone.mem_whereIn.mp hx).1
  have g : (U.whereIn f V).image f ≤ V :=
    Zone.image_le_iff.mpr (fun _ hx => (Zone.mem_whereIn.mp hx).2)
  intro s x hx
  exact Zone.mem_whereIn.mpr
    ⟨q.red_mono p h hx, q.red_carries _ _ _ _ g (Zone.act_mem_image f hx)⟩

theorem leak_red_le (U V : q.C.Zone A) :
    (q.red p U).leak (q.red p V) ≤ q.active p * U.leak V := by
  unfold Zone.leak
  rw [q.dim_red, mul_sub, ← q.dim_red _ (U ⊓ V)]
  gcongr
  exact Zone.dim_mono (le_inf (q.red_mono _ inf_le_left) (q.red_mono _ inf_le_right))

theorem leak_image_red_le (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    ((q.red p U).image f).leak (q.red p V) ≤ q.active p * (U.image f).leak V := by
  exact (Zone.leak_mono_left (q.image_red_le _ _ _) _).trans (q.leak_red_le ..)

theorem red_prod (U : q.C.Zone A) (V : q.C.Zone B) :
    q.red p (U.prod V) = (q.red p U).prod (q.red p V) := by
  apply Zone.eq_of_le_of_dim_ge
  · intro s x hx
    have h1 := q.image_red_le p (U.prod V) (Knobs.fst A B)
    have h2 := q.image_red_le p (U.prod V) (Knobs.snd A B)
    rw [Zone.prod_image_fst] at h1
    rw [Zone.prod_image_snd] at h2
    exact Zone.mem_prod.mpr ⟨h1 (Zone.act_mem_image _ hx), h2 (Zone.act_mem_image _ hx)⟩
  · simp [dim_red, mul_add]

theorem red_pi {I : NSA.Obj.{0}} [G.Small I] {W : I → sigX.Wire}
    (U : ∀ i, q.C.Zone (W i)) (hW : Legal W := by assumption) (hU : Legal U := by assumption) :
    q.red p (Zone.pi U) = Zone.pi (fun i => q.red p (U i)) := by
  have rl : Legal (fun i => q.red p (U i)) :=
    legal_fun fun J _ hx => (((q.legal_red J).app (legal_auto p J)).app (hW.map hx)).app (hU.map hx)
  apply Zone.eq_of_le_of_dim_ge
  · rw [Zone.le_iff]
    intro x hx
    rw [Zone.mem_pi hW rl]
    exact fun i => q.red_carries _ _ _ _ (Zone.image_eval_pi_le U i)
      (Zone.act_mem_image _ hx)
  · rw [dim_red, Zone.dim_pi U, Zone.dim_pi (fun i => q.red p (U i))]
    simp only [dim_red]
    rw [Scale.sum_mul (G := G) (I := I)]
    exact legal_fun fun _ _ hx => (Zone.legal_dim.map (hW.map hx)).app (hU.map hx)

end OAI.NumberTheory.RankCircuits.QBar
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Boot
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

abbrev Params.B (z : Params) := z.G.res z.bar

structure Motor (z : Params) where

  sigX : Sig z.G

  Q : QGauge z.G hPrimes z.primes (2*z.B) sigX

  w : sigX.Wire

  track : z.mat → sigX.Arr w w
  legal_track : Legal track
  track_one : track 1 = Knobs.id w
  track_mul {A A'} : z.OK A → z.OK A' → track (A*A') = (track A).comp (track A')
  track_add {A A'} : z.OK A → z.OK A' → track (A+A') = track A + track A'

  unit : z.G.R

structure Chassis extends Params where
  motor : Motor toParams

namespace Chassis
variable (z : Chassis)

abbrev sigX := z.motor.sigX
abbrev Q := z.motor.Q
abbrev w := z.motor.w
abbrev track := z.motor.track
abbrev unit := z.motor.unit

theorem track_one : z.track 1 = Knobs.id z.w := z.motor.track_one
theorem track_mul {A A'} : z.OK A → z.OK A' →
    z.track (A*A') = (z.track A).comp (z.track A') := z.motor.track_mul
theorem track_add {A A'} : z.OK A → z.OK A' →
    z.track (A+A') = z.track A + z.track A' := z.motor.track_add

theorem legal_track : Legal z.track := z.motor.legal_track

abbrev C : HX z.G z.sigX := z.Q.C

abbrev H : HX z.G z.sigX := z.Q.H

abbrev height {A} (U : z.C.Zone A) : z.G.R := z.Q.ht U

abbrev red₂ (p : HPrime) {A} (U : z.C.Zone A) : z.H.Zone A :=
  z.Q.red p U

theorem legal_height : Legal (@height z) := QGauge.legal_ht z.Q

theorem legal_red₂ : Legal (@red₂ z) := z.Q.legal_red

end Chassis
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Lanes
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX NumberField Classical
open scoped NumberField

namespace Track

variable {K L J : Type} [Field K]

def coeff (x : K) : 𝓞 K :=
  if h : IsIntegral ℤ x then ⟨x,h⟩ else 0

theorem coe_coeff {x : K} (h : IsIntegral ℤ x) : (coeff x : K) = x := by
  simp [coeff, h]
  rfl

def verts (A : Matrix J L K) := A.map coeff

variable [Fintype L]

def act (A : Matrix J L K) : (L → 𝓞 K) →+ (J → 𝓞 K) where
  toFun := (verts A).mulVec
  map_zero' := by simp
  map_add' := Matrix.mulVec_add _

theorem coe_act {A : Matrix J L K} (h : Integral A) (x : L → 𝓞 K) :
    (fun j => (act A x j : K)) = A.mulVec (fun i => x i) := by
  funext j
  simp [act, verts, Matrix.mulVec, dotProduct, coe_coeff (h _ _)]

end Track

namespace Kit
variable {K : Type} [Field K] [NumberField K]

def coord (k : Kit K) (L : Type) : (L → 𝓞 K) ≃+ (L × Arch K → ℤ) where
  toFun x i := k.b.equivFun (x i.1) i.2
  invFun y i := k.b.equivFun.symm (fun j => y (i,j))
  left_inv x := funext fun i => k.b.equivFun.symm_apply_apply (x i)
  right_inv y := funext fun i => congrFun (k.b.equivFun.apply_symm_apply (fun j => y (i.1,j))) i.2
  map_add' _ _ := by ext; simp

end Kit

abbrev Params.coords (z : Params) := (ProdObj z.L z.k.arch)

end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Sheets
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

structure Liner (plain : Bool) (z : Chassis) where

  v : (fixed Real) → z.C.Zone z.w
  legal_v : Legal v

  den : z.C.Zone z.w := ⊥
  le (x) : den ≤ v x := by exact bot_le

structure Sheets (plain : Bool) extends Chassis where
  liner : Liner plain toChassis

namespace Sheets
variable {plain : Bool} (z : Sheets plain)

abbrev v := z.liner.v
abbrev den : z.C.Zone z.w := Bool.rec (motive := fun _ => z.C.Zone z.w) z.liner.den ⊥ plain
abbrev den₂ (p : HPrime) : z.H.Zone z.w :=
  Bool.rec (motive := fun _ => z.H.Zone z.w) (z.red₂ p z.liner.den) ⊥ plain

theorem den_le (x) : z.den ≤ z.v x := by
  cases plain
  · exact z.liner.le x
  · exact bot_le

theorem red_den (p : HPrime) : z.red₂ p z.den = z.den₂ p := by
  cases plain
  · rfl
  · exact z.Q.red_bot p

theorem den₂_le (p : HPrime) (x) : z.den₂ p ≤ z.red₂ p (z.v x) := by
  rw [← red_den]
  exact z.Q.red_mono p (z.den_le x)

abbrev V (x : (fixed Real)) : z.C.Obj := ⟨z.w, z.v x, z.den, z.den_le x⟩

abbrev X (s : Slot) := z.V s.mu

abbrev V₂ (x : (fixed Real)) (p : HPrime) : z.H.Obj :=
  ⟨z.w, z.red₂ p (z.v x), z.den₂ p, z.den₂_le p x⟩

abbrev film (x : (fixed Real)) (p : HPrime) := (z.V₂ x p).rollIm (z.B/2)

def Vy (x : (fixed Real)) (p : HPrime) :=
  ((z.film x p).obj.rollIm z.B).quo

def slice (x : (fixed Real)) (p : HPrime) : Hom (z.film x p).obj (z.Vy x p) :=
  ((z.film x p).obj.rollIm z.B).proj

theorem legal_v : Legal z.v := z.liner.legal_v
theorem legal_den₂ : Legal z.den₂ := by
  cases plain
  · change Legal (fun p => z.red₂ p z.liner.den); exact (fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J) a) (legal_auto z.w J)) (legal_auto z.liner.den J))
  · change Legal (fun _ : HPrime => (⊥ : z.H.Zone z.w)); exact (fun I => plot_fun fun J r x a => legal_auto ⊥ J)

theorem legal_V : Legal (z.V) := by unfold V; exact (fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (legal_auto z.w J)) (Plot.app (legal_v z J) a)) (legal_auto z.den J)) (plot_proof fun i => den_le z (x i)))
theorem legal_X : Legal (z.X) :=
  legal_fun fun J x a => (legal_V z).map
    (Lift.plot_map₂ (fun x y : ℝ => x * y) (Lift.plot_map Stamp.t a)
      (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand a)))

theorem legal_V₂ : Legal (z.V₂) := by unfold V₂; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (legal_auto z.w J_1)) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J_1) a_1) (legal_auto z.w J_1)) (Plot.app (legal_v z J_1) (Plot.reindex a r)))) (Plot.app (legal_den₂ z J_1) a_1)) (plot_proof fun i => den₂_le z (x_1 i) (x (ieval r i))))
theorem legal_film : Legal (z.film) := by unfold film; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (legal_auto (z.B / 2) J_1))
theorem legal_Vy : Legal (z.Vy) := by unfold Vy; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Obj.Sub.legal_quo J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (legal_auto z.B J_1)))
theorem legal_slice : Legal (z.slice) := by unfold slice; exact (fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Obj.Sub.legal_proj J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.reindex a r)) a_1)) (Plot.app (Plot.app (legal_film z J_1) (Plot.reindex a r)) a_1))) (legal_auto z.B J_1)))

end Sheets
end OAI.NumberTheory.RankCircuits.Square
end
end
