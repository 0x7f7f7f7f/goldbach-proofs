import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V019B

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Rectangle.Gauges

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open Classical

set_option synthInstance.maxSize 2048 in
def UniversalOrder {L J : Type} [Finite L] (A B : Matrix L L ℤ) (label : L → J)
    (k : L → ℤ) (h : ℕ) : Prop :=
  letI := Fintype.ofFinite L
  ∀ (R : Type) [CommRing R] (I : Ideal R) (ξ : J → Rˣ), (∀ j, (ξ j - 1 : R) ∈ I) →
    ∀ i j, (A.map (Int.castRingHom R) *
      Matrix.diagonal (fun l => ((ξ (label l) ^ k l : Rˣ) : R)) *
      B.map (Int.castRingHom R)) i j ∈ I ^ h

set_option synthInstance.maxSize 2048 in
def TensorUnit {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (f : Gal(K/ℚ) → K) : Prop :=
  TensorLift p f ∧ ∀ σ (v : FinEmb K p), ‖v (f σ)‖ = 1

namespace NF

set_option synthInstance.maxSize 2048 in
def TensorUnit (k : NF) (p : HPrime) (f : Arr k.Gal k.K) := Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (Gal(((ρ.1).2).K/ℚ) → ((ρ.1).2).K)) (fun ρ => Square.TensorUnit
  ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Gal(((ρ.1).2).K/ℚ) → ((ρ.1).2).K) (Arr (Gal k) (K k)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p) f)

end NF

namespace Params
variable (z : Params)

set_option synthInstance.maxSize 2048 in
def intSquare : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (ρ.2) (ρ.2) ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (z.toSettings.12))

set_option synthInstance.maxSize 2048 in
def fromInt (A : z.intSquare) : z.mat :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ((ρ.1).2) ((ρ.1).2) ℤ) (fun ρ => Matrix (((ρ.1).1).2) (((ρ.1).1).2)
    ((ρ.1).2).K) (fun ρ => Matrix.map (ρ.2) (DFunLike.coe (Int.castRingHom ((ρ.1).2).K))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ((ρ.1).2)
    ((ρ.1).2) ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (z.toSettings.12)) (z.toAmbient.1)) A) (mat z) (by
      (
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run i)) (q2 (q4.run i)) ℤ)
         (q6 : Rep q4.stage A q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) q12 (Rep.reidx q3 q4) :); have q17 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q4.stage z.k q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
         StationField) (fixed StationField) _ z.k _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) _ A _ q5 q10 q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ q7 q13 q8 :); have q15 := (NF.rep_mat q8 (Rep.reidx q3 q4) (Rep.reidx q3 q4) :); have q16 := (@Transfer.Prog.fits q4.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.map ρ.2 (DFunLike.coe (Int.castRingHom ρ.1.2.K))) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty z.L) z.k) A) (mat z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q7 i⟩, q5 i⟩) q11 q15 :); (Transfer.doneBase q4.stage _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage (Type 1) StationField) q17 :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
         (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
       exact Transfer.doneClose _ _ q23))


set_option synthInstance.maxSize 2048 in
theorem ok_fromInt (A : z.intSquare) : z.OK (z.fromInt A) := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 ℤ), Integral (Matrix.map A (DFunLike.coe (Int.castRingHom capture.K))) from (by

      have q34 := fun (q12 : ShelfModel.Stage) => have q32 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 z.L q13) => have q30 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Matrix (q13 (q15.run i)) (q13 (q15.run i)) ℤ)
        (q17 : Rep q15.stage A q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) q23 (Rep.reidx q14 q15) :); have q28 := (fun (q18 : ShelfModel.Sample → StationField) (q19 : Rep q15.stage z.k q18) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ q18 q20 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) _ A _ q16 q21 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ q18 q24 q19 :); have q26 := (NF.rep_mat q19 (Rep.reidx q14 q15) (Rep.reidx q14 q15) :); have q27 := (@Transfer.Prog.fits q15.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.map ρ.2 (DFunLike.coe (Int.castRingHom ρ.1.2.K))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty z.L) z.k) A) (mat z) (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run i)⟩, q18 i⟩, q16 i⟩) q22 q26 :); (Transfer.doneBase q15.stage _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage (Type 1) StationField) q28 :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ _ _ q13
        (@Transfer.Prog.models_empty q12) q14)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q32 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q43 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) => have q41 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Matrix (q4 (q6.run i)) (q4 (q6.run i)) ℤ) (q8 : Rep q6.stage A q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q6.run i)) q10 (Rep.reidx q5 q6) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _
        (@Transfer.Prog.models_push _ _ _ _ _ A _ q7 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6)) (Rep.reidx q3 q6)) q8) :);
        have q36 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k z.L z.L) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) (fromInt z A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run i)⟩, q4 (q6.run i)⟩, q4 (q6.run i)⟩) (fun i => Matrix.map (q7 i) (DFunLike.coe (Int.castRingHom (q2
        (q6.run i)).K))) q11 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 (q6.run q38)) (q4 (q6.run q38)) (q7 q38) :);
        (Transfer.doneBase q6.stage _ (Transfer.finish (OK z (fromInt z A)) _ q37 q39) :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
        (@Transfer.Prog.models_empty q1) q5)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q45 :)
      exact Transfer.doneClose _ _ q47); clear A; intro capture capture A); exact fun _ _ => isIntegral_intCast _

variable {J : NSA.Obj.{0}}

set_option synthInstance.maxSize 2048 in
def HasOrder (A B : z.intSquare) (label : Arr z.L J)
    (k : Arr z.L (fixed ℤ)) (h : (fixed Nat)) :=
  @Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix
    ((((ρ.1).1).1).2)
    ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) × (((((((ρ.1).1).1).1).1).2) → ℤ)) × ℕ)
    (fun (ρ : (_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix
    ((((ρ.1).1).1).2)
    ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) × (((((((ρ.1).1).1).1).1).2) → ℤ)) × ℕ) =>
    @UniversalOrder ((((((((ρ.1).1).1).1).1).1).1).2) (((((((ρ.1).1).1).1).1).1).2) (((fun hpb0 => (by
      (
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
         Finite ρ.1.2) hpb0.fst.fst.fst.fst.fst))) : ∀ (ρ : (_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) × (((((((ρ.1).1).1).1).1).2) → ℤ)) × ℕ), Finite ((((((((ρ.1).1).1).1).1).1).1).2)) ρ) (((((ρ.1).1).1).1).2) ((((ρ.1).1).1).2) (((ρ.1).1).2) ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) × (((((((ρ.1).1).1).1).1).2) → ℤ)) (fun (ρ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) × (((((((ρ.1).1).1).1).1).2) → ℤ)) => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) (fun (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) × ((((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2))) => ((((((ρ.1).1).1).1).1).2) → ℤ) (Arr z.L (fixed ℤ)) (Transfer.Prog.push ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) × Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) => (((((ρ.1).1).1).1).2) → ((((ρ.1).1).1).2)) (Arr z.L J) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) × Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) => Matrix ((((ρ.1).1).1).2) ((((ρ.1).1).1).2) ℤ) (intSquare z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite ((ρ.1).2) }) => Matrix (((ρ.1).1).2) (((ρ.1).1).2) ℤ) (intSquare z) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Finite ((ρ.1).2)) (HFinite z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (z.toSettings.12)) J) (by
      (
       exact Settings.finite z.toSettings))) A) B) label) k) h)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
def spin (f : Arr J (Arr z.k.Gal z.k.K))
    (label : Arr z.L J) (k : Arr z.L (fixed ℤ)) : z.branch :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((ρ.2) → Gal((((ρ.1).1).2).K/ℚ) → (((ρ.1).1).2).K)) × ((((ρ.1).1).2) → ((ρ.1).2))) × (((((ρ.1).1).1).2) → ℤ))
    (fun ρ => Gal(((((((ρ.1).1).1).1).1).2).K/ℚ) → Matrix (((((ρ.1).1).1).1).2) (((((ρ.1).1).1).1).2)
    ((((((ρ.1).1).1).1).1).2).K) (fun ρ σ => Matrix.diagonal fun l => (((ρ.1).1).2) (((ρ.1).2) l) σ ^ (ρ.2) l) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((ρ.2) → Gal((((ρ.1).1).2).K/ℚ) → (((ρ.1).1).2).K)) × ((((ρ.1).1).2) → ((ρ.1).2)))
    (fun ρ => ((((ρ.1).1).1).2) → ℤ) (Arr z.L (fixed ℤ)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((ρ.2) → Gal((((ρ.1).1).2).K/ℚ) → (((ρ.1).1).2).K)) (fun ρ =>
    (((ρ.1).1).2) → ((ρ.1).2)) (Arr z.L J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
    (ρ.2) → Gal((((ρ.1).1).2).K/ℚ) → (((ρ.1).1).2).K) (Arr J (Arr (NF.Gal z.k) (NF.K z.k))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty
    (z.toAmbient.1)) (z.toSettings.12)) J) f) label) k) (branch z) (by
      (
       let q13 := Arr (NF.Gal z.k) (NF.K z.k)
       let q19 := Arr J q13
       let q22 := z.L
       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q55 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i =>
         Gal((q4 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.K z.k) _
         (fun i => (q4 i).K) q9 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i =>
         Gal((q4 i).K/ℚ) → (q4 i).K) q6 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q54 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → q2 (q16.run i) → Gal((q4 (q16.run i)).K/ℚ) → (q4
         (q16.run i)).K) (q18 : Rep q16.stage f q17) => have q52 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q16.stage q22 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20
         (@Transfer.Prog.models_empty q16.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q16.run i)) q23 (Rep.reidx q3 q16) :); have q25 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q51 := (fun (q26 : Reidx q16.stage) (q27 : (i : ShelfModel.Sample) → q20 (q26.run i) → q2 (q16.run (q26.run i))) (q28 : Rep q26.stage label q27) => have q29 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q21 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q26.stage Type ℤ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q49 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q20
         (q26.run (q32.run i)) → ℤ) (q34 : Rep q32.stage k q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run (q26.run (q32.run i))))
         (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q26.run (q32.run i))) q35
         (Rep.reidx (Rep.reidx q21 q26) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q16.run (q26.run (q32.run i)))) q36 (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q16) q26) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q19 _ f _ (fun i => q17 (q26.run (q32.run i))) q37 (@Rep.reidx _ q19 _ f _
         (@Rep.reidx _ q19 _ f q17 q18 q26) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q22 J) _ label _ (fun i => q27 (q32.run i)) q38 (@Rep.reidx _ _ _ label q27 q28 q32) :);
         have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) (Arr q22 (fixed ℤ)) _ k _ q33 q39 q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run
         (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q21 q26) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q32.run i))) q41
         (Rep.reidx (Rep.reidx q21 q26) q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run (q26.run (q32.run i)))) q42 (Rep.reidx (Rep.reidx
         (Rep.reidx q5 q16) q26) q32) :); have q44 := (NF.rep_mat (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q32) (Rep.reidx (Rep.reidx q21 q26) q32) (Rep.reidx (Rep.reidx q21 q26) q32) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _
         (fun i => Gal((q4 (q16.run (q26.run (q32.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage)
         (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q32))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q20 (q26.run (q32.run i))) (q20 (q26.run (q32.run i))) (q4
         (q16.run (q26.run (q32.run i)))).K) q45 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q32.stage
         ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ℤ)) (fun ρ =>
         Gal(ρ.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.1.1.2.K) ((fun ρ σ => Matrix.diagonal fun l => ρ.1.1.2
         (ρ.1.2 l) σ ^ ρ.2 l : ((ρ : (ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ℤ)) → Gal(ρ.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.1.1.2.K)) :)
         (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℤ) (Arr q22 (fixed ℤ)) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q22 J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
         ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
         (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) q22) J) f) label) k) (branch z) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q16.run (q26.run (q32.run i)))⟩, q20
         (q26.run (q32.run i))⟩, q2 (q16.run (q26.run (q32.run i)))⟩, q17 (q26.run (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q40 q47 :); (Transfer.doneBase q32.stage _ q48 :) :); (Transfer.discharge _ _ (Arr q22 (fixed ℤ)) _ _ q31 q49 :) :);
         (Transfer.discharge _ _ (Arr q22 J) _ _ q25 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q52 :) :); (Transfer.discharge _ _ q19 _ _ q15 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) StationField) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
       exact Transfer.doneClose _ _ q59))

end Params

open HX

set_option synthInstance.maxSize 2048 in
structure Gauges (z : Plates true) : Prop where
  correct {s : Slot} {p : HPrime} {J : NSA.Obj.{0}}
      (f : Arr J (Arr z.k.Gal z.k.K))
      (label : Arr z.L J) (k : Arr z.L (fixed ℤ)) :
    z.Live s → z.Has p → (∀ j, z.k.TensorUnit p (f j)) →
    ∃ U : (z.Y s p .sep).Aut,
      U.hom.image (z.changeY s p .canon .sep).range =
        (z.changeY s p .canon .sep).range ∧
      ∀ {A B h}, z.HasOrder A B label k h → ∀ i,
      ((z.verY s p .sep .sep (z.fromInt A)).comp
        (U.hom.comp
        ((z.brY s p .sep .sep (z.spin f label k)).comp
        (z.verY s p .sep .sep (z.fromInt B))))).image
          (z.tailY s p .sep i) ≤ z.tailY s p .sep (i+h)

  sep_surj {s t p} :
    z.Live s → z.Has p → t ≤ s → (z.resY s t p .sep).Surjective

end OAI.NumberTheory.RankCircuits.Square

end
end

-- OAI.NumberTheory.EllipticRank.Desk.History

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq HX

open OAI.NumberTheory.EllipticRank

set_option synthInstance.maxSize 2048 in
def History (y : Trial true) :=
  ∃ (z : Plates true) (_ : Rooted z) (r : Rolling z) (b : Span z)
    (s : Low.Scope (r.trial b).toParams)
    (parts : Low.KitParts s.drop)
    (_ : Low.Render (r.trial b).toPlates s parts),
    ∃ pages : Pages parts.out,
      y = ⟨parts.out,pages⟩ ∧
      Gauges z ∧ r.SoundScan ∧
      s.L.Mod (hlog (hcard z.L)) ∧ Testable z.L

end OAI.NumberTheory.RankCircuits.Square

end
end

-- OAI.NumberTheory.RankCircuits.Igneous.Numbers
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

private theorem arch_rep_exp {j : Stage} {x : Hy ℝ} {a : Sample → ℝ} (h : Rep j x a) :
    Rep j (hexp x) (fun i => Real.exp (a i)) := by
  unfold hexp
  exact Lift.rep_map _ h

private theorem arch_rep_log {j : Stage} {x : Hy ℝ} {a : Sample → ℝ} (h : Rep j x a) :
    Rep j (hlog x) (fun i => Real.log (a i)) := by
  unfold hlog
  exact Lift.rep_map _ h

private theorem arch_exp_pos_h (x : Hy ℝ) : 0 < hexp x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  exact (plt (pz j) (arch_rep_exp h)).mpr (Eventually.of_forall fun _ => Real.exp_pos _)

private theorem arch_log_exp_h (x : Hy ℝ) : hlog (hexp x) = x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  exact ((arch_rep_log (arch_rep_exp h)).eq_iff h).mpr (Eventually.of_forall fun _ => Real.log_exp _)

private theorem arch_exp_log_h {x : Hy ℝ} (p : 0 < x) : hexp (hlog x) = x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  exact ((arch_rep_exp (arch_rep_log h)).eq_iff h).mpr (((plt (pz j) h).mp p).mono fun _ e => Real.exp_log e)

variable {x y z a b g : Hy ℝ}

private theorem arch_bounded_le (h : 0 ≤ x) (e : x ≤ y) : Grow g x y :=
  Grow.of_abs_le (by rw [abs_of_nonneg h,abs_of_nonneg (h.trans e)]; exact e)

private theorem arch_gap_upper (h : Much g x y) (p : 0 ≤ y) (e : y ≤ z) : Much g x z :=
  h.trans_grow (arch_bounded_le p e)

private theorem arch_gap_change (h : Much g x y) (e : Grow g a 1) : Much a x y :=
  fun c => h (c.change e)

private theorem arch_gap_small (h : Much g 1 y) (e : Grow g x 1) : Much 2 x y :=
  fun c => h (c.weaken.trans e)

private theorem arch_gap_two (h : Much g 1 y) (p : 0 < y) : 2 < y := by
  have u : Grow g 2 1 := Grow.weaken (grow_std 2)
  have w := (arch_gap_small h u).abs_lt
  rwa [abs_of_pos zero_lt_two,abs_of_pos p] at w

private theorem arch_gap_one (h : Much g 1 y) (p : 0 < y) : 1 ≤ y :=
  one_le_two.trans (arch_gap_two h p).le

private theorem arch_gap_big (h : Much g 1 y) : Much 2 1 y := fun e => h e.weaken

private theorem arch_gap_base (h : Much x 1 y) (p : 0 < y) : x < y := by
  have e := (arch_gap_small h (Grow.base_of_le (x := x) le_rfl)).abs_lt
  rw [abs_of_pos p] at e
  exact (le_abs_self _).trans_lt e

private theorem arch_gap_prod (b : Much 2 1 x) (p : 0 < y) (e : y*x ≤ z) (hx : 0 < x) : Much 2 y z := by
  have h : Much 2 y (y*x) := by
    rintro ⟨n,hn⟩
    apply b
    refine ⟨n,?_⟩
    rw [abs_mul,abs_of_pos p,mul_comm y] at hn
    rw [abs_one,mul_one]
    exact le_of_mul_le_mul_right hn p
  exact arch_gap_upper h (mul_pos p hx).le e

private theorem arch_xpow_mod (x : Hy ℝ) (i : ℕ) : Grow x (x^i) 1 := by
  simpa only [one_pow] using (Grow.base_of_le (x := x) le_rfl).pow i

private theorem arch_tiny_inverse (p : 0 < y) (h : Much g 1 y) : Much g y⁻¹ 1 := by
  rintro ⟨n,e⟩
  apply h
  refine ⟨n,?_⟩
  rw [abs_of_pos p,abs_one,mul_one]
  rw [abs_one,abs_inv,abs_of_pos p,← div_eq_mul_inv,le_div_iff₀ p,one_mul] at e
  exact e


end OAI.NumberTheory.RankCircuits.Igneous
end
end


section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

def powerN (i e : ℕ) : (fixed Nat) := QN i ^ e

theorem powerN_cast (i e : ℕ) :
    (powerN i e : (fixed Real)) = Q i ^ e :=
  hnatCast_pow (QN i) e

theorem powerN_pos (i e : ℕ) : 0 < powerN i e := by
  unfold powerN
  exact pow_pos (QN_pos i) _

abbrev U : (fixed Real) := Q 0

abbrev UN : (fixed Nat) := QN 0

theorem UN_cast : (UN : (fixed Real)) = U := QN_cast _

abbrev W : (fixed Real) := U ^ 1024

abbrev WN : (fixed Nat) := powerN 0 1024

theorem WN_cast : (WN : (fixed Real)) = W := powerN_cast ..

abbrev T : (fixed Real) := U ^ 922

abbrev TN : (fixed Nat) := powerN 0 922

theorem TN_cast : (TN : (fixed Real)) = T := powerN_cast ..

abbrev J : (fixed Real) := Q 200

abbrev JN : (fixed Nat) := QN 200

theorem JN_cast : (JN : (fixed Real)) = J := QN_cast ..

abbrev copies : (fixed Real) := Q 450

abbrev copiesN : (fixed Nat) := QN 450

theorem copiesN_cast : (copiesN : (fixed Real)) = copies := QN_cast ..

abbrev m : (fixed Real) := Q 500 ^ 1000

abbrev mN : (fixed Nat) := powerN 500 1000

theorem mN_cast : (mN : (fixed Real)) = m := powerN_cast ..

abbrev breadth : (fixed Real) := Q 500 ^ 5

abbrev breadthN : (fixed Nat) := powerN 500 5

theorem breadthN_cast : (breadthN : (fixed Real)) = breadth := powerN_cast ..

abbrev noiseCut : (fixed Real) := Q 0 ^ 10

abbrev noiseCutN : (fixed Nat) := powerN 0 10

theorem noiseCutN_cast : (noiseCutN : (fixed Real)) = noiseCut := powerN_cast ..

abbrev seedCap : (fixed Real) := Q 1000

abbrev seedCapN : (fixed Nat) := QN 1000

theorem seedCapN_cast : (seedCapN : (fixed Real)) = seedCap := QN_cast ..

abbrev pencilWidth : (fixed Real) := Q 1000000000

abbrev pencilWidthN : (fixed Nat) := QN 1000000000

theorem pencilWidthN_cast : (pencilWidthN : (fixed Real)) = pencilWidth := QN_cast ..

abbrev frameCap : (fixed Real) := Q 700

abbrev clockCap : (fixed Real) := W ^ 4

abbrev anchorFreq : (fixed Real) := Q 2000000

abbrev gS : Scale := QS 1000000

theorem bigExp {x : (fixed Real)} (p : 0 < x) (h : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (x)) :
    0 < hexp x ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (x) (1) (hexp x) :=
  ⟨arch_exp_pos_h _, hexp_fast _ p h⟩

theorem expGap {x y : (fixed Real)} (h : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x) (y)) (p : 0 < y) (b : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (y)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (hexp x) (1) (hexp y) := by
  by_cases e : 2 ≤ hexp x
  · exact hexp_gap x y e p h
  · have : 0 < hexp x := arch_exp_pos_h _
    have u := (bigExp p b).2
    apply arch_gap_change u
    exact Grow.weaken ((arch_bounded_le this.le (le_of_not_ge e)).trans (grow_std 2))

theorem log_gap_lt {x y : (fixed Real)} (hx : 0 < x) (hy : 0 < y)
    (h : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (hlog x) (hlog y)) (p : 0 < hlog y) (b : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (hlog y)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (x) (1) (y) := by
  have a := expGap h p b
  rwa [arch_exp_log_h hx,
    arch_exp_log_h hy] at a

def expU (i : ℕ) : (fixed Real) := hexp (U ^ (i+1))

def expJ (i : ℕ) : (fixed Real) := hexp (J ^ (i+1))

private theorem rising (x : (fixed Real)) (p : 0 < x) (b : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (x)) (i : ℕ) :
    x ≤ x^(i+1) :=
  le_self_pow₀ (arch_gap_one b p) (Nat.succ_ne_zero i)

private theorem rise_gap (x : (fixed Real)) (p : 0 < x) (b : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (x))
    (i j : ℕ) (h : i < j) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (hexp (x^(i+1))) (1) (hexp (x^(j+1))) := by
  have a : x^(i+1) * x ≤ x^(j+1) :=
    pow_succ x _ ▸ pow_le_pow_right₀ (arch_gap_one b p) (by omega)
  exact expGap (arch_gap_prod b (pow_pos p _) a p) (pow_pos p _) (arch_gap_upper b p.le (rising x p b j))

theorem expU_gap (i j : ℕ) (h : i < j) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expU i) (1) (expU j) :=
  rise_gap U (Q_pos 0) (Q_large 0).2 i j h

theorem expJ_gap (i j : ℕ) (h : i < j) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expJ i) (1) (expJ j) :=
  rise_gap J (Q_pos 200) (Q_large 200).2 i j h

theorem log_expU (i : ℕ) : hlog (expU i) = U ^ (i+1) :=
  arch_log_exp_h _

theorem log_expJ (i : ℕ) : hlog (expJ i) = J ^ (i+1) :=
  arch_log_exp_h _

theorem Q_expU_gap (i j : ℕ) :
    0 < expU j ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Q i) (1) (expU j) :=
  by
    refine ⟨arch_exp_pos_h _,?_⟩
    unfold expU
    rw [← arch_exp_log_h (Q_pos i)]
    have b := (Q_large 0).2
    have u := rising U (Q_pos 0) b j
    exact expGap (arch_gap_upper (arch_gap_small (logQ_large i).2.2 (Grow.base_of_le le_rfl)) (Q_pos 0).le u)
      (pow_pos (Q_pos 0) _) (arch_gap_upper b (Q_pos 0).le u)

theorem expU_expJ_gap (i j : ℕ) :
    0 < expJ j ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expU i) (1) (expJ j) :=
  by
    have h := Q_gap (by decide : 0 < 200)
    have v := rising J (Q_pos 200) (Q_large 200).2 j
    exact ⟨arch_exp_pos_h _,expGap (arch_gap_upper (arch_gap_small h (arch_xpow_mod U (i+1))) (Q_pos 200).le v)
      (pow_pos (Q_pos 200) _) (arch_gap_upper (Q_large 200).2 (Q_pos 200).le v)⟩

theorem expU_large (j : ℕ) :
    0 < expU j ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Q 1000000000000) (1) (expU j) :=
  Q_expU_gap ..

theorem expJ_large (j : ℕ) :
    0 < expJ j ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expU 1000000) (1) (expJ j) :=
  expU_expJ_gap ..

abbrev shearBase : (fixed Real) := expU 5119

abbrev columnBase : (fixed Real) := expU 6143

abbrev S : (fixed Real) := expJ 3

theorem log_shearBase : hlog shearBase = U ^ 5120 := log_expU _

theorem log_columnBase : hlog columnBase = U ^ 6144 := log_expU _

theorem log_S : hlog S = J ^ 4 := log_expJ _

example : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (columnBase) (1) (S) := (expU_expJ_gap 6143 3).2

example : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (W) (1) (m) :=
  arch_gap_change (arch_gap_upper (Q_gap (by decide : 0 < 500)) (Q_pos 500).le
    (rising (Q 500) (Q_pos _) (Q_large _).2 999)) (arch_xpow_mod U 1024)

example : (0 : (fixed Real)) < WN := by rw [WN_cast]; exact pow_pos (Q_pos 0) _

example : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (gS.v) (1) (pencilWidth) :=
  arch_gap_change (Q_gap (by decide : 1000000 < 1000000000)) (QS_cmp 1000000).1

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

theorem horizon_beyond :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expJ 1000000) (1) (horizonH) :=
  by
    have k := toLogHorizonCore (i:=201) (by decide)
    have c := arch_gap_change k ((arch_bounded_le (Q_pos 200).le (Q_strictMono (by decide : 200 < 201)).le).trans
      (Grow.base_of_le le_rfl))
    exact arch_gap_upper (expGap (arch_gap_small c (arch_xpow_mod J (1000000+1))) logHorizonCore_pos (arch_gap_big k))
      (arch_exp_pos_h _).le horizonH_bounds.1

example : BelowHorizon (expU 1024) :=
  arch_gap_change horizon_beyond ((arch_bounded_le (Q_expU_gap 0 1024).1.le
    (arch_gap_base (expU_expJ_gap 1024 1000000).2 (expJ_large 1000000).1).le).trans (Grow.base_of_le le_rfl))

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.Igneous.Giant

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

abbrev topS := QS 1260000

theorem spire_cloud (i : ℕ) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expJ 1000000) (1) (Cloud i) :=
  by
    have a := Q_Slack_gap i
    have b : Grow (Q 509999999) J 1 :=
      (arch_bounded_le (Q_pos 200).le (Q_strictMono (by decide : 200 < 509999999)).le).trans (Grow.base_of_le le_rfl)
    exact expGap (arch_gap_small a ((arch_xpow_mod J (1000000+1)).change b)) (Slack_positive i) (arch_gap_big a)

example : topS.Tiny (1 / expJ 1000) := by
  rw [one_div]
  have h := Q_expU_gap 1260000 0
  have e : Grow (expU 0) (Q 1260000) 1 :=
    (arch_bounded_le (Q_pos _).le (arch_gap_base h.2 h.1).le).trans (Grow.base_of_le le_rfl)
  exact arch_tiny_inverse (expJ_large 1000).1 (arch_gap_change (expU_expJ_gap 0 1000).2 ((QS_cmp _).1.change e))

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.Archive.Frequency

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open Igneous NSA Growth ScaleSeq Square

abbrev wickRatio : (fixed Real) := (Q 10000000)⁻¹

def stampBlank (a l t : ℝ) : Stamp :=
  if h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t then
    ⟨⟨a,Real.exp l * a,h.1, by
      simpa using mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr h.2.1) h.1⟩,
      t, h.2.2.2, show Real.exp l * a ≤ _ from by
      refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h.2.2.1).trans ?_) h.1.le
      rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]⟩
  else default

open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

def stampSlot (a l t : Hy ℝ) : Slot :=
  read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun _ => Stamp)
    (fun ρ => stampBlank ρ.1.1.2 ρ.1.2 ρ.2)
    (push _ (fun _ => ℝ) (fixed ℝ) (push _ (fun _ => ℝ) (fixed ℝ)
      (push _ (fun _ => ℝ) (fixed ℝ) empty a) l) t) (fixed Stamp) (by
      obtain ⟨j,A,L,ha,hl⟩ := pair_rep_hy a l
      obtain ⟨r,T,ht⟩ := (rep_std j ℝ).exists_rep t
      exact fits _ _ _ _ _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ t _ _ (models_push _
        (fun _ => ℝ) (fixed ℝ) _ l _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ a _ _ models_empty
        (ha.reidx r)) (hl.reidx r)) ht) (rep_std r.stage Stamp))

theorem stampSlot_eq {a l t : Hy ℝ} (h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t) :
    (stampSlot a l t).a = a ∧ (stampSlot a l t).ell = l ∧ (stampSlot a l t).t = t := by
  obtain ⟨j,A,L,ha,hl⟩ := pair_rep_hy a l
  obtain ⟨r,T,ht⟩ := (rep_std j ℝ).exists_rep t
  have f := ha.reidx r
  have g := hl.reidx r
  have b : Rep r.stage (stampSlot a l t) (fun i => stampBlank (A (r i)) (L (r i)) (T i)) :=
    rep_read _ (fun _ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ => Stamp)
      (fun ρ => stampBlank ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Stamp) _ _
      (models_push _ (fun _ => ℝ) (fixed ℝ) _ t _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ l _ _
        (models_push _ (fun _ => ℝ) (fixed ℝ) _ a _ _ models_empty f) g) ht)
  unfold Slot.a Slot.ell HB.a HB.ell Slot.I Slot.t
  have v := Lift.rep_map Stamp.toBand b
  apply (tr_and _ _ _ _ ((Lift.rep_map Band.a v).eq_iff f)
    (tr_and _ _ _ _ ((Lift.rep_map Band.ell v).eq_iff g) ((Lift.rep_map Stamp.t b).eq_iff ht))).mpr
  filter_upwards [(plt (pz _) f).mp h.1,(plt (pz _) g).mp h.2.1,
    (ple g (pd (po _) (rep_std r.stage (2:ℝ)))).mp h.2.2.1,(plt (pz _) ht).mp h.2.2.2] with i u w z e
  rw [stampBlank,dite_eq_left (And.intro u ⟨w,z,e⟩)]
  refine ⟨rfl,?_,rfl⟩
  change Real.log (Real.exp (L (r i)) * A (r i) / A (r i)) = L (r i)
  rw [mul_div_cancel_right₀ _ u.ne', Real.log_exp]

private theorem qinv_half (i : ℕ) : (Q i)⁻¹ ≤ 1/2 := by
  rw [one_div]
  exact (inv_le_inv₀ (Q_pos i) zero_lt_two).mpr (arch_gap_two (Q_large i).2 (Q_pos i)).le

private theorem wick_pos : 0 < wickRatio := inv_pos.mpr (Q_pos _)
private theorem wick_le : wickRatio ≤ 1 := (qinv_half _).trans (by norm_num)

private theorem wick_sqrt :
    0 < hsqrt wickRatio ∧ wickRatio ≤ hsqrt wickRatio ∧ hsqrt wickRatio ≤ 1 := by
  obtain ⟨p,e⟩ := trop_hsqrt wickRatio
  rw [max_eq_left wick_pos.le] at e
  have u : hsqrt wickRatio ≤ 1 := by nlinarith [wick_le]
  have k : wickRatio ≤ hsqrt wickRatio := by nlinarith
  exact ⟨wick_pos.trans_le k,k,u⟩

private theorem qmod {i j : ℕ} (h : i ≤ j) : (QS j).Mod (Q i) :=
  (arch_bounded_le (Q_pos i).le (Q_strictMono.monotone h)).trans (QS_cmp j).2

private theorem invmod {s : Scale} {x y : Hy ℝ} (p : 0 < y) (h : y ≤ x) (m : s.Mod y⁻¹) :
    s.Mod x⁻¹ := (arch_bounded_le (inv_pos.mpr (p.trans_le h)).le ((inv_le_inv₀ (p.trans_le h) p).mpr h)).trans m

def hiSlot := stampSlot anchorFreq (Q 3000000)⁻¹ (hsqrt wickRatio)

theorem hiSlot_eq :
    hiSlot.I.a = anchorFreq ∧ hiSlot.I.ell = (Q 3000000)⁻¹ ∧ hiSlot.t = hsqrt wickRatio :=
  stampSlot_eq ⟨Q_pos _,inv_pos.mpr (Q_pos _),qinv_half _,wick_sqrt.1⟩

theorem good_hi : hiSlot.Good (QS 10000000) := by
  unfold Slot.Good Slot.Mod Slot.a Slot.ell
  rw [hiSlot_eq.1,hiSlot_eq.2.1,hiSlot_eq.2.2,inv_inv]
  refine ⟨⟨qmod (by decide),?_,arch_bounded_le wick_sqrt.1.le wick_sqrt.2.2⟩,
    invmod wick_pos wick_sqrt.2.1 ?_,qmod (by decide)⟩
  · exact arch_bounded_le (inv_pos.mpr (Q_pos _)).le ((qinv_half _).trans (by norm_num))
  · rw [wickRatio,inv_inv]; exact qmod le_rfl

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.Archive.Palette

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open Igneous NSA Growth ScaleSeq Square

def lowWidth := hexp (hlog wickRatio / 10)

open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

theorem lowWidth_rule :
    0 < lowWidth ∧ lowWidth ^ 10 = wickRatio := by
  refine ⟨arch_exp_pos_h _,?_⟩
  have f (x : Hy ℝ) : hexp (x/10)^10 = hexp x := by
    obtain ⟨j,A,h⟩ := exists_rep_hy x
    apply ((pnp 10 (arch_rep_exp (pd h (rep_std j (10:ℝ))))).eq_iff (arch_rep_exp h)).mpr
    apply Eventually.of_forall
    intro i
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  exact (f _).trans (arch_exp_log_h wick_pos)

def LowFreq (a : Hy ℝ) := (Q 20000000)⁻¹ ≤ a ∧ a ≤ wickRatio ^ 8

def Low (s : Slot) :=
  LowFreq s.a ∧
  lowWidth / 2 ≤ s.ell ∧ s.ell ≤ 2 * lowWidth ∧
  wickRatio ^ 2 / 2 ≤ s.t ∧ s.t ≤ 2 * wickRatio ^ 2

private theorem width_half : lowWidth ≤ 1/2 := by
  have m : Grow 2 (1024:Hy ℝ) 1 := grow_std 1024
  have f := (arch_gap_small (Q_large 10000000).2 m).abs_lt
  rw [abs_of_pos (Q_pos _),abs_of_pos (by norm_num : (0:Hy ℝ)<1024)] at f
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num)
  rw [lowWidth_rule.2,show (1/2 : Hy ℝ)^10 = 1024⁻¹ by norm_num]
  exact (inv_le_inv₀ (Q_pos _) (by norm_num)).mpr f.le

private theorem wick_width : wickRatio ≤ lowWidth := by
  rw [← lowWidth_rule.2]
  exact pow_le_of_le_one lowWidth_rule.1.le (width_half.trans (by norm_num)) (by decide)

theorem Low.good {s : Slot} (h : Low s) : s.Good (QS 20000000) := by
  obtain ⟨⟨a,b⟩,e,_,u,v⟩ := h
  have w := pow_pos wick_pos 2
  have r : (QS 20000000).Mod 2 := Scale.mod_std _ 2
  have g : (QS 20000000).Mod wickRatio⁻¹ := by
    rw [wickRatio,inv_inv]
    exact qmod (by decide)
  refine ⟨⟨arch_bounded_le ((inv_pos.mpr (Q_pos _)).le.trans a) (b.trans (pow_le_one₀ wick_pos.le wick_le)),
    invmod (inv_pos.mpr (Q_pos _)) a ?_,(arch_bounded_le ((half_pos w).le.trans u) (v.trans ?_)).trans r⟩,
    invmod (half_pos w) u ?_,invmod (half_pos wick_pos) ((div_le_div_of_nonneg_right wick_width zero_le_two).trans e) ?_⟩
  · rw [inv_inv]; exact qmod le_rfl
  · exact mul_le_of_le_one_right zero_le_two (pow_le_one₀ wick_pos.le wick_le)
  · rw [inv_div,div_eq_mul_inv,← inv_pow]
    exact r.mul (g.pow _)
  · rw [inv_div,div_eq_mul_inv]; exact r.mul g

def lowSlot (a : Hy ℝ) := stampSlot a lowWidth (wickRatio ^ 2)

theorem lowSlot_eq {a : Hy ℝ} (ha : 0 < a) :
    (lowSlot a).a = a ∧ (lowSlot a).ell = lowWidth ∧ (lowSlot a).t = wickRatio ^ 2 :=
  stampSlot_eq ⟨ha,lowWidth_rule.1,width_half,pow_pos wick_pos _⟩

theorem lowSlot_low {a : Hy ℝ} (ha : LowFreq a) : Low (lowSlot a) := by
  rw [Low]
  rcases lowSlot_eq (a:=a) ((inv_pos.mpr (Q_pos _)).trans_le ha.1) with ⟨e,f,g⟩
  rw [e,f,g]
  have p := lowWidth_rule.1
  have q := pow_pos wick_pos 2
  exact ⟨ha,by linarith,by linarith,by linarith,by linarith⟩

def low0 := lowSlot (wickRatio ^ 8)

theorem low0_eq :
    low0.I.a = wickRatio ^ 8 ∧ low0.I.ell = lowWidth ∧ low0.t = wickRatio ^ 2 :=
  lowSlot_eq (pow_pos wick_pos _)

theorem low0_low : Low low0 := by
  apply lowSlot_low
  refine ⟨?_,le_rfl⟩
  have h := (arch_gap_small (Q_gap (by decide : 10000000 < 20000000)) (arch_xpow_mod _ 8)).abs_lt
  rw [abs_of_pos (pow_pos (Q_pos _) _),abs_of_pos (Q_pos _)] at h
  rw [wickRatio,inv_pow]
  exact (inv_le_inv₀ (Q_pos _) (pow_pos (Q_pos _) _)).mpr h.le

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.EC.Extend

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]

variable [Field K] [Countable K]

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Bichar
-- provider reuse, tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.EC.Monomial
-- provider reuse, tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.EC.Torus

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

open Function

namespace Z
open OAI.NumberTheory.RankCircuits.EC.Z

lemma ext {x y : Z} (hu : u x = u y) (hv : v x = v y) : x = y :=
  Prod.ext hu hv

end Z

namespace Pt
open OAI.NumberTheory.RankCircuits.EC.Pt

end Pt

variable {n m : ℕ}

namespace Grid
open OAI.NumberTheory.RankCircuits.EC.Grid

variable [NeZero n]

lemma pair_bijective : Bijective (pair (n := n)) := by
  constructor
  · intro x y h
    replace h := congrArg (fun z : Grid n ↦ Pt.coord z) h
    simp only [coord_pair, Prod.mk.injEq, (ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := pr_surjective x
    rw [mem_grid, ← map_nsmul, pr_eq_zero_iff] at hx
    obtain ⟨i, j, h⟩ := hx
    refine ⟨(i,j), Subtype.ext ?_⟩
    rw [pair_intCast]
    change _ = pr z
    apply congrArg pr
    rw [← smul_right_inj (NeZero.ne n), h]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    apply OAI_S2Pin.NumberTheory.RankCircuits.EC.Z.ext <;> simp <;> field_simp

end Grid

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Phase

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun z := Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by simp
    map_add' := by intros; apply OAI_S2Pin.NumberTheory.RankCircuits.EC.Z.ext <;> simp
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by
      simpa [hf] using map_zsmul f a (1 : ℝ)
    simp [g, hh]
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ ↦ (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ ↦ (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply OAI_S2Pin.NumberTheory.RankCircuits.EC.Z.ext <;> simp [← ha, ← hb] <;> ring

namespace Grid
open OAI.NumberTheory.RankCircuits.EC.Grid

variable {n : ℕ}

end Grid

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
-- provider reuse.

-- OAI.NumberTheory.Transcendence.Geo.Analytic.Montel

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter Set

open scoped Topology

variable {X E ι : Type*}

variable [NormedAddCommGroup X] [NormedSpace ℂ X]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}

theorem analyticAt_of_joint [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot]
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (g p.1) p.2)
    (h : ∀ᶠ y in 𝓝 x, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    AnalyticAt ℂ f x := by
  obtain ⟨t, ht, u, hu, hd⟩ := mem_prod_iff.mp hd
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp (inter_mem hu h)
  have htend : TendstoLocallyUniformlyOn g f l V :=
    tendstoLocallyUniformlyOn_of_joint hVo (fun _ hy ↦ (hV hy).2)
  refine analyticOnNhd_of_limit htend ?_ hVo _ hx
  filter_upwards [ht] with i hi using fun y hy ↦
    (@hd (i,y) ⟨hi, (hV hy).1⟩).differentiableWithinAt

variable [FiniteDimensional ℂ E] {l : Ultrafilter ι} {C : ℝ}

end OAI_S2Pin.NumberTheory.Transcendence.Analytic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
-- provider reuse.

-- OAI.NumberTheory.Transcendence.Shared.TatePeriod
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.Mist.Rule
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.Mist.Lift
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.Place.Height

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

variable {K : Type*} [Field K]

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

@[simp] theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl

@[simp] theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

variable [NumberField K]

def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end OAI.NumberTheory.RankCircuits

end
end

-- OAI.NumberTheory.RankCircuits.HGrid
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open NSA NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter

def HGrid (n : fixed ℕ) : Obj :=
  readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n)

theorem rep_hgrid {j : Stage} {n : fixed ℕ} {a : Sample → ℕ} (h : Rep j n a) :
    Rep j (HGrid n) (fun i => Grid (a i)) :=
  rep_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n)
    _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := j)) h)

variable (n : fixed ℕ)

instance : Zero (HGrid n) := ⟨
  Prog.read ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (fun ρ => 0)
    (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) (HGrid n) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := j)) h0) (rep_hgrid h0))⟩

private def gridPointOp (f : ∀ m, Grid m → Grid m → Grid m) (x y : (HGrid n)) : (HGrid n) :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Grid ρ.2))) × (Grid ρ.1.2)) (fun ρ => Grid ρ.1.1.2) (fun ρ => f ρ.1.1.2 (ρ.1.2) (ρ.2))
    (push ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Grid ρ.2)) (fun ρ => Grid ρ.1.2) (HGrid n) (push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) x) y) (HGrid n) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_hgrid h0).exists_rep x
    obtain ⟨r2, a2, h2⟩ := (rep_hgrid (h0.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Grid ρ.2)) (fun ρ => Grid ρ.1.2) (HGrid n) _ y _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) _ x _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r2.stage)) ((h0.reidx r1).reidx r2)) (h1.reidx r2)) h2) (rep_hgrid ((h0.reidx r1).reidx r2)))

instance : Add (HGrid n) := ⟨gridPointOp n (fun _ x y => x + y)⟩

instance : Sub (HGrid n) := ⟨gridPointOp n (fun _ x y => x - y)⟩

instance : Neg (HGrid n) := ⟨fun x =>
  Prog.read ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Grid ρ.2)) (fun ρ => Grid ρ.1.2) (fun ρ => -ρ.2)
    (push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) x) (HGrid n) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_hgrid h0).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) _ x _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r1.stage)) (h0.reidx r1)) h1) (rep_hgrid (h0.reidx r1)))⟩

instance : Nonempty (HGrid n) := ⟨0⟩

theorem HGrid.finite (h : n ≠ 0) : HFinite (HGrid n) := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy n
  refine ⟨(rep_finite (rep_hgrid ha)).mpr ?_⟩
  filter_upwards [(tr_not _ _ (tr_eq _ _ _ _ _ _ ha (pz j))).mp h] with i hi
  letI : NeZero (a i) := ⟨hi⟩
  infer_instance

instance [h : NeZero n] : HFinite (HGrid n) :=
  HGrid.finite n (NeZero.ne _)

def HGrid.val {n : fixed ℕ} (x : HGrid n) : Hy Pt :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (ℕ))) × (Grid ρ.2)) (fun _ => Pt) (fun ρ => (ρ.2 : Pt))
    (push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) x) (fixed Pt) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_hgrid h0).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Grid ρ.2) (HGrid n) _ x _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r1.stage)) (h0.reidx r1)) h1) (rep_std r1.stage (Pt)))

theorem HGrid.card (h : n ≠ 0) : hcard (HGrid n) = n ^ 2 := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy n
  apply ((rep_hcard (rep_hgrid ha)).eq_iff (pnp 2 ha)).mpr
  filter_upwards [(tr_not _ _ (tr_eq _ _ _ _ _ _ ha (pz j))).mp h] with i hi
  letI : NeZero (a i) := ⟨hi⟩
  exact Nat.card_eq_fintype_card.trans Grid.card

end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology PeriodPair

variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}

namespace ExtHol

end ExtHol

namespace Per

end Per

private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this

private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩

variable {a : ℂ}

namespace LatticeScale

end LatticeScale

variable {K : Type*} [Field K]

variable {p q r s : K}

variable [CharZero K]

variable [IsAlgClosed K]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper

section

noncomputable section

open UpperHalfPlane MatrixGroups PeriodPair Filter Topology

namespace OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {τ τ' : ℍ} {z t : ℂ}

variable (γ : SL(2, ℤ))

private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g

private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))

open ModularForm EisensteinSeries

lemma tate_sq : tatePeriod^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring

lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = tatePeriod^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show tatePeriod^4 = (tatePeriod^2)^2 from by ring, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.tate_sq]
  norm_num [riemannZeta_four, E₄]; ring

lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -(tatePeriod^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show tatePeriod^6 = (tatePeriod^2)^3 from by ring, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.tate_sq]
  norm_num [zeta_six, E₆]; ring

lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = tatePeriod^12 * ModularForm.discriminant τ := by
  rw [disc, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.std_g₂, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring

lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.std_disc, OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.std_g₂,
    show 1728 * (tatePeriod^4 * E₄ τ / 12)^3 = tatePeriod^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]

open scoped Manifold

lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto ModularForm.discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => ModularForm.discriminant z / (E₄ z ^ 3 - c * ModularForm.discriminant z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp

open scoped ModularForm

def ex (z : ℂ) : ℂ := Complex.exp (tatePeriod*z)

lemma ex_nat (n : ℕ) (z : ℂ) : OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (n*z) = OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z ^ n := by
  simp [OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex, mul_left_comm tatePeriod, Complex.exp_nat_mul]

lemma ex_int (n : ℤ) (z : ℂ) : OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (n*z) = OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z ^ n := by
  simp [OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex, mul_left_comm tatePeriod, Complex.exp_int_mul]

lemma ex_eq_one : OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm tatePeriod]
  exact mul_left_inj' tatePeriod_ne_zero

lemma ex_deriv (z : ℂ) : HasDerivAt OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (tatePeriod * OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) z := by
  rw [mul_comm]
  simpa [OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex] using! ((hasDerivAt_id' z).const_mul tatePeriod).cexp

lemma ex_ana_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (f t)) x := (ex_ana _).comp h

end OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {x : F} {f : ℂ → ℂ → ℂ} {q a : ℂ}

lemma Joint.deriv (hf : Joint f q a) : Joint (fun t => deriv (f t)) q a := by
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm

end Joint

namespace Poch
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch

variable {q a : ℂ}

lemma P_ne (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a*q^n ≠ 1) : P q a ≠ 0 :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch.P_ne hq h

private lemma step {f : ℂ → ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (deriv f (a*q)*q) a :=
  h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

open EisensteinSeries

open scoped ArithmeticFunction.sigma

end Poch

open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch Poch

def theta (t z : ℂ) :=
  OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (-(z/2)) * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (t-z)) / (-tatePeriod * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t)^2)

variable {τ : ℍ} {z : ℂ}

lemma theta_den (τ : ℍ) : -tatePeriod * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ)^2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))

lemma anaP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : F} {g h : F → ℂ} (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t => P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh

lemma joint_theta (τ : ℍ) (z) : Joint OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta τ z :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.joint_theta τ z

private lemma theta_odd_exp (τ : ℍ) (z : ℂ) : OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta τ z =
    (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (-(z/2)) - OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (z/2)) * (P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (τ+z)) * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (τ-z))) /
      (-tatePeriod * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ)^2) := by
  unfold OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta
  rw [show OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex = OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex from rfl]
  rw [P_rec (ex_lt τ) (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex z), mul_comm (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex z), ← ex_add,
    ← mul_assoc, mul_one_sub, ← ex_add, show -(z/2)+z = z/2 by ring, mul_assoc]

def thetaUnit (t z : ℂ) :=
  OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (-(z/2)) * dslope OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex 0 z * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (t+z)) * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (t-z)) /
    (tatePeriod * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex t)^2)

lemma ana_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩ := h; ⟨_,hp.has_fpower_series_dslope_fslope⟩

lemma joint_thetaUnit (τ : ℍ) : Joint OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.thetaUnit τ 0 :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.joint_thetaUnit τ

lemma L_tau (h : z ∉ lat τ) : L τ (z+τ) = L τ z - tatePeriod :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.L_tau h

open PeriodPair

lemma deriv_L_defect (hz : z ∉ lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z = eta τ := by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx : x ∉ lat τ) := (L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw : w ∈ lat τ)
      (he : ∀ x, x ∉ lat τ → L τ (x+w) = L τ x - c) :
      Per f w := by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e := ((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e, per_X hw x]
  have hτ := hp τ tatePeriod (tau_mem τ) fun _ => OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.L_tau
  have h1 := hp 1 0 (one_lat τ) fun _ h => by rw [sub_zero, L_one h]
  have ha x (hx : x ∉ lat τ) : AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg : AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx, expand_X]
    ring
  have e := elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt, fill_of_eq hg.continuousAt he] at e
  simpa only [f,g, eta, weierstrassPExcept_zero, sub_zero] using e

private lemma dP (h : z ∉ lat τ) : HasDerivAt (fun w => P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex w))
    (-tatePeriod * H (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) * P (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z)) z := by
  rw [show OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex = OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex from rfl]
  convert! ((P_joint (ex_lt τ) (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex z)).slice.differentiableAt.hasDerivAt.comp
    (h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex) z (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex_deriv z)) using 1
  unfold H
  have := P_nonzero h
  field_simp

lemma L_formula (h : z ∉ lat τ) :
    L τ z = tatePeriod * (-1/2 - H (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) + H (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (τ-z))) :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.L_formula h

private lemma dH (h : z ∉ lat τ) :
    HasDerivAt (fun w => H (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex w)) (tatePeriod * R (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z)) z := by
  rw [show OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex = OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex from rfl]
  convert! (((H_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex) z (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex_deriv z)) using 1
  unfold R; ring

lemma X_formula (h : z ∉ lat τ) : ℘[stdPair τ] z =
    tatePeriod^2 * (R (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) + R (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (τ-z))) - eta τ := by
  have d := (((dH h).const_sub (-1/2)).add
    ((dH (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul tatePeriod
  have d' := (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.L_formula)).deriv
  rw [← OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.deriv_L_defect h, d']
  ring

private lemma dR (h : z ∉ lat τ) :
    HasDerivAt (fun w => R (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex w)) (tatePeriod * S (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z)) z := by
  rw [show OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex = OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex from rfl]
  convert! (((R_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex) z (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex_deriv z)) using 1
  unfold S; ring

lemma Y_formula (h : z ∉ lat τ) : ℘'[stdPair τ] z =
    tatePeriod^3 * (S (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex z) - S (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex (τ-z))) := by
  have d := (((dR h).add ((dR (reflected_off h)).comp z
    ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul (tatePeriod^2)).sub_const (eta τ)
  rw [(deriv_X h).unique (d.congr_of_eventuallyEq ((off_lat h).mono fun _ => OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.X_formula))]
  ring

lemma eta_diag (τ : ℍ) : eta τ = tatePeriod^2 * (-1/12 + 2 * R (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ) (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ)) :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.eta_diag τ

open EisensteinSeries

lemma eta_E2 (τ : ℍ) : eta τ = -(tatePeriod^2) * E2 τ / 12 :=
  OAI.NumberTheory.Transcendence.MixedTate.Elliptic.eta_E2 τ

end OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology PeriodPair UpperHalfPlane

variable {x y z : ℂ} {τ : ℍ} {w : ℂ}

namespace Kron
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kron

private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]

private lemma ext_symmetric {c : ℂ} {f : ℂ → ℂ} (hτ : Per f τ) (h1 : Per f 1)
    (h0 : ExtHol f 0) (hs : ∀ t, f (c-t) = f t)
    (hf : ∀ t, t ∉ lat τ → c-t ∉ lat τ → AnalyticAt ℂ f t) :
    ∀ t, ExtHol f t := by
  have h t (ht : t ∈ lat τ) : ExtHol f t :=
    (Per.lattice hτ h1 ht).neg.translate (by simpa)
  intro t
  by_cases ht : t ∈ lat τ
  · exact h t ht
  by_cases hct : c-t ∈ lat τ
  · exact ((h _ hct).comp (g := (c-·)) (by fun_prop)
      (punct_inj (by fun_prop) sub_right_injective)).congr (.of_forall hs)
  exact .analytic (hf _ ht hct)

end Kron

namespace Chord
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Chord

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kron Kron

private lemma X_add_aux (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  have d := tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x, Chord.symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d + m τ x y * Chord.slope hx hy hs) / 4

end Chord

lemma IsChord.scale {p x y x' y' x'' y'' m a : ℂ}
    (h : IsChord p x y x' y' x'' y'' m) (ha : a ≠ 0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope := by rw [← sub_div, h.slope, ← sub_div]; ring
  tangent he := by
    have := h.tangent ((div_left_inj' (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm := ring) this / a^4
  X := by rw [h.X]; ring
  Y := by rw [h.Y]; ring

variable {S : PeriodPair}

end OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.RankCircuits.EC.Theta

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

open UpperHalfPlane

namespace Theta
open OAI.NumberTheory.RankCircuits.EC.Theta

variable (T : Theta)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

def frame : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz := by simp
  left := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf
  right := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf

open PeriodPair

end Theta

namespace Theta
open OAI.NumberTheory.RankCircuits.EC.Theta

variable (T : Theta)

end Theta

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Section

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

open Filter Topology

lemma mult_add_left {l k} (hl : pr l = 0) (hk : pr k = 0) (x) :
    mult (l+k) x = mult l (k+x) * mult k x := by
  simp only [mult,eps_add hl hk,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  ring

variable {d e : ℤ} {z w : Z} {f g : Z → ℂ}

lemma Period.translate (hf : Period d f) (u : Z) :
    Period d fun x ↦ f (x+u) * phase (d • u) x :=
  fun {l} hl x ↦ by
    dsimp only
    rw [add_assoc, hf hl, mult_add_right, phase.add_right, phase.zsmul_left, phase_swap l u]
    ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.inv (Monomial.atom (phase u l)))) d) (Monomial.atom (f (x + u)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u l)) d) (Monomial.atom (phase (d • u) x)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.mul (Monomial.atom (f (x + u))) (Monomial.atom (phase (d • u) x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

namespace Theta
open OAI.NumberTheory.RankCircuits.EC.Theta

variable (T : Theta)

lemma trace_mul (d e z w f g x) :
    T.trace (d+e) (z+w) (fun y ↦ f y * g y) x =
      fun t ↦ T.trace d z f x t * T.trace e w g x t := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.atom (g (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) (d + e)) (Monomial.mul (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T w (T.chart.symm _ri0)))) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_div (d e z w f g x) :
    T.trace (d-e) (z-w) (fun y ↦ f y / g y) x =
      fun t ↦ T.trace d z f x t / T.trace e w g x t := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.atom (g (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) (d - e)) (Monomial.mul (Monomial.div (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T w (T.chart.symm _ri0)))) (Monomial.div (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))) (Monomial.div (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.div (Monomial.atom (g (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) e) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T w (T.chart.symm _ri0))) (Monomial.atom (phase w (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_translate (d z f u x) :
    T.trace d (z+d • u) (fun y ↦ f (y+u) * phase (d • u) y) x =
      fun t ↦ T.trace d z f (x+u) t * phase (d • u) x := by
  funext; simp only [trace,changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  rw [add_right_comm]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.atom (f (x + u + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u x)) d) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm _ri0))) d)) (Monomial.mul (Monomial.atom (phase z (T.chart.symm _ri0))) (Monomial.int_pow (Monomial.atom (phase u (T.chart.symm _ri0))) d))))) (Monomial.mul (Monomial.div (Monomial.atom (f (x + u + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.int_pow (Monomial.atom (phase u x)) d)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_pull (d z f) (n : ℤ) (x) :
    T.trace (n^2*d) (n • z) (fun y ↦ f (n • y)) x =
      fun t ↦ T.trace d z f (n • x) (n • t) := by
  funext; simp only [trace,changeAt,map_zsmul,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right, smul_add]; ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.atom (f (n • x + n • T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) (n ^ 2 * d)) (Monomial.mul (Monomial.int_pow (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))) (Monomial.div (Monomial.atom (f (n • x + n • T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.int_pow (Monomial.int_pow (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) n) n) (Monomial.int_pow (Monomial.int_pow (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0))) n) n)) d) (Monomial.mul (Monomial.int_pow (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) n) (Monomial.int_pow (Monomial.atom (phase z (T.chart.symm _ri0))) n)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_period (hf : Period d f) {l} (hl : pr l = 0) (z x) :
    T.trace d z f (l+x) = fun t ↦ mult l x ^ d * T.trace d z f x t := by
  funext; simp only [trace, changeAt]
  rw [add_assoc, hf hl, mult_add_right, Bichar.add_left, T.frame_period hl]
  ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) d) (Monomial.atom (f (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma trace_phase_sq {l} (hl : pr l = 0) (x) :
    T.trace 0 l (fun y ↦ phase l y ^ 2) x = fun _ ↦ phase l x ^ 2 := by
  funext; simp only [trace, changeAt, zpow_zero, one_mul, frame_period _ hl, phase.add_right]
  ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.mul (Monomial.atom (phase l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) 2) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (phase l (T.chart.symm _ri0))))) (Monomial.nat_pow (Monomial.atom (phase l x)) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

variable {T} {x : Z}

variable {ι : Type*}

end Theta

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Mist.Trigger
-- tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.EC.Sigma

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace Theta
open OAI.NumberTheory.RankCircuits.EC.Theta

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

@[simp] lemma sigma_neg (x) : T.sigma (-x) = -T.sigma x := by
  simp [sigma, theta_neg, Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]

lemma q_quad_add (x y) :
    T.q (x+y) (x+y) = T.q x x * T.q y y * T.lin x y * OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x y := by
  simp only [frame_def,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y x))) (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y y)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y y))) (Monomial.atom (T.lin x y))) (Monomial.div (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y x))) (Monomial.atom (T.lin x y)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma sigma_period {l} (hl : pr l = 0) (x) : T.sigma (l+x) = mult l x * T.sigma x :=
  OAI.NumberTheory.RankCircuits.EC.Theta.sigma_period T hl x

lemma trace_sigma (x) :
    T.trace 1 0 T.sigma x = fun t ↦
      T.s * OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta T.tau (T.coord x + t/T.s) * T.q x x *
      Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t/T.s)) := by
  funext t
  rw [trace,sigma,OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.q_quad_add,lin_def,map_add,coord_chart_symm,changeAt]
  simp only [Bichar.zero_left,zpow_one]; ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T x (T.chart.symm t)))) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (OAI_S2Pin.NumberTheory.Transcendence.MixedTate.Elliptic.theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.atom (T.q x x))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma sec_sigma : T.Sec 1 0 T.sigma :=
  OAI.NumberTheory.RankCircuits.EC.Theta.sec_sigma T

lemma psi_swap (z x) : T.psi z x = T.psi x z * phase z x ^ 2 := by
  rw [psi, psi, phase_swap x z, add_comm x z]
  ((apply (Monomial.prove (Monomial.mul (Monomial.atom (T.sigma (z + x))) (Monomial.atom (phase z x))) (Monomial.mul (Monomial.mul (Monomial.atom (T.sigma (z + x))) (Monomial.inv (Monomial.atom (phase z x)))) (Monomial.nat_pow (Monomial.atom (phase z x)) 2)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

end Theta

open Filter Topology

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Division
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Factor
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Coord

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open PeriodPair OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

private lemma coord_congr (u) : T.coord (pr u).up - T.coord u ∈ lat T.tau := by
  rw [←map_sub,T.coord_lat,map_sub,pr_up,sub_self]

private lemma diff_sigma_aux {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u *
      ((L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s) := by
  have h₁ := ((deriv_theta ((T.coord_lat _).not.mpr hu)).comp_of_eq 0
    (((hasDerivAt_id' 0).div_const T.s).const_add (T.coord u)) (by simp))
  have h₂ := ((((hasDerivAt_id' 0).div_const T.s).const_mul
    (2 * Real.pi * Complex.I * Z.v u)).cexp)
  have h := (((h₁.const_mul T.s).mul_const (T.q u u)).mul h₂).deriv
  simp only [Function.comp_def] at h
  rw [diff,OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.trace_sigma,sigma]
  refine h.trans ?_
  simp; ring

end Theta

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Atlas
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Curve
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Model
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Job

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {n m : ℕ} {P : Pt}

lemma torsion_of_grid [NeZero n] (hp : P ∈ grid n) : IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos _,hp⟩

lemma Model.auto_grid (E : Model) (g) :
    E.auto g P ∈ grid n ↔ P ∈ grid n := by simp [mem_grid,←map_nsmul]

namespace Base

variable (E : Base)

lemma mem_level : P ∈ E.level n ↔ n • P ∈ E.seed := Iff.rfl

lemma seed_le_level (n) : E.seed ≤ E.level n :=
  fun _ h => E.seed.nsmul_mem h _

lemma grid_level (n) : grid n ≤ E.level n := by
  intro P hp
  rw [mem_level, mem_grid.mp hp]
  exact E.seed.zero_mem

lemma nsmul_level : n • P ∈ E.level m ↔ P ∈ E.level (m*n) := by
  rw [mem_level,mem_level,mul_smul]

lemma level_mono (h : n ∣ m) : E.level n ≤ E.level m := by
  obtain ⟨k,rfl⟩ := h
  intro P hp
  rw [←nsmul_level]
  exact (E.level _).nsmul_mem hp k

lemma grid_of_level (hp : P ∈ E.level n) (ht : IsOfFinAddOrder P) :
    P ∈ grid n :=
  E.seed_torsion (n • P) hp ht.nsmul

lemma frac_level [NeZero n] {z} (hz : pr z ∈ E.level m) :
    pr (Z.frac n z) ∈ E.level (m*n) := by rwa [←nsmul_level,←map_nsmul,Z.nsmul_frac]

lemma auto_seed (g) : E.auto g P ∈ E.seed ↔ P ∈ E.seed := by
  constructor
  · intro h
    rwa [show E.auto g P = P by
      exact (E.auto g).injective (E.seed_fixed g _ h)] at h
  · intro h; rwa [E.seed_fixed g _ h]

lemma auto_level (g) : E.auto g P ∈ E.level n ↔ P ∈ E.level n := by
  rw [mem_level,←map_nsmul,auto_seed,mem_level]

lemma drift_grid (g) (hp : P ∈ E.level n) :
    E.auto g P - P ∈ grid n := by
  rw [mem_grid,smul_sub,←map_nsmul,E.seed_fixed g (n • P) hp, sub_self]

lemma vec_grid [NeZero n] (hp : P ∈ grid n) : E.vec P = 0 := by
  have h := E.vec.map_nsmul n P
  rw [mem_grid.mp hp,map_zero,←Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast NeZero.ne n)

lemma vec_auto [NeZero n] (g) (hp : P ∈ E.level n) :
    E.vec (E.auto g P) = E.vec P := by
  rw [←sub_eq_zero,←map_sub]
  exact E.vec_grid (E.drift_grid g hp)

lemma ell_le_C : E.ℓ ≤ E.C := E.bad_le _ E.ell_bad

lemma r_le_C : E.r ≤ E.C := by have := E.C_dom; omega

lemma Cgeo_le_C : E.Cgeo ≤ E.C := by have := E.C_dom; omega

lemma C_pos : 0 < E.C := E.r_pos.trans_le E.r_le_C

lemma ell_odd : Odd E.ℓ := E.ell.prop.odd_of_ne_two (by have := E.ell_large; omega)

lemma clean_ne {p} (hp : p ∉ E.bad) : p.val ≠ E.ℓ :=
  fun e => hp ((Subtype.ext e : p = E.ell).symm ▸ E.ell_bad)

lemma clean_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val E.ℓ :=
  (Nat.coprime_primes p.prop E.ell.prop).mpr (E.clean_ne hp)

end Base

namespace Job

variable {E : Env} (J : Job E)

lemma k_large : 100 ≤ J.k := E.C_large.trans J.large

lemma k_pos : 0 < J.k := NeZero.pos _

lemma ell_le_k : E.ℓ ≤ J.k := E.ell_le_C.trans J.large

lemma d_odd : Odd J.d := E.ell_odd.pow

lemma k_lt_d : J.k < J.d := (Nat.lt_two_pow_self).trans_le
  (Nat.pow_le_pow_left E.ell.prop.two_le _)

lemma d_large : 100 ≤ J.d := J.k_large.trans J.k_lt_d.le

lemma ell_dvd : E.ℓ ∣ J.d := dvd_pow_self E.ℓ J.k_pos.ne'

lemma d_dvd : J.d ∣ J.mainN := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _

lemma main_dvd : J.mainN ∣ J.fullN := mul_dvd_mul_left _ (pow_dvd_pow _ (by decide))

lemma main_full : J.main ≤ J.full := E.level_mono J.main_dvd

lemma auto_full (g) : E.auto g P ∈ J.full ↔ P ∈ J.full := E.auto_level g

lemma auto_main (g) : E.auto g P ∈ J.main ↔ P ∈ J.main := E.auto_level g

lemma full_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val J.fullN := by
  refine Nat.Coprime.mul_right ?_ ((E.clean_coprime hp).pow_right J.k |>.pow_right 32)
  have ne : p.val ≠ 2 := by have := E.clean_large p hp; omega
  exact ((Nat.coprime_primes p.prop Nat.prime_two).mpr ne).pow_right 5

lemma b_grid : J.b ∈ grid (J.d ^ 8) := by
  rw [mem_grid, ←J.b_order]
  exact addOrderOf_nsmul_eq_zero _

lemma b_tors : IsOfFinAddOrder J.b := torsion_of_grid J.b_grid

lemma b_full_grid : J.b ∈ grid J.fullN :=
  grid_mono (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) J.b_grid

lemma b_full : J.b ∈ J.full := E.grid_level _ J.b_full_grid

lemma b_not_divides {n} (hn : 0 < n) (hn' : n ≤ J.d^3) :
    ¬addOrderOf J.b ∣ J.mainN * n := by
  have := J.d_pos
  apply Nat.not_dvd_of_pos_of_lt (mul_pos (NeZero.pos _) hn)
  rw [J.b_order, mainN]
  calc
    _ < J.d * J.d^4 * n := by gcongr; exact (by decide : 32 < 100).trans_le J.d_large
    _ ≤ J.d * J.d^4 * J.d^3 := by gcongr
    _ = _ := by ring

lemma b_nsmul {n} (hn : 0 < n) (hn' : n ≤ J.d^3) :
    n • J.b ∉ J.main := by
  intro h
  apply J.b_not_divides hn hn'

  rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, ←mem_grid]
  exact E.grid_of_level h J.b_tors.nsmul

lemma b_not_main : J.b ∉ J.main := by
  simpa using J.b_nsmul Nat.one_pos (Nat.one_le_pow _ _ J.d_pos)

lemma b_ne : J.b ≠ 0 := fun e => J.b_not_main (e.symm ▸ J.main.zero_mem)

lemma b_zsmul {n : ℤ} (hn : n ≠ 0) (hn' : n.natAbs ≤ J.d^3) :
    n • J.b ∉ J.main := by
  have h := J.b_nsmul (Int.natAbs_pos.mpr hn) hn'
  rcases n with n | n
  · simpa using h
  · simpa [negSucc_zsmul] using h

abbrev S : Subfield ℂ := E.sub J.k

lemma adequate : Adequate E.toBase J.k J.S := E.adequate _ J.large

lemma unr {p} (hp : p ∉ E.bad) : UnramifiedAt J.K p :=
  J.adequate.unr p hp

lemma degree : Module.finrank ℚ J.K ∣ E.C * E.ℓ ^ (J.k * E.C) :=
  J.adequate.degree

lemma x_mem (h : P ∈ J.full) : E.T.x P ∈ J.S := J.adequate.x _ h

lemma y_mem (h : P ∈ J.full) : E.T.y P ∈ J.S := J.adequate.y _ h

lemma root_mem : E.root ∈ J.S := J.adequate.root

variable {z w : Z}

lemma sigma_mem (h : pr z ∈ J.full) : E.T.sigma z ∈ J.S :=
  J.adequate.sigma _ h

lemma phase_mem (h : pr z ∈ J.full) (h' : pr w ∈ J.full) : phase z w ∈ J.S :=
  J.adequate.phase _ _ h h'

lemma psi_mem (h : pr z ∈ J.full) (h' : pr w ∈ J.full) : E.T.psi z w ∈ J.S :=
  J.S.mul_mem (J.sigma_mem (by rw [map_add]; exact J.full.add_mem h' h)) (J.phase_mem h h')

lemma incl_mem (x : J.K) : J.incl x ∈ J.S := x.2

lemma incl_read {x} (hx : x ∈ J.S) : J.incl (J.read x) = x := by
  have e : J.read x = (⟨x,hx⟩ : ↥(E.sub J.k)) := dif_pos hx
  exact congrArg J.incl e

lemma read_incl (x : J.K) : J.read (J.incl x) = x :=
  J.incl.injective (J.incl_read (J.incl_mem x))

instance : Countable J.K :=
  Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

def arch (e : Arch J.K) : ℂ ≃+* ℂ :=
  (extend_pair J.incl e).choose

lemma arch_incl (e : Arch J.K) (x : J.K) : J.arch e (J.incl x) = e x :=
  (extend_pair J.incl e).choose_spec x

def fin {p} (e : FinEmb J.K p) : ℂ ≃+* Cp p :=
  (extend_pair_Cp J.incl e).choose

lemma fin_incl {p} (e : FinEmb J.K p) (x : J.K) : J.fin e (J.incl x) = e x :=
  (extend_pair_Cp J.incl e).choose_spec x

def act (g : J.Gal) : ℂ ≃+* ℂ := J.arch (J.incl.comp g.toRingHom)

lemma act_incl (g : J.Gal) (x : J.K) : J.act g (J.incl x) = J.incl (g x) :=
  J.arch_incl _ x

lemma arch_read (e : Arch J.K) {x} (h : x ∈ J.S) : e (J.read x) = J.arch e x := by
  rw [←arch_incl, incl_read J h]

lemma fin_read {p} (e : FinEmb J.K p) {x} (h : x ∈ J.S) : e (J.read x) = J.fin e x := by
  rw [←fin_incl, incl_read J h]

lemma act_read (g : J.Gal) {x} (h : x ∈ J.S) :
    J.incl (g (J.read x)) = J.act g x := by
  rw [←act_incl, incl_read J h]

lemma mem_of_fixed {x} (h : ∀ g : ℂ ≃+* ℂ, (∀ y ∈ J.S, g y = y) → g x = x) :
    x ∈ J.S := by
  obtain ⟨y,rfl⟩ := exists_of_fixed J.incl (fun g hg =>
    h g (fun y hy => by rw [←J.incl_read hy,hg]))
  exact J.incl_mem _

lemma auto_fixed {g : ℂ ≃+* ℂ} (hg : ∀ y ∈ J.S, g y = y)
    (hp : P ∈ J.full) : E.auto g P = P := Eq.trans
  (E.auto_congr (h:=1) (hg _ (J.x_mem hp)) (hg _ (J.y_mem hp))) (E.auto_one P)

lemma zeta_mem (hp : P ∈ J.full) (ht : IsOfFinAddOrder P) : E.T.zeta P ∈ J.S :=
  J.mem_of_fixed fun g hg => by rw [←E.auto_zeta g ht,J.auto_fixed hg hp]

lemma slope_mem {Q} (hp : P ∈ J.full) (hq : Q ∈ J.full) : E.T.slope P Q ∈ J.S :=
  J.mem_of_fixed fun _ hg => by rw [←E.auto_slope,J.auto_fixed hg hp,J.auto_fixed hg hq]

lemma exists_gal (e : Arch J.K) : ∃ g : J.Gal, ∀ x, e x = J.incl (g x) := by
  let := J.incl.toAlgebra
  obtain ⟨g,hg⟩ := (Normal.algHomEquivAut ℚ ℂ J.K).symm.surjective e.toRatAlgHom
  exact ⟨g, fun x => DFunLike.congr_fun hg.symm x⟩

lemma auto_mem (σ : ℂ ≃+* ℂ) {x} (hx : x ∈ J.S) : σ x ∈ J.S := by
  obtain ⟨g,hg⟩ := J.exists_gal (σ.toRingHom.comp J.incl)
  have e : σ x = J.incl (g (J.read x)) :=
    (congrArg σ (J.incl_read hx).symm).trans (hg _)
  exact e.symm ▸ J.incl_mem _

lemma act_one {x} (h : x ∈ J.S) : J.act 1 x = x := by rw [←J.act_read _ h]; exact J.incl_read h

lemma act_mul (a b) {x} (h : x ∈ J.S) :
    J.act (a*b) x = J.act a (J.act b x) := by
  rw [←J.incl_read h,act_incl,act_incl,act_incl]; rfl

lemma auto_act_one (h : P ∈ J.full) : E.auto (J.act 1) P = P :=
  J.auto_fixed (fun _ => J.act_one) h

lemma auto_act_mul (a b) (h : P ∈ J.full) :
    E.auto (J.act (a*b)) P = E.auto (J.act a) (E.auto (J.act b) P) := by
  rw [←E.auto_mul]
  exact E.auto_congr (J.act_mul a b (J.x_mem h)) (J.act_mul a b (J.y_mem h))

lemma chi_mem (hd : n ∣ J.fullN) (x y : Grid n) : Grid.chi n x y ∈ J.S :=
  J.S.pow_mem (J.phase_mem (E.grid_level _ (grid_mono hd y.up_mem))
    (E.grid_level _ (grid_mono hd x.up_mem))) _

open NumberField

lemma exists_i : ∃ x : J.K, x^2 = -1 := by
  let z := Z.mk 1 0
  let w := Z.mk 0 1
  have hz : pr z = 0 := by simpa [z] using period 1 0
  have hw : pr w = 0 := by simpa [w] using period 0 1
  have hw' : pr (Z.frac 2 w) ∈ J.full :=
    E.grid_level _ (grid_mono (n:=2) (dvd_mul_of_dvd_left (by decide) _) (by
      rw [mem_grid,←map_nsmul,Z.nsmul_frac,hw]))

  refine ⟨J.read (phase z (Z.frac 2 w)), J.incl.injective ?_⟩
  rw [map_pow,map_neg,map_one,J.incl_read (J.phase_mem (by rw [hz]; exact J.full.zero_mem) hw'),
    ←phase.nsmul_right,Z.nsmul_frac,phase_def,bar_period hz,bar_period hw]
  simp [Z.area,z,w,turn_one]

instance : IsTotallyComplex J.K where
  isComplex w := by
    rw [←InfinitePlace.not_isReal_iff_isComplex]
    intro h
    let g := w.embedding_of_isReal h
    obtain ⟨x,e⟩ := J.exists_i
    have : g x ^ 2 = -1 := by rw [←map_pow,e,map_neg,map_one]
    nlinarith

end Job

end OAI.NumberTheory.RankCircuits.EC

end
end
-- OAI.NumberTheory.RankCircuits.EC.Addition

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace Theta
open OAI.NumberTheory.RankCircuits.EC.Theta

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

lemma add_sigma' {u v} (hu : pr u ≠ 0) (hv : pr v ≠ 0) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr u)) :=
  OAI.NumberTheory.RankCircuits.EC.Theta.add_sigma' T hu hv

private lemma add_period_right {l} (hl : pr l = 0) (u) :
    T.sigma (u+l) * T.sigma (u-l) = T.sigma u ^ 2 := by
  rw [add_comm,sub_eq_add_neg,add_comm u,OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.sigma_period T hl,OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.sigma_period T (by simp [hl]),
    mult,mult,eps_neg,phase.neg_left]
  conv => rhs; rw [← one_mul (_^2),← eps_sq hl]
  ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.atom (phase l u))) (Monomial.atom (T.sigma u))) (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.inv (Monomial.atom (phase l u)))) (Monomial.atom (T.sigma u)))) (Monomial.mul (Monomial.nat_pow (Monomial.atom (eps l)) 2) (Monomial.nat_pow (Monomial.atom (T.sigma u)) 2)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma add_local {u v} (t) (hu : pr (u+T.chart.symm t) ≠ 0) (hv : pr v ≠ 0) :
    T.S (u+v) t * T.S (u-v) t =
      T.S u t ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr (u+T.chart.symm t))) := by
  unfold S trace
  rw [add_right_comm, show u-v+T.chart.symm t = u+T.chart.symm t-v by abel,
    div_mul_div_comm, OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.add_sigma' T hu hv]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.div (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

open Filter Topology

lemma S_double (u t) : T.S (u+u) (t+t) =
    -2 * T.y (pr (u+T.chart.symm t)) * T.S u t ^ 4 := by
  unfold S trace
  rw [map_add,add_add_add_comm,sigma_double]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 4)) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t)))) (Monomial.mul (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t)))))) 1) (Monomial.mul (Monomial.mul (Monomial.one 1) (Monomial.one 1)) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.frame T u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 4)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

end Theta

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Mist.Lower
-- tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.Mist.Parser

noncomputable def OAI_S2Pin.NumberTheory.RankCircuits.Mist.kit : OAI.NumberTheory.RankCircuits.Tropic.Kit := {K := ℝ}

-- OAI.NumberTheory.RankCircuits.Mist.Search
-- tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.Mist.Tactic
-- tactic support indexed separately.

-- OAI.NumberTheory.RankCircuits.Mist.Rules

section

namespace OAI_S2Pin.NumberTheory.RankCircuits.Mist
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Mist

open Real (log)

lemma powFacts (x : ℝ) (n : ℕ) :
    (x ^ n = 0 ↔ x = 0 ∧ n ≠ 0) ∧
    (0 ≤ x → 0 ≤ x^n) ∧
    (n = 0 → x^n = 1) ∧
    log (x ^ n) = n * log x :=
  ⟨pow_eq_zero_iff', fun h => pow_nonneg h _, by simp +contextual, Real.log_pow ..⟩

lemma normNonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg _

section Nat

variable (x y : ℕ)

lemma nnonneg : 0 ≤ (x : ℝ) := Nat.cast_nonneg _

lemma nadd : ((x+y : ℕ):ℝ) = x+y := Nat.cast_add _ _

lemma nmul : ((x*y : ℕ):ℝ) = x*y := Nat.cast_mul _ _

lemma npow : ((x^y : ℕ):ℝ) = (x:ℝ)^y := Nat.cast_pow _ _

end Nat

section Int

variable (x y : ℤ)

lemma inat (n : ℕ) : ((n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _

lemma inum (n : ℕ) : ((OfNat.ofNat n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _

lemma iadd : ((x+y : ℤ):ℝ) = x+y := Int.cast_add _ _

lemma imul : ((x*y : ℤ):ℝ) = x*y := Int.cast_mul _ _

lemma ipow (n : ℕ) : ((x^n : ℤ):ℝ) = (x:ℝ)^n := Int.cast_pow _ _

lemma ineg : ((-x : ℤ):ℝ) = -(x:ℝ) := Int.cast_neg _

lemma isub : ((x-y : ℤ):ℝ) = x-y := Int.cast_sub _ _

end Int

end OAI_S2Pin.NumberTheory.RankCircuits.Mist

end

-- OAI.NumberTheory.RankCircuits.Mist.Absolute

section

namespace OAI_S2Pin.NumberTheory.RankCircuits.Mist
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Mist

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

namespace Abs
open OAI.NumberTheory.RankCircuits.Mist.Abs

lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩

lemma zero : v 0 = 0 := map_zero _

lemma one : v 1 = 1 := map_one _

lemma neg : v (-x) = v x := v.map_neg _

lemma mul : v (x*y) = v x * v y := map_mul _ _ _

lemma div : v (x/y) = v x / v y := map_div₀ _ _ _

lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _

lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _

lemma zpow (n : ℤ) : v (x^n) = v x ^ n := map_zpow₀ _ _ _

end Abs

namespace Ultra
open OAI.NumberTheory.RankCircuits.Mist.Ultra

variable [Ultra v]

lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)

lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one (by simp) (map_one _) v.map_neg

lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra

end OAI_S2Pin.NumberTheory.RankCircuits.Mist

end

-- OAI.NumberTheory.RankCircuits.Spectral.Spectrum

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

structure Spectrum (K : Type*) [Field K] (L Ω : Type*) [Fintype L] [DecidableEq L] where
  mat : (Ω → K) →ₐ[K] Matrix L L K
  den : ℕ
  den_pos : 0 < den
  fin (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {u} {b} (hu : ∀ p, v (u p) ≤ b) (i j) :
      v (den * mat u i j) ≤ b
  arch (v : AbsoluteValue K ℝ) (hv : ∀ n : ℕ, v n = n)
    {u} {b} (hu : ∀ p, v (u p) ≤ b) (i) :
      ∑ j, v (mat u i j) ≤ den * b ∧
      ∑ j, v (mat u j i) ≤ den * b

namespace Spectrum

variable {K L Ω Ω' : Type*} [Field K] [Fintype L] [DecidableEq L]

variable (s : Spectrum K L Ω)

def map (p : Ω → Ω') : Spectrum K L Ω' where
  mat := s.mat.comp (AlgHom.pi (fun x => Pi.evalAlgHom K (fun _ => K) (p x)))
  den := s.den
  den_pos := s.den_pos
  fin v hv _ _ hu := s.fin v hv (fun x => hu (p x))
  arch v hv _ _ hu := s.arch v hv (fun x => hu (p x))

@[simp] theorem map_mat (p : Ω → Ω') (u : Ω' → K) :
    (s.map p).mat u = s.mat (u ∘ p) := rfl

@[simp] theorem map_den (p : Ω → Ω') : (s.map p).den = s.den := rfl

def diag (K L : Type*) [Field K] [Fintype L] [DecidableEq L] : Spectrum K L L where
  mat := Matrix.diagonalAlgHom K
  den := 1
  den_pos := Nat.one_pos
  fin v _ u b hu i j := by
    rw [Nat.cast_one, one_mul, Matrix.diagonalAlgHom_apply, Matrix.diagonal_apply]
    split
    · exact hu i
    · rw [map_zero]
      exact (v.nonneg _).trans (hu i)
  arch v _ u b hu i := by
    simp [Matrix.diagonal_apply, apply_ite v, hu]

@[simp] theorem diag_mat (u : L → K) : (diag K L).mat u = Matrix.diagonal u := rfl

@[simp] theorem diag_den : (diag K L).den = 1 := rfl

end Spectrum

end OAI.NumberTheory.RankCircuits.Spectral

end
end
-- OAI.NumberTheory.RankCircuits.EC.World

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC.World
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) (g : ℂ ≃+* ℂ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma inf_nat (n : ℕ) : (inf g).v (n:ℂ) = n := by rw [v_inf]; simp

lemma inf_num (n : ℕ) [n.AtLeastTwo] :
    (inf g).v (OfNat.ofNat n) = n := OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_nat g n

lemma inf_int (n : ℤ) : (inf g).v (n:ℂ) = |(n:ℝ)| := by rw [v_inf]; simp

lemma not_ultra : ¬ Mist.Ultra (inf g).v :=
  OAI.NumberTheory.RankCircuits.EC.World.not_ultra g

lemma v_int_unit (n : ℤ) : (fin e).v (n:ℂ) = 1 ↔ ¬(p.val:ℤ) ∣ n :=
  OAI.NumberTheory.RankCircuits.EC.World.v_int_unit e n

lemma v_p : (fin e).v (p.val:ℂ) = (p.val:ℝ)⁻¹ := by
  rw [v_nat_fin,Padic.norm_p]

lemma v_int_both (n : ℤ) (h : n ≠ 0) :
    1 ≤ |(n:ℝ)| ∧ |(n:ℝ)|⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ |(n:ℝ)| :=
  OAI.NumberTheory.RankCircuits.EC.World.v_int_both w n h

@[simp] lemma v_phase (x y) : w.v (phase x y) = 1 := by
  obtain ⟨_,h,d⟩ := phase_tors x y
  exact w.v_of_pow h d

@[simp] lemma v_chi {n} (x y : Grid n) : w.v (Grid.chi n x y) = 1 := by simp [Grid.chi_def]

def loss : World → ℝ → ℝ
  | .inf _, r => r
  | .fin _, _ => 1

@[simp] lemma loss_inf (r) : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss (inf g) r = r := rfl

@[simp] lemma loss_fin_pin (r : ℝ) : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss (fin e) r = 1 := rfl

lemma loss_ultra [Mist.Ultra w.v] (r) : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w r = 1 := by
  cases w with
  | inf g => exact (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.not_ultra g inferInstance).elim
  | fin => rfl

lemma loss_cases (r) :
    (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w r = r ∧ ¬Mist.Ultra w.v) ∨ (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w r = 1 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl ⟨rfl, OAI_S2Pin.NumberTheory.RankCircuits.EC.World.not_ultra _⟩
  | fin => exact .inr ⟨rfl,inferInstance⟩

lemma v_add (x y) : w.v (x+y) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (w.v x) (w.v y) :=
  OAI.NumberTheory.RankCircuits.EC.World.v_add w x y

end OAI_S2Pin.NumberTheory.RankCircuits.EC.World

end
end

-- OAI.NumberTheory.RankCircuits.EC.Disk

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC.Model
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) (w : World)

@[simp] lemma rho_zero : E.rho w 0 = 0 := by cases w <;> simp [rho]

@[simp] lemma rho_neg (P) : E.rho w (-P) = E.rho w P := by
  cases w <;> simp [rho]
  split <;> rename_i h <;> rw [neg_eq_zero] at h <;> simp [h]

lemma rho_basic (P) :
    0 ≤ E.rho w P ∧ E.rho w P ≤ 1 ∧ (E.rho w P = 0 ↔ P = 0) :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_basic E w P

lemma rho_pos {P} (hp : P ≠ 0) : 0 < E.rho w P :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_pos E w hp

private lemma na_nat {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ]; exact (Mist.Ultra.na _ _).trans (max_le ih (by simp))

private lemma na_int {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n : ℤ) : v n ≤ 1 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]; simpa using na_nat (v := v) n.natAbs
  · rw [h, Int.cast_neg, v.map_neg]; simpa using na_nat (v := v) n.natAbs

private lemma na_sub {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (x y : ℂ) : v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg]; exact (Mist.Ultra.na _ _).trans (by rw [v.map_neg])

private lemma na_add_eq_left {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] {x y : ℂ} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm ((Mist.Ultra.na x y).trans (max_le le_rfl h.le))
  have h1 := na_sub (v := v) (x + y) y
  rw [add_sub_cancel_right] at h1
  exact (le_max_iff.mp h1).resolve_right h.not_ge

section

variable [Mist.Ultra w.v]

lemma rho_x {P} (hp : P ≠ 0) :
    E.rho w P ^ 2 * max 1 (w.v (E.T.x P)) = 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_x E w hp

lemma rho_y {P} (hp : P ≠ 0) :
    E.rho w P ^ 3 * max 1 (w.v (E.T.y P)) = 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_y E w hp

lemma rho_eq_one (P) : E.rho w P = 1 ↔ P ≠ 0 ∧ w.v (E.T.x P) ≤ 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_eq_one E w P

omit [Mist.Ultra w.v] in
private lemma chord_rule (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] (A B : ℤ) (a b c m t : ℂ)
    (e1 : c = m^2 - a - b)
    (e2 : a*b+b*c+c*a = A - 2*m*t)
    (e3 : a*b*c = t^2-B) :
    min (v a) (v b) ≤ max 1 (v c) := by
  by_contra hlt
  have hgt : max 1 (v c) < min (v a) (v b) := lt_of_not_ge hlt
  set M := min (v a) (v b)
  have hM1 : 1 < M := (le_max_left _ _).trans_lt hgt
  have hcM : v c < M := (le_max_right _ _).trans_lt hgt
  have hMa : M ≤ v a := min_le_left _ _
  have hMb : M ≤ v b := min_le_right _ _
  have hMab : M * max (v a) (v b) = v a * v b := min_mul_max (v a) (v b)
  have hm2 : v m ^ 2 ≤ max (v a) (v b) := by
    have h1 : m ^ 2 = c + a + b := by linear_combination -e1
    rw [← map_pow, h1]
    exact (Mist.Ultra.na _ _).trans (max_le ((Mist.Ultra.na _ _).trans (max_le (hcM.le.trans (hMa.trans (le_max_left _ _))) (le_max_left _ _))) (le_max_right _ _))
  have ht2 : v t ^ 2 ≤ max (v a * v b * v c) 1 := by
    have h1 : t ^ 2 = a * b * c + B := by linear_combination -e3
    rw [← map_pow, h1]
    exact (Mist.Ultra.na (a * b * c) (B : ℂ)).trans (max_le_max (by rw [map_mul, map_mul]) (na_int B))
  have hmt : v (2 * m * t) < v a * v b := by
    have hle2 : v (2 * m * t) ^ 2 ≤ v m ^ 2 * v t ^ 2 := by
      rw [map_mul, map_mul]
      have h2 : v (2 : ℂ) ≤ 1 := by simpa using na_nat (v := v) 2
      have h0 : v (2 : ℂ) * v m * v t ≤ v m * v t := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (v.nonneg _) h2) (v.nonneg _)
      calc (v (2 : ℂ) * v m * v t) ^ 2 ≤ (v m * v t) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (v.nonneg _) (v.nonneg _)) (v.nonneg _)) h0 2
        _ = v m ^ 2 * v t ^ 2 := by ring
    have hmaxpos : 0 < max (v a) (v b) := (zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    have habpos : 0 < v a * v b := mul_pos ((zero_lt_one.trans hM1).trans_le hMa) ((zero_lt_one.trans hM1).trans_le hMb)
    have hprod : max (v a) (v b) * max (v a * v b * v c) 1 < (v a * v b) ^ 2 := by
      rw [mul_max_of_nonneg _ _ hmaxpos.le, max_lt_iff]
      constructor
      · calc max (v a) (v b) * (v a * v b * v c) < max (v a) (v b) * (v a * v b * M) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcM habpos) hmaxpos
          _ = (M * max (v a) (v b)) * (v a * v b) := by ring
          _ = (v a * v b) ^ 2 := by rw [hMab, sq]
      · rw [mul_one]
        have h1 : max (v a) (v b) < v a * v b := by nlinarith
        have h2 : 1 < v a * v b := by nlinarith
        nlinarith
    have hsq : v (2 * m * t) ^ 2 < (v a * v b) ^ 2 :=
      hle2.trans_lt ((mul_le_mul hm2 ht2 (sq_nonneg _) hmaxpos.le).trans_lt hprod)
    nlinarith [v.nonneg (2 * m * t)]
  have hab_eq : a * b = ((A : ℂ) - 2 * m * t) - c * (a + b) := by linear_combination e2
  have hc_ab : v (c * (a + b)) < v a * v b := by
    rw [map_mul]
    have hmaxpos : 0 < max (v a) (v b) := (zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_left (Mist.Ultra.na a b) (v.nonneg c)).trans_lt
      ((mul_lt_mul_of_pos_right hcM hmaxpos).trans_eq hMab)
  have hA : v (A : ℂ) < v a * v b := (na_int A).trans_lt (by nlinarith)
  have hcontra : v (a * b) < v a * v b := by
    rw [hab_eq]
    exact (na_sub _ _).trans_lt (max_lt ((na_sub _ _).trans_lt (max_lt hA hmt)) hc_ab)
  rw [map_mul] at hcontra; exact lt_irrefl _ hcontra

lemma rho_ultra (P Q) : E.rho w (P+Q) ≤ max (E.rho w P) (E.rho w Q) :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_ultra E w P Q

end

lemma rho_triangle (P Q) : E.rho w (P+Q) ≤ E.rho w P + E.rho w Q :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_triangle E w P Q

lemma rho_add (P Q) : E.rho w (P+Q) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w P) (E.rho w Q) :=
  OAI.NumberTheory.RankCircuits.EC.Model.rho_add E w P Q

lemma rho_nsmul (n : ℕ) (P) :
    E.rho w (n • P) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w n * E.rho w P := by
  cases w with
  | inf => simp only [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf, rho_inf, map_nsmul]; exact norm_nsmul_le ..
  | fin => rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin,one_mul]; exact E.rho_nsmul_le ..

lemma rho_add_rules (P Q) :
    E.rho w (P+Q) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w (P+Q)) (E.rho w Q) ∧
    E.rho w Q ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w P) (E.rho w (P+Q)) :=
  ⟨OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add E .., by simpa using OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add E w (P+Q) (-Q), by simpa using OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add E w (-P) (P+Q)⟩

lemma rho_sub_rules (P Q) :
    E.rho w (P-Q) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w (P-Q)) (E.rho w Q) ∧
    E.rho w Q ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 * max (E.rho w P) (E.rho w (P-Q)) := by
  simpa only [sub_eq_add_neg,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg] using OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add_rules E w P (-Q)

variable [Mist.Ultra w.v]

lemma xy_int {P} (hp : E.rho w P = 1) :
    w.v (E.T.x P) ≤ 1 ∧ w.v (E.T.y P) ≤ 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.xy_int E w hp

lemma slope_exact {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) (hn : P+Q ≠ 0) :
    max 1 (w.v (E.T.slope P Q)) * E.rho w (P+Q) = 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.slope_exact E w hp hq hn

lemma xy_dist {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) :
    w.v (E.T.x P - E.T.x Q) ≤ E.rho w (P-Q) ∧
    w.v (E.T.y P - E.T.y Q) ≤ E.rho w (P-Q) :=
  OAI.NumberTheory.RankCircuits.EC.Model.xy_dist E w hp hq

lemma jac {P} (hp : E.rho w P = 1) :
    w.v (discriminant E.a E.b) ≤
      max (w.v (3*E.T.x P^2 + E.a)) (w.v (2*E.T.y P)) ^ 2 :=
  OAI.NumberTheory.RankCircuits.EC.Model.jac E w hp

omit [Mist.Ultra w.v] in
private lemma xy_lower_aux (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] {a : ℤ}
    {x y X Y m} (c : Slope a x y X (-Y) m)
    (hx : v x ≤ 1) (hX : v X ≤ 1) :
    max (v (3*x^2 + a)) (v (2*y)) ≤ max 1 (v m) * max (v (x-X)) (v (y-Y)) := by
  have i1 : 3*x^2 + a = m * (y-Y) + (2*x+X)*(x-X) := by linear_combination -c.dual
  have i2 : 2*y = m*(x-X)+(y-Y) := by linear_combination -c.slope
  have h2x : v (2 * x + X) ≤ 1 := by
    refine (Mist.Ultra.na _ _).trans (max_le ?_ hX)
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (by simpa using na_nat (v := v) 2)).trans hx
  have hM : 1 ≤ max 1 (v m) := le_max_left _ _
  have hm : v m ≤ max 1 (v m) := le_max_right _ _
  rw [i1, i2]
  refine max_le ((Mist.Ultra.na _ _).trans (max_le ?_ ?_)) ((Mist.Ultra.na _ _).trans (max_le ?_ ?_))
  · rw [map_mul]; exact mul_le_mul hm (le_max_right _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul]; exact mul_le_mul (h2x.trans hM) (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul]; exact mul_le_mul hm (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_right (v.nonneg _)) hM)

lemma xy_lower {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) :
    Real.sqrt (w.v (discriminant E.a E.b)) * E.rho w (P-Q) ≤
      max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)) :=
  OAI.NumberTheory.RankCircuits.EC.Model.xy_lower E w hp hq

end OAI_S2Pin.NumberTheory.RankCircuits.EC.Model

end
end
