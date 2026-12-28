import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalIntegralDisks
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalGridExclusion
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! Reduction to words, retaining exact pairings with the twisted traces. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ} {M b : ℕ}
open HeckeResearch.Readings.Word

def readPlus (x : Canvas p (size m) M) : Plus m → W p M
  | none => x.2
  | some a => x.1 ((index m).symm a)

def packPlus : Canvas p (size m) M →ₗ[W p M] Front p (size m+1) M where
  toFun x := readPlus x ∘ augIndex m
  map_add' x y := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply]
    cases augIndex m i <;> rfl
  map_smul' c x := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,RingHom.id_apply]
    cases augIndex m i <;> rfl

def spare (p m M : ℕ) [Fact p.Prime] (g : GQ) : W p M :=
  PadicInt.toZModPow M (epsZ p g ^ weight m)

namespace Sinks
variable (A : Sinks ρ B m) (hr : rich ρ B) (hm : 2 ≤ m) (hb : b ≤ M)

def panel (hm : 2 ≤ m) (hb : b ≤ M) (g : GQ) : Panel p (size m) M b where
  col := shrink M (index m) (A.col hr g)
  row := shrink M (index m) (A.left hm g)
  retraction := by rw [shrink_dot,A.left_apply,map_one]
  fit := hb

lemma pack_panel (g : GQ) :
    packPlus (m:=m) ((A.panel hr hm hb g).col,spare p m M g) =
    shrink M (augIndex m) (A.wholeCol hr g) := by
  funext i
  change readPlus ((A.panel hr hm hb g).col,spare p m M g) (augIndex m i) =
    PadicInt.toZModPow M (A.wholeCol hr g (augIndex m i))
  cases augIndex m i with
  | none => rfl
  | some a => simp [readPlus,panel,shrink,wholeCol]

def marked (i : Fin (size m)) {h : GQ}
    (he : label hr 30 (coarse B t m) h =
      label hr 30 (coarse B t m) (A.whereAt (index m i))) (M : ℕ) : Row p M i where
  v := shrink M (index m) (A.row (index m i).1 h)
  parity := shrink_parity _ _ _ (A.row_parity _ he)

lemma marked_apply (i : Fin (size m)) {h : GQ}
    (he : label hr 30 (coarse B t m) h =
      label hr 30 (coarse B t m) (A.whereAt (index m i))) (g : GQ) :
    (A.marked hr i he M).v ⬝ᵥ (A.panel hr hm hb g).col =
      PadicInt.toZModPow M (coeffZ hr (deg (index m i).1) (twist (index m i).1) (g*h)) := by
  rw [marked,panel]
  dsimp only
  rw [shrink_dot,pair]

lemma total_apply (a : Fin m → ℤ) (g h : GQ) :
    shrink M (index m) (A.combine a h) ⬝ᵥ (A.panel hr hm hb g).col =
    ∑ j, (a j:W p M) * PadicInt.toZModPow M (coeffZ hr (deg j) (twist j) (g*h)) := by
  rw [panel]
  dsimp only
  rw [shrink_dot,combine_apply,map_sum]
  simp only [map_mul,map_intCast]

end Sinks

end
end HeckeResearch.Sampling
end

section
/-! The decoder on finite words has the prescribed image on every color. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ} {M b : ℕ}
open HeckeResearch.Readings.Word

namespace SamplingFamily
variable (T : SamplingFamily ρ B t m) (hr : rich ρ B) (hm : 2 ≤ m) (hb : b ≤ M)

def decoder (M : ℕ) : Canvas p (size m) M →ₗ[W p M] Front p (size m+1) M where
  toFun x i := shrink M (augIndex m) (T.src.dual (augIndex m i)) ⬝ᵥ packPlus x
  map_add' x y := by
    funext i
    simp only [map_add,dotProduct_add,Pi.add_apply]
  map_smul' c x := by
    funext i
    simp only [map_smul,dotProduct_smul,Pi.smul_apply,RingHom.id_apply]

lemma eval_decoder (g : Kernel 30) :
    T.decoder M ((T.panel hr hm hb g).col,spare p m M g) =
    (p:W p M)^(jointLoss B t m) • shrink M (augIndex m) (T.src.weights g) := by
  funext i
  change shrink M (augIndex m) (T.src.dual (augIndex m i)) ⬝ᵥ
    packPlus ((T.panel hr hm hb g).col,spare p m M g) = _
  rw [Sinks.pack_panel,shrink_dot,decode,map_mul,map_pow,map_natCast]
  rfl

include hr hm hb in
lemma covers (i : Fin (size m + 1)) :
    ∃ x, T.decoder M x = Pi.single i ((p:W p M)^(jointLoss B t m)) := by
  let g := T.src.atPoint (augIndex m i)
  refine ⟨((T.panel hr hm hb g).col,spare p m M g),?_⟩
  rw [eval_decoder]
  funext j
  by_cases e : j=i <;> simp [g,shrink,Sampler.chosen,e]

variable {Y : Type}

def reader (hm : 2 ≤ m) (hfit : jointLoss B t m + b ≤ M)
    (s : Fin (size m+1) × Y → Kernel 30)
    (he : ∀ y, label hr 30 (coarse B t m) (s y) =
      label hr 30 (coarse B t m) (T.src.atPoint (augIndex m y.1))) :
    Reader (fun y => T.panel hr hm (Nat.le_of_add_left_le hfit) (s y))
      (fun y => spare p m M (s y)) (jointLoss B t m) where
  A := T.decoder M
  k y := shrink M (augIndex m) (T.src.weights (s y))
  fit := hfit
  covers := T.covers hr hm (Nat.le_of_add_left_le hfit)
  aug y := T.eval_decoder hr hm _ (s y)
  parity y := shrink_parity _ _ _ (T.src_parity hr (he y))

end SamplingFamily

end
end HeckeResearch.Sampling
end
