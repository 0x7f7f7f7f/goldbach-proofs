import Mathlib
import Conjectures.Goldbach.Bsd386Dispersion.Volume122
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.GraphSupplement, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed to keep this proof compatible with other developments. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.Common
open CurveBSD.BSD.P7 CurveBSD.BSD.Speed

namespace DeltaShadowAngles
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSD.LocalValuation
section
noncomputable section
namespace CurveBSD.BSD
open IsDedekindDomain IsLocalRing WithZero
variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
namespace LocalFld
open Multiplicative
variable (p : ℕ) [Fact p.Prime]
end LocalFld
namespace FPlace
open NumberField
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)
open LocalFld
lemma intMap_quotient_surjective {I : Ideal (LocalInt v.Completion)} (hI : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk I).comp v.intMap) := by
  intro y
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨_,hx,x,rfl⟩ := v.denseRange_intMap.inter_open_nonempty _
    ((LocalInt.isOpen_ideal hI).preimage (continuous_id.sub (continuous_const (y := y))))
    ⟨y,by change y - y ∈ I; simp⟩
  exact ⟨x,Ideal.Quotient.eq.mpr hx⟩
end FPlace
end CurveBSD.BSD
end
end
-- BSD.Tensor
section
noncomputable section
namespace CurveBSD.BSD
variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace Place
section WeakApproximation
open NumberField
end WeakApproximation
open scoped TensorProduct
variable {v : Place K}
namespace IsCompletionTower
variable {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
end IsCompletionTower
variable {I : Type*} (w : I → Place L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)
end Place
open scoped TensorProduct
namespace FPlace
variable {v : FPlace K} {I : Type*} (w : I → FPlace L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)
lemma tensorEquiv_tmul (x : v.Completion) (y : L) (i : I) :
    CurveBSD.BSD.FPlace.tensorEquiv w h hinj hsur (x ⊗ₜ[K] y) i =
      algebraMap v.Completion _ x * algebraMap L _ y :=
  (h i).tensorMap_tmul x y
end FPlace
namespace IPlace
variable {v : IPlace K} {I : Type*} (w : I → IPlace L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)
end IPlace
end CurveBSD.BSD
end
end
-- BSD.Speed.Speed
section
open Filter
namespace CurveBSD
section
open Filter Real Topology Asymptotics
namespace BSD.Speed
open CurveBSD.BSD.Speed
variable {ι : Type*} {l : Filter ι}
variable (S : Scale l) {f g : ι → ℝ} {a b c d : ℝ}
namespace Rate
variable {S}
variable (S)
lemma big (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLE a b c d) : f =O[l] g := by
  rcases h with h | ⟨rfl,h⟩
  · exact (hf.little S hg (.inl h)).isBigO
  rcases h.lt_or_eq with h | rfl
  · exact (hf.little S hg (.inr ⟨rfl,h⟩)).isBigO
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine isBigO_iff.mpr ⟨exp (C+D), ?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [norm_of_nonneg hi.1.le, norm_of_nonneg hj.1.le,
    ← log_le_log_iff hi.1 (mul_pos (exp_pos _) hj.1),
    log_mul (exp_pos _).ne' hj.1.ne', log_exp]
  linarith only [(abs_le.mp hi.2).2, (abs_le.mp hj.2).1]
variable {S}
lemma add (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLE c d a b) :
    Rate S (fun i => f i + g i) a b := by
  obtain ⟨C,hC,h⟩ := (big S hg hf h).exists_pos
  obtain ⟨D,hD⟩ := hf
  refine ⟨D + log (1+C), ?_⟩
  have hp : 0 < 1+C := by positivity
  filter_upwards [h.bound,hD,hg.pos S] with i hi hj hk
  rw [norm_of_nonneg hk.le, norm_of_nonneg hj.1.le] at hi
  refine ⟨add_pos hj.1 hk, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [(abs_le.mp hj.2).1, log_nonneg (show 1 ≤ 1+C by linarith),
      log_le_log hj.1 (le_add_of_nonneg_right hk.le)]
  have hi' := log_le_log (add_pos hj.1 hk) (show f i + g i ≤ (1+C) * f i by linarith)
  rw [log_mul hp.ne' hj.1.ne'] at hi'
  linarith only [hi', (abs_le.mp hj.2).2]
end Rate
end BSD.Speed
end
end CurveBSD
end
-- BSD.P7.Plan
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7
open NumberField
open Filter Topology Arch
namespace Plan
variable (p : Plan)
variable (n : ℕ)
lemma log_le : Real.log (p.X n) ≤ Real.log p.q * p.B n := by
  rw [← CurveBSD.BSD.P7.Plan.score_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (p.score_le n) p.log_pos.le
end Plan
end CurveBSD.BSD.P7
end
end

end DeltaShadowAngles
