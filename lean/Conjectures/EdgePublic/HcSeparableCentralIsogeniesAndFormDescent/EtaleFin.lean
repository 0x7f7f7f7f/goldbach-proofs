import Mathlib

namespace IsoDesc

theorem etalefin : (∀ (F B:Type) [Field F] [CommRing B] [Algebra F B] [Algebra.Etale F B],
 Module.Finite F B ∧ Algebra.Smooth F B ∧
 ∀ (K:Type) [Field K] [Algebra F K],Finite (B →ₐ[F] K)) := by
  intro F B _ _ _ _
  have hf : Module.Finite F B := Algebra.FormallyUnramified.finite_of_free F B
  exact ⟨hf, inferInstance, fun _ _ _ => inferInstance⟩

end IsoDesc
