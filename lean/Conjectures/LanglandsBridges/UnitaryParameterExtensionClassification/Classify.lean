import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.SSRed
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.RedSS
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Extension
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Regularity
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.PairNecessary
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.PairExists
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Unique
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Stabilizer

noncomputable section
open scoped Classical
namespace UPEC

theorem classify {Γ ι K k : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [TopologicalSpace k] [IsTopologicalRing k]
    {H : Subgroup Γ} {s : Γ} {τ : H →* H} {u : H} {I : ι → Subgroup Γ}
    {n : ℕ} {r : H →* Mat k n}
    (d : IndexData H s τ u) (ho : IsOpen (H : Set Γ))
    (hi : Set.Finite {i : ι | ¬ (I i ≤ H)})
    (hc : ∀ i j : Fin n, Continuous (fun h : H => r h i j))
    (hf : ∃ L : Subalgebra K k, FiniteDimensional K L ∧
      ∀ (h : H) (i j : Fin n), r h i j ∈ L)
    (hram : Set.Finite {i : ι | ∃ h : H, (h : Γ) ∈ I i ∧ r h ≠ 1}) :
    (∀ P, Param K I r P → SS r ∧ ∀ Q, Param K I r Q → (Inter H P Q).Nonempty) ∧
    (SS r → ((∃ P, Param K I r P) ↔ Balance τ u r (eps k n))) ∧
    (∀ P, Param K I r P → ((Inter H P P).Finite ↔ Elliptic τ u r (eps k n))) := by
  have ht := d.twist
  have he := eps_sq k n
  refine ⟨?_, ?_, ?_⟩
  · intro P hp
    refine ⟨ss_of_red r hp.1, ?_⟩
    intro Q hq
    rw [inter_eq_isom d hp.alg hq.alg]
    exact isom_of_pair ht he (hp.alg.extData d).pair (hq.alg.extData d).pair
  · intro hs
    constructor
    · rintro ⟨P, hp⟩
      exact balance_of_sign ht he hs ⟨_, (hp.alg.extData d).pair⟩
    · intro hbal
      obtain ⟨B, hb⟩ := sign_of_balance ht he hs hbal
      obtain ⟨P, hp⟩ := exists_paramAlg d (ExtData.of_pair hb)
      exact ⟨P, hp.toParam d (red_of_ss r hs) ho hi hc hf hram⟩
  · intro P hp
    rw [inter_eq_isom d hp.alg hp.alg]
    exact finite_iff_elliptic ht he (ss_of_red r hp.1) (hp.alg.extData d).pair

end UPEC
