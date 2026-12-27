import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRootReadback
import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableQueryPool
import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableSlotNumbering
import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableAtomEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableEnumeratedRoots

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    (CM : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let m := M.mem
  let e := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let edges (E₀ E₁ A G x₀ x₁ x₂ : M.Domain) (v : Fin 26 → M.Domain) :=
    (∃ i, e x₀ i E₀ ∧ e i (v 3) A ∧ e i (v 12) G) ∧
    (∃ i, e x₁ i E₀ ∧ e i (v 4) A ∧ e i (v 14) G) ∧
    (∃ i, e x₂ i E₁ ∧ e i (v 5) A ∧ e i (v 16) G)
  ∀ {ω Hull N V V₀ δ P P' π L K K' S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H
      c R R₀ R₁ R₂ W : M.Domain}
    (hw : M.IsOmega ω) (hull : M.TransitiveSet Hull) (small : M.CardinalLessOrEqual I Hull ω)
    (root₀ : m X₀ Hull) (root₁ : m X₁ Hull)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (mem : YesMetaZFC.SetTheory.Internal.Smem_d I c N R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω N R)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (rank : YesMetaZFC.SetTheory.V_d I δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : e ω ω π) (fixed : ∀ i, m i ω → e i i π) (imageK : e K K' π)
    (spaces : ∀ n, m n ω → ∃ D, m D N ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d K n D)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S)
    (fA : fn ω S A) (fB : fn ω C B) (fG : fn ω U G)
    (hits : ∀ i a T, e i a A → e i T B → ∃ T', e T T' π ∧ m a T')
    (index₀ : fn X₀ ω E₀) (index₁ : fn X₁ ω E₁)
    (types₀ : ∀ x i T h, e x i E₀ → e i T B → e i h G → ∃ D, fn D Y₀ h ∧ M.MemberSubset T D)
    (types₁ : ∀ x i T h, e x i E₁ → e i T B → e i h G → ∃ D, fn D Y₁ h ∧ M.MemberSubset T D)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, m x H → ∀ i k a b h e',
      e x i E₀ → e x k E₁ → e i a A → e k b A → e i h G → e k e' G → a = b ∧ h = e')
    (atomTypes₀ : ∀ x i h, e x i E₀ → e i h G → m h N ∧ ∃ D, fn D R₀ h)
    (atomTypes₁ : ∀ x i h, e x i E₀ → e i h G → m h N ∧ ∃ D, fn D R₁ h)
    (atomTypes₂ : ∀ x, m x H → ∀ i h, e x i E₁ → e i h G → m h N ∧ ∃ D, fn D R₂ h)
    (r₀N : m R₀ N) (r₁N : m R₁ N) (r₂N : m R₂ N) (wN : m W N),
    ∃ f g j₀ j₁, M.IsSetInjectionFromTo I f ω L ∧ m g N ∧ fn ω K g ∧
      (∀ i k x y s t, e i x f → e k y f → e i s g → e k t g → m x y → m s t) ∧
      fn X₀ Y₀ j₀ ∧ fn X₁ Y₁ j₁ ∧
      (∀ x, m x H → ∀ y, e x y j₀ ↔ e x y j₁) ∧
      ∀ x₀ x₁ x₂, m x₀ X₀ → m x₁ X₀ → m x₂ H → ∀ a F x,
        e x₀ a j₀ → e x₁ F j₀ → e x₂ x j₁ → fn R₀ W F →
        ∃ v : Fin 26 → M.Domain, ∃ w : Fin 8 → M.Domain, ∃ T,
          edges E₀ E₁ A G x₀ x₁ x₂ v ∧
          YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_record_d ω L K K' π v w ∧
          e x₂ x j₀ ∧ e a T F ∧
          (m x T ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_upper_d K' v w) := by
  intro M Z CM
  dsimp only
  intro ω Hull N V V₀ δ P P' π L K K' S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H c R R₀ R₁ R₂ W
  intro hw hull small root₀ root₁ tN tV mem theory emb rud closed rank limit power ωL low upper
  intro fixedω fixed imageK spaces supports fA fB fG hits index₀ index₁ types₀ types₁ overlap₀ overlap₁
  intro sameRows atomTypes₀ atomTypes₁ atomTypes₂ r₀N r₁N r₂N wN
  obtain ⟨f, g, j₀, j₁, ff, gN, fg, order, left, right, agree, read⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_enumerated_roots_l Z CM
      hw hull small root₀ root₁ tN tV mem theory emb rud closed rank limit power ωL low upper
      fixedω fixed imageK spaces supports fA fB fG hits index₀ index₁ types₀ types₁ overlap₀ overlap₁
      sameRows atomTypes₀ atomTypes₁ atomTypes₂ r₀N r₁N r₂N wN
  refine ⟨f, g, j₀, j₁, ff, gN, fg, order, left, right, agree, ?_⟩
  intro x₀ x₁ x₂ hx₀ hx₁ hx₂ a F x read₀ read₁ read₂ family
  obtain ⟨v, w, T, atom, record, both, component, correct⟩ :=
    read x₀ x₁ x₂ hx₀ hx₁ hx₂ a F x read₀ read₁ read₂ family
  exact ⟨v, w, T, ⟨atom.support, atom.family, atom.subset⟩, record, both, component, correct⟩
