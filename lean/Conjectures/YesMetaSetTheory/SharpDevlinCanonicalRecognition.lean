import Conjectures.YesMetaSetTheory.SharpDevlinCanonicalTermModel.DevlinCanonicalCodedModel
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth
import Conjectures.YesMetaSetTheory.SharpDevlinCanonicalRecognition.DevlinCanonicalRecognition

theorem Conjectures.YesMetaSetTheory.SharpDevlinCanonicalRecognition :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Name := fun X : M.Domain => {x : M.Domain // M.mem x X}
  let Term := YesMetaZFC.SetTheory.Definitional.Project.Term
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {a ω θ₀ κ θ B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff real : M.Domain}
    (ha : M.IsOrdinal a) (layer : YesMetaZFC.SetTheory.InnerModel.Jh_value_d a X)
    (hw : M.IsOmega ω) (std : YesMetaZFC.SetTheory.Internal.Omega_std_d ω)
    (empty : ∀ x, ¬ M.mem x B) (cover : M.MemberSubset ω θ₀)
    (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
    (en : M.IsSetFunctionFromTo I E θ₀ H) (inc : M.IsIncreasingOrdinalSequence I E θ₀)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D K)
    (HX : M.MemberSubset H X) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ)
    (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
    (code : YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H real),
    ∃ qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B θ T Δ),
      YesMetaZFC.SetTheory.Extensional qM.model ∧
      ∃ o p B₀ V W F Eq MemRows, ∃ row,
        YesMetaZFC.SetTheory.Internal.Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ V W F Eq MemRows row ∧
        ∃ X' R' c' g, ∃ repr : qM.model.Domain → Name X',
        ∃ model : YesMetaZFC.SetTheory.Internal.Smdl_d I c' X' R',
          let N := YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R') model.2.1
          (Function.Injective repr ∧ Function.Surjective repr) ∧
          (∀ x y, qM.model.mem x y ↔ entry (repr x).val (repr y).val R') ∧
          (∀ i : Name θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
          (∃ inside : M.MemberSubset θ X',
            (∀ i : Name θ, N.IsOrdinal ⟨i.val, inside i.val i.property⟩) ∧
            (∀ i j : Name θ, M.mem i.val j.val ↔ entry i.val j.val R') ∧
            (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n),
              φ.FreeClosed → ∀ b : Fin n → Name θ,
              (∀ i j, i < j → M.mem (b i).val (b j).val) →
              ∀ z : Name X', YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω real φ ↔
                YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
                  YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
                  (⟨fun i => ⟨(b i).val, inside _ (b i).property⟩, fun _ => z⟩ : YesMetaZFC.SetTheory.Env N n) φ)) ∧
          (∀ (hn : Nonempty (Name X)) (s : YesMetaZFC.SetTheory.Definitional.Project.Sentence),
            (YesMetaZFC.SetTheory.InnerModel.rt_model_l X hn).SatisfiesSentence s ↔ N.SatisfiesSentence s) ∧
          YesMetaZFC.SetTheory.InnerModel.Fn0_d F X' g ∧
          (∀ a s, row a s → entry a.val (repr (qM.term s)).val g) ∧
          (∀ x, M.mem x X' → ∃ a, entry a x g) ∧
          (∀ a b x y, entry a x g → entry b y g → (entry x y R' ↔ entry a b MemRows)) ∧
          (YesMetaZFC.SetTheory.Wf_rel_d X' R' ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
          (∀ {n} (ρ : YesMetaZFC.SetTheory.Env M n) (x r : Term n), x.eval ρ = X' → r.eval ρ = R' →
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
              (YesMetaZFC.SetTheory.wf_rel_pi_m x r) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
            (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
              (YesMetaZFC.SetTheory.wf_rank_sigma_m x r) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
            ((∃ b f, YesMetaZFC.SetTheory.Wf_rank0_d X' R' b f) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows)) := by
  intro M Z
  dsimp only
  intro a ω θ₀ κ θ B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff real
  intro ha layer hw std empty cover ord oθ en inc src weak HX κX cap family bp ind code
  obtain ⟨qM, ext, o, p, B₀, V, W, F, Eq, MemRows, row, rows,
    X', R', c', g, repr, model, bij, mem, names, named, sentences, gf, read, onto, edges, wf, rank⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_em_canonical_jensen_recognition_l Z
      ha layer hw std empty cover ord oθ en inc src weak HX κX cap family bp ind code
  exact ⟨qM, ext, o, p, B₀, V, W, F, Eq, MemRows, row, rows, X', R', c', g, repr, model,
    bij, mem, names, ⟨named.inside, named.ordinal, named.order, named.truth⟩,
    sentences, gf, read, onto, edges, wf, rank⟩
