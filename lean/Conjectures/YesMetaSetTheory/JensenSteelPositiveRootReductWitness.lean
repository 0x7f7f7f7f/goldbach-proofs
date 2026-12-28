import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootReductWitness.CoverCountablePositiveRootReductWitness

theorem Conjectures.YesMetaSetTheory.JensenSteelPositiveRootReductWitness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ C R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ C' R')
    (mc : YesMetaZFC.SetTheory.Internal.Smem_d I c C R) (mc' : YesMetaZFC.SetTheory.Internal.Smem_d I c' C' R')
    (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c c' C C' π) (critical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I C π κ κ')
    (pred : YesMetaZFC.SetTheory.Internal.Spred_d I H C A B) (pred' : YesMetaZFC.SetTheory.Internal.Spred_d I H' C' A' B')
    (lift : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C)
    (stage : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d Kp ω A α H C ρ p β Y Q d S)
    (closed : YesMetaZFC.SetTheory.InnerModel.Ra_closed_d Q Y) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω H C ρ)
    (pC : M.mem p C) (generated : YesMetaZFC.SetTheory.InnerModel.Ra_r1_gen_d Kp ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KO O V) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ KO' O' V')
    (mo : YesMetaZFC.SetTheory.Internal.Smem_d I b O V) (mo' : YesMetaZFC.SetTheory.Internal.Smem_d I b' O' V')
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' O O' σ) (κfixed : Row κ κ σ)
    (low : ∀ x, M.mem x κ → Row x x σ)
    (length : Row L L' σ) (extender : Row F F' σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ C O) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ C' O')
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L O F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D) (support : YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L a)
    (supportFn : YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a)
    {m : Nat} {ψ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (m + 2)}
    (hψ : YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d ψ) (cψ : ψ.FreeClosed)
    (cφ : (YesMetaZFC.SetTheory.Definitional.Formula.existsE ψ).FreeClosed)
    (η : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := B) pred.1.2.1) m)
    (η' : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Row (η.bound j).val (η'.bound j).val π),
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T,
      Row a a' σ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L' a' ∧ Row a U F ∧ Row a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Row T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Row x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ)) ∧
      ∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Row w w' π ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) ψ ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) ψ ∧
          M.mem z ω ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω code z ∧
          M.IsSetFunctionFromTo I f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace I E ω C' ∧ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω H' code f := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_positive_degree_reduct_witness_l
