import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection.CoverCountablePositiveRootPredicateWitnesses

theorem Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Matrix := fun {m : Nat} =>
    (.conj (YesMetaZFC.SetTheory.InnerModel.pr_base_m (.mem (.bound 1) .newest)) (.mem .newest .newest) : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (m + 1 + 1))
  ∀ {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a W Y' : M.Domain}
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
    (transC' : M.TransitiveSet C') (theory' : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω C' R')
    (hW : M.mem W C')
    (targetClosed : YesMetaZFC.SetTheory.InnerModel.Ra_closed_d A' Y')
    (targetInitial : M.MemberSubset Y' C')
    (hWY : M.mem W Y')
    {m : Nat} (η : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := B) pred.1.2.1) m)
    (η' : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Row (η.bound j).val (η'.bound j).val π)
    (bounded : ∀ (dC' : M.MemberSubset D C') (x : M.Domain) (hx : M.mem x D),
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE Matrix) →
      ∃ (y : M.Domain) (hy : M.mem y W),
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
          ((η'.push ⟨x, dC' x hx⟩).push ⟨y, transC' W hW y hy⟩)
            Matrix),
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
      Row a a' σ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω L' a' ∧ Row a U F ∧ Row a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Row T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Row x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE Matrix)) ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo I e D κ ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
        Row x z e ∧
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE Matrix)) ∧
      (∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Row w w' π ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩)
            Matrix ∧
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩)
            Matrix ∧
          M.mem z ω ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω code z ∧
          M.IsSetFunctionFromTo I f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace I E ω C' ∧ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω H' code f ∧
          ∃ zTruth : M.Domain, Row x zTruth e) ∧
      ∃ Vslice, M.mem Vslice C' ∧ M.MemberSubset Vslice W ∧
        (∀ y, M.mem y Vslice ↔ M.mem y W ∧ M.mem y A') ∧
        ∃ WitnessRelation WitnessFunction,
        M.mem WitnessRelation C' ∧ M.IsSetRelation I WitnessRelation ∧
        (∀ x y, Row x y WitnessRelation ↔
          ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
            YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
              ((η'.push ⟨x, hxC'⟩).push
                ⟨y, transC' W hW y hy⟩) Matrix) ∧
        M.mem WitnessFunction C' ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d T W WitnessFunction ∧
        (∀ x, M.mem x T → ∃ y, M.mem y W ∧ Row x y WitnessFunction) ∧
        ∀ x y, Row x y WitnessFunction →
          ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
            YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
              ((η'.push ⟨x, hxC'⟩).push
                ⟨y, transC' W hW y hy⟩) Matrix := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_positive_degree_reduct_predicate_witness_collection_l
