import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.Model.SetTheory.Internal.Theory
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootJointSkolemWitness.CoverEarlyRootJointSkolemWitness

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootJointSkolemWitness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W q'
      A B α γ L P c₀ R₀ ρ u₀ u₁ H H'
      U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X π κ κ')
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
    (κfixed : Row κ κ σ) (low : ∀ x, M.mem x κ → Row x x σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
    (length : Row ℓ ℓ' σ) (fF : Row F F' σ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X) (og : M.IsOrdinal γ)
    (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Row u₀ u₁ π)
    (left : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_match_d Kp ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (src : YesMetaZFC.SetTheory.Internal.Smdl_d I cu U RU) (dst : YesMetaZFC.SetTheory.Internal.Smdl_d I cu' U' SU)
    (bij : M.IsSetBijectionFromTo I e U U') (transfer : YesMetaZFC.SetTheory.Internal.Smap_d I ω cu cu' U U' e)
    (program : YesMetaZFC.SetTheory.Internal.Sfm_d I ω ν Fₚ) (instruction : Row r₀ o Fₚ)
    (existsOp : YesMetaZFC.SetTheory.Internal.Sop_d I 3 o i s)
    (hE : M.IsFunctionSpace I E₀ ω U) (hE' : M.IsFunctionSpace I E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : YesMetaZFC.SetTheory.Internal.Smap_assign_d I ω e f₀ g₀)
    (truth : YesMetaZFC.SetTheory.Internal.Ssat_d I U' SU E₁ Fₚ ν r₀ g₀)
    (witnessPull : ∀ y g₁, M.mem y U' → YesMetaZFC.SetTheory.Internal.Senv_update_d I g₀ i y g₁ →
      YesMetaZFC.SetTheory.Internal.Ssat_d I U' SU E₁ Fₚ ν s g₁ →
      ∃ x, M.mem x U ∧ Row x y e ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_match_d Kp ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y),
    (∃ m n av bv av' bv' f g f' g',
      ∃ l v v' Q r t Uq Vq k h₀ k' h₀',
      M.mem l ω ∧ M.mem v J ∧ Row v v' σ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω ℓ' v' ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ l Q ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d m l r ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n l t ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d l ℓ v ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d l ℓ' v' ∧
      YesMetaZFC.SetTheory.InnerModel.Cp0_d m l ℓ r v av ∧ YesMetaZFC.SetTheory.InnerModel.Cp0_d n l ℓ t v bv ∧
      YesMetaZFC.SetTheory.InnerModel.Cp0_d m l ℓ' r v' av' ∧ YesMetaZFC.SetTheory.InnerModel.Cp0_d n l ℓ' t v' bv' ∧
      Row v Uq F ∧ Row v' Vq F' ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ X m l r f k ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ X n l t g h₀ ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ Y m l r f' k' ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ Y n l t g' h₀' ∧
      (YesMetaZFC.SetTheory.Internal.Rp_eq_d X Uq k h₀ ↔ YesMetaZFC.SetTheory.Internal.Rp_eq_d Y Vq k' h₀') ∧
      (YesMetaZFC.SetTheory.Internal.Rp_rel_d I X Uq R k h₀ ↔ YesMetaZFC.SetTheory.Internal.Rp_rel_d I Y Vq S k' h₀') ∧
      ∃ G G' oq oq' pq pq' Cq Cq' Wq Wq' H₀ P₀ H₁ P₁,
        YesMetaZFC.SetTheory.Internal.Rp_model_d I Q X Uq R oq G pq Cq Wq ∧
        YesMetaZFC.SetTheory.Internal.Rp_model_d I Q Y Vq S oq' G' pq' Cq' Wq' ∧
        Row k H₀ pq ∧ Row h₀ P₀ pq ∧
        Row k' H₁ pq' ∧ Row h₀' P₁ pq' ∧
        (H₀ = P₀ ↔ H₁ = P₁) ∧ (Row H₀ P₀ Wq ↔ Row H₁ P₁ Wq')) ∧
    ∃ x y f₁ g₁,
      M.mem x U ∧ M.mem y U' ∧ Row x y e ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_match_d Kp ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y ∧
      YesMetaZFC.SetTheory.Internal.Senv_update_d I f₀ i x f₁ ∧ YesMetaZFC.SetTheory.Internal.Senv_update_d I g₀ i y g₁ ∧
      YesMetaZFC.SetTheory.Internal.Smap_assign_d I ω e f₁ g₁ ∧
      YesMetaZFC.SetTheory.Internal.Ssat_d I U RU E₀ Fₚ ν s f₁ ∧ YesMetaZFC.SetTheory.Internal.Ssat_d I U' SU E₁ Fₚ ν s g₁ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_early_root_joint_skolem_witness_l
