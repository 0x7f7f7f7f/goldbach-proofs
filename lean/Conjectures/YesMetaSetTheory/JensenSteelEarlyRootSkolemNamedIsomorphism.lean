import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolemAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameIsomorphism
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameWitness

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let finiteFn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let skolemGraph (D A X L u a i f : M.Domain) : Prop :=
    finiteFn D X f ∧
      ∀ s x, entry s x f ↔ M.mem s D ∧ M.mem x X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x
  let namedValue (ω κ ℓ X A L u q H : M.Domain) : Prop :=
    ∃ n, M.mem n ω ∧ ∃ D v f a, M.mem a X ∧ ∃ i, M.mem i X ∧
      finiteFn n ℓ v ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧
      skolemGraph D A X L u a i f ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q v f H
  let pairedName (ω κ ℓ X Y A B L P u u' q q' π σ H H' : M.Domain) : Prop :=
    ∃ n, M.mem n ω ∧ ∃ D v v' f g a a' i i', finiteFn n ℓ v ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧
      entry v v' σ ∧ entry a a' π ∧ entry i i' π ∧
      skolemGraph D A X L u a i f ∧ skolemGraph D B Y P u' a' i' g ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_rep_d π D Y f g ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q v f H ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' v' g H'
  (∀ {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
        ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W cC J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W' cC'
        A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ : M.Domain}
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
      (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
      (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X π κ κ')
      (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
      (κfixed : entry κ κ σ) (low : ∀ x, M.mem x κ → entry x x σ)
      (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
      (length : entry ℓ ℓ' σ) (fF : entry F F' σ)
      (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
      (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ S₀ q C W)
      (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀') (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
      (ambient : YesMetaZFC.SetTheory.Internal.Smdl_d I cC C W) (ambient' : YesMetaZFC.SetTheory.Internal.Smdl_d I cC' C' W')
      (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y)
      (og : M.IsOrdinal γ) (hl : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
      (od : M.IsOrdinal δ) (hp : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d B δ Y P)
      (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d₀ Y B S₁)
      (skolem : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c₀ R₀ d₀ S₁ π sx.1 sy.1)
      (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c₀ X ρ) (lt : M.mem κ ρ)
      (uu : entry u₀ u₁ π) (nonempty : ∃ H, namedValue ω κ ℓ X A L u₀ q H),
      ∃ U U' B₀ B₁ V V' k,
        YesMetaZFC.SetTheory.Internal.Ssub_d I cC B₀ C W U V ∧ YesMetaZFC.SetTheory.Internal.Ssub_d I cC' B₁ C' W' U' V' ∧
        M.IsSetBijectionFromTo I k U U' ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω B₀ B₁ U U' k ∧
        (∀ H, M.mem H U ↔ namedValue ω κ ℓ X A L u₀ q H) ∧
        (∀ H H', entry H H' k ↔ M.mem H U ∧
          pairedName ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')) ∧
  (∀ {ω κ ℓ X Y A B L P u₀ u₁ q q' π σ U U' c d R S e E E' n F r o i s f g : M.Domain}
      (src : YesMetaZFC.SetTheory.Internal.Smdl_d I c U R) (dst : YesMetaZFC.SetTheory.Internal.Smdl_d I d U' S)
      (bij : M.IsSetBijectionFromTo I e U U') (transfer : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d U U' e)
      (rows : ∀ H H', entry H H' e ↔ M.mem H U ∧
        pairedName ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
      (program : YesMetaZFC.SetTheory.Internal.Sfm_d I ω n F) (instruction : entry r o F) (existsOp : YesMetaZFC.SetTheory.Internal.Sop_d I 3 o i s)
      (hE : M.IsFunctionSpace I E ω U) (hE' : M.IsFunctionSpace I E' ω U')
      (hf : M.mem f E) (hg : M.mem g E') (assign : YesMetaZFC.SetTheory.Internal.Smap_assign_d I ω e f g)
      (truth : YesMetaZFC.SetTheory.Internal.Ssat_d I U' S E' F n r g),
      ∃ x y f' g', M.mem x U ∧ M.mem y U' ∧ entry x y e ∧
        pairedName ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y ∧
        YesMetaZFC.SetTheory.Internal.Senv_update_d I f i x f' ∧ YesMetaZFC.SetTheory.Internal.Senv_update_d I g i y g' ∧ YesMetaZFC.SetTheory.Internal.Smap_assign_d I ω e f' g' ∧
        YesMetaZFC.SetTheory.Internal.Ssat_d I U R E F n s f' ∧ YesMetaZFC.SetTheory.Internal.Ssat_d I U' S E' F n s g') := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
    intro ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W cC J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W' cC'
    intro A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁
    intro source target mx my root crit owner owner' mn mn' map κfixed low agree agree' length fF
    intro family family' system limit system' limit' ambient ambient' oa hx ob hy og hl od hp sx sy skolem projectum lt uu nonempty
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_named_iso_l
      Z source target mx my root crit owner owner' mn mn' map κfixed low agree agree' length fF
      family family' system limit system' limit' ambient ambient' oa hx ob hy og hl od hp sx sy skolem projectum lt uu nonempty
  · intro ω κ ℓ X Y A B L P u₀ u₁ q q' π σ U U' c d R S e E E' n F r o i s f g
    intro src dst bij transfer rows program instruction existsOp hE hE' hf hg assign truth
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_named_witness_l
      Z src dst bij transfer rows program instruction existsOp hE hE' hf hg assign truth
