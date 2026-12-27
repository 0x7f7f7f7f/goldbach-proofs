import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolemAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindex
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexTruth
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexQuotient
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexValues

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let finiteFn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let skolemGraph (D A X L u₀ a i f : M.Domain) : Prop :=
    finiteFn D X f ∧
      ∀ s x, entry s x f ↔ M.mem s D ∧ M.mem x X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u₀ a i s x
  (∀ {ω κ K K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
        ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ a₁ a₂ a₁' a₂'
        A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' : M.Domain}
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
      (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
      (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
      (κfixed : entry κ κ σ) (low : ∀ x, M.mem x κ → entry x x σ)
      (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
      (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
      (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
      (length : entry ℓ ℓ' σ) (fF : entry F F' σ)
      (a₁J : M.mem a₁ J) (a₂J : M.mem a₂ J) (a₁σ : entry a₁ a₁' σ) (a₂σ : entry a₂ a₂' σ)
      (hm : M.mem m ω) (hn : M.mem n ω)
      (ha₁ : finiteFn m ℓ a₁) (ha₂ : finiteFn n ℓ a₂)
      (ds : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ m D) (es : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n E)
      (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X) (og : M.IsOrdinal γ) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
      (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c₀ X ρ) (lt : M.mem κ ρ)
      (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (hX : M.mem h X) (jX : M.mem j X)
      (ff : skolemGraph D A X L u₀ a i f)
      (gg : skolemGraph E A X L u₀ h j g)
      (ff' : finiteFn D Y f') (gg' : finiteFn E Y g')
      (fm : ∀ s x y, M.mem s D → entry s x f → entry x y π → entry s y f')
      (gm : ∀ s x y, M.mem s E → entry s x g → entry x y π → entry s y g'),
      ∃ l v v' Q r t U V k h₀ k' h₀',
        M.mem l ω ∧ M.mem v J ∧ entry v v' σ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω ℓ' v' ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ l Q ∧
        finiteFn m l r ∧ finiteFn n l t ∧ finiteFn l ℓ v ∧ finiteFn l ℓ' v' ∧
        YesMetaZFC.SetTheory.InnerModel.Cp0_d m l ℓ r v a₁ ∧ YesMetaZFC.SetTheory.InnerModel.Cp0_d n l ℓ t v a₂ ∧
        YesMetaZFC.SetTheory.InnerModel.Cp0_d m l ℓ' r v' a₁' ∧ YesMetaZFC.SetTheory.InnerModel.Cp0_d n l ℓ' t v' a₂' ∧
        entry v U F ∧ entry v' V F' ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ X m l r f k ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ X n l t g h₀ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ Y m l r f' k' ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_pull_d κ Y n l t g' h₀' ∧
        (YesMetaZFC.SetTheory.Internal.Rp_eq_d X U k h₀ ↔ YesMetaZFC.SetTheory.Internal.Rp_eq_d Y V k' h₀') ∧ (YesMetaZFC.SetTheory.Internal.Rp_rel_d I X U R k h₀ ↔ YesMetaZFC.SetTheory.Internal.Rp_rel_d I Y V S k' h₀') ∧
        ∃ G G' o o' p p' C C' W W' H P H' P',
          YesMetaZFC.SetTheory.Internal.Rp_model_d I Q X U R o G p C W ∧ YesMetaZFC.SetTheory.Internal.Rp_model_d I Q Y V S o' G' p' C' W' ∧
          entry k H p ∧ entry h₀ P p ∧ entry k' H' p' ∧ entry h₀' P' p' ∧
          (H = P ↔ H' = P') ∧ (entry H P W ↔ entry H' P' W')) ∧
  (∀ {ω κ K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
        ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W a₁ a₂ a₁' a₂'
        J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
        A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' H P H' P' : M.Domain}
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
      (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
      (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
      (κfixed : entry κ κ σ) (low : ∀ x, M.mem x κ → entry x x σ)
      (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
      (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
      (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ S₀ q C W)
      (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
      (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
      (length : entry ℓ ℓ' σ) (fF : entry F F' σ)
      (a₁σ : entry a₁ a₁' σ) (a₂σ : entry a₂ a₂' σ)
      (hm : M.mem m ω) (hn : M.mem n ω)
      (ha₁ : finiteFn m ℓ a₁) (ha₂ : finiteFn n ℓ a₂)
      (ds : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ m D) (es : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n E)
      (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X) (og : M.IsOrdinal γ) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
      (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c₀ X ρ) (lt : M.mem κ ρ)
      (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (hX : M.mem h X) (jX : M.mem j X)
      (ff : skolemGraph D A X L u₀ a i f)
      (gg : skolemGraph E A X L u₀ h j g)
      (ff' : finiteFn D Y f') (gg' : finiteFn E Y g')
      (fm : ∀ s x y, M.mem s D → entry s x f → entry x y π → entry s y f')
      (gm : ∀ s x y, M.mem s E → entry s x g → entry x y π → entry s y g')
      (fv : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a₁ f H) (gv : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a₂ g P)
      (fv' : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' a₁' f' H') (gv' : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' a₂' g' P'),
      (H = P ↔ H' = P') ∧ (entry H P W ↔ entry H' P' W')) := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ K K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
    intro ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ a₁ a₂ a₁' a₂'
    intro A α γ L c₀ R₀ ρ u₀ a i h j f g f' g'
    intro source mx my root owner owner' mn mn' map κfixed low agree agree'
    intro family family' system length fF a₁J a₂J a₁σ a₂σ hm hn ha₁ ha₂ ds es
    intro oa hx og order sx projectum lt uX aX iX hX jX ff gg ff' gg' fm gm
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_early_root_skolem_reindex_quotient_l
      Z source mx my root owner owner' mn mn' map κfixed low agree agree'
      family family' system length fF a₁J a₂J a₁σ a₂σ hm hn ha₁ ha₂ ds es
      oa hx og order sx projectum lt uX aX iX hX jX ⟨ff.1, ff.2⟩ ⟨gg.1, gg.2⟩ ff' gg' fm gm
  · intro ω κ K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
    intro ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W a₁ a₂ a₁' a₂'
    intro J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
    intro A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' H P H' P'
    intro source target mx my root owner owner' mn mn' map κfixed low agree agree'
    intro family family' system limit system' limit' length fF a₁σ a₂σ hm hn ha₁ ha₂ ds es
    intro oa hx og order sx projectum lt uX aX iX hX jX ff gg ff' gg' fm gm fv gv fv' gv'
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_early_root_skolem_reindex_values_l
      Z source target mx my root owner owner' mn mn' map κfixed low agree agree'
      family family' system limit system' limit' length fF a₁σ a₂σ hm hn ha₁ ha₂ ds es
      oa hx og order sx projectum lt uX aX iX hX jX ⟨ff.1, ff.2⟩ ⟨gg.1, gg.2⟩ ff' gg' fm gm fv gv fv' gv'
