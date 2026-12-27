import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedRealization
import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackStationaryActivePool
import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackActivePoolPullback
import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackStationaryActivePullback
import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackActiveRawApplication

theorem Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let collapse := YesMetaZFC.SetTheory.LargeCardinal.Eb_collapse_d (M := M)
  (∀ {ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E U₀ : M.Domain}
      (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω)
      (stationary : YesMetaZFC.SetTheory.Ideal.Oc_stationary_d Ω S)
      (oa : M.IsOrdinal a) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a C) (model : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
      (oβ : M.IsOrdinal β) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A β C L)
      (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
      (generated : YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d K ω A C L T C)
      (base : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F w W)
      (good : ∀ γ H B D j b, M.mem γ S → YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K ω A a C γ p H B D j b →
        M.mem b w ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F B D)
      (count : M.CardinalLessOrEqual I X ω) (embed : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P C A e)
      (trans : M.TransitiveSet X) (closed : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d X) (fix : entry ω ω e)
      (objects : ∀ i : Fin 7, M.mem ([κ, ℓ, K₀, N, B₀, E, U₀].get i) X)
      (sequences : YesMetaZFC.SetTheory.Fseq_space_d I ω ℓ U₀),
      ∃ γ H B D j b f, ∃ image : Fin 7 → M.Domain,
        M.mem γ S ∧ YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K ω A a C γ p H B D j b ∧ M.mem b w ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d F b B ∧
        M.mem B W ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F B D ∧ YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P B D f ∧
        (∀ x y, entry x y e ↔ ∃ z, entry x z f ∧ entry z y j) ∧
        (∀ i : Fin 7, entry ([κ, ℓ, K₀, N, B₀, E, U₀].get i) (image i) f) ∧
        YesMetaZFC.SetTheory.Fseq_space_d I ω (image 1) (image 6) ∧
        ∀ D' Q' Γ' v', M.mem D' B → M.mem Q' B → M.mem Γ' B → M.mem v' B →
          collapse ω (image 0) (image 1) (image 2) (image 3) (image 4) (image 5) D' Q' Γ' v' →
          ∃ A₀ Q₀ Γ₀ v₀, collapse ω κ ℓ K₀ N B₀ E A₀ Q₀ Γ₀ v₀ ∧ YesMetaZFC.SetTheory.Wf_rel_d A₀ Q₀ ∧
            entry A₀ D' f ∧ entry Q₀ Q' f ∧ entry Γ₀ Γ' f ∧ entry v₀ v' f ∧
            ∀ u u' x x', entry u u' f → entry x x' f →
              (entry u x Q₀ ↔ entry u' x' Q') ∧
              (entry u x v₀ ↔ entry u' x' v')) ∧
  (∀ {X P Y T f ω κ ℓ K₀ N B E U ω' κ' ℓ' K₁ N' B' E' U' D' Q' Γ' v'
        L₀ X₀ R₀ RN C W c J O Z₀ A p G S q D₀ a₀ f₀ H : M.Domain}
      (factor : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P Y T f) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
      (params : ∀ i : Fin 8, entry
        ([ω, κ, ℓ, K₀, N, B, E, U].get i) ([ω', κ', ℓ', K₁, N', B', E', U'].get i) f)
      (seq : YesMetaZFC.SetTheory.Fseq_space_d I ω ℓ U) (seq' : YesMetaZFC.SetTheory.Fseq_space_d I ω' ℓ' U')
      (target : collapse ω' κ' ℓ' K₁ N' B' E' D' Q' Γ' v')
      (dY : M.mem D' Y) (qY : M.mem Q' Y) (gY : M.mem Γ' Y) (vY : M.mem v' Y)
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ L₀ X₀ R₀) (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N RN)
      (common : ∀ n D g, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → YesMetaZFC.SetTheory.InnerModel.Fn0_d D B g → (M.mem g X₀ ↔ M.mem g N))
      (hB : M.mem B X₀) (trans : M.TransitiveSet B) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X₀ E)
      (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ ℓ X₀ E)
      (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X₀ R₀ E J O Z₀ A p G S) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p G S q C W)
      (model : YesMetaZFC.SetTheory.Internal.Smdl_d I c C W) (ff : YesMetaZFC.SetTheory.InnerModel.Fn0_d D₀ X₀ f₀) (constant : YesMetaZFC.SetTheory.Internal.Rs_const_d D₀ B f₀)
      (fv : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a₀ f₀ H),
      ∃ D Q Γ v k, collapse ω κ ℓ K₀ N B E D Q Γ v ∧ YesMetaZFC.SetTheory.Wf_rel_d D Q ∧
        entry D D' f ∧ entry Q Q' f ∧ entry Γ Γ' f ∧ entry v v' f ∧
        M.IsSetInjectionFromTo I k Γ C ∧
        (∀ x a, entry x a k ↔ ∃ u, M.mem u D ∧ entry u x v ∧ YesMetaZFC.SetTheory.LargeCardinal.Eb_value_d q u a) ∧
        (∀ a, entry a H W ↔ ∃ x, M.mem x Γ ∧ entry x a k) ∧
        (∀ x y a b, entry x a k → entry y b k → (M.mem x y ↔ entry a b W)) ∧
        (∀ x a, entry x a k → ∀ b, entry b a W ↔ ∃ y, M.mem y x ∧ entry y b k) ∧
        ∀ u u' a x', entry u u' f → YesMetaZFC.SetTheory.LargeCardinal.Eb_value_d q u a → entry u' x' v' →
          ∃ x, entry u x v ∧ entry x a k ∧ entry x x' f) := by
  intro M V
  dsimp only
  constructor
  · intro ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E U₀
    intro hw wΩ regular stationary oa level model oβ order seed generated base good count embed
    intro trans closed fix objects sequences
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_stationary_active_pullback_l V
      hw wΩ regular stationary oa level model oβ order seed generated base good count embed
      trans closed fix objects sequences
  · intro X P Y T f ω κ ℓ K₀ N B E U ω' κ' ℓ' K₁ N' B' E' U' D' Q' Γ' v'
    intro L₀ X₀ R₀ RN C W c J O Z₀ A p G S q D₀ a₀ f₀ H
    intro factor tx ty params seq seq' target dY qY gY vY source owner common hB
    intro trans family coherent system limit model ff constant fv
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_active_pool_raw_pullback_l V
      factor tx ty params seq seq' target dY qY gY vY source owner common hB
      trans family coherent system limit model ff constant fv
