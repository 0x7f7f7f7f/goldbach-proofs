import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.FinitaryProof
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawOwnedCopy
import Conjectures.YesMetaSetTheory.JensenSteelStationaryActivePoolTransport.StackStationaryActivePool

theorem Conjectures.YesMetaSetTheory.JensenSteelStationaryActivePoolTransport :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let collapse := YesMetaZFC.SetTheory.LargeCardinal.Eb_collapse_d (M := M)
  ∀ {ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E D₀ Q₀ Y₀ v₀ U₀ : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω)
    (stationary : YesMetaZFC.SetTheory.Ideal.Oc_stationary_d Ω S)
    (oa : M.IsOrdinal a) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a C)
    (model : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (oβ : M.IsOrdinal β) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d K ω A C L T C)
    (base : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S →
      YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K ω A a C γ p H B D j b →
      M.mem b w ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual I X ω)
    (embed : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P C A e)
    (carrier : M.TransitiveSet X ∧ YesMetaZFC.SetTheory.InnerModel.Rd_closed_d X)
    (fix : entry ω ω e)
    (objects : ∀ i : Fin 11, M.mem ([κ, ℓ, K₀, N, B₀, E, D₀, Q₀, Y₀, v₀, U₀].get i) X)
    (sequences : YesMetaZFC.SetTheory.Fseq_space_d I ω ℓ U₀),
    ∃ γ H B D j b f, ∃ image : Fin 11 → M.Domain,
      M.mem γ S ∧ YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K ω A a C γ p H B D j b ∧
      M.mem b w ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d F b B ∧ M.mem B W ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F B D ∧
      YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P B D f ∧
      (∀ x y, entry x y e ↔ ∃ z, entry x z f ∧ entry z y j) ∧
      (∀ i : Fin 11, entry ([κ, ℓ, K₀, N, B₀, E, D₀, Q₀, Y₀, v₀, U₀].get i) (image i) f) ∧
      YesMetaZFC.SetTheory.Fseq_space_d I ω (image 1) (image 10) ∧
      (collapse ω κ ℓ K₀ N B₀ E D₀ Q₀ Y₀ v₀ ↔ collapse ω (image 0) (image 1)
        (image 2) (image 3) (image 4) (image 5) (image 6) (image 7) (image 8) (image 9)) ∧
      ∀ u u' x x', entry u u' f → entry x x' f →
        (entry u x Q₀ ↔ entry u' x' (image 7)) ∧
        (entry u x v₀ ↔ entry u' x' (image 9)) := by
  intro M V
  dsimp only
  intro ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E D₀ Q₀ Y₀ v₀ U₀
  intro hw wΩ regular stationary oa level model oβ order seed generated base good count embed
  intro carrier fix objects sequences
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_stationary_active_pool_l V
    hw wΩ regular stationary oa level model oβ order seed generated base good count embed
    carrier.1 carrier.2 fix objects sequences
