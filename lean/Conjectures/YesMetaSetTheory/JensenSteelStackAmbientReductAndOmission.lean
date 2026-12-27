import Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum
import Conjectures.YesMetaSetTheory.JensenSteelStackAmbientReductAndOmission.StackAmbientReduct
import Conjectures.YesMetaSetTheory.JensenSteelStackAmbientReductAndOmission.StackAmbientOmission

theorem Conjectures.YesMetaSetTheory.JensenSteelStackAmbientReductAndOmission :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let reduct := YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k
  let amenable := YesMetaZFC.SetTheory.InnerModel.Ra_closed_d (M := M)
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let rudClosed := YesMetaZFC.SetTheory.InnerModel.Rd_closed_d (M := M)
  let projectum := YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d k
  let querySubset := YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k
  (∀ {ω H U c d R S π B X P Q f V : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : membership c H R) (target : membership d U S) (ambient : elementary ω c d H U π)
    (tx : M.TransitiveSet X) (large : predicateModel f X Q V)
    (bx : edge B X π) (pq : edge P Q π),
    ∃ e T j Y F, M.TransitiveSet B ∧ ∃ small : predicateModel e B P T,
      YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I e T f V j small.1 large.1 ∧
        (∀ x y, edge x y j ↔ M.mem x B ∧ edge x y π) ∧
        (∀ y, M.mem y Y ↔ ∃ x, M.mem x B ∧ edge x y π) ∧
        collapse Y B F ∧ (∀ x y, edge y x F ↔ edge x y j) ∧
        ∀ x, M.mem x P ↔ ∃ y, M.mem y Q ∧ edge y x F) ∧
  (∀ {ω H U c d R S π A α e C Ω p t X Q f V B P E w W
      δ D u₀ a₀ i₀ s₀ u a i s n G r : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : membership c H R) (target : membership d U S) (ambient : elementary ω c d H U π)
    (first : reduct ω A α e C Ω p t X Q f V) (amen : amenable Q X)
    (bx : edge B X π) (pq : edge P Q π)
    (ow : M.IsOrdinal w) (base : jensen E w W) (bw : M.mem B W) (pw : M.mem P W)
    (dx : M.mem δ X) (dd : edge δ δ π)
    (fixed : ∀ x, M.mem x δ → edge x x π)
    (uu : edge u₀ u π) (aa : edge a₀ a π) (ii : edge i₀ i π) (ss : edge s₀ s π)
    (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (program : YesMetaZFC.SetTheory.Internal.Ss1_formula_d I ω a n G r) (iw : M.mem i ω)
    (read : ∀ x, M.mem x D ↔ M.mem x δ ∧
      YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω f X u a i s x),
    M.mem D W) ∧
  (∀ {ω H U c d R S π A α e C Ω p t X Q f V B P E w W ξ : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : membership c H R) (target : membership d U S) (ambient : elementary ω c d H U π)
    (rud : rudClosed H) (wh : M.mem ω H)
    (first : reduct ω A α e C Ω p t X Q f V) (amen : amenable Q X)
    (bx : edge B X π) (pq : edge P Q π)
    (ow : M.IsOrdinal w) (base : jensen E w W) (bw : M.mem B W) (pw : M.mem P W)
    (inside : M.MemberSubset W X) (oξ : M.IsOrdinal ξ) (ξΩ : M.MemberSubset ξ Ω)
    (fixed : ∀ x, M.mem x ξ → edge x x π)
    (capture : ∀ {δ u D}, projectum ω f X δ → M.mem δ ξ →
      querySubset ω f X δ u D → ¬ M.mem D X → ∃ u₀, edge u₀ u π),
    ∃ σ u γ Y L b N D, projectum ω f X σ ∧ M.MemberSubset ξ σ ∧ M.MemberSubset σ Ω ∧
      reduct ω A t f X σ u γ Y L b N ∧ ¬ M.mem L X ∧ querySubset ω f X σ u D ∧ ¬ M.mem D X) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω H U c d R S π B X P Q f V
    intro hw th tu source target ambient tx large bx pq
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_ambient_reduct_collapse_l Z
      hw th tu source target ambient tx large bx pq
  · intro ω H U c d R S π A α e C Ω p t X Q f V B P E w W δ D u₀ a₀ i₀ s₀ u a i s n G r
    intro hw th tu source target ambient first amen bx pq ow base bw pw dx dd fixed
      uu aa ii ss ux ax ix sx program iw read
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_native_sigma1_mem_of_ambient_l Z
      hw th tu source target ambient first amen bx pq ow base bw pw dx dd fixed
      uu aa ii ss ux ax ix sx program iw read
  · intro ω H U c d R S π A α e C Ω p t X Q f V B P E w W ξ
    intro hw th tu source target ambient rud wh first amen bx pq ow base bw pw inside oξ ξΩ fixed capture
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_second_reduct_beyond_ambient_cut_l Z
      hw th tu source target ambient rud wh first amen bx pq ow base bw pw inside oξ ξΩ fixed capture
