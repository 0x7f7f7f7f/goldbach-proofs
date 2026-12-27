import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendExchange
import Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison.CoverComparisonExchangeCritical
import Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison.CoverComparisonLastRoot
import Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison.CoverComparisonReflectedRootNu

theorem Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let tree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let maps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let step := YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z
  let arrow := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let nus (t a N Nroot κ : M.Domain) : Prop :=
    M.SuccessorOf a t ∧ M.IsSequenceOfLength I Nroot a ∧
    (∀ i ν, entry i ν Nroot ↔ entry i ν N ∨ i = t ∧ ν = κ) ∧
    (∀ i ν, entry i ν Nroot → M.MemberSubset ν κ)
  (∀ {ω a β T Q G E A Degrees N L D h cut r t f c X R b Y S : M.Domain}
    (comparison : tree a β T Q G E A Degrees N L D)
    (actual : maps ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → step ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s →
      YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s)
    (sources : ∀ i d, entry i d Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω d)
    (literal : ∀ i d, entry i d Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I d)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
    (oldRoot : M.mem h a) (exchange : entry h cut N)
    (oCut : M.IsOrdinal cut) (selected : r = a)
    (rootRow : entry r c Q) (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (low : M.MemberSubset cut X)
    (targetRow : entry t b Q) (target : YesMetaZFC.SetTheory.Internal.Smem_d I b Y S)
    (endMap : arrow G r t f),
    YesMetaZFC.SetTheory.Internal.Smap_d I ω c b X Y f ∧
    (∀ i, entry r i T → entry i t T → i ≠ r → ¬ M.mem i D) ∧
    ∀ x, M.mem x cut → entry x x f) ∧
  (∀ {r t a T Q G E Applied Degree N L D Lroot Ebar Wbar κ : M.Domain}
    (old : tree r a T Q G E Applied Degree N L D)
    (tip : M.SuccessorOf a t)
    (appended : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_appended_exchanges_d Z t a Q E L Lroot Ebar Wbar κ)
    (oldGap : ∀ i ν ell, entry i ν N → entry i ell L → M.MemberSubset ν ell),
    ∃ Nroot, nus t a N Nroot κ) ∧
  (∀ {t a b T Q G E A K N L D Troot Qroot Groot Eroot Aroot Kroot Nroot Lroot Droot Nold κ : M.Domain}
    (appended : nus t a Nold Nroot κ)
    (rootLength : M.SuccessorOf b a)
    (rootPart : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d b T Q G E A K N L D
      Troot Qroot Groot Eroot Aroot Kroot Nroot Lroot Droot),
    M.mem t a ∧ entry t κ N ∧
    ∀ i ν, M.mem i a → entry i ν N → M.MemberSubset ν κ) := by
  intro M Z
  dsimp only
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro ω a β T Q G E A Degrees N L D h cut r t f c X R b Y S
    intro comparison actual steps limits sources literal first oldRoot exchange oCut selected
    intro rootRow rootModel low targetRow target endMap
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_last_root_embedding_l Z
      comparison actual steps limits sources literal first oldRoot exchange oCut selected
      rootRow rootModel low targetRow target endMap
  · intro r t a T Q G E Applied Degree N L D Lroot Ebar Wbar κ
    intro old tip appended oldGap
    rcases YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_append_reflected_nus_l
      Z old tip appended oldGap with ⟨Nroot, table⟩
    exact ⟨Nroot, table.tip, table.sequence, table.rows, table.bounded⟩
  · intro t a b T Q G E A K N L D Troot Qroot Groot Eroot Aroot Kroot Nroot Lroot Droot Nold κ
    intro appended rootLength rootPart
    have table : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_reflected_root_nus_d Z t a Nold Nroot κ :=
      ⟨appended.1, appended.2.1, appended.2.2.1, appended.2.2.2⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_reflected_root_nus_d.comparison_l
      Z table rootLength rootPart
