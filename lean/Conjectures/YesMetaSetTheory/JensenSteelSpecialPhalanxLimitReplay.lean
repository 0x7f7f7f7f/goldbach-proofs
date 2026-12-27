import Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer.PhalanxCoverLimitLayer
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimit
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyBranchReplay
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyReplayRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyLimitPredicate
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyLimitReplay

theorem Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let finish := YesMetaZFC.SetTheory.LargeCardinal.It_finish_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let mapsOn := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let clean := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d (M := M)
  let copyRows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z
  let mark := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_stage_mark_d (M := M)
  let literalModel := YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let cone := YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I
  let limitCoverage := YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (M := M)
  ∀ {ω a s T Q G E Applied Degree N L D
      α T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (k : M.Domain)
    (tree : tables a s T Q G E Applied Degree N L D)
    (maps : mapsOn ω a T Q G D)
    (limit : M.IsLimitOrdinal s)
    (finiteDrops : ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ entry i s T' ∧ M.mem i D)
    (literal : ∀ i c, entry i c Q → literalModel c)
    (upperTree : tables a α T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : mapsOn ω a T' Q' G' D')
    (next : M.SuccessorOf α s)
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      (∃ p, pred T p j ∧ pred T' p j) ∧ (M.mem j D' → M.mem j D))
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ entry j δ T ∧ entry j δ T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : limitCoverage T' Q' G' s)
    (upperLiteral : ∀ i c, entry i c Q' → literalModel c)
    (row : entry s d' Q') (target : membership d' Y' S')
    (copy : copyRows ω s Q G Q' G' F)
    (domain : M.IsDomainOf I s F),
    ∃ b U Qnew Gnew DegreeNew e Fnew B P B' P' d Y S j,
      (∀ i, M.mem i b ↔ M.mem i s ∧ entry i s T') ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b ∧
      tables a α U Qnew Gnew E Applied DegreeNew N L D ∧
      mapsOn ω a U Qnew Gnew D ∧ limitCoverage U Qnew Gnew s ∧
      (∀ i c, entry i c Qnew → literalModel c) ∧
      (∀ i h, entry i h U ↔ entry i h T ∨ h = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i c, entry i c Qnew ↔ entry i c Q ∨ i = s ∧ c = d) ∧
      (∀ i h f, iterMap Gnew i h f ↔ finish s G P e i h f) ∧
      (∀ i n, entry i n DegreeNew ↔ entry i n Degree ∨ i = s ∧ n = k) ∧
      (∀ x y, entry x y e ↔ M.mem x Y ∧ x = y) ∧
      (∀ i, M.mem i B ↔ clean a b T D i) ∧
      M.MemberSubset B B' ∧ cone ω B Q G d Y S P ∧
      (∀ i, M.mem i B' ↔ clean a b T' D' i) ∧ cone ω B' Q' G' d' Y' S' P' ∧
      (∀ i v, entry i v P' ↔ M.mem i s ∧ iterMap G' i s v) ∧
      entry s d Qnew ∧ membership d Y S ∧ M.TransitiveSet Y ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω d d' Y Y' j ∧
      (∀ i f u v x x' y y', entry i f P → entry i u F → entry i v P' →
        entry x y f → entry x x' u → entry x' y' v → entry y y' j) ∧
      M.IsDomainOf I α Fnew ∧ copyRows ω α Qnew Gnew Q' G' Fnew ∧
      (∀ i p, entry i p Fnew ↔ entry i p F ∨ i = s ∧ p = j) ∧
      ∀ Mark Mark' A', M.IsSequenceOfLength I Mark s →
        (∀ i u x x', M.mem i s → entry i u F → entry x x' u →
          (mark Mark i x ↔ mark Mark' i x')) →
        (∀ i v x' y', M.mem i s → iterMap G' i s v → entry x' y' v →
          (mark Mark' i x' ↔ M.mem y' A')) →
        ∃ A MarkNew, M.MemberSubset A Y ∧ M.IsSequenceOfLength I MarkNew α ∧
          (∀ i H, entry i H MarkNew ↔ entry i H Mark ∨ i = s ∧ H = A) ∧
          (∀ x y, entry x y j → (M.mem x A ↔ M.mem y A')) ∧
          (∀ i f x y, entry i f P → entry x y f → (mark Mark i x ↔ M.mem y A)) ∧
          ∀ y, M.mem y A ↔ ∃ i f x, entry i f P ∧ entry x y f ∧ mark Mark i x := by
  intro M Z
  dsimp only
  intro ω a s T Q G E Applied Degree N L D α T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S'
  intro k tree maps limit finiteDrops literal upperTree upperMaps next steps limits dropSteps
  intro coverage upperLiteral row target copy domain
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_replay_limit_l Z k
    tree maps limit finiteDrops literal upperTree upperMaps next
    (fun i j hj ha successor =>
      ⟨(steps i j hj ha successor).1, (steps i j hj ha successor).2⟩)
    limits dropSteps coverage upperLiteral row target copy domain
