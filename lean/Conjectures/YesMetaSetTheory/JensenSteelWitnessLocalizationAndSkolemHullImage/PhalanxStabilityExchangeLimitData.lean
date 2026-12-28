import Conjectures.YesMetaSetTheory.JensenSteelAppendedSuccessorCriticalCofinality.PhalanxStabilityExchangeSuccessorData
import Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer.PhalanxCoverLimitLayer

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 直接把极限像上的共尾数证书和连续性一起读回。

根到基准阶段的实际腿与极限锥的实际入腿复合成 `k`。像侧最短共尾域由
`js_phalanx_internal_cofinality_image_l` 运输，不另接极限行证书。连续性
只使用枝上已有实际腿的连续性：锥的精确覆盖先把任意 `y < k(η₀)` 拉到
一个阶段，再用该阶段的根腿连续性和交换律回到固定的复合腿 `k`。
-/
theoremₛ js_phalanx_limit_internal_cofinality_continuity_l
    {ω a α s T Q G E Applied Degree N L D b B d Y S P c W R i p u η ηmid η₀ γ : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hsα : M.mem s α) (branch : It_branch_d s T b)
    (readB : ∀ j, M.mem j B ↔ Js_phalanx_limit_index_d a b T D j)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    (literal : ∀ j c, Rd_entry_d j c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (cRow : Rd_entry_d a c Q) (tw : M.TransitiveSet W)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (ty : M.TransitiveSet Y) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (hiNotDrop : ¬ M.mem i D)
    (rootLeg : It_map_d G a i p) (ηmidImage : Rd_entry_d η₀ ηmid p)
    (hu : Rd_entry_d i u P) (ηImage : Rd_entry_d ηmid η u)
    (componentContinuous : ∀ j pj ηj, M.mem j B → It_map_d G a j pj →
      Rd_entry_d η₀ ηj pj → ∀ y, M.mem y ηj →
        ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z pj ∧ M.mem y z)
    (γW : M.mem γ W) (initial : Js_internal_cofinality_d W η₀ γ) :
    ∃ k Γ, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y k ∧ Rd_entry_d η₀ η k ∧
      Js_internal_cofinality_d Y η Γ ∧
      ∀ y, M.mem y η → ∃ x z, M.mem x η₀ ∧ M.mem z η ∧
        Rd_entry_d x z k ∧ M.mem y z := by
  have hi : M.mem i B := (cone.domain i).mpr ⟨u, hu⟩
  have hiBranch : M.mem i b := ((readB i).mp hi).1
  have stageData (j : M.Domain) (hj : M.mem j B) :
      ∃ c X R, Rd_entry_d j c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    have hjS := branch.subset j ((readB j).mp hj).1
    have hjα := tree.order.ordinal.transitive s hsα j hjS
    obtain_dep ⟨c, jc⟩ := (tree.model_domain j).mp hjα
    obtain_dep ⟨X, R, model, _⟩ := literal j c jc
    exact ⟨c, X, R, jc, model⟩
  obtain_dep ⟨ci, Xi, Ri, iRow, iModel⟩ := stageData i hi
  have rootToStage := maps.typed a i p c W R ci Xi Ri rootLeg cRow iRow cw.1 iModel.1
  have intoLimit := cone.elementary i u ci Xi Ri hu iRow iModel.1
  obtain_dep ⟨k, kMap, kRead⟩ := smap_comp_kp_l (ZF.modelsKP Z) rootToStage intoLimit
  have ηImageK : Rd_entry_d η₀ η k := (kRead η₀ η).mpr ⟨ηmid, ηmidImage, ηImage⟩
  obtain_dep ⟨γmid, _, γmidImage⟩ := rootToStage.1.1.2.2 γ γW
  obtain_dep ⟨Γ, _, γImage⟩ := intoLimit.1.1.2.2 γmid
    (rootToStage.1.1.output_mem_of_pairMember γmidImage)
  have γImageK : Rd_entry_d γ Γ k := (kRead γ Γ).mpr ⟨γmid, γmidImage, γImage⟩
  have targetCf := js_phalanx_internal_cofinality_image_l Z maps.omega tw ty cw target
    kMap ηImageK γImageK initial
  have available {j l : M.Domain} (hj : M.mem j B) (hl : M.mem l B)
      (jl : Rd_entry_d j l T) : ∃ g, It_map_d G j l g := by
    apply maps.available j l jl
    intro r jr rl different blocked
    exact ((readB j).mp hj).2 r (branch.down r l rl ((readB l).mp hl).1) jr different blocked
  refine ⟨k, Γ, kMap, ηImageK, targetCf, ?_⟩
  intro y hy
  have ηY := kMap.1.1.output_mem_of_pairMember ηImageK
  obtain_dep ⟨j, f, x, hf, xy⟩ := cone.cover y (ty η ηY y hy)
  have hj := (cone.domain j).mpr ⟨f, hf⟩
  have hjBranch : M.mem j b := ((readB j).mp hj).1
  rcases branch.chain i j hiBranch hjBranch with ij | ji
  · obtain_dep ⟨g, ig⟩ := available hi hj ij
    obtain_dep ⟨cj, Xj, Rj, jRow, jModel⟩ := stageData j hj
    have gMap := maps.typed i j g ci Xi Ri cj Xj Rj ig iRow jRow iModel.1 jModel.1
    have fMap := cone.elementary j f cj Xj Rj hf jRow jModel.1
    have ai := tree.map_order a i p rootLeg
    have aj := tree.order.trans a i j ai ij
    obtain_dep ⟨pj, rootLegJ⟩ := maps.available a j aj (by
      intro r ar rj different blocked
      rcases blocked with ra | eq | rd
      · rcases tree.order.forward a r ar with eqar | arlt
        · exact different eqar.symm
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a
            ((tree.order.ordinal.mem tree.last_root).transitive r ra a arlt)
      · exact different eq
      · rcases tree.order.chain i r j ij rj with ir | ri
        · classical
          by_cases eq : r = i
          · exact hiNotDrop (eq ▸ rd)
          · exact ((readB i).mp hi).2 r (branch.down r j rj hjBranch) ir eq
              (Or.inr (Or.inr rd))
        · exact different (tree.map_drop a i p r rootLeg rd ar ri))
    have rootToJ := maps.typed a j pj c W R cj Xj Rj rootLegJ cRow jRow cw.1 jModel.1
    obtain_dep ⟨ηj, _, ηjImage⟩ := rootToJ.1.1.2.2 η₀ initial.member
    obtain_dep ⟨ηjG, _, iηjG⟩ := gMap.1.1.2.2 ηmid
      (rootToStage.1.1.output_mem_of_pairMember ηmidImage)
    have sameη : ηjG = ηj := rootToJ.1.1.1.2 η₀ ηjG ηj
      (maps.commute a i j p g pj rootLeg ig rootLegJ η₀ ηmid ηjG ηmidImage iηjG) ηjImage
    have iηj : Rd_entry_d ηmid ηj g := sameη ▸ iηjG
    obtain_dep ⟨η', _, ηjη'⟩ := fMap.1.1.2.2 ηj
      (rootToJ.1.1.output_mem_of_pairMember ηjImage)
    have alternate := cone.commute i j g u f ig hu hf ηmid ηj η' iηj ηjη'
    have sameη' : η' = η := intoLimit.1.1.1.2 ηmid η' η alternate ηImage
    have ηjη : Rd_entry_d ηj η f := sameη' ▸ ηjη'
    have xηj : M.mem x ηj :=
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega jModel target fMap xy ηjη).mpr hy
    obtain_dep ⟨x₀, z, hx₀, xz, hxz⟩ :=
      componentContinuous j pj ηj hj rootLegJ ηjImage x xηj
    obtain_dep ⟨zl, _, zzl⟩ := fMap.1.1.2.2 z
      (rootToJ.1.1.output_mem_of_pairMember xz)
    have yzl : M.mem y zl := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega jModel target fMap xy zzl).mp hxz
    obtain_dep ⟨zi, _, xzi⟩ := rootToStage.1.1.2.2 x₀ (tw η₀ initial.member x₀ hx₀)
    obtain_dep ⟨z', _, ziz'⟩ := gMap.1.1.2.2 zi
      (rootToStage.1.1.output_mem_of_pairMember xzi)
    have samez : z' = z := rootToJ.1.1.1.2 x₀ z' z
      (maps.commute a i j p g pj rootLeg ig rootLegJ x₀ zi z' xzi ziz') xz
    have ziz : Rd_entry_d zi z g := samez ▸ ziz'
    have zizl : Rd_entry_d zi zl u := cone.commute i j g u f ig hu hf zi z zl ziz zzl
    have x₀zl : Rd_entry_d x₀ zl k := by
      exact (kRead x₀ zl).mpr ⟨zi, xzi, zizl⟩
    have zlη : M.mem zl η :=
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega cw target kMap x₀zl ηImageK).mp hx₀
    exact ⟨x₀, zl, hx₀, zlη, x₀zl, yzl⟩
  · obtain_dep ⟨g, jg⟩ := available hj hi ji
    obtain_dep ⟨cj, Xj, Rj, jRow, jModel⟩ := stageData j hj
    have fMap := cone.elementary j f cj Xj Rj hf jRow jModel.1
    have gMap := maps.typed j i g cj Xj Rj ci Xi Ri jg jRow iRow jModel.1 iModel.1
    obtain_dep ⟨xi, _, xxi⟩ := gMap.1.1.2.2 x (fMap.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨yi, _, xiyi⟩ := intoLimit.1.1.2.2 xi (gMap.1.1.output_mem_of_pairMember xxi)
    have alternate := cone.commute j i g f u jg hf hu x xi yi xxi xiyi
    have same : yi = y := fMap.1.1.1.2 x yi y alternate xy
    have xiy : Rd_entry_d xi y u := same ▸ xiyi
    have xiηmid : M.mem xi ηmid :=
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega iModel target intoLimit xiy ηImage).mpr hy
    obtain_dep ⟨x₀, z, hx₀, xz, hxz⟩ :=
      componentContinuous i p ηmid hi rootLeg ηmidImage xi xiηmid
    obtain_dep ⟨zl, _, zzl⟩ := intoLimit.1.1.2.2 z
      (rootToStage.1.1.output_mem_of_pairMember xz)
    have yzl : M.mem y zl :=
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega iModel target intoLimit xiy zzl).mp hxz
    have x₀zl : Rd_entry_d x₀ zl k := (kRead x₀ zl).mpr ⟨z, xz, zzl⟩
    have zlη : M.mem zl η :=
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega cw target kMap x₀zl ηImageK).mp hx₀
    exact ⟨x₀, zl, hx₀, zlη, x₀zl, yzl⟩

/-- Claim 5.5 的极限交换行消费者。像侧内部共尾性与极限连续性由上一引理
    产生；这里只保留追加交换表的截点界和原来的反射排除数据。 -/
theoremₛ js_cover_appended_exchange_limit_measurable_excluded_l
    {ω a s t T Q G E Applied Degree Exchange L D L' Ebar Wbar κ W R P S c d ℓ cut ν
      N V A B π H critPoint critImage κ' γ η₀ ηmid η δ b B₀ P₀ i p u : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree Exchange L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (exchange : Rd_entry_d ℓ cut L')
    (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d ℓ d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S)
    (hℓα : M.mem ℓ s) (branch : It_branch_d ℓ T b)
    (readB : ∀ j, M.mem j B₀ ↔ Js_phalanx_limit_index_d a b T D j)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ Q G d P S P₀)
    (literal : ∀ j c, Rd_entry_d j c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (hiNotDrop : ¬ M.mem i D) (rootLeg : It_map_d G a i p)
    (ηmidImage : Rd_entry_d η₀ ηmid p) (hu : Rd_entry_d i u P₀)
    (ηImage : Rd_entry_d ηmid η u)
    (componentContinuous : ∀ j pj ηj, M.mem j B₀ → It_map_d G a j pj →
      Rd_entry_d η₀ ηj pj → ∀ y, M.mem y ηj →
        ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z pj ∧ M.mem y z)
    (γW : M.mem γ W) (initial : Js_internal_cofinality_d W η₀ γ)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (next : Js_internal_cardinal_successor_d Z P η δ)
    (bound : δ = cut ∨ M.mem δ cut)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ Γ, Js_internal_cofinality_d P η Γ ∧
      ∃ ηWbar : M.mem η Wbar,
        ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  obtain_dep ⟨k, Γ, kMap, ηImageK, targetCf, continuous⟩ :=
    js_phalanx_limit_internal_cofinality_continuity_l Z
      (tree := tree) (maps := maps) (hsα := hℓα) (branch := branch)
      (readB := readB) (cone := cone) (literal := literal)
      (cRow := cRow) (tw := tw) (cw := cw) (ty := tp) (target := cp)
      (hiNotDrop := hiNotDrop) (rootLeg := rootLeg) (ηmidImage := ηmidImage)
      (hu := hu) (ηImage := ηImage) (componentContinuous := componentContinuous)
      (γW := γW) (initial := initial)
  refine ⟨Γ, targetCf, ?_⟩
  obtain ⟨cutBound, cutWbar, _⟩ := appended.cardinals ℓ cut exchange
  have oCut : M.IsOrdinal cut :=
    cutBound.elim (fun eq => eq.symm ▸ appended.ordinal) appended.ordinal.mem
  obtain_dep ⟨_, _, _, _, nextCardinal⟩ := next
  have ηδ : M.mem η δ := nextCardinal.2.1
  have ηCut : M.mem η cut :=
    bound.elim (fun eq => eq ▸ ηδ) (fun lt => oCut.transitive δ lt η ηδ)
  have ηκ : M.mem η κ := cutBound.elim (fun eq => eq ▸ ηCut)
    (fun lt => appended.ordinal.transitive cut lt η ηCut)
  have ηWbar := tbar cut cutWbar η ηCut
  have reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, f⟩ := emb
    exact f.1.1
  have ηN := tn Wbar (reflection.input_mem_of_pairMember weaselImage) η ηWbar
  obtain_dep ⟨η', _, ηη'⟩ := reflection.2.2 η ηN
  have cofinalImages y (hy : M.mem y η) :
      ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z k ∧ M.mem y z := by
    obtain_dep ⟨x, z, hx, _, xz, yz⟩ := continuous y hy
    exact ⟨x, z, hx, xz, yz⟩
  exact ⟨ηWbar, js_cover_reflected_measurable_excluded_l Z maps.omega tw tp cw cp kMap
    ηImageK initialCf cofinalImages tn tv emb crit hull contains closed
    tbar abar aw weaselImage ηη' cutImage ηκ ηWbar stable⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
