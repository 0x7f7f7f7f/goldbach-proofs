import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # Jensen–Steel 4.12 的内部公式遗漏集

把原有限赋值沿实际坍塌图送到共同层中的真初段。完整初等图比较同一内部
程序的双边有限求值。在共同层内构造原程序的真值表，仅用根行和有界更新
公式分离原遗漏子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- `m` 是背景模型的内部自然数。用同一有限程序及根行，沿原坍塌恢复
    定义在固定序数 `δ` 上的同一个集合。 -/
theoremₛ js_stack_cutpoint_native_formula_mem_l
    {ω E w W D b B H U A F j c R d T δ S m n G r i s Q : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : Ja_value_d E w W)
    (bw : M.mem b w) (hB : Ja_value_d D b B)
    (agree : ∀ x, M.mem x B → (M.mem x D ↔ M.mem x E))
    (iso : Mc_iso_d H B F) (inverse : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A T)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U j)
    (oδ : M.IsOrdinal δ) (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    (mω : M.mem m ω) (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n G) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) G m)
    (hr : M.mem r n) (im : M.mem i m)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) Q m U) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m U)
    (inside : ∀ a y, Rd_entry_d a y s → M.mem y H)
    (read : ∀ x, M.mem x S ↔ M.mem x δ ∧
      ∃ g, Senv_update_d (kp_pair_l (ZF.modelsKP Z)) s i x g ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U T Q G n r g) :
    M.mem S W := by
  have tB := ja_value_trans_l (ZF.models_kpi_l Z) hB
  have tW := ja_value_trans_l (ZF.models_kpi_l Z) hW
  have closed := ja_value_closed_l (ZF.models_kpi_l Z) ow hW
  have bW := ja_value_mem_l (ZF.models_kpi_l Z) bw (ja_value_congr_l (ZF.models_kpi_l Z) (ow.mem bw) hB agree) hW
  have cut : Ra_cut_d E B D := ra_cut_iff_l.mpr fun x =>
    ⟨fun hx => ⟨src.2.1 x hx, (agree x (src.2.1 x hx)).mp hx⟩,
      fun ⟨hx, he⟩ => (agree x hx).mpr he⟩
  have rW := ja_rel_mem_l Z ow hW bW (closed.2 B bW D cut) src
  have fixed {x : M.Domain} (xh : M.mem x H) (xδ : M.MemberSubset x δ) :
      Rd_entry_d x x F ∧ M.mem x B := by
    obtain_dep ⟨y, yb, xy⟩ := iso.function.2.1 x xh
    have eq : x = y := mc_fixed_subset_l (ZF.models_kpi_l Z) oδ.transitive covered xδ
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tB xy)
    subst y
    exact ⟨xy, yb⟩
  have δB := (fixed δH (fun _ hx => hx)).2
  have intoH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m H :=
    ⟨sf.1, sf.2.1, fun a ha => (sf.2.2 a ha).imp fun y hy => ⟨inside a y hy.2, hy.2⟩⟩
  obtain_dep ⟨f, ff, lower⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (iso.bijection_l (ZF.modelsKP Z)).1.1 intoH
  have same : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) m j f s := by
    intro a ha x y ax xy
    obtain_dep ⟨z, zH, az⟩ := intoH.2.2 a ha
    obtain_dep ⟨v, _, zv⟩ := iso.function.2.1 z zH
    have eq := ff.1.2 a v x (lower a ha z v az zv) ax
    have xz := (inverse z x).mpr (eq ▸ zv)
    exact (map.1.1.1.2 x z y xz xy) ▸ az
  have fW := rd_finite_seq_mem_l Z hw closed.1 bW mω (ff.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (tW B bW))
  obtain_dep ⟨ν, hν, naturals⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have numW a (aω : M.mem a ω) : M.mem a W :=
    ja_natural_mem_l Z hW bW ((naturals a).mp ((hν.eq_l Z.1 hw).symm ▸ aω))
  obtain_dep ⟨P, pW, pSpace⟩ := ja_finite_space_l Z hw ow hW bW mω
  obtain_dep ⟨V, vW, eval⟩ := ja_finite_eval_l Z hw ow hW bW rW pW pSpace program bound mω
  obtain_dep ⟨Y, root⟩ := (eval.1.2.2 r).mp hr
  have yW := (rd_entry_transitive_l tW vW root).2
  have reflects := ((smap_finite_iff_l Z hw src.1 dst.1).mp map).2
    mω program bound pSpace space r hr
  let ψ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (se_update0_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (se_update0_delta_l ..) }
  let σ : Env M 5 :=
    ⟨Fin.cases Y (Fin.cases i (Fin.cases f (Fin.cases B (fun _ => m)))), fun _ => B⟩
  have σW : ∀ a, M.mem (σ.bound a) W :=
    Fin.cases yW (Fin.cases (numW i ((hw.isOrdinal (ZF.modelsKP Z)).transitive m mω i im))
      (Fin.cases fW (Fin.cases bW (fun _ => numW m mω))))
  have test x : ψ.toUnarySchema.denote σ x ↔ ∃ g, M.mem g Y ∧ Se_update0_d m B f i x g := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, se_update0_sat_l Z.1]
    rfl
  have sat x (hx : M.mem x δ) : ψ.toUnarySchema.denote σ x ↔
      ∃ g, Senv_update_d (kp_pair_l (ZF.modelsKP Z)) s i x g ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U T Q G n r g := by
    have xx := (inverse x x).mpr (fixed (covered x hx) (oδ.transitive x hx)).1
    have xB := tB δ δB x hx
    have xU := map.1.1.output_mem_of_pairMember xx
    obtain_dep ⟨p, up, pf⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ff im xB
    obtain_dep ⟨q, uq, qf⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z sf im xU
    have move : M.mem p Y ↔ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U T Q G n r q :=
      (ssat_value_l (kp_pair_l (ZF.modelsKP Z)) Z eval root p).symm.trans
        (reflects p q ((pSpace p).mpr pf) ((space q).mpr qf)
          (Smap_assign_d.update_l (kp_pair_l (ZF.modelsKP Z)) same map.1.1.1 xx up uq))
    refine (test x).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg, hgup⟩
      have eq := senv_update_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ((se_update0_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) ff) im xB).mp hgup) up
      exact ⟨q, uq, move.mp (eq ▸ hg)⟩
    · rintro ⟨g, hgup, truth⟩
      have eq := senv_update_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hgup uq
      exact ⟨p, move.mpr (eq ▸ truth), (se_update0_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) ff) im xB).mpr up⟩
  obtain_dep ⟨S', sW, separated⟩ := ja_separation_l Z ow hW (tW B bW δ δB) ψ σ σW
  have eq : S = S' := Z.1.eq_of_same_members S S' fun x => by
    rw [read x, separated x]
    exact and_congr_right fun hx => (sat x hx).symm
  exact eq.symm ▸ sW

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
