import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointFirstProjectum.StackCutpointNativeProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum

/-! # 截点坍塌与第一投射下界

Jensen–Steel 4.12 的遗漏集回收。取原第一投射给出的内部程序，把它的实际
ω 赋值截到同时覆盖程序坐标和更新槽的内部有限长度。原壳中的参数图和截口
以下固定的自然数给出所有实际参数值，再沿同一坍塌在共同层中恢复遗漏集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_cutpoint_finite_query_l
    {ω H U d T u a n G r b s i : M.Domain}
    (hw : M.IsOmega ω) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d U T) (hull : M.MemberSubset H U)
    (uH : M.mem u H) (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r)
    (bω : M.mem b ω) (assign : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H) (iω : M.mem i ω) :
    ∃ m t Q, M.mem m ω ∧ M.mem i m ∧ Sbound_d (kp_pair_l (ZF.modelsKP Z)) G m ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) Q m U ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m H ∧ ∀ x, M.mem x U →
        (Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d U u a i s x ↔
          ∃ g, Senv_update_d (kp_pair_l (ZF.modelsKP Z)) t i x g ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U T Q G n r g) := by
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨q, qω, bound⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw program.2.1
  obtain_dep ⟨l, sl, lω⟩ := hw.1.2 i iω
  have extend (sub : M.MemberSubset q i) : Sbound_d (kp_pair_l (ZF.modelsKP Z)) G l := by
    intro row j z coord
    obtain ⟨hj, hz⟩ := bound row j z coord
    exact ⟨(sl j).mpr (.inl (sub j hj)), (sl z).mpr (.inl (sub z hz))⟩
  have cutoff : ∃ m, M.mem m ω ∧ M.mem i m ∧ Sbound_d (kp_pair_l (ZF.modelsKP Z)) G m := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oω.mem iω) (oω.mem qω) with eq | iq | qi
    · exact ⟨l, lω, sl.predecessor_mem, extend (fun _ hx => eq.symm ▸ hx)⟩
    · exact ⟨q, qω, iq, bound⟩
    · exact ⟨l, lω, sl.predecessor_mem, extend ((oω.mem iω).transitive q qi)⟩
  obtain_dep ⟨m, mω, im, bounded⟩ := cutoff
  obtain_dep ⟨f, fill, fH⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) assign uH
  obtain_dep ⟨t, tH, prefixGraph, _⟩ := Descriptive.ds_prefix_l (kp_pair_l (ZF.modelsKP Z)) Z hw fH mω
  obtainₛ E, space := ⟪ω ⟶ U⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Q, finite := ⟪m ⟶ U⟫ using (kp_pair_l (ZF.modelsKP Z))
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP Z)) m f t := fun j y hj =>
    ⟨fun h => (prefixGraph.2 j y).mpr ⟨hj, h⟩, fun h => ((prefixGraph.2 j y).mp h).2⟩
  refine ⟨m, t, Q, mω, im, bounded, finite, tH, fun x hx => ?_⟩
  obtain_dep ⟨g, update, gU⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fH.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull) iω hx
  obtain_dep ⟨h, changeValue, hU⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (tH.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull) im hx
  have decode := (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (c := d) (a := a) bω (assign.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull)
    fill update).trans (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 dst program space)
  have same := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := T) program.2.1 bounded space finite (oω.transitive m mω)
    (fun _ hz => hz) program.2.2 ((space g).mpr gU) ((finite h).mpr hU)
    (agree.update_l (kp_pair_l (ZF.modelsKP Z)) update changeValue)
  refine (decode.trans same).trans ⟨fun yes => ⟨h, changeValue, yes⟩, ?_⟩
  rintro ⟨v, hv, yes⟩
  exact senv_update_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hv changeValue ▸ yes

private theoremₛ js_stack_cutpoint_parameter_values_l
    {ω B U D A c R d T j s₀ s b : M.Domain}
    (hw : M.IsOmega ω) (tb : M.TransitiveSet B) (tu : M.TransitiveSet U)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A T) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U j)
    (fixed : ∀ i, M.mem i ω → Rd_entry_d i i j) (ss : Rd_entry_d s₀ s j)
    (bω : M.mem b ω) (assign : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b U) :
    ∀ i y, Rd_entry_d i y s → ∃ z, M.mem z B ∧ Rd_entry_d z y j := by
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω B D U A j := ⟨c, R, d, T, src, dst, map⟩
  intro i y iy
  have ii := fixed i ((hw.isOrdinal (ZF.modelsKP Z)).transitive b bω i (assign.input_mem_of_pairMember iy))
  let params (f : M.Domain) : Env M 2 := ⟨Fin.cases i (fun _ => f), fun _ => i⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
  have closed : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have bounded : φ.IsDelta0 := rd_entry0_delta_l ..
  have read f z : Formula.satisfies ((params f).push z) φ ↔ Rd_entry_d i z f := by
    simp only [φ, rd_entry0_sat_l Z.1] <;> rfl
  have reflected := spred_forall_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tb tu (.neg φ)
    (by simpa only [Definitional.Formula.FreeClosed] using closed) (.neg bounded)
    (params s₀) (params s) (Fin.cases ii (fun _ => ss))
  have sourceValue : ∃ z, M.mem z B ∧ Rd_entry_d i z s₀ := by
    apply Classical.byContradiction
    intro absent
    have noValue := reflected.mp fun z zB =>
      (Formula.satisfies_neg_iff _ _).mpr fun hz => absent ⟨z, zB, (read s₀ z).mp hz⟩
    exact (Formula.satisfies_neg_iff _ _).mp (noValue y (assign.output_mem_of_pairMember iy))
      ((read s y).mpr iy)
  obtain_dep ⟨z, zB, iz⟩ := sourceValue
  obtain_dep ⟨v, _, zv⟩ := map.1.1.2.2 z zB
  have moved := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tb tu φ closed bounded
    ((params s₀).push z) ((params s).push v) (Fin.cases zv (Fin.cases ii (fun _ => ss)))
  have iv := (read s v).mp (moved.mp ((read s₀ z).mpr iz))
  exact ⟨z, zB, assign.1.2 i v y iv iy ▸ zv⟩

/-- 若每个低于截口的第一遗漏见证能选到原坍塌壳，且坍塌为共同层的真初段，
    则第一投射至少达到截口。壳只需含默认值和原有限参数图的整张图。 -/
theoremₛ js_stack_cutpoint_first_projectum_bound_l
    {ω A U d T E w W ξ ρ : M.Domain}
    (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A T)
    (ow : M.IsOrdinal w) (hW : Ja_value_d E w W) (inside : M.MemberSubset W U)
    (oξ : M.IsOrdinal ξ) (natBelow : M.MemberSubset ω ξ) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω d U ρ)
    (collapse : ∀ {S a n G r b s u i : M.Domain}, M.mem ρ ξ → ¬ M.mem S U →
      Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r → M.mem b ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b U →
      M.mem u U → M.mem i ω →
      (∀ x, M.mem x S ↔ M.mem x ρ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d U u a i s x) →
      ∃ D β B H F j c R, M.mem β w ∧ Ja_value_d D β B ∧
        (∀ x, M.mem x B → (M.mem x D ↔ M.mem x E)) ∧ Mc_iso_d H B F ∧
        (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U j ∧
        M.MemberSubset ξ H ∧ M.mem u H ∧ M.mem s H) : M.MemberSubset ξ ρ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) projectum.1 oξ with eq | low | high
  · exact fun x hx => eq.symm ▸ hx
  · exfalso
    obtain_dep ⟨S, omitted, a, n, G, r, b, s, u, i, program, bω, assign, uU, iω, read⟩ := projectum.2.1
    obtain_dep ⟨D, β, B, H, F, j, c, R, βw, hB, agree, iso, inverse, src, map, cap, uH, sH⟩ :=
      collapse low omitted program bω assign uU iω read
    have tb := ja_value_trans_l (ZF.models_kpi_l Z) hB
    have inHull {x y : M.Domain} (xy : Rd_entry_d x y j) : M.mem y H :=
      (iso.function.bound_l ((inverse y x).mp xy)).1
    have hull : M.MemberSubset H U := by
      intro y yH
      obtain_dep ⟨x, _, yx⟩ := iso.function.2.1 y yH
      exact map.1.1.output_mem_of_pairMember ((inverse y x).mpr yx)
    have fixed v (vω : M.mem v ω) : Rd_entry_d v v j := by
      have vξ := natBelow v vω
      obtain_dep ⟨x, _, vx⟩ := iso.function.2.1 v (cap v vξ)
      have eq : v = x := mc_fixed_subset_l (ZF.models_kpi_l Z) oξ.transitive cap (oξ.transitive v vξ)
        (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tb vx)
      subst x
      exact (inverse v v).mpr vx
    obtain_dep ⟨s₀, _, ss⟩ := iso.function.2.1 s sH
    have values := js_stack_cutpoint_parameter_values_l Z hw tb tu src dst map fixed
      ((inverse s s₀).mpr ss) bω assign
    have assignH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H :=
      ⟨assign.1, assign.2.1, fun t ht => (assign.2.2 t ht).imp fun y hy =>
        (values t y hy.2).elim fun z hz => ⟨inHull hz.2, hy.2⟩⟩
    obtain_dep ⟨m, t, Q, mω, im, bounded, space, tH, test⟩ :=
      js_stack_cutpoint_finite_query_l Z hw dst.1 hull uH program.1 bω assignH iω
    have ρH := cap ρ low
    have below : M.MemberSubset ρ H := fun x hx => cap x (oξ.transitive ρ low x hx)
    have reads x : M.mem x S ↔ M.mem x ρ ∧
        ∃ g, Senv_update_d (kp_pair_l (ZF.modelsKP Z)) t i x g ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U T Q G n r g :=
      (read x).trans (and_congr_right fun hx => test x (hull x (below x hx)))
    have restored := js_stack_cutpoint_native_formula_mem_l Z hw ow hW βw hB agree iso inverse src dst map
      projectum.1 ρH below mω program.1.2.1 bounded program.1.2.2 im space (tH.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull)
      (fun _ _ entry => tH.output_mem_of_pairMember entry) reads
    exact omitted (inside S restored)
  · exact projectum.1.transitive ξ high

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
