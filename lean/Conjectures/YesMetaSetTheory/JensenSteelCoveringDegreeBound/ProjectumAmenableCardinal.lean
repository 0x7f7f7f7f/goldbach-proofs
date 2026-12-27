import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessCuts
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStandardParameter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 带主码的 Jensen 约化中的投射基数性

Jensen–Steel §5.9 的有限度情形需要在实际前一约化内排除缩小下一投射的单射。
原谓词的 Jensen 构造与约化中的主码允许不同，原生 Σ₁ 真值只用主码在局部传递集上的截口。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def ra_ac_image_body_m : Formula 1 11 :=
  .conj (pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    (.bound 6) (.bound 7) (.bound 8) (.bound 9))
    (pr_base_m (rd_entry0_m (.bound 4) (.bound 5) (.bound 10)))

private noncomputable def ra_ac_image_m : Formula 1 6 :=
  rt_exists_m 5 ra_ac_image_body_m

private theoremₛ ra_ac_image_closed_l : ra_ac_image_m.FreeClosed :=
  (rt_exists_closed_l _).mpr ⟨pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    pr_base_closed_l _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)⟩

private theoremₛ ra_ac_image_sigma1_l : Pr_sigma1_d ra_ac_image_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded (.conj (pr_swc_delta_l ..) (.pure (rd_entry0_delta_l ..)))

private theoremₛ ra_ac_image_read_l {ω A B α c C R n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (cuts : ∀ U, M.mem U C → M.TransitiveSet U → ∀ D, Ra_cut_d B U D → M.mem D C)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 6)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (η.bound 2).val n F r) (hi : M.mem (η.bound 3).val ω) :
    Formula.satisfies η ra_ac_image_m ↔
      ∃ x : {y // M.mem y C}, Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C
        (η.bound 1).val (η.bound 2).val (η.bound 3).val (η.bound 4).val x.val ∧
        Rd_entry_d x.val (η.bound 0).val (η.bound 5).val := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have arrow {d} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (x y f : Term d) :
      Formula.satisfies ρ (pr_base_m (rd_entry0_m x y f)) ↔
        Rd_entry_d (x.eval ρ).val (y.eval ρ).val (f.eval ρ).val := by
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tr _ _ (rd_entry0_delta_l ..)]
    simpa only [pr_eval_l] using (rd_entry0_sat_l (ZF.modelsKP Z).1 (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) ρ) x y f)
  have read : Formula.satisfies η ra_ac_image_m ↔
      ∃ x U D S W : {v // M.mem v C},
        (Ra_cut_d B U.val D.val ∧ Ra_swc_d (ZF.modelsKP Z) x.val U.val D.val S.val W.val
          (η.bound 1).val (η.bound 2).val (η.bound 3).val (η.bound 4).val) ∧
        Rd_entry_d x.val (η.bound 0).val (η.bound 5).val := by
    simp only [ra_ac_image_m, rt_exists_m, ra_ac_image_body_m,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, pr_swc_sat_l (ZF.modelsKP Z) hs tr, arrow]
    rfl
  have certify (x : {v // M.mem v C}) :=
    ja_s1_witness_cert_of_cuts_l Z hw oa lev hs cuts ha (η.bound 2).property
      (η.bound 1).property hi x.property (s := (η.bound 4).val)
  rw [read]
  constructor
  · rintro ⟨x, U, D, S, W, cert, edge⟩
    exact ⟨x, (certify x).mpr ⟨U,D,S,W,cert⟩, edge⟩
  · rintro ⟨x, truth, edge⟩
    obtain_dep ⟨U, D, S, W, cert⟩ := (certify x).mp truth
    exact ⟨x, U, D, S, W, cert, edge⟩

/-- 允许在同一 Jensen 载体上取带主码的约化。内部单射若把该约化的第一投射
    缩到更小序数，局部真值表定义遗漏集的像，层内分离再由原单射恢复遗漏集。 -/
theoremₛ Ra_pr1_d.no_small_injection_of_cuts_l {ω A B α c C R ρ κ f : M.Domain}
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (cuts : ∀ U, M.mem U C → M.TransitiveSet U → ∀ D, Ra_cut_d B U D → M.mem D C)
    (lt : M.mem κ ρ) (fC : M.mem f C) : ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ κ := by
  intro inj
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have sub : M.MemberSubset ρ C := fun x hx =>
    (inj.1.2.2 x hx).elim fun y q => (rd_entry_transitive_l tr fC q.2).1
  obtain_dep ⟨D, absent, a, n, F, r, b, s, u, i, ha, bw, fn, uC, iw, spec⟩ := hρ.2.1
  have aC := ja_sformula_mem_l Z hw oa lev uC ha.1
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1 uC bw fn
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have iC := ja_natural_mem_l Z lev uC ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw))
  let p : {y // M.mem y C} := ⟨u, uC⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5 :=
    ⟨fun j => [p, ⟨a,aC⟩, ⟨i,iC⟩, ⟨s,sC⟩, ⟨f,fC⟩].get j, fun _ => p⟩
  obtain_dep ⟨a', n', F', r', i', b', s', ha', iw', bw', fn', read⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) uC ra_ac_image_sigma1_l ra_ac_image_closed_l η
      (fun j => (η.bound j).property)
  obtain_dep ⟨E, eC, sep⟩ := hρ.separation_l Z lt ha' bw' fn' uC iw'
  have image y : M.mem y E ↔ M.mem y κ ∧ ∃ x, M.mem x D ∧ Rd_entry_d x y f := by
    refine (sep y).trans (and_congr_right fun hy => ?_)
    let z : {y // M.mem y C} := ⟨y, sub y (hρ.1.transitive κ lt y hy)⟩
    have sat : Formula.satisfies (η.push z) ra_ac_image_m ↔
        ∃ x : {v // M.mem v C}, Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a i s x.val ∧ Rd_entry_d x.val y f :=
      ra_ac_image_read_l Z hw oa lev hs cuts (η.push z) ha iw
    refine ((read z).trans sat).trans ⟨?_, ?_⟩
    · rintro ⟨x, q, h⟩
      exact ⟨x.val, (spec _).mpr ⟨inj.1.input_mem_of_pairMember h, q⟩, h⟩
    · rintro ⟨x, dx, h⟩
      obtain ⟨xρ, q⟩ := (spec x).mp dx
      exact ⟨⟨x, sub x xρ⟩, q, h⟩
  obtain_dep ⟨T, tC, tt, fT⟩ := ja_transitive_enclosure_l Z lev fC
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ξ : Env M 2 := ⟨Fin.cases E (fun _ => f), fun _ => f⟩
  have cut x : ψ.toUnarySchema.denote ξ x ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZF.modelsKP Z).1]
    rfl
  obtain_dep ⟨U, uC', recovered⟩ := ja_separation_l Z oa lev tC ψ ξ (Fin.cases eC (fun _ => fC))
  have eq : U = D := by
    apply Z.1.eq_of_same_members
    intro x
    refine ((recovered x).trans (and_congr_right fun _ => cut x)).trans ⟨?_, ?_⟩
    · rintro ⟨_, y, ye, xy⟩
      obtain_dep ⟨_, z, zd, zy⟩ := (image y).mp ye
      exact (inj.2 x z y xy zy).symm ▸ zd
    · intro dx
      obtain_dep ⟨y, yκ, xy⟩ := inj.1.2.2 x ((spec x).mp dx).1
      exact ⟨(rd_entry_transitive_l tt fT xy).1, y, (image y).mpr ⟨yκ,x,dx,xy⟩, xy⟩
  exact absent (eq ▸ uC')

end YesMetaZFC.SetTheory.InnerModel
