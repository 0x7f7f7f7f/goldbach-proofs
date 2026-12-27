import Conjectures.YesMetaSetTheory.StackingCertifiedLimitActivation.CertifiedLimitActivation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers
import Conjectures.YesMetaSetTheory.StackingCertifiedSuccessorFragment.ExtenderFactor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 认证主动阶段的较早截取

沿原短因子识别切点。在长目标中将较早片段的成员关系编码为小序数的
子集。可接受性迫使同一个编码已经属于短层，再用短层内的纤维图还原
原片段，包括值为空集的测量行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Stacking_fragment_code_hit_d / stacking_fragment_code_hit_m
    (Q χ D W G f i) in M using ext :=
  ⟪∃ p ∈ Q, rd_entry0_sat_l(p, i, f) ∧
    (∃ t ∈ χ, ∃ x ∈ D, kpair0_sat_l(p, t, x) ∧
      (∃ y ∈ W, rd_entry0_sat_l(x, y, G) ∧ t ∈ y))⟫

private theoremₛ stacking_fragment_code_hit_delta_l {n} (Q χ D W G f i : Term n) :
    (stacking_fragment_code_hit_m Q χ D W G f i).IsDelta0 := by
  refine .existsMem _ (.conj (rd_entry0_delta_l ..) ?_)
  refine .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_))
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))

/-- 一个较早片段的成员表可以用短层内的编号编码。若编号严格小于长层
    保持的基数，长层可接受性把原编码及其解出的片段降到短层。 -/
theoremₛ stacking_capture_small_fragment_l
    {E a T b N α χ D W₀ H G Q ρ f : M.Domain}
    (oa : M.IsOrdinal a) (longLevel : Ja_value_d E a T) (acc : Ra_acceptable_d (ZF.modelsKP Z) E a)
    (ba : M.mem b a) (shortLevel : Ja_value_d E b N)
    (oα : M.IsOrdinal α) (αN : M.mem α N) (ρα : M.mem ρ α)
    (noSmall : ∀ h, M.mem h T → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h α ρ)
    (χN : M.mem χ N) (dN : M.mem D N) (qN : M.mem Q N) (fN : M.mem f N)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q χ D) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q ρ)
    (hFn : Fn0_d D W₀ H) (fragment : Je_fragment_d χ H G) (gT : M.mem G T) :
    M.mem G N := by
  let L := ZF.models_kpi_l Z
  have ob := oa.mem ba
  have trN := ja_value_trans_l L shortLevel
  have into := ja_value_mono_l L (oa.transitive b ba) shortLevel longLevel
  have ρN := trN α αN ρ ρα
  obtain_dep ⟨W, wT, ran⟩ := (ja_value_closed_l L oa longLevel).1.exists_l (ZF.modelsKP Z) .range gT gT gT
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ stacking_fragment_code_hit_m (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ stacking_fragment_code_hit_delta_l .. }
  let env : Env M 6 :=
    ⟨Fin.cases Q (Fin.cases χ (Fin.cases D (Fin.cases W (Fin.cases G (fun _ => f))))), fun _ => ρ⟩
  have sat i : φ.denote env i ↔ Stacking_fragment_code_hit_d Q χ D W G f i :=
    readₛ stacking_fragment_code_hit_sat_l Z.1 ..
  obtain_dep ⟨C, cT, code⟩ := ja_separation_l Z oa longLevel (into ρ ρN) φ env
    (Fin.cases (into Q qN) (Fin.cases (into χ χN) (Fin.cases (into D dN)
      (Fin.cases wT (Fin.cases gT (fun _ => into f fN))))))
  have cN := ra_acceptable_initial_subset_l Z oa longLevel acc ba shortLevel
    (oα.mem ρα) ρN (into α αN) (trN α αN) noSmall cT (fun i hi => ((code i).mp hi).1)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let params : Env M 2 := ⟨Fin.cases C (fun _ => f), fun _ => C⟩
  have decode p : ψ.denote params p ↔ ∃ i, M.mem i C ∧ Rd_entry_d p i f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨R, rN, relation⟩ := ja_separation_l Z ob shortLevel qN ψ params (Fin.cases cN (fun _ => fN))
  have entry t x : Rd_entry_d t x R ↔
      M.mem t χ ∧ M.mem x D ∧ ∃ y, Rd_entry_d x y G ∧ M.mem t y := by
    constructor
    · rintro ⟨p, tag, pR⟩
      obtain_dep ⟨i, iC, pi⟩ := (decode p).mp ((relation p).mp pR).2
      obtain_dep ⟨p', _, p'i, t', tχ, x', xD, tag', y, _, xy, ty⟩ :=
        (sat i).mp ((code i).mp iC).2
      obtain rfl := numbering.2 p p' i pi p'i
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨tχ, xD, y, xy, ty⟩
    · rintro ⟨tχ, xD, y, xy, ty⟩
      obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t x
      have pQ := (product p).mpr ⟨t, tχ, x, xD, tag⟩
      obtain_dep ⟨i, iρ, pi⟩ := numbering.1.2.2 p pQ
      have iC := (code i).mpr ⟨iρ, (sat i).mpr
        ⟨p, pQ, pi, t, tχ, x, xD, tag, y, (ran y).mpr ⟨x, xy⟩, xy, ty⟩⟩
      exact ⟨p, tag, (relation p).mpr ⟨pQ, (decode p).mpr ⟨i, iC, pi⟩⟩⟩
  obtain_dep ⟨domain, small, single⟩ := fragment.domain_l (ZF.modelsKP Z) hFn
  have fiber {x z} (xz : Rd_entry_d x z G) : Rd_fiber_d R x z := by
    have xD := (domain x).mpr ⟨z, xz⟩
    intro t
    refine ⟨fun tz => (entry t x).mpr ⟨small x z xz t tz, xD, z, xz, tz⟩, ?_⟩
    rintro h
    obtain_dep ⟨_, _, y, xy, ty⟩ := (entry t x).mp h
    exact single x y z xy xz ▸ ty
  obtain_dep ⟨J, jN, jFn, read⟩ := ja_fiber_graph_l Z ob shortLevel dN rN
  have same x z : Rd_entry_d x z J ↔ Rd_entry_d x z G := by
    refine ⟨fun xz => ?_, fun xz => (read x z).mpr ⟨(domain x).mpr ⟨z, xz⟩, fiber xz⟩⟩
    obtain_dep ⟨xD, zFiber⟩ := (read x z).mp xz
    obtain_dep ⟨y, xy⟩ := (domain x).mp xD
    have eq := Z.1.eq_of_same_members y z fun t => ((fiber xy) t).trans (zFiber t).symm
    exact eq ▸ xy
  have graphEq : J = G := Z.1.eq_of_same_members J G fun p => by
    constructor
    · intro pJ
      obtain_dep ⟨x, _, z, _, tag⟩ := jFn.1 p pJ
      obtain_dep ⟨q, qTag, qG⟩ := (same x z).mp ⟨p, tag, pJ⟩
      exact kpair_unique_l M Z.1 qTag tag ▸ qG
    · intro pG
      obtain_dep ⟨x, z, tag⟩ := fragment.rows_l pG
      obtain_dep ⟨q, qTag, qJ⟩ := (same x z).mpr ⟨p, tag, pG⟩
      exact kpair_unique_l M Z.1 qTag tag ▸ qJ
  exact graphEq ▸ jN

/-- 引理 2.12 中保留同一个主动顶扩张子。短主图的切点沿原交换三角
    成为长图的切点，最早缺失性给出长层中的实际片段，小编号使它也
    属于激活前的短层。 -/
theoremₛ Stacking_limit_activation_d.capture_small_cutpoint_l
    {ξ F σ τ B b N P η κ H p s r V E a T α γ A E₀ a₀ c R d S e U q k j
      χ D W Full Q ρ f : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (oa : M.IsOrdinal a) (ba : M.mem b a) (longLevel : Ja_value_d E a T)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E a) (trace : Ra_cut_d E N P)
    (sourceLevel : Ja_value_d E₀ a₀ A)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E₀ R) (short : Spred_d (kp_pair_l (ZF.modelsKP Z)) d N E S) (long : Spred_d (kp_pair_l (ZF.modelsKP Z)) e T E U)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 short.1)
    (factor : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e U k short.1 long.1)
    (comp : LargeCardinal.It_comp_d q k j) (jFn : Fn0_d A T j)
    (oα : M.IsOrdinal α) (height : Ra_height_d η N) (αη : M.mem α η)
    (qMove : Rd_entry_d κ α q) (kMove : Rd_entry_d α γ k)
    (fixed : ∀ t, M.mem t α → Rd_entry_d t t k)
    (cut : Je_cutpoint_d A κ α q χ)
    (earlier : ∀ t, M.mem t α → Je_cutpoint_d A κ γ j t →
      ∃ G, M.mem G T ∧ Je_fragment_d t H G)
    (hFn : Fn0_d D W H) (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H q D) (selected : Je_fragment_d α Full H)
    (ρα : M.mem ρ α) (noSmall : ∀ h, M.mem h T → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h α ρ)
    (dN : M.mem D N) (qN : M.mem Q N) (fN : M.mem f N)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q χ D) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q ρ) :
    ∃ G, M.mem G N ∧ M.mem G T ∧ Je_fragment_d χ H G ∧ Je_fragment_d χ Full G ∧
      ∀ x z, Rd_entry_d x z G ↔ M.mem x D ∧ ∃ y, Rd_entry_d x y q ∧ Ra_cut_d χ y z := by
  let L := ZF.models_kpi_l Z
  have agree x (xN : M.mem x N) : M.mem x V ↔ M.mem x E :=
    (((ra_cut_iff_l.mp step.carrier_trace x).trans (and_iff_right xN)).symm).trans
      ((ra_cut_iff_l.mp trace x).trans (and_iff_right xN))
  have shortLevel := ja_value_congr_l L (oa.mem ba) step.carrier_level agree
  have trN := ja_value_trans_l L shortLevel
  have αN := ((height α).mp αη).1
  have commute {x u v} (xu : Rd_entry_d x u q) (xv : Rd_entry_d x v j) : Rd_entry_d u v k := by
    obtain_dep ⟨w, xw, wv⟩ := (comp.2 x v).mp xv
    have eq := qMap.inject.1.1.2 x w u xw xu
    exact eq ▸ wv
  have longCut := (je_cutpoint_factor_iff_l (ZF.modelsKP Z) src short long qMap factor
    (ja_value_trans_l L sourceLevel) trN (ja_value_trans_l L longLevel)
    oα cut.1 qMove kMove fixed jFn commute).mp cut
  obtain_dep ⟨G, gT, part⟩ := earlier χ cut.1 longCut
  have gN := stacking_capture_small_fragment_l Z oa longLevel acc ba shortLevel oα αN ρα noSmall
    (trN α αN χ cut.1) dN qN fN product numbering hFn part gT
  refine ⟨G, gN, gT, part, Je_fragment_d.nested_l (ZF.modelsKP Z) (oα.transitive χ cut.1) selected part, ?_⟩
  intro x z
  refine (part.entry_l (ZF.modelsKP Z)).trans ⟨?_, ?_⟩
  · rintro ⟨y, xy, cutValue⟩
    obtain_dep ⟨xD, qxy⟩ := (restrict.2 x y).mp xy
    exact ⟨xD, y, qxy, cutValue⟩
  · rintro ⟨xD, y, xy, cutValue⟩
    exact ⟨y, (restrict.2 x y).mpr ⟨xD, xy⟩, cutValue⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
