import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteSupportDerivation

/-! # 4.31 的有限支撑投影

源内实际坐标图和拉回集合分别用有界公式传到逆坍塌的目标。
在像内种子处求值的判据给出同一逆坍塌导出测度的协调律。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_thick_hull_projection_image_l
    {ω ν image B X R' R d c j m n q H H' D D' p p' : M.Domain}
    (hω : M.IsOmega ω) (transB : M.TransitiveSet B) (transX : M.TransitiveSet X)
    (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R') (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (hm : Rd_entry_d m m j) (hn : Rd_entry_d n n j) (hq : Rd_entry_d q q j)
    (hν : Rd_entry_d ν image j)
    (hH : Rd_entry_d H H' j) (hD : Rd_entry_d D D' j) (hp : Rd_entry_d p p' j)
    (graph : ∀ s t, Rd_entry_d s t p ↔ M.mem s H ∧ Cp0_d m n ν q s t) :
    ∀ s, M.mem s H' → ∀ t, M.mem t D' →
      (Rd_entry_d s t p' ↔ Cp0_d m n image q s t) := by
  let φ : Formula 1 7 := Formula.forallMem (.bound 2) (Formula.forallMem (.bound 2)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 2))
      (cp0_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 1) .newest)))
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω transB transX modelB modelX map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (cp0_delta_l ..))))
    ⟨Fin.cases p (Fin.cases D (Fin.cases H (Fin.cases q (Fin.cases ν
      (Fin.cases n (fun _ => m)))))), fun _ => m⟩
    ⟨Fin.cases p' (Fin.cases D' (Fin.cases H' (Fin.cases q (Fin.cases image
      (Fin.cases n (fun _ => m)))))), fun _ => m⟩
    (Fin.cases hp (Fin.cases hD (Fin.cases hH (Fin.cases hq (Fin.cases hν
      (Fin.cases hn (fun _ => hm)))))))
  simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
    rd_entry0_sat_l (ZFC.models_zf_l V).1, cp0_sat_l (ZFC.models_zf_l V).1] at transfer
  exact transfer.mp (fun s hs t _ => (graph s t).trans
    ⟨And.right, fun h => ⟨hs, h⟩⟩)

private theoremₛ js_thick_hull_projection_pullback_image_l
    {ω B X R' R d c j H H' A A' C C' p p' : M.Domain}
    (hω : M.IsOmega ω) (transB : M.TransitiveSet B) (transX : M.TransitiveSet X)
    (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R') (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (hH : Rd_entry_d H H' j) (hA : Rd_entry_d A A' j)
    (hC : Rd_entry_d C C' j) (hp : Rd_entry_d p p' j)
    (pull : ∀ s, M.mem s C ↔ M.mem s H ∧ ∃ t, M.mem t A ∧ Rd_entry_d s t p) :
    ∀ s, M.mem s H' → (M.mem s C' ↔ ∃ t, M.mem t A' ∧ Rd_entry_d s t p') := by
  let φ : Formula 1 4 := Formula.forallMem .newest
    (.iff (.mem .newest (.bound 2))
      (Formula.existsMem (.bound 3) (rd_entry0_m (.bound 1) .newest (.bound 5))))
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω transB transX modelB modelX map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem _ _) (.existsMem _ (rd_entry0_delta_l ..))))
    ⟨Fin.cases H (Fin.cases C (Fin.cases A (fun _ => p))), fun _ => H⟩
    ⟨Fin.cases H' (Fin.cases C' (Fin.cases A' (fun _ => p'))), fun _ => H'⟩
    (Fin.cases hH (Fin.cases hC (Fin.cases hA (fun _ => hp))))
  simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1] at transfer
  exact transfer.mp (fun s hs => (pull s).trans ⟨And.right, fun h => ⟨hs, h⟩⟩)

/-- 同一逆坍塌的两个派生集合由实际有限投影及其逆像联系。 -/
theoremₛ js_thick_hull_derived_finite_support_projection_l
    {ω ν image K K' X B R R' c d j L m n q a b D D' H H' P Q U W A : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (cover : Ea_subset_d ω ν X B)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hν : Rd_entry_d ν image j)
    (hL : M.MemberSubset L image)
    (hm : M.mem m ω) (hn : M.mem n ω) (hq : Fn0_d m n q)
    (hab : Cp0_d m n L q a b)
    (spaceD : Ep_space_d ν m D) (spaceH : Ep_space_d ν n H)
    (hjD : Rd_entry_d D D' j) (hjH : Rd_entry_d H H' j)
    (ha : M.mem a H') (hb : M.mem b D')
    (hP : ∀ T, M.mem T P ↔ M.mem T X ∧ M.MemberSubset T D)
    (hQ : ∀ T, M.mem T Q ↔ M.mem T X ∧ M.MemberSubset T H)
    (readU : ∀ T, M.mem T U ↔ M.mem T P ∧ ∃ T', Rd_entry_d T T' j ∧ M.mem b T')
    (readW : ∀ T, M.mem T W ↔ M.mem T Q ∧ ∃ T', Rd_entry_d T T' j ∧ M.mem a T')
    (hA : M.mem A P) :
    ∃ p p' C, M.mem p B ∧ Fn0_d H D p ∧ Rd_entry_d p p' j ∧ Rd_entry_d a b p' ∧
      (∀ s t, Rd_entry_d s t p ↔ M.mem s H ∧ Cp0_d m n ν q s t) ∧
      M.mem C Q ∧ Es_pull_d m n ν q A C ∧ (M.mem C W ↔ M.mem A U) := by
  have tx := source.transitive
  have tb := target.transitive
  have hω := source.omega
  have mB := tb ω target.omega_mem m hm
  have nB := tb ω target.omega_mem n hn
  have fixed := map.natural_l (ZFC.models_zf_l V) hω tb tx modelB modelX target.omega_mem
  have qB := (target.read_source_l (ZFC.models_zf_l V)).functions m n q hm (tb n nB) hq
  have qFixed := map.fixed_function_l (ZFC.models_zf_l V) hω tb tx modelB modelX (fixed m hm)
    (fun i hi => fixed i (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) m hm i hi)) nB qB hq
    (fun i r ir => fixed r (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) n hn r (hq.bound_l ir).2))
  have HB := map.1.1.input_mem_of_pairMember hjH
  obtain_dep ⟨p, pB, fp, graph⟩ := sc_reindex_l (ZFC.models_zf_l V) hω tb modelB target.theory
    mB nB target.cardinal_mem qB HB hq spaceD spaceH
  obtain_dep ⟨p', _, hjp⟩ := map.1.1.2.2 p pB
  have imageGraph := js_thick_hull_projection_image_l V hω tb tx modelB modelX map
    (fixed m hm) (fixed n hn) qFixed hν hjH hjD hjp graph
  have imageValue := (imageGraph a ha b hb).mpr (cp0_mono_l hL hab)
  have fp' := (map.function_l (ZFC.models_zf_l V) hω tb tx modelB modelX hjH hjD hjp).mp fp
  have Adata := (hP A).mp hA
  have AB := cover m D A hm spaceD Adata.2 Adata.1
  obtain_dep ⟨A', _, hjA⟩ := map.1.1.2.2 A AB
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => p), fun _ => p⟩
  let φ : UnarySchema 2 := { code := closedₛ (Formula.existsMem (.bound 1)
    (rd_entry0_m (.bound 1) .newest (.bound 3))) }
  have test s : φ.denote ρ s ↔ ∃ t, M.mem t A ∧ Rd_entry_d s t p := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1]
    rfl
  obtain_dep ⟨C, CB, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω tb modelB target.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..)) ρ (Fin.cases AB (fun _ => pB)) HB
  have pull s : M.mem s C ↔ M.mem s H ∧ ∃ t, M.mem t A ∧ Rd_entry_d s t p :=
    (spec s).trans (and_congr_right fun _ => test s)
  have CQ := (hQ C).mpr ⟨inside C CB, fun s hs => ((pull s).mp hs).1⟩
  obtain_dep ⟨C', _, hjC⟩ := map.1.1.2.2 C CB
  have imagePull := js_thick_hull_projection_pullback_image_l V hω tb tx modelB modelX map
    hjH hjA hjC hjp pull
  have valueTest : M.mem a C' ↔ M.mem b A' := (imagePull a ha).trans
    ⟨fun ⟨t, ht, edge⟩ => ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fp').1.2 a t b edge imageValue) ▸ ht,
      fun ht => ⟨b, ht, imageValue⟩⟩
  have derived {T T' J F seed : M.Domain}
      (read : ∀ S, M.mem S F ↔ M.mem S J ∧ ∃ S', Rd_entry_d S S' j ∧ M.mem seed S')
      (hTJ : M.mem T J) (hjT : Rd_entry_d T T' j) : M.mem T F ↔ M.mem seed T' := by
    constructor
    · intro hT
      obtain_dep ⟨_, S', hjS, hseed⟩ := (read T).mp hT
      exact (map.1.1.1.2 T S' T' hjS hjT) ▸ hseed
    · intro hseed
      exact (read T).mpr ⟨hTJ, T', hjT, hseed⟩
  refine ⟨p, p', C, pB, fp, hjp, imageValue, graph, CQ, ?_,
    (derived readW CQ hjC).trans (valueTest.trans (derived readU hA hjA).symm)⟩
  intro s
  exact (pull s).trans
    ⟨fun ⟨hs, t, ht, st⟩ => ⟨(spaceH s).mp hs, t, ht, ((graph s t).mp st).2⟩,
      fun ⟨hs, t, ht, st⟩ => ⟨(spaceH s).mpr hs, t, ht, (graph s t).mpr ⟨(spaceH s).mpr hs, st⟩⟩⟩

/-- 索引图的每一行保留 4.31 派生集合的回读式时，实际投影给出源协调律。 -/
theoremₛ js_thick_hull_derived_finite_support_coherent_l
    {ω ν image K K' X B R R' c d j L F hull Fc : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (hν : M.IsOrdinal ν)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hνj : Rd_entry_d ν image j)
    (hL : M.MemberSubset L image)
    (rows : ∀ n a U, M.mem n ω → Fn0_d n L a → Rd_entry_d a U F →
      ∃ D D' P, Ep_space_d ν n D ∧ Rd_entry_d D D' j ∧ M.mem a D' ∧
        (∀ T, M.mem T P ↔ M.mem T X ∧ M.MemberSubset T D) ∧
        (∀ T, M.mem T U ↔ M.mem T P ∧ ∃ T', Rd_entry_d T T' j ∧ M.mem a T')) :
    Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν L X F := by
  have unaryCover (A : M.Domain) (hAX : M.mem A X) (hAν : M.MemberSubset A ν) : M.mem A B := by
    obtain_dep ⟨pre, _, hpre⟩ := hullProperty A hAX hAν
    exact (collapse.function.bound_l hpre).2
  have cover : Ea_subset_d ω ν X B :=
    ea_subset_cover_l (ZFC.models_zf_l V) source target hν unaryCover (fun _ _ _ _ _ _ hA => inside _ hA)
  intro m n q a b U W A hm hn hAX hq ha hab haW hbU hAD
  obtain_dep ⟨H, H', Q, spaceH, hjH, haH', hQ, readW⟩ := rows n a W hn ha haW
  obtain_dep ⟨D, D', P, spaceD, hjD, hbD', hP, readU⟩ := rows m b U hm hab.1 hbU
  have hA := (hP A).mpr ⟨hAX, fun t ht => (spaceD t).mpr (hAD t ht)⟩
  obtain_dep ⟨_, _, C, _, _, _, _, _, _, pull, coherence⟩ :=
    js_thick_hull_derived_finite_support_projection_l V source target modelX modelB inside cover
      map hνj hL hm hn hq hab spaceD spaceH hjD hjH haH' hbD' hP hQ readU readW hA
  exact ⟨C, pull, coherence⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
