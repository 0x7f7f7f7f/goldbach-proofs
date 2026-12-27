import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryFactor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowClosure
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawOwnedCopy

/-! # Jensen–Steel 4.11 的有界主动代表池

平稳壳给出的同一个 Σ₁ 因子搬运有限支撑字母表、扩张子、代表图、
代表关系和有界塌缩。有限支撑空间的完备性在两侧的传递载体上读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

private noncomputable def js_fseq_space_s : Delta0UnarySchema 3 := {
  code := closedₛ .iff (.mem .newest (.bound 1))
    (Formula.existsMem (.bound 3) (fn0_m .newest (.bound 3) (.bound 1)))
  delta0 := deltaₛ .iff (.mem ..) (.existsMem _ (fn0_delta_l ..)) }

section Support

variable (Z : M.Models ZF)

private def js_fseq_env_l (ω L U : M.Domain) : Env M 3 :=
  ⟨Fin.cases U (Fin.cases L (fun _ => ω)), fun _ => ω⟩

private theoremₛ js_fseq_space_read_l {ω L U X}
    (hw : M.IsOmega ω) (trans : M.TransitiveSet X) (closed : Rd_closed_d X)
    (alphabet : M.mem L X) (collection : M.mem U X) :
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L U ↔
      ∀ s, M.mem s X → js_fseq_space_s.denote (js_fseq_env_l ω L U) s := by
  have read s : js_fseq_space_s.denote (js_fseq_env_l ω L U) s ↔
      (M.mem s U ↔ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n L) := by
    have native : js_fseq_space_s.denote (js_fseq_env_l ω L U) s ↔
        (M.mem s U ↔ ∃ n, M.mem n ω ∧ Fn0_d n L s) := by
      simp only [schema_read, js_fseq_space_s, Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff, fn0_sat_l Z.1]
      rfl
    exact native.trans (iff_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fn0_function_l (ZF.modelsKP Z), fn0_of_function_l (ZF.modelsKP Z)⟩))
  refine ⟨fun space s _ => (read s).mpr (space s), fun inside s => ?_⟩
  refine ⟨fun hs => ((read s).mp (inside s (trans U collection s hs))).mp hs, ?_⟩
  rintro ⟨n, hn, fn⟩
  have sn := rd_finite_seq_mem_l Z hw closed alphabet hn (fn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (trans L alphabet))
  exact ((read s).mp (inside s sn)).mpr ⟨n, hn, fn⟩

/-- The image of the finite sequence space accounts for all target finite
    sequences over the image alphabet, including supports outside the map's range. -/
private theoremₛ js_s1_fseq_map_l {c X P R d Y Q S f ω L L' U U'}
    (mx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X P R) (my : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Q S)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S f mx.1 my.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (cx : Rd_closed_d X) (cy : Rd_closed_d Y) (hw : M.IsOmega ω)
    (ww : Rd_entry_d ω ω f) (ll : Rd_entry_d L L' f) (uu : Rd_entry_d U U' f) :
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L U ↔ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L' U' := by
  have source := js_fseq_space_read_l Z hw tx cx
    (map.inject.1.input_mem_of_pairMember ll) (map.inject.1.input_mem_of_pairMember uu)
  have target := js_fseq_space_read_l Z hw ty cy
    (map.inject.1.output_mem_of_pairMember ll) (map.inject.1.output_mem_of_pairMember uu)
  have moved := map.forall_l (ZF.modelsKP Z) mx my tx ty js_fseq_space_s
    (js_fseq_env_l ω L U) (js_fseq_env_l ω L' U') (Fin.cases uu (Fin.cases ll (fun _ => ww)))
  exact source.trans (moved.trans target.symm)

end Support

variable (V : M.Models ZFC)

/-- The actual 4.11 factor reflects the bounded representative collapse of a
    short active extender. Its support space, node relation and evaluation graph
    use the images of the same original fields. -/
theoremₛ js_stack_stationary_active_pool_l
    {ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E D₀ Q₀ Y₀ v₀ U₀ : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (stationary : Oc_stationary_d Ω S)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a C) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c C A R)
    (oβ : M.IsOrdinal β) (order : Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : Ra_sw_hull_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A C L T C)
    (base : Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S → Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b →
      M.mem b w ∧ Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X ω) (embed : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P C A e)
    (trans : M.TransitiveSet X) (closed : Rd_closed_d X) (fix : Rd_entry_d ω ω e)
    (objects : ∀ i : Fin 11, M.mem ([κ, ℓ, K₀, N, B₀, E, D₀, Q₀, Y₀, v₀, U₀].get i) X)
    (sequences : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ℓ U₀) :
    ∃ γ H B D j b f, ∃ image : Fin 11 → M.Domain,
      M.mem γ S ∧ Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b ∧ M.mem b w ∧ Ja_value_d F b B ∧
      M.mem B W ∧ Ra_cut_d F B D ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P B D f ∧
      (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y j) ∧
      (∀ i : Fin 11, Rd_entry_d ([κ, ℓ, K₀, N, B₀, E, D₀, Q₀, Y₀, v₀, U₀].get i) (image i) f) ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω (image 1) (image 10) ∧
      (Eb_collapse_d ω κ ℓ K₀ N B₀ E D₀ Q₀ Y₀ v₀ ↔ Eb_collapse_d ω (image 0) (image 1)
        (image 2) (image 3) (image 4) (image 5) (image 6) (image 7) (image 8) (image 9)) ∧
      ∀ u u' x x', Rd_entry_d u u' f → Rd_entry_d x x' f →
        (Rd_entry_d u x Q₀ ↔ Rd_entry_d u' x' (image 7)) ∧
        (Rd_entry_d u x v₀ ↔ Rd_entry_d u' x' (image 9)) := by
  obtain_dep ⟨γ, H, B, D, j, b, f, γS, wγ, core, bw, segment, inside, trace, factor, graph, compose⟩ :=
    js_stack_stationary_initial_factor_l V hw wΩ regular stationary wΩ oa level model oβ order
      seed generated base good count embed
  have ffω : Rd_entry_d ω ω f := (graph ω ω).mpr ⟨ω, fix, core.fixed ω wγ⟩
  obtain_dep ⟨sx, RX, sb, RB, mx, mb, map⟩ := factor
  let original : Fin 11 → M.Domain := fun i => [κ, ℓ, K₀, N, B₀, E, D₀, Q₀, Y₀, v₀, U₀].get i
  have points (i : Fin 11) := map.inject.1.2.2 (original i) (objects i)
  let image (i : Fin 11) := Classical.choose (points i)
  have images (i : Fin 11) : Rd_entry_d (original i) (image i) f := (Classical.choose_spec (points i)).2
  have tb := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l V)) segment
  have cb := (ja_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l V)) core.level.1 segment).1
  have seq' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω (image 1) (image 10) :=
    (js_s1_fseq_map_l (ZFC.models_zf_l V) mx mb map trans tb closed cb hw ffω (images 1) (images 10)).mp sequences
  let ρ : Env M 12 := ⟨Fin.cases ω original, fun _ => ω⟩
  let η : Env M 12 := ⟨Fin.cases ω image, fun _ => ω⟩
  let φ : Formula 1 12 := eb_collapse_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
  have read (τ : Env M 12) (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (τ.bound 0) (τ.bound 2) (τ.bound 11)) :
      Formula.satisfies τ φ ↔ Eb_collapse_d (τ.bound 0) (τ.bound 1) (τ.bound 2) (τ.bound 3)
        (τ.bound 4) (τ.bound 5) (τ.bound 6) (τ.bound 7) (τ.bound 8) (τ.bound 9) (τ.bound 10) :=
    eb_collapse_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) τ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) seq
  have moved := spred_s1_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZF.modelsKP (ZFC.models_zf_l V)) mx mb map trans tb (p := φ) (eb_collapse_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) ρ η (Fin.cases ffω images)
  have collapse := (read ρ sequences).symm.trans (moved.trans (read η seq'))
  refine ⟨γ, H, B, D, j, b, f, image, γS, core, bw, segment, inside, trace,
    ⟨sx, RX, sb, RB, mx, mb, map⟩, compose, images, seq', collapse, ?_⟩
  intro u u' x x' uu xx
  have bounded := map.s0_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  exact ⟨bounded.entry_l (ZF.modelsKP (ZFC.models_zf_l V)) mx mb trans tb uu xx (images 7),
    bounded.entry_l (ZF.modelsKP (ZFC.models_zf_l V)) mx mb trans tb uu xx (images 9)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
