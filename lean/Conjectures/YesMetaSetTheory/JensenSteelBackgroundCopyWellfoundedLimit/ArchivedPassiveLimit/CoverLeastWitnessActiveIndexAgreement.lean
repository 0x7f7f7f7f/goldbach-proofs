import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveTopCompletedCut
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.ActiveTopCut
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCode
import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerPrefixAgreement.UltrapowerExchangePiece

/-! # Claim 5.4 的活动索引行与后继截口

从完成行及其初段因子读出规范短图。用较大字母表上的有限幂一致性搬运
小字母表上的有界代表，给出两份实际超幂中共同像层的隶属关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际索引行的短图与顶图的规范截取相同，且主动谓词在阈值后继截口内
    读取同一短测度图。这里不把 Jensen 索引 `l`、临界点 `κ`、支撑 `ν` 或
    树长视为同一个坐标。 -/
theoremₛ js_least_witness_active_indexed_row_successor_agreement_l
    {E α X Yshift ω κ L K R S Ftop j zero one A r l H ν θ G Fshort : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (shift : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νX : M.mem ν X)
    (rX : M.mem r X) (rE : M.mem r E)
    (row : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (νl : M.mem ν l)
    (shortGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Fshort)
    (restriction : ∀ a U, Rd_entry_d a U Fshort ↔
      (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H)
    (backgroundCut : Momega_support_cut_d ω ν Ftop G)
    (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X j H)
    (successor : M.SuccessorOf θ ν) :
    Fshort = G ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨G₀, _, _, _, topCut, fullCut, _, _, _, _, _, _, measure, _⟩ :=
    sharp4MOmega_active_completed_cut_l Z oa lev source shift top family active ne
      zeroX oneX oL κν νL νX rX rE row ol νl seed
  have shortCut : Momega_support_cut_d ω ν H Fshort :=
    Momega_support_cut_d.of_entries_l Z.1 (fun p hp => shortGraph.1 p hp) restriction
  have sameShort : Fshort = G₀ := shortCut.unique_l Z.1 fullCut
  have sameBackground : G₀ = G := topCut.unique_l Z.1 backgroundCut
  subst G
  have cutClosed : M.MemberSubset θ X := by
    intro T hT
    rcases (successor T).mp hT with hTν | same
    · exact source.transitive ν νX T hTν
    · exact (Z.1.eq_of_same_members T ν same).symm ▸ νX
  refine ⟨sameShort, ?_⟩
  intro n a T hn ha hT
  exact measure n a T hn ha (cutClosed T hT)

/-- 把小字母表上的代表补成大字母表上的全函数，沿有限幂一致性搬运，
    再在目标内限制回原定义域。 -/
private theoremₛ js_active_bound_function_transfer_l
    {ω κ ν K K' X X' R R' n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K' X' R')
    (subsets : Ea_subset_d ω ν X X')
    (κν : M.mem κ ν) (subκ : M.MemberSubset κ ν)
    (hn : M.mem n ω) (small : Ep_space_d κ n D)
    (dX : M.mem D X) (dX' : M.mem D X') (fX : M.mem f X)
    (original : Fn0_d D ν f) : M.mem f X' := by
  classical
  have kp := ZF.modelsKP Z
  obtain_dep ⟨U, uX, large⟩ := source.space_l Z hn
  obtain_dep ⟨c, code⟩ := source.code
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases f (fun _ => κ)), fun _ => κ⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 4))) }
  have read t x : φ.denote ρ t x ↔ Rd_entry_d t x f ∨ (¬ M.mem t D ∧ x = κ) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g, gX, padded, values⟩ := sc_uniform_source_l Z source.omega
    source.transitive code source.theory φ (by
      simp only [schema_read, φ]
      exact .disj (rd_entry0_delta_l ..) (.conj (.neg (.mem _ _)) (.atom ..)))
    ρ (Fin.cases dX (Fin.cases fX (fun _ => source.transitive ν source.cardinal_mem κ κν)))
    uX source.cardinal_mem (fun t _ => by
      by_cases h : M.mem t D
      · obtain ⟨x, hx, edge⟩ := original.2.1 t h
        exact ⟨x, hx, (read t x).mpr (Or.inl edge)⟩
      · exact ⟨κ, κν, (read t κ).mpr (Or.inr ⟨h, rfl⟩)⟩)
  have gX' := subsets.function_l Z source target hn large gX padded
  have agrees t x (tD : M.mem t D) : Rd_entry_d t x g ↔ Rd_entry_d t x f := by
    refine ⟨fun edge => ((read t x).mp (values t x edge)).elim id
      (fun h => (h.1 tD).elim), ?_⟩
    intro edge
    have tU := (large t).mpr (((small t).mp tD).mono_target_l subκ)
    obtain ⟨y, _, gy⟩ := padded.2.1 t tU
    have fy := ((read t y).mp (values t y gy)).elim id (fun h => (h.1 tD).elim)
    exact (fn0_function_l kp original).1.2 t y x fy edge ▸ gy
  obtain_dep ⟨c', code'⟩ := target.code
  let ψ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let η : Env M 1 := ⟨fun _ => g, fun _ => g⟩
  have read' t x : ψ.denote η t x ↔ Rd_entry_d t x g := by
    simp only [ψ, schema_eval, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨h, hX', restricted, entries⟩ := sc_uniform_source_l Z target.omega
    target.transitive code' target.theory ψ
    (by simp only [schema_read, ψ]; exact rd_entry0_delta_l ..)
    η (fun _ => gX') dX' target.cardinal_mem (fun t tD => by
      obtain ⟨x, xν, tx⟩ := original.2.1 t tD
      exact ⟨x, xν, (read' t x).mpr ((agrees t x tD).mpr tx)⟩)
  have same : h = f := restricted.ext_l Z.1 original (fun t tD => by
    obtain ⟨x, _, edge⟩ := restricted.2.1 t tD
    exact ⟨x, edge, (agrees t x tD).mp ((read' t x).mp (entries t x edge))⟩)
  exact same ▸ hX'

/-- 在两源的阈值字母表上一致时，无须再假设逐代表的搬运。实际超幂共同
    像层中的所有对象及其隶属边都由同一个坍塌图读取。 -/
theoremₛ js_least_witness_active_index_initial_segment_ultrapower_l
    {ω κ ν K K' J J' L G X R X' R' c c' d d' Y S Y' S' j j' B₀ B₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (family : Em_source_d ω κ L X G)
    (initial : Ea_agree_d ω ν X X')
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L G c d j)
    (ultra' : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L G c' d' j')
    (image : Rd_entry_d ν B₀ j) (image' : Rd_entry_d ν B₁ j') :
    B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      ∀ x y, M.mem x B₀ → M.mem y B₀ → (Rd_entry_d x y S ↔ Rd_entry_d x y S') := by
  have subκ := oν.transitive κ κν
  have agree := initial.mono_l Z subκ
  have reverse : Ea_subset_d ω ν X' X :=
    fun n D A hn hd sub => (initial n D A hn hd sub).mpr
  have common : ∀ n D f, M.mem n ω → Ep_space_d κ n D → Fn0_d D ν f →
      (M.mem f X ↔ M.mem f X') := by
    intro n D f hn hD hf
    have dX := source.space_mem_l Z hn hD
    have dX' := source'.space_mem_l Z hn hD
    exact ⟨fun h => js_active_bound_function_transfer_l Z wide wide' initial.subset_l
        κν subκ hn hD dX dX' h hf,
      fun h => js_active_bound_function_transfer_l Z wide' wide reverse
        κν subκ hn hD dX' dX h hf⟩
  obtain ⟨same, edges⟩ := js_ultrapower_exchange_piece_l Z source source' family agree
    hm hm' hn hn' ultra ultra' wide.cardinal_mem wide'.cardinal_mem oν.transitive
    common image image'
  refine ⟨same, edges, ?_⟩
  subst B₁
  have bY := (ultra.elementary_l Z hm.1 hn.1).1.1.output_mem_of_pairMember image
  have bY' := (ultra'.elementary_l Z hm'.1 hn'.1).1.1.output_mem_of_pairMember image'
  intro x y hx hy
  have xY := ultra.transitive_l Z hn.1 B₀ bY x hx
  have yY := ultra.transitive_l Z hn.1 B₀ bY y hy
  have xY' := ultra'.transitive_l Z hn'.1 B₀ bY' x hx
  have yY' := ultra'.transitive_l Z hn'.1 B₀ bY' y hy
  constructor
  · intro edge
    exact (hn'.2 x y).mpr ⟨xY', yY', ((hn.2 x y).mp edge).2.2⟩
  · intro edge
    exact (hn.2 x y).mpr ⟨xY, yY, ((hn'.2 x y).mp edge).2.2⟩

/-- 把完成行的规范短图用于两个真实超幂。顶移位与末模型迭代映射分别读取，
    共同像层的隶属边和阈值后继截口内的主动测度由同一图给出。 -/
theoremₛ js_least_witness_active_index_agreement_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift Y Ybg shift j j' zero one A r l H
      Ftop Fshort G TopSpace S Sbg c c' d d' B₀ B₁ θ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L)
    (rX : M.mem r X) (rE : M.mem r E)
    (row : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (νl : M.mem ν l)
    (shortGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Fshort)
    (restriction : ∀ a U, Rd_entry_d a U Fshort ↔
      (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H)
    (backgroundCut : Momega_support_cut_d ω ν Ftop G)
    (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Ybg Sbg)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν Fshort c d j)
    (ultra' : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c' d' j')
    (initial : Ea_agree_d ω ν X X')
    (image : Rd_entry_d ν B₀ j) (image' : Rd_entry_d ν B₁ j')
    (successor : M.SuccessorOf θ ν) :
    B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ → (Rd_entry_d x y S ↔ Rd_entry_d x y Sbg)) ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U Fshort ∧ M.mem T U) := by
  obtain ⟨sameShort, measure⟩ :=
    js_least_witness_active_indexed_row_successor_agreement_l Z oa lev source shiftMap
      top family active ne zeroX oneX oL κν νL wide.cardinal_mem rX rE row ol νl
      shortGraph restriction backgroundCut seed successor
  subst G
  have shortFamily := Momega_support_cut_d.source_family_l Z family
    (oL.transitive ν νL) backgroundCut
  obtain ⟨sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_index_initial_segment_ultrapower_l Z source source' wide wide'
      shortFamily initial oν κν hm hm' hn hn' ultra ultra' image image'
  exact ⟨sameImage, sameEdges, sameRelation, measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
