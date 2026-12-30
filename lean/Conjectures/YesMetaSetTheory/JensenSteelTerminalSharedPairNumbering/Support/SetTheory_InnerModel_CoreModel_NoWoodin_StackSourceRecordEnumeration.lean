import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceInternalCofinality
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # 最短源内共尾图的记录点

记录点条件只用源内函数图的有界成员关系，因此可由源自身的分离模式在同一
传递源中分离。随后在背景 ZF 中枚举记录点；序型仍不超过最短定义域，并且
作为序数属于原源。源内枚举图是否属于该源是单独的闭包义务。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 函数图中的严格升高记录点。 -/
set_predicate Js_record_d / js_record_m (s i η) in M :=
  ⟪∃ x ∈ η, rd_entry0_sat_l(i,x,s) ∧
    ∀ j ∈ i, ∀ y ∈ η, rd_entry0_sat_l(j,y,s) → y ∈ x⟫

private set_predicate Js_rises_d / js_rises_m (s a i) in M :=
  ⟪∃ y, rd_entry0_sat_l(i,y,s) ∧ a ∈ y⟫

private theoremₛ js_record_delta_l {d} (s i η : Term d) :
    (js_record_m s i η).IsDelta0 := by
  exact .existsMem _ (.conj (rd_entry0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))))

private theorem mem_le_absurd {M : Structure.{u}} {x y : M.Domain}
    (hx : M.IsOrdinal x) (hxy : x = y ∨ M.mem x y) (hyx : M.mem y x) : False :=
  hxy.elim (fun e => hx.wellOrder.linear.irrefl x (e ▸ hyx) (e ▸ hyx))
    (fun hlt => hx.wellOrder.linear.irrefl x (hx.transitive y hyx x hlt) (hx.transitive y hyx x hlt))

/-- 最短共尾图的严格升高记录点可在同一源中分离。 -/
theoremₛ js_source_record_set_l
    (Z : M.Models ZF) {ω c X R κ s η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hκX : M.mem κ X) (hsX : M.mem s X) (hηX : M.mem η X) :
    ∃ D, M.mem D X ∧ M.MemberSubset D κ ∧
      ∀ i, M.mem i D ↔ M.mem i κ ∧ Js_record_d s i η := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let φ : UnarySchema 2 := { code := closedₛ js_record_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => η), fun _ => s⟩
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact js_record_delta_l ..
  have read i : φ.denote ρ i ↔ Js_record_d s i η := by
    simp only [φ, schema_eval, js_record_m, Js_record_d,
      Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨D, hDX, spec⟩ :=
    sc_separate_source_l I Z hω hX hm theory φ hd ρ (Fin.cases hsX (fun _ => hηX)) hκX
  refine ⟨D, hDX, fun i hi => ((spec i).mp hi).1, ?_⟩
  intro i
  exact (spec i).trans (and_congr_right fun _ => read i)

/-- 每个背景序数都低于某个记录点的函数值。 -/
theoremₛ js_record_values_cofinal_l
    (Z : M.Models ZF) {κ η s D : M.Domain}
    (lim : M.IsLimitOrdinal η) (ko : M.IsOrdinal κ)
    (cs : Js_cofinal_map_d s κ η)
    (record : ∀ i, M.mem i D ↔ M.mem i κ ∧ Js_record_d s i η) :
    ∀ a, M.mem a η → ∃ i x, M.mem i D ∧ Rd_entry_d i x s ∧ M.mem a x := by
  let k := ZF.modelsKP Z
  intro a ha
  obtainₛ K, rises := ⟪i ∈ κ | Js_rises_d(s,a,i)⟫
  obtain ⟨j, hjκ, y, hyη, jy, ay⟩ := cs.2 a ha
  have hjK : M.mem j K := (rises j).mpr ⟨hjκ, y, jy, ay⟩
  obtain_dep ⟨i, hiK, least⟩ := ko.least_eq_l Z.1
    (fun i hi => ((rises i).mp hi).1) ⟨j, hjK⟩
  obtain ⟨iκ, x, ix, ax⟩ := (rises i).mp hiK
  have hiRecord : Js_record_d s i η := by
    refine ⟨x, (cs.1.bound_l ix).2, ix, ?_⟩
    intro j hj w hwη hw
    rcases lim.1.compare_eq_l Z.1 hwη ha with rfl | haw | hwa
    · exact ax
    · exact (lim.1.mem (cs.1.bound_l ix).2).transitive a ax w haw
    · exact (mem_le_absurd (ko.mem iκ)
        (least j ((rises j).mpr ⟨(cs.1.bound_l hw).1, w, hw, hwa⟩)) hj).elim
  exact ⟨i, x, (record i).mpr ⟨iκ, hiRecord⟩, ix, ax⟩

/-- 背景 ZF 中的记录点枚举给出严格递增共尾序列，序型不超过原定义域。 -/
theoremₛ js_record_enumeration_l
    (Z : M.Models ZF) {κ η s D : M.Domain}
    (lim : M.IsLimitOrdinal η) (ko : M.IsOrdinal κ)
    (cs : Js_cofinal_map_d s κ η)
    (sub : M.MemberSubset D κ)
    (record : ∀ i, M.mem i D ↔ M.mem i κ ∧ Js_record_d s i η)
    (cofinal : ∀ a, M.mem a η →
      ∃ i x, M.mem i D ∧ Rd_entry_d i x s ∧ M.mem a x) :
    ∃ τ r g, Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) D τ r ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g τ η ∧
      M.MemberSubset τ κ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let k := ZF.modelsKP Z
  let ao := lim.1
  obtain_dep ⟨τ, r, rank⟩ := or_subset_rank_l I Z ko sub
  obtain_dep ⟨e, eb, swap⟩ := ZF.exists_inverseBijectionWithPairs Z I rank.2.1
  obtainₛ h, hh := ⟪s ↾ D⟫ using I
  have hf := hh.isSetFunctionFromTo (fn0_function_l k cs.1) sub
  obtainₛ g, gf, gr := ⟪h ∘ e⟫ via eb.1.1, hf
  obtainₛ R, rr := ⟪ranₛ(g)⟫ using I via gf
  have ord : M.IsOrdinalValuedSequence I g τ :=
    ⟨⟨rank.1, gf.1, gf.2.1⟩, fun _ _ _ entry => ao.mem (gf.output_mem_of_pairMember entry)⟩
  refine ⟨τ, r, g, rank, ⟨lim, ⟨ord, ?_⟩, ⟨ao, ord, R, rr, ?_⟩,
    fun _ _ _ entry => gf.output_mem_of_pairMember entry⟩,
    (or_subset_rank_below_l I Z ko sub rank).2⟩
  · intro i _ j _ ij x y ix jy
    obtain_dep ⟨_, a, ia, ax⟩ := (gr i x).mp ix
    obtain_dep ⟨_, b, jb, by'⟩ := (gr j y).mp jy
    obtain_dep ⟨c, _, cb, ci⟩ := (rank.2.2 b j ((swap j b).mp jb) i).mp ij
    obtain rfl := rank.2.1.1.2 a c i ((swap i a).mp ia) ci
    obtain_dep ⟨_, y', _, by'', gt⟩ := (record b).mp (hf.input_mem_of_pairMember by')
    have e := (fn0_function_l k cs.1).1.2 b y y' ((hh.2 b y).mp by').2 by''
    exact e.symm ▸ gt a cb x (gf.output_mem_of_pairMember ix) ((hh.2 a x).mp ax).2
  · intro x
    refine ⟨fun xa => ?_, fun ⟨y, yr, xy⟩ => ao.transitive y
      (((rr y).mp yr).elim fun _ p => gf.output_mem_of_pairMember p) x xy⟩
    obtain_dep ⟨i, y, id, iy, xy⟩ := cofinal x xa
    obtain_dep ⟨j, jt, ji⟩ := eb.2 i id
    exact ⟨y, (rr y).mpr ⟨j, (gr j y).mpr ⟨jt, i, ji,
      (hh.2 i y).mpr ⟨id, iy⟩⟩⟩, xy⟩

/-- 同一源中的记录点、背景枚举，以及属于原源的记录点序型。 -/
theoremₛ js_source_record_enumeration_exists_l
    (Z : M.Models ZF) {ω c X R κ η s : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (lim : M.IsLimitOrdinal η) (ko : M.IsOrdinal κ)
    (hκX : M.mem κ X) (hsX : M.mem s X) (hηX : M.mem η X)
    (cs : Js_cofinal_map_d s κ η) :
    ∃ D τ r g, M.mem D X ∧ M.MemberSubset D κ ∧
      (∀ i, M.mem i D ↔ M.mem i κ ∧ Js_record_d s i η) ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) D τ r ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g τ η ∧
      M.MemberSubset τ κ ∧ M.mem τ X := by
  obtain ⟨D, hDX, hDκ, record⟩ :=
    js_source_record_set_l Z hω hX hm theory hκX hsX hηX
  have cofinal := js_record_values_cofinal_l Z lim ko cs record
  obtain ⟨τ, r, g, rank, seq, hτκ⟩ :=
    js_record_enumeration_l Z lim ko cs hDκ record cofinal
  have hτX : M.mem τ X := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) rank.1 ko with heq | hlt | hgt
    · exact heq.symm ▸ hκX
    · exact hX κ hκX τ hlt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (hτκ κ hgt)).elim
  exact ⟨D, τ, r, g, hDX, hDκ, record, rank, seq, hτκ, hτX⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
