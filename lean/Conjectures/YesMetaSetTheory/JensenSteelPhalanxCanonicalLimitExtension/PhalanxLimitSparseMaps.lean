import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram

/-! # 给稀疏迭代图追加极限入腿 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_phalanx_sparse_map_unique_l {G i j f g : M.Domain}
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G) (hf : It_map_d G i j f) (hg : It_map_d G i j g) : f = g := by
  obtain_dep ⟨r, pair, rf⟩ := hf
  obtain_dep ⟨t, tag, tg⟩ := hg
  exact function.2 r f g rf (kpair_unique_l M Z.1 tag pair ▸ tg)

private theoremₛ js_phalanx_finish_value_unique_l {s T G B P e i j f g : M.Domain}
    (order : It_order_d s T) (oldFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (oldOrder : ∀ i j f, It_map_d G i j f → Rd_entry_d i j T)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (inside : M.MemberSubset B s)
    (hf : It_finish_d s G P e i j f) (hg : It_finish_d s G P e i j g) : f = g := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have oldTip {v : M.Domain} (target : j = s) (old : It_map_d G i j v) : False := by
    have hj := (order.bound i j (oldOrder i j v old)).2
    exact no (target ▸ hj)
  have tipLeg {v : M.Domain} (source : i = s) (leg : Rd_entry_d i v P) : False := by
    have hi := inside i ((domain i).mpr ⟨v, leg⟩)
    exact no (source ▸ hi)
  rcases hf with oldF | ⟨targetF, diagF | legF⟩
  · rcases hg with oldG | ⟨targetG, _⟩
    · exact js_phalanx_sparse_map_unique_l Z oldFunction oldF oldG
    · exact (oldTip targetG oldF).elim
  · rcases hg with oldG | ⟨_, diagG | legG⟩
    · exact (oldTip targetF oldG).elim
    · exact diagF.2.trans diagG.2.symm
    · exact (tipLeg diagF.1 legG).elim
  · rcases hg with oldG | ⟨_, diagG | legG⟩
    · exact (oldTip targetF oldG).elim
    · exact (tipLeg diagG.1 legF).elim
    · exact function.2 i f g legF legG

/-- 追加合法入腿与新对角线。图的键来自原树序或给定的共尾枝。 -/
theoremₛ js_phalanx_finish_sparse_maps_l {s T G b B P e U : M.Domain}
    (order : It_order_d s T) (oldFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (oldOrder : ∀ i j f, It_map_d G i j f → Rd_entry_d i j T)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
    (inside : M.MemberSubset B b) (branchInside : M.MemberSubset b s)
    (readU : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) :
    ∃ G', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G' ∧ (∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) ∧
      ∀ i j f, It_map_d G' i j f → Rd_entry_d i j U := by
  have key i j f (hf : It_finish_d s G P e i j f) : Rd_entry_d i j U := by
    apply (readU i j).mpr
    rcases hf with old | ⟨target, diag | leg⟩
    · exact Or.inl (oldOrder i j f old)
    · exact Or.inr ⟨target, Or.inl diag.1⟩
    · exact Or.inr ⟨target, Or.inr (inside i ((domain i).mpr ⟨f, leg⟩))⟩
  obtainₛ W, readW := ⟪r ∈ U | ∃ i j f, KPair_d(r, i, j) ∧ It_finish_d(s, G, P, e, i, j, f)⟫
  obtainₛ _Ran, _range, G', gf, readG' := ⟪r ∈ W ↦ f |
    ∃ i j, KPair_d(r, i, j) ∧ It_finish_d(s, G, P, e, i, j, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro r hr
    obtain_dep ⟨_, i, j, f, pair, hf⟩ := (readW r).mp hr
    exact ⟨f, i, j, pair, hf⟩
  case unique =>
    intro r _ f g hf hg
    obtain_dep ⟨i, j, pair, hf⟩ := hf
    obtain_dep ⟨i', j', tag, hg⟩ := hg
    obtain ⟨source, target⟩ := kpair_injective_l M pair tag
    have hg' : It_finish_d s G P e i j g := by
      rw [source, target]
      exact hg
    exact js_phalanx_finish_value_unique_l Z order oldFunction oldOrder domain function
      (fun i hi => branchInside i (inside i hi)) hf hg'
  have read i j f : It_map_d G' i j f ↔ It_finish_d s G P e i j f := by
    constructor
    · rintro ⟨r, pair, rf⟩
      obtain_dep ⟨_, i', j', tag, hf⟩ := (readG' r f).mp rf
      obtain ⟨source, target⟩ := kpair_injective_l M pair tag
      rw [source, target]
      exact hf
    · intro hf
      obtain_dep ⟨r, pair, hr⟩ := key i j f hf
      have rW := (readW r).mpr ⟨hr, i, j, f, pair, hf⟩
      exact ⟨r, pair, (readG' r f).mpr ⟨rW, i, j, pair, hf⟩⟩
  exact ⟨G', gf.1, read, fun i j f hf => key i j f ((read i j f).mp hf)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
