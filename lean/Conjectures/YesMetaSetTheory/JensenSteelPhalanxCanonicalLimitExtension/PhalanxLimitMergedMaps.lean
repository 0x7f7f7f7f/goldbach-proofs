import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps

/-! # 极限追加中的实际初等图及代表 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_merged_map_typed_l
    {ω a s T Q G E Applied Degree N L D B d Y S P Q' G' e : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (inside : M.MemberSubset B s) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    (identityMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d Y Y e)
    (readQ : ∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d)
    (readG : ∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f)
    (i j f c X R d' Y' S' : M.Domain) (hf : It_map_d G' i j f)
    (ic : Rd_entry_d i c Q') (jd : Rd_entry_d j d' Q')
    (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d' X Y' f := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have oldQ i c (hi : M.mem i s) (entry : Rd_entry_d i c Q') : Rd_entry_d i c Q := by
    rcases (readQ i c).mp entry with old | ⟨tip, _⟩
    · exact old
    · exact (no (tip ▸ hi)).elim
  have tipQ c (entry : Rd_entry_d s c Q') : c = d := by
    rcases (readQ s c).mp entry with old | ⟨_, code⟩
    · exact (no ((tree.model_domain s).mpr ⟨c, old⟩)).elim
    · exact code
  rcases (readG i j f).mp hf with old | ⟨target, diag | leg⟩
  · obtain ⟨hi, hj⟩ := tree.order.bound i j (tree.map_order i j f old)
    exact maps.typed i j f c X R d' Y' S' old (oldQ i c hi ic) (oldQ j d' hj jd) mx my
  · have sourceCode := tipQ c (diag.1 ▸ ic)
    have targetCode := tipQ d' (target ▸ jd)
    have mx' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X R := sourceCode ▸ mx
    have my' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y' S' := targetCode ▸ my
    have sourceCarrier := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx' cone.model).1
    have targetCarrier := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my' cone.model).1
    rw [sourceCode, targetCode, sourceCarrier, targetCarrier, diag.2]
    exact identityMap
  · have targetCode := tipQ d' (target ▸ jd)
    have my' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y' S' := targetCode ▸ my
    have targetCarrier := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my' cone.model).1
    have hi := inside i ((cone.domain i).mpr ⟨f, leg⟩)
    rw [targetCode, targetCarrier]
    exact cone.elementary i f c X R leg (oldQ i c hi ic) mx

private theoremₛ js_phalanx_merged_map_commute_l
    {ω a s T Q G E Applied Degree N L D B d Y S P G' e : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (inside : M.MemberSubset B s) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G')
    (readE : ∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y)
    (readG : ∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f)
    (i j k f g h : M.Domain) (hf : It_map_d G' i j f) (hg : It_map_d G' j k g)
    (hh : It_map_d G' i k h) (x y z : M.Domain)
    (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z g) : Rd_entry_d x z h := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have oldG i j f (hj : M.mem j s) (entry : It_map_d G' i j f) : It_map_d G i j f := by
    rcases (readG i j f).mp entry with old | ⟨target, _⟩
    · exact old
    · exact (no (target ▸ hj)).elim
  have tipG i f (hi : M.mem i s) (entry : It_map_d G' i s f) : Rd_entry_d i f P := by
    rcases (readG i s f).mp entry with old | ⟨_, diag | leg⟩
    · exact (no (tree.order.bound i s (tree.map_order i s f old)).2).elim
    · exact (no (diag.1 ▸ hi)).elim
    · exact leg
  rcases (readG j k g).mp hg with old | ⟨target, diag | leg⟩
  · obtain ⟨hj, hk⟩ := tree.order.bound j k (tree.map_order j k g old)
    exact maps.commute i j k f g h (oldG i j f hj hf) old (oldG i k h hk hh) x y z xy yz
  · have jk : j = k := diag.1.trans target.symm
    have hh' : It_map_d G' i j h := jk.symm ▸ hh
    have same := js_phalanx_sparse_map_unique_l Z function hf hh'
    have yz' : Rd_entry_d y z e := diag.2 ▸ yz
    have value := ((readE y z).mp yz').2
    rw [← same, ← value]
    exact xy
  · have hj := inside j ((cone.domain j).mpr ⟨g, leg⟩)
    have hf' := oldG i j f hj hf
    have hi := (tree.order.bound i j (tree.map_order i j f hf')).1
    have hh' : It_map_d G' i s h := target ▸ hh
    exact cone.commute i j f h g hf' (tipG i h hi hh') leg x y z xy yz

/-- 旧过渡图与同一初等锥合成，原代表给出追加结点的满性。 -/
theoremₛ js_phalanx_certify_merged_maps_l
    {ω a s T Q G E Applied Degree N L D b B d Y S P U Q' G' e : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (branch : It_branch_d s T b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G')
    (identityMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d Y Y e)
    (readE : ∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y)
    (readU : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b))
    (readQ : ∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d)
    (readG : ∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) :
    Js_phalanx_actual_maps_d Z ω a U Q' G' D ∧ It_limit_d U Q' G' s := by
  have inside i (hi : M.mem i B) : M.mem i s := branch.subset i ((readB i).mp hi).1
  refine ⟨⟨maps.omega, js_phalanx_merged_map_typed_l Z tree maps inside cone identityMap readQ readG,
    ?_, js_phalanx_merged_map_commute_l Z tree maps inside cone function readE readG⟩, ?_⟩
  · intro i j ij clean
    rcases (readU i j).mp ij with old | ⟨target, diag | member⟩
    · obtain_dep ⟨f, hf⟩ := maps.available i j old (fun r ir rj different =>
        clean r ((readU i r).mpr (Or.inl ir)) ((readU r j).mpr (Or.inl rj)) different)
      exact ⟨f, (readG i j f).mpr (Or.inl hf)⟩
    · exact ⟨e, (readG i j e).mpr (Or.inr ⟨target, Or.inl ⟨diag, rfl⟩⟩)⟩
    · have hiB := (readB i).mpr ⟨member, fun r hr ir different => by
        have rj : Rd_entry_d r j U := (readU r j).mpr (Or.inr ⟨target, Or.inr hr⟩)
        exact clean r ((readU i r).mpr (Or.inl ir)) rj different⟩
      obtain_dep ⟨f, leg⟩ := (cone.domain i).mp hiB
      exact ⟨f, (readG i j f).mpr (Or.inr ⟨target, Or.inr leg⟩)⟩
  · intro c X R sc pair y hy
    have code : c = d := by
      rcases (readQ s c).mp sc with old | ⟨_, code⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s ((tree.model_domain s).mpr ⟨c, old⟩)).elim
      · exact code
    have pair' : KPair_d M d X R := code ▸ pair
    have carrier := (kpair_injective_l M pair' cone.model.1).1
    obtain_dep ⟨i, f, x, leg, xy⟩ := cone.cover y (carrier ▸ hy)
    have hi := (cone.domain i).mpr ⟨f, leg⟩
    exact ⟨i, inside i hi, (readU i s).mpr (Or.inr ⟨rfl, Or.inr ((readB i).mp hi).1⟩), f,
      (readG i s f).mpr (Or.inr ⟨rfl, Or.inr leg⟩), x, xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
