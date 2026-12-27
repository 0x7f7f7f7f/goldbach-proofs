import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # 特殊树复制枝的相容映射列

Jensen–Steel 5.16 与 MSS 3.17。把同一编号下的实际复制行与上方枝的极限腿
逐项复合，在对象宇宙中取得原稀疏树到上方极限的函数列。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_cover_copy_rows_d (ω b Q G Q' G' F : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F
  total : ∀ i, M.mem i b → ∃ p, Rd_entry_d i p F
  typed : ∀ i p c X R d Y S, Rd_entry_d i p F → Rd_entry_d i c Q → Rd_entry_d i d Q' →
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p
  square : ∀ i j f, M.mem i b → M.mem j b → It_map_d G i j f →
    ∃ g, It_map_d G' i j g ∧ ∀ u v, Rd_entry_d i u F → Rd_entry_d j v F →
      ∀ x x' y y', Rd_entry_d x x' u → Rd_entry_d x y f → Rd_entry_d y y' v → Rd_entry_d x' y' g

private set_predicate Js_cover_copied_leg_d / js_cover_copied_leg_m (F P i h) in M using Z.1 :=
  ⟪∃ p q, rd_entry_sat_l(i, p, F) ∧ rd_entry_sat_l(i, q, P) ∧ it_comp_sat_l(p, q, h)⟫

/-- 把上方极限入腿和各阶段原复制图收成一张初等锥。 -/
theoremₛ Js_cover_copy_rows_d.limit_legs_l
    {ω b B B' Q G Q' G' F d Y S P : M.Domain}
    (copy : Js_cover_copy_rows_d Z ω b Q G Q' G' F)
    (inBranch : M.MemberSubset B b) (inUpper : M.MemberSubset B B')
    (lowerRows : ∀ i, M.mem i B → ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (upperRows : ∀ i, M.mem i B' → ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (lowerMaps : ∀ i j f c X R e W V, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j e Q →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) e W V → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W f)
    (upper : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d Y S P) :
    ∃ C, It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S C ∧
      ∀ i h, Rd_entry_d i h C ↔ M.mem i B ∧
        ∃ p q, Rd_entry_d i p F ∧ Rd_entry_d i q P ∧ It_comp_d p q h := by
  have atRow i c X R p q (hi : M.mem i B) (hc : Rd_entry_d i c Q)
      (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hp : Rd_entry_d i p F) (hq : Rd_entry_d i q P) :
      ∃ e W V, Rd_entry_d i e Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e W V ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W p ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e d W Y q := by
    obtain_dep ⟨e, W, V, he, mw⟩ := upperRows i (inUpper i hi)
    exact ⟨e, W, V, he, mw, copy.typed i p c X R e W V hp hc he mx mw,
      upper.elementary i q e W V hq he mw⟩
  obtainₛ A, range, C, cf, read := ⟪i ∈ B ↦ h | Js_cover_copied_leg_d(F, P, i, h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨p, hp⟩ := copy.total i (inBranch i hi)
    obtain_dep ⟨q, hq⟩ := (upper.domain i).mp (inUpper i hi)
    obtain_dep ⟨c, X, R, hc, mx⟩ := lowerRows i hi
    obtain_dep ⟨_, _, _, _, _, first, second⟩ := atRow i c X R p q hi hc mx hp hq
    obtain_dep ⟨h, _, comp⟩ := it_comp_elementary_l Z first second
    exact ⟨h, p, q, hp, hq, comp⟩
  case unique =>
    intro i _ h h' old new
    obtain_dep ⟨p, q, hp, hq, comp⟩ := old
    obtain_dep ⟨p', q', hp', hq', comp'⟩ := new
    have ep := copy.function.2 i p' p hp' hp
    have eq := upper.function.2 i q' q hq' hq
    subst p' q'
    exact comp.unique_l Z.1 comp'
  have typed i h c X R (ih : Rd_entry_d i h C) (ic : Rd_entry_d i c Q)
      (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y h := by
    obtain_dep ⟨hi, p, q, ip, iq, pq⟩ := (read i h).mp ih
    obtain_dep ⟨_, _, _, _, _, first, second⟩ := atRow i c X R p q hi ic mx ip iq
    obtain_dep ⟨g, hg, comp⟩ := it_comp_elementary_l Z first second
    exact comp.unique_l Z.1 pq ▸ hg
  refine ⟨C, ⟨upper.model, cf.1, cf.2.1, typed, ?_⟩, read⟩
  intro i j f u v edge iu jv x y z xy yz
  obtain_dep ⟨hi, p, q, ip, iq, left⟩ := (read i u).mp iu
  obtain_dep ⟨hj, r, s, jr, js, right⟩ := (read j v).mp jv
  obtain_dep ⟨c, X, R, ic, mx⟩ := lowerRows i hi
  obtain_dep ⟨e, W, V, je, mw⟩ := lowerRows j hj
  obtain_dep ⟨_, _, _, _, _, first, _⟩ := atRow i c X R p q hi ic mx ip iq
  obtain_dep ⟨x', _, xx'⟩ := first.1.1.2.2 x
    ((lowerMaps i j f c X R e W V edge ic je mx mw).1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨y', yy', y'z⟩ := (right.2 y z).mp yz
  obtain_dep ⟨g, gh, commute⟩ := copy.square i j f (inBranch i hi) (inBranch j hj) edge
  have x'y' := commute p r ip jr x x' y y' xx' xy yy'
  exact (left.2 x z).mpr ⟨x', xx', upper.commute i j g q s gh iq js x' y' z x'y' y'z⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
