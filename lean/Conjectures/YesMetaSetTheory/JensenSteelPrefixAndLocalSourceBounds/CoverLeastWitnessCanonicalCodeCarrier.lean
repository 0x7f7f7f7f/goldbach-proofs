import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverLeastWitnessCandidateRows
import YesMetaZFC.SetTheory.InnerModel.Separation.Tuple
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded

/-! # Claim 5.4：同一原树的规前缀行码

本文件不把第 55 轮的 `B`、`decode` 或 `code_witness` 作为输入。实际合法限制
给出完整原树行；其坐标进入一个共同载体后，用 rudimentary 元组表与分离构造
所有真实限制行的码。固定高度的两个限制都逐列读回同一原树，因此各关系图、
映射图和下降集外延相等，元组唯一性进一步给出码相等。

共同坐标载体及其上的规范良序仍由原策略的实际限制族提供；本文件证明从这些
原始数据到第 55 轮实际消费者的全部装配步骤。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_relation_eq_of_entries_l (hE : Extensional M) {R S : M.Domain}
    (left : ∀ p, M.mem p R → ∃ i j, KPair_d M p i j)
    (right : ∀ p, M.mem p S → ∃ i j, KPair_d M p i j)
    (entries : ∀ i j, Rd_entry_d i j R ↔ Rd_entry_d i j S) : R = S := by
  have inside {A B : M.Domain} (rel : ∀ p, M.mem p A → ∃ i j, KPair_d M p i j)
      (read : ∀ i j, Rd_entry_d i j A → Rd_entry_d i j B) : M.MemberSubset A B := by
    intro p hp
    obtain_dep ⟨i, j, pair⟩ := rel p hp
    obtain_dep ⟨q, hq, hb⟩ := read i j ⟨p, pair, hp⟩
    exact kpair_unique_l M hE hq pair ▸ hb
  exact hE.eq_of_same_members R S fun p =>
    ⟨inside left (fun i j => (entries i j).mp) p,
      inside right (fun i j => (entries i j).mpr) p⟩

/-- 同一原树的两个限制若高度相同，则十一列全部外延相等。映射图先由
    `map_keys` 读出键，再沿两次真实限制读回同一原映射。 -/
theoremₛ Js_cover_tree_restriction_d.unique_of_height_l
    {ω a s : M.Domain} {u v w : Fin 11 → M.Domain}
    (rowV : Js_cover_tree_row_d Z ω a s v)
    (rowW : Js_cover_tree_row_d Z ω a s w)
    (cutV : Js_cover_tree_restriction_d v u)
    (cutW : Js_cover_tree_restriction_d w u)
    (height : v 0 = w 0) : v = w := by
  have orderEntries : ∀ i j, Rd_entry_d i j (v 1) ↔ Rd_entry_d i j (w 1) := by
    intro i j
    rw [cutV.tables.order i j, cutW.tables.order i j, height]
  have modelEntries : ∀ i c, Rd_entry_d i c (v 2) ↔ Rd_entry_d i c (w 2) := by
    intro i c
    rw [cutV.tables.model i c, cutW.tables.model i c, height]
  have mapRd {H r i j f : M.Domain} (pair : KPair_d M r i j) :
      Rd_entry_d r f H ↔ It_map_d H i j f := by
    constructor
    · intro entry
      exact ⟨r, pair, entry⟩
    · rintro ⟨q, hq, entry⟩
      exact kpair_unique_l M Z.1 hq pair ▸ entry
  have mapEntries : ∀ r f, Rd_entry_d r f (v 3) ↔ Rd_entry_d r f (w 3) := by
    intro r f
    constructor
    · intro entry
      obtain_dep ⟨i, j, pair⟩ := rowV.map_keys r f entry
      have row := (cutV.tables.map i j f).mp ((mapRd pair).mp entry)
      exact (mapRd pair).mpr ((cutW.tables.map i j f).mpr ⟨height ▸ row.1, row.2⟩)
    · intro entry
      obtain_dep ⟨i, j, pair⟩ := rowW.map_keys r f entry
      have row := (cutW.tables.map i j f).mp ((mapRd pair).mp entry)
      exact (mapRd pair).mpr ((cutV.tables.map i j f).mpr ⟨height.symm ▸ row.1, row.2⟩)
  have moveEntries : ∀ i p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4) := by
    intro i p
    rw [cutV.tables.move i p, cutW.tables.move i p, height]
  have appliedEntries : ∀ j b, Rd_entry_d j b (v 5) ↔ Rd_entry_d j b (w 5) := by
    intro j b
    rw [cutV.tables.applied j b, cutW.tables.applied j b, height]
  have degreeEntries : ∀ j k, Rd_entry_d j k (v 6) ↔ Rd_entry_d j k (w 6) := by
    intro j k
    rw [cutV.tables.degree j k, cutW.tables.degree j k, height]
  have nuEntries : ∀ i ν, Rd_entry_d i ν (v 7) ↔ Rd_entry_d i ν (w 7) := by
    intro i ν
    rw [cutV.tables.nu i ν, cutW.tables.nu i ν, height]
  have lambdaEntries : ∀ i lam, Rd_entry_d i lam (v 8) ↔ Rd_entry_d i lam (w 8) := by
    intro i lam
    rw [cutV.tables.lambda i lam, cutW.tables.lambda i lam, height]
  have predicateEntries : ∀ i A, Rd_entry_d i A (v 10) ↔ Rd_entry_d i A (w 10) := by
    intro i A
    rw [cutV.predicates i A, cutW.predicates i A, height]
  have orderEq : v 1 = w 1 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.order.relation rowW.tree.order.relation orderEntries
  have modelEq : v 2 = w 2 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.models.1 rowW.tree.models.1 modelEntries
  have mapEq : v 3 = w 3 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.maps.1 rowW.tree.maps.1 mapEntries
  have moveEq : v 4 = w 4 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.moves.1 rowW.tree.moves.1 moveEntries
  have appliedEq : v 5 = w 5 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.applied.1 rowW.tree.applied.1 appliedEntries
  have degreeEq : v 6 = w 6 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.degrees.1 rowW.tree.degrees.1 degreeEntries
  have nuEq : v 7 = w 7 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.nus.1 rowW.tree.nus.1 nuEntries
  have lambdaEq : v 8 = w 8 := js_cover_relation_eq_of_entries_l Z.1
    rowV.tree.lambdas.1 rowW.tree.lambdas.1 lambdaEntries
  have dropEq : v 9 = w 9 := by
    apply Z.1.eq_of_same_members
    intro i
    rw [cutV.tables.drop i, cutW.tables.drop i, height]
  have predicateEq : v 10 = w 10 := js_cover_relation_eq_of_entries_l Z.1
    rowV.predicates.2.1.1 rowW.predicates.2.1.1 predicateEntries
  exact funext fun i => Fin.cases height (Fin.cases orderEq (Fin.cases modelEq
    (Fin.cases mapEq (Fin.cases moveEq (Fin.cases appliedEq (Fin.cases degreeEq
    (Fin.cases nuEq (Fin.cases lambdaEq (Fin.cases dropEq
    (Fin.cases predicateEq (fun j => j.elim0))))))))))) i

/-- 固定高度下真实限制的元组码唯一。 -/
theoremₛ js_cover_tree_prefix_code_unique_l
    {ω a s r t : M.Domain} {u v w : Fin 11 → M.Domain}
    (rowV : Js_cover_tree_row_d Z ω a s v)
    (rowW : Js_cover_tree_row_d Z ω a s w)
    (cutV : Js_cover_tree_restriction_d v u)
    (cutW : Js_cover_tree_restriction_d w u)
    (codeV : Rt_tuple_d v r) (codeW : Rt_tuple_d w t)
    (height : v 0 = w 0) : r = t := by
  have eq : v = w := Js_cover_tree_restriction_d.unique_of_height_l Z rowV rowW cutV cutW height
  subst w
  exact rt_tuple_unique_l Z.1 codeV codeW

/-- 可读的真实限制：除精确限制方程外，还记录各列的关系或函数类型，
    以及限制高度包含末根。这些条件由真实原树限制自动满足。 -/
structure Js_cover_tree_readable_restriction_d
    (a : M.Domain) (u v : Fin 11 → M.Domain) : Prop where
  height : M.mem (v 0) (u 0)
  root : M.mem a (v 0)
  order_relation : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) (v 1)
  models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 2)
  maps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 3)
  map_keys : ∀ r f, Rd_entry_d r f (v 3) → ∃ i j, KPair_d M r i j
  moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 4)
  applied : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 5)
  degrees : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 6)
  nus : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 7)
  lambdas : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 8)
  predicates : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v 10)
  restriction : Js_cover_tree_restriction_d v u

set_predicate Js_cover_tree_readable_restriction_code_d /
    js_cover_tree_readable_restriction_code_m (a ur r) in M using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ u : 11, ∃ v : 11, rt_tuple_sat_l(u, ur) ∧ rt_tuple_sat_l(v, r) ∧
      v[0] ∈ u[0] ∧ a ∈ v[0] ∧
      Formula.satisfies_isRelation_iff(v[1]) ∧
      Formula.satisfies_isFunction_iff(v[2]) ∧
      Formula.satisfies_isFunction_iff(v[3]) ∧
      (∀ key f, rd_entry0_sat_l(key, f, v[3]) → ∃ i j, kpair0_sat_l(key, i, j)) ∧
      Formula.satisfies_isFunction_iff(v[4]) ∧
      Formula.satisfies_isFunction_iff(v[5]) ∧
      Formula.satisfies_isFunction_iff(v[6]) ∧
      Formula.satisfies_isFunction_iff(v[7]) ∧
      Formula.satisfies_isFunction_iff(v[8]) ∧
      Formula.satisfies_isFunction_iff(v[10]) ∧
      (∀ i j, rd_entry0_sat_l(i, j, v[1]) ↔
        rd_entry0_sat_l(i, j, u[1]) ∧ j ∈ v[0]) ∧
      (∀ i c, rd_entry0_sat_l(i, c, v[2]) ↔
        i ∈ v[0] ∧ rd_entry0_sat_l(i, c, u[2])) ∧
      (∀ i j f, it_map0_sat_l(v[3] , i, j, f) ↔
        j ∈ v[0] ∧ it_map0_sat_l(u[3] , i, j, f)) ∧
      (∀ i p, rd_entry0_sat_l(i, p, v[4]) ↔
        (∃ j ∈ v[0] , KP.succ0_sat_l(j, i)) ∧ rd_entry0_sat_l(i, p, u[4])) ∧
      (∀ j b, rd_entry0_sat_l(j, b, v[5]) ↔
        j ∈ v[0] ∧ rd_entry0_sat_l(j, b, u[5])) ∧
      (∀ j k, rd_entry0_sat_l(j, k, v[6]) ↔
        j ∈ v[0] ∧ rd_entry0_sat_l(j, k, u[6])) ∧
      (∀ i ν, rd_entry0_sat_l(i, ν, v[7]) ↔
        (∃ j ∈ v[0] , KP.succ0_sat_l(j, i)) ∧ rd_entry0_sat_l(i, ν, u[7])) ∧
      (∀ i lam, rd_entry0_sat_l(i, lam, v[8]) ↔
        (∃ j ∈ v[0] , KP.succ0_sat_l(j, i)) ∧ rd_entry0_sat_l(i, lam, u[8])) ∧
      (∀ i, i ∈ v[9] ↔ i ∈ u[9] ∧ i ∈ v[0]) ∧
      (∀ i A, rd_entry0_sat_l(i, A, v[10]) ↔
        i ∈ v[0] ∧ rd_entry0_sat_l(i, A, u[10]))⟫

theoremₛ js_cover_tree_readable_restriction_code_iff_l
    {a ur r : M.Domain} {u : Fin 11 → M.Domain}
    (codeU : Rt_tuple_d u ur) :
    Js_cover_tree_readable_restriction_code_d Z a ur r ↔
      ∃ v : Fin 11 → M.Domain, Rt_tuple_d v r ∧
        Js_cover_tree_readable_restriction_d Z a u v := by
  constructor
  · rintro ⟨u', v, codeU', codeV, height, root, orderRelation, models, maps, mapKeys,
      moves, applied, degrees, nus, lambdas, predicates, orderRead, modelRead,
      mapRead, moveRead, appliedRead, degreeRead, nuRead, lambdaRead, dropRead,
      predicateRead⟩
    have eq : u' = u := rt_tuple_inj_l codeU' codeU
    subst u'
    have mapRead' : ∀ i j f, It_map_d (v 3) i j f ↔
        M.mem j (v 0) ∧ It_map_d (u 3) i j f := by
      intro i j f
      have row := mapRead i j f
      simp only [it_map0_iff_l] at row
      exact row
    exact ⟨v, codeV, height, root, orderRelation, models, maps, mapKeys, moves, applied,
      degrees, nus, lambdas, predicates,
      ⟨⟨orderRead, modelRead, mapRead', moveRead, appliedRead, degreeRead, nuRead,
        lambdaRead, dropRead⟩, predicateRead⟩⟩
  · rintro ⟨v, codeV, height, root, orderRelation, models, maps, mapKeys, moves, applied,
      degrees, nus, lambdas, predicates, restriction⟩
    have mapRead0 : ∀ i j f, It_map0_d (v 3) i j f ↔
        M.mem j (v 0) ∧ It_map0_d (u 3) i j f := by
      intro i j f
      simpa only [it_map0_iff_l] using restriction.tables.map i j f
    exact ⟨u, v, codeU, codeV, height, root, orderRelation, models, maps, mapKeys, moves,
      applied, degrees, nus, lambdas, predicates, restriction.tables.order, restriction.tables.model,
      mapRead0, restriction.tables.move, restriction.tables.applied, restriction.tables.degree,
      restriction.tables.nu, restriction.tables.lambda, restriction.tables.drop, restriction.predicates⟩

/-- 可读限制与原树行一起重建完整的限制行。树序、定义域、实际映射和
    阶段谓词都从同一原图精确读回，没有另给一棵预制树。 -/
theoremₛ Js_cover_tree_readable_restriction_d.row_l
    {ω a s : M.Domain} {u v : Fin 11 → M.Domain}
    (ambient : Js_cover_tree_row_d Z ω a s u)
    (readable : Js_cover_tree_readable_restriction_d Z a u v) :
    Js_cover_tree_row_d Z ω a s v := by
  have cut := readable.restriction
  have ob := ambient.tree.order.ordinal.mem readable.height
  have inside := ambient.tree.order.ordinal.transitive (v 0) readable.height
  have below {i j : M.Domain} (ij : Rd_entry_d i j (u 1)) (hj : M.mem j (v 0)) :
      M.mem i (v 0) := by
    rcases ambient.tree.order.forward i j ij with eq | hij
    · exact eq.symm ▸ hj
    · exact ob.transitive j hj i hij
  have order : It_order_d (v 0) (v 1) := by
    refine ⟨ob, readable.order_relation, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have old := (cut.tables.order i j).mp hij
      exact ⟨below old.1 old.2, old.2⟩
    · intro i hi
      exact (cut.tables.order i i).mpr ⟨ambient.tree.order.refl i (inside i hi), hi⟩
    · intro i j k hij hjk
      have oldIJ := (cut.tables.order i j).mp hij
      have oldJK := (cut.tables.order j k).mp hjk
      exact (cut.tables.order i k).mpr
        ⟨ambient.tree.order.trans i j k oldIJ.1 oldJK.1, oldJK.2⟩
    · intro i j hij
      exact ambient.tree.order.forward i j ((cut.tables.order i j).mp hij).1
    · intro i j k ik jk
      have oldIK := (cut.tables.order i k).mp ik
      have oldJK := (cut.tables.order j k).mp jk
      rcases ambient.tree.order.chain i j k oldIK.1 oldJK.1 with ij | ji
      · exact Or.inl ((cut.tables.order i j).mpr ⟨ij, below oldJK.1 oldIK.2⟩)
      · exact Or.inr ((cut.tables.order j i).mpr ⟨ji, below oldIK.1 oldIK.2⟩)
    · intro i j hj succ
      obtain_dep ⟨k, kj, pred⟩ := ambient.tree.order.predecessor i j (inside j hj) succ
      have hk := ob.transitive j hj k kj
      refine ⟨k, kj, ?_⟩
      intro l
      rw [cut.tables.order l j, cut.tables.order l k]
      exact (and_iff_left hj).trans
        ((pred l).trans (or_congr Iff.rfl (and_iff_left hk).symm))
    · intro δ hδ lim i hi
      obtain_dep ⟨j, jδ, old, above⟩ :=
        ambient.tree.order.cofinal δ (inside δ hδ) lim i hi
      exact ⟨j, jδ, (cut.tables.order j δ).mpr ⟨old, hδ⟩, above⟩
  have modelDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (v 0) (v 2) := by
    intro i
    constructor
    · intro hi
      obtain_dep ⟨c, ic⟩ := (ambient.tree.model_domain i).mp (inside i hi)
      exact ⟨c, (cut.tables.model i c).mpr ⟨hi, ic⟩⟩
    · rintro ⟨c, ic⟩
      exact ((cut.tables.model i c).mp ic).1
  have exchangeDomain {F F' : M.Domain}
      (old : ∀ i, (∃ x, Rd_entry_d i x F) ↔
        ∃ j, M.mem j (u 0) ∧ M.SuccessorOf j i)
      (read : ∀ i x, Rd_entry_d i x F' ↔
        (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ∧ Rd_entry_d i x F) :
      ∀ i, (∃ x, Rd_entry_d i x F') ↔
        ∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i := by
    intro i
    constructor
    · rintro ⟨x, ix⟩
      exact ((read i x).mp ix).1
    · rintro ⟨j, hj, js⟩
      obtain_dep ⟨x, ix⟩ := (old i).mpr ⟨j, inside j hj, js⟩
      exact ⟨x, (read i x).mpr ⟨⟨j, hj, js⟩, ix⟩⟩
  have degreeDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (v 0) (v 6) := by
    intro j
    constructor
    · intro hj
      obtain_dep ⟨k, jk⟩ := (ambient.tree.degree_domain j).mp (inside j hj)
      exact ⟨k, (cut.tables.degree j k).mpr ⟨hj, jk⟩⟩
    · rintro ⟨k, jk⟩
      exact ((cut.tables.degree j k).mp jk).1
  have tree : Js_phalanx_tables_d Z a (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) := by
    refine ⟨order, readable.root, ?_, readable.models, modelDomain, readable.maps,
      ?_, ?_, readable.moves, ?_, readable.applied, ?_, readable.degrees,
      degreeDomain, readable.nus, ?_, readable.lambdas, ?_, ?_, ?_⟩
    · intro i j hj ij
      have hjv : M.mem j (v 0) := hj.elim
        (fun hja => ob.transitive a readable.root j hja)
        (fun eq => eq.symm ▸ readable.root)
      exact (cut.tables.order i j).mpr ⟨ambient.tree.root_order i j hj ij, hjv⟩
    · intro i j f hf
      have old := (cut.tables.map i j f).mp hf
      exact (cut.tables.order i j).mpr ⟨ambient.tree.map_order i j f old.2, old.1⟩
    · intro i j f r hf hr ir rj
      exact ambient.tree.map_root i j f r ((cut.tables.map i j f).mp hf).2 hr
        ((cut.tables.order i r).mp ir).1 ((cut.tables.order r j).mp rj).1
    · intro i
      constructor
      · rintro ⟨p, ip⟩
        have old := (cut.tables.move i p).mp ip
        exact ⟨((ambient.tree.move_domain i).mp ⟨p, old.2⟩).1, old.1⟩
      · rintro ⟨root, j, hj, js⟩
        obtain_dep ⟨p, ip⟩ := (ambient.tree.move_domain i).mpr ⟨root, j, inside j hj, js⟩
        exact ⟨p, (cut.tables.move i p).mpr ⟨⟨j, hj, js⟩, ip⟩⟩
    · intro j b jb
      have old := (cut.tables.applied j b).mp jb
      exact ⟨old.1, (ambient.tree.applied_bound j b old.2).2⟩
    · exact exchangeDomain ambient.tree.nu_domain cut.tables.nu
    · exact exchangeDomain ambient.tree.lambda_domain cut.tables.lambda
    · intro i hi
      have old := (cut.tables.drop i).mp hi
      exact ⟨old.2, (ambient.tree.drop_bound i old.1).2⟩
    · intro i j f r hf hr ir rj
      exact ambient.tree.map_drop i j f r ((cut.tables.map i j f).mp hf).2
        ((cut.tables.drop r).mp hr).1 ((cut.tables.order i r).mp ir).1
        ((cut.tables.order r j).mp rj).1
  have maps : Js_phalanx_actual_maps_d Z ω a (v 1) (v 2) (v 3) (v 9) := by
    refine ⟨ambient.maps.omega, ?_, ?_, ?_⟩
    · intro i j f c X R d Y S hf hc hd mx my
      exact ambient.maps.typed i j f c X R d Y S ((cut.tables.map i j f).mp hf).2
        ((cut.tables.model i c).mp hc).2 ((cut.tables.model j d).mp hd).2 mx my
    · intro i j ij clean
      have old := (cut.tables.order i j).mp ij
      obtain_dep ⟨f, hf⟩ := ambient.maps.available i j old.1 (by
        intro r ir jr different blocked
        have rv := below jr old.2
        apply clean r ((cut.tables.order i r).mpr ⟨ir, rv⟩)
          ((cut.tables.order r j).mpr ⟨jr, old.2⟩) different
        rcases blocked with ra | eq | rd
        · exact Or.inl ra
        · exact Or.inr (Or.inl eq)
        · exact Or.inr (Or.inr ((cut.tables.drop r).mpr ⟨rd, rv⟩)))
      exact ⟨f, (cut.tables.map i j f).mpr ⟨old.2, hf⟩⟩
    · intro i j k f g h hf hg hh x y z xy yz
      exact ambient.maps.commute i j k f g h ((cut.tables.map i j f).mp hf).2
        ((cut.tables.map j k g).mp hg).2 ((cut.tables.map i k h).mp hh).2 x y z xy yz
  have predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) (v 10) (v 0) := by
    refine ⟨ob, readable.predicates, ?_⟩
    intro i
    constructor
    · intro hi
      obtain_dep ⟨A, iA⟩ := (ambient.predicates.2.2 i).mp (inside i hi)
      exact ⟨A, (cut.predicates i A).mpr ⟨hi, iA⟩⟩
    · rintro ⟨A, iA⟩
      exact ((cut.predicates i A).mp iA).1
  exact ⟨fun i hi => ambient.bounded i (inside i hi), tree, maps, readable.map_keys,
    fun i c ic => ambient.literal i c ((cut.tables.model i c).mp ic).2, predicates⟩

/-- 可读限制的码在固定高度下唯一；完整行由同一原树重建后应用元组唯一性。 -/
theoremₛ Js_cover_tree_readable_restriction_d.code_unique_l
    {ω a s r t : M.Domain} {u v w : Fin 11 → M.Domain}
    (ambient : Js_cover_tree_row_d Z ω a s u)
    (readV : Js_cover_tree_readable_restriction_d Z a u v)
    (readW : Js_cover_tree_readable_restriction_d Z a u w)
    (codeV : Rt_tuple_d v r) (codeW : Rt_tuple_d w t)
    (height : v 0 = w 0) : r = t := by
  exact js_cover_tree_prefix_code_unique_l Z (readV.row_l Z ambient)
    (readW.row_l Z ambient) readV.restriction readW.restriction codeV codeW height

/-- 原策略提供的实际限制数据。`D` 只承载真实限制行的坐标，`C` 是包含 `D`
    的 rudimentary 闭载体；`B` 稍后由真实行谓词分离得到，不是这里的输入。 -/
structure Js_least_witness_prefix_code_carrier_d
    (ω a s C D R α W : M.Domain) (u : Fin 11 → M.Domain) : Prop where
  limit : M.IsLimitOrdinal s
  index_ordinal : M.IsOrdinal α
  root : M.mem a s
  ambient : Js_cover_tree_row_d Z ω a s u
  length : u 0 = s
  closed : Rd_closed_d C
  carrier_mem : M.mem D C
  carrier_subset : M.MemberSubset D C
  legal : ∀ κ, M.mem κ α → ∃ w : Fin 11 → M.Domain,
    Js_cover_tree_row_d Z ω a s w ∧ Js_cover_tree_restriction_d w u ∧
      Js_least_witness_terminal_d Z ω W κ w
  inside : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
      ∀ i, M.mem (w i) D
  threshold : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
      M.mem κ (w 0)
  cofinal : ∀ i, M.mem i s → ∃ κ, M.mem κ α ∧ M.mem i κ
  order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R C

/-- 从真实限制行构造第 55 轮的有界前缀码。先在 `D` 的全部十一元组上分离
    真实行与真实限制，再与闭载体 `C` 相交；没有外给 `B` 或读法。 -/
theoremₛ Js_least_witness_prefix_code_carrier_d.canonical_bounded_prefix_codes_l
    {ω a s C D R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_prefix_code_carrier_d Z ω a s C D R α W u) :
    ∃ B, Js_least_witness_bounded_prefix_codes_d Z ω a s B R α W u := by
  have proper {κ : M.Domain} {w : Fin 11 → M.Domain}
      (row : Js_cover_tree_row_d Z ω a s w)
      (terminal : Js_least_witness_terminal_d Z ω W κ w) : M.mem (w 0) s := by
    have os := source.limit.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) row.tree.order.ordinal os with same | below | above
    · obtain_dep ⟨i, _, _, _, successor, _⟩ := terminal
      have successorS : M.SuccessorOf s i := same ▸ successor
      obtain_dep ⟨j, js, ij⟩ := source.limit.2.2 i successorS.predecessor_mem
      rcases (successorS j).mp js with ji | equal
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((os.mem successorS.predecessor_mem).transitive j ji i ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members j i equal ▸ ij)).elim
    · exact below
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (row.bounded s above)).elim
  obtain_dep ⟨ur, codeU⟩ := rt_tuple_exists_l (ZF.modelsKP Z) u
  obtain_dep ⟨T, _, all⟩ := rt_power_l (ZF.modelsKP Z) source.closed source.carrier_mem 10
  obtainₛ B₀, readB₀ := ⟪r ∈ T |
    Js_cover_tree_readable_restriction_code_d(a, ur, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ B, readB := ⟪r ∈ B₀ | r ∈ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have codeRead (r : M.Domain) : M.mem r B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v r ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v := by
    rw [readB r, readB₀ r, all r]
    constructor
    · rintro ⟨⟨⟨e, codeE, _⟩, codePred⟩, _⟩
      obtain_dep ⟨v, codeV, readable⟩ :=
        (js_cover_tree_readable_restriction_code_iff_l Z codeU).mp codePred
      have eq : (fun i => (e i).val) = v := rt_tuple_inj_l codeE codeV
      exact ⟨fun i => (e i).val, codeE, fun i => (e i).property, eq.symm ▸ readable⟩
    · rintro ⟨v, code, inside, readable⟩
      have insideC : ∀ i, M.mem (v i) C := fun i => source.carrier_subset (v i) (inside i)
      have rC : M.mem r C := rd_tuple_mem_l (ZF.modelsKP Z) source.closed code insideC
      let e : Rt_env D 10 := fun i => ⟨v i, inside i⟩
      refine ⟨⟨⟨e, ?_, True.intro⟩,
        (js_cover_tree_readable_restriction_code_iff_l Z codeU).mpr ⟨v, code, readable⟩⟩, rC⟩
      simpa [e] using code
  have subset : M.MemberSubset B C := fun r hr => ((readB r).mp hr).2
  have order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R B := by
    refine ⟨?_, ?_⟩
    · refine ⟨source.order.linear.1, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        exact source.order.linear.2.1.1 x (subset x hx)
      · intro x hx y hy z hz hxy hyz
        exact source.order.linear.2.1.2 x (subset x hx) y (subset y hy) z (subset z hz) hxy hyz
      · intro x hx y hy
        exact source.order.linear.2.2 x (subset x hx) y (subset y hy)
    · intro carrier hcarrier nonempty
      exact source.order.least carrier (fun x hx => subset x (hcarrier x hx)) nonempty
  refine ⟨B, source.limit.1, source.index_ordinal, source.root, source.ambient,
    ?_, ?_, ?_, source.cofinal, order⟩
  · intro r v hr code
    obtain_dep ⟨w, codeW, _, readable⟩ := (codeRead r).mp hr
    have eq : w = v := rt_tuple_inj_l codeW code
    subst w
    exact ⟨readable.row_l Z source.ambient, readable.restriction⟩
  · intro κ hκ
    obtain_dep ⟨w, row, cut, terminal⟩ := source.legal κ hκ
    exact ⟨w, row, cut, terminal, proper row terminal,
      source.threshold κ w hκ row cut terminal⟩
  · intro κ w hκ row cut terminal
    obtain_dep ⟨r, code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
    have inside := source.inside κ w hκ row cut terminal
    have height : M.mem (w 0) (u 0) := source.length.symm ▸ proper row terminal
    have readable : Js_cover_tree_readable_restriction_d Z a u w :=
      ⟨height, row.tree.last_root, row.tree.order.relation, row.tree.models,
        row.tree.maps, row.map_keys, row.tree.moves, row.tree.applied, row.tree.degrees,
        row.tree.nus, row.tree.lambdas, row.predicates.2.1, cut⟩
    have hr : M.mem r B := (codeRead r).mpr ⟨w, code, inside, readable⟩
    exact ⟨r, hr, code, proper row terminal,
      source.threshold κ w hκ row cut terminal⟩

/-- 直接接回第 55 轮的最短前缀选择器。 -/
theoremₛ Js_least_witness_prefix_code_carrier_d.select_family_l
    {ω a s C D R α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_prefix_code_carrier_d Z ω a s C D R α W u) :
    ∃ F, Js_least_witness_cut_family_d Z ω a s F W u := by
  obtain_dep ⟨B, codes⟩ := source.canonical_bounded_prefix_codes_l Z
  exact codes.select_family_l Z

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
