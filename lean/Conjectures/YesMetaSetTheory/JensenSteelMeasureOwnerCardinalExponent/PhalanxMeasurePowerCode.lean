import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 原拥有者中函数图的幂集编码

用原节点的有限列编号把 `κ × κ` 双射到 `κ`。给定原相对幂集的编号，
函数图与 `κ` 子集之间的两个方向均由源内有界分离构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原节点内给临界点的实际平方编号。 -/
theoremₛ js_measure_square_numbering_l {ω κ K X R : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ord : M.IsOrdinal κ) :
    ∃ T q, M.mem T X ∧ M.mem q X ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ := by
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨T, hT, product⟩ := source.square_l Z source.cardinal_mem
  obtain_dep ⟨j, hj, identity, readId⟩ := sc_identity_l Z source.omega source.transitive
    model source.theory source.cardinal_mem
  have ji : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j κ κ :=
    ⟨fn0_function_l (ZF.modelsKP Z) identity, fun x y w xw yw =>
      ((readId x w).mp xw).2.trans ((readId y w).mp yw).2.symm⟩
  have index := Sc_index_d.of_injection_l (ZF.modelsKP Z) ord ji
  obtain_dep ⟨h, hh, inj⟩ := ep_product_index_l Z source source.cardinal_mem
    source.cardinal_mem hT product hj hj index index
  let φ : BinarySchema 0 := { code := closedₛ kpair0_m .newest (.bound 1) (.bound 1) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have readDiagonal x p : φ.denote ρ x p ↔ KPair_d M p x x := by
    rw [BinarySchema.denote_iff]
    change Formula.satisfies ((ρ.push x).push p) (kpair0_m .newest (.bound 1) (.bound 1)) ↔
      KPair_d M p x x
    exact kpair0_sat_l Z.1 ((ρ.push x).push p) .newest (.bound 1) (.bound 1)
  obtain_dep ⟨d, hd, relation, read⟩ := sc_relation_source_l Z source.omega source.transitive
    model source.theory φ (by
      simp only [schema_read, φ]
      exact kpair0_delta_l ..) ρ (fun i => Fin.elim0 i) source.cardinal_mem hT
  have diag x p : Rd_entry_d x p d ↔ M.mem x κ ∧ M.mem p T ∧ KPair_d M p x x :=
    (read x p).trans (and_congr_right fun _ => and_congr_right fun _ => readDiagonal x p)
  have total x (hx : M.mem x κ) : ∃ p, M.mem p T ∧ Rd_entry_d x p d := by
    obtain_dep ⟨p, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total x x
    have hp := (product p).mpr ⟨x, hx, x, hx, tag⟩
    exact ⟨p, hp, (diag x p).mpr ⟨hx, hp, tag⟩⟩
  have di : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) d κ T :=
    ⟨⟨⟨relation, fun x p r xp xr =>
      kpair_unique_l M Z.1 ((diag x p).mp xp).2.2 ((diag x r).mp xr).2.2⟩,
      fun x => ⟨fun hx => (total x hx).imp fun _ hp => hp.2,
        fun ⟨p, xp⟩ => ((diag x p).mp xp).1⟩, total⟩,
      fun x y p xp yp =>
        (kpair_injective_l M ((diag x p).mp xp).2.2 ((diag y p).mp yp).2.2).1⟩
  obtain_dep ⟨q, hq, bij⟩ := sc_cantor_bernstein_l Z source.omega source.transitive
    model source.theory hT source.cardinal_mem hh hd inj di
  exact ⟨T, q, hT, hq, product, bij⟩

private set_predicate Js_measure_square_hit_d / js_measure_square_hit_m (κ T q C x y) in M :=
  ⟪∃ p ∈ T, ∃ i ∈ κ, kpair0_sat_l(p, x, y) ∧ rd_entry0_sat_l(p, i, q) ∧ i ∈ C⟫

private theoremₛ js_measure_square_hit_delta_l {d} (κ T q C x y : Term d) :
    (js_measure_square_hit_m κ T q C x y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

/-- 读出代码在第 `x` 行上对应的 `κ` 子集。 -/
set_predicate Js_measure_square_row_d / js_measure_square_row_m (κ T q C x S) in M :=
  ⟪S ⊆ κ ∧ ∀ y ∈ κ, y ∈ S ↔ Js_measure_square_hit_d(κ, T, q, C, x, y)⟫

private theoremₛ js_measure_square_row_delta_l {d} (κ T q C x S : Term d) :
    (js_measure_square_row_m κ T q C x S).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (js_measure_square_hit_delta_l ..)))

include Z in
theoremₛ js_measure_square_row_at_l {κ T q C x S y p i : M.Domain}
    (fq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ) (hp : M.mem p T) (tag : KPair_d M p x y)
    (pi : Rd_entry_d p i q) (hy : M.mem y κ) (row : Js_measure_square_row_d κ T q C x S) :
    M.mem i C ↔ M.mem y S := by
  have hit : Js_measure_square_hit_d κ T q C x y ↔ M.mem i C := by
    constructor
    · rintro ⟨r, _, j, _, rxy, rj, h⟩
      have rp := kpair_unique_l M Z.1 rxy tag
      exact (fq.1.2 p j i (rp ▸ rj) pi) ▸ h
    · exact fun h => ⟨p, hp, i, fq.output_mem_of_pairMember pi, tag, pi, h⟩
  exact hit.symm.trans (row.2 y hy).symm

private theoremₛ js_measure_square_row_exists_l {ω κ K X R T q C x : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hT : M.mem T X) (hq : M.mem q X)
    (hC : M.mem C X) (hx : M.mem x κ) :
    ∃ S, M.mem S X ∧ Js_measure_square_row_d κ T q C x S := by
  obtain_dep ⟨c, model⟩ := source.code
  let φ : UnarySchema 5 := {
    code := closedₛ js_measure_square_hit_m (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨Fin.cases x (Fin.cases C (Fin.cases q (Fin.cases T (fun _ => κ)))), fun _ => κ⟩
  have read y : φ.denote ρ y ↔ Js_measure_square_hit_d κ T q C x y :=
    readₛ js_measure_square_hit_sat_l Z.1 ..
  have hxX := source.transitive κ source.cardinal_mem x hx
  obtain_dep ⟨S, hS, law⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model
    source.theory φ (by
      simp only [schema_read, φ]
      exact js_measure_square_hit_delta_l ..) ρ
    (Fin.cases hxX (Fin.cases hC (Fin.cases hq (Fin.cases hT (fun _ => source.cardinal_mem)))))
    source.cardinal_mem
  have row y : M.mem y S ↔ M.mem y κ ∧ Js_measure_square_hit_d κ T q C x y :=
    (law y).trans (and_congr_right fun _ => read y)
  exact ⟨S, hS, (fun y hy => ((row y).mp hy).1),
    fun y hy => (row y).trans (and_iff_right hy)⟩

private set_predicate Js_measure_decode_entry_d / js_measure_decode_entry_m (κ ν P T q e C p) in M :=
  ⟪∃ x ∈ κ, ∃ a ∈ ν, ∃ S ∈ P, kpair0_sat_l(p, x, a) ∧
    rd_entry0_sat_l(a, S, e) ∧ Js_measure_square_row_d(κ, T, q, C, x, S)⟫

private theoremₛ js_measure_decode_entry_delta_l {d} (κ ν P T q e C p : Term d) :
    (js_measure_decode_entry_m κ ν P T q e C p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (js_measure_square_row_delta_l ..)))))

/-- 同时解码原相对幂集的全部元素，返回实际的函数图族。 -/
theoremₛ js_measure_decode_graph_l {ω κ K X R ν P T q e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hν : M.mem ν X) (hP : M.mem P X)
    (hT : M.mem T X) (hq : M.mem q X) (he : M.mem e X)
    (power : Source_d X κ P) (enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e ν P) :
    ∃ g D, M.mem g X ∧ Fn0_d P D g ∧
      ∀ C f, Rd_entry_d C f g → M.mem f X ∧ Fn0_d κ ν f ∧
        ∀ x a, Rd_entry_d x a f ↔ M.mem x κ ∧ M.mem a ν ∧
          ∃ S, M.mem S P ∧ Rd_entry_d a S e ∧ Js_measure_square_row_d κ T q C x S := by
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨W, hW, product⟩ := (source.algebra_l (ZF.modelsKP Z)).product κ ν source.cardinal_mem hν
  let φ : BinarySchema 6 := {
    code := closedₛ js_measure_decode_entry_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 6 := ⟨Fin.cases e (Fin.cases q (Fin.cases T (Fin.cases P (Fin.cases ν (fun _ => κ))))),
    fun _ => κ⟩
  have read C p : φ.denote ρ C p ↔ Js_measure_decode_entry_d κ ν P T q e C p :=
    readₛ js_measure_decode_entry_sat_l Z.1 ..
  obtain_dep ⟨g, D, hg, hD, fn, rows⟩ := sc_separation_function_l Z source.omega source.transitive
    model source.theory φ (by
      simp only [schema_read, φ]
      exact js_measure_decode_entry_delta_l ..) ρ
    (Fin.cases he (Fin.cases hq (Fin.cases hT (Fin.cases hP (Fin.cases hν (fun _ => source.cardinal_mem))))))
    hP hW
  refine ⟨g, D, hg, fn, fun C f cf => ?_⟩
  have setSpec p : M.mem p f ↔ M.mem p W ∧ Js_measure_decode_entry_d κ ν P T q e C p :=
    (rows C f cf p).trans (and_congr_right fun _ => read C p)
  have graph x a : Rd_entry_d x a f ↔ M.mem x κ ∧ M.mem a ν ∧
      ∃ S, M.mem S P ∧ Rd_entry_d a S e ∧ Js_measure_square_row_d κ T q C x S := by
    constructor
    · rintro ⟨p, tag, hp⟩
      obtain_dep ⟨y, hy, b, hb, S, hS, code, be, row⟩ := ((setSpec p).mp hp).2
      obtain ⟨ey, eb⟩ := kpair_injective_l M code tag
      subst y b
      exact ⟨hy, hb, S, hS, be, row⟩
    · rintro ⟨hx, ha, S, hS, ae, row⟩
      obtain_dep ⟨p, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total x a
      exact ⟨p, tag, (setSpec p).mpr ⟨(product p).mpr ⟨x, hx, a, ha, tag⟩,
        x, hx, a, ha, S, hS, tag, ae, row⟩⟩
  have total x (hx : M.mem x κ) : ∃ a, M.mem a ν ∧ Rd_entry_d x a f := by
    have hC := ((power C).mp (fn.bound_l cf).1).1
    obtain_dep ⟨S, hS, row⟩ := js_measure_square_row_exists_l Z source hT hq hC hx
    have SP := (power S).mpr ⟨hS, row.1⟩
    obtain_dep ⟨a, ha, ae⟩ := enumerates.2 S SP
    exact ⟨a, ha, (graph x a).mpr ⟨hx, ha, S, SP, ae, row⟩⟩
  have single x a b (xa : Rd_entry_d x a f) (xb : Rd_entry_d x b f) : a = b := by
    obtain_dep ⟨_, _, S, _, ae, sr⟩ := (graph x a).mp xa
    obtain_dep ⟨_, _, U, _, be, ur⟩ := (graph x b).mp xb
    have same := Z.1.eq_of_same_members S U fun y =>
      ⟨fun hy => (ur.2 y (sr.1 y hy)).mpr ((sr.2 y (sr.1 y hy)).mp hy),
        fun hy => (sr.2 y (ur.1 y hy)).mpr ((ur.2 y (ur.1 y hy)).mp hy)⟩
    exact enumerates.1.2 a b S ae (same.symm ▸ be)
  have relation : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) f := fun p hp => by
    obtain_dep ⟨x, _, a, _, _, _, tag, _, _⟩ := ((setSpec p).mp hp).2
    exact ⟨x, a, tag⟩
  have ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f κ ν :=
    ⟨⟨relation, single⟩, fun x => ⟨fun hx => (total x hx).imp fun _ ha => ha.2,
      fun ⟨a, ha⟩ => ((graph x a).mp ha).1⟩, total⟩
  exact ⟨source.transitive D hD f (fn.bound_l cf).2, fn0_of_function_l (ZF.modelsKP Z) ff, graph⟩

private set_predicate Js_measure_encode_point_d / js_measure_encode_point_m (κ ν P T q e f i) in M :=
  ⟪∃ x ∈ κ, ∃ y ∈ κ, ∃ p ∈ T, ∃ a ∈ ν, ∃ S ∈ P, kpair0_sat_l(p, x, y) ∧
    rd_entry0_sat_l(p, i, q) ∧ rd_entry0_sat_l(x, a, f) ∧ rd_entry0_sat_l(a, S, e) ∧ y ∈ S⟫

private theoremₛ js_measure_encode_point_delta_l {d} (κ ν P T q e f i : Term d) :
    (js_measure_encode_point_m κ ν P T q e f i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))))))))

/-- 编码每个原源内函数，代码的各位精确读出该函数值对应的子集。 -/
theoremₛ js_measure_encode_graph_l {ω κ K X R ν P T q e f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hν : M.mem ν X) (hP : M.mem P X)
    (hT : M.mem T X) (hq : M.mem q X) (he : M.mem e X) (hf : M.mem f X)
    (power : Source_d X κ P) (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ)
    (qInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ) (ef : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ν P)
    (ff : Fn0_d κ ν f) :
    ∃ C, M.mem C P ∧ ∀ x y a S p i, M.mem p T → KPair_d M p x y →
      Rd_entry_d p i q → Rd_entry_d x a f → Rd_entry_d a S e → (M.mem i C ↔ M.mem y S) := by
  obtain_dep ⟨c, model⟩ := source.code
  let φ : UnarySchema 7 := {
    code := closedₛ js_measure_encode_point_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 7 := ⟨Fin.cases f (Fin.cases e (Fin.cases q (Fin.cases T (Fin.cases P
    (Fin.cases ν (fun _ => κ)))))), fun _ => κ⟩
  have read i : φ.denote ρ i ↔ Js_measure_encode_point_d κ ν P T q e f i :=
    readₛ js_measure_encode_point_sat_l Z.1 ..
  obtain_dep ⟨C, hC, law⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model
    source.theory φ (by
      simp only [schema_read, φ]
      exact js_measure_encode_point_delta_l ..) ρ
    (Fin.cases hf (Fin.cases he (Fin.cases hq (Fin.cases hT (Fin.cases hP
      (Fin.cases hν (fun _ => source.cardinal_mem))))))) source.cardinal_mem
  have spec i : M.mem i C ↔ M.mem i κ ∧ Js_measure_encode_point_d κ ν P T q e f i :=
    (law i).trans (and_congr_right fun _ => read i)
  refine ⟨C, (power C).mpr ⟨hC, fun i hi => ((spec i).mp hi).1⟩,
    fun x y a S p i hp tag pi xa ae => ?_⟩
  obtain_dep ⟨u, hu, v, hv, tag'⟩ := (product p).mp hp
  obtain ⟨eu, ev⟩ := kpair_injective_l M tag' tag
  subst u v
  constructor
  · intro hi
    obtain_dep ⟨_, x', _, y', _, p', _, a', _, S', _, pair', p'i, x'a', a'e, y'S'⟩ := (spec i).mp hi
    have eqp := qInj.2 p' p i p'i pi
    subst p'
    obtain ⟨ex, ey⟩ := kpair_injective_l M pair' tag
    subst x' y'
    have eqa := (fn0_function_l (ZF.modelsKP Z) ff).1.2 x a' a x'a' xa
    subst a'
    exact (ef.1.2 a S' S a'e ae) ▸ y'S'
  · intro hy
    exact (spec i).mpr ⟨qInj.1.output_mem_of_pairMember pi, x, hu, y, hv, p, hp, a,
      (ff.bound_l xa).2, S, ef.output_mem_of_pairMember ae, tag, pi, xa, ae, hy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
