import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.SetTheory.InnerModel.Separation.Family

/-! # 派生扩张子分量中的实际短交

在 Jensen–Steel Claim 5.12 中，原长度闭包收回整个测度一列。
源内的有限基运算给出实际相对交，同一个反射嵌入在原种子处读回它的测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_rud_relative_intersection_l (hKP : M.Models KP) {N D R : M.Domain}
    (rud : Rd_closed_d N) (hD : M.mem D N) (hR : M.mem R N) :
    ∃ C, M.mem C N ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ ∀ T, M.mem T R → M.mem x T := by
  obtain_dep ⟨H, hH, union⟩ := rud.union_l hKP hD hR
  obtain_dep ⟨P, hP, product⟩ := rud.exists_l hKP .prod hD hR hD
  obtain_dep ⟨E, hE, membership⟩ := rud.exists_l hKP .mem hH hH hH
  obtain_dep ⟨Q, hQ, diff⟩ := rud.exists_l hKP .diff hP hE hD
  have missing x T : Rd_entry_d x T Q ↔ M.mem x D ∧ M.mem T R ∧ ¬ M.mem x T := by
    constructor
    · rintro ⟨p, hp, hpQ⟩
      obtain_dep ⟨hpP, hpE⟩ := (diff p).mp hpQ
      obtain_dep ⟨y, S, hy, hS, hp'⟩ := (product p).mp hpP
      obtain ⟨eqX, eqT⟩ := kpair_injective_l M hp' hp
      subst y S
      exact ⟨hy, hS, fun h => hpE ((membership p).mpr
        ⟨x, T, (union x).mpr (Or.inl hy), (union T).mpr (Or.inr hS), h, hp'⟩)⟩
    · rintro ⟨hx, hT, h⟩
      obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total x T
      refine ⟨p, hp, (diff p).mpr ⟨(product p).mpr ⟨x, T, hx, hT, hp⟩, ?_⟩⟩
      intro hpE
      obtain_dep ⟨y, S, _, _, hyS, hp'⟩ := (membership p).mp hpE
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp' hp
      exact h hyS
  obtain_dep ⟨G, hG, fibers⟩ := rud.exists_l hKP .fibers hQ hR hQ
  obtain_dep ⟨B, hB, bad⟩ := rud.exists_l hKP .union hG hG hG
  have omitted x (hx : M.mem x D) : M.mem x B ↔ ∃ T, M.mem T R ∧ ¬ M.mem x T := by
    refine (bad x).trans ⟨?_, ?_⟩
    · rintro ⟨S, hS, hxS⟩
      obtain_dep ⟨T, hT, fiber⟩ := (fibers S).mp hS
      exact ⟨T, hT, ((missing x T).mp ((fiber x).mp hxS)).2.2⟩
    · rintro ⟨T, hT, hxT⟩
      obtain_dep ⟨S, fiber⟩ := rd_fiber_exists_l hKP Q T
      exact ⟨S, (fibers S).mpr ⟨T, hT, fiber⟩, (fiber x).mpr ((missing x T).mpr ⟨hx, hT, hxT⟩)⟩
  obtain_dep ⟨C, hC, inter⟩ := rud.exists_l hKP .diff hD hB hD
  refine ⟨C, hC, fun x => (inter x).trans (and_congr_right fun hx => ?_)⟩
  exact ⟨fun n T hT => Classical.byContradiction fun hxT => n ((omitted x hx).mpr ⟨T, hT, hxT⟩),
    fun all h => by
      obtain ⟨T, hT, hxT⟩ := (omitted x hx).mp h
      exact hxT (all T hT)⟩

/-- ν 及其各索引被原嵌入固定时，实际长度为 ν 的测度一列的相对交属于源，
    原种子命中它的像，因而它属于同一个派生分量。 -/
theoremₛ js_derived_intersection_l {ω N V A B π D D' a U ν F : M.Domain}
    (hw : M.IsOmega ω) (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π)
    (rud : Rd_closed_d N) (closed : Ec_closed_d ν N)
    (lengthFixed : Rd_entry_d ν ν π)
    (indexFixed : ∀ i, M.mem i ν → Rd_entry_d i i π)
    (space : Rd_entry_d D D' π) (seed : M.mem a D')
    (derived : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) π a D U) (family : Fn0_d ν U F) :
    ∃ C C', M.mem C N ∧ Rd_entry_d C C' π ∧ M.mem a C' ∧ M.mem C U ∧
      ∀ x, M.mem x C ↔ M.mem x D ∧ ∀ i T, Rd_entry_d i T F → M.mem x T := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have fN := closed F (family.retarget_l fun i T iT => by
    obtain_dep ⟨_, T', tImage, _⟩ := (derived T).mp (family.bound_l iT).2
    exact map.input_mem_of_pairMember tImage)
  obtain_dep ⟨R, rN, range⟩ := rud.exists_l (ZF.modelsKP Z) .range fN fN fN
  obtain_dep ⟨C, cN, inter⟩ := js_rud_relative_intersection_l (ZF.modelsKP Z) rud
    (map.input_mem_of_pairMember space) rN
  have familyR : Fn0_d ν R F := family.retarget_l fun i T iT => (range T).mpr ⟨i, iT⟩
  obtain_dep ⟨F', _, fImage⟩ := map.2.2 F fN
  obtain_dep ⟨R', _, rImage⟩ := map.2.2 R rN
  obtain_dep ⟨C', _, cImage⟩ := map.2.2 C cN
  have target := fn0_function_l (ZF.modelsKP Z) ((spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans
    lengthFixed rImage fImage).mp familyR)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.forallMem (.bound 3) (Formula.forallMem (.bound 3)
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)))
    delta0 := deltaₛ .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _))) }
  let env (f r n : M.Domain) : Env M 3 := ⟨Fin.cases f (Fin.cases r (fun _ => n)), fun _ => n⟩
  have read f r n x : φ.toUnarySchema.denote (env f r n) x ↔
      ∀ i, M.mem i n → ∀ T, M.mem T r → Rd_entry_d i T f → M.mem x T := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have cut x : M.mem x C ↔ M.mem x D ∧ φ.toUnarySchema.denote (env F R ν) x :=
    (inter x).trans (and_congr_right fun _ => ⟨fun all => (read F R ν x).mpr (fun _ _ T hT _ => all T hT),
      fun h T hT => by
        obtain_dep ⟨i, iT⟩ := (range T).mp hT
        exact (read F R ν x).mp h i (family.bound_l iT).1 T hT iT⟩)
  have targetTruth : φ.toUnarySchema.denote (env F' R' ν) a := by
    apply (read F' R' ν a).mpr
    intro i hi T _ iT
    obtain_dep ⟨S, hS, iS⟩ := family.2.1 i hi
    obtain_dep ⟨_, S', sImage, aS⟩ := (derived S).mp hS
    have iS' := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans (indexFixed i hi) sImage fImage).mp iS
    exact target.1.2 i S' T iS' iT ▸ aS
  have measured := (ed_value_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans space seed derived φ
    (env F R ν) (env F' R' ν) (Fin.cases fImage (Fin.cases rImage (fun _ => lengthFixed))) cN cut).mpr targetTruth
  have subC : M.MemberSubset C D := fun x hx => ((inter x).mp hx).1
  have hit := (ed_filter_member_l (kp_pair_l (ZF.modelsKP Z)) map.1 derived subC cImage).mp measured
  refine ⟨C, C', cN, cImage, hit, measured, fun x => (inter x).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun h i T iT => h T ((range T).mpr ⟨i, iT⟩), fun h T hT => by
    obtain_dep ⟨i, iT⟩ := (range T).mp hT
    exact h i T iT⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
