import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.CollapsingIterationCofinality
import YesMetaZFC.SetTheory.FunctionImage

/-! # 厚种子沿原迭代图的像与回拉

在原迭代图连续的强厚集内细化。任意源端厚种子有细化的厚像。任意
目标厚种子可先与这个强厚集的像相交，再取出源端的实际厚种子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_continuous_seed_image_l
    {i δ θ τ targetAllowed C : M.Domain}
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (club : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed) :
    ∃ B, Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) θ τ targetAllowed B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) i C B := by
  obtain_dep ⟨B, hB, read⟩ := js_tau_club_image_l (kp_pair_l (ZF.modelsKP Z)) Z ordinalMap club continuous
  have image : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) i C B := by
    intro b
    exact (read b).trans ⟨And.right, fun ⟨a, ha, ab⟩ =>
      ⟨ordinalMap.isSetFunctionFromTo.output_mem_of_pairMember ab, a, ha, ab⟩⟩
  exact ⟨B, ⟨hB, fun b hb => by
    obtain_dep ⟨a, ha, ab⟩ := (image b).mp hb
    exact allowed a b ha ab⟩, image⟩

/-- Every thick source seed can be refined inside the original continuity
    witness so that the actual image of the refinement is thick. -/
theoremₛ js_thick_iteration_seed_image_l
    {i e X Y δ θ τ sourceAllowed targetAllowed C U V A : M.Domain}
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (arrow : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e X Y)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ B, M.mem B U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed B)
    (targetSpec : ∀ B, M.mem B V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed B)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (hA : M.mem A U) :
    ∃ A' B, M.mem A' U ∧ M.MemberSubset A' A ∧ M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B := by
  have hC : M.mem C U := (sourceSpec C).mpr
    ⟨fun a ha => δX a (strong.1.1 a ha), C, strong, fun _ h => h⟩
  obtain_dep ⟨W, hW, WA, WC⟩ := sourceFilter.2.2.2 A C hA hC
  obtain_dep ⟨_, A', strongA', A'W⟩ := (sourceSpec W).mp hW
  have A'C : M.MemberSubset A' C := fun a ha => WC a (A'W a ha)
  obtain_dep ⟨B, strongB, image⟩ := js_continuous_seed_image_l Z ordinalMap strongA'.1
    (fun a b ha hcf ab => continuous a b (A'C a ha) hcf ab)
    (fun a b ha ab => allowed a b (A'C a ha) ab)
  refine ⟨A', B, (sourceSpec A').mpr
    ⟨fun a ha => δX a (strongA'.1.1 a ha), A', strongA', fun _ h => h⟩,
    fun a ha => WA a (A'W a ha), (targetSpec B).mpr
    ⟨fun b hb => θY b (strongB.1.1 b hb), B, strongB, fun _ h => h⟩, ?_⟩
  intro b
  constructor
  · intro hb
    obtain_dep ⟨a, ha, ab⟩ := (image b).mp hb
    exact ⟨a, ha, agrees a b ab⟩
  · rintro ⟨a, ha, ab⟩
    obtain_dep ⟨b', _, ab'⟩ := ordinalMap.isSetFunctionFromTo.2.2 a (strongA'.1.1 a ha)
    have eq := arrow.1.2 a b' b (agrees a b' ab') ab
    exact (image b).mpr ⟨a, ha, eq ▸ ab'⟩

/-- Intersect a target seed with the continuous thick image. The resulting
    strong witness has a thick exact preimage under the original arrow. -/
theoremₛ js_thick_iteration_seed_pull_l
    {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V B : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (hB : M.mem B V) :
    ∃ A D, M.mem A U ∧ M.MemberSubset D B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A D := by
  obtain_dep ⟨E, strongE, image⟩ := js_continuous_seed_image_l Z ordinalMap strong.1 continuous allowed
  have hE : M.mem E V := (targetSpec E).mpr
    ⟨fun b hb => θY b (strongE.1.1 b hb), E, strongE, fun _ h => h⟩
  obtain_dep ⟨W, hW, WB, WE⟩ := targetFilter.2.2.2 B E hB hE
  obtain_dep ⟨_, D, strongD, DW⟩ := (targetSpec W).mp hW
  obtainₛ A, read := ⟪a ∈ C | ∃ b ∈ D, Formula.satisfies_orderedPairMem_iff(a,b,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have fn := ordinalMap.isSetFunctionFromTo
  have aC : M.MemberSubset A C := fun x hx => ((read x).mp hx).1
  have mem_iff {a x b y : M.Domain} (ab : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i) (xy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y i) :
      M.mem a x ↔ M.mem b y :=
    Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target arrow (agrees a b ab) (agrees x y xy)
  have τclub : Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ A := by
    refine ⟨fun a ha => strong.1.1 a (aC a ha), ?_, ?_⟩
    · intro x hx
      obtain_dep ⟨y, hy, xy⟩ := fn.2.2 x hx
      obtain_dep ⟨b, bD, yb⟩ := strongD.1.2.1 y hy
      obtain_dep ⟨a, ha, ab⟩ := (image b).mp (WE b (DW b bD))
      exact ⟨a, (read a).mpr ⟨ha, b, bD, ab⟩, (mem_iff xy ab).mpr yb⟩
    · intro a ha hcf acc
      have accC : Oc_acc_d C a :=
        ⟨acc.1.imp (fun x hx => ⟨hx.1, aC x hx.2⟩),
          fun x hx => (acc.2 x hx).imp (fun z hz => ⟨hz.1, hz.2.1, aC z hz.2.2⟩)⟩
      have haC := strong.1.2.2 a ha hcf accC
      obtain_dep ⟨b, hb, ab⟩ := fn.2.2 a ha
      have cb := continuous a b haC hcf ab
      obtain_dep ⟨s, hs⟩ := hcf.hasCofinalSequence
      have bcf := (js_collapsing_iteration_ambient_cofinality_l Z hω tX tY source target arrow
        (agrees a b ab) hcf hs (fun y hy => by
          obtain_dep ⟨x, z, xa, xz, yz⟩ := cb y hy
          exact ⟨x, z, xa, agrees x z xz, yz⟩)).1
      have accD : Oc_acc_d D b := by
        constructor
        · obtain_dep ⟨x, xa, hx⟩ := acc.1
          obtain_dep ⟨_, y, hy, xy⟩ := (read x).mp hx
          exact ⟨y, (mem_iff xy ab).mp xa, hy⟩
        · intro y hy
          obtain_dep ⟨x, z, xa, xz, yz⟩ := cb y hy
          obtain_dep ⟨x', x'a, xx', hx'⟩ := acc.2 x xa
          obtain_dep ⟨_, z', hz', x'z'⟩ := (read x').mp hx'
          have zz' := (mem_iff xz x'z').mp xx'
          have z'ord := ordinalMap.isLimitOrdinal.1.mem (fn.output_mem_of_pairMember x'z')
          exact ⟨z', (mem_iff x'z' ab).mp x'a, z'ord.transitive z zz' y yz, hz'⟩
      exact (read a).mpr ⟨haC, b, strongD.1.2.2 b hb bcf accD, ab⟩
  refine ⟨A, D, (sourceSpec A).mpr
    ⟨fun a ha => δX a (τclub.1 a ha), A, ⟨τclub, fun a ha => strong.2 a (aC a ha)⟩,
      fun _ h => h⟩, fun b hb => WB b (DW b hb), ?_⟩
  intro b
  constructor
  · intro hb
    obtain_dep ⟨a, ha, ab⟩ := (image b).mp (WE b (DW b hb))
    exact ⟨a, (read a).mpr ⟨ha, b, hb, ab⟩, agrees a b ab⟩
  · rintro ⟨a, ha, ab⟩
    obtain_dep ⟨_, b', hb', ab'⟩ := (read a).mp ha
    have eq := arrow.1.1.1.2 a b' b (agrees a b' ab') ab
    exact eq ▸ hb'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
