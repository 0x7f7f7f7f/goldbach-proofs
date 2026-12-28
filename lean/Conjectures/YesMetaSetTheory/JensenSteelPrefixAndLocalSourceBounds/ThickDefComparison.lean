import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.ThickIterationSeeds
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 共同迭代目标中的厚壳交

Jensen–Steel 4.29 的壳交计算。沿原迭代图拉回任意目标厚种子，再用源端
厚种子的细化厚像得到反向包含。两张图给出同一厚壳交时，取实际比较双射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A completed iteration arrow takes the actual source intersection onto
    the actual target intersection of thick hulls. -/
theoremₛ js_thick_def_iteration_image_l
    {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V
      T D F K D' K' P Q : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (defX : ∀ x, M.mem x P ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U x)
    (defY : ∀ y, M.mem y Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V y) :
    Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e P Q := by
  have sourceHull {A : M.Domain} (hA : M.mem A U) : ∃ H, Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H := by
    obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := T) sourceGraph
      ((sourceSpec A).mp hA).1
    exact ⟨H, hull⟩
  have refineImage {A : M.Domain} (hA : M.mem A U) :
      ∃ A' B, M.mem A' U ∧ M.MemberSubset A' A ∧ M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B :=
    js_thick_iteration_seed_image_l Z ordinalMap arrow.1.1 agrees δX θY sourceSpec targetSpec
      sourceFilter strong continuous allowed hA
  have compareHulls {A B H : M.Domain} (image : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B)
      (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
      ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1 sourceGraph targetGraph tuples tableDomain rows image hull
  intro y
  constructor
  · intro hy
    have defMember := (defY y).mp hy
    obtain_dep ⟨A, B, hA, _, hB, seedImage⟩ := refineImage sourceFilter.2.1
    obtain_dep ⟨H, hull⟩ := sourceHull hA
    obtain_dep ⟨J, image, targetHull⟩ := compareHulls seedImage hull
    obtain_dep ⟨x, _, xy⟩ := (image y).mp (defMember.2 B hB J targetHull)
    refine ⟨x, (defX x).mpr ⟨arrow.1.1.input_mem_of_pairMember xy, ?_⟩, xy⟩
    intro A₀ hA₀ H₀ hull₀
    obtain_dep ⟨A₁, B₁, hA₁, sub, hB₁, seeds⟩ := refineImage hA₀
    obtain_dep ⟨H₁, hull₁⟩ := sourceHull hA₁
    obtain_dep ⟨J₁, image₁, targetHull₁⟩ := compareHulls seeds hull₁
    obtain_dep ⟨x', hx', x'y⟩ := (image₁ y).mp (defMember.2 B₁ hB₁ J₁ targetHull₁)
    have eq := arrow.1.2 x' x y x'y xy
    exact hull₁.2.2.2 H₀ (fun a ha => hull₀.1 a (sub a ha)) hull₀.2.2.1 x (eq ▸ hx')
  · rintro ⟨x, hx, xy⟩
    have defMember := (defX x).mp hx
    refine (defY y).mpr ⟨arrow.1.1.output_mem_of_pairMember xy, ?_⟩
    intro B hB J targetHull
    obtain_dep ⟨A, B', hA, sub, seedImage⟩ := js_thick_iteration_seed_pull_l Z hω tX tY
      source target ordinalMap arrow agrees δX θY sourceSpec targetSpec targetFilter strong continuous allowed hB
    obtain_dep ⟨H, hull⟩ := sourceHull hA
    obtain_dep ⟨J', image, targetHull'⟩ := compareHulls seedImage hull
    have hy := (image y).mpr ⟨x, defMember.2 A hA H hull, xy⟩
    exact targetHull'.2.2.2 J (fun b hb => targetHull.1 b (sub b hb)) targetHull.2.2.1 y hy

/-- The restrictions of two actual comparison arrows to their thick hull
    intersections induce a membership isomorphism by the common image. -/
theoremₛ js_thick_def_common_image_compare_l
    {ω c c' d R R' S e f X X' Y P P' Q : M.Domain}
    (hω : M.IsOmega ω)
    (leftSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (rightSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R') (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d X' Y f)
    (subLeft : M.MemberSubset P X) (subRight : M.MemberSubset P' X')
    (leftImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e P Q) (rightImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f P' Q) :
    ∃ k, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k P P' ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y k ↔ M.mem x P ∧
        ∃ z, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z e ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) y z f) ∧
      ∀ x a y b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y k → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b k → (M.mem x a ↔ M.mem y b) := by
  obtainₛ k, fn, graph := ⟪x ∈ P ↦ y ∈ P' | ∃ z,
    Formula.satisfies_orderedPairMem_iff(x,z,e) ∧ Formula.satisfies_orderedPairMem_iff(y,z,f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨z, _, xz⟩ := left.1.1.2.2 x (subLeft x hx)
    obtain_dep ⟨y, _, yz⟩ := (rightImage z).mp ((leftImage z).mpr ⟨x, hx, xz⟩)
    exact ⟨y, z, xz, yz⟩
  case unique =>
    intro x _ y y' hy hy'
    obtain_dep ⟨z, xz, yz⟩ := hy
    obtain_dep ⟨z', xz', y'z'⟩ := hy'
    have eq := left.1.1.1.2 x z z' xz xz'
    exact right.1.2 y y' z' (eq ▸ yz) y'z'
  case bound =>
    intro x y hx hy
    obtain_dep ⟨z, xz, yz⟩ := hy
    obtain_dep ⟨y', hy', y'z⟩ := (rightImage z).mp ((leftImage z).mpr ⟨x, hx, xz⟩)
    exact right.1.2 y' y z y'z yz ▸ hy'
  refine ⟨k, ⟨⟨fn, ?_⟩, ?_⟩, graph, ?_⟩
  · intro x x' y xy x'y
    obtain_dep ⟨_, z, xz, yz⟩ := (graph x y).mp xy
    obtain_dep ⟨_, z', x'z', yz'⟩ := (graph x' y).mp x'y
    have eq := right.1.1.1.2 y z z' yz yz'
    exact left.1.2 x x' z' (eq ▸ xz) x'z'
  · intro y hy
    obtain_dep ⟨z, _, yz⟩ := right.1.1.2.2 y (subRight y hy)
    obtain_dep ⟨x, hx, xz⟩ := (leftImage z).mp ((rightImage z).mpr ⟨y, hy, yz⟩)
    exact ⟨x, hx, (graph x y).mpr ⟨hx, z, xz, yz⟩⟩
  · intro x a y b xy ab
    obtain_dep ⟨_, z, xz, yz⟩ := (graph x y).mp xy
    obtain_dep ⟨_, w, aw, bw⟩ := (graph a b).mp ab
    exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω leftSource target left xz aw).trans
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω rightSource target right yz bw).symm

/-- The comparison graph transports the right collapse to the left
    intersection. Collapse uniqueness identifies the two transitive carriers. -/
theoremₛ js_thick_def_common_collapse_l
    {ω c c' d R R' S e f X X' Y P P' Q B B' F F' : M.Domain}
    (hω : M.IsOmega ω)
    (leftSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (rightSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R') (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d X' Y f)
    (subLeft : M.MemberSubset P X) (subRight : M.MemberSubset P' X')
    (leftImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e P Q) (rightImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f P' Q)
    (transLeft : M.TransitiveSet B) (transRight : M.TransitiveSet B')
    (collapseLeft : Mc_iso_d P B F) (collapseRight : Mc_iso_d P' B' F') : B = B' := by
  obtain_dep ⟨k, bijection, _, member⟩ := js_thick_def_common_image_compare_l Z hω
    leftSource rightSource target left right subLeft subRight leftImage rightImage
  let kp := ZF.modelsKP Z
  obtain_dep ⟨G, function, comp⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) bijection.1.1
    (fn0_function_l kp collapseRight.function)
  have transported : Mc_map_d P B' G := by
    refine ⟨fn0_of_function_l kp function, ?_, ?_⟩
    · intro z hz
      obtain_dep ⟨y, yz⟩ := collapseRight.onto z hz
      obtain_dep ⟨x, hx, xy⟩ := bijection.2 y (collapseRight.function.bound_l yz).1
      exact ⟨x, (comp x z).mpr ⟨hx, y, xy, yz⟩⟩
    · intro x a z w xz aw
      obtain_dep ⟨_, y, xy, yz⟩ := (comp x z).mp xz
      obtain_dep ⟨_, b, ab, bw⟩ := (comp a w).mp aw
      exact (member x a y b xy ab).trans (collapseRight.member y b z w yz bw)
  exact (mc_map_unique_l (ZF.models_kpi_l Z) collapseLeft.toMc_map_d transported transLeft transRight).1

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
