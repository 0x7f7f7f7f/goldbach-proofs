import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 原有限元壳沿迭代图的精确像

对像内任意内部有限序列，沿原限制图的逆图逐项回拉。逐行保持原运算足以
证明壳的像封闭，并将其最小性传给目标。两边的壳都使用原实际运算表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Compatibility of the two actual tables on one rule and a transported
    tuple. The target value is computed at the same rule number. -/
noncomputable def Js_hull_rows_d (ω X Y T K K' e : M.Domain) : Prop :=
  ∀ {n t s s' p x y}, M.mem n ω → M.mem t T →
    M.IsSetFunctionFromTo I s n X → M.IsSetFunctionFromTo I s' n Y →
    (∀ j a b, M.PairMember I j a s → M.PairMember I a b e → M.PairMember I j b s') →
    I.Codes p t s → M.PairMember I p x K → M.PairMember I x y e →
    ∃ q, I.Codes q t s' ∧ M.PairMember I q y K'

/-- The actual image of the source hull equals the hull of the exact image
    seed, provided the original tables agree on the transported rows. -/
theoremₛ js_finitary_hull_iteration_image_l (Z : M.Models ZF)
    {ω X Y e T D F K D' K' A B H : M.Domain}
    (arrow : M.IsSetInjectionFromTo I e X Y)
    (sourceGraph : M.IsSetFunctionFromTo I K D X)
    (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : Fseq_space_d I ω X F) (tableDomain : M.IsCartesianProduct I D T F)
    (rows : Js_hull_rows_d I ω X Y T K K' e)
    (seedImage : Ev_image_d I e A B) (hull : Fc_hull_d I ω X T K A H) :
    ∃ J, Ev_image_d I e H J ∧ Fc_hull_d I ω Y T K' B J := by
  obtain_dep ⟨J, image⟩ := ev_image_l I Z arrow.1 hull.2.1
  have JY := Ev_image_d.sub_l I image arrow.1
  obtainₛ E, cut := ⟪e ↾ H⟫ using I
  have subtypeFn := cut.isSetFunctionFromTo arrow.1 hull.2.1
  have function : M.IsSetFunctionFromTo I E H J := by
    refine ⟨subtypeFn.1, subtypeFn.2.1, fun a ha => ?_⟩
    obtain_dep ⟨b, _, ab⟩ := subtypeFn.2.2 a ha
    exact ⟨b, (image b).mpr ⟨a, (cut.2 a b).mp ab⟩, ab⟩
  have bijection : M.IsSetBijectionFromTo I E H J :=
    ⟨⟨function, fun a b y ay by' => arrow.2 a b y ((cut.2 a y).mp ay).2
      ((cut.2 b y).mp by').2⟩, fun y hy => by
      obtain_dep ⟨a, ha, ay⟩ := (image y).mp hy
      exact ⟨a, ha, (cut.2 a y).mpr ⟨ha, ay⟩⟩⟩
  obtain_dep ⟨V, inv, inverse⟩ := ZF.exists_inverseBijectionWithPairs Z I bijection
  have imageClosed : Fc_closed_d I ω T K' J := by
    intro y value
    obtain_dep ⟨n, s', t, q, hn, hs', ht, hq, qy⟩ := value
    obtain_dep ⟨s, hs, comp⟩ := ZF.exists_compositionFunction Z I hs' inv.1.1
    have align j a b (ja : M.PairMember I j a s) (ab : M.PairMember I a b e) :
        M.PairMember I j b s' := by
      obtain_dep ⟨_, b', jb', b'a⟩ := (comp j a).mp ja
      have ab' := ((cut.2 a b').mp ((inverse b' a).mp b'a)).2
      exact arrow.1.1.2 a b' b ab' ab ▸ jb'
    have hsX := hs.mono_target_l I hull.2.1
    obtain_dep ⟨p, hp⟩ := I.total t s
    have pD := (tableDomain p).mpr ⟨t, ht, s, (tuples s).mpr ⟨n, hn, hsX⟩, hp⟩
    obtain_dep ⟨x, hx, px⟩ := sourceGraph.2.2 p pD
    have xH := hull.2.2.1 x ⟨n, s, t, p, hn, hs, ht, hp, px⟩
    obtain_dep ⟨z, _, xz⟩ := arrow.1.2.2 x hx
    obtain_dep ⟨q', hq', q'z⟩ := rows hn ht hsX (hs'.mono_target_l I JY)
      align hp px xz
    have equal := targetGraph.1.2 q z y (I.unique hq' hq ▸ q'z) qy
    exact (image y).mpr ⟨x, xH, equal ▸ xz⟩
  refine ⟨J, image, ?_, JY, imageClosed, ?_⟩
  · intro y hy
    obtain_dep ⟨x, hx, xy⟩ := (seedImage y).mp hy
    exact (image y).mpr ⟨x, hull.1 x hx, xy⟩
  · intro L BL closedL
    obtainₛ P, preimage := ⟪x ∈ X | ∃ y ∈ L, Formula.satisfies_orderedPairMem_iff(x,y,e)⟫ using I
    have PX : M.MemberSubset P X := fun a ha => ((preimage a).mp ha).1
    obtainₛ E', restrict := ⟪e ↾ P⟫ using I
    have functionY := restrict.isSetFunctionFromTo arrow.1 PX
    have functionL : M.IsSetFunctionFromTo I E' P L := by
      refine ⟨functionY.1, functionY.2.1, fun a ha => ?_⟩
      obtain_dep ⟨_, b, hb, ab⟩ := (preimage a).mp ha
      exact ⟨b, hb, (restrict.2 a b).mpr ⟨ha, ab⟩⟩
    have LP : Fc_closed_d I ω T K P := by
      intro x value
      obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, px⟩ := value
      obtain_dep ⟨s', hs', comp⟩ := ZF.exists_compositionFunction Z I hs functionL
      have align j a b (ja : M.PairMember I j a s) (ab : M.PairMember I a b e) :
          M.PairMember I j b s' :=
        (comp j b).mpr ⟨hs.input_mem_of_pairMember ja, a, ja,
          (restrict.2 a b).mpr ⟨hs.output_mem_of_pairMember ja, ab⟩⟩
      have xX := sourceGraph.output_mem_of_pairMember px
      obtain_dep ⟨y, _, xy⟩ := arrow.1.2.2 x xX
      have hs'Y : M.IsSetFunctionFromTo I s' n Y := by
        refine ⟨hs'.1, hs'.2.1, fun j hj => ?_⟩
        obtain_dep ⟨b, _, jb⟩ := hs'.2.2 j hj
        obtain_dep ⟨_, a, _, ab⟩ := (comp j b).mp jb
        exact ⟨b, arrow.1.output_mem_of_pairMember ((restrict.2 a b).mp ab).2, jb⟩
      obtain_dep ⟨q, hq, qy⟩ := rows hn ht (hs.mono_target_l I PX) hs'Y align hp px xy
      exact (preimage x).mpr ⟨xX, y, closedL y ⟨n, s', t, q, hn, hs', ht, hq, qy⟩, xy⟩
    have AP : M.MemberSubset A P := by
      intro x hx
      have xX := hull.2.1 x (hull.1 x hx)
      obtain_dep ⟨y, _, xy⟩ := arrow.1.2.2 x xX
      exact (preimage x).mpr ⟨xX, y, BL y ((seedImage y).mpr ⟨x, hx, xy⟩), xy⟩
    intro y hy
    obtain_dep ⟨x, hx, xy⟩ := (image y).mp hy
    obtain_dep ⟨_, y', hy', xy'⟩ := (preimage x).mp (hull.2.2.2 P AP LP x hx)
    exact arrow.1.1.2 x y' y xy' xy ▸ hy'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
