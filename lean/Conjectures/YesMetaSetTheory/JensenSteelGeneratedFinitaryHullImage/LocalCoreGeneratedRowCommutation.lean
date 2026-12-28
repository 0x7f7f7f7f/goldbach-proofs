import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.LocalCoreReflectionHullRange
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # Generated finite-parameter row commutation

The row hypothesis is localized to finite tuples over the source hull.  The
target-hull minimality argument uses the preimage of an arbitrary closed
target set inside that source hull, so no row hypothesis outside the
generated hull is needed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Row exchange for finite parameter tuples over the specified carriers. -/
noncomputable def Js_hull_rows_on_d {𝒞 : OrderedPairConvention}
    (pairing : 𝒞.Interpretation M) (ω X Y T K K' e A B : M.Domain) : Prop :=
  ∀ {n t s s' p x y}, M.mem n ω → M.mem t T →
    M.IsSetFunctionFromTo pairing s n A → M.IsSetFunctionFromTo pairing s' n B →
    (∀ j a b, M.PairMember pairing j a s → M.PairMember pairing a b e → M.PairMember pairing j b s') →
    pairing.Codes p t s → M.PairMember pairing p x K → M.PairMember pairing x y e →
    ∃ q, pairing.Codes q t s' ∧ M.PairMember pairing q y K'

/-- The transport data needed only for tuples generated over `A`. -/
noncomputable def Js_hull_generated_transport_d {𝒞 : OrderedPairConvention}
    (pairing : 𝒞.Interpretation M) (ω X Y e T A : M.Domain) : Prop :=
  ∀ {n t s s' p}, M.mem n ω → M.mem t T →
    M.IsSetFunctionFromTo pairing s n A → M.IsSetFunctionFromTo pairing s' n Y →
    (∀ j a b, M.PairMember pairing j a s → M.PairMember pairing a b e → M.PairMember pairing j b s') →
    pairing.Codes p t s →
    M.mem s X ∧ M.mem p X ∧ Rd_entry_d t t e ∧ Rd_entry_d s s' e

/-- An elementary map transports a finite function once its letters are
    transported coordinatewise. -/
theoremₛ js_fseq_image_l
    {ω c d X R Y S e n A B s s'}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω)
    (carrierImage : Rd_entry_d A B e) (subA : M.MemberSubset A X)
    (hsX : M.mem s X) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n A)
    (hs' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n B)
    (align : ∀ j a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e →
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s') :
    Rd_entry_d s s' e := by
  obtain_dep ⟨s₀, _, hs₀⟩ := arrow.1.1.2.2 s hsX
  have hnfix := arrow.natural_l Z hω hX hY source target hωX n hn
  have hs₀Fn : Fn0_d n B s₀ :=
    (arrow.function_l Z hω hX hY source target hnfix carrierImage hs₀).mp
      (fn0_of_function_l (ZF.modelsKP Z) hs)
  have hs'Fn : Fn0_d n B s' := fn0_of_function_l (ZF.modelsKP Z) hs'
  have same := hs₀Fn.ext_l Z.1 hs'Fn (by
    intro i hi
    have hiω := hω.transitive (ZF.modelsKP Z) n hn i hi
    obtain_dep ⟨a, _, hia⟩ := hs.2.2 i hi
    have aA := hs.output_mem_of_pairMember hia
    obtain_dep ⟨a₀, _, ha₀⟩ := arrow.1.1.2.2 a (subA a aA)
    have hia₀ := (arrow.entry_l Z hω hX hY source target
      (arrow.natural_l Z hω hX hY source target hωX i hiω) ha₀ hs₀).mp hia
    exact ⟨a₀, hia₀, align i a a₀ hia ha₀⟩)
  exact same ▸ hs₀

/-- Finite-map elementarity supplies the generated parameter transport once
    the actual rule numbers and generated codes are known to lie in the
    source model. -/
theoremₛ js_hull_generated_transport_of_finite_map_l
    {ω c d X R Y S e T A : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (carrierImage : Rd_entry_d X Y e)
    (subA : M.MemberSubset A X)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n A → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n A → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X) :
    Js_hull_generated_transport_d (kp_pair_l (ZF.modelsKP Z)) ω X Y e T A := by
  intro n t s s' p hn ht hs hs' align hp
  have hsX := finiteMem hn hs
  have hpX := codeMem hn ht hs hp
  have hsXFn := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subA
  have tupleImage := js_fseq_image_l Z hω hX hY source target arrow hωX hn
    carrierImage (fun _ h => h) hsX hsXFn hs' align
  exact ⟨hsX, hpX, ruleFixed t ht, tupleImage⟩

/-- Transport of the actual selection graph turns generated parameter
    transport into row exchange on the chosen carriers. -/
theoremₛ js_hull_rows_on_of_generated_transport_l
    {ω c d X R Y S e T K K' A : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (graphImage : Rd_entry_d K K' e)
    (generated : Js_hull_generated_transport_d (kp_pair_l (ZF.modelsKP Z)) ω X Y e T A) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e A Y := by
  intro n t s s' p x y hn ht hs hs' align hp px xy
  obtain_dep ⟨_, hpX, ruleImage, tupleImage⟩ := generated hn ht hs hs' align hp
  obtain_dep ⟨q, _, hpq⟩ := arrow.1.1.2.2 p hpX
  have code : (kp_pair_l (ZF.modelsKP Z)).Codes q t s' :=
    (arrow.kpair_l Z hω hX hY source target hpq ruleImage tupleImage).mp hp
  have entry := (arrow.entry_l Z hω hX hY source target hpq xy graphImage).mp px
  exact ⟨q, code, entry⟩

/-- The same localized row conclusion for the actual internal Skolem
    selection graphs.  Graph transport is an explicit premise: the current
    `Ssk_choice_d` specification permits any witness and therefore does not
    by itself identify two selected witnesses. -/
theoremₛ js_skolem_hull_rows_on_of_finite_map_l
    {ω c d X R Y S e u u' scode C V T D D' K K' A : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (_sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω scode X u C V T D K)
    (_targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω scode Y u' C V T D' K')
    (hωX : M.mem ω X) (carrierImage : Rd_entry_d X Y e)
    (subA : M.MemberSubset A X)
    (graphImage : Rd_entry_d K K' e)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n A → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n A → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e A Y := by
  apply js_hull_rows_on_of_generated_transport_l Z hω hX hY source target arrow graphImage
  exact js_hull_generated_transport_of_finite_map_l Z hω hX hY source target arrow
    hωX carrierImage subA ruleFixed finiteMem codeMem

/-- The exact image of a finitary hull is the hull of the exact seed image.
    Only rows whose source tuples lie in the source hull are used. -/
theoremₛ js_finitary_hull_iteration_image_on_l
    {ω X Y e T D F K D' K' A B H : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e X Y)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e H Y)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B) (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J := by
  obtain_dep ⟨J, image⟩ := ev_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1 hull.2.1
  have JY := Ev_image_d.sub_l (kp_pair_l (ZF.modelsKP Z)) image arrow.1
  obtainₛ E, cut := ⟪e ↾ H⟫ using (kp_pair_l (ZF.modelsKP Z))
  have subtypeFn := cut.isSetFunctionFromTo arrow.1 hull.2.1
  have function : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E H J := by
    refine ⟨subtypeFn.1, subtypeFn.2.1, fun a ha => ?_⟩
    obtain_dep ⟨b, _, ab⟩ := subtypeFn.2.2 a ha
    exact ⟨b, (image b).mpr ⟨a, (cut.2 a b).mp ab⟩, ab⟩
  have bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E H J :=
    ⟨⟨function, fun a b y ay by' => arrow.2 a b y ((cut.2 a y).mp ay).2
      ((cut.2 b y).mp by').2⟩, fun y hy => by
      obtain_dep ⟨a, ha, ay⟩ := (image y).mp hy
      exact ⟨a, ha, (cut.2 a y).mpr ⟨ha, ay⟩⟩⟩
  obtain_dep ⟨V, inv, inverse⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) bijection
  have imageClosed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K' J := by
    intro y value
    obtain_dep ⟨n, s', t, q, hn, hs', ht, hq, qy⟩ := value
    obtain_dep ⟨s, hs, comp⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) hs' inv.1.1
    have align j a b (ja : M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s) (ab : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e) :
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' := by
      obtain_dep ⟨_, b', jb', b'a⟩ := (comp j a).mp ja
      have ab' := ((cut.2 a b').mp ((inverse b' a).mp b'a)).2
      exact arrow.1.1.2 a b' b ab' ab ▸ jb'
    have hsH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H := hs
    have hsX := hsH.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1
    obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
    have pD := (tableDomain p).mpr ⟨t, ht, s, (tuples s).mpr ⟨n, hn, hsX⟩, hp⟩
    obtain_dep ⟨x, hx, px⟩ := sourceGraph.2.2 p pD
    have xH := hull.2.2.1 x ⟨n, s, t, p, hn, hsH, ht, hp, px⟩
    obtain_dep ⟨z, _, xz⟩ := arrow.1.2.2 x (hull.2.1 x xH)
    obtain_dep ⟨q', hq', q'z⟩ := rows hn ht hsH (hs'.mono_target_l (kp_pair_l (ZF.modelsKP Z)) JY)
      align hp px xz
    have equal := targetGraph.1.2 q z y ((kp_pair_l (ZF.modelsKP Z)).unique hq' hq ▸ q'z) qy
    exact (image y).mpr ⟨x, xH, equal ▸ xz⟩
  refine ⟨J, image, ?_, JY, imageClosed, ?_⟩
  · intro y hy
    obtain_dep ⟨x, hx, xy⟩ := (seedImage y).mp hy
    exact (image y).mpr ⟨x, hull.1 x hx, xy⟩
  · intro L BL closedL
    obtainₛ P, preimage :=
      ⟪x ∈ H | ∃ y ∈ L, Formula.satisfies_orderedPairMem_iff(x,y,e)⟫ using (kp_pair_l (ZF.modelsKP Z))
    have PH : M.MemberSubset P H := fun a ha => ((preimage a).mp ha).1
    have PX : M.MemberSubset P X := fun a ha => hull.2.1 a (PH a ha)
    obtainₛ E', restrict := ⟪e ↾ P⟫ using (kp_pair_l (ZF.modelsKP Z))
    have functionY := restrict.isSetFunctionFromTo arrow.1 PX
    have functionL : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E' P L := by
      refine ⟨functionY.1, functionY.2.1, fun a ha => ?_⟩
      obtain_dep ⟨_, b, hb, ab⟩ := (preimage a).mp ha
      exact ⟨b, hb, (restrict.2 a b).mpr ⟨ha, ab⟩⟩
    have LP : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K P := by
      intro x value
      obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, px⟩ := value
      have hsH := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) PH
      have xH := hull.2.2.1 x ⟨n, s, t, p, hn, hsH, ht, hp, px⟩
      obtain_dep ⟨s', hs', comp⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) hs functionL
      have align j a b (ja : M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s) (ab : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e) :
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' :=
        (comp j b).mpr ⟨hs.input_mem_of_pairMember ja, a, ja,
          (restrict.2 a b).mpr ⟨hs.output_mem_of_pairMember ja, ab⟩⟩
      obtain_dep ⟨y, _, xy⟩ := arrow.1.2.2 x (hull.2.1 x xH)
      have hs'Y : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := by
        refine ⟨hs'.1, hs'.2.1, fun j hj => ?_⟩
        obtain_dep ⟨b, _, jb⟩ := hs'.2.2 j hj
        obtain_dep ⟨_, a, _, ab⟩ := (comp j b).mp jb
        exact ⟨b, arrow.1.output_mem_of_pairMember ((restrict.2 a b).mp ab).2, jb⟩
      obtain_dep ⟨q, hq, qy⟩ := rows hn ht hsH hs'Y align hp px xy
      exact (preimage x).mpr
        ⟨xH, y, closedL y ⟨n, s', t, q, hn, hs', ht, hq, qy⟩, xy⟩
    have AP : M.MemberSubset A P := by
      intro x hx
      have xH := hull.1 x hx
      have xX := hull.2.1 x xH
      obtain_dep ⟨y, _, xy⟩ := arrow.1.2.2 x xX
      exact (preimage x).mpr ⟨xH, y, BL y ((seedImage y).mpr ⟨x, hx, xy⟩), xy⟩
    have HP : M.MemberSubset H P := hull.2.2.2 P AP LP
    intro y hy
    obtain_dep ⟨x, hx, xy⟩ := (image y).mp hy
    obtain_dep ⟨_, y', hy', xy'⟩ := (preimage x).mp (HP x hx)
    exact arrow.1.1.2 x y' y xy' xy ▸ hy'

/-- The localized hull-image theorem for the actual internal selection
    rules, using their own parameter spaces and graph domains. -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_l
    {ω c d X R Y S e u u' scode C V T D D' K K' A B H : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω scode X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω scode Y u' C V T D' K')
    (hωX : M.mem ω X) (carrierImage : Rd_entry_d X Y e)
    (subH : M.MemberSubset H X)
    (graphImage : Rd_entry_d K K' e)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J := by
  have rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e H Y :=
    js_skolem_hull_rows_on_of_finite_map_l Z hω hX hY source target arrow
      sourceRule targetRule hωX carrierImage subH graphImage ruleFixed finiteMem codeMem
  exact js_finitary_hull_iteration_image_on_l Z arrow.1 sourceRule.graph targetRule.graph
    sourceRule.params sourceRule.domain rows seedImage hull

/-- Root-range reflection for a hull uses root rows only on the root hull. -/
theoremₛ js_finitary_hull_root_range_on_l
    {ω W Y f T D F K D' K' A B H J : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W Y)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D W)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω W F)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y T K K' f H Y)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω W T K A H)
    (targetHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J) :
    ∀ value, M.mem value J → ∃ preimage, Rd_entry_d preimage value f := by
  obtain_dep ⟨imageSet, hullImage, imageHull⟩ :=
    js_finitary_hull_iteration_image_on_l Z arrow sourceGraph targetGraph
      tuples tableDomain rows seedImage hull
  have same : J = imageSet := fc_hull_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 targetHull imageHull
  intro value hvalue
  obtain_dep ⟨preimage, _, entry⟩ := (hullImage value).mp (same ▸ hvalue)
  exact ⟨preimage, entry⟩

/-- The old-root tail contradiction with rows localized to the transported
    thick hull. -/
theoremₛ js_local_core_weasel_tail_hull_root_exchange_on_l
    {ω tailCode tipCode tailRel tipRel tailMap rootCode rootRel rootMap
      X Y W seed targetSeed hull hullTable hullDomain hullDomain' hullSeq hullGraph
      hullGraph' sourceAllowed targetAllowed rootRangeSet κ rootImage : M.Domain}
    (hω : M.IsOmega ω)
    (tailTransitive : M.TransitiveSet X) (tipTransitive : M.TransitiveSet Y)
    (rootTransitive : M.TransitiveSet W)
    (tailSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) tailCode X tailRel)
    (tipTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y tipRel)
    (rootSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootRel)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω tailCode tipCode X Y tailMap)
    (rootArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode tipCode W Y rootMap)
    (rootCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W rootMap κ rootImage)
    (tailFixed : Rd_entry_d κ κ tailMap)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' tailMap hull Y)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y rootMap)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  obtain_dep ⟨imageSet, hullImage, targetHull⟩ :=
    js_finitary_hull_iteration_image_on_l Z tailArrow.1 sourceGraph targetGraph
      tuples tableDomain rows seedImage sourceHull
  have sourceContains := sourceDef.2 seed sourceSeedMem hull sourceHull
  have κInImage : M.mem κ imageSet :=
    (hullImage κ).mpr ⟨κ, sourceContains, tailFixed⟩
  have κInRootRange := reflectionHullRange targetSeedMem imageSet hullImage
    targetHull κInImage
  obtain_dep ⟨preimage, rootEntry⟩ := rootRange κ κInRootRange
  exact js_local_core_weasel_critical_not_in_range_l Z hω rootTransitive
    tipTransitive rootSource tipTarget rootArrow rootCritical ⟨preimage, rootEntry⟩

/-- Old-root exclusion from generated parameter transport.  Neither the
    image of either whole hull nor a preimage of the exchange point is an
    input; both are obtained by the localized hull-image argument. -/
theoremₛ js_local_core_weasel_old_root_generated_transport_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed hull rootHullDomain rootHullSeq rootHullGraph
      hullTable hullDomain hullDomain' hullSeq hullGraph hullGraph'
      sourceAllowed targetAllowed : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootSeedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f seed targetSeed)
    (seedRoot : M.MemberSubset seed W)
    (rootGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) rootHullGraph rootHullDomain W)
    (rootTuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω W rootHullSeq)
    (rootTableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) rootHullDomain hullTable rootHullSeq)
    (rootGraphImage : Rd_entry_d rootHullGraph hullGraph' f)
    (rootGenerated : ∀ rootHull, Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootHullGraph seed rootHull →
      Js_hull_generated_transport_d (kp_pair_l (ZF.modelsKP Z)) ω W Y f hullTable rootHull)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (tailGraphImage : Rd_entry_d hullGraph hullGraph' h)
    (tailGenerated : Js_hull_generated_transport_d (kp_pair_l (ZF.modelsKP Z)) ω X Y h hullTable hull)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  obtain_dep ⟨_, _, rootHull, _, _, _, _, _, rootSourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega (T := hullTable) rootGraph seedRoot
  have rootRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootHullGraph hullGraph' f rootHull Y :=
    js_hull_rows_on_of_generated_transport_l Z maps.omega rootTransitive tipTransitive
      rootModel tipModel rootArrow rootGraphImage (rootGenerated rootHull rootSourceHull)
  have tailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' h hull Y :=
    js_hull_rows_on_of_generated_transport_l Z maps.omega stageTransitive tipTransitive
      stageModel tipModel tailArrow tailGraphImage tailGenerated
  obtainₛ rootRangeSet, rootRangeSpec :=
    ⟪value ∈ Y | ∃ preimage ∈ W, Formula.satisfies_orderedPairMem_iff(preimage, value, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have rootRange : ∀ value, M.mem value rootRangeSet →
      ∃ preimage, Rd_entry_d preimage value f := by
    intro value hvalue
    obtain_dep ⟨_, preimage, _, entry⟩ := (rootRangeSpec value).mp hvalue
    exact ⟨preimage, entry⟩
  have reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet := by
    intro _ imageSet _ targetHull κInImage
    obtain_dep ⟨preimage, entry⟩ :=
      js_finitary_hull_root_range_on_l Z rootArrow.1 rootGraph targetGraph
        rootTuples rootTableDomain rootRows rootSeedImage rootSourceHull targetHull κ κInImage
    exact (rootRangeSpec κ).mpr
      ⟨targetHull.2.1 κ κInImage, preimage, rootArrow.1.1.input_mem_of_pairMember entry, entry⟩
  exact js_local_core_weasel_tail_hull_root_exchange_on_l Z maps.omega stageTransitive
    tipTransitive rootTransitive stageModel tipModel rootModel tailArrow rootArrow
    terminalCritical tailFixed sourceGraph targetGraph tuples tableDomain tailRows
    seedImage sourceHull sourceDef sourceSeedMem targetSeedMem rootRange reflectionHullRange

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
