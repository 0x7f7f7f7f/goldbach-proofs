import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroIterableStage

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_singleton_pushforward_d
    (μ D π U V : M.Domain) : Prop where
  read : ∀ A B, M.MemberSubset A μ →
    (∀ s, M.mem s B ↔ M.mem s D ∧
      ∃ x, Rd_entry_d s x π ∧ M.mem x A) →
    (M.mem A U ↔ M.mem B V)

structure Js_order_zero_singleton_source_separation_d
    (X μ D π : M.Domain) : Prop where
  precompose_mem : ∀ g h,
    M.mem g X → Fn0_d μ X g → Fn0_d D X h →
    (∀ s x, Rd_entry_d s x h ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g) →
    M.mem h X

structure Js_order_zero_singleton_coordinate_data_d
    (I : kpair_convention_l.Interpretation M) (ω μ L X F : M.Domain) : Type u where
  one : M.Domain
  zero : M.Domain
  zero_mem : M.mem zero one
  one_mem : M.mem one ω
  singleton : ∀ i, M.mem i one → i = zero
  a : M.Domain
  D : M.Domain
  V : M.Domain
  π : M.Domain
  index : Ei_d ω L a
  support : Fn0_d one L a
  support_zero : Rd_entry_d zero μ a
  space : Ep_space_d μ one D
  measure : Rd_entry_d a V F
  projection : M.IsSetFunctionFromTo I π D μ
  projection_read : ∀ s x,
    Rd_entry_d s x π ↔ M.mem s D ∧ Rd_entry_d zero x s
  projection_injective : ∀ s t x,
    Rd_entry_d s x π → Rd_entry_d t x π → s = t

theoremₛ js_order_zero_singleton_coordinate_data_exists_l
    {ω μ L X F : M.Domain} (hω : M.IsOmega ω) (hμL : M.mem μ L)
    (family : Em_source_d ω μ L X F) :
    Nonempty (Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F) := by
  obtain_dep ⟨one, ⟨zero, hz, hs⟩, h1ω⟩ := hω.exists_ordinalOne_mem
  have hzero : M.mem zero one := hs.predecessor_mem
  have singleton i (hi : M.mem i one) : i = zero :=
    ((hs i).mp hi).elim (fun he => (hz i he).elim)
      (Z.1.eq_of_same_members i zero)
  obtainₛ a, ha, haRead := ⟪one ↦ μ⟫ using (kp_pair_l (ZF.modelsKP Z)) via hμL
  have support : Fn0_d one L a := fn0_of_function_l (ZF.modelsKP Z) ha
  have support_inj : ∀ i j x,
      Rd_entry_d i x a → Rd_entry_d j x a → i = j := by
    intro i j x hi hj
    exact (singleton i (ha.input_mem_of_pairMember hi)).trans
      (singleton j (ha.input_mem_of_pairMember hj)).symm
  have index : Ei_d ω L a := ⟨one, h1ω, support, support_inj⟩
  obtain_dep ⟨V, measure⟩ := family.total one a h1ω support
  obtain_dep ⟨n, D, _, orig, space, _⟩ := family.measure a V measure
  have hdomain := orig.domain_eq_l Z.1 support
  subst n
  let coordSchema : BinarySchema 1 := {
    code := closedₛ[by simp -implicitDefEqProofs [rd_entry0_m]]
      (rd_entry0_m (.bound 2) .newest (.bound 1)) }
  let coordEnv : Env M 1 := ⟨fun _ => zero, fun _ => zero⟩
  have coordRead s x : coordSchema.denote coordEnv s x ↔ Rd_entry_d zero x s := by
    exact (BinarySchema.read_open (rd_entry0_m (.bound 2) .newest (.bound 1))
      _ coordEnv s x).trans (rd_entry0_sat_l Z.1 ((coordEnv.push s).push x)
        (.bound 2) .newest (.bound 1))
  obtain_dep ⟨π, hπ, πspec⟩ :=
    ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) coordSchema coordEnv
      (source := D) (target := μ)
      (fun s hs => by
        obtain_dep ⟨x, _, edge⟩ := ((space s).mp hs).2.1 zero hzero
        exact ⟨x, (coordRead s x).mpr edge⟩)
      (fun s hs x y hx hy =>
        (fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)).1.2 zero x y
          ((coordRead s x).mp hx) ((coordRead s y).mp hy))
      (fun s x hs hx => (((space s).mp hs).bound_l ((coordRead s x).mp hx)).2)
  have support_zero : Rd_entry_d zero μ a :=
    (haRead zero μ).mpr ⟨hzero, rfl⟩
  have projection_read : ∀ s x,
      Rd_entry_d s x π ↔ M.mem s D ∧ Rd_entry_d zero x s :=
    fun s x => (πspec s x).trans (and_congr_right fun _ => coordRead s x)
  have projection_injective : ∀ s t x,
      Rd_entry_d s x π → Rd_entry_d t x π → s = t := by
    intro s t x hsx htx
    have hsD := ((projection_read s x).mp hsx).1
    have htD := ((projection_read t x).mp htx).1
    apply ((space s).mp hsD).ext_l Z.1 ((space t).mp htD)
    intro i hi
    have hi0 : i = zero := singleton i hi
    subst i
    exact ⟨x, ((projection_read s x).mp hsx).2,
      ((projection_read t x).mp htx).2⟩
  refine ⟨⟨one, zero, hzero, h1ω, singleton, a, D, V, π, index, support,
    support_zero, space, measure, hπ, projection_read, projection_injective⟩⟩

include Z in
theoremₛ js_order_zero_singleton_preimage_exists_l
    {D π A : M.Domain} :
    ∃ B, ∀ s, M.mem s B ↔ M.mem s D ∧
      ∃ x, Rd_entry_d s x π ∧ M.mem x A := by
  obtainₛ B, hB := ⟪s ∈ D | ∃ x, rd_entry0_sat_l(s, x, π) ∧ x ∈ A⟫ via Z
  refine ⟨B, ?_⟩
  intro s
  simpa only [rd_entry0_sat_l Z.1] using hB s

include Z in
theoremₛ js_order_zero_singleton_image_exists_l
    {μ π B : M.Domain} :
    ∃ A, ∀ x, M.mem x A ↔ M.mem x μ ∧
      ∃ s, M.mem s B ∧ Rd_entry_d s x π := by
  obtainₛ A, hA := ⟪x ∈ μ | ∃ s ∈ B, rd_entry0_sat_l(s, x, π)⟫ via Z
  refine ⟨A, ?_⟩
  intro x
  simpa only [rd_entry0_sat_l Z.1] using hA x

theoremₛ js_order_zero_singleton_precompose_function_l
    {μ X D : M.Domain} {π g : M.Domain}
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ) (hg : Fn0_d μ X g) :
    ∃ h, Fn0_d D X h ∧
      ∀ s x, Rd_entry_d s x h ↔
        ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g := by
  have hπFn : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) hπ
  obtain_dep ⟨h, hh, assign⟩ :=
    smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fn0_function_l (ZF.modelsKP Z) hg) hπ
  have hfn : Fn0_d D X h := fn0_of_function_l (ZF.modelsKP Z) hh
  refine ⟨h, hfn, ?_⟩
  intro s x
  constructor
  · intro hsx
    have hsD := (hfn.bound_l hsx).1
    obtain_dep ⟨y, hy, hsy⟩ := hπFn.2.1 s hsD
    obtain_dep ⟨z, hz, hyz⟩ := hg.2.1 y hy
    have hsz : Rd_entry_d s z h := assign s hsD y z hsy hyz
    have hzx : z = x := (fn0_function_l (ZF.modelsKP Z) hfn).1.2 s z x hsz hsx
    exact ⟨y, hsy, hzx ▸ hyz⟩
  · rintro ⟨y, hsy, hyx⟩
    exact assign s (hπFn.bound_l hsy).1 y x hsy hyx

theoremₛ js_order_zero_singleton_precompose_unique_l
    {μ X D : M.Domain} {π g h h' : M.Domain}
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ) (hg : Fn0_d μ X g)
    (hh : Fn0_d D X h) (hh' : Fn0_d D X h')
    (hcomp : ∀ s x, Rd_entry_d s x h ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g)
    (hcomp' : ∀ s x, Rd_entry_d s x h' ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g) : h = h' := by
  have hπFn : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) hπ
  apply hh.ext_l Z.1 hh'
  intro s hs
  obtain_dep ⟨y, hy, hsy⟩ := hπFn.2.1 s hs
  obtain_dep ⟨x, hx, hyx⟩ := hg.2.1 y hy
  exact ⟨x, (hcomp s x).mpr ⟨y, hsy, hyx⟩,
    (hcomp' s x).mpr ⟨y, hsy, hyx⟩⟩

theoremₛ js_order_zero_singleton_eq_transport_l
    {μ X D π U V : M.Domain} {g g' h h' : M.Domain}
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ)
    (push : Js_order_zero_singleton_pushforward_d μ D π U V)
    (uBounds : ∀ A, M.mem A U → M.MemberSubset A μ)
    (vBounds : ∀ B, M.mem B V → ∀ s, M.mem s B → M.mem s D)
    (projection_injective : ∀ s t x,
      Rd_entry_d s x π → Rd_entry_d t x π → s = t)
    (hcomp : ∀ s x, Rd_entry_d s x h ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g)
    (hcomp' : ∀ s x, Rd_entry_d s x h' ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g') :
    Rp_eq_d X U g g' ↔ Rp_eq_d X V h h' := by
  have hπFn : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) hπ
  constructor
  · rintro ⟨A, hAU, agree⟩
    obtain_dep ⟨B, readB⟩ :=
      js_order_zero_singleton_preimage_exists_l Z (D := D) (π := π) (A := A)
    have hBV : M.mem B V := (push.read A B (uBounds A hAU) readB).mp hAU
    refine ⟨B, hBV, ?_⟩
    intro s hsB
    obtain_dep ⟨hsD, x, hsx, hxA⟩ := (readB s).mp hsB
    obtain_dep ⟨u, hu, hxu, hxv⟩ := agree x hxA
    exact ⟨u, hu, (hcomp s u).mpr ⟨x, hsx, hxu⟩,
      (hcomp' s u).mpr ⟨x, hsx, hxv⟩⟩
  · rintro ⟨B, hBV, agree⟩
    obtain_dep ⟨A, readA⟩ :=
      js_order_zero_singleton_image_exists_l Z (μ := μ) (π := π) (B := B)
    have hBA : ∀ s, M.mem s B ↔ M.mem s D ∧
        ∃ x, Rd_entry_d s x π ∧ M.mem x A := by
      intro s
      constructor
      · intro hsB
        have hsD := vBounds B hBV s hsB
        obtain_dep ⟨x, hx, hsx⟩ := hπFn.2.1 s hsD
        exact ⟨hsD, x, hsx, (readA x).mpr ⟨hx, s, hsB, hsx⟩⟩
      · rintro ⟨hsD, x, hsx, hxA⟩
        obtain_dep ⟨hxμ, t, htB, htx⟩ := (readA x).mp hxA
        have hst : s = t := projection_injective s t x hsx htx
        exact hst.symm ▸ htB
    have hAU : M.mem A U := (push.read A B (fun x hx => ((readA x).mp hx).1) hBA).mpr hBV
    refine ⟨A, hAU, ?_⟩
    intro x hxA
    obtain_dep ⟨hxμ, s, hsB, hsx⟩ := (readA x).mp hxA
    obtain_dep ⟨u, hu, hsu, hsv⟩ := agree s hsB
    obtain_dep ⟨y, hsy, hyu⟩ := (hcomp s u).mp hsu
    obtain_dep ⟨y', hsy', hyv⟩ := (hcomp' s u).mp hsv
    have hyx : y = x := (fn0_function_l (ZF.modelsKP Z) hπFn).1.2 s y x hsy hsx
    have hyx' : y' = x := (fn0_function_l (ZF.modelsKP Z) hπFn).1.2 s y' x hsy' hsx
    exact ⟨u, hu, hyx ▸ hyu, hyx' ▸ hyv⟩

theoremₛ js_order_zero_singleton_rel_transport_l
    {μ X D π U V R : M.Domain} {g g' h h' : M.Domain}
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ)
    (push : Js_order_zero_singleton_pushforward_d μ D π U V)
    (uBounds : ∀ A, M.mem A U → M.MemberSubset A μ)
    (vBounds : ∀ B, M.mem B V → ∀ s, M.mem s B → M.mem s D)
    (projection_injective : ∀ s t x,
      Rd_entry_d s x π → Rd_entry_d t x π → s = t)
    (hcomp : ∀ s x, Rd_entry_d s x h ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g)
    (hcomp' : ∀ s x, Rd_entry_d s x h' ↔
      ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g') :
    Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g g' ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X V R h h' := by
  have hπFn : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) hπ
  constructor
  · rintro ⟨A, hAU, rel⟩
    obtain_dep ⟨B, readB⟩ :=
      js_order_zero_singleton_preimage_exists_l Z (D := D) (π := π) (A := A)
    have hBV : M.mem B V := (push.read A B (uBounds A hAU) readB).mp hAU
    refine ⟨B, hBV, ?_⟩
    intro s hsB
    obtain_dep ⟨hsD, x, hsx, hxA⟩ := (readB s).mp hsB
    obtain_dep ⟨u, hu, v, hv, hxu, hxv, huv⟩ := rel x hxA
    exact ⟨u, hu, v, hv, (hcomp s u).mpr ⟨x, hsx, hxu⟩,
      (hcomp' s v).mpr ⟨x, hsx, hxv⟩, huv⟩
  · rintro ⟨B, hBV, rel⟩
    obtain_dep ⟨A, readA⟩ :=
      js_order_zero_singleton_image_exists_l Z (μ := μ) (π := π) (B := B)
    have hBA : ∀ s, M.mem s B ↔ M.mem s D ∧
        ∃ x, Rd_entry_d s x π ∧ M.mem x A := by
      intro s
      constructor
      · intro hsB
        have hsD := vBounds B hBV s hsB
        obtain_dep ⟨x, hx, hsx⟩ := hπFn.2.1 s hsD
        exact ⟨hsD, x, hsx, (readA x).mpr ⟨hx, s, hsB, hsx⟩⟩
      · rintro ⟨hsD, x, hsx, hxA⟩
        obtain_dep ⟨hxμ, t, htB, htx⟩ := (readA x).mp hxA
        have hst : s = t := projection_injective s t x hsx htx
        exact hst.symm ▸ htB
    have hAU : M.mem A U := (push.read A B (fun x hx => ((readA x).mp hx).1) hBA).mpr hBV
    refine ⟨A, hAU, ?_⟩
    intro x hxA
    obtain_dep ⟨hxμ, s, hsB, hsx⟩ := (readA x).mp hxA
    obtain_dep ⟨u, hu, v, hv, hsu, hsv, huv⟩ := rel s hsB
    obtain_dep ⟨y, hsy, hyu⟩ := (hcomp s u).mp hsu
    obtain_dep ⟨y', hsy', hyv⟩ := (hcomp' s v).mp hsv
    have hyx : y = x := (fn0_function_l (ZF.modelsKP Z) hπFn).1.2 s y x hsy hsx
    have hyx' : y' = x := (fn0_function_l (ZF.modelsKP Z) hπFn).1.2 s y' x hsy' hsx
    exact ⟨u, hu, v, hv, hyx ▸ hyu, hyx' ▸ hyv, huv⟩

theoremₛ js_order_zero_singleton_precomposition_reindex_l
    {μ X D π U V R : M.Domain}
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ)
    (push : Js_order_zero_singleton_pushforward_d μ D π U V)
    (uBounds : ∀ A, M.mem A U → M.MemberSubset A μ)
    (vBounds : ∀ B, M.mem B V → ∀ s, M.mem s B → M.mem s D)
    (projection_injective : ∀ s t x,
      Rd_entry_d s x π → Rd_entry_d t x π → s = t)
    (separate : Js_order_zero_singleton_source_separation_d X μ D π) :
    ∀ G H,
      (∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d μ X g) →
      (∀ h, M.mem h H ↔ M.mem h X ∧ Fn0_d D X h) →
      ∃ k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k G H ∧
        ∀ g g' h h', Rd_entry_d g h k → Rd_entry_d g' h' k →
          (Rp_eq_d X U g g' ↔ Rp_eq_d X V h h') ∧
          (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g g' ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X V R h h') := by
  intro G H readG readH
  have total g (hgG : M.mem g G) : ∃ h, M.mem h H ∧
      ∀ s x, Rd_entry_d s x h ↔
        ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g := by
    obtain_dep ⟨hgX, hg⟩ := (readG g).mp hgG
    obtain_dep ⟨h, hh, hcomp⟩ :=
      js_order_zero_singleton_precompose_function_l Z hπ hg
    have hhX := separate.precompose_mem g h hgX hg hh hcomp
    exact ⟨h, (readH h).mpr ⟨hhX, hh⟩, hcomp⟩
  have unique g (hgG : M.mem g G) h h' (hhH : M.mem h H) (hh'H : M.mem h' H)
      (hcomp : ∀ s x, Rd_entry_d s x h ↔
        ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g)
      (hcomp' : ∀ s x, Rd_entry_d s x h' ↔
        ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g) : h = h' := by
    obtain_dep ⟨_, hg⟩ := (readG g).mp hgG
    obtain_dep ⟨_, hh⟩ := (readH h).mp hhH
    obtain_dep ⟨_, hh'⟩ := (readH h').mp hh'H
    exact js_order_zero_singleton_precompose_unique_l Z hπ hg hh hh' hcomp hcomp'
  let graphSchema : BinarySchema 2 := {
    code := closedₛ[by simp -implicitDefEqProofs [rd_entry0_m, Definitional.Formula.FreeClosed]]
      (.conj (.mem .newest (.bound 2))
        (.forallE (.forallE (.iff (rd_entry0_m (.bound 1) .newest (.bound 2))
          (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
            (rd_entry0_m .newest (.bound 1) (.bound 4)))))))) }
  let graphEnv : Env M 2 := ⟨Fin.cases H (fun _ => π), fun _ => H⟩
  have graphRead g h : graphSchema.denote graphEnv g h ↔ M.mem h H ∧
      ∀ s x, Rd_entry_d s x h ↔ ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g := by
    simp only [graphSchema, graphEnv, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨k, hk, spec⟩ :=
    ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) graphSchema graphEnv
      (source := G) (target := H)
      (fun g hg => by
        obtain_dep ⟨h, hh, read⟩ := total g hg
        exact ⟨h, (graphRead g h).mpr ⟨hh, read⟩⟩)
      (fun g hg h h' ph ph' => by
        obtain ⟨hh, rh⟩ := (graphRead g h).mp ph
        obtain ⟨hh', rh'⟩ := (graphRead g h').mp ph'
        exact unique g hg h h' hh hh' rh rh')
      (fun g h _ ph => ((graphRead g h).mp ph).1)
  have kread g h := (spec g h).trans (and_congr_right fun _ => graphRead g h)
  refine ⟨k, hk, ?_⟩
  intro g g' h h' gh gh'
  have hcomp := ((kread g h).mp gh).2.2
  have hcomp' := ((kread g' h').mp gh').2.2
  exact ⟨js_order_zero_singleton_eq_transport_l Z hπ push uBounds vBounds
      projection_injective hcomp hcomp',
    js_order_zero_singleton_rel_transport_l Z hπ push uBounds vBounds
      projection_injective hcomp hcomp'⟩

/-- Transfer the selected order-zero measure to the actual iterable component.
The tagged order-zero row and the extender providing the singleton coordinate
are linked by the pushforward computation. -/
theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V)
    (separate : Js_order_zero_singleton_source_separation_d X μ data.D data.π) :
    ∃ b G p B S Y e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y e := by
  obtain_dep ⟨_, _, _, _, _, normal, _⟩ := selected
  obtain_dep ⟨ultra, seed, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power normal
  obtain_dep ⟨_, G, p, B, S, functions, component, wf⟩ :=
    js_iterable_component_wf_l Z owner source family coherent actual
      data.index data.support data.space data.measure
  obtain_dep ⟨H, b₁, p₁, B₁, S₁, sourceFunctions, quotient⟩ :=
    rp_family_model_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base seed.member seed.function R
  have supportMeasure := family.at_l Z.1 data.measure data.support data.space
  obtain_dep ⟨k, hk, atoms⟩ :=
    js_order_zero_singleton_precomposition_reindex_l Z data.projection push
      ultra.base.bounds supportMeasure.base.bounds data.projection_injective
      separate H G sourceFunctions functions
  obtain_dep ⟨j, hj, lift⟩ := rp_lift_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base supportMeasure.base
    quotient.map component.map hk (fun g g' h h' gh g'h' => (atoms g g' h h' gh g'h').1)
  have relation : ∀ x y x' y', Rd_entry_d x y S₁ → Rd_entry_d x x' j →
      Rd_entry_d y y' j → Rd_entry_d x' y' S := by
    intro x y x' y' xy xx' yy'
    obtain_dep ⟨g, gx⟩ := (quotient.map.range x).mp (hj.1.input_mem_of_pairMember xx')
    obtain_dep ⟨g', g'y⟩ := (quotient.map.range y).mp (hj.1.input_mem_of_pairMember yy')
    obtain_dep ⟨h, hH, gh⟩ := hk.2.2 g (quotient.map.projection.input_mem_of_pairMember gx)
    obtain_dep ⟨h', h'H, g'h'⟩ := hk.2.2 g' (quotient.map.projection.input_mem_of_pairMember g'y)
    obtain_dep ⟨u, _, hu⟩ := component.map.projection.2.2 h hH
    obtain_dep ⟨v, _, hv⟩ := component.map.projection.2.2 h' h'H
    have ex := hj.1.1.2 x u x' (lift g h x u gh gx hu) xx'
    have ey := hj.1.1.2 y v y' (lift g' h' y v g'h' g'y hv) yy'
    subst u v
    exact (component.relation h h' x' y' hu hv).mpr
      ((atoms g g' h h' gh g'h').2.mp ((quotient.relation g g' x y gx g'y).mp xy))
  have stage : Js_order_zero_stage_d Z μ U X R b₁ H p₁ B₁ S₁ :=
    ⟨sourceFunctions, source.2, quotient, wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hj.1) relation⟩
  obtain_dep ⟨Y, e, iso⟩ := js_order_zero_stage_collapse_iso_l Z owner normal.1 stage ultra
  exact ⟨b₁, H, p₁, B₁, S₁, Y, e, stage, iso⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
