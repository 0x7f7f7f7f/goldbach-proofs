import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverCountableCopyBoundedSupportRestriction
import Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor.SupportFactor

/-! # 从真实源测度图构造短限制超幂

先在原有限列空间上限制测度图，再由同一原商系统装配短系统。短分量的
原像使用旧测度图的同一行，因此分量唯一性给出旧分量读回；初等因子和
支撑限制嵌入两条构造都保留实际代表的读取律。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原商上的实际短限制族、短系统及旧分量读回。

`family₀` 同时承担短图的总性和测度字段，`coherent₀` 是同一限制图的
协调律。最后的条件把每个短分量码认作原系统的分量码，而不是另假定一张
与旧商相容的短图。 -/
theoremₛ js_short_restriction_family_l
    {ω κ K L X R F B J O U A p T V q c C W : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) :
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
      Em_source_d ω κ B X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X G ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
      Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O₀ A₀ p₀ T₀ V₀ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g ∧
      (∀ a f E E', Ep_repr_d q₀ a f E →
        (Rd_entry_d E E' g ↔ Ep_repr_d q a f E')) ∧
      (∀ a U, Rd_entry_d a U G → Rd_entry_d a U F) ∧
      (∀ a, M.mem a J₀ →
        ∃ d d', Rd_entry_d a d U₀ ∧ Rd_entry_d a d' U ∧ d = d' ∧
          Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F a d) := by
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
      supports, restriction, family₀, small, limit₀, model₀, elem₀, factor, read⟩ :=
    ep_support_factor_l Z source family coherent below full limit model
  have coherent₀ : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X G := by
    intro m n r a b U V A hm hn hAX hr hb hba av bu hA
    exact coherent m n r a b U V A hm hn hAX hr (hb.mono_target_l below)
      (cp0_mono_l below hba) ((restriction.2 a V).mp av).2
      ((restriction.2 b U).mp bu).2 hA
  have oldComponent a (haJ₀ : M.mem a J₀) :
      ∃ d d', Rd_entry_d a d U₀ ∧ Rd_entry_d a d' U ∧ d = d' ∧
        Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F a d := by
    obtain_dep ⟨Q, codes⟩ := full.codes
    obtain_dep ⟨Q₀, codes₀⟩ := small.codes
    obtain_dep ⟨d, _, ad⟩ := codes₀.2.1 a haJ₀
    obtain_dep ⟨n, hn, ha, inj⟩ := (small.indices a).mp (codes₀.bound_l ad).1
    have haJ := (full.indices a).mpr ⟨n, hn, ha.mono_target_l below, inj⟩
    obtain_dep ⟨d', _, ad'⟩ := codes.2.1 a haJ
    obtain_dep ⟨m, D, P, pool, r, R', S, hm, hb, space, aP, reps, comp⟩ :=
      small.components a d ad
    have original : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F a d :=
      ⟨m, D, P, pool, r, R', S, hm, hb.mono_target_l below, space,
        ((restriction.2 a P).mp aP).2, reps, comp⟩
    have same := ep_component_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 family original
      (full.components a d' ad')
    exact ⟨d, d', ad, ad', same, original⟩
  have shortRead a U (au : Rd_entry_d a U G) : Rd_entry_d a U F :=
    ((restriction.2 a U).mp au).2
  exact_pack ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restriction, family₀, coherent₀, small, limit₀, model₀, elem₀,
    factor, read, shortRead, oldComponent⟩

/-- 将实际构造的短系统接回 `ep_support_restriction_embedding_l`。

消费者在这里显式获得限制图、短 system、短极限以及旧商上的集合单射；
没有把短图或短极限作为额外前提。 -/
theoremₛ js_short_restriction_embedding_l
    {ω κ K L X R F B J O U A p T V q c C W : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) :
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
      Em_source_d ω κ B X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X G ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ C ∧
      (∀ E H E' H', Rd_entry_d E E' g → Rd_entry_d H H' g →
        (Rd_entry_d E H W₀ ↔ Rd_entry_d E' H' W)) ∧
      ∀ a f E E', Ep_repr_d q₀ a f E →
        (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, _,
      supports, restriction, family₀, coherent₀, small, limit₀, model₀, _, _, _, _, _, _⟩ :=
    js_short_restriction_family_l Z source family coherent below full limit model
  obtain_dep ⟨g, hg, rel, read⟩ :=
    ep_support_restriction_embedding_l Z source.omega below family family₀ restriction
      full limit small limit₀
  exact_pack ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restriction, family₀, coherent₀, small, limit₀, model₀, hg, rel, read⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对实际旧代表构造短支撑、短测度图代表及旧商读回。

长度界只用于证明实际坐标都落入 `B`；短图、短系统和短极限均由前面的
限制构造给出。结论中的 `E_short` 是短商中的真实代表。 -/
theoremₛ js_short_restriction_bounded_representative_l
    {ω κ K L B X R F J O U A p T V q c C W a f η : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (hω : M.IsOmega ω) (hL : M.IsOrdinal L) (hB : M.IsOrdinal B)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (repr : Ep_repr_d q a f η)
    (nonempty : ∃ i v, Rd_entry_d i v a)
    (supportBound : ∀ n ξ, M.mem n ω → Fn0_d n L a →
      Js_finite_support_maximum_d L a n ξ → M.mem ξ B) :
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g n ξ E_short,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
      Em_source_d ω κ B X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X G ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ C ∧
      (∀ E H E' H', Rd_entry_d E E' g → Rd_entry_d H H' g →
        (Rd_entry_d E H W₀ ↔ Rd_entry_d E' H' W)) ∧
      (∀ a₀ f₀ E₀ E₁, Ep_repr_d q₀ a₀ f₀ E₀ →
        (Rd_entry_d E₀ E₁ g ↔ Ep_repr_d q a₀ f₀ E₁)) ∧
      M.mem a J₀ ∧ M.mem n ω ∧ Fn0_d n B a ∧
      Js_finite_support_maximum_d L a n ξ ∧
      Js_finite_support_maximum_d B a n ξ ∧
      Ep_repr_d q₀ a f E_short ∧ Rd_entry_d E_short η g := by
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
      supports, restriction, family₀, coherent₀, small, limit₀, model₀, hg, rel, read⟩ :=
    js_short_restriction_embedding_l Z source family coherent below full limit model
  obtain_dep ⟨hfX, n, hn, hnaL, D, hD, hff⟩ := repr.source_l Z family full limit
  obtain_dep ⟨ξ, maximum⟩ := js_support_maximum_l Z hω hn hL hnaL nonempty
  have hξB := supportBound n ξ hn hnaL maximum
  have coordinatesB i v (hiv : Rd_entry_d i v a) : M.mem v B := by
    rcases maximum.2.2.2 i v (hnaL.bound_l hiv).1 hiv with same | before
    · subst v
      exact hξB
    · exact hB.transitive ξ hξB v before
  have fnL := fn0_function_l (ZF.modelsKP Z) hnaL
  have fnB : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) a n B :=
    ⟨fnL.1, fnL.2.1, fun i hi => by
      obtain_dep ⟨v, _, hv⟩ := hnaL.2.1 i hi
      exact ⟨v, coordinatesB i v hv, hv⟩⟩
  have hnaB := fn0_of_function_l (ZF.modelsKP Z) fnB
  have maximumB : Js_finite_support_maximum_d B a n ξ :=
    ⟨maximum.1, hξB, maximum.2.2.1, maximum.2.2.2⟩
  have index := (full.indices a).mp (repr.index_l Z full limit)
  obtain_dep ⟨m, _, hma, inj⟩ := index
  have hmn := hma.domain_eq_l Z.1 hnaL
  subst m
  have haJ₀ := (small.indices a).mpr ⟨n, hn, hnaB, inj⟩
  obtain_dep ⟨E_short, _, reprShort⟩ :=
    ep_repr_exists_l Z family₀ small limit₀ haJ₀ hnaB hD hfX hff
  have edge := (read a f E_short η reprShort).mpr repr
  exact_pack ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g, n, ξ,
    E_short, supports, restriction, family₀, coherent₀, small, limit₀, model₀,
    hg, rel, read, haJ₀, hn, hnaB, maximum, maximumB, reprShort, edge⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
