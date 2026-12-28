import Conjectures.YesMetaSetTheory.JensenSteelFiniteSupportMaximumGeneratorBound.CoverCountableCopyFiniteSupportBound
import Conjectures.YesMetaSetTheory.JensenSteelFiniteSupportMaximumGeneratorBound.CoverCountableCopyActualExchange
import Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor.SupportRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

theoremₛ ep_support_restriction_embedding_l
    (hZF : M.Models ZF)
    {ω κ L B X R F G H
      J O Z A p T S q C W
      J' O' Z' A' p' T' S' q' C' W' : M.Domain}
    (hω : M.IsOmega ω) (below : M.MemberSubset B L)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ B X G)
    (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) G F H)
    (h : Ep_system_d (kp_pair_l (ZF.modelsKP hZF)) ω κ L X R F J O Z A p T S)
    (limit : Di_limit_d A p T S q C W)
    (h' : Ep_system_d (kp_pair_l (ZF.modelsKP hZF)) ω κ B X R G J' O' Z' A' p' T' S')
    (limit' : Di_limit_d A' p' T' S' q' C' W') :
    ∃ g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) g C' C ∧
      (∀ E H E' H', Rd_entry_d E E' g → Rd_entry_d H H' g →
        (Rd_entry_d E H W' ↔ Rd_entry_d E' H' W)) ∧
      ∀ a f E E', Ep_repr_d q' a f E →
        (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have atoms a f g E H E' H' U V
      (haU : Rd_entry_d a U F) (haV : Rd_entry_d a V G)
      (fe : Ep_repr_d q a f E) (gh : Ep_repr_d q a g H)
      (fe' : Ep_repr_d q' a f E') (gh' : Ep_repr_d q' a g H') :
      (E = H ↔ E' = H') ∧ (Rd_entry_d E H W ↔ Rd_entry_d E' H' W') := by
    have old : Rd_entry_d a V F := ((restrict.2 a V).mp haV).2
    have same : U = V := family.function a U V haU old
    subst V
    have left := ep_repr_atoms_l hZF family h limit haU fe gh
    have right := ep_repr_atoms_l hZF family' h' limit' haV fe' gh'
    exact ⟨left.1.trans right.1.symm, left.2.trans right.2.symm⟩
  have lift u a B f (hu : M.mem u A') (pair : KPair_d M u a B)
      (hf : M.mem f B) :
      ∃ E, M.mem E C ∧ Ep_repr_d q a f E := by
    obtain_dep ⟨H, _, huH⟩ := limit'.projection.2.1 u hu
    have old : Ep_repr_d q' a f H := ⟨u, B, pair, hf, huH⟩
    obtain_dep ⟨hfX, n, hn, hna, D, hD, hff⟩ := old.source_l hZF family' h' limit'
    have index := (h'.indices a).mp (old.index_l hZF h' limit')
    obtain_dep ⟨m, _, hma, inj⟩ := index
    have hmn := hma.domain_eq_l hZF.1 hna
    subst m
    exact ep_repr_exists_l hZF family h limit
      ((h.indices a).mpr ⟨n, hn, hna.mono_target_l below, inj⟩)
      (hna.mono_target_l below) hD hfX hff
  obtainₛ t, ht, ts :=
    ⟪u ∈ A' ↦ E ∈ C | ∃ a B f, KPair_d(u, a, B) ∧ f ∈ B ∧ Ep_repr_d(q, a, f, E)⟫ using I
  case total =>
    intro u hu
    obtain_dep ⟨a, B, pair, hat⟩ := (h'.nodes u).mp hu
    have models := h'.components
    obtain_dep ⟨_, _, _, _, component, model, hB⟩ :=
      ep_at_model_l hZF models (h'.toEp_graph_d.at_l hu pair)
    obtain_dep ⟨_, _, _, ⟨f, hf⟩, _⟩ :=
      ep_representatives_l I hZF.1 family' component model hB
    obtain_dep ⟨E, hE, he⟩ := lift u a B f hu pair hf
    exact ⟨E, ⟨a, B, f, pair, hf, he⟩⟩
  case unique =>
    intro u hu E H he hh
    obtain_dep ⟨a, B, f, pair, hf, fe⟩ := he
    obtain_dep ⟨a', B', g, pair', hg, gh⟩ := hh
    obtain_dep ⟨ea, eb⟩ := kpair_injective_l M pair' pair
    subst a' B'
    obtain_dep ⟨E₀, _, hu₀⟩ := limit'.projection.2.1 u hu
    have fv : Ep_repr_d q' a f E₀ := ⟨u, B, pair, hf, hu₀⟩
    have gv : Ep_repr_d q' a g E₀ := ⟨u, B, pair', hg, hu₀⟩
    obtain_dep ⟨_, n, hn, hna, _⟩ := fv.source_l hZF family' h' limit'
    obtain_dep ⟨U, haU⟩ := family.total n a hn (hna.mono_target_l below)
    obtain_dep ⟨V, haV⟩ := family'.total n a hn hna
    exact (atoms a f g E H E₀ E₀ U V haU haV fe gh fv gv).1.mpr rfl
  case bound =>
    intro u E _ he
    obtain_dep ⟨a, B, f, pair, hf, value⟩ := he
    obtain_dep ⟨v, D, vp, fD, vE⟩ := value
    exact (limit.projection.bound_l vE).2
  have spec u E := ts u E
  have any u a B f E (pair : KPair_d M u a B) (hf : M.mem f B)
      (huE : Rd_entry_d u E t) : Ep_repr_d q a f E := by
    obtain_dep ⟨H, _, fh⟩ := lift u a B f (ht.input_mem_of_pairMember huE) pair hf
    have hH := (ts u H).mpr ⟨ht.input_mem_of_pairMember huE, ⟨a, B, f, pair, hf, fh⟩⟩
    exact ht.1.2 u H E hH huE ▸ fh
  have comm u v E H (edge : Rd_entry_d u v T') (huE : Rd_entry_d u E t)
      (hvH : Rd_entry_d v H t) : E = H := by
    obtain_dep ⟨_, a, B, f, pair, hf, fe⟩ := (spec u E).mp huE
    obtain_dep ⟨b, D, pair', _⟩ := (h'.nodes v).mp (ht.input_mem_of_pairMember hvH)
    obtain_dep ⟨m, n, r, g, hm, hn, hr, hb, hra, hg, pull⟩ :=
      h'.representatives u v a b B D pair pair' edge f hf
    obtain_dep ⟨E₁, _, fh⟩ := lift v b D g (ht.input_mem_of_pairMember hvH) pair' hg
    have same := ep_repr_pull_l hZF h limit hm hn hr (hb.mono_target_l below)
      (cp0_mono_l below hra) pull fe fh
    have hH := (ts v E₁).mpr ⟨ht.input_mem_of_pairMember hvH, ⟨b, D, g, pair', hg, fh⟩⟩
    exact same.trans (ht.1.2 v E₁ H hH hvH)
  have fiber u v a E H (hua : Rd_entry_d u a p') (hva : Rd_entry_d v a p')
      (huE : Rd_entry_d u E t) (hvH : Rd_entry_d v H t) :
      (u = v ↔ E = H) ∧ (Rd_entry_d u v S' ↔ Rd_entry_d E H W) := by
    obtain_dep ⟨B, pair, _⟩ := h'.toEp_graph_d.label_l hua
    obtain_dep ⟨D, pair', _⟩ := h'.toEp_graph_d.label_l hva
    obtain_dep ⟨_, a₀, B₀, f, pair₀, hf, fe⟩ := (spec u E).mp huE
    obtain_dep ⟨ea, eb⟩ := kpair_injective_l M pair₀ pair
    subst a₀ B₀
    obtain_dep ⟨_, a₁, D₀, g, pair₁, hg, gh⟩ := (spec v H).mp hvH
    obtain_dep ⟨ea, ed⟩ := kpair_injective_l M pair₁ pair'
    subst a₁ D₀
    obtain_dep ⟨E₀, _, hu₀⟩ := limit'.projection.2.1 u (ht.input_mem_of_pairMember huE)
    obtain_dep ⟨H₀, _, hv₀⟩ := limit'.projection.2.1 v (ht.input_mem_of_pairMember hvH)
    have fv : Ep_repr_d q' a f E₀ := ⟨u, B, pair, hf, hu₀⟩
    have gv : Ep_repr_d q' a g H₀ := ⟨v, D, pair', hg, hv₀⟩
    obtain_dep ⟨_, n, hn, hna, _⟩ := fv.source_l hZF family' h' limit'
    obtain_dep ⟨U, haU⟩ := family.total n a hn (hna.mono_target_l below)
    obtain_dep ⟨V, haV⟩ := family'.total n a hn hna
    have compare := atoms a f g E H E₀ H₀ U V haU haV fe gh fv gv
    exact ⟨((limit'.kernel u v E₀ H₀ hu₀ hv₀).trans (h'.diagram.eq_at_l hua hva)).symm.trans compare.1.symm,
      ((limit'.relation u v E₀ H₀ hu₀ hv₀).trans (h'.diagram.rel_at_l hua hva
        (h'.diagram.identity u (ht.input_mem_of_pairMember huE))
        (h'.diagram.identity v (ht.input_mem_of_pairMember hvH)))).symm.trans compare.2.symm⟩
  obtain_dep ⟨g, hg, gs, rel, _⟩ := di_factor_embedding_l hZF h'.diagram limit'
    (fn0_of_function_l (ZF.modelsKP hZF) ht) comm fiber
  refine ⟨g, hg, rel, fun a f E E' old => ?_⟩
  obtain_dep ⟨u, B, pair, hf, huE⟩ := old
  constructor
  · intro hEE
    obtain_dep ⟨H, _, huH⟩ := ht.2.2 u (limit'.projection.bound_l huE).1
    exact hg.1.1.2 E H E' (gs u E H huE huH) hEE ▸ any u a B f H pair hf huH
  · intro value
    exact gs u E E' huE ((spec u E').mpr
      ⟨(limit'.projection.bound_l huE).1, a, B, f, pair, hf, value⟩)

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

theoremₛ js_bounded_support_restriction_representative_l
    (Z : M.Models ZF)
    {ω κ L B X R F G H
      J O Z₀ A p T S q C W
      J' O' Z' A' p' T' S' q' C' W' a f η : M.Domain}
    (hω : M.IsOmega ω) (hL : M.IsOrdinal L) (hB : M.IsOrdinal B)
    (below : M.MemberSubset B L)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ B X G)
    (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H)
    (h : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Z₀ A p T S)
    (limit : Di_limit_d A p T S q C W)
    (h' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J' O' Z' A' p' T' S')
    (limit' : Di_limit_d A' p' T' S' q' C' W')
    (repr : Ep_repr_d q a f η)
    (nonempty : ∃ i v, Rd_entry_d i v a)
    (supportBound : ∀ n ξ, M.mem n ω → Fn0_d n L a →
      Js_finite_support_maximum_d L a n ξ → M.mem ξ B) :
    ∃ g n ξ E_short,
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C' C ∧
      (∀ a₀ f₀ E₀ E₁, Ep_repr_d q' a₀ f₀ E₀ →
        (Rd_entry_d E₀ E₁ g ↔ Ep_repr_d q a₀ f₀ E₁)) ∧
      M.mem a J' ∧ M.mem n ω ∧ Fn0_d n B a ∧
      Js_finite_support_maximum_d L a n ξ ∧
      Js_finite_support_maximum_d B a n ξ ∧
      Ep_repr_d q' a f E_short ∧ Rd_entry_d E_short η g := by
  obtain_dep ⟨g, hg, _, read⟩ :=
    ep_support_restriction_embedding_l Z hω below family family' restrict h limit h' limit'
  obtain_dep ⟨hfX, n, hn, hnaL, D, hD, hff⟩ := repr.source_l Z family h limit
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
  have index := (h.indices a).mp (repr.index_l Z h limit)
  obtain_dep ⟨m, _, hma, inj⟩ := index
  have hmn := hma.domain_eq_l Z.1 hnaL
  subst m
  have haJ' := (h'.indices a).mpr ⟨n, hn, hnaB, inj⟩
  obtain_dep ⟨E_short, _, reprShort⟩ :=
    ep_repr_exists_l Z family' h' limit' haJ' hnaB hD hfX hff
  have edge := (read a f E_short η reprShort).mpr repr
  exact ⟨g, n, ξ, E_short, hg, read, haJ', hn, hnaB, maximum, maximumB, reprShort, edge⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
