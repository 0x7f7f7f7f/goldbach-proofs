import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

/-! # 弱源模型内的最短共尾图

在传递源内构造恒等图，在背景集合模型中分离候选定义域。
源内的有界图复合再排除比最短定义域小的等势序数。
-/

universe u
variable {M : Structure.{u}}

private theoremₛ js_source_identity_cofinal_map_l
    (Z : M.Models ZF) {ω c X R η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hη : M.mem η X) (lim : M.IsLimitOrdinal η) :
    ∃ s, M.mem s X ∧ Js_cofinal_map_d s η η := by
  obtain ⟨s, hs, hf, hid⟩ := sc_identity_l Z hω hX hm theory hη
  refine ⟨s, hs, hf, ?_⟩
  intro b hb
  obtain ⟨y, hy, hby⟩ := lim.2.2 b hb
  exact ⟨y, hy, y, hy, (hid y y).mpr ⟨hy, rfl⟩, hby⟩

private theoremₛ js_source_shortest_internal_cofinal_graph_l
    (Z : M.Models ZF) {ω c X R η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hη : M.mem η X) (lim : M.IsLimitOrdinal η) :
    ∃ κ s, M.IsOrdinal κ ∧ M.mem κ X ∧ M.mem s X ∧
      Js_cofinal_map_d s κ η ∧
      ∀ d t, M.mem d κ → M.mem t X → ¬ Js_cofinal_map_d t d η := by
  obtain ⟨s, hs, identityCofinal⟩ :=
    js_source_identity_cofinal_map_l Z hω hX hm theory hη lim
  obtainₛ b, hb := ⟪succₛ(η)⟫ via Z
  have hbOrd : M.IsOrdinal b := KP.successor_isOrdinal (ZF.modelsKP Z) lim.1 hb
  obtainₛ D, good := ⟪d ∈ b | d ∈ X ∧ ∃ s ∈ X, Js_cofinal_map_d(s, d, η)⟫
  have ηD : M.mem η D :=
    (good η).mpr ⟨hb.predecessor_mem, hη, s, hs, identityCofinal⟩
  obtain ⟨κ, hκD, least⟩ := hbOrd.least_eq_l Z.1
    (fun d hd => ((good d).mp hd).1) ⟨η, ηD⟩
  have hκ := (good κ).mp hκD
  obtain ⟨t, ht, ct⟩ := hκ.2.2
  have hκOrd := hbOrd.mem hκ.1
  refine ⟨κ, t, hκOrd, hκ.2.1, ht, ct, ?_⟩
  intro d u hdκ hu cu
  have hdD : M.mem d D :=
    (good d).mpr ⟨hbOrd.transitive κ hκ.1 d hdκ, hX κ hκ.2.1 d hdκ, u, hu, cu⟩
  rcases least d hdD with heq | hκd
  · subst d
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ hdκ).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) d
      ((hbOrd.mem ((good d).mp hdD).1).transitive κ hκd d hdκ)).elim

theoremₛ js_source_internal_cofinality_l
    (Z : M.Models ZF) {ω c X R η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hη : M.mem η X) (lim : M.IsLimitOrdinal η) :
    ∃ κ, Js_internal_cofinality_d X κ η := by
  obtain ⟨κ, s, hκOrd, hκX, hs, cs, least⟩ :=
    js_source_shortest_internal_cofinal_graph_l Z hω hX hm theory hη lim
  exact ⟨κ, hκOrd, hκX, lim, ⟨s, hs, cs⟩, least⟩

private theoremₛ js_source_compose_l
    (Z : M.Models ZF) {ω c X R A B C f g : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hA : M.mem A X) (hB : M.mem B X) (hC : M.mem C X)
    (hf : M.mem f X) (hg : M.mem g X)
    (hff : Fn0_d A B f) (hgg : Fn0_d B C g) :
    ∃ h, M.mem h X ∧ Fn0_d A C h ∧
      ∀ a b, Rd_entry_d a b h ↔
        ∃ y, Rd_entry_d a y f ∧ Rd_entry_d y b g := by
  let φ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases g (fun _ => B)), fun _ => f⟩
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  have read a b : φ.denote ρ a b ↔
      ∃ y, M.mem y B ∧ Rd_entry_d a y f ∧ Rd_entry_d y b g := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨Q, hQ, hrel, spec⟩ :=
    sc_relation_source_l Z hω hX hm theory φ hd ρ
      (Fin.cases hf (Fin.cases hg (fun _ => hB))) hA hC
  have graph a b : Rd_entry_d a b Q ↔
      ∃ y, Rd_entry_d a y f ∧ Rd_entry_d y b g := by
    rw [spec a b, read a b]
    constructor
    · rintro ⟨_, _, y, _, hay, hyb⟩
      exact ⟨y, hay, hyb⟩
    · rintro ⟨y, hay, hyb⟩
      exact ⟨(hff.bound_l hay).1, (hgg.bound_l hyb).2,
        y, (hff.bound_l hay).2, hay, hyb⟩
  have func : ∀ a b c, Rd_entry_d a b Q → Rd_entry_d a c Q → b = c := by
    intro a b c hab hac
    obtain ⟨y, hay, hyb⟩ := (graph a b).mp hab
    obtain ⟨z, haz, hzc⟩ := (graph a c).mp hac
    have yz := (fn0_function_l (ZF.modelsKP Z) hff).1.2 a y z hay haz
    subst z
    exact (fn0_function_l (ZF.modelsKP Z) hgg).1.2 y b c hyb hzc
  have total : ∀ a, M.mem a A → ∃ b, M.mem b C ∧ Rd_entry_d a b Q := by
    intro a ha
    obtain ⟨y, hy, hay⟩ := hff.2.1 a ha
    obtain ⟨b, hb, hyb⟩ := hgg.2.1 y hy
    exact ⟨b, hb, (graph a b).mpr ⟨y, hay, hyb⟩⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) A Q := by
    intro a
    refine ⟨fun ha => (total a ha).imp fun _ => And.right, ?_⟩
    · rintro ⟨b, hab⟩
      obtain ⟨y, hay, _⟩ := (graph a b).mp hab
      exact (hff.bound_l hay).1
  have hfn : Fn0_d A C Q :=
    fn0_of_function_l (ZF.modelsKP Z) ⟨⟨hrel, func⟩, domain, total⟩
  exact ⟨Q, hQ, hfn, graph⟩

theoremₛ js_source_shortest_internal_cofinality_cardinal_l
    (Z : M.Models ZF) {ω c X R η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ p, M.mem p X ∧ Pair_d M p a b)
    (hη : M.mem η X) (lim : M.IsLimitOrdinal η) :
    ∃ (κ : M.Domain) (hκ : M.mem κ X), Js_internal_cofinality_d X κ η ∧
      (rt_model_l X nx).IsCardinal (rt_pair_l hX nx Z.1 pair) ⟨κ, hκ⟩ := by
  obtain ⟨κ, cf⟩ := js_source_internal_cofinality_l Z hω hX hm theory hη lim
  refine ⟨κ, cf.member, cf, ?_⟩
  have hκX : M.mem κ X := cf.member
  refine ⟨rt_ordinal_l hX nx ⟨κ, hκX⟩ cf.ordinal, ?_⟩
  rintro α hα ⟨f, hf⟩
  have hfBG : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z))
      f.val α.val κ :=
    (rt_bijection_l hX nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) pair f α
      ⟨κ, hκX⟩).mp hf
  have hff : Fn0_d α.val κ f.val :=
    fn0_of_function_l (ZF.modelsKP Z) hfBG.1.1
  have hαX : M.mem α.val X := hX κ hκX α.val hα
  obtain ⟨s, hs, cs⟩ := cf.cofinal
  obtain ⟨h, hhX, hhfn, hhgraph⟩ :=
    js_source_compose_l Z hω hX hm theory hαX hκX hη f.property hs hff cs.1
  have hc : Js_cofinal_map_d h α.val η := by
    refine ⟨hhfn, ?_⟩
    intro b hb
    obtain ⟨i, hiκ, y, hyη, siy, hby⟩ := cs.2 b hb
    obtain ⟨a, haα, fai⟩ := hfBG.2 i hiκ
    exact ⟨a, haα, y, hyη, (hhgraph a y).mpr ⟨i, fai, siy⟩, hby⟩
  exact cf.least α.val h hα hhX hc

/-- 若后继超幂在极限序数处不连续，临界点就是该序数在源内的共尾数。 -/
theoremₛ js_source_ultrapower_discontinuity_internal_cf_l
    (Z : M.Models ZF)
    {ω κ K L X R F c d Y S j κ' γ Γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (hγ : M.mem γ X) (lim : M.IsLimitOrdinal γ)
    (image : Rd_entry_d γ Γ j)
    (discontinuous : ¬ ∀ x, M.mem x Γ → ∃ b y, M.mem b γ ∧
      Rd_entry_d b y j ∧ M.mem x y) : Js_internal_cofinality_d X κ γ := by
  obtain ⟨μ, cf⟩ := js_source_internal_cofinality_l Z source.omega
    source.transitive mx source.theory hγ lim
  by_cases same : μ = κ
  · exact same ▸ cf
  · exact (discontinuous (js_ultrapower_continuous_internal_cf_ne_l Z
      source mx my family actual crit cf image same)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
