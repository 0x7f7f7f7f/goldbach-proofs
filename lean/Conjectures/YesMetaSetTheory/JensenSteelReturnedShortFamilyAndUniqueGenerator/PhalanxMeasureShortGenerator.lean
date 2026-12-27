import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator.PhalanxMeasureShortSeed

/-! # 同一短商中唯一的生成元

《Measures in Mice》定义 2.1。在 κ+1 的实际支撑上，每个低支撑的代表
等价于同一分量中的常值代表。κ 由自己的坐标生成，且不在嵌入的值域。
这里计算的是 κ+1 支撑中的生成元。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 指定支撑内，较小坐标的源内函数无法生成该序数。 -/
noncomputable def Js_measure_short_generator_d (ω L q e α : M.Domain) : Prop :=
  M.mem α L ∧ ¬ ∃ n a f, M.mem n ω ∧ Fn0_d n α a ∧ Ep_value_d q e a f α

/-- 低支撑的实际代表与同一分量中的常值代表在原始商里相等。 -/
theoremₛ js_measure_short_low_value_l
    {ω κ K X R L F J O A B p T V q C W Y i e j n a f x : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (principal : Ep_positive_d ω κ X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O A B p T V) (limit : Di_limit_d B p T V q C W)
    (he : Fn0_d C Y e) (hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y)
    (constants : Ep_constants_d X q i) (compose : It_comp_d i e j)
    (small : Fn0_d n κ a) (value : Ep_value_d q e a f x) : ∃ y, Rd_entry_d y x j := by
  obtain_dep ⟨H, old, hHx⟩ := value
  obtain_dep ⟨_, m, hm, support, D, space, fn⟩ := old.source_l Z family system limit
  have eq := small.domain_eq_l Z.1 support
  subst n
  have haD := (space a).mpr small
  obtain_dep ⟨y, hyX, fay⟩ := fn.2.1 a haD
  obtain_dep ⟨z, _, hyz⟩ := hj.2.2 y hyX
  obtain_dep ⟨g, _, _, constant, H', repr, hH'z⟩ := ep_value_constant_l Z source family system limit
    constants compose hm (old.index_l Z system limit) support space hyX hyz
  obtain_dep ⟨Ua, haUa⟩ := family.total m a hm support
  have haX := source.transitive D (source.space_mem_l Z hm space) a haD
  obtain_dep ⟨Q, hQX, pair⟩ := (source.algebra_l (ZF.modelsKP Z)).pair a a haX haX
  have singleton s : M.mem s Q ↔ s = a := (pair s).trans ⟨fun h => h.elim id id, Or.inl⟩
  have sub : M.MemberSubset Q D := fun s hs => ((singleton s).mp hs).symm ▸ haD
  have large := principal m a Ua D Q hm small space haUa hQX sub ((singleton a).mpr rfl)
  have same := (ep_repr_atoms_l Z family system limit haUa old repr).1.mpr
    ⟨Q, large, fun s hs => by
      have r := (singleton s).mp hs
      subst s
      exact ⟨y, hyX, fay, constant a haD⟩⟩
  have result := (fn0_function_l (ZF.modelsKP Z) he).1.2 H x z hHx (same.symm ▸ hH'z)
  exact ⟨y, result.symm ▸ hyz⟩

/-- 从原超幂证书读出临界点、坐标代表和唯一生成元。 -/
theoremₛ js_measure_short_generator_l {ω κ K X R L F c d Y S j κ' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ord : M.IsOrdinal κ) (hL : M.mem L X)
    (succ : M.SuccessorOf L κ) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (principal : Ep_positive_d ω κ X F) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (hκj : Rd_entry_d κ κ' j) :
    Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ' ∧
      ∃ J O A B p T V q C W i e,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O A B p T V ∧ Di_limit_d B p T V q C W ∧
        Wc_graph_d C W e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
        Ep_constants_d X q i ∧ It_comp_d i e j ∧
        (∀ α, M.mem α L → ∃ a f, Ep_value_d q e a f α) ∧
        ∀ α, Js_measure_short_generator_d ω L q e α ↔ α = κ := by
  have ordL := KP.successor_isOrdinal (ZF.modelsKP Z) ord succ
  have crit := ultra.critical_source_l Z source family coherent atoms normal ord ordL principal
    succ.predecessor_mem hm hn hκj
  have bound := ultra.support_l Z source family coherent atoms normal ord ordL hm hn hκj
  have hj := ultra.elementary_l Z hm.1 hn.1
  have omitted : ∀ y, ¬ Rd_entry_d y κ j := by
    intro y value
    have hy := (hj.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega hm hn value hκj).mpr (bound κ succ.predecessor_mem)
    have eq := hj.1.1.1.2 y y κ (crit.fixed y hy) value
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq ▸ hy)
  obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, A, B, p, T, V, q, _, C, W, i, e,
    mx, my, system, limit, _, collapse, bij, _, _, constants, _, compose⟩ := ultra
  obtain_dep ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 hm.1
  obtain_dep ⟨ey, es⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my.1 hn.1
  subst X₀ R₀ Y₀ S₀
  have he := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  have seed α (hα : M.mem α L) : ∃ a f, Ep_value_d q e a f α := by
    obtain_dep ⟨H, _, a, _, _, f, _, _, _, _, _, _, _, rep, value, _, _, _, _, _, _⟩ :=
      js_measure_short_seed_read_l Z source ord hL succ hα family coherent atoms normal system limit collapse he
    exact ⟨a, f, H, rep, value⟩
  refine ⟨crit, J, O, A, B, p, T, V, q, C, W, i, e, system, limit, collapse, bij, constants, compose, seed, ?_⟩
  intro α
  constructor
  · rintro ⟨hαL, absent⟩
    rcases (succ α).mp hαL with low | same
    · obtain_dep ⟨z, empty, hz⟩ := source.omega.1.1
      have fn (D : M.Domain) : Fn0_d z D z :=
        ⟨fun s hs => (empty s hs).elim, fun i hi => (empty i hi).elim, fun i hi => (empty i hi).elim⟩
      have hzJ := (system.indices z).mpr ⟨z, hz, fn L, fun i j v hi _ => (empty i ((fn L).bound_l hi).1).elim⟩
      obtain_dep ⟨D, _, space⟩ := source.space_l Z hz
      obtain_dep ⟨f, _, _, _, value⟩ := ep_value_constant_l Z source family system limit constants compose
        hz hzJ (fn L) space (source.transitive κ source.cardinal_mem α low) (crit.fixed α low)
      exact (absent ⟨z, z, f, hz, fn α, value⟩).elim
    · exact Z.1.eq_of_same_members α κ same
  · rintro rfl
    refine ⟨succ.predecessor_mem, ?_⟩
    rintro ⟨n, a, f, _, small, value⟩
    obtain_dep ⟨y, hy⟩ := js_measure_short_low_value_l Z source family principal system limit
      he hj.1.1 constants compose small value
    exact omitted y hy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
