import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 相对测度族在指定坐标集合上的限制

支撑仍使用源的内部有限长度。限制按坐标集合选取原图各行，并保留
每个分量的原测试集和任意有限重索引的协调律。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ ep_support_restriction_l {ω κ L X F B : M.Domain}
    (hω : M.IsOmega ω) (below : M.MemberSubset B L)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) :
    ∃ H G, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
      Em_source_d ω κ B X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X G := by
  obtain_dep ⟨H, supports⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hω B
  obtainₛ G, restrict := ⟪F ↾ H⟫ using (kp_pair_l (ZF.modelsKP Z))
  have old {a U} (au : Rd_entry_d a U G) : Rd_entry_d a U F :=
    ((restrict.2 a U).mp au).2
  refine ⟨H, G, supports, restrict, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n a hn ha
    obtain_dep ⟨U, au⟩ := family.total n a hn (ha.mono_target_l below)
    exact ⟨U, (restrict.2 a U).mpr ⟨(supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩, au⟩⟩
  · intro a U V au av
    exact family.function a U V (old au) (old av)
  · intro a U au
    obtain_dep ⟨n, hn, ha⟩ := (supports a).mp ((restrict.2 a U).mp au).1
    obtain_dep ⟨m, D, _, orig, sp, measure⟩ := family.measure a U (old au)
    have same := orig.domain_eq_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) ha)
    subst m
    exact ⟨n, D, hn, fn0_of_function_l (ZF.modelsKP Z) ha, sp, measure⟩
  · intro m n r a b U V A hm hn hAX hr hb hba av bu hA
    exact coherent m n r a b U V A hm hn hAX hr (hb.mono_target_l below)
      (cp0_mono_l below hba) (old av) (old bu) hA

end YesMetaZFC.SetTheory.LargeCardinal
