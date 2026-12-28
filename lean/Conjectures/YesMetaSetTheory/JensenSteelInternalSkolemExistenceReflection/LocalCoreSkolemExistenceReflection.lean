import Conjectures.YesMetaSetTheory.JensenSteelInternalSkolemExistenceReflection.LocalCoreUniqueSkolemRowTransport
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # Lemma 6.1：唯一 Skolem 行的存在反射

无见证支不再使用独立的 `witnessReflect` 前提。先在原公式程序上追加一条
存在量词指令，再把目标实际见证代入新行，沿 `Smap_d` 的完整初等性反射回源。
源侧存在量词语义直接给出原公式的实际更新赋值，故可还原源 `Ssk_wit_d`。
`Smap_d.ssat_l` 覆盖全部合法程序行，新存在闭包码不需要额外的公式池封闭假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 有限参数的填充在默认点和实际参数点都沿初等图相容。 -/
private theoremₛ js_skolem_fill_assign_l
    {ω c d X Y e u u' n s s' f g : M.Domain}
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hf : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u n s f)
    (hg : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u' n s' g)
    (align : ∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s')
    (uu' : Rd_entry_d u u' e) :
    Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f g := by
  intro j hj p q jp pq
  rcases ((hf.2 j p).mp jp).2 with ⟨jn, js⟩ | ⟨jn, pu⟩
  · exact (hg.2 j q).mpr ⟨hj, Or.inl ⟨jn, align j p q js pq⟩⟩
  · have qu' : q = u' := arrow.1.1.1.2 u q u' (pu ▸ pq) uu'
    subst q
    exact (hg.2 j u').mpr ⟨hj, Or.inr ⟨jn, rfl⟩⟩

/-- 目标存在见证由实际存在闭包行反射回源。这里量化出的公式码、变量和
有限参数列都是定理变量；结论不把存在反射本身作为前提。 -/
theoremₛ js_skolem_witness_exists_reflect_l
    {ω c d X R Y S e u u' C : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C) (baseImage : Rd_entry_d u u' e) :
    ∀ {a i n s s' : M.Domain}, M.mem a C → M.mem i ω →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y →
      (∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s') →
      (∃ y, M.mem y Y ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s' y) →
      ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
  intro a i n s s' haCode hi hn hs hs' align targetExists
  obtain_dep ⟨l, F, r, ha⟩ := (codes a).mp haCode
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ K, hK := ⟪ω ⟶ Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨f, hf, hff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hs
    (arrow.1.1.input_mem_of_pairMember baseImage)
  obtain ⟨y, hy, witness⟩ := targetExists
  obtain_dep ⟨m₀, f₁, g, _, hm₀, hf₁, hg, sat⟩ := witness
  have same := hm₀.2.1.eq Z.1 hs'.2.1
  subst m₀
  have hff₁ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ ω Y :=
    Senv_fill_d.function_l (kp_pair_l (ZF.modelsKP Z)) hf₁ hs' (arrow.1.1.output_mem_of_pairMember baseImage)
  obtain_dep ⟨m, G, z, hb, he⟩ := sfm_ex_l (kp_pair_l (ZF.modelsKP Z)) Z hω ha.2.1 hi ha.2.2
  have targetSat : Ssat_d (kp_pair_l (ZF.modelsKP Z)) Y S K G m z f₁ :=
    (he Y S K f₁ ((hK f₁).mpr hff₁)).mpr
      ⟨y, g, hy, hg, (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.1 ha hK).mp sat⟩
  have sourceSat : Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m z f :=
    (Smap_d.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 arrow source.1 target.1 hb.program hb.root hE hK
      ((hE f).mpr hff) ((hK f₁).mpr hff₁)
      (js_skolem_fill_assign_l Z arrow hf hf₁ align baseImage)).mpr targetSat
  obtain_dep ⟨x, f₂, hx, hf₂, hT⟩ := (he X R E f ((hE f).mpr hff)).mp sourceSat
  exact ⟨x, hx, (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hn hs hf hf₂).mpr
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.1 ha hE).mpr hT)⟩

/-- 第 53 轮唯一 Skolem 行定理的替换形式：只增加实际模型与 `ω` 的前提，
不再接受独立的存在反射前提。 -/
theoremₛ js_skolem_hull_rows_on_unique_existence_l
    {ω c d X R Y S e u u' C V V' All T D D' K K' A : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V All D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C V' All D' K')
    (labels : M.MemberSubset T All)
    (subA : M.MemberSubset A X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t T → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e A Y := by
  exact js_skolem_hull_rows_on_unique_l Z arrow sourceRule targetRule labels
    subA baseImage functional
    (js_skolem_witness_exists_reflect_l Z hω source target arrow sourceRule.codes baseImage)

/-- 第 53 轮有限厚壳迭代定理的替换形式。源操作图限制、像闭包与目标壳最小性
仍由原定理处理；本定理只供应由存在闭包证明的存在反射。 -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_unique_existence_l
    {ω c d X R Y S e u u' C V V' All T D D' K K' A B H : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V All D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C V' All D' K')
    (labels : M.MemberSubset T All)
    (subH : M.MemberSubset H X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t T → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B) (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J := by
  exact js_skolem_finitary_hull_iteration_image_on_unique_l Z arrow sourceRule targetRule
    labels subH baseImage functional
    (js_skolem_witness_exists_reflect_l Z hω source target arrow sourceRule.codes baseImage)
    seedImage hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
