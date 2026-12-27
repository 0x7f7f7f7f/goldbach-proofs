import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableActiveMeasureRow.CoverCountableMeasureTest
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps
import YesMetaZFC.Model.SetTheory.Source.FinitePartial

/-! # 活动测度测试在两根图中的读取

有限并集提供新的测试行。它的坐标重排由同一个反射嵌入固定。共同赋值经过
这些重排后，取到的仍是两根图的原代表值，公共低段的测试子集可以交给所属根。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ jcm_fixed_coordinates_l {ω N V P P' π m n q : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (fixedω : Rd_entry_d ω ω π)
    (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π) (hm : M.mem m ω) (hn : M.mem n ω)
    (hq : Fn0_d m n q) : Rd_entry_d q q π := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have wN := map.input_mem_of_pairMember fixedω
  have hqω := hq.mono_target_l (hw.transitive (ZF.modelsKP Z) n hn)
  have qN := sc_finite_function_l (ZF.modelsKP Z) hw tN
    (fun a b ha hb => rud.exists_l (ZF.modelsKP Z) .pair ha hb ha)
    (fun a ha => rud.exists_l (ZF.modelsKP Z) .union ha ha ha) wN (tN ω wN) hm hqω
  obtain_dep ⟨q', _, qq'⟩ := map.2.2 q qN
  have hq' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed m hm) (fixed n hn) qq').mp hq
  have eq := hq.ext_l Z.1 hq' fun i hi => by
    obtain_dep ⟨j, hj, ij⟩ := hq.2.1 i hi
    exact ⟨j, ij, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i (hw.transitive (ZF.modelsKP Z) m hm i hi))
      (fixed j (hw.transitive (ZF.modelsKP Z) n hn j hj)) qq').mp ij⟩
  exact eq.symm ▸ qq'

/-- 用两个实际有限并集给三条原代表行取同一支撑。三个重排保留在反射嵌入上。 -/
theoremₛ js_cover_countable_measure_support_l
    {ω N V P P' π L m₀ m₁ m₂ a₀ a₁ a₂ : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (fixedω : Rd_entry_d ω ω π)
    (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (hm₀ : M.mem m₀ ω) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (ha₀ : Fn0_d m₀ L a₀) (ha₁ : Fn0_d m₁ L a₁) (ha₂ : Fn0_d m₂ L a₂) :
    ∃ n c q₀ q₁ q₂, M.mem n ω ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) c n L ∧
      Fn0_d m₀ n q₀ ∧ Cp0_d m₀ n L q₀ c a₀ ∧ Rd_entry_d q₀ q₀ π ∧
      Fn0_d m₁ n q₁ ∧ Cp0_d m₁ n L q₁ c a₁ ∧ Rd_entry_d q₁ q₁ π ∧
      Fn0_d m₂ n q₂ ∧ Cp0_d m₂ n L q₂ c a₂ ∧ Rd_entry_d q₂ q₂ π := by
  obtain_dep ⟨j, b, u, v, hj, hb, hu, p₀, hv, p₁⟩ := ec_join_l Z hw hm₀ hm₁ ha₀ ha₁
  have fb := fn0_of_function_l (ZF.modelsKP Z) hb.1
  obtain_dep ⟨n, c, w, q₂, hn, hc, fw, pb, f₂, p₂⟩ := ec_join_l Z hw hj hm₂ fb ha₂
  have fc := fn0_of_function_l (ZF.modelsKP Z) hc.1
  obtain_dep ⟨q₀, q₀comp⟩ := cp0_exists_l (ZF.modelsKP Z) hu fw
  obtain_dep ⟨q₁, q₁comp⟩ := cp0_exists_l (ZF.modelsKP Z) hv fw
  have fix {m q} (hm : M.mem m ω) (hq : Fn0_d m n q) :=
    jcm_fixed_coordinates_l Z hw tN tV emb rud fixedω fixed hm hn hq
  exact ⟨n, c, q₀, q₁, q₂, hn, hc,
    q₀comp.1, Cp0_d.assoc_l fw hu q₀comp fc pb p₀, fix hm₀ q₀comp.1,
    q₁comp.1, Cp0_d.assoc_l fw hv q₁comp fc pb p₁, fix hm₁ q₁comp.1,
    f₂, p₂, fix hm₂ f₂⟩


/-- 从首个测度测试的三条代表行直接生成一个新的支撑及其像命中证书。 -/
theoremₛ js_cover_countable_first_measure_row_l
    {ω N V V₀ δ P P' π L K K' m₀ m₁ m₂ a₀ a₁ a₂ D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (hm₀ : M.mem m₀ ω) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (ha₀ : Fn0_d m₀ L a₀) (ha₁ : Fn0_d m₁ L a₁) (ha₂ : Fn0_d m₂ L a₂)
    (imageD₀ : Rd_entry_d D₀ D₀' π) (imageD₁ : Rd_entry_d D₁ D₁' π) (imageD₂ : Rd_entry_d D₂ D₂' π)
    (imageH₀ : Rd_entry_d h₀ h₀' π) (imageH₁ : Rd_entry_d h₁ h₁' π) (imageH₂ : Rd_entry_d h₂ h₂' π)
    (imageA : Rd_entry_d A A' π) (imageB : Rd_entry_d B B' π)
    (imageC : Rd_entry_d C C' π) (imageU : Rd_entry_d U U' π) :
    ∃ n c q₀ q₁ q₂ D T T', M.mem n ω ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) c n L ∧
      Fn0_d m₀ n q₀ ∧ Cp0_d m₀ n L q₀ c a₀ ∧
      Fn0_d m₁ n q₁ ∧ Cp0_d m₁ n L q₁ c a₁ ∧
      Fn0_d m₂ n q₂ ∧ Cp0_d m₂ n L q₂ c a₂ ∧
      Ep_space_d K n D ∧ Rd_entry_d T T' π ∧ M.mem c T' ∧
      ∀ s, M.mem s T ↔ M.mem s D ∧
        (Jcm_point_d K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s ↔
          Jcm_point_d K' n m₀ m₁ m₂ q₀ q₁ q₂ D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U' c) := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain_dep ⟨n, c, q₀, q₁, q₂, hn, hc, f₀, p₀, iq₀, f₁, p₁, iq₁, f₂, p₂, iq₂⟩ :=
    js_cover_countable_measure_support_l Z hw tN tV emb rud fixedω fixed hm₀ hm₁ hm₂ ha₀ ha₁ ha₂
  have fc := fn0_of_function_l (ZF.modelsKP Z) hc.1
  have cV : M.mem c V := (power c).mpr fun p hp => by
    obtain_dep ⟨i, hi, x, hx, ix⟩ := fc.1 p hp
    exact ZF.v_kpair_mem_l Z limit rank (low i (ωL i (hw.transitive (ZF.modelsKP Z) n hn i hi))) (low x hx) ix
  obtain_dep ⟨D, dN, space⟩ := spaces n hn
  obtain_dep ⟨D', _, edge⟩ := map.2.2 D dN
  have seed := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed n hn) imageK edge space upper cV fc
  obtain_dep ⟨T, T', image, hit, test⟩ := js_cover_countable_measure_test_l Z hw tN tV emb power
    imageK edge seed (fixed n hn) (fixed m₀ hm₀) (fixed m₁ hm₁) (fixed m₂ hm₂) iq₀ iq₁ iq₂
    imageD₀ imageD₁ imageD₂ imageH₀ imageH₁ imageH₂ imageA imageB imageC imageU
  exact ⟨n, c, q₀, q₁, q₂, D, T, T', hn, hc, f₀, p₀, f₁, p₁, f₂, p₂, space, image, hit, test⟩

private theoremₛ jcm_root_read_l {ω K L f g X S U I₀ A B G i a h r x y : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω K g)
    (index : Fn0_d X ω I₀) (fA : Fn0_d ω S A) (fG : Fn0_d ω U G)
    (xi : Rd_entry_d x i I₀) (ia : Rd_entry_d i a A) (ih : Rd_entry_d i h G)
    (eval : Ec_eval_d ω K L f g a r) (value : Jcr_value_d ω K L f g I₀ A B G x y) :
    Rd_entry_d r y h := by
  obtain_dep ⟨k, _, b, _, h', s, xk, kb, _, kh, _, ev, sy⟩ := value
  have eq := (fn0_function_l (ZF.modelsKP Z) index).1.2 x k i xk xi
  subst k
  have eq := (fn0_function_l (ZF.modelsKP Z) fA).1.2 i b a kb ia
  subst b
  have eq := (fn0_function_l (ZF.modelsKP Z) fG).1.2 i h' h kh ih
  subst h'
  exact ec_eval_unique_l Z.1 ff.2 fg ev eval ▸ sy

/-- 共同赋值命中有限并集上的测试后，实际两根图在指定活动测度分量上作同一判定。 -/
theoremₛ js_cover_countable_measure_on_roots_l
    {ω K L f g S U E₀ E₁ X₀ X₁ j₀ j₁ H A B G v c T D
      n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ a₀ a₁ a₂
      R₀ R₁ R₂ W i₀ i₁ i₂ x₀ x₁ x₂ a F x : M.Domain} {upperTruth : Prop}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω K g)
    (fA : Fn0_d ω S A) (fG : Fn0_d ω U G)
    (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁)
    (read₀ : ∀ x y, Rd_entry_d x y j₀ ↔ M.mem x X₀ ∧ Jcr_value_d ω K L f g E₀ A B G x y)
    (read₁ : ∀ x y, Rd_entry_d x y j₁ ↔ M.mem x X₁ ∧ Jcr_value_d ω K L f g E₁ A B G x y)
    (agree : ∀ x, M.mem x H → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁)
    (realizes : ∀ i c T, Rd_entry_d i c A → Rd_entry_d i T B →
      ∃ s, M.mem s T ∧ Ec_eval_d ω K L f g c s)
    (vc : Rd_entry_d v c A) (vT : Rd_entry_d v T B) (hc : Fn0_d n L c)
    (test : ∀ s, M.mem s T ↔ M.mem s D ∧
      (Jcm_point_d K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ R₀ R₁ R₂ W s ↔ upperTruth))
    (f₀ : Fn0_d D₀ R₀ h₀) (f₁ : Fn0_d D₁ R₁ h₁) (f₂ : Fn0_d D₂ R₂ h₂)
    (hq₀ : Fn0_d m₀ n q₀) (hq₁ : Fn0_d m₁ n q₁) (hq₂ : Fn0_d m₂ n q₂)
    (p₀ : Cp0_d m₀ n L q₀ c a₀) (p₁ : Cp0_d m₁ n L q₁ c a₁) (p₂ : Cp0_d m₂ n L q₂ c a₂)
    (row₀ : Rd_entry_d x₀ i₀ E₀) (row₁ : Rd_entry_d x₁ i₁ E₀) (row₂ : Rd_entry_d x₂ i₂ E₁)
    (sup₀ : Rd_entry_d i₀ a₀ A) (sup₁ : Rd_entry_d i₁ a₁ A) (sup₂ : Rd_entry_d i₂ a₂ A)
    (rep₀ : Rd_entry_d i₀ h₀ G) (rep₁ : Rd_entry_d i₁ h₁ G) (rep₂ : Rd_entry_d i₂ h₂ G)
    (value₀ : Rd_entry_d x₀ a j₀) (value₁ : Rd_entry_d x₁ F j₀) (value₂ : Rd_entry_d x₂ x j₁)
    (common : M.mem x₂ H) (family : Fn0_d R₀ W F) :
    ∃ V, Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a V F ∧ (M.mem x V ↔ upperTruth) := by
  obtain_dep ⟨s, hsT, eval⟩ := realizes v c T vc vT
  have hs := ec_eval_type_l Z.1 hc eval
  obtain_dep ⟨r₀, t₀⟩ := cp0_exists_l (ZF.modelsKP Z) hq₀ hs
  obtain_dep ⟨r₁, t₁⟩ := cp0_exists_l (ZF.modelsKP Z) hq₁ hs
  obtain_dep ⟨r₂, t₂⟩ := cp0_exists_l (ZF.modelsKP Z) hq₂ hs
  have fω := fn0_of_function_l (ZF.modelsKP Z) ff.1
  have e₀ := jcm_root_read_l Z ff fg index₀ fA fG row₀ sup₀ rep₀
    (ec_eval_comp_l (ZF.modelsKP Z) fω fg hc hq₀ p₀ t₀ eval) ((read₀ x₀ a).mp value₀).2
  have e₁ := jcm_root_read_l Z ff fg index₀ fA fG row₁ sup₁ rep₁
    (ec_eval_comp_l (ZF.modelsKP Z) fω fg hc hq₁ p₁ t₁ eval) ((read₀ x₁ F).mp value₁).2
  have e₂ := jcm_root_read_l Z ff fg index₁ fA fG row₂ sup₂ rep₂
    (ec_eval_comp_l (ZF.modelsKP Z) fω fg hc hq₂ p₂ t₂ eval) ((read₁ x₂ x).mp value₂).2
  obtain_dep ⟨V, hV, aV⟩ := family.2.1 a (f₀.bound_l e₀).2
  have read := jcm_point_read_l Z hs hq₀ hq₁ hq₂ t₀ t₁ t₂ f₀ f₁ f₂ e₀ e₁ e₂
    (fn0_function_l (ZF.modelsKP Z) family).1 aV hV
  exact ⟨V, (agree x₂ common x).mpr value₂, aV, read.symm.trans ((test s).mp hsT).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
