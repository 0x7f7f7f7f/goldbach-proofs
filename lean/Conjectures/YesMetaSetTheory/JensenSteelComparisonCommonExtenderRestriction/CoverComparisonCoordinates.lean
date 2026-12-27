import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 重复坐标的扩张子分量判定

将任意内部有限支撑分解为其实际值域的单射枚举及坐标重排。
两族的协调律使用同一源内逆像。因此共同支撑上的单射情形覆盖所有分量。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_cover_support_enumeration_l {ω θ n a : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (ha : Fn0_d n θ a) :
    ∃ m b q, M.mem m ω ∧ Fn0_d m θ b ∧ Fn0_d n m q ∧ Cp0_d n m θ q b a ∧
      (∀ i k x, Rd_entry_d i x b → Rd_entry_d k x b → i = k) := by
  have f := fn0_function_l (ZF.modelsKP Z) ha
  obtainₛ A, range := ⟪ranₛ(a)⟫ using (kp_pair_l (ZF.modelsKP Z)) via f
  have aRange : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) a n A := ⟨f.1, f.2.1, fun i hi =>
    (f.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) a n A := fun x hx =>
    ((range x).mp hx).imp fun i ix => ⟨f.input_mem_of_pairMember ix, ix⟩
  have size := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) n hn)
    (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (source := n) (fun _ h => h)) aRange onto
  obtain_dep ⟨m, b, hm, _, bij⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) hn size
  have sub : M.MemberSubset A θ := fun x hx =>
    ((range x).mp hx).elim fun i ix => f.output_mem_of_pairMember ix
  have fb := (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l sub
  obtain_dep ⟨inv, invBij, readInv⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) bij
  obtain_dep ⟨q, funQ, readQ⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) aRange invBij.1.1
  refine ⟨m, b, q, hm, fb, fn0_of_function_l (ZF.modelsKP Z) funQ, ⟨ha, ?_⟩, bij.1.2⟩
  intro i hi
  obtain_dep ⟨k, hk, ik⟩ := funQ.2.2 i hi
  obtain_dep ⟨_, x, ix, xk⟩ := (readQ i k).mp ik
  exact ⟨k, hk, x, (ha.bound_l ix).2, ik, (readInv x k).mp xk, ix⟩

/-- 构造留在原施加源中的实际测试集逆像。 -/
theoremₛ js_cover_reindexed_test_l
    {ω κ K X R m n q A D E : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hm : M.mem m ω) (hn : M.mem n ω) (hq : Fn0_d m n q)
    (hD : Ep_space_d κ m D) (hE : Ep_space_d κ n E) (hAX : M.mem A X) :
    ∃ B, M.mem B X ∧ M.MemberSubset B E ∧ Es_pull_d m n κ q A B := by
  obtain_dep ⟨t, htX, _, rows⟩ := source.projection_l Z hm hn hq hD hE
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨B, hBX, pull⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory
    (source.space_mem_l Z hn hE) htX hAX
  refine ⟨B, hBX, fun s hs => ((pull s).mp hs).1, fun s => (pull s).trans ?_⟩
  exact ⟨fun ⟨hs, r, hr, edge⟩ => ⟨(hE s).mp hs, r, hr, ((rows s r).mp edge).2⟩,
    fun ⟨hs, r, hr, comp⟩ => ⟨(hE s).mpr hs, r, hr, (rows s r).mpr ⟨(hE s).mpr hs, comp⟩⟩⟩

/-- 把共同单射支撑上的判定推广到任意内部有限支撑。两侧比较的是原分量对同一源内测试集的判定。 -/
theoremₛ js_cover_measure_agree_all_supports_l
    {ω κ K X R θ L L' F F' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (left : Em_source_d ω κ L X F) (right : Em_source_d ω κ L' X F')
    (leftCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (rightCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' X F')
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (injectiveAgree : ∀ n a U W D, M.mem n ω → Fn0_d n θ a →
      (∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k) → Ep_space_d κ n D →
      Rd_entry_d a U F → Rd_entry_d a W F' →
      ∀ A, M.mem A X → M.MemberSubset A D → (M.mem A U ↔ M.mem A W)) :
    ∀ m b U W D, M.mem m ω → Fn0_d m θ b → Ep_space_d κ m D →
      Rd_entry_d b U F → Rd_entry_d b W F' →
      ∀ A, M.mem A X → M.MemberSubset A D → (M.mem A U ↔ M.mem A W) := by
  intro m b U W D hm hb hD bu bw A hAX subA
  obtain_dep ⟨n, a, q, hn, ha, hq, comp, injective⟩ := js_cover_support_enumeration_l Z source.omega hm hb
  obtain_dep ⟨E, _, hE⟩ := source.space_l Z hn
  obtain_dep ⟨V, av⟩ := left.total n a hn (ha.mono_target_l below)
  obtain_dep ⟨V', av'⟩ := right.total n a hn (ha.mono_target_l below')
  obtain_dep ⟨B, hBX, subB, pull⟩ := js_cover_reindexed_test_l Z source hm hn hq hD hE hAX
  have tests s (hs : M.mem s A) := (hD s).mp (subA s hs)
  obtain_dep ⟨C, readC, cu⟩ := leftCoherent m n q a b U V A hm hn hAX hq (ha.mono_target_l below)
    (cp0_mono_l below comp) av bu tests
  obtain_dep ⟨C', readC', cw⟩ := rightCoherent m n q a b W V' A hm hn hAX hq (ha.mono_target_l below')
    (cp0_mono_l below' comp) av' bw tests
  have same := Z.1.eq_of_same_members C B (fun s => (readC s).trans (pull s).symm)
  have same' := Z.1.eq_of_same_members C' B (fun s => (readC' s).trans (pull s).symm)
  subst C C'
  exact cu.symm.trans ((injectiveAgree n a V V' E hn ha injective hE av av' B hBX subB).trans cw)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
