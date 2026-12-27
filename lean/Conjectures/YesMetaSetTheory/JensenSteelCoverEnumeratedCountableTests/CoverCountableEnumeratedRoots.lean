import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableAtomEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableSlotNumbering
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRootReadback

/-! # §5.22 从可数坍塌的两根兑现全部普通测度查询

原子全集和测试位置由坍塌的根集合及普通代表图实际生成。对每个三元查询，
用同一次共同回拉得到的两根图读取测度分量，并返回用于该判定的原记录。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在坍塌的左根与公共低段上构造整个普通测度测试表，并构造两根图。 -/
theoremₛ js_cover_countable_enumerated_roots_l (CM : M.Models ZFC)
    {ω Hull N V V₀ δ P P' π L K K' S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H
      c R R₀ R₁ R₂ W : M.Domain}
    (hw : M.IsOmega ω) (hull : M.TransitiveSet Hull) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Hull ω)
    (root₀ : M.mem X₀ Hull) (root₁ : M.mem X₁ Hull)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (mem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (fA : Fn0_d ω S A) (fB : Fn0_d ω C B) (fG : Fn0_d ω U G)
    (hits : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B → ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁)
    (types₀ : ∀ x i T h, Rd_entry_d x i E₀ → Rd_entry_d i T B → Rd_entry_d i h G →
      ∃ D, Fn0_d D Y₀ h ∧ M.MemberSubset T D)
    (types₁ : ∀ x i T h, Rd_entry_d x i E₁ → Rd_entry_d i T B → Rd_entry_d i h G →
      ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, M.mem x H → ∀ i k a b h e,
      Rd_entry_d x i E₀ → Rd_entry_d x k E₁ → Rd_entry_d i a A → Rd_entry_d k b A →
      Rd_entry_d i h G → Rd_entry_d k e G → a = b ∧ h = e)
    (atomTypes₀ : ∀ x i h, Rd_entry_d x i E₀ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₀ h)
    (atomTypes₁ : ∀ x i h, Rd_entry_d x i E₀ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₁ h)
    (atomTypes₂ : ∀ x, M.mem x H → ∀ i h, Rd_entry_d x i E₁ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₂ h)
    (r₀N : M.mem R₀ N) (r₁N : M.mem R₁ N) (r₂N : M.mem R₂ N) (wN : M.mem W N) :
    ∃ f g j₀ j₁, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ i k x y s t, Rd_entry_d i x f → Rd_entry_d k y f →
        Rd_entry_d i s g → Rd_entry_d k t g → M.mem x y → M.mem s t) ∧
      Fn0_d X₀ Y₀ j₀ ∧ Fn0_d X₁ Y₁ j₁ ∧
      (∀ x, M.mem x H → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁) ∧
      ∀ x₀ x₁ x₂, M.mem x₀ X₀ → M.mem x₁ X₀ → M.mem x₂ H → ∀ a F x,
        Rd_entry_d x₀ a j₀ → Rd_entry_d x₁ F j₀ → Rd_entry_d x₂ x j₁ → Fn0_d R₀ W F →
        ∃ v : Fin 26 → M.Domain, ∃ w : Fin 8 → M.Domain, ∃ T,
          Js_countable_atom_edges_d E₀ E₁ A G x₀ x₁ x₂ v ∧ Js_countable_measure_record_d ω L K K' π v w ∧
          Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a T F ∧ (M.mem x T ↔ Js_countable_measure_upper_d K' v w) := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain_dep ⟨Q, qSmall, queries, present⟩ := js_cover_countable_query_pool_l Z hw hull small root₀
    (fun x hx => hull X₁ root₁ x (overlap₁ x hx))
  obtain_dep ⟨Atoms, Raw, raw, atoms, rawRead⟩ := js_cover_countable_original_atoms_l Z CM hw tN mem theory
    map supports index₀ index₁ fA fG (fun q hq => (queries q).mp hq)
    overlap₁ atomTypes₀ atomTypes₁ atomTypes₂ r₀N r₁N r₂N wN
  obtain_dep ⟨Slots, Rows, J₀, J₁, A', B', G', Tag, Back, slots⟩ :=
    js_cover_countable_reserve_slots_l Z hw qSmall raw index₀ index₁ fA fB fG
  have hits' k a T (ka : Rd_entry_d k a A') (kT : Rd_entry_d k T B') :
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T' := by
    obtain_dep ⟨i, ki, ia⟩ := (slots.supports.entry_l slots.back fA).mp ka
    obtain_dep ⟨j, kj, jT⟩ := (slots.tests.entry_l slots.back fB).mp kT
    have ij := (fn0_function_l (ZF.modelsKP Z) slots.back).1.2 k i j ki kj
    exact hits i a T ia (ij.symm ▸ jT)
  have types₀' x k T h (xk : Rd_entry_d x k J₀) (kT : Rd_entry_d k T B') (kh : Rd_entry_d k h G') :
      ∃ D, Fn0_d D Y₀ h ∧ M.MemberSubset T D := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_left x k xk
    exact types₀ x i T h xi ((slots.tests.value_l slots.back fB ki).mp kT)
      ((slots.functions.value_l slots.back fG ki).mp kh)
  have types₁' x k T h (xk : Rd_entry_d x k J₁) (kT : Rd_entry_d k T B') (kh : Rd_entry_d k h G') :
      ∃ D, Fn0_d D Y₁ h ∧ M.MemberSubset T D := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_right x k xk
    exact types₁ x i T h xi ((slots.tests.value_l slots.back fB ki).mp kT)
      ((slots.functions.value_l slots.back fG ki).mp kh)
  have same x (hx : M.mem x H) k l a b h e (xk : Rd_entry_d x k J₀) (xl : Rd_entry_d x l J₁)
      (ka : Rd_entry_d k a A') (lb : Rd_entry_d l b A') (kh : Rd_entry_d k h G') (le : Rd_entry_d l e G') :
      a = b ∧ h = e := by
    obtain_dep ⟨i, xi, ki⟩ := slots.read_left x k xk
    obtain_dep ⟨j, xj, lj⟩ := slots.read_right x l xl
    exact sameRows x hx i j a b h e xi xj ((slots.supports.value_l slots.back fA ki).mp ka)
      ((slots.supports.value_l slots.back fA lj).mp lb) ((slots.functions.value_l slots.back fG ki).mp kh)
      ((slots.functions.value_l slots.back fG lj).mp le)
  obtain_dep ⟨_, _, _, Saved, f, g, j₀, j₁, table, ff, gN, fg, order, _, fj₀, fj₁, _, _, agree, measured⟩ :=
    js_cover_countable_test_roots_l Z CM hw tN tV emb rud closed rank limit power ωL low upper fixedω fixed
      imageK spaces atoms slots.slots slots.rows supports slots.supports.1 slots.tests.1 hits' slots.functions.1
      slots.left slots.right slots.outside₀ slots.outside₁ types₀' types₁' overlap₀ overlap₁ same
  refine ⟨f, g, j₀, j₁, ff, gN, fg, order, fj₀, fj₁, agree, ?_⟩
  intro x₀ x₁ x₂ hx₀ hx₁ hx₂ a F x va vF vx family
  obtain_dep ⟨q, hq, code⟩ := present x₀ x₁ x₂ hx₀ hx₁ hx₂
  obtain_dep ⟨p, _, qp⟩ := raw.2.1 q hq
  obtain_dep ⟨k, _, qk⟩ := slots.query.1.2.2 q hq
  have kp := (slots.query_rows k p).mpr ⟨q, qk, qp⟩
  obtain_dep ⟨pSaved, _, saved⟩ := table.records.2.1 k (slots.rows.bound_l kp).1
  obtain_dep ⟨v, pack, edges, eq₀, _, _, eqW⟩ := rawRead q p x₀ x₁ x₂ qp code
  obtain_dep ⟨i₀, xi₀, ia₀, ih₀⟩ := edges.support
  obtain_dep ⟨i₁, xi₁, ia₁, ih₁⟩ := edges.family
  obtain_dep ⟨i₂, xi₂, ia₂, ih₂⟩ := edges.subset
  obtain_dep ⟨k₀, xk₀, ki₀⟩ := slots.put_left x₀ i₀ xi₀
  obtain_dep ⟨k₁, xk₁, ki₁⟩ := slots.put_left x₁ i₁ xi₁
  obtain_dep ⟨k₂, xk₂, ki₂⟩ := slots.put_right x₂ i₂ xi₂
  have family' : Fn0_d (v 18) (v 24) F := by
    rw [eq₀, eqW]
    exact family
  obtain_dep ⟨w, T, wpack, both, comp, correct⟩ := measured k p pSaved kp saved v pack x₀ x₁ x₂ k₀ k₁ k₂ a F x
    xk₀ xk₁ xk₂ ((slots.supports.value_l slots.back fA ki₀).mpr ia₀)
    ((slots.supports.value_l slots.back fA ki₁).mpr ia₁) ((slots.supports.value_l slots.back fA ki₂).mpr ia₂)
    ((slots.functions.value_l slots.back fG ki₀).mpr ih₀) ((slots.functions.value_l slots.back fG ki₁).mpr ih₁)
    ((slots.functions.value_l slots.back fG ki₂).mpr ih₂) va vF vx hx₂ family'
  obtain_dep ⟨w', wpack', layout, _, _⟩ := table.row k p pSaved kp saved v pack
  exact ⟨v, w, T, edges, rt_tuple_inj_l wpack' wpack ▸ layout, both, comp, correct⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
