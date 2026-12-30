import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalShortExtenderOrdinalCode
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 用原根相对幂集的编号返回拥有者内的子集

编号和每一个编号值都固定时，搬运后的满射穷尽实际像幂集。
每个原值是固定集合的子集，因而比较图固定整个相对幂集和它的成员。
-/

namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 固定字母表和编号的实际比较图固定原根的相对幂集及其每个成员。 -/
theoremₛ Smap_d.enumerated_power_fixed_l {ω c d X R Y S j μ β P e}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (fixBase : Rd_entry_d μ μ j) (fixMember : ∀ x, M.mem x μ → Rd_entry_d x x j)
    (fixLength : Rd_entry_d β β j) (fixIndex : ∀ i, M.mem i β → Rd_entry_d i i j)
    (hP : M.mem P X) (power : Source_d X μ P) (he : M.mem e X)
    (fn : Fn0_d β P e) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e β P) :
    M.mem P Y ∧ Source_d Y μ P ∧ Rd_entry_d P P j ∧
      (∀ C, M.mem C P → Rd_entry_d C C j) ∧
      (∀ C, M.MemberSubset C μ → (M.mem C Y ↔ M.mem C X)) := by
  obtain_dep ⟨Q, hQ, jPQ⟩ := map.1.1.2.2 P hP
  obtain_dep ⟨g, _, jeg⟩ := map.1.1.2.2 e he
  have powerQ := map.power_l Z hω tx ty mx my fixBase jPQ power
  have imageFn := (map.function_l Z hω tx ty mx my fixLength jPQ jeg).mp fn
  let φ : Formula 1 3 := .forallMem (.bound 1)
    (.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (A f : M.Domain) : Env M 3 :=
    ⟨Fin.cases f (Fin.cases A (fun _ => β)), fun _ => β⟩
  have read A f : Formula.satisfies (ρ A f) φ ↔
      ∀ y, M.mem y A → ∃ i, M.mem i β ∧ Rd_entry_d i y f := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ρ P e) (ρ Q g)
    (Fin.cases jeg (Fin.cases jPQ (fun _ => fixLength)))
  have ontoQ := (read Q g).mp (transfer.mp ((read P e).mpr onto))
  have fixed C (hC : M.mem C P) : Rd_entry_d C C j := by
    obtain_dep ⟨hCX, sub⟩ := (power C).mp hC
    exact map.fixed_subset_l Z hω tx ty mx my fixBase fixMember hCX sub
  have preimage C (hC : M.mem C Q) : M.mem C P := by
    obtain_dep ⟨i, hi, iC⟩ := ontoQ C hC
    obtain_dep ⟨B, hB, iB⟩ := fn.2.1 i hi
    have imageEntry := (map.entry_l Z hω tx ty mx my (fixIndex i hi) (fixed B hB) jeg).mp iB
    have same := (fn0_function_l (ZF.modelsKP Z) imageFn).1.2 i B C imageEntry iC
    exact same ▸ hB
  have eq : P = Q := Z.1.eq_of_same_members P Q fun C =>
    ⟨fun hC => (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my (fixed C hC) jPQ).mp hC, preimage C⟩
  subst Q
  refine ⟨hQ, powerQ, jPQ, fixed, fun C sub => ⟨?_, ?_⟩⟩
  · intro hCY
    exact ((power C).mp ((powerQ C).mpr ⟨hCY, sub⟩)).1
  · intro hCX
    exact ((powerQ C).mp ((power C).mpr ⟨hCX, sub⟩)).1

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从低于实际比较临界点的原根幂集编号，返回拥有者中构造的短扩张子行成员码。 -/
theoremₛ js_cover_owner_short_extender_code_return_of_power_numbering_l
    {ω κ K O R L F μ n a θ B H T g W S c d j β A b χ χ' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (tw : M.TransitiveSet W) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (hωμ : M.MemberSubset ω μ)
    (hTO : M.mem T O) (hgO : M.mem g O) (idxT : Sc_index_d μ T g) :
    ∃ C e D, M.mem C W ∧ M.mem C O ∧ Rd_entry_d C C j ∧
      M.mem e O ∧ M.mem D O ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ ∧ M.MemberSubset C μ ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ p s t U, M.mem p D ∧ KPair_d M p s t ∧ M.mem s H ∧ M.mem t T ∧
          Rd_entry_d s U F ∧ M.mem t U ∧ Rd_entry_d p i e := by
  obtain_dep ⟨_, _, _, fixed, agreeing⟩ := compare.enumerated_power_fixed_l Z owner.omega
    tw owner.transitive rootModel ownerModel
    (critical.fixed μ hμχ) (fun x hx => critical.fixed x (critical.ordinal.transitive μ hμχ x hx))
    (critical.fixed β hβχ) (fun i hi => critical.fixed i (critical.ordinal.transitive β hβχ i hi))
    hAW power hbW (fn0_of_function_l (ZF.modelsKP Z) number) onto
  obtain_dep ⟨C, e, D, hCO, heO, hDO, product, injective, sub, decode⟩ :=
    js_cover_owner_short_extender_code_l Z owner locality hn support succ cut space
      hBO hHO hμL (critical.ordinal.mem hμχ) hωμ hTO hgO idxT
  have hCW := (agreeing C sub).mp hCO
  exact ⟨C, e, D, hCW, hCO, fixed C ((power C).mpr ⟨hCW, sub⟩),
    heO, hDO, product, injective, sub, decode⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
