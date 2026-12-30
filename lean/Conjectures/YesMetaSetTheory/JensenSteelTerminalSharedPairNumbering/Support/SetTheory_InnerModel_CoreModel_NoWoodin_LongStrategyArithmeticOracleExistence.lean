import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyArithmeticRealAddress


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal
open Logic FirstOrder Logic.Arithmetic
open YesMetaZFC.Model.Arithmetic.PrimitiveRecursive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- An explicit standard-copy hypothesis for the source omega.  This is not a
consequence of being a `Structure` modeling ZF. -/
structure Ara_omega_standard_d (ω : M.Domain) : Prop where
  numeral_onto : ∀ i, M.mem i ω → ∃ n, Num_d n i

/-- The empty environment used by a closed binary source formula. -/
def ara_empty_env_l (ω : M.Domain) : Env M 0 :=
  ⟨Fin.elim0, fun _ => ω⟩

/-- The outstanding arithmetic interpretation, stated only as a closed source
formula and its finite numeral readback.  No object pairing graph is assumed. -/
structure Ara_pairing_interpretation_d (ω : M.Domain) where
  formula : BinarySchema 0
  delta0 : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 formula.code.erase
  read : ∀ m n i j p k, Num_d m i → Num_d n j → KPair_d M p i j →
    (formula.denote (ara_empty_env_l ω) p k ↔
      YesMetaZFC.Model.Arithmetic.Pairing.graph_l
        (ℳ := YesMetaZFC.Model.Arithmetic.standard_m) m n (ara_pair_l m n) ∧
      Num_d (ara_pair_l m n) k)

theoremₛ Ara_pairing_interpretation_d.read_numeral_l
    {ω : M.Domain} (interp : Ara_pairing_interpretation_d ω)
    {m n : Nat} {i j p k : M.Domain}
    (hm : Num_d m i) (hn : Num_d n j) (hp : KPair_d M p i j) :
    interp.formula.denote (ara_empty_env_l ω) p k ↔ Num_d (ara_pair_l m n) k := by
  constructor
  · intro h
    exact ((interp.read m n i j p k hm hn hp).mp h).2
  · intro h
    exact (interp.read m n i j p k hm hn hp).mpr ⟨ara_pair_graph_l m n, h⟩

/-- Separate the fixed arithmetic pairing formula in a transitive ZF source.
The resulting `Code` is an object of that source and has the exact fixed
square-layered pairing graph on internal omega. -/
theoremₛ ara_arithmetic_address_exists_source_l
    {ω c X R : M.Domain}
    (hω : M.IsOmega ω) (hωX : M.mem ω X)
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (std : Ara_omega_standard_d ω)
    (interp : Ara_pairing_interpretation_d ω) :
    ∃ W Code, Ara_arithmetic_address_d Z ω W Code ∧ M.mem W X ∧ M.mem Code X := by
  obtain_dep ⟨W, hW, square⟩ :=
    (theory.algebra_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hX hm).product ω ω hωX hωX
  let ρ : Env M 0 := ara_empty_env_l ω
  obtain_dep ⟨Code, hCode, rel, spec⟩ :=
    sc_relation_source_l Z hω hX hm theory interp.formula interp.delta0 ρ
      (fun i => Fin.elim0 i) hW hωX
  have pair_graph : ∀ i j p k, M.mem i ω → M.mem j ω → (kp_pair_l (ZF.modelsKP Z)).Codes p i j →
      (Rd_entry_d p k Code ↔
        ∃ m n, Num_d m i ∧ Num_d n j ∧ Num_d (ara_pair_l m n) k) := by
    intro i j p k hi hj hp
    constructor
    · intro hpk
      obtain_dep ⟨hpW, hkω, hformula⟩ := (spec p k).mp hpk
      obtain_dep ⟨m, hm⟩ := std.numeral_onto i hi
      obtain_dep ⟨n, hn⟩ := std.numeral_onto j hj
      exact ⟨m, n, hm, hn, (interp.read_numeral_l hm hn hp).mp hformula⟩
    · rintro ⟨m, n, hm, hn, hk⟩
      apply (spec p k).mpr
      refine ⟨(square p).mpr ⟨i, hi, j, hj, hp⟩,
        num_mem_l Z.1 hω hk, ?_⟩
      exact (interp.read_numeral_l hm hn hp).mpr hk
  have code_domain : ∀ p k, Rd_entry_d p k Code →
      ∃ i j, M.mem i ω ∧ M.mem j ω ∧ (kp_pair_l (ZF.modelsKP Z)).Codes p i j := by
    intro p k hpk
    obtain_dep ⟨hpW, hkω, hformula⟩ := (spec p k).mp hpk
    obtain_dep ⟨i, hi, j, hj, hp⟩ := (square p).mp hpW
    exact ⟨i, j, hi, hj, hp⟩
  have functional : ∀ p k l, Rd_entry_d p k Code → Rd_entry_d p l Code → k = l := by
    intro p k l hpk hpl
    obtain_dep ⟨hpW, hkω, hformulaK⟩ := (spec p k).mp hpk
    obtain_dep ⟨hpW', hlω, hformulaL⟩ := (spec p l).mp hpl
    obtain_dep ⟨i, hi, j, hj, hp⟩ := (square p).mp hpW
    obtain_dep ⟨m, hm⟩ := std.numeral_onto i hi
    obtain_dep ⟨n, hn⟩ := std.numeral_onto j hj
    exact num_unique_l Z.1
      ((interp.read_numeral_l hm hn hp).mp hformulaK)
      ((interp.read_numeral_l hm hn hp).mp hformulaL)
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) W Code := by
    intro p
    constructor
    · intro hp
      obtain_dep ⟨i, hi, j, hj, hpair⟩ := (square p).mp hp
      obtain_dep ⟨m, hm⟩ := std.numeral_onto i hi
      obtain_dep ⟨n, hn⟩ := std.numeral_onto j hj
      obtain_dep ⟨k, hk⟩ := num_exists_l (ZF.modelsKP Z) (ara_pair_l m n)
      refine ⟨k, (spec p k).mpr ⟨hp, num_mem_l Z.1 hω hk, ?_⟩⟩
      exact (interp.read_numeral_l hm hn hpair).mpr hk
    · rintro ⟨k, hpk⟩
      exact ((spec p k).mp hpk).1
  have total : ∀ p, M.mem p W → ∃ k, M.mem k ω ∧ Rd_entry_d p k Code :=
    fun p hp => by
      obtain_dep ⟨k, edge⟩ := (domain p).mp hp
      exact ⟨k, ((spec p k).mp edge).2.1, edge⟩
  have function_from : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Code W ω :=
    ⟨⟨rel, functional⟩, domain, total⟩
  have injective : ∀ p q k, Rd_entry_d p k Code → Rd_entry_d q k Code → p = q := by
    intro p q k hpk hqk
    obtain_dep ⟨hpW, hkω, hformulaP⟩ := (spec p k).mp hpk
    obtain_dep ⟨hqW, hkω', hformulaQ⟩ := (spec q k).mp hqk
    obtain_dep ⟨i, hi, j, hj, hp⟩ := (square p).mp hpW
    obtain_dep ⟨i', hi', j', hj', hq⟩ := (square q).mp hqW
    obtain_dep ⟨m, hm⟩ := std.numeral_onto i hi
    obtain_dep ⟨n, hn⟩ := std.numeral_onto j hj
    obtain_dep ⟨m', hm'⟩ := std.numeral_onto i' hi'
    obtain_dep ⟨n', hn'⟩ := std.numeral_onto j' hj'
    have hkm : Num_d (ara_pair_l m n) k :=
      (interp.read_numeral_l hm hn hp).mp hformulaP
    have hkm' : Num_d (ara_pair_l m' n') k :=
      (interp.read_numeral_l hm' hn' hq).mp hformulaQ
    obtain ⟨rfl, rfl⟩ := ara_pair_injective_l (num_injective_l (ZF.modelsKP Z) hkm hkm')
    have hiEq : i = i' := num_unique_l Z.1 hm hm'
    have hjEq : j = j' := num_unique_l Z.1 hn hn'
    have hq' : KPair_d M q i j := by
      simpa only [hiEq, hjEq] using hq
    exact kpair_unique_l M Z.1 hp hq'
  let oracle : Ara_arithmetic_address_d Z ω W Code :=
    ⟨⟨square, ⟨function_from, injective⟩⟩, std.numeral_onto, code_domain, pair_graph⟩
  exact ⟨W, Code, oracle, hW, hCode⟩

/-- Actual consumer of the source-produced fixed-pairing oracle. -/
theoremₛ ara_tree_real_exists_from_source_l
    {ω c X R U H T Q G E : M.Domain}
    (hω : M.IsOmega ω) (hωX : M.mem ω X)
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (std : Ara_omega_standard_d ω)
    (interp : Ara_pairing_interpretation_d ω)
    (e : Fn0_d ω U E)
    (onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E) :
    ∃ W Code C tag,
      Ara_tree_real_d Z ω U H T Q G E W Code C tag ∧ M.mem W X ∧ M.mem Code X := by
  obtain_dep ⟨W, Code, oracle, hW, hCode⟩ :=
    ara_arithmetic_address_exists_source_l Z hω hωX hX hm theory std interp
  obtain_dep ⟨C, tag, real⟩ := ara_tree_real_exists_l Z hω e onto oracle
  exact ⟨W, Code, C, tag, real, hW, hCode⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
