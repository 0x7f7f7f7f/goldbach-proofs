import Conjectures.YesMetaSetTheory.JensenSteelMitchellBoundedSkolemFormula.ThickHullGapTermDefinability
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import Conjectures.YesMetaSetTheory.JensenSteelMitchellFunctionalTermValue.ThickHullGapFunctionalSkolemTermCode

theorem Conjectures.YesMetaSetTheory.JensenSteelMitchellFunctionalTermValue :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  let SourceEnv := fun {source X R : M.Domain} (hm : YesMetaZFC.SetTheory.Internal.Smdl_d I source X R)
    {k : Nat} (q : Fin k → M.Domain) (hq : ∀ j, M.mem (q j) X) (x y : M.Domain)
    (hx : M.mem x X) (hy : M.mem y X) =>
    (⟨(fun i => Fin.cases ⟨y, hy⟩ (fun j => Fin.cases ⟨x, hx⟩ (fun k => ⟨q k, hq k⟩) j) i),
      fun _ => ⟨y, hy⟩⟩ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) hm.2.1) (k+2))
  ∀ {ω source X R u C S T₀ D₀ K T term d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : YesMetaZFC.SetTheory.Internal.Smdl_d I source X R)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X u C S T₀ D₀ K)
    (arity : Nat) (q : Fin arity → M.Domain) (hq : ∀ j, M.mem (q j) X) (coords : Fin arity → M.Domain) (shifted : Fin arity → M.Domain) (shiftedSucc : ∀ j, M.SuccessorOf (shifted j) (coords j)) (paramRow : ∀ j, Row (coords j) (q j) d) (formula : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (arity + 2)) (closed : formula.FreeClosed) (length : M.Domain) (zero : M.Domain) (lengthω : M.mem length ω) (zeroEmpty : ∀ x, ¬ M.mem x zero) (graph : M.Domain → M.Domain) (graphFn : ∀ x, M.mem x X → M.IsSetFunctionFromTo I (graph x) length X) (graphRows : ∀ x, M.mem x X → ∀ i z, Row i z (graph x) ↔
    (i = zero ∧ z = x) ∨ ∃ j, M.SuccessorOf i j ∧ Row j z d) (labelMember : M.mem term T₀) (code : M.Domain) (outputIndex : M.Domain) (outputω : M.mem outputIndex ω) (zeroFresh : zero ≠ outputIndex) (paramFresh : ∀ j, shifted j ≠ outputIndex) (label : YesMetaZFC.SetTheory.KPair_d M term code outputIndex) (compiled : ∃ len F root, YesMetaZFC.SetTheory.Internal.Sformula_d I ω code len F root ∧
    YesMetaZFC.SetTheory.Internal.Scompile_d I ω len F root (Fin.cases outputIndex (Fin.cases zero shifted)) formula) (total : ∀ x (hx : M.mem x X), ∃ y, ∃ hy : M.mem y X,
    YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
      (SourceEnv sourceModel q hq x y hx hy) formula) (unique : ∀ x y z (hx : M.mem x X) (hy : M.mem y X) (hz : M.mem z X),
    YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
      (SourceEnv sourceModel q hq x y hx hy) formula →
    YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
      (SourceEnv sourceModel q hq x z hx hz) formula → y = z)
    (termMem : M.mem term T)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X),
    (∃ p, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_row_d I ω T K term x d y p) ↔
      YesMetaZFC.SetTheory.Definitional.Semantics.satisfies YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
        (SourceEnv sourceModel q hq x y hx hy) formula := by
  intro M ZC
  dsimp only
  intro ω source X R u C S T₀ D₀ K T term d hω src rule
  intro arity q hq coords shifted shiftedSucc paramRow formula closed length zero lengthω zeroEmpty graph graphFn graphRows labelMember code outputIndex outputω zeroFresh paramFresh label compiled total unique
  intro termMem x y hx hy
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_functional_term_row_iff_l ZC
    hω src rule ⟨arity, q, hq, coords, shifted, shiftedSucc, paramRow, formula, closed, length, zero, lengthω, zeroEmpty, graph, graphFn, graphRows, labelMember, code, outputIndex, outputω, zeroFresh, paramFresh, label, compiled, total, unique⟩ termMem hx hy
