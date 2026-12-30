import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapCompositeSkolemSyntax

/-! # Mitchell 项的函数性公式分支

用真实选择图、有限参数图和原内部公式的编译证书读回项值。原标签的坐标来自
原参数图。旧壳中的程序另行在布局指定的坐标上编译同一公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 候选值、实际输入和有限参数组成原式的赋值。 -/
noncomputable def js_gap_term_source_env
    {source X R : M.Domain} (hM : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    {k : Nat} (q : Fin k → M.Domain) (hq : ∀ j, M.mem (q j) X)
    (x y : M.Domain) (hx : M.mem x X) (hy : M.mem y X) :
    Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) hM.2.1) (k + 2) :=
  ⟨Fin.cases ⟨y, hy⟩ (Fin.cases ⟨x, hx⟩ (fun j => ⟨q j, hq j⟩)), fun _ => ⟨y, hy⟩⟩

/-- 原标签及其有限依赖的实际读法。源参数坐标是 `coords` 的后继，
旧壳参数坐标由 `d` 的实际图行给出。 -/
structure Js_gap_functional_term_matrix_d
    (ω source X R T term d : M.Domain) (hM : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  arity : Nat
  q : Fin arity → M.Domain
  hq : ∀ j, M.mem (q j) X
  coords : Fin arity → M.Domain
  shifted : Fin arity → M.Domain
  shiftedSucc : ∀ j, M.SuccessorOf (shifted j) (coords j)
  paramRow : ∀ j, Rd_entry_d (coords j) (q j) d
  formula : Formula 1 (arity + 2)
  closed : formula.FreeClosed
  length : M.Domain
  zero : M.Domain
  lengthω : M.mem length ω
  zeroEmpty : ∀ x, ¬ M.mem x zero
  graph : M.Domain → M.Domain
  graphFn : ∀ x, M.mem x X → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (graph x) length X
  graphRows : ∀ x, M.mem x X → ∀ i z, Rd_entry_d i z (graph x) ↔
    (i = zero ∧ z = x) ∨ ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j z d
  termMem : M.mem term T
  code : M.Domain
  outputIndex : M.Domain
  outputω : M.mem outputIndex ω
  zeroFresh : zero ≠ outputIndex
  paramFresh : ∀ j, shifted j ≠ outputIndex
  label : KPair_d M term code outputIndex
  compiled : ∃ len F root, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code len F root ∧
    Scompile_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω len F root (Fin.cases outputIndex (Fin.cases zero shifted)) formula
  total : ∀ x (hx : M.mem x X), ∃ y, ∃ hy : M.mem y X,
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM q hq x y hx hy) formula
  unique : ∀ x y z (hx : M.mem x X) (hy : M.mem y X) (hz : M.mem z X),
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM q hq x y hx hy) formula →
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM q hq x z hx hz) formula → y = z

/-- 填充原参数图并更新原标签的输出位，得到原式的见证语义。 -/
theoremₛ js_gap_functional_term_source_read_l
    {ω source X R u C S T₀ D₀ K term d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u matrix.code matrix.outputIndex (matrix.graph x) y ↔
      Definitional.Semantics.satisfies Semantics.interpretation
        (js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy) matrix.formula := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have graphFn := matrix.graphFn x hx
  obtain_dep ⟨f, hFill, hf⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) graphFn skolem.point
  obtain_dep ⟨g, hUpdate, hg⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hf matrix.outputω hy
  have hgE : M.mem g E := (hE g).mpr hg
  obtain_dep ⟨len, F, root, hCode, hcompile⟩ := matrix.compiled
  have fillRow {i z : M.Domain} (row : Rd_entry_d i z (matrix.graph x))
      (fresh : i ≠ matrix.outputIndex) : Rd_entry_d i z g := by
    have hi := graphFn.input_mem_of_pairMember row
    have hiω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive matrix.length matrix.lengthω i hi
    exact (hUpdate.2 i z).mpr (Or.inr ⟨fresh, (hFill.2 i z).mpr ⟨hiω, Or.inl ⟨hi, row⟩⟩⟩)
  let v : Fin (matrix.arity + 2) → M.Domain := Fin.cases matrix.outputIndex (Fin.cases matrix.zero matrix.shifted)
  let ρ := js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy
  have hρ : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (v i) (ρ.bound i).val g := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact (hUpdate.2 matrix.outputIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact fillRow ((matrix.graphRows x hx matrix.zero x).mpr (Or.inl ⟨rfl, rfl⟩))
        matrix.zeroFresh
    · exact fillRow ((matrix.graphRows x hx (matrix.shifted k) (matrix.q k)).mpr
        (Or.inr ⟨matrix.coords k, matrix.shiftedSucc k, matrix.paramRow k⟩)) (matrix.paramFresh k)
  exact (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 matrix.lengthω graphFn hFill hUpdate).trans
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel hCode hE).trans
      (hcompile X R sourceModel.2.1 E hE g hgE ρ hρ))

/-- 图的选值正是原式的唯一见证。原图的空分支由公式的总性排除。 -/
theoremₛ js_gap_functional_term_row_iff_l
    {ω source X R u C S T₀ D₀ K T term d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    (termMem : M.mem term T)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    (∃ p, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d y p) ↔
      Definitional.Semantics.satisfies Semantics.interpretation
        (js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy) matrix.formula := by
  have graphFn := matrix.graphFn x hx
  have read := fun (z : M.Domain) (hz : M.mem z X) =>
    js_gap_functional_term_source_read_l V hω sourceModel skolem matrix hx hz
  obtain_dep ⟨w, hw, satW⟩ := matrix.total x hx
  have rowSat (z p : M.Domain) (hz : M.mem z X) (row : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d z p) :
      Definitional.Semantics.satisfies Semantics.interpretation
        (js_gap_term_source_env V sourceModel matrix.q matrix.hq x z hx hz) matrix.formula := by
    obtain_dep ⟨n, P, s, zero, _, hs, zeroEmpty, rows, _, pair, value⟩ := row
    have zeroEq : zero = matrix.zero := (ZFC.models_zf_l V).1.eq_of_same_members zero matrix.zero
      (fun a => ⟨fun ha => (zeroEmpty a ha).elim, fun ha => (matrix.zeroEmpty a ha).elim⟩)
    subst zero
    have graphEq : s = matrix.graph x := hs.1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 graphFn.1.1
      (fun i a => (rows i a).trans (matrix.graphRows x hx i a).symm)
    subst s
    obtain_dep ⟨a, i, t, s', ht', hp', branch⟩ := skolem.select p z value
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair hp'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M matrix.label ht'
    rcases branch with actual | ⟨absent, _⟩
    · exact (read z hz).mp actual
    · exact (absent ⟨w, hw, (read w hw).mpr satW⟩).elim
  constructor
  · rintro ⟨p, row⟩
    exact rowSat y p hy row
  · intro satY
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total term (matrix.graph x)
    have hp : M.mem p D₀ := (skolem.domain p).mpr
      ⟨term, matrix.termMem, matrix.graph x,
        (skolem.params (matrix.graph x)).mpr ⟨matrix.length, matrix.lengthω, graphFn⟩, pair⟩
    obtain_dep ⟨z, hz, value⟩ := skolem.graph.2.2 p hp
    have row : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d z p :=
      ⟨matrix.length, X, matrix.graph x, matrix.zero, matrix.lengthω, graphFn,
        matrix.zeroEmpty, matrix.graphRows x hx, termMem, pair, value⟩
    have same := matrix.unique x z y hx hz hy (rowSat z p hz row) satY
    exact ⟨p, same ▸ row⟩

/-- 将原式另外编译到旧壳坐标。候选值和输入占用两个新鲜位置，
实际依赖行经旧壳赋值与两次更新保持。 -/
theoremₛ js_gap_functional_term_output_code_l
    {ω source X R u C S T₀ D₀ K T term P d lower upper J : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    (termMem : M.mem term T) (hullSubset : M.MemberSubset J X) :
    Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper := by
  intro n _ params s bound index layout indexFresh indexω
  obtain_dep ⟨next, hNext, hBound, hrows⟩ := layout
  have boundω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive index indexω bound indexFresh
  have nBound := (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound boundω).transitive
    next hBound.predecessor_mem n hNext.predecessor_mem
  have coordsBound (j : Fin matrix.arity) : M.mem (matrix.coords j) bound :=
    (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound boundω).transitive n nBound (matrix.coords j)
      ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).input_mem_of_pairMember (matrix.paramRow j))
  obtain_dep ⟨witnessIndex, hWitness, witnessω⟩ := hω.1.2 index indexω
  obtain_dep ⟨σ, hσ, σomega⟩ := hω.1.2 witnessIndex witnessω
  have indexWitness := hWitness.predecessor_mem
  have witnessOrdinal := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex witnessω
  have coordsIndex (j : Fin matrix.arity) : M.mem (matrix.coords j) index :=
    (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) index indexω).transitive bound indexFresh
      (matrix.coords j) (coordsBound j)
  have coordsWitness (j : Fin matrix.arity) : M.mem (matrix.coords j) witnessIndex :=
    witnessOrdinal.transitive index indexWitness (matrix.coords j) (coordsIndex j)
  let v : Fin (matrix.arity + 2) → M.Domain := Fin.cases witnessIndex (Fin.cases index matrix.coords)
  have hv : ∀ i, M.mem (v i) σ := by
    intro i
    refine Fin.cases hσ.predecessor_mem (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact (hσ index).mpr (Or.inl indexWitness)
    · exact (hσ (matrix.coords k)).mpr (Or.inl (coordsWitness k))
  obtainₛ e, he := ⟪∅[M]⟫
  obtain_dep ⟨code, len, F, root, hCode, hcompile⟩ :=
    js_gap_source_compile_coordinates_l V hω matrix.formula matrix.closed v σ σomega hv e he
  refine ⟨witnessIndex, code, indexWitness, witnessω, (skolem.codes code).mpr ⟨len, F, root, hCode⟩, ?_⟩
  intro f agree hf x g hx hg y h hy hh
  have hgX := hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) indexω hx
  have hhX := hh.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX witnessω hy
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hhE : M.mem h E := (hE h).mpr hhX
  let ρ := js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy
  have fresh {a b : M.Domain} (ab : M.mem a b) : a ≠ b := by
    intro eq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b (eq ▸ ab)
  have hρ : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (v i) (ρ.bound i).val h := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact (hh.2 witnessIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
    · have xRow : Rd_entry_d index x g := (hg.2 index x).mpr (Or.inl ⟨rfl, rfl⟩)
      exact (hh.2 index x).mpr (Or.inr ⟨fresh indexWitness, xRow⟩)
    · have rowS : Rd_entry_d (matrix.coords k) (matrix.q k) s :=
        (hrows (matrix.coords k) (matrix.q k)).mpr (Or.inl (matrix.paramRow k))
      have rowF := (agree (matrix.coords k) (matrix.q k) (coordsBound k)).mp rowS
      have rowG := (hg.2 (matrix.coords k) (matrix.q k)).mpr (Or.inr ⟨fresh (coordsIndex k), rowF⟩)
      exact (hh.2 (matrix.coords k) (matrix.q k)).mpr (Or.inr ⟨fresh (coordsWitness k), rowG⟩)
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel hCode hE).trans
    ((hcompile X R sourceModel.2.1 E hE h hhE ρ hρ).trans
      (js_gap_functional_term_row_iff_l V hω sourceModel skolem matrix termMem hx hy).symm)

/-- 函数性原式接入复合旧壳的 Tarski–Vaught 见证。 -/
theoremₛ js_gap_functional_term_witness_of_tv_l
    {ω Ω source X R u C S T₀ D₀ K₀ T K ν A c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel.1)
    (termMem : M.mem term T)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (rows : ∀ p y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K)
    (hullSubset : M.MemberSubset J X)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  have code : Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K₀ term A d lower upper :=
    js_gap_functional_term_output_code_l V hω sourceModel.1 skolem matrix termMem hullSubset
  exact js_gap_composite_skolem_witness_of_tv_l V (D := D₀) hω hΩ ΩX νΩ sourceModel skolem tv rows
    hullSubset code hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
