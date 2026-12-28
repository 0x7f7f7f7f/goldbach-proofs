import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootBoundedWitnessCollection.CoverCountablePositiveRootMatrixMeasure
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # Actual witness codes and bounded witness rows

The canonical assignment for a compiled formula has only finitely many parameter
slots.  Restricting that same assignment to a finite initial segment of `ω`
therefore gives an actual finite function in the target source.  Two source
unions envelope its coordinates, giving a bound for every parameter, including
both coordinates of a transported matrix witness.  This file proves that row
bound and strengthens the existing positive degree witness transport without
asserting a common pool in the rudimentary closure layer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The same compiled assignment also has a finite parameter compression in any
transitive target carrier with the source algebra.  This version does not need a
second source theory for a predicate expansion. -/
theoremₛ source_compile_assignment_value_bound_l
    {ω c Y R : M.Domain}
    (hω : M.IsOmega ω) (hY : M.TransitiveSet Y)
    (algebra : Sc_algebra_d Y) (hωY : M.mem ω Y)
    {d : Nat} {φ : Formula 1 d}
    {code n F k : M.Domain} {v : Fin d → M.Domain}
    (hcode : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω code n F k)
    (hv : ∀ i, Num_d i.val (v i))
    (hcompile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω n F k v φ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c Y R)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) d)
    (hρ : ∀ i, M.mem (ρ.bound i).val Y) :
    ∃ (E z f g B q : M.Domain),
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω Y ∧ M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
      M.mem f E ∧ (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c code f ↔ Formula.satisfies ρ φ) ∧
      M.mem q ω ∧ M.mem g Y ∧ Fn0_d q Y g ∧ M.mem B Y ∧
      (∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (ρ.bound i).val g) ∧
      ∀ i, M.mem (ρ.bound i).val B := by
  obtain_dep ⟨E, hE, _⟩ := senv_space_l (kp_pair_l (ZF.modelsKP Z)) Z ω model.2.1
  have hinj : Function.Injective v := by
    intro i j hij
    have hj : Num_d j.val (v i) := hij.symm ▸ hv j
    exact Fin.ext (num_injective_l (ZF.modelsKP Z) (hv i) hj)
  have hvω : ∀ i, M.mem (v i) ω := fun i => num_mem_l (ZF.modelsKP Z).1 hω (hv i)
  obtain_dep ⟨f, hf, hparams⟩ := senv_params_l (kp_pair_l (ZF.modelsKP Z)) Z hE model.2.1 v
    (fun i => (ρ.bound i).val) hinj hvω hρ
  obtain ⟨q, hqnum⟩ := num_exists_l (ZF.modelsKP Z) d
  have hqω : M.mem q ω := num_mem_l (ZF.modelsKP Z).1 hω hqnum
  have hvq (i : Fin d) : M.mem (v i) q := num_lt_l (ZF.modelsKP Z).1 (hv i) hqnum i.isLt
  have hfFn : Fn0_d ω Y f := fn0_of_function_l (ZF.modelsKP Z) ((hE f).mp hf)
  obtain_dep ⟨g, hg⟩ := res0_exists_l (ZF.modelsKP Z) f q Y
  have hrestrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g f q := res0_restriction_l (ZF.modelsKP Z) hfFn hg
  have sub : M.MemberSubset q ω := hω.transitive (ZF.modelsKP Z) q hqω
  have hgfun := hrestrict.isSetFunctionFromTo ((hE f).mp hf) sub
  have hgFn : Fn0_d q Y g := fn0_of_function_l (ZF.modelsKP Z) hgfun
  have hgY : M.mem g Y := sc_finite_function_l (ZF.modelsKP Z) hω hY algebra.pair algebra.union
    hωY (fun _ h => h) hqω hgFn
  obtain_dep ⟨B, hB, hbound⟩ := algebra.envelope_l hgY
  obtain ⟨z, hz⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hω hcode
  refine ⟨E, z, f, g, B, q, hE, sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hω hz, hz, hf,
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z).1 model hcode hE).trans
      (hcompile Y R model.2.1 E hE f hf ρ hparams),
    hqω, hgY, hgFn, hB, ?_, ?_⟩
  · intro i
    exact (hrestrict.2 (v i) (ρ.bound i).val).mpr ⟨hvq i, hparams i⟩
  · intro i
    exact (hbound (v i) (ρ.bound i).val
      ((hrestrict.2 (v i) (ρ.bound i).val).mpr ⟨hvq i, hparams i⟩)).2

/-- Canonical compilation and satisfaction together with a finite target row
bound obtained by compressing the parameters of that same assignment. -/
theoremₛ source_assignment_value_bound_l
    {ω c Y R : M.Domain}
    (hω : M.IsOmega ω) (hY : M.TransitiveSet Y)
    (algebra : Sc_algebra_d Y) (hωY : M.mem ω Y)
    {d : Nat} {φ : Formula 1 d} (hclosed : φ.FreeClosed)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c Y R)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) d)
    (hρ : ∀ i, M.mem (ρ.bound i).val Y) :
    ∃ (code z f g B q : M.Domain),
      M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
      (∃ E, M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω Y ∧ M.mem f E) ∧
      (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c code f ↔ Formula.satisfies ρ φ) ∧
      M.mem q ω ∧ M.mem g Y ∧ Fn0_d q Y g ∧ M.mem B Y ∧
      ∀ i, M.mem (ρ.bound i).val B := by
  obtain_dep ⟨code, n, F, k, v, hcode, hv, hcompile⟩ :=
    source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hω φ hclosed
  obtain_dep ⟨E, z, f, g, B, q, hE, hzω, hz, hf, hsat, hqω, hgY, hgFn,
      hB, _, hbounds⟩ :=
    source_compile_assignment_value_bound_l Z hω hY algebra hωY hcode hv hcompile
      model ρ hρ
  exact ⟨code, z, f, g, B, q, hzω, hz, ⟨E, hE, hf⟩, hsat, hqω, hgY,
    hgFn, hB, hbounds⟩

/-- The positive reduct witness transport, strengthened by an actual target
source row bound.  For every true row, the bound contains the transported
second coordinate, the first coordinate, and every target parameter. -/
theoremₛ js_cover_positive_degree_reduct_witness_row_bound_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) H C A B) (pred' : Spred_d (kp_pair_l (ZF.modelsKP Z)) H' C' A' B')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α H C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω H C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO' O' V')
    (mo : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mo' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ) (κfixed : Rd_entry_d κ κ σ)
    (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (agree : Ea_agree_d ω κ C O) (agree' : Ea_agree_d ω κ C' O')
    (family : Em_source_d ω κ L O F) (family' : Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) (support : Ei_d ω L a)
    (supportFn : Fn0_d n L a)
    {m : Nat} {ψ : Formula 1 (m + 2)}
    (hψ : Pr_sigma1_d ψ) (cψ : ψ.FreeClosed)
    (cφ : (Definitional.Formula.existsE ψ).FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ)) ∧
      ∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f g B q : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) ψ ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) ψ ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
          M.mem q ω ∧ M.mem g C' ∧ Fn0_d q C' g ∧ M.mem B C' ∧
          M.mem w' B ∧ M.mem x B ∧ ∀ j, M.mem (η'.bound j).val B := by
  obtain_dep ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, witness⟩ :=
    js_cover_positive_degree_reduct_witness_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn hψ cψ cφ
      η η' parameters
  refine ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, ?_⟩
  intro x hxT
  obtain_dep ⟨hxD, hxY, hxC, w, hw, w', hw', _, _, _, _, hww', sourceMatrix,
    targetMatrix, _⟩ := witness x hxT
  let ρ := (η'.push ⟨x, dC' x hxD⟩).push ⟨w', hw'⟩
  have hρ : ∀ i, M.mem (ρ.bound i).val C' := fun i => (ρ.bound i).property
  obtain_dep ⟨code, z, f, g, B, q, hz, hnum, ⟨E, hE, hf⟩, hsat, hqω,
      hgC', hgFn, hBC', hbounds⟩ :=
    source_assignment_value_bound_l Z target.omega target.transitive (target.algebra_l (ZF.modelsKP Z))
      target.omega_mem cψ pred'.1 ρ hρ
  refine ⟨hxD, hxY, hxC, w, hw, w', hw', code, z, E, f, g, B, q, hww', sourceMatrix,
    targetMatrix, hz, hnum, (hE f).mp hf, hf, hE, hsat.mpr targetMatrix, hqω, hgC', hgFn,
    hBC', hbounds 0, hbounds 1, ?_⟩
  intro i
  exact hbounds i.succ.succ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
