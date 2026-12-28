import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableCoordinates
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestReflection

/-! # §5.22 的带真值测试行

给定两套反射对应的参数，按上侧坐标处的真值选择有界公式或其否定。
将生成的测试加到原可数列的保留位置，统一回拉整个可数列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_countable_signed_formula_test_l
    {ω N V V₀ P P' π D D' a : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (power : M.IsPowerSetOf V V₀)
    (domainImage : Rd_entry_d D D' π) (aD' : M.mem a D')
    {n : Nat} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (params : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) π) :
    ∃ T T', Rd_entry_d T T' π ∧ M.mem a T' ∧
      ∀ r, M.mem r T ↔ M.mem r D ∧ (φ.toUnarySchema.denote ρ r ↔ φ.toUnarySchema.denote η a) := by
  classical
  by_cases yes : φ.toUnarySchema.denote η a
  · obtain_dep ⟨T, T', edge, source, target⟩ := js_cover_countable_separate_l Z hw tN tV
      emb power domainImage φ ρ η params
    exact ⟨T, T', edge, (target a).mpr ⟨aD', yes⟩, fun r =>
      (source r).trans (and_congr_right fun _ => ⟨fun p => ⟨fun _ => yes, fun _ => p⟩, fun p => p.mpr yes⟩)⟩
  · let ψ : Delta0UnarySchema n := { code := .neg φ.code, delta0 := .neg φ.delta0 }
    have neg (e : Env M n) r : ψ.toUnarySchema.denote e r ↔ ¬ φ.toUnarySchema.denote e r := by
      rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
      exact Formula.satisfies_neg_iff ..
    obtain_dep ⟨T, T', edge, source, target⟩ := js_cover_countable_separate_l Z hw tN tV
      emb power domainImage ψ ρ η params
    refine ⟨T, T', edge, (target a).mpr ⟨aD', (neg η a).mpr yes⟩, fun r => ?_⟩
    exact (source r).trans (and_congr_right fun _ => (neg ρ r).trans
      ⟨fun no => ⟨fun p => (no p).elim, fun p => (yes p).elim⟩, fun h p => yes (h.mp p)⟩)

/-- 在保留位置实际插入任意指定有界公式的测试，并在统一回拉的坐标上兑现相同真值。
    其余位置保持原支撑和测试，并由同一个坐标函数实现。 -/
theoremₛ js_cover_countable_left_formula_row_l
    {ω N V V₀ P P' π K K' L S C A B i a D D' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → Rd_entry_d j j π)
    (imageK : Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, Fn0_d ω L f → M.mem f V)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (aF : Fn0_d ω S A) (bF : Fn0_d ω C B)
    (hits : ∀ j u T, Rd_entry_d j u A → Rd_entry_d j T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem u T')
    (slot : M.mem i ω) (aS : M.mem a S)
    (power : M.IsPowerSetOf V V₀) (domainImage : Rd_entry_d D D' π) (aD' : M.mem a D')
    {n : Nat} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (params : ∀ j, Rd_entry_d (ρ.bound j) (η.bound j) π) :
    ∃ A' B' T f g r, Fn0_d ω S A' ∧ Fn0_d ω N B' ∧ Rd_entry_d i a A' ∧ Rd_entry_d i T B' ∧
      (∀ j u, j ≠ i → (Rd_entry_d j u A' ↔ Rd_entry_d j u A)) ∧
      (∀ j U, j ≠ i → (Rd_entry_d j U B' ↔ Rd_entry_d j U B)) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ j u U, Rd_entry_d j u A' → Rd_entry_d j U B' →
        ∃ s, M.mem s U ∧ Ec_eval_d ω K L f g u s) ∧
      Ec_eval_d ω K L f g a r ∧ M.mem r D ∧
      (φ.toUnarySchema.denote ρ r ↔ φ.toUnarySchema.denote η a) := by
  obtain_dep ⟨T, T', imageT, seed, read⟩ :=
    js_cover_countable_signed_formula_test_l Z hw tN tV emb power domainImage aD' φ ρ η params
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have bN : Fn0_d ω N B := bF.retarget_l fun j U jU => by
    obtain_dep ⟨u, _, ju⟩ := aF.2.1 j (bF.bound_l jU).1
    obtain_dep ⟨_, edge, _⟩ := hits j u U ju jU
    exact map.input_mem_of_pairMember edge
  obtain_dep ⟨A', updA, graphA⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fn0_function_l (ZF.modelsKP Z) aF) slot aS
  obtain_dep ⟨B', updB, graphB⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fn0_function_l (ZF.modelsKP Z) bN) slot
    (map.input_mem_of_pairMember imageT)
  have ia : Rd_entry_d i a A' := (updA.2 i a).mpr (Or.inl ⟨rfl, rfl⟩)
  have iT : Rd_entry_d i T B' := (updB.2 i T).mpr (Or.inl ⟨rfl, rfl⟩)
  have keepA j u (old : j ≠ i) : Rd_entry_d j u A' ↔ Rd_entry_d j u A :=
    (updA.2 j u).trans ⟨fun row => row.elim (fun h => (old h.1).elim) And.right,
      fun row => Or.inr ⟨old, row⟩⟩
  have keepB j U (old : j ≠ i) : Rd_entry_d j U B' ↔ Rd_entry_d j U B :=
    (updB.2 j U).trans ⟨fun row => row.elim (fun h => (old h.1).elim) And.right,
      fun row => Or.inr ⟨old, row⟩⟩
  have hits' j u U (ju : Rd_entry_d j u A') (jU : Rd_entry_d j U B') :
      ∃ U', Rd_entry_d U U' π ∧ M.mem u U' := by
    by_cases eq : j = i
    · subst j
      have eqA := graphA.1.2 i u a ju ia
      have eqB := graphB.1.2 i U T jU iT
      subst u U
      exact ⟨T', imageT, seed⟩
    · exact hits j u U ((keepA j u eq).mp ju) ((keepB j U eq).mp jU)
  have aF' := fn0_of_function_l (ZF.modelsKP Z) graphA
  have bF' := fn0_of_function_l (ZF.modelsKP Z) graphB
  obtain_dep ⟨f, g, ff, gN, fg, _, _, realizes⟩ :=
    js_cover_countable_coordinates_l Z hw tN tV emb rud closed fixedω fixed imageK ωL upper
      capture supports aF' bF' hits'
  obtain_dep ⟨r, rT, eval⟩ := realizes i a T ia iT
  obtain ⟨rD, same⟩ := (read r).mp rT
  exact ⟨A', B', T, f, g, r, aF', bF', ia, iT, keepA, keepB, ff, gN, fg, realizes, eval, rD, same⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
