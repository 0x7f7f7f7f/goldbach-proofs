import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice.CoverEarlyRootCanonicalRepresentativeRows
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # Claim 5.23：有界的规范选择图产生源商名字

在较早模型内统一化原规范选值的有界读法。所得函数属于原载体，
于是可在实际有限支撑上形成商代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- An internal bounded reading of the canonical Skolem values on one
support gives an actual name in the earlier model and its quotient value. -/
theoremₛ js_early_skolem_value_of_bounded_choice_l
    {ω κ ℓ X R c A L u a i F J O B A₀ p T S q C W n v D U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (family : Em_source_d ω κ ℓ X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O B A₀ p T S)
    (limit : Di_limit_d A₀ p T S q C W)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    (bounded : Formula.IsDelta0 φ.code.erase) (params : ∀ j, M.mem (ρ.bound j) X)
    (read : ∀ s x, M.mem s D → M.mem x X →
      (φ.denote ρ s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x))
    (total : ∀ s, M.mem s D →
      ∃ x, M.mem x U ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) :
    ∃ H, M.mem H C ∧ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u q H := by
  have tr := source.transitive
  have totalRead : ∀ s, M.mem s D → ∃ x, M.mem x U ∧ φ.denote ρ s x := by
    intro s hs
    obtain_dep ⟨x, hx, vx⟩ := total s hs
    exact ⟨x, hx, (read s x hs (tr U hU x hx)).mpr vx⟩
  obtain_dep ⟨f, hfX, ff, valid⟩ :=
    sc_uniform_source_l Z source.omega tr model theory φ bounded ρ params hD hU totalRead
  have function := fn0_function_l (ZF.modelsKP Z) ff
  have graph : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u a i f := by
    refine ⟨ff.mono_target_l (tr U hU), fun s x => ⟨?_, ?_⟩⟩
    · intro entry
      have ⟨hs, hx⟩ := ff.bound_l entry
      have hxX := tr U hU x hx
      exact ⟨hs, hxX, (read s x hs hxX).mp (valid s x entry)⟩
    · rintro ⟨hs, hx, vx⟩
      obtain_dep ⟨y, hy, sy⟩ := function.2.2 s hs
      have vy := (read s y hs (tr U hU y hy)).mp (valid s y sy)
      exact (Ra_sw_val_d.unique_l vy vx order) ▸ sy
  obtain_dep ⟨H, hHC, rep⟩ := ep_repr_exists_l Z family system limit vJ vf space hfX graph.1
  exact ⟨H, hHC, n, hn, D, v, f, a, ha, i, hi, vf, space, graph, rep⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
