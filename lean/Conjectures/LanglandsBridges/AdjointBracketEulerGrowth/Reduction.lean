import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Eigenparts

/-! The positive-dimensional reduction in Jihao Liu, liuxiv:2612.0205v1,
    Theorem 37.1. We only compare dimensions of bracket spans after moving
    the common fixed tensors into the weight-zero space. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG
open Monodromy

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem reduce_fixed [IsAlgClosed K] (hf : Model K f) (H : GroupSet K)
    (hr : ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U)
    (hinf : H.Infinite) (ht : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, a.2 ^ n = 1) :
    ∃ (δ : Direction) (S : Alg K →ₐ[K] Alg K), Scales δ hf S ∧
      ∀ n, residue (fun z => S z = z) n ≤ residue (fixed H) n := by
  let _ := Module.Finite.of_basis (rootBasis hf)
  obtain ⟨Y,D,hY,h⟩ := not_all_nilpotent hr hinf ht
  obtain ⟨y,hy,hs,hn,hc⟩ := internal Y h.bracket hY
  obtain ⟨g,v,hv,he⟩ := put_in_cartan hf y hy hs
  obtain ⟨δ,hδ⟩ := integral_projection v hv
  obtain ⟨d,_,hd⟩ := has_torus δ hf
  refine ⟨δ,auto d,hd,residue_le g (fun z hz => torus_fixed h ?_ hδ hz)⟩
  intro x
  have hx : letter K x = ∑ a, (rootBasis hf).repr (g x) a •
      letter K (g.symm (rootVec hf a)) := by
    have hh := congrArg (auto g.symm) (letter_expand hf (g x))
    simpa only [map_sum,map_smul,auto_letter,g.symm_apply_apply] using hh
  rw [hx]
  refine Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨wtL a,gen_letter h hn hc (pulled_root hf he a),?_⟩))
  rw [auto_letter,g.apply_symm_apply]
  exact hd.2 _ _ _ (letter_part hf a)

end ABEG
