import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Matrix
import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Density

namespace FlagGrowth

open Module Submodule

variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] {d D : ℕ}

def groupAlt (ρ : Γ → End k V) (x : Fin d → Γ) (y : Fin (d+1) → Γ) : End k V :=
  altSum (fun i => ρ (x i)) (fun i => ρ (y i))

-- 分两组作多线性展开，落在真正的群元素给出的交错算子的张成中。
theorem inSpan (ρ : Γ → End k V) (total : ∀ T, T ∈ span k (Set.range ρ))
    (X : Fin d → End k V) (Y : Fin (d+1) → End k V) :
    altSum X Y ∈ span k (Set.range fun z : (Fin d → Γ) × (Fin (d+1) → Γ) =>
      groupAlt ρ z.1 z.2) := by
  obtain ⟨F, hF⟩ := linearX Y
  rw [← hF X]
  refine spanEval ρ total _ F (fun x => ?_) X
  rw [hF]
  obtain ⟨G, hG⟩ := linearY (fun i => ρ (x i))
  rw [← hG Y]
  refine spanEval ρ total _ G (fun y => ?_) Y
  rw [hG]
  exact subset_span ⟨(x, y), rfl⟩

-- 把非零幂等元保留在左端。若所有可能的下一项都给零，插入幂等元也会给零。
theorem productOfSpan {I : Type} (A : I → End k V) (E : End k V)
    (nz : E ≠ 0) (idem : E * E = E) (hE : E ∈ span k (Set.range A)) (b : ℕ) :
    ∃ z : Fin b → I, E * (List.ofFn (fun i => A (z i))).prod ≠ 0 := by
  induction b with
  | zero => exact ⟨Fin.elim0, by simpa using nz⟩
  | succ b ih =>
    obtain ⟨z, hz⟩ := ih
    let L := (List.ofFn (fun i => A (z i))).prod
    by_contra bad
    have van : ∀ T ∈ span k (Set.range A), E * T * L = 0 := by
      intro T hT
      induction hT using Submodule.span_induction with
      | mem T h =>
        obtain ⟨u, rfl⟩ := h
        have eq := not_ne_iff.mp (fun h => bad ⟨Fin.cons u z, h⟩)
        simpa only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
          mul_assoc, L] using eq
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb, add_zero]
      | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]
    have v := van E hE
    rw [idem] at v
    exact hz v

theorem witness [IsAlgClosed k] [Group Γ] (ρ : Γ →* End k (Fin D → k))
    (irr : ∀ W : Submodule k (Fin D → k), (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (pos : 0 < D) (hd : d ≤ D^2) (b : ℕ) :
    ∃ (x : Fin b → Fin d → Γ) (y : Fin b → Fin (d+1) → Γ),
      (List.ofFn (fun i : Fin b => groupAlt ρ (x i) (y i))).prod ≠ 0 := by
  let a : Fin D := ⟨0, pos⟩
  have : Nonempty (Fin D) := ⟨a⟩
  obtain ⟨X, Y, h⟩ := selectUnit k a hd
  have mem := inSpan ρ (spanAction ρ irr) X Y
  rw [h] at mem
  obtain ⟨nz, idem⟩ := unitWitness k a
  obtain ⟨z, hz⟩ := productOfSpan _ _ nz idem mem b
  exact ⟨fun i => (z i).1, fun i => (z i).2, fun h0 => hz (by rw [h0, mul_zero])⟩

end FlagGrowth
