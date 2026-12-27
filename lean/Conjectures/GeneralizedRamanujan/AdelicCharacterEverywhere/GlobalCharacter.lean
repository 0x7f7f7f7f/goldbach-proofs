import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal
open Topology
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

/-- A character separating a proper open subgroup in additive prime characteristic. -/
theorem separateOpen {B : Type} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) B]
    (H : AddSubgroup B) (ho : IsOpen (H : Set B)) (h : H ≠ ⊤) :
    ∃ χ : B → ℂˣ, Continuous χ ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
      (∀ x ∈ H, χ x = 1) ∧ (∃ x, χ x ≠ 1) ∧ ∀ x, ‖(χ x : ℂ)‖ = 1 := by
  let U : Submodule (ZMod p) B := (AddSubgroup.toZModSubmodule p) H
  obtain ⟨x,hx⟩ : ∃ x, x ∉ H := by
    by_contra! h'
    exact h (top_unique fun x _ => h' x)
  obtain ⟨f,hf,hU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (R := ZMod p) (M := B) (p := U) (x := x)
    hx (inferInstanceAs (Module.Projective (ZMod p) (B ⧸ U)))
  have hz (y : B) (hy : y ∈ H) : f y = 0 := by
    have hh : f y ∈ U.map f := ⟨y,hy,rfl⟩
    rwa [hU,Submodule.mem_bot] at hh
  let χ : B → ℂˣ := fun y => ((ZMod.stdAddChar (N := p)).val_isUnit (f y)).unit
  have hχ (y : B) : (χ y : ℂ) = ZMod.stdAddChar (f y) := rfl
  refine ⟨χ,?_,?_,?_,⟨x,?_⟩,?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    apply ContinuousAt.congr (f := fun _ => χ y) continuousAt_const
    have hc : Continuous (fun z : B => z - y) := continuous_id.sub continuous_const
    filter_upwards [hc.continuousAt (ho.mem_nhds (show y - y ∈ H by simp))] with z hzy
    have he := hz (z - y) hzy
    rw [map_sub,sub_eq_zero] at he
    exact Units.ext (by rw [hχ,hχ,he])
  · intro y z
    apply Units.ext
    rw [Units.val_mul,hχ,hχ,hχ,map_add,AddChar.map_add_eq_mul]
  · intro y hy
    apply Units.ext
    rw [hχ,hz y hy,AddChar.map_zero_eq_one,Units.val_one]
  · intro he
    apply hf
    apply ZMod.injective_stdAddChar
    rw [← hχ,he,Units.val_one,AddChar.map_zero_eq_one]
  · intro y
    rw [hχ,ZMod.stdAddChar_apply]
    exact Circle.norm_coe _

variable {F : Type} [Field F] [DecidableEq (Place F)]

theorem existsGlobalCharacter (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Place F) :
    ∃ χ : Adeles F → ℂˣ, Continuous χ ∧ (∀ x y, χ (x + y) = χ x * χ y) ∧
      (∀ a, χ (globalDiagonal k a) = 1) ∧ (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
      ∀ w : Place F, ∃ t, χ (singleLocal w t) ≠ 1 := by
  let p := ringChar k
  have _ : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let φ := (globalDiagonal k (F := F)).comp ((algebraMap (RatFunc k) F).comp RatFunc.C)
  have hc : (p : Adeles F) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg φ (CharP.cast_eq_zero k p)
  have hp (x : Adeles F) : p • x = 0 := by rw [← Nat.cast_smul_eq_nsmul (Adeles F), hc, zero_smul]
  let _ : Module (ZMod p) (Adeles F) := AddCommGroup.zmodModule hp
  obtain ⟨H,ho,hle,hne⟩ := openSubgroupBetween v k
  obtain ⟨χ,hχ,ha,hh,hn,hu⟩ := separateOpen p H ho hne
  have hd (a : F) : χ (globalDiagonal k a) = 1 := hh _ (hle ⟨a,rfl⟩)
  exact ⟨χ,hχ,ha,hd,hu,fun w => globalCharacterEverywhere w k χ hχ ha hd hn⟩


end
end ResearchSupport.Defs.Ramanujan
