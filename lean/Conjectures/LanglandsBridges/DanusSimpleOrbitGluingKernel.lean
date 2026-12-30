import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusSimpleOrbitGluingKernel : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J] [Nonempty J]
      (r : I → J → kˣ),
      let D : (I → k × k) →ₗ[k] (I → J → k) :=
        { toFun := fun f i j => (f i).1 - (r i j : k) * (f i).2
          map_add' := by intro x y; ext i j; simp; ring
          map_smul' := by intro a x; ext i j; simp; ring }
      Module.finrank k (LinearMap.ker D) =
        (Finset.univ.filter (fun i => ∀ j l, r i j = r i l)).card) := by
  classical
  intro k I J _ _ _ _ r
  dsimp only
  let D : (I → k × k) →ₗ[k] (I → J → k) :=
    { toFun := fun f i j => (f i).1 - (r i j : k) * (f i).2
      map_add' := by intro x y; ext i j; simp; ring
      map_smul' := by intro a x; ext i j; simp; ring }
  let S : Finset I := Finset.univ.filter (fun i => ∀ j l, r i j = r i l)
  let j0 : J := Classical.arbitrary J
  have hker_iff : ∀ f : I → k × k, f ∈ LinearMap.ker D ↔
      ∀ i j, (f i).1 = (r i j : k) * (f i).2 := by
    intro f
    constructor
    · intro hf i j
      have h0 : (f i).1 - (r i j : k) * (f i).2 = 0 :=
        congr_fun (congr_fun hf i) j
      exact sub_eq_zero.mp h0
    · intro hf
      change D f = 0
      ext i j
      change (f i).1 - (r i j : k) * (f i).2 = 0
      rw [hf i j, sub_self]
  let invFun : (↥S → k) → LinearMap.ker D := fun g =>
    ⟨fun i => if hi : i ∈ S then ((r i j0 : k) * g ⟨i, hi⟩, g ⟨i, hi⟩) else (0, 0),
     (hker_iff _).mpr fun i j => by
       by_cases hi : i ∈ S
       · simp only [hi, ↓reduceDIte]
         have hconst : ∀ j1 j2, r i j1 = r i j2 := (Finset.mem_filter.mp hi).2
         rw [hconst j0 j]
       · simp [hi]⟩
  let e : LinearMap.ker D ≃ₗ[k] (↥S → k) :=
    { toFun := fun f i => (f.val i.val).2
      invFun := invFun
      map_add' := fun f1 f2 => by ext i; rfl
      map_smul' := fun c f => by ext i; rfl
      left_inv := fun f => by
        apply Subtype.ext
        ext i
        · have hf := (hker_iff f.val).mp f.property
          dsimp only [invFun]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte]
            exact (hf i j0).symm
          · simp only [hi, ↓reduceDIte]
            have hnot : ¬ ∀ j l, r i j = r i l := fun h =>
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            push Not at hnot
            obtain ⟨j, l, hjl⟩ := hnot
            have hdiff : ((r i j : k) - (r i l : k)) * (f.val i).2 = 0 := by
              rw [sub_mul, ← hf i j, ← hf i l, sub_self]
            have hne : (r i j : k) - (r i l : k) ≠ 0 :=
              sub_ne_zero.mpr (fun h => hjl (Units.ext h))
            have hf2 : (f.val i).2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
            have hf1 : (f.val i).1 = 0 := by rw [hf i j, hf2, mul_zero]
            exact hf1.symm
        · have hf := (hker_iff f.val).mp f.property
          dsimp only [invFun]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte]
          · simp only [hi, ↓reduceDIte]
            have hnot : ¬ ∀ j l, r i j = r i l := fun h =>
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            push Not at hnot
            obtain ⟨j, l, hjl⟩ := hnot
            have hdiff : ((r i j : k) - (r i l : k)) * (f.val i).2 = 0 := by
              rw [sub_mul, ← hf i j, ← hf i l, sub_self]
            have hne : (r i j : k) - (r i l : k) ≠ 0 :=
              sub_ne_zero.mpr (fun h => hjl (Units.ext h))
            have hf2 : (f.val i).2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
            exact hf2.symm
      right_inv := fun g => by
        ext i
        dsimp only [invFun]
        simp only [i.property, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
