import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.ReturnKernelX
import Conjectures.EdgePublic.TothSoftPinsAndCompleteExposure
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-! ### Section 4: Restricted free-switch network on `Bᶜ` and exact fiber identity -/

section FreeNet

variable {d l S : ℕ} (T : Finset (X d l)) (ω₀ : Fin (netSwitches d l S) → Bool)

private noncomputable def fnBc : Finset (Fin (netVerts d l S)) :=
  Finset.univ \ discBlocked d l S T ω₀

private noncomputable def fnQv : Finset (Fin (netVerts d l S)) :=
  fnBc T ω₀ \ layeredPinSet d l S T

private noncomputable def fnJc : Finset (Fin (netSwitches d l S)) :=
  Finset.univ \ discUsed d l S (discBlocked d l S T ω₀)

private lemma fnP_subset_Bc : layeredPinSet d l S T ⊆ fnBc T ω₀ := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => ?_⟩
  exact (mem_discBlocked_iff_forall.mp hvB 0) hv

private lemma fnJc_card_pos (hT : T.Nonempty) : 0 < (fnJc T ω₀).card := by
  obtain ⟨x₀, hx₀⟩ := hT
  refine Finset.card_pos.mpr ⟨swSeam d l S x₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [swSeam_mem_discUsed_iff]
  simp only [discBlocked0, discBlockedLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  exact vReal_zero_notMem_discBlocked_of_mem hx₀

private noncomputable def fnEP :
    Fin (layeredPinSet d l S T).card ≃ {v : Fin (netVerts d l S) // v ∈ layeredPinSet d l S T} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (layeredPinSet d l S T))).symm

private noncomputable def fnEQ :
    Fin (fnQv T ω₀).card ≃ {v : Fin (netVerts d l S) // v ∈ fnQv T ω₀} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (fnQv T ω₀))).symm

private noncomputable def fnEJ :
    Fin (fnJc T ω₀).card ≃ {j : Fin (netSwitches d l S) // j ∈ fnJc T ω₀} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (fnJc T ω₀))).symm

private abbrev fnV :=
  Fin (layeredPinSet d l S T).card ⊕ Fin (fnQv T ω₀).card

private noncomputable def fnEV :
    fnV T ω₀ ≃ {v : Fin (netVerts d l S) // v ∈ fnBc T ω₀} :=
  { toFun := fun u => match u with
      | Sum.inl i => ⟨(fnEP T i).1, fnP_subset_Bc T ω₀ (fnEP T i).2⟩
      | Sum.inr i => ⟨(fnEQ T ω₀ i).1, (Finset.mem_sdiff.mp (fnEQ T ω₀ i).2).1⟩
    invFun := fun v =>
      if h : v.1 ∈ layeredPinSet d l S T then Sum.inl ((fnEP T).symm ⟨v.1, h⟩)
      else Sum.inr ((fnEQ T ω₀).symm ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, h⟩⟩)
    left_inv := fun u => by
      cases u with
      | inl i => simp [(fnEP T i).2]
      | inr i =>
        have hnotP : (fnEQ T ω₀ i).1 ∉ layeredPinSet d l S T :=
          (Finset.mem_sdiff.mp (fnEQ T ω₀ i).2).2
        simp only [hnotP, ↓reduceDIte]
        exact congrArg Sum.inr ((fnEQ T ω₀).symm_apply_apply i)
    right_inv := fun ⟨v, hv⟩ => by
      by_cases h : v ∈ layeredPinSet d l S T <;> simp [h] }

private lemma fnCard_le :
    (layeredPinSet d l S T).card + (fnQv T ω₀).card ≤ netVerts d l S := by
  have h1 : (layeredPinSet d l S T).card + (fnQv T ω₀).card = (fnBc T ω₀).card := by
    unfold fnQv
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (fnP_subset_Bc T ω₀)]
  rw [h1]
  exact (Finset.card_le_univ (fnBc T ω₀)).trans (by simp [Fintype.card_fin])

private lemma fnEnd_Bc {j : Fin (netSwitches d l S)} (hj : j ∈ fnJc T ω₀) :
    swA d l S j ∈ fnBc T ω₀ ∧ swB d l S j ∈ fnBc T ω₀ := by
  have hnotJ : j ∉ discUsed d l S (discBlocked d l S T ω₀) := (Finset.mem_sdiff.mp hj).2
  simp only [discUsed, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    not_or] at hnotJ
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotJ.1⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotJ.2⟩⟩

private noncomputable def fnOmegaFix : Fin (netSwitches d l S) → Bool :=
  fun j => if j ∈ discUsed d l S (discBlocked d l S T ω₀) then ω₀ j else false

private noncomputable def fnNetFixed : Equiv.Perm (Fin (netVerts d l S)) :=
  layeredNet d l S (fnOmegaFix T ω₀)

private lemma fnNetFixed_mem_B (v : Fin (netVerts d l S)) :
    v ∈ discBlocked d l S T ω₀ ↔ fnNetFixed T ω₀ v ∈ discBlocked d l S T ω₀ := by
  set B := discBlocked d l S T ω₀
  set J := discUsed d l S B
  have hagree_B (u : Fin (netVerts d l S)) (hu : u ∈ B) :
      fnNetFixed T ω₀ u = layeredNet d l S ω₀ u := by
    unfold fnNetFixed layeredNet
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      disjoint_swaps_apply (swEndpoints_injective d l S),
      disjoint_swaps_apply (swEndpoints_injective d l S)]
    have hiff : (∃ j, fnOmegaFix T ω₀ j = true ∧ (u = swA d l S j ∨ u = swB d l S j)) ↔
        (∃ j, ω₀ j = true ∧ (u = swA d l S j ∨ u = swB d l S j)) := by
      constructor
      · rintro ⟨j, hjw, hjep⟩
        have hjJ : j ∈ J := by by_contra hnot; simp [fnOmegaFix, J, B, hnot] at hjw
        exact ⟨j, by simpa [fnOmegaFix, J, B, hjJ] using hjw, hjep⟩
      · rintro ⟨j, hjw, hjep⟩
        have hjJ : j ∈ J := by
          simp only [J, discUsed, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rcases hjep with rfl | rfl
          · exact Or.inl hu
          · exact Or.inr hu
        exact ⟨j, by simp [fnOmegaFix, J, B, hjJ, hjw], hjep⟩
    by_cases h1 : ∃ j, fnOmegaFix T ω₀ j = true ∧ (u = swA d l S j ∨ u = swB d l S j)
    · have h2 := hiff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2]
      set j₁ := Classical.choose h1
      set j₂ := Classical.choose h2
      have hj₁ := Classical.choose_spec h1
      have hj₂ := Classical.choose_spec h2
      have hjeq : j₁ = j₂ := by
        by_contra hne
        rcases hj₁.2 with hu1 | hu1 <;> rcases hj₂.2 with hu2 | hu2
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, false) (j₂, false) (hu1.symm.trans hu2)))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, false) (j₂, true) (hu1.symm.trans hu2)))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, true) (j₂, false) (hu1.symm.trans hu2)))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, true) (j₂, true) (hu1.symm.trans hu2)))
      rw [hjeq]
    · rw [dite_eq_right h1, dite_eq_right (mt hiff.mpr h1)]
  have hmaps : ∀ u ∈ B, fnNetFixed T ω₀ u ∈ B := fun u hu => by
    rw [hagree_B u hu]
    exact mem_discBlocked_apply_iff.mpr hu
  have himg_eq : B.image (fnNetFixed T ω₀) = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact hmaps u hu
    · rw [Finset.card_image_of_injective B (fnNetFixed T ω₀).injective]
  constructor
  · intro hv; exact hmaps v hv
  · intro hv
    rw [← himg_eq] at hv
    rcases Finset.mem_image.mp hv with ⟨u, huB, huv⟩
    exact ((fnNetFixed T ω₀).injective huv) ▸ huB

private lemma fnNetFixed_mem_Bc (v : Fin (netVerts d l S)) :
    v ∈ fnBc T ω₀ ↔ fnNetFixed T ω₀ v ∈ fnBc T ω₀ := by
  simp only [fnBc, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact not_congr (fnNetFixed_mem_B T ω₀ v)

private noncomputable def fnFixed0 : Equiv.Perm (fnV T ω₀) :=
  (fnEV T ω₀).trans <|
    (Equiv.Perm.subtypePerm (fnNetFixed T ω₀) (fun v => (fnNetFixed_mem_Bc T ω₀ v).symm)).trans
      (fnEV T ω₀).symm

private noncomputable def fnFixed : Fin (fnJc T ω₀).card → Equiv.Perm (fnV T ω₀) :=
  fun j => if j.val = 0 then fnFixed0 T ω₀ else 1

private noncomputable def fnA : Fin (fnJc T ω₀).card → fnV T ω₀ :=
  fun j => (fnEV T ω₀).symm ⟨swA d l S (fnEJ T ω₀ j).1, (fnEnd_Bc T ω₀ (fnEJ T ω₀ j).2).1⟩

private noncomputable def fnB : Fin (fnJc T ω₀).card → fnV T ω₀ :=
  fun j => (fnEV T ω₀).symm ⟨swB d l S (fnEJ T ω₀ j).1, (fnEnd_Bc T ω₀ (fnEJ T ω₀ j).2).2⟩

private noncomputable def fnProb (β q : ℝ) : Fin (fnJc T ω₀).card → ℝ :=
  fun j => swProb d l S β q (fnEJ T ω₀ j).1

private noncomputable def fnExtend (ξ : Fin (fnJc T ω₀).card → Bool) :
    Fin (netSwitches d l S) → Bool :=
  fun j => if hj : j ∈ fnJc T ω₀ then ξ ((fnEJ T ω₀).symm ⟨j, hj⟩) else ω₀ j

private noncomputable def fnNetExt (ξ : Fin (fnJc T ω₀).card → Bool) : Equiv.Perm (fnV T ω₀) :=
  ((List.finRange (fnJc T ω₀).card).map fun j =>
    fnFixed T ω₀ j * if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod * 1

private noncomputable def fnMassExt (β q : ℝ) (ξ : Fin (fnJc T ω₀).card → Bool) : ℝ :=
  ∏ j : Fin (fnJc T ω₀).card, if ξ j then fnProb T ω₀ β q j else 1 - fnProb T ω₀ β q j

private noncomputable def fnMext (β q : ℝ) : Matrix (fnV T ω₀) (fnV T ω₀) ℝ :=
  ∑ ξ : Fin (fnJc T ω₀).card → Bool,
    fnMassExt T ω₀ β q ξ •
      Matrix.of (fun i j => if fnNetExt T ω₀ ξ j = i then (1 : ℝ) else 0)

private lemma fnAB_inj :
    Function.Injective (fun z : Fin (fnJc T ω₀).card × Bool =>
      if z.2 then fnB T ω₀ z.1 else fnA T ω₀ z.1) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
  have h1 := congrArg (fun u => (fnEV T ω₀ u).1) h
  cases s₁ <;> cases s₂ <;> simp only [fnA, fnB, Equiv.apply_symm_apply, ↓reduceIte, Bool.false_eq_true] at h1
  · have h2 := @swEndpoints_injective d l S ((fnEJ T ω₀ j₁).1, false) ((fnEJ T ω₀ j₂).1, false) h1
    exact Prod.ext ((fnEJ T ω₀).injective (Subtype.ext (congrArg Prod.fst h2))) rfl
  · have h2 := @swEndpoints_injective d l S ((fnEJ T ω₀ j₁).1, false) ((fnEJ T ω₀ j₂).1, true) h1
    cases congrArg Prod.snd h2
  · have h2 := @swEndpoints_injective d l S ((fnEJ T ω₀ j₁).1, true) ((fnEJ T ω₀ j₂).1, false) h1
    cases congrArg Prod.snd h2
  · have h2 := @swEndpoints_injective d l S ((fnEJ T ω₀ j₁).1, true) ((fnEJ T ω₀ j₂).1, true) h1
    exact Prod.ext ((fnEJ T ω₀).injective (Subtype.ext (congrArg Prod.fst h2))) rfl

private lemma fnA_ne_fnB (j : Fin (fnJc T ω₀).card) : fnA T ω₀ j ≠ fnB T ω₀ j := by
  intro h
  have h2 := @fnAB_inj d l S T ω₀ (j, false) (j, true) h
  cases congrArg Prod.snd h2

private lemma fnExtend_agree (ξ : Fin (fnJc T ω₀).card → Bool)
    {j : Fin (netSwitches d l S)} (hj : j ∈ discUsed d l S (discBlocked d l S T ω₀)) :
    fnExtend T ω₀ ξ j = ω₀ j := by
  have hnot : j ∉ fnJc T ω₀ := fun h => (Finset.mem_sdiff.mp h).2 hj
  simp [fnExtend, hnot]

private lemma fnExtend_mass (β q : ℝ) (ξ : Fin (fnJc T ω₀).card → Bool) :
    fnMassExt T ω₀ β q ξ =
      ∏ j ∈ fnJc T ω₀, if fnExtend T ω₀ ξ j then swProb d l S β q j else 1 - swProb d l S β q j := by
  unfold fnMassExt fnProb
  rw [← Finset.prod_coe_sort (fnJc T ω₀), ← (fnEJ T ω₀).prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [fnExtend, (fnEJ T ω₀ j).2]

private lemma fnSum_agree (F : (Fin (netSwitches d l S) → Bool) → ℝ) :
    (∑ ω : Fin (netSwitches d l S) → Bool,
        if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j then F ω else 0) =
      ∑ ξ : Fin (fnJc T ω₀).card → Bool, F (fnExtend T ω₀ ξ) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun ξ _ => fnExtend T ω₀ ξ) ?_ ?_ ?_ ?_).symm
  · intro ξ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => fnExtend_agree T ω₀ ξ hj⟩
  · intro ξ₁ _ ξ₂ _ heq
    funext j
    have h1 := congrFun heq (fnEJ T ω₀ j).1
    simpa [fnExtend, (fnEJ T ω₀ j).2] using h1
  · intro ω hω
    have hagr := (Finset.mem_filter.mp hω).2
    refine ⟨fun j => ω (fnEJ T ω₀ j).1, Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j ∈ fnJc T ω₀
    · simp [fnExtend, hj]
    · have hjJ : j ∈ discUsed d l S (discBlocked d l S T ω₀) := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      simp [fnExtend, hj, hagr j hjJ]
  · intro _ _; rfl

private lemma fnNetExt_conj (hT : T.Nonempty) (ξ : Fin (fnJc T ω₀).card → Bool) (u : fnV T ω₀) :
    (fnEV T ω₀ (fnNetExt T ω₀ ξ u)).1 = layeredNet d l S (fnExtend T ω₀ ξ) (fnEV T ω₀ u).1 := by
  have hnet_eq : fnNetExt T ω₀ ξ =
      fnFixed0 T ω₀ * ((List.finRange (fnJc T ω₀).card).map fun j =>
        if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod := by
    unfold fnNetExt fnFixed
    rw [mul_one]
    exact list_prod_fixed0_swaps (fnJc_card_pos T ω₀ hT) (fnFixed0 T ω₀) _
  rw [hnet_eq, Equiv.Perm.mul_apply]
  have hfixed0_apply (w : fnV T ω₀) : (fnEV T ω₀ (fnFixed0 T ω₀ w)).1 = fnNetFixed T ω₀ (fnEV T ω₀ w).1 := by
    simp [fnFixed0]
  rw [hfixed0_apply]
  set v := (fnEV T ω₀ u).1
  -- Evaluate the product of free swaps at `u` via `disjoint_swaps_apply`
  let eFin : fnV T ω₀ ≃ Fin ((layeredPinSet d l S T).card + (fnQv T ω₀).card) :=
    Fintype.equivFinOfCardEq (by simp [fnV])
  have hinjF : Function.Injective (fun z : Fin (fnJc T ω₀).card × Bool =>
      if z.2 then eFin (fnB T ω₀ z.1) else eFin (fnA T ω₀ z.1)) := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
    apply fnAB_inj T ω₀
    apply eFin.injective
    cases s₁ <;> cases s₂ <;> simpa using h
  have hconj_list :
      eFin (((List.finRange (fnJc T ω₀).card).map fun j =>
        if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod u) =
      (((List.finRange (fnJc T ω₀).card).map fun j =>
        if ξ j then Equiv.swap (eFin (fnA T ω₀ j)) (eFin (fnB T ω₀ j)) else 1).prod) (eFin u) := by
    have hgen : ∀ (L : List (Fin (fnJc T ω₀).card)),
        eFin ((L.map fun j => if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod u) =
        (L.map fun j => if ξ j then Equiv.swap (eFin (fnA T ω₀ j)) (eFin (fnB T ω₀ j)) else 1).prod (eFin u) := by
      intro L
      induction L with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← ih]
        split_ifs
        · rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
          set x0 := (tl.map fun j => if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod u
          by_cases hxA : x0 = fnA T ω₀ j
          · simp [hxA]
          · by_cases hxB : x0 = fnB T ω₀ j
            · have hne : fnB T ω₀ j ≠ fnA T ω₀ j := (fnA_ne_fnB T ω₀ j).symm
              simp [hxB, hne, eFin.injective.eq_iff]
            · simp [hxA, hxB, eFin.injective.eq_iff]
        · rfl
    exact hgen _
  have happ := disjoint_swaps_apply (a := fun j => eFin (fnA T ω₀ j)) (b := fun j => eFin (fnB T ω₀ j))
    hinjF ξ (eFin u)
  rw [← hconj_list] at happ
  have hraw := congrArg eFin.symm happ
  rw [Equiv.symm_apply_apply] at hraw
  have hswap_free :
      (fnEV T ω₀ (((List.finRange (fnJc T ω₀).card).map fun j =>
        if ξ j then Equiv.swap (fnA T ω₀ j) (fnB T ω₀ j) else 1).prod u)).1 =
      if h : ∃ j : Fin (fnJc T ω₀).card, ξ j = true ∧ (u = fnA T ω₀ j ∨ u = fnB T ω₀ j) then
        let j := Classical.choose h
        Equiv.swap (swA d l S (fnEJ T ω₀ j).1) (swB d l S (fnEJ T ω₀ j).1) v
      else v := by
    rw [hraw]
    by_cases h1 : ∃ j : Fin (fnJc T ω₀).card, ξ j = true ∧ (u = fnA T ω₀ j ∨ u = fnB T ω₀ j)
    · have h2 : ∃ j : Fin (fnJc T ω₀).card, ξ j = true ∧
          (eFin u = eFin (fnA T ω₀ j) ∨ eFin u = eFin (fnB T ω₀ j)) := by
        rcases h1 with ⟨j, hξ, hu⟩
        exact ⟨j, hξ, hu.imp (congrArg eFin) (congrArg eFin)⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      set j₁ := Classical.choose h1
      set j₂ := Classical.choose h2
      have hj₁ := Classical.choose_spec h1
      have hj₂ := Classical.choose_spec h2
      have hjeq : j₁ = j₂ := by
        by_contra hne
        rcases hj₁.2 with hu1 | hu1 <;> rcases hj₂.2 with hu2 | hu2
        · exact hne (congrArg Prod.fst (@fnAB_inj d l S T ω₀ (j₁, false) (j₂, false) (hu1.symm.trans (eFin.injective hu2))))
        · exact hne (congrArg Prod.fst (@fnAB_inj d l S T ω₀ (j₁, false) (j₂, true) (hu1.symm.trans (eFin.injective hu2))))
        · exact hne (congrArg Prod.fst (@fnAB_inj d l S T ω₀ (j₁, true) (j₂, false) (hu1.symm.trans (eFin.injective hu2))))
        · exact hne (congrArg Prod.fst (@fnAB_inj d l S T ω₀ (j₁, true) (j₂, true) (hu1.symm.trans (eFin.injective hu2))))
      rw [← hjeq]
      rcases hj₁.2 with hu1 | hu1
      · have hu1' : u = fnA T ω₀ j₁ := hu1
        have hvA : v = swA d l S (fnEJ T ω₀ j₁).1 := by
          change (fnEV T ω₀ u).1 = _; conv_lhs => rw [hu1']
          simp [fnA]
        change (fnEV T ω₀ (eFin.symm (Equiv.swap (eFin (fnA T ω₀ j₁)) (eFin (fnB T ω₀ j₁)) (eFin u)))).1 =
          Equiv.swap (swA d l S (fnEJ T ω₀ j₁).1) (swB d l S (fnEJ T ω₀ j₁).1) v
        rw [hu1', Equiv.swap_apply_left, Equiv.symm_apply_apply, hvA, Equiv.swap_apply_left]
        simp [fnB]
      · have hu1' : u = fnB T ω₀ j₁ := hu1
        have hvB : v = swB d l S (fnEJ T ω₀ j₁).1 := by
          change (fnEV T ω₀ u).1 = _; conv_lhs => rw [hu1']
          simp [fnB]
        change (fnEV T ω₀ (eFin.symm (Equiv.swap (eFin (fnA T ω₀ j₁)) (eFin (fnB T ω₀ j₁)) (eFin u)))).1 =
          Equiv.swap (swA d l S (fnEJ T ω₀ j₁).1) (swB d l S (fnEJ T ω₀ j₁).1) v
        rw [hu1', Equiv.swap_apply_right, Equiv.symm_apply_apply, hvB, Equiv.swap_apply_right]
        simp [fnA]
    · have h2 : ¬ ∃ j : Fin (fnJc T ω₀).card, ξ j = true ∧
          (eFin u = eFin (fnA T ω₀ j) ∨ eFin u = eFin (fnB T ω₀ j)) := by
        rintro ⟨j, hξ, hu⟩
        exact h1 ⟨j, hξ, hu.imp (fun h => eFin.injective h) (fun h => eFin.injective h)⟩
      rw [dite_eq_right h2, dite_eq_right h1, Equiv.symm_apply_apply]
  rw [hswap_free]
  by_cases h1 : ∃ j : Fin (fnJc T ω₀).card, ξ j = true ∧ (u = fnA T ω₀ j ∨ u = fnB T ω₀ j)
  · rw [dite_eq_left h1]
    set j₁ := Classical.choose h1
    have hj₁ := Classical.choose_spec h1
    set j₀ : Fin (netSwitches d l S) := (fnEJ T ω₀ j₁).1
    have hj₀Jc : j₀ ∈ fnJc T ω₀ := (fnEJ T ω₀ j₁).2
    have hj₀notJ : j₀ ∉ discUsed d l S (discBlocked d l S T ω₀) := (Finset.mem_sdiff.mp hj₀Jc).2
    have hv_ep : v = swA d l S j₀ ∨ v = swB d l S j₀ := by
      rcases hj₁.2 with hu | hu
      · left; change (fnEV T ω₀ u).1 = swA d l S (fnEJ T ω₀ j₁).1
        conv_lhs => rw [hu]
        simp [fnA, j₁]
      · right; change (fnEV T ω₀ u).1 = swB d l S (fnEJ T ω₀ j₁).1
        conv_lhs => rw [hu]
        simp [fnB, j₁]
    have hsw_ep : Equiv.swap (swA d l S j₀) (swB d l S j₀) v = swA d l S j₀ ∨
        Equiv.swap (swA d l S j₀) (swB d l S j₀) v = swB d l S j₀ := by
      rcases hv_ep with hv | hv
      · rw [hv, Equiv.swap_apply_left]; exact Or.inr rfl
      · rw [hv, Equiv.swap_apply_right]; exact Or.inl rfl
    have hnetFixed_sw : fnNetFixed T ω₀ (Equiv.swap (swA d l S j₀) (swB d l S j₀) v) =
        netBase d l S (Equiv.swap (swA d l S j₀) (swB d l S j₀) v) := by
      unfold fnNetFixed layeredNet
      rw [Equiv.Perm.mul_apply, disjoint_swaps_apply (swEndpoints_injective d l S)]
      have hno : ¬ ∃ j : Fin (netSwitches d l S), fnOmegaFix T ω₀ j = true ∧
          (Equiv.swap (swA d l S j₀) (swB d l S j₀) v = swA d l S j ∨
           Equiv.swap (swA d l S j₀) (swB d l S j₀) v = swB d l S j) := by
        rintro ⟨j, hjw, hjep⟩
        have hjJ : j ∈ discUsed d l S (discBlocked d l S T ω₀) := by
          by_contra hnot; simp [fnOmegaFix, hnot] at hjw
        have hne : j ≠ j₀ := fun h => hj₀notJ (h ▸ hjJ)
        rcases hsw_ep with h1' | h1' <;> rcases hjep with h2' | h2'
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j, false) (j₀, false) (h2'.symm.trans h1')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j, true) (j₀, false) (h2'.symm.trans h1')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j, false) (j₀, true) (h2'.symm.trans h1')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j, true) (j₀, true) (h2'.symm.trans h1')))
      rw [dite_eq_right hno]
    rw [hnetFixed_sw]
    unfold layeredNet
    rw [Equiv.Perm.mul_apply, disjoint_swaps_apply (swEndpoints_injective d l S)]
    have hex_ext : ∃ j : Fin (netSwitches d l S), fnExtend T ω₀ ξ j = true ∧ (v = swA d l S j ∨ v = swB d l S j) := by
      refine ⟨j₀, ?_, hv_ep⟩
      simp only [fnExtend, dite_eq_left hj₀Jc]
      simpa [j₀] using hj₁.1
    rw [dite_eq_left hex_ext]
    set j₂ := Classical.choose hex_ext
    have hj₂ := Classical.choose_spec hex_ext
    have hj₂_eq : j₂ = j₀ := by
      by_contra hne
      rcases hv_ep with h1' | h1' <;> rcases hj₂.2 with h2' | h2'
      · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₂, false) (j₀, false) (h2'.symm.trans h1')))
      · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₂, true) (j₀, false) (h2'.symm.trans h1')))
      · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₂, false) (j₀, true) (h2'.symm.trans h1')))
      · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₂, true) (j₀, true) (h2'.symm.trans h1')))
    rw [hj₂_eq]
  · rw [dite_eq_right h1]
    unfold fnNetFixed layeredNet
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      disjoint_swaps_apply (swEndpoints_injective d l S),
      disjoint_swaps_apply (swEndpoints_injective d l S)]
    have hiff_ex : (∃ j : Fin (netSwitches d l S), fnOmegaFix T ω₀ j = true ∧ (v = swA d l S j ∨ v = swB d l S j)) ↔
        (∃ j : Fin (netSwitches d l S), fnExtend T ω₀ ξ j = true ∧ (v = swA d l S j ∨ v = swB d l S j)) := by
      constructor
      · rintro ⟨j, hjw, hjep⟩
        have hjJ : j ∈ discUsed d l S (discBlocked d l S T ω₀) := by
          by_contra hnot; simp [fnOmegaFix, hnot] at hjw
        exact ⟨j, by rw [fnExtend_agree T ω₀ ξ hjJ]; simpa [fnOmegaFix, hjJ] using hjw, hjep⟩
      · rintro ⟨j, hjw, hjep⟩
        by_cases hjJc : j ∈ fnJc T ω₀
        · exfalso
          refine h1 ⟨(fnEJ T ω₀).symm ⟨j, hjJc⟩, ?_, ?_⟩
          · simpa [fnExtend, hjJc] using hjw
          · rcases hjep with hvA | hvB
            · left; apply (fnEV T ω₀).injective; apply Subtype.ext; simp [fnA, v, hvA]
            · right; apply (fnEV T ω₀).injective; apply Subtype.ext; simp [fnB, v, hvB]
        · have hjJ : j ∈ discUsed d l S (discBlocked d l S T ω₀) := by
            by_contra hnot; exact hjJc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          refine ⟨j, ?_, hjep⟩
          simp only [fnOmegaFix, ite_eq_left hjJ]
          simpa [fnExtend_agree T ω₀ ξ hjJ] using hjw
    by_cases hex : ∃ j : Fin (netSwitches d l S), fnOmegaFix T ω₀ j = true ∧ (v = swA d l S j ∨ v = swB d l S j)
    · have hex' := hiff_ex.mp hex
      rw [dite_eq_left hex, dite_eq_left hex']
      set j₁ := Classical.choose hex
      set j₂ := Classical.choose hex'
      have hj₁ := Classical.choose_spec hex
      have hj₂ := Classical.choose_spec hex'
      have hjeq : j₁ = j₂ := by
        by_contra hne
        rcases hj₁.2 with h1' | h1' <;> rcases hj₂.2 with h2' | h2'
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, false) (j₂, false) (h1'.symm.trans h2')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, false) (j₂, true) (h1'.symm.trans h2')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, true) (j₂, false) (h1'.symm.trans h2')))
        · exact hne (congrArg Prod.fst (@swEndpoints_injective d l S (j₁, true) (j₂, true) (h1'.symm.trans h2')))
      rw [hjeq]
    · rw [dite_eq_right hex, dite_eq_right (mt hiff_ex.mpr hex)]

private lemma fnNetExt_iter (hT : T.Nonempty) (ξ : Fin (fnJc T ω₀).card → Bool) (k : ℕ) (u : fnV T ω₀) :
    (fnEV T ω₀ (((fun z => fnNetExt T ω₀ ξ z)^[k]) u)).1 =
      ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[k]) (fnEV T ω₀ u).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fnNetExt_conj T ω₀ hT, ih]

private lemma fnMext_entry (hT : T.Nonempty) (β q : ℝ) (u v : fnV T ω₀) :
    fnMext T ω₀ β q u v =
      ∑ ξ : Fin (fnJc T ω₀).card → Bool,
        fnMassExt T ω₀ β q ξ *
          (if layeredNet d l S (fnExtend T ω₀ ξ) (fnEV T ω₀ v).1 = (fnEV T ω₀ u).1 then (1 : ℝ) else 0) := by
  have hsum_mat : ∀ (s : Finset (Fin (fnJc T ω₀).card → Bool))
      (g : (Fin (fnJc T ω₀).card → Bool) → Matrix (fnV T ω₀) (fnV T ω₀) ℝ),
      (∑ ξ ∈ s, g ξ) u v = ∑ ξ ∈ s, g ξ u v := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  unfold fnMext
  rw [hsum_mat]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hiff : fnNetExt T ω₀ ξ v = u ↔
      layeredNet d l S (fnExtend T ω₀ ξ) (fnEV T ω₀ v).1 = (fnEV T ω₀ u).1 := by
    rw [← fnNetExt_conj T ω₀ hT ξ v]
    exact ⟨fun h => by rw [h], fun h => (fnEV T ω₀).injective (Subtype.ext h)⟩
  by_cases hc : fnNetExt T ω₀ ξ v = u
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

private lemma fnMext_castSucc (hT : T.Nonempty) (β q : ℝ) (u v : fnV T ω₀)
    (k : Fin (S * (d * V d l))) (x : X d l)
    (hv : (fnEV T ω₀ v).1 = vReal d l S k.castSucc x) :
    fnMext T ω₀ β q u v =
      match (vEnc d l S).symm (fnEV T ω₀ u).1 with
      | Sum.inl (k', y) => if k' = k.succ then discStepMat d l S β T ω₀ k y x else 0
      | Sum.inr _ => 0 := by
  rw [fnMext_entry T ω₀ hT β q u v, hv]
  simp_rw [layeredNet_vReal_castSucc]
  have hmatch (y0 : X d l) :
      (if vReal d l S k.succ y0 = (fnEV T ω₀ u).1 then (1 : ℝ) else 0) =
      match (vEnc d l S).symm (fnEV T ω₀ u).1 with
      | Sum.inl (k', y) => if k' = k.succ then (if y0 = y then 1 else 0) else 0
      | Sum.inr _ => 0 := by
    cases hu : (vEnc d l S).symm (fnEV T ω₀ u).1 with
    | inl p' =>
      rcases p' with ⟨k', y⟩
      have heu : (fnEV T ω₀ u).1 = vReal d l S k' y := by
        have := congrArg (vEnc d l S) hu; simpa [vReal] using this
      rw [heu]
      have hiff : vReal d l S k.succ y0 = vReal d l S k' y ↔ k' = k.succ ∧ y0 = y := by
        simp only [vReal, (vEnc d l S).injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq, eq_comm]
      by_cases hk : k' = k.succ
      · subst hk; by_cases hy : y0 = y
        · subst hy; simp
        · simp [hiff, hy]
      · simp [hiff, hk]
    | inr z =>
      have heu : (fnEV T ω₀ u).1 = vAux d l S z := by
        have := congrArg (vEnc d l S) hu; simpa [vAux] using this
      rw [heu]
      have hne : vReal d l S k.succ y0 ≠ vAux d l S z := fun h => by cases (vEnc d l S).injective h
      simp [hne]
  by_cases hJ : swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω₀)
  · have hext (ξ : Fin (fnJc T ω₀).card → Bool) : fnExtend T ω₀ ξ (swEdge d l S k) = ω₀ (swEdge d l S k) :=
      fnExtend_agree T ω₀ ξ hJ
    simp_rw [hext]
    rw [← Finset.sum_mul, show (∑ ξ, fnMassExt T ω₀ β q ξ) = 1 from sum_bernoulli_eq_one _,
      one_mul, hmatch]
    unfold discStepMat
    rw [ite_eq_left hJ]
    cases hu : (vEnc d l S).symm (fnEV T ω₀ u).1 with
    | inl p' =>
      rcases p' with ⟨k', y⟩
      by_cases hk : k' = k.succ
      · subst hk; simp only [↓reduceIte]
        cases ω₀ (swEdge d l S k)
        · simp [Matrix.one_apply, eq_comm]
        · simp [permMatX]
      · simp [hk]
    | inr _ => rfl
  · have hjJc : swEdge d l S k ∈ fnJc T ω₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hJ⟩
    let j0 : Fin (fnJc T ω₀).card := (fnEJ T ω₀).symm ⟨swEdge d l S k, hjJc⟩
    have hext (ξ : Fin (fnJc T ω₀).card → Bool) : fnExtend T ω₀ ξ (swEdge d l S k) = ξ j0 := by
      simp [fnExtend, hjJc, j0]
    simp_rw [hext]
    have hprob0 : fnProb T ω₀ β q j0 = 1 - Real.exp (-(β / (S : ℝ))) := by
      simp [fnProb, j0, swProb, swEdge]
    have hsum1 : (∑ ξ, fnMassExt T ω₀ β q ξ *
          (if vReal d l S k.succ (if ξ j0 then step d l (layerEdge d l S k) x else x) = (fnEV T ω₀ u).1
            then (1 : ℝ) else 0)) =
        fnProb T ω₀ β q j0 *
          (if vReal d l S k.succ (step d l (layerEdge d l S k) x) = (fnEV T ω₀ u).1 then 1 else 0) +
        (1 - fnProb T ω₀ β q j0) *
          (if vReal d l S k.succ x = (fnEV T ω₀ u).1 then 1 else 0) := by
      unfold fnMassExt
      simpa using sum_bernoulli_single (fnProb T ω₀ β q) j0 (fun b =>
        if vReal d l S k.succ (if b then step d l (layerEdge d l S k) x else x) = (fnEV T ω₀ u).1
        then (1 : ℝ) else 0)
    rw [hsum1, hprob0, hmatch, hmatch]
    unfold discStepMat
    rw [ite_eq_right hJ]
    cases hu : (vEnc d l S).symm (fnEV T ω₀ u).1 with
    | inl p' =>
      rcases p' with ⟨k', y⟩
      by_cases hk : k' = k.succ
      · subst hk
        simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatX,
          smul_eq_mul, eq_comm]
        ring
      · simp [hk]
    | inr _ => simp

private lemma fnMext_last (hT : T.Nonempty) (β q : ℝ) (u v : fnV T ω₀) (x : X d l)
    (hv : (fnEV T ω₀ v).1 = vReal d l S (Fin.last _) x) :
    fnMext T ω₀ β q u v =
      q * (if (fnEV T ω₀ u).1 = vAux d l S x then 1 else 0) +
      (1 - q) * (if (fnEV T ω₀ u).1 = vReal d l S 0 x then 1 else 0) := by
  rw [fnMext_entry T ω₀ hT β q u v, hv]
  simp_rw [layeredNet_vReal_last]
  have hxnotB0 : x ∉ discBlocked0 d l S T ω₀ := by
    have hvnotB : vReal d l S (Fin.last _) x ∉ discBlocked d l S T ω₀ :=
      hv ▸ (Finset.mem_sdiff.mp (fnEV T ω₀ v).2).2
    rw [← discBlockedLayer_last.1]
    simpa [discBlockedLayer] using hvnotB
  have hjnotJ : swSeam d l S x ∉ discUsed d l S (discBlocked d l S T ω₀) := by
    rw [swSeam_mem_discUsed_iff]; exact hxnotB0
  have hjJc : swSeam d l S x ∈ fnJc T ω₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnotJ⟩
  let j0 : Fin (fnJc T ω₀).card := (fnEJ T ω₀).symm ⟨swSeam d l S x, hjJc⟩
  have hext (ξ : Fin (fnJc T ω₀).card → Bool) : fnExtend T ω₀ ξ (swSeam d l S x) = ξ j0 := by
    simp [fnExtend, hjJc, j0]
  simp_rw [hext]
  have hprob0 : fnProb T ω₀ β q j0 = q := by simp [fnProb, j0, swProb, swSeam]
  have h1 := sum_bernoulli_single (fnProb T ω₀ β q) j0 (fun b =>
    if (if b then vAux d l S x else vReal d l S 0 x) = (fnEV T ω₀ u).1 then (1 : ℝ) else 0)
  unfold fnMassExt
  rw [h1, hprob0]
  simp only [↓reduceIte, Bool.false_eq_true, eq_comm]

end FreeNet

/-- Exact fiber identity on the `S`-slice layered network: conditional on `discExposure ω₀`,
the mean number of next-pin hits in `T` equals `⟨((1 - q) • K_S ω₀) η, f_S ω₀⟩`. -/
theorem disc_fiber_nextPin_eq {d l S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {T : Finset (X d l)} (hT : T.Nonempty) (ω₀ : Fin (netSwitches d l S) → Bool) :
    let Z := ∑ ω : Fin (netSwitches d l S) → Bool,
      if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω else 0
    0 < Z ∧
      (∑ ω : Fin (netSwitches d l S) → Bool,
        (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω / Z else 0) *
          (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x
            then (1 : ℝ) else 0)) =
      ipX (((1 - q) • discKernel d l S β T ω₀).mulVec (etaX T))
        (retVecX (discKernel d l S β T ω₀) q T) := by
  intro Z
  have hMpos : 0 < S * (d * V d l) := Nat.mul_pos hS (Nat.mul_pos hd (V_pos d l))
  have hp_bnd : ∀ j : Fin (netSwitches d l S), 0 ≤ swProb d l S β q j ∧ swProb d l S β q j ≤ 1 := by
    intro j
    unfold swProb
    cases (mEnc d l S).symm j
    · have hpos : 0 ≤ β / (S : ℝ) := div_nonneg hβ.le (by positivity)
      exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)],
        by linarith [Real.exp_pos (-(β / (S : ℝ)))]⟩
    · exact ⟨hq0.le, hq1.le⟩
  have hZpos : 0 < Z := by
    dsimp only [Z]
    have h0 := swMass_pos hS hβ hq0 hq1 ω₀
    have hle : swMass d l S β q ω₀ ≤
        ∑ ω : Fin (netSwitches d l S) → Bool,
          if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω else 0 := by
      have hterm := Finset.single_le_sum
        (f := fun ω : Fin (netSwitches d l S) → Bool =>
          if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω else 0)
        (fun ω _ => by split_ifs; exact (swMass_pos hS hβ hq0 hq1 ω).le; exact le_rfl)
        (Finset.mem_univ ω₀)
      simpa using hterm
    linarith
  refine ⟨hZpos, ?_⟩
  -- Apply `TothSoftPinsAndCompleteExposure` (part 2)
  have hexp_th := (Conjectures.EdgePublic.TothSoftPinsAndCompleteExposure).2
    (netVerts d l S) (netSwitches d l S) (netBase d l S)
    (swA d l S) (swB d l S) (swProb d l S β q) (layeredPinSet d l S T)
    (swEndpoints_injective d l S) hp_bnd ω₀ hZpos
  rcases hexp_th with ⟨_, _, _, hZres_pos, hcond_eq⟩
  -- Apply `TothExteriorMinorsAndNextPinKernel` on `fnV T ω₀`
  have hprobExt : ∀ j : Fin (fnJc T ω₀).card, 0 ≤ fnProb T ω₀ β q j ∧ fnProb T ω₀ β q j ≤ 1 :=
    fun j => hp_bnd (fnEJ T ω₀ j).1
  have hnextPin := Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
    (layeredPinSet d l S T).card (fnQv T ω₀).card (fnJc T ω₀).card
    (fnFixed T ω₀) 1 (fnA T ω₀) (fnB T ω₀) (fnProb T ω₀ β q)
    (fnA_ne_fnB T ω₀) hprobExt
  let p_cnt := (layeredPinSet d l S T).card
  let q_cnt := (fnQv T ω₀).card
  let goodExt : (Fin (fnJc T ω₀).card → Bool) → Prop := fun ξ =>
    ∀ u : fnV T ω₀, ∃ k ∈ Finset.range (p_cnt + q_cnt + 1),
      ∃ i : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[k]) u = Sum.inl i
  let hitExt : (Fin (fnJc T ω₀).card → Bool) → Fin p_cnt → ℕ := fun ξ j =>
    ((List.range (p_cnt + q_cnt + 1)).filter fun k =>
      decide (0 < k ∧ ∃ i : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[k]) (Sum.inl j) = Sum.inl i)).headD
        (p_cnt + q_cnt)
  let Sext : (Fin (fnJc T ω₀).card → Bool) → Matrix (Fin p_cnt) (Fin p_cnt) ℝ := fun ξ i j =>
    if ((fun z => fnNetExt T ω₀ ξ z)^[hitExt ξ j]) (Sum.inl j) = Sum.inl i then 1 else 0
  let Zext : ℝ := ∑ ξ : Fin (fnJc T ω₀).card → Bool, if goodExt ξ then fnMassExt T ω₀ β q ξ else 0
  let Aext : Matrix (Fin p_cnt) (Fin p_cnt) ℝ := fun i j => fnMext T ω₀ β q (Sum.inl i) (Sum.inl j)
  let Bext : Matrix (Fin p_cnt) (Fin q_cnt) ℝ := fun i j => fnMext T ω₀ β q (Sum.inl i) (Sum.inr j)
  let Cext : Matrix (Fin q_cnt) (Fin p_cnt) ℝ := fun i j => fnMext T ω₀ β q (Sum.inr i) (Sum.inl j)
  let Qext : Matrix (Fin q_cnt) (Fin q_cnt) ℝ := fun i j => fnMext T ω₀ β q (Sum.inr i) (Sum.inr j)
  have hcard_le := fnCard_le T ω₀
  have hgood_iff (ξ : Fin (fnJc T ω₀).card → Bool) :
      goodExt ξ ↔ ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
        ∃ k ∈ Finset.range (netVerts d l S + 1),
          ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[k]) v ∈ layeredPinSet d l S T := by
    constructor
    · intro h v hv
      have hvBc : v ∈ fnBc T ω₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      obtain ⟨k, hk, i, hi⟩ := h ((fnEV T ω₀).symm ⟨v, hvBc⟩)
      refine ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ?_⟩
      have hev := fnNetExt_iter T ω₀ hT ξ k ((fnEV T ω₀).symm ⟨v, hvBc⟩)
      simp only [Equiv.apply_symm_apply, hi] at hev
      rw [← hev]
      exact (fnEP T i).2
    · intro h u
      have huB : (fnEV T ω₀ u).1 ∉ discBlocked d l S T ω₀ :=
        (Finset.mem_sdiff.mp (fnEV T ω₀ u).2).2
      obtain ⟨k, _, hkP⟩ := h (fnEV T ω₀ u).1 huB
      let eFin : fnV T ω₀ ≃ Fin (p_cnt + q_cnt) := Fintype.equivFinOfCardEq (by simp [fnV, p_cnt, q_cnt])
      obtain ⟨k', hk', heqk⟩ := orbitBound_fin
        (fun x => eFin (fnNetExt T ω₀ ξ (eFin.symm x))) (eFin u) k
      have hiter_fin : ∀ r : ℕ,
          ((fun x => eFin (fnNetExt T ω₀ ξ (eFin.symm x)))^[r]) (eFin u) =
            eFin (((fun z => fnNetExt T ω₀ ξ z)^[r]) u) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Equiv.symm_apply_apply]
      rw [hiter_fin, hiter_fin] at heqk
      have hu_eq : ((fun z => fnNetExt T ω₀ ξ z)^[k']) u = ((fun z => fnNetExt T ω₀ ξ z)^[k]) u :=
        eFin.injective heqk
      have hk'P : (fnEV T ω₀ (((fun z => fnNetExt T ω₀ ξ z)^[k']) u)).1 ∈ layeredPinSet d l S T := by
        rw [hu_eq, fnNetExt_iter T ω₀ hT]; exact hkP
      refine ⟨k', hk', (fnEP T).symm ⟨_, hk'P⟩, ?_⟩
      apply (fnEV T ω₀).injective; apply Subtype.ext; simp [fnEV]
  have hZext_eq : Zext = ∑ ω : Fin (netSwitches d l S) → Bool,
      if (∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
          ∃ k ∈ Finset.range (netVerts d l S + 1),
            ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T)
      then (if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j
        then ∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
          if ω j then swProb d l S β q j else 1 - swProb d l S β q j else 0)
      else 0 := by
    have hrhs : (∑ ω : Fin (netSwitches d l S) → Bool,
        if (∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
            ∃ k ∈ Finset.range (netVerts d l S + 1),
              ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T)
        then (if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j
          then ∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
            if ω j then swProb d l S β q j else 1 - swProb d l S β q j else 0)
        else 0) =
      ∑ ω : Fin (netSwitches d l S) → Bool,
        if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j then
          (if ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
              ∃ k ∈ Finset.range (netVerts d l S + 1),
                ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T
            then ∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
              if ω j then swProb d l S β q j else 1 - swProb d l S β q j else 0)
        else 0 := Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl
    rw [hrhs, fnSum_agree T ω₀]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hg : goodExt ξ
    · rw [ite_eq_left hg, ite_eq_left ((hgood_iff ξ).mp hg), fnExtend_mass T ω₀ β q ξ]; rfl
    · rw [ite_eq_right hg, ite_eq_right (mt (hgood_iff ξ).mpr hg)]
  have hZext_pos : 0 < Zext := hZext_eq.symm ▸ hZres_pos
  obtain ⟨_, hdet_pos, _, _, hH_avg, _⟩ := hnextPin.2.2 hZext_pos
  let Hext := Aext + Bext * (1 - Qext)⁻¹ * Cext
  let etaP : Fin p_cnt → ℝ := fun i => if (fnEP T i).1 ∈ layeredTestSet d l S T then 1 else 0
  -- Compare `hitExt` with `layeredNextPin_mem_testSet_iff`
  have hhit_match (ξ : Fin (fnJc T ω₀).card → Bool) {x : X d l} (hx : x ∈ T) :
      let jx : Fin p_cnt := (fnEP T).symm ⟨vReal d l S 0 x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
      (∑ i : Fin p_cnt, etaP i * Sext ξ i jx) =
        if nextPinHitT d l (layeredEdgePerm d l S (fnExtend T ω₀ ξ))
            (fun y => fnExtend T ω₀ ξ (swSeam d l S y)) T x then (1 : ℝ) else 0 := by
    intro jx
    have hjx_val : (fnEV T ω₀ (Sum.inl jx)).1 = vReal d l S 0 x := by simp [fnEV, jx]
    let L1 := (List.range (p_cnt + q_cnt + 1)).filter fun k =>
      decide (0 < k ∧ ∃ i : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[k]) (Sum.inl jx) = Sum.inl i)
    let L2 := (List.range (netVerts d l S + 1)).filter fun k =>
      decide (0 < k ∧ ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[k]) (vReal d l S 0 x) ∈
        layeredPinSet d l S T)
    have hpred (k : ℕ) :
        (∃ i : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[k]) (Sum.inl jx) = Sum.inl i) ↔
          ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[k]) (vReal d l S 0 x) ∈
            layeredPinSet d l S T := by
      rw [← hjx_val, ← fnNetExt_iter T ω₀ hT ξ k (Sum.inl jx)]
      cases ((fun z => fnNetExt T ω₀ ξ z)^[k]) (Sum.inl jx) with
      | inl i => simp [fnEV, (fnEP T i).2]
      | inr i =>
        have hnotP : (fnEQ T ω₀ i).1 ∉ layeredPinSet d l S T :=
          (Finset.mem_sdiff.mp (fnEQ T ω₀ i).2).2
        simp [fnEV, hnotP]
    have hL1_ne : L1 ≠ [] := by
      obtain ⟨r, hrpos, hrle, hreq⟩ := exists_pos_iterate_eq_of_perm (fnNetExt T ω₀ ξ) (Sum.inl jx)
      have hrc : r ≤ p_cnt + q_cnt := by simpa [fnV, p_cnt, q_cnt] using hrle
      intro hemp
      have hmem : r ∈ L1 := List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hrpos, jx, hreq⟩⟩
      rw [hemp] at hmem; cases hmem
    have hhead_eq : hitExt ξ jx = L2.headD (netVerts d l S) := by
      cases hL1 : L1 with
      | nil => exact (hL1_ne hL1).elim
      | cons k0 tl1 =>
        have hk0_f := List.mem_filter.mp (show k0 ∈ L1 by rw [hL1]; simp)
        have hk0_lt : k0 < p_cnt + q_cnt + 1 := List.mem_range.mp hk0_f.1
        have hk0_p : 0 < k0 ∧ ∃ i : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[k0]) (Sum.inl jx) = Sum.inl i :=
          of_decide_eq_true hk0_f.2
        have hk0_in2 : k0 ∈ L2 := List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk0_p.1, (hpred k0).mp hk0_p.2⟩⟩
        cases hL2 : L2 with
        | nil => rw [hL2] at hk0_in2; cases hk0_in2
        | cons k2 tl2 =>
          change L1.headD (p_cnt + q_cnt) = (k2 :: tl2).headD (netVerts d l S)
          rw [hL1]; simp only [List.headD_cons]
          have hk2_f := List.mem_filter.mp (show k2 ∈ L2 by rw [hL2]; simp)
          have hk2_p : 0 < k2 ∧ ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[k2]) (vReal d l S 0 x) ∈
              layeredPinSet d l S T := of_decide_eq_true hk2_f.2
          have hle1 : k2 ≤ k0 := by
            have hpw : L2.Pairwise (· < ·) := (List.pairwise_lt_range (n := netVerts d l S + 1)).filter _
            rw [hL2] at hpw hk0_in2
            rcases List.mem_cons.mp hk0_in2 with rfl | hr
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hpw).1 k0 hr)
          have hk2_in1 : k2 ∈ L1 := List.mem_filter.mpr
            ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk2_p.1, (hpred k2).mpr hk2_p.2⟩⟩
          have hle2 : k0 ≤ k2 := by
            have hpw : L1.Pairwise (· < ·) := (List.pairwise_lt_range (n := p_cnt + q_cnt + 1)).filter _
            rw [hL1] at hpw hk2_in1
            rcases List.mem_cons.mp hk2_in1 with rfl | hr
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hpw).1 k2 hr)
          omega
    have hex_i0 : ∃ i0 : Fin p_cnt, ((fun z => fnNetExt T ω₀ ξ z)^[hitExt ξ jx]) (Sum.inl jx) = Sum.inl i0 := by
      cases hL1 : L1 with
      | nil => exact (hL1_ne hL1).elim
      | cons k0 tl1 =>
        have hk0 : hitExt ξ jx = k0 := by change L1.headD _ = k0; rw [hL1]; rfl
        rw [hk0]
        exact (of_decide_eq_true (List.mem_filter.mp (show k0 ∈ L1 by rw [hL1]; simp)).2).2
    obtain ⟨i0, hi0⟩ := hex_i0
    have hsum_val : (∑ i : Fin p_cnt, etaP i * Sext ξ i jx) = etaP i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [Sext, hi0]
      · intro i _ hne; simp [Sext, hi0, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_val]
    have hmem_iff : (fnEP T i0).1 ∈ layeredTestSet d l S T ↔
        nextPinHitT d l (layeredEdgePerm d l S (fnExtend T ω₀ ξ))
          (fun y => fnExtend T ω₀ ξ (swSeam d l S y)) T x := by
      have h1 : (fnEP T i0).1 =
          ((fun z => layeredNet d l S (fnExtend T ω₀ ξ) z)^[L2.headD (netVerts d l S)]) (vReal d l S 0 x) := by
        rw [← hhead_eq, ← hjx_val, ← fnNetExt_iter T ω₀ hT ξ (hitExt ξ jx) (Sum.inl jx), hi0]
        rfl
      rw [h1]
      exact layeredNextPin_mem_testSet_iff hS hd T (fnExtend T ω₀ ξ) hx
    dsimp only [etaP]
    by_cases hc : (fnEP T i0).1 ∈ layeredTestSet d l S T
    · rw [ite_eq_left hc, ite_eq_left (hmem_iff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hmem_iff.mpr hc)]
  -- Map `x ∈ T` into `Fin p_cnt`
  let jOf : X d l → Fin p_cnt := fun x =>
    if hx : x ∈ T then
      (fnEP T).symm ⟨vReal d l S 0 x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
    else (fnEP T).symm ⟨vAux d l S x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hjOf_inj : Set.InjOn jOf (T : Set (X d l)) := by
    intro x hx y hy hxy
    have hx' : x ∈ T := hx
    have hy' : y ∈ T := hy
    simp only [jOf, dite_eq_left hx', dite_eq_left hy'] at hxy
    have h1 := congrArg (fun j => (fnEP T j).1) hxy
    simp only [Equiv.apply_symm_apply] at h1
    exact congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective h1))
  have hsupp_etaP : ∀ i : Fin p_cnt, etaP i ≠ 0 → i ∈ T.image jOf := by
    intro i hi
    have hiT : (fnEP T i).1 ∈ layeredTestSet d l S T := by
      by_contra hnot; exact hi (by simp [etaP, hnot])
    rcases Finset.mem_image.mp hiT with ⟨x, hxT, hx_eq⟩
    refine Finset.mem_image.mpr ⟨x, hxT, ?_⟩
    simp only [jOf, dite_eq_left hxT]
    apply (fnEP T).injective; apply Subtype.ext; simp [hx_eq]
  -- Rewrite LHS as `∑ i, etaP i * Hext.mulVec etaP i`
  have hLHS_eq_H :
      (∑ ω : Fin (netSwitches d l S) → Bool,
        (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω / Z else 0) *
          (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x
            then (1 : ℝ) else 0)) =
      ∑ i : Fin p_cnt, etaP i * Hext.mulVec etaP i := by
    have hstep1 :
        (∑ ω : Fin (netSwitches d l S) → Bool,
          (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω / Z else 0) *
            (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x
              then (1 : ℝ) else 0)) =
        ∑ ξ : Fin (fnJc T ω₀).card → Bool,
          (if goodExt ξ then fnMassExt T ω₀ β q ξ / Zext else 0) *
            (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S (fnExtend T ω₀ ξ))
                (fun y => fnExtend T ω₀ ξ (swSeam d l S y)) T x then (1 : ℝ) else 0) := by
      have hrw (ω : Fin (netSwitches d l S) → Bool) :
          (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω / Z else 0) =
          if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j then
            (if ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
                ∃ k ∈ Finset.range (netVerts d l S + 1),
                  ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T
              then (∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
                if ω j then swProb d l S β q j else 1 - swProb d l S β q j) / Zext else 0)
          else 0 := by
        have hce : (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω else 0) / Z =
            (if ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
                ∃ k ∈ Finset.range (netVerts d l S + 1),
                  ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T
              then (if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j
                then ∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
                  if ω j then swProb d l S β q j else 1 - swProb d l S β q j else 0)
              else 0) / Zext := by
          rw [hZext_eq]
          exact hcond_eq ω
        have h1 : (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω / Z else 0) =
            (if discExposure d l S T ω = discExposure d l S T ω₀ then swMass d l S β q ω else 0) / Z := by
          split_ifs <;> simp
        rw [h1, hce]
        split_ifs <;> simp
      simp_rw [hrw]
      have hpull : (∑ ω : Fin (netSwitches d l S) → Bool,
          (if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j then
            (if ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
                ∃ k ∈ Finset.range (netVerts d l S + 1),
                  ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T
              then (∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
                if ω j then swProb d l S β q j else 1 - swProb d l S β q j) / Zext else 0)
          else 0) *
            (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x
              then (1 : ℝ) else 0)) =
        ∑ ω : Fin (netSwitches d l S) → Bool,
          if ∀ j ∈ discUsed d l S (discBlocked d l S T ω₀), ω j = ω₀ j then
            (if ∀ v : Fin (netVerts d l S), v ∉ discBlocked d l S T ω₀ →
                ∃ k ∈ Finset.range (netVerts d l S + 1),
                  ((fun z => layeredNet d l S ω z)^[k]) v ∈ layeredPinSet d l S T
              then (∏ j ∈ Finset.univ \ discUsed d l S (discBlocked d l S T ω₀),
                if ω j then swProb d l S β q j else 1 - swProb d l S β q j) / Zext else 0) *
            (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) T x
              then (1 : ℝ) else 0)
          else 0 := Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
      rw [hpull, fnSum_agree T ω₀]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      congr 1
      by_cases hg : goodExt ξ
      · rw [ite_eq_left hg, ite_eq_left ((hgood_iff ξ).mp hg), fnExtend_mass T ω₀ β q ξ]; rfl
      · rw [ite_eq_right hg, ite_eq_right (mt (hgood_iff ξ).mpr hg)]
    rw [hstep1]
    have hinner (ξ : Fin (fnJc T ω₀).card → Bool) :
        (∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S (fnExtend T ω₀ ξ))
            (fun y => fnExtend T ω₀ ξ (swSeam d l S y)) T x then (1 : ℝ) else 0) =
        ∑ j : Fin p_cnt, (∑ i : Fin p_cnt, etaP i * Sext ξ i j) * etaP j := by
      rw [← Finset.sum_subset (Finset.subset_univ (T.image jOf))
        (fun j _ hnot => by
          have : etaP j = 0 := by by_contra hne; exact hnot (hsupp_etaP j hne)
          simp [this])]
      rw [Finset.sum_image (fun x hx y hy h => hjOf_inj hx hy h)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hjx : jOf x = (fnEP T).symm ⟨vReal d l S 0 x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩ := by
        simp [jOf, hx]
      have heta_one : etaP (jOf x) = 1 := by
        simp only [etaP, hjx, Equiv.apply_symm_apply]
        exact ite_eq_left (Finset.mem_image_of_mem _ hx)
      rw [heta_one, mul_one, hjx]
      exact (hhit_match ξ hx).symm
    simp_rw [hinner]
    have hH_entry (i j : Fin p_cnt) :
        Hext i j = ∑ ξ : Fin (fnJc T ω₀).card → Bool,
          (if goodExt ξ then fnMassExt T ω₀ β q ξ / Zext else 0) * Sext ξ i j := by
      have h1 : (∑ ξ : Fin (fnJc T ω₀).card → Bool,
          (if goodExt ξ then fnMassExt T ω₀ β q ξ / Zext else 0) • Sext ξ) i j = Hext i j :=
        congrFun (congrFun hH_avg i) j
      rw [Matrix.sum_apply] at h1
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    calc ∑ ξ : Fin (fnJc T ω₀).card → Bool,
            (if goodExt ξ then fnMassExt T ω₀ β q ξ / Zext else 0) *
              ∑ j : Fin p_cnt, (∑ i : Fin p_cnt, etaP i * Sext ξ i j) * etaP j
        = ∑ j : Fin p_cnt, ∑ i : Fin p_cnt,
            etaP i * (∑ ξ : Fin (fnJc T ω₀).card → Bool,
              (if goodExt ξ then fnMassExt T ω₀ β q ξ / Zext else 0) * Sext ξ i j) * etaP j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ∑ i : Fin p_cnt, ∑ j : Fin p_cnt, etaP i * Hext i j * etaP j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH_entry i j]
      _ = ∑ i : Fin p_cnt, etaP i * Hext.mulVec etaP i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS_eq_H]
  -- Define backward harmonic function `φ` on layers `0..M` from `fS = retVecX (discKernel ω₀) q T`
  have hKds : isDoublyStoch (discKernel d l S β T ω₀) := isDoublyStoch_discKernel hS hβ T ω₀
  have hkrk := killedReturnKernel_X hKds hq0 hq1 hT
  set fS : X d l → ℝ := retVecX (discKernel d l S β T ω₀) q T
  let φ : Fin (S * (d * V d l) + 1) → X d l → ℝ := fun k =>
    (1 - q) • ((discTailKernel d l S β T ω₀ k.val).transpose.mulVec fS)
  have hφ_last (x : X d l) : φ (Fin.last _) x = (1 - q) * fS x := by
    dsimp only [φ]
    rw [Fin.val_last, discTailKernel_last, Matrix.transpose_one, Matrix.one_mulVec]
    rfl
  have hφ_step (k : Fin (S * (d * V d l))) (x : X d l) :
      φ k.castSucc x = (discStepMat d l S β T ω₀ k).transpose.mulVec (φ k.succ) x := by
    dsimp only [φ]
    rw [Fin.val_castSucc, Fin.val_succ, discTailKernel_castSucc, Matrix.transpose_mul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hφ_zero_notT {x : X d l} (hx : x ∉ T) : φ 0 x = fS x := by
    dsimp only [φ]
    have h1 := hkrk.2.2.2.1 x hx
    rw [h1]
    simp [discKernel, Fin.val_zero, Matrix.transpose_smul, Matrix.smul_mulVec]
  let ψ : Fin q_cnt → ℝ := fun i =>
    match (vEnc d l S).symm (fnEQ T ω₀ i).1 with
    | Sum.inl (k, x) => φ k x
    | Sum.inr _ => 0
  have hsum_castSucc (v : fnV T ω₀) (k : Fin (S * (d * V d l))) (x : X d l)
      (hv : (fnEV T ω₀ v).1 = vReal d l S k.castSucc x) :
      (∑ i : Fin p_cnt, fnMext T ω₀ β q (Sum.inl i) v * etaP i) = 0 ∧
      (∑ j : Fin q_cnt, fnMext T ω₀ β q (Sum.inr j) v * ψ j) = φ k.castSucc x := by
    have hxnotB : x ∉ discBlockedLayer d l S T ω₀ k.castSucc := by
      have hvnotB : vReal d l S k.castSucc x ∉ discBlocked d l S T ω₀ :=
        hv ▸ (Finset.mem_sdiff.mp (fnEV T ω₀ v).2).2
      simpa [discBlockedLayer] using hvnotB
    constructor
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [fnMext_castSucc T ω₀ hT β q (Sum.inl i) v k x hv]
      have hiP : (fnEV T ω₀ (Sum.inl i)).1 ∈ layeredPinSet d l S T := (fnEP T i).2
      rcases Finset.mem_union.mp hiP with haux | htest
      · rcases Finset.mem_image.mp haux with ⟨z, _, hz⟩
        have : (vEnc d l S).symm (fnEV T ω₀ (Sum.inl i)).1 = Sum.inr z := by rw [← hz]; simp [vAux]
        simp [this]
      · rcases Finset.mem_image.mp htest with ⟨z, _, hz⟩
        have : (vEnc d l S).symm (fnEV T ω₀ (Sum.inl i)).1 = Sum.inl (0, z) := by rw [← hz]; simp [vReal]
        rw [this]
        have hne : (0 : Fin (S * (d * V d l) + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp [hne]
    · have hvReal_succ_notP (y : X d l) : vReal d l S k.succ y ∉ layeredPinSet d l S T := by
        simp only [layeredPinSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          not_or, not_exists, not_and]
        refine ⟨fun z h => (by cases (vEnc d l S).injective h), fun z _ h => ?_⟩
        have hk0 : (0 : Fin (S * (d * V d l) + 1)) = k.succ :=
          congrArg Prod.fst (Sum.inl.inj ((vEnc d l S).injective h))
        exact Fin.succ_ne_zero k hk0.symm
      rw [hφ_step k x]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      let S_ok : Finset (X d l) := Finset.univ.filter fun y => y ∉ discBlockedLayer d l S T ω₀ k.succ
      have hsum_drop : (∑ y : X d l, discStepMat d l S β T ω₀ k y x * φ k.succ y) =
          ∑ y ∈ S_ok, discStepMat d l S β T ω₀ k y x * φ k.succ y := by
        rw [← Finset.sum_subset (Finset.subset_univ S_ok)]
        intro y _ hnot
        have hyB : y ∈ discBlockedLayer d l S T ω₀ k.succ := by
          by_contra h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [discStepMat_zero_of_notMem_mem k hxnotB hyB, zero_mul]
      rw [hsum_drop]
      let Q_layer : Finset (Fin q_cnt) := Finset.univ.filter fun j =>
        match (vEnc d l S).symm (fnEQ T ω₀ j).1 with
        | Sum.inl (k', _) => k' = k.succ
        | Sum.inr _ => False
      have hLHS_filter : (∑ j : Fin q_cnt, fnMext T ω₀ β q (Sum.inr j) v * ψ j) =
          ∑ j ∈ Q_layer, fnMext T ω₀ β q (Sum.inr j) v * ψ j := by
        rw [← Finset.sum_subset (Finset.subset_univ Q_layer)]
        intro j _ hnot
        rw [fnMext_castSucc T ω₀ hT β q (Sum.inr j) v k x hv]
        change (match (vEnc d l S).symm (fnEQ T ω₀ j).1 with
          | Sum.inl (k', y) => if k' = k.succ then discStepMat d l S β T ω₀ k y x else 0
          | Sum.inr _ => 0) * ψ j = 0
        cases hj : (vEnc d l S).symm (fnEQ T ω₀ j).1 with
        | inl p' =>
          rcases p' with ⟨k', y⟩
          have hne : k' ≠ k.succ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj, h]⟩)
          simp [hne]
        | inr _ => simp
      rw [hLHS_filter]
      refine (Finset.sum_bij (fun (y : X d l) (hy : y ∈ S_ok) =>
        have hyBc : vReal d l S k.succ y ∈ fnBc T ω₀ := by
          have hy' := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB => hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩
        (fnEQ T ω₀).symm ⟨vReal d l S k.succ y, Finset.mem_sdiff.mpr ⟨hyBc, hvReal_succ_notP y⟩⟩)
        ?_ ?_ ?_ ?_).symm
      · intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [vReal]
      · intro y₁ _ y₂ _ heq
        have h1 := congrArg (fun j => (fnEQ T ω₀ j).1) heq
        simp only [Equiv.apply_symm_apply] at h1
        exact congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective h1))
      · intro j hj
        have hjf := (Finset.mem_filter.mp hj).2
        cases hdec : (vEnc d l S).symm (fnEQ T ω₀ j).1 with
        | inr _ => simp [hdec] at hjf
        | inl p' =>
          rcases p' with ⟨k', y⟩
          simp only [hdec] at hjf
          subst hjf
          have heqj : (fnEQ T ω₀ j).1 = vReal d l S k.succ y := by
            have := congrArg (vEnc d l S) hdec; simpa [vReal] using this
          have hyS : y ∈ S_ok := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hyB => ?_⟩
            have hB : vReal d l S k.succ y ∈ discBlocked d l S T ω₀ := (Finset.mem_filter.mp hyB).2
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (fnEQ T ω₀ j).2).1).2 (heqj ▸ hB)
          refine ⟨y, hyS, ?_⟩
          apply (fnEQ T ω₀).injective; apply Subtype.ext; simp [heqj]
      · intro y hy
        have hyBc : vReal d l S k.succ y ∈ fnBc T ω₀ := by
          have hy' := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB => hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩
        have hyQv : vReal d l S k.succ y ∈ fnQv T ω₀ := Finset.mem_sdiff.mpr ⟨hyBc, hvReal_succ_notP y⟩
        rw [fnMext_castSucc T ω₀ hT β q (Sum.inr _) v k x hv]
        dsimp only [ψ]
        change discStepMat d l S β T ω₀ k y x * φ k.succ y = _
        have hsymm : (vEnc d l S).symm (fnEV T ω₀ (Sum.inr ((fnEQ T ω₀).symm ⟨vReal d l S k.succ y, hyQv⟩))).1 =
            Sum.inl (k.succ, y) := by simp [fnEV, vReal]
        have hsymm' : (vEnc d l S).symm (fnEQ T ω₀ ((fnEQ T ω₀).symm ⟨vReal d l S k.succ y, hyQv⟩)).1 =
            Sum.inl (k.succ, y) := by simp [vReal]
        rw [hsymm, hsymm']
        simp
  -- Verify `((1 - Qext).transpose).mulVec ψ = Bext.transpose.mulVec etaP`
  have hψ_eq : ((1 - Qext).transpose).mulVec ψ = Bext.transpose.mulVec etaP := by
    funext j
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply]
    suffices h : ψ j = (Bext.transpose.mulVec etaP) j + (Qext.transpose.mulVec ψ) j by linarith
    have hRHS_expand : (Bext.transpose.mulVec etaP) j + (Qext.transpose.mulVec ψ) j =
        (∑ i : Fin p_cnt, fnMext T ω₀ β q (Sum.inl i) (Sum.inr j) * etaP i) +
        (∑ r : Fin q_cnt, fnMext T ω₀ β q (Sum.inr r) (Sum.inr j) * ψ r) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rfl
    rw [hRHS_expand]
    cases hdec : (vEnc d l S).symm (fnEQ T ω₀ j).1 with
    | inr z =>
      have heqz : (fnEQ T ω₀ j).1 = vAux d l S z := by
        have := congrArg (vEnc d l S) hdec; simpa [vAux] using this
      exact absurd (heqz ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
        (Finset.mem_sdiff.mp (fnEQ T ω₀ j).2).2
    | inl p' =>
      rcases p' with ⟨k, x⟩
      have heqv : (fnEV T ω₀ (Sum.inr j)).1 = vReal d l S k x := by
        have := congrArg (vEnc d l S) hdec; simpa [fnEV, vReal] using this
      have hψj : ψ j = φ k x := by simp [ψ, hdec]
      rw [hψj]
      revert heqv
      refine Fin.lastCases ?_ ?_ k
      · intro heqv
        rw [hφ_last]
        have hPsum : (∑ i : Fin p_cnt, fnMext T ω₀ β q (Sum.inl i) (Sum.inr j) * etaP i) =
            if x ∈ T then 1 - q else 0 := by
          have hterm (i : Fin p_cnt) :
              fnMext T ω₀ β q (Sum.inl i) (Sum.inr j) * etaP i =
                (1 - q) * (if (fnEP T i).1 = vReal d l S 0 x then etaP i else 0) := by
            rw [fnMext_last T ω₀ hT β q (Sum.inl i) (Sum.inr j) x heqv]
            have haux_eta : (if (fnEP T i).1 = vAux d l S x then (1 : ℝ) else 0) * etaP i = 0 := by
              by_cases h : (fnEP T i).1 = vAux d l S x
              · have hnotT : (fnEP T i).1 ∉ layeredTestSet d l S T := by
                  rw [h]; simp only [layeredTestSet, Finset.mem_image, not_exists, not_and]
                  intro z _ hz; cases (vEnc d l S).injective hz
                simp [etaP, hnotT]
              · simp [h]
            have h1 : (q * (if (fnEV T ω₀ (Sum.inl i)).1 = vAux d l S x then (1 : ℝ) else 0) +
                (1 - q) * (if (fnEV T ω₀ (Sum.inl i)).1 = vReal d l S 0 x then (1 : ℝ) else 0)) * etaP i =
                q * ((if (fnEP T i).1 = vAux d l S x then (1 : ℝ) else 0) * etaP i) +
                (1 - q) * ((if (fnEP T i).1 = vReal d l S 0 x then (1 : ℝ) else 0) * etaP i) := by
              change (q * (if (fnEP T i).1 = vAux d l S x then (1 : ℝ) else 0) +
                (1 - q) * (if (fnEP T i).1 = vReal d l S 0 x then (1 : ℝ) else 0)) * etaP i = _
              ring
            rw [h1, haux_eta, mul_zero, zero_add]
            split_ifs <;> simp
          simp_rw [hterm, ← Finset.mul_sum]
          by_cases hxT : x ∈ T
          · rw [ite_eq_left hxT]
            let i0 : Fin p_cnt := (fnEP T).symm ⟨vReal d l S 0 x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxT)⟩
            rw [Finset.sum_eq_single i0]
            · simp only [i0, etaP, Equiv.apply_symm_apply, ↓reduceIte, layeredTestSet]
              rw [ite_eq_left (Finset.mem_image_of_mem _ hxT), mul_one]
            · intro i _ hne
              have hne' : (fnEP T i).1 ≠ vReal d l S 0 x := fun h => hne (by
                apply (fnEP T).injective; apply Subtype.ext; simp [i0, h])
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hxT]
            have hzero : (∑ i : Fin p_cnt, if (fnEP T i).1 = vReal d l S 0 x then etaP i else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases h : (fnEP T i).1 = vReal d l S 0 x
              · have hnotT : (fnEP T i).1 ∉ layeredTestSet d l S T := by
                  rw [h]; simp only [layeredTestSet, Finset.mem_image, not_exists, not_and]
                  intro z hzT hz
                  have hzx : z = x := congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective hz))
                  exact hxT (hzx ▸ hzT)
                simp [etaP, hnotT]
              · simp [h]
            rw [hzero, mul_zero]
        have hQsum : (∑ r : Fin q_cnt, fnMext T ω₀ β q (Sum.inr r) (Sum.inr j) * ψ r) =
            if x ∈ T then 0 else (1 - q) * fS x := by
          have hterm (r : Fin q_cnt) :
              fnMext T ω₀ β q (Sum.inr r) (Sum.inr j) * ψ r =
                (1 - q) * (if (fnEQ T ω₀ r).1 = vReal d l S 0 x then ψ r else 0) := by
            rw [fnMext_last T ω₀ hT β q (Sum.inr r) (Sum.inr j) x heqv]
            have hnotAux : (fnEQ T ω₀ r).1 ≠ vAux d l S x := fun h =>
              (Finset.mem_sdiff.mp (fnEQ T ω₀ r).2).2
                (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
            change (q * (if (fnEQ T ω₀ r).1 = vAux d l S x then (1 : ℝ) else 0) +
                (1 - q) * (if (fnEQ T ω₀ r).1 = vReal d l S 0 x then (1 : ℝ) else 0)) * ψ r = _
            rw [ite_eq_right hnotAux, mul_zero, zero_add]
            split_ifs <;> simp
          simp_rw [hterm, ← Finset.mul_sum]
          by_cases hxT : x ∈ T
          · rw [ite_eq_left hxT]
            have hzero : (∑ r : Fin q_cnt, if (fnEQ T ω₀ r).1 = vReal d l S 0 x then ψ r else 0) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              have hne : (fnEQ T ω₀ r).1 ≠ vReal d l S 0 x := fun h =>
                (Finset.mem_sdiff.mp (fnEQ T ω₀ r).2).2
                  (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxT))
              simp [hne]
            rw [hzero, mul_zero]
          · rw [ite_eq_right hxT]
            have hx0Bc : vReal d l S 0 x ∈ fnBc T ω₀ := by
              have hvnotB : vReal d l S (Fin.last _) x ∉ discBlocked d l S T ω₀ := by
                rw [← heqv]; exact (Finset.mem_sdiff.mp (fnEV T ω₀ (Sum.inr j)).2).2
              have hxnotB0 : x ∉ discBlocked0 d l S T ω₀ := by
                rw [← discBlockedLayer_last.1]; simpa [discBlockedLayer] using hvnotB
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB => hxnotB0 ?_⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
            have hx0notP : vReal d l S 0 x ∉ layeredPinSet d l S T := by
              simp only [layeredPinSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, not_or, not_exists, not_and]
              refine ⟨fun z h => (by cases (vEnc d l S).injective h), fun z hzT hz => ?_⟩
              have hzx : z = x := congrArg Prod.snd (Sum.inl.inj ((vEnc d l S).injective hz))
              exact hxT (hzx ▸ hzT)
            let r0 : Fin q_cnt := (fnEQ T ω₀).symm ⟨vReal d l S 0 x, Finset.mem_sdiff.mpr ⟨hx0Bc, hx0notP⟩⟩
            rw [Finset.sum_eq_single r0]
            · simp only [r0, Equiv.apply_symm_apply, ↓reduceIte]
              have hψr0 : ψ r0 = φ 0 x := by simp [ψ, r0, vReal]
              rw [hψr0, hφ_zero_notT hxT]
            · intro r _ hne
              have hne' : (fnEQ T ω₀ r).1 ≠ vReal d l S 0 x := fun h => hne (by
                apply (fnEQ T ω₀).injective; apply Subtype.ext; simp [r0, h])
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hPsum, hQsum]
        by_cases hxT : x ∈ T
        · simp only [hxT, ↓reduceIte, add_zero, hkrk.2.2.1 x hxT, mul_one]
        · simp only [hxT, ↓reduceIte, zero_add]
      · intro k' heqv
        have hcs := hsum_castSucc (Sum.inr j) k' x heqv
        rw [hcs.1, hcs.2, zero_add]
  have hQ_inv_mul : ((1 - Qext)⁻¹).transpose * (1 - Qext).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv (1 - Qext) (isUnit_iff_ne_zero.mpr hdet_pos.ne'),
      Matrix.transpose_one]
  have hψ_sol : ψ = ((1 - Qext)⁻¹).transpose.mulVec (Bext.transpose.mulVec etaP) := by
    rw [← hψ_eq, Matrix.mulVec_mulVec, hQ_inv_mul, Matrix.one_mulVec]
  have hH_quad :
      (∑ i : Fin p_cnt, etaP i * Hext.mulVec etaP i) =
        ∑ i : Fin p_cnt, (Aext.transpose.mulVec etaP i + Cext.transpose.mulVec ψ i) * etaP i := by
    have h1 : Hext.mulVec etaP = Aext.mulVec etaP + (Bext * (1 - Qext)⁻¹ * Cext).mulVec etaP := by
      dsimp only [Hext]; rw [Matrix.add_mulVec]
    rw [h1]
    simp_rw [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact ipX_mulVec_eq_transpose Aext etaP etaP
    · calc ∑ i : Fin p_cnt, etaP i * (Bext * (1 - Qext)⁻¹ * Cext).mulVec etaP i
          = ∑ i : Fin p_cnt, etaP i * Bext.mulVec (((1 - Qext)⁻¹).mulVec (Cext.mulVec etaP)) i := by
            simp only [← Matrix.mulVec_mulVec]
        _ = ∑ r : Fin q_cnt, Bext.transpose.mulVec etaP r *
              ((1 - Qext)⁻¹).mulVec (Cext.mulVec etaP) r :=
            ipX_mulVec_eq_transpose Bext etaP _
        _ = ∑ r : Fin q_cnt, ((1 - Qext)⁻¹).transpose.mulVec (Bext.transpose.mulVec etaP) r *
              Cext.mulVec etaP r :=
            ipX_mulVec_eq_transpose ((1 - Qext)⁻¹) _ _
        _ = ∑ r : Fin q_cnt, ψ r * Cext.mulVec etaP r := by rw [← hψ_sol]
        _ = ∑ i : Fin p_cnt, Cext.transpose.mulVec ψ i * etaP i :=
            ipX_mulVec_eq_transpose Cext ψ etaP
  rw [hH_quad]
  rw [← Finset.sum_subset (Finset.subset_univ (T.image jOf))
    (fun i _ hnot => by
      have : etaP i = 0 := by by_contra hne; exact hnot (hsupp_etaP i hne)
      simp [this])]
  rw [Finset.sum_image (fun x hx y hy h => hjOf_inj hx hy h)]
  have hT_eval :
      (∑ x ∈ T, (Aext.transpose.mulVec etaP (jOf x) + Cext.transpose.mulVec ψ (jOf x)) * etaP (jOf x)) =
      ∑ x ∈ T, φ 0 x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hjx : (fnEV T ω₀ (Sum.inl (jOf x))).1 = vReal d l S 0 x := by simp [fnEV, jOf, hx]
    have heta1 : etaP (jOf x) = 1 := by
      simp only [etaP, jOf, dite_eq_left hx, Equiv.apply_symm_apply]
      exact ite_eq_left (Finset.mem_image_of_mem _ hx)
    rw [heta1, mul_one]
    have h0_cast : (0 : Fin (S * (d * V d l) + 1)) = (⟨0, hMpos⟩ : Fin (S * (d * V d l))).castSucc := rfl
    have hcs := hsum_castSucc (Sum.inl (jOf x)) ⟨0, hMpos⟩ x (h0_cast ▸ hjx)
    have hA_val : Aext.transpose.mulVec etaP (jOf x) =
        ∑ i : Fin p_cnt, fnMext T ω₀ β q (Sum.inl i) (Sum.inl (jOf x)) * etaP i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rfl
    have hC_val : Cext.transpose.mulVec ψ (jOf x) =
        ∑ r : Fin q_cnt, fnMext T ω₀ β q (Sum.inr r) (Sum.inl (jOf x)) * ψ r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rfl
    rw [hA_val, hC_val, hcs.1, hcs.2, zero_add]
    rfl
  rw [hT_eval]
  calc ∑ x ∈ T, φ 0 x
      = ∑ x : X d l, etaX T x * φ 0 x := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [etaX, hx])]
        refine Finset.sum_congr rfl fun x hx => by simp [etaX, hx]
    _ = ∑ x : X d l, (((1 - q) • discKernel d l S β T ω₀).transpose.mulVec fS) x * etaX T x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [φ, discKernel]
        simp only [Fin.val_zero, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        ring
    _ = ipX (((1 - q) • discKernel d l S β T ω₀).mulVec (etaX T)) fS := by
        rw [ipX_comm]
        exact (ipX_mulVec_eq_transpose ((1 - q) • discKernel d l S β T ω₀) fS (etaX T)).symm

/-! ### Section 5: Total discrete expectation and bridge to `jointMeasure d l β q` -/

/-- Bijection `(Fin S × E d l) ≃ Fin (S * (d * V d l))` (for `1 ≤ d`). -/
noncomputable def sliceEdgeIdx {d l S : ℕ} (hd : 1 ≤ d) :
    (Fin S × E d l) ≃ Fin (S * (d * V d l)) :=
  have hdV : 0 < d * V d l := Nat.mul_pos hd (V_pos d l)
  { toFun := fun ⟨s, e⟩ => ⟨s.val * (d * V d l) + (eEquiv d l e).val, by
      have hs := s.isLt; have he := (eEquiv d l e).isLt
      calc s.val * (d * V d l) + (eEquiv d l e).val
          < s.val * (d * V d l) + d * V d l := by omega
        _ = (s.val + 1) * (d * V d l) := by ring
        _ ≤ S * (d * V d l) := Nat.mul_le_mul_right _ hs⟩
    invFun := fun k => (⟨k.val / (d * V d l), Nat.div_lt_of_lt_mul (by
        have hk : k.val < S * (d * V d l) := k.isLt; linarith)⟩, layerEdge d l S k)
    left_inv := fun ⟨s, e⟩ => by
      refine Prod.ext ?_ ?_
      · ext; dsimp only
        rw [mul_comm s.val (d * V d l), Nat.mul_add_div hdV, Nat.div_eq_of_lt (eEquiv d l e).isLt, add_zero]
      · dsimp only [layerEdge]
        have hmod : (s.val * (d * V d l) + (eEquiv d l e).val) % (d * V d l) = (eEquiv d l e).val := by
          rw [mul_comm s.val (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l e).isLt]
        exact (Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod)
    right_inv := fun k => by
      ext; dsimp only [layerEdge]
      simp only [Equiv.apply_symm_apply]
      have := Nat.div_add_mod k.val (d * V d l)
      rw [mul_comm] at this; exact this }

/-- Bijection `((Fin S → E d l → Bool) × (X d l → Bool)) ≃ (Fin (netSwitches d l S) → Bool)`. -/
noncomputable def sliceSwitchEquiv {d l S : ℕ} (hd : 1 ≤ d) :
    ((Fin S → E d l → Bool) × (X d l → Bool)) ≃ (Fin (netSwitches d l S) → Bool) :=
  let eqIdx := sliceEdgeIdx (d := d) (l := l) (S := S) hd
  { toFun := fun ⟨ξ, ωp⟩ j =>
      match (mEnc d l S).symm j with
      | Sum.inl k => ξ (eqIdx.symm k).1 (eqIdx.symm k).2
      | Sum.inr x => ωp x
    invFun := fun ω => (fun s e => ω (swEdge d l S (eqIdx (s, e))), fun x => ω (swSeam d l S x))
    left_inv := fun ⟨ξ, ωp⟩ => by
      ext
      · simp [swEdge]
      · simp [swSeam]
    right_inv := fun ω => by
      funext j
      cases hj : (mEnc d l S).symm j with
      | inl k =>
        have hj' : j = swEdge d l S k := (mEnc d l S).symm.injective (by simp [hj, swEdge])
        rw [hj']
        simp only [swEdge, Equiv.symm_apply_apply]
        exact congrArg ω (congrArg (swEdge d l S) (eqIdx.apply_symm_apply k))
      | inr x =>
        have hj' : j = swSeam d l S x := (mEnc d l S).symm.injective (by simp [hj, swSeam])
        simp only [hj', swSeam, Equiv.symm_apply_apply] }

/-- Coupled map from continuous `(TimedConf (E d l) × (X d l → Bool))` to `S`-slice switch assignments. -/
noncomputable def sliceSwitchMap {d l S : ℕ} (hd : 1 ≤ d) (h : ℝ)
    (ω : TimedConf (E d l) × (X d l → Bool)) : Fin (netSwitches d l S) → Bool :=
  sliceSwitchEquiv hd (sliceBits S h ω.1, ω.2)

lemma measurable_sliceSwitchMap {d l S : ℕ} (hd : 1 ≤ d) (h : ℝ) :
    Measurable (sliceSwitchMap (d := d) (l := l) (S := S) hd h) := by
  have h1 : Measurable (fun ω : TimedConf (E d l) × (X d l → Bool) => (sliceBits S h ω.1, ω.2)) :=
    ((measurable_sliceBits S h).comp measurable_fst).prodMk measurable_snd
  exact Measurable.comp (fun _ _ => MeasurableSet.of_discrete) h1

lemma swMass_sliceSwitchEquiv {d l S : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (ξ : Fin S → E d l → Bool) (ωp : X d l → Bool) :
    swMass d l S β q (sliceSwitchEquiv hd (ξ, ωp)) =
      (∏ s : Fin S, ∏ e : E d l,
        if ξ s e then (1 - Real.exp (-(β / (S : ℝ)))) else Real.exp (-(β / (S : ℝ)))) *
      pinMass d l q ωp := by
  unfold swMass
  rw [← (mEnc d l S).prod_comp, Fintype.prod_sum_type]
  congr 1
  · rw [← (sliceEdgeIdx (d := d) (l := l) (S := S) hd).prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun e _ => ?_
    simp only [sliceSwitchEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, swProb, sub_sub_cancel]
  · unfold pinMass
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [sliceSwitchEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, swProb]

lemma layeredEdgePerm_sliceSwitchEquiv {d l S : ℕ} (hd : 1 ≤ d)
    (ξ : Fin S → E d l → Bool) (ωp : X d l → Bool) :
    layeredEdgePerm d l S (sliceSwitchEquiv hd (ξ, ωp)) = sliceEdgePerm d l S ξ := by
  unfold layeredEdgePerm sliceEdgePerm
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [sliceSwitchEquiv, swEdge, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

lemma integral_sliceSwitchMap_jointMeasure {d l S : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (F : (Fin (netSwitches d l (S + 1)) → Bool) → ℝ) :
    (∫ ω, F (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω) ∂(jointMeasure d l β q)) =
      ∑ ω : Fin (netSwitches d l (S + 1)) → Bool, swMass d l (S + 1) β q ω * F ω := by
  haveI : IsProbabilityMeasure (poisMeasure (E d l) β) := isProbabilityMeasure_poisMeasure hβ.le
  haveI : IsProbabilityMeasure (pinMeasure d l q) := isProbabilityMeasure_pinMeasure hq0 hq1
  haveI : IsProbabilityMeasure (jointMeasure d l β q) := isProbabilityMeasure_jointMeasure hβ.le hq0 hq1
  have hmeas : Measurable (fun ω : TimedConf (E d l) × (X d l → Bool) =>
      F (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω)) :=
    Measurable.comp (fun _ _ => MeasurableSet.of_discrete) (measurable_sliceSwitchMap hd _)
  have hbound : ∃ C : ℝ, ∀ ω, ‖F (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω)‖ ≤ C := by
    refine ⟨∑ ω : Fin (netSwitches d l (S + 1)) → Bool, ‖F ω‖, fun ω => ?_⟩
    exact Finset.single_le_sum (f := fun u => ‖F u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  obtain ⟨C, hC⟩ := hbound
  have hint : Integrable (fun ω => F (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω))
      (jointMeasure d l β q) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hC)
  unfold jointMeasure
  rw [integral_prod _ hint]
  simp_rw [integral_pinMeasure hq0 hq1]
  have hSh : ((S + 1 : ℕ) : ℝ) * (β / ((S + 1 : ℕ) : ℝ)) = β := by
    have hpos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hslice := integral_sliceBits_pois (F := E d l) (S := S + 1) (h := β / ((S + 1 : ℕ) : ℝ))
    (div_nonneg hβ.le (by positivity))
    (fun ξ => ∑ ωp : X d l → Bool, pinMass d l q ωp * F (sliceSwitchEquiv hd (ξ, ωp)))
  rw [hSh] at hslice
  change (∫ ωc, (∑ ωp : X d l → Bool, pinMass d l q ωp *
      F (sliceSwitchEquiv hd (sliceBits (S + 1) (β / ((S + 1 : ℕ) : ℝ)) ωc, ωp)))
      ∂(poisMeasure (E d l) β)) = _
  rw [hslice]
  rw [← (sliceSwitchEquiv (d := d) (l := l) (S := S + 1) hd).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ωp _ => ?_
  rw [swMass_sliceSwitchEquiv hd ξ ωp]
  ring

/-- Total discrete expectation identity on the `(S + 1)`-slice network:
`∑_{x ∈ T} sliceAvg (S+1) β (nextPinHitT ... x) = ∫ ⟨U_S η, f_S⟩ ∂(jointMeasure β q)`. -/
theorem sum_sliceAvg_nextPin_eq_discKernel {d l : ℕ} (hd : 1 ≤ d) {β q : ℝ}
    (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1) {T : Finset (X d l)} (hT : T.Nonempty) (S : ℕ) :
    (∑ x ∈ T, sliceAvg d l (S + 1) β
      (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) =
    ∫ ω, ipX (((1 - q) • discKernel d l (S + 1) β T
        (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω)).mulVec (etaX T))
      (retVecX (discKernel d l (S + 1) β T
        (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω)) q T) ∂(jointMeasure d l β q) := by
  let S1 := S + 1
  have hS1 : 1 ≤ S1 := Nat.succ_pos S
  let Gfn : (Fin (netSwitches d l S1) → Bool) → ℝ := fun ω =>
    ipX (((1 - q) • discKernel d l S1 β T ω).mulVec (etaX T))
      (retVecX (discKernel d l S1 β T ω) q T)
  have hRHS := integral_sliceSwitchMap_jointMeasure (d := d) (l := l) (S := S) hd hβ hq0.le hq1.le Gfn
  rw [hRHS]
  let Xfn : (Fin (netSwitches d l S1) → Bool) → ℝ := fun ω =>
    ∑ x ∈ T, if nextPinHitT d l (layeredEdgePerm d l S1 ω) (fun y => ω (swSeam d l S1 y)) T x
      then (1 : ℝ) else 0
  let Zfn : (Fin (netSwitches d l S1) → Bool) → ℝ := fun ω₀ =>
    ∑ ω : Fin (netSwitches d l S1) → Bool,
      if discExposure d l S1 T ω = discExposure d l S1 T ω₀ then swMass d l S1 β q ω else 0
  have hLHS :
      (∑ x ∈ T, sliceAvg d l S1 β
        (fun σ => ∑ ωp : X d l → Bool, if nextPinHitT d l σ ωp T x then pinMass d l q ωp else 0)) =
      ∑ ω : Fin (netSwitches d l S1) → Bool, swMass d l S1 β q ω * Xfn ω := by
    unfold sliceAvg
    rw [Finset.sum_comm]
    rw [← (sliceSwitchEquiv (d := d) (l := l) (S := S1) hd).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ωp _ => ?_
    rw [swMass_sliceSwitchEquiv hd ξ ωp]
    dsimp only [Xfn]
    rw [layeredEdgePerm_sliceSwitchEquiv hd ξ ωp]
    have hseam : (fun y => sliceSwitchEquiv hd (ξ, ωp) (swSeam d l S1 y)) = ωp := by
      funext y; simp [sliceSwitchEquiv, swSeam]
    rw [hseam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hLHS]
  have hfiber (ω₀ : Fin (netSwitches d l S1) → Bool) :
      0 < Zfn ω₀ ∧
      (∑ ω : Fin (netSwitches d l S1) → Bool,
        (if discExposure d l S1 T ω = discExposure d l S1 T ω₀
          then swMass d l S1 β q ω / Zfn ω₀ else 0) * Xfn ω) = Gfn ω₀ :=
    disc_fiber_nextPin_eq hd hS1 hβ hq0 hq1 hT ω₀
  calc ∑ ω : Fin (netSwitches d l S1) → Bool, swMass d l S1 β q ω * Xfn ω
      = ∑ ω : Fin (netSwitches d l S1) → Bool,
          (swMass d l S1 β q ω * Xfn ω) *
            ((∑ ω₀ : Fin (netSwitches d l S1) → Bool,
              if discExposure d l S1 T ω = discExposure d l S1 T ω₀
              then swMass d l S1 β q ω₀ else 0) / Zfn ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hZeq : (∑ ω₀ : Fin (netSwitches d l S1) → Bool,
            if discExposure d l S1 T ω = discExposure d l S1 T ω₀
            then swMass d l S1 β q ω₀ else 0) = Zfn ω :=
          Finset.sum_congr rfl fun ω₀ _ => by simp only [eq_comm]
        rw [hZeq, div_self (hfiber ω).1.ne', mul_one]
    _ = ∑ ω₀ : Fin (netSwitches d l S1) → Bool,
          swMass d l S1 β q ω₀ *
            (∑ ω : Fin (netSwitches d l S1) → Bool,
              (if discExposure d l S1 T ω = discExposure d l S1 T ω₀
                then swMass d l S1 β q ω / Zfn ω₀ else 0) * Xfn ω) := by
        simp_rw [Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω₀ _ => Finset.sum_congr rfl fun ω _ => ?_
        by_cases heq : discExposure d l S1 T ω = discExposure d l S1 T ω₀
        · have hZeq : Zfn ω = Zfn ω₀ := by dsimp only [Zfn]; rw [heq]
          rw [ite_eq_left heq, ite_eq_left heq, hZeq]
          ring
        · rw [ite_eq_right heq, ite_eq_right heq]; simp
    _ = ∑ ω₀ : Fin (netSwitches d l S1) → Bool, swMass d l S1 β q ω₀ * Gfn ω₀ :=
        Finset.sum_congr rfl fun ω₀ _ => by rw [(hfiber ω₀).2]

end TothDust
