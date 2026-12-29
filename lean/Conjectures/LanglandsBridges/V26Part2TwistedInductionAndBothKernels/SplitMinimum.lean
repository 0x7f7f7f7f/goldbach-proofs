import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDepth

/-! Attainment of minimal depth. The integral parts of the weights are
arbitrary. Only their fractional parts enter the compactness argument. -/

namespace LiuSplit

noncomputable section

open Filter
open LiuInert.Inert (Scale)

variable {n : ℕ}

/-- Every entry allowed by the strict filtration at (x,r) is allowed at (y,t). -/
def Refines (x : Fin n → ℝ) (r : ℝ) (y : Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ (i j : Idx n) (m : ℤ), r < (m : ℝ) + wt x i - wt x j →
    t < (m : ℝ) + wt y i - wt y j

lemma continuous_wt (i : Idx n) : Continuous (fun x : Fin n → ℝ => wt x i) := by
  cases i with
  | inl p => exact continuous_apply p
  | inr p => exact (continuous_apply p).neg

lemma eventually_refines (u : (Fin n → ℝ) × ℝ) :
    ∀ᶠ v in nhds u, Refines u.1 u.2 v.1 v.2 := by
  unfold Refines
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  let d := fun v : (Fin n → ℝ) × ℝ => v.2 - wt v.1 i + wt v.1 j
  have hc : Continuous d :=
    (continuous_snd.sub ((continuous_wt i).comp continuous_fst)).add
      ((continuous_wt j).comp continuous_fst)
  have hl : ∀ᶠ v in nhds u, d v < (⌊d u⌋ : ℝ) + 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one (d u)))
  filter_upwards [hl] with v hv m hm
  have hi : ⌊d u⌋ < m := Int.floor_lt.mpr (by dsimp [d]; linarith)
  have he : (⌊d u⌋ : ℝ) + 1 ≤ m := by exact_mod_cast (show ⌊d u⌋ + 1 ≤ m from hi)
  dsimp [d] at hv
  linarith

def offset (x : Fin n → ℝ) (z : Fin n → ℤ) : Fin n → ℝ := fun i => x i + z i

private lemma offset_weight (x : Fin n → ℝ) (z : Fin n → ℤ) (i : Idx n) :
    wt (offset x z) i = wt x i + (Sum.elim z (-z) i : ℤ) := by
  cases i <;> simp [wt, offset, add_comm]

lemma Refines.offset {x y : Fin n → ℝ} {r t : ℝ} (h : Refines x r y t)
    (z : Fin n → ℤ) : Refines (offset x z) r (offset y z) t := by
  intro i j m hm
  rw [offset_weight, offset_weight] at hm ⊢
  have hh := h i j (m + Sum.elim z (-z) i - Sum.elim z (-z) j)
  push_cast at hh
  exact (hh (by linarith)).trans_eq (by ring)

/-- Minimality is attained even if the predicate has no periodicity under
translations of the weights by the cocharacter lattice. -/
theorem minimum_depth (P : (Fin n → ℝ) → ℝ → Prop)
    (hP : ∀ x r y t, Refines x r y t → P y t → P x r)
    (hex : ∃ x r, 0 ≤ r ∧ P x r) :
    ∃ x r, 0 ≤ r ∧ P x r ∧ ∀ y t, 0 ≤ t → P y t → r ≤ t := by
  obtain ⟨x₀, r₀, hr₀, hp₀⟩ := hex
  let T := {u : (Fin n → ℝ) × ℝ | ∃ z, P (offset u.1 z) u.2}
  have ht : IsClosed T := by
    apply isClosed_iff_frequently.mpr
    intro u hu
    obtain ⟨v, ⟨z, hz⟩, hv⟩ := (hu.and_eventually (eventually_refines u)).exists
    exact ⟨z, hP _ _ _ _ (hv.offset z) hz⟩
  let C := (Set.Icc (0 : Fin n → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) r₀) ∩ T
  have hc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right ht
  have hm (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ r₀) (hp : P x r) :
      ((fun i => Int.fract (x i)), r) ∈ C := by
    refine ⟨⟨⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, hr, hr'⟩,
      fun i => ⌊x i⌋, ?_⟩
    have hh : offset (fun i => Int.fract (x i)) (fun i => ⌊x i⌋) = x :=
      funext fun i => Int.fract_add_floor _
    exact hh.symm ▸ hp
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn ⟨_, hm x₀ r₀ hr₀ le_rfl hp₀⟩ continuous_snd.continuousOn
  obtain ⟨z, hz⟩ := hu.2
  refine ⟨offset u.1 z, u.2, hu.1.2.1, hz, ?_⟩
  intro y t ht hp
  rcases le_total t r₀ with h | h
  · exact hmin (hm y t ht h hp)
  · exact hu.1.2.2.trans h

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q : ℕ}
  {ord : k → ℤ} {π : k} {s : Scale k q ord π} {g : H →* Mat k n}

lemma Refines.plus_le {x y : Fin n → ℝ} {r t : ℝ} {hr : 0 ≤ r} {ht : 0 ≤ t}
    (h : Refines x r y t) : plus s g x r hr ≤ plus s g y t ht := by
  intro a ha
  exact ⟨fun i j hn => h i j _ (ha.1 i j hn), fun i j hn => h i j _ (ha.2 i j hn)⟩

lemma smooth_fixed (s : Scale k q ord π) {u : H → ℂ} (hu : smooth g u) :
    ∃ r : ℝ, ∃ hr : 0 ≤ r, Fixed (plus s g 0 r hr) u := by
  obtain ⟨ε, hε, hu⟩ := hu
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ε⁻¹ s.ds.big
  have hε' : ((q : ℝ)^m)⁻¹ < ε := (inv_lt_comm₀ (pow_pos s.ds.pos _) hε).mpr hm
  refine ⟨m, by positivity, ?_⟩
  intro a ha
  apply funext
  apply hu
  intro i j
  by_cases h : (g a - 1) i j = 0
  · rwa [h, norm_zero]
  have hw (l : Idx n) : wt 0 l = 0 := by cases l <;> simp [wt]
  have he := ha.1 i j h
  rw [hw, hw, add_zero, sub_zero] at he
  have he' : (m : ℤ) < ord ((g a - 1) i j) := by exact_mod_cast he
  refine lt_trans ?_ hε'
  rw [s.hn _ h, ← zpow_natCast, ← zpow_neg, zpow_lt_zpow_iff_right₀ s.ds.big, neg_lt_neg_iff]
  exact he'

end

end LiuSplit
