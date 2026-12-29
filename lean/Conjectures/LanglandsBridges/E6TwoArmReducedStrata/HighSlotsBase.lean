import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

def cost (τ : Fin 6 → ℕ) := 42 * τ 0 + 22 * τ 1 + 30 * τ 2 + 30 * τ 4

def highSlots (a b : ℕ) (τ : Fin 6 → ℕ) : Finset (Σ _ : D, ℕ) :=
  roots.toFinset.sigma fun r => Finset.Ico (short a b r) (full a b τ r)

abbrev High (a b : ℕ) (τ : Fin 6 → ℕ) := ↥(highSlots a b τ)

private theorem countRoots0 : ∑ r ∈ roots.toFinset, (r 0).toNat = 42 := by
  decide +kernel

private theorem countRoots1 : ∑ r ∈ roots.toFinset, (r 1).toNat = 22 := by
  decide +kernel

private theorem countRoots2 : ∑ r ∈ roots.toFinset, (r 2).toNat = 30 := by
  decide +kernel

private theorem countRoots4 : ∑ r ∈ roots.toFinset, (r 4).toNat = 30 := by
  decide +kernel

private theorem xsNotWs : ∀ r ∈ xs, r ∉ ws := by
  decide +kernel

private theorem zsNotWs : ∀ r ∈ zs, r ∉ ws := by
  decide +kernel

variable {k : Type} [Field k] {a b : ℕ} {τ : Fin 6 → ℕ}

theorem card_high (a b : ℕ) (h3 : τ 3 = 0) (h5 : τ 5 = 0) :
    Nat.card (High a b τ) = cost τ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, highSlots, Finset.card_sigma]
  simp only [Nat.card_Ico, full, Nat.add_sub_cancel_left]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp [Fin.sum_univ_succ, h3, h5, cost, countRoots0, countRoots1, countRoots2, countRoots4]
  ring

def high (a b : ℕ) (τ : Fin 6 → ℕ) (x : Coord k) (i : High a b τ) : k :=
  x (i.val.1, i.val.2)

def fillHigh (a b : ℕ) (τ : Fin 6 → ℕ) (y : Coord k) (v : High a b τ → k)
    (i : J) : k :=
  if i.2 < short a b i.1 then y i
  else if h : ⟨i.1, i.2⟩ ∈ highSlots a b τ then v ⟨_, h⟩ else 0

def recover (a b : ℕ) (τ : Fin 6 → ℕ) (y : Coord k) (v : High a b τ → k)
    (i : J) : k :=
  if i.2 < short a b i.1 then y i - (corr a b τ (fillHigh a b τ y v) i.1).coeff i.2
  else fillHigh a b τ y v i

private theorem fillHigh_ge {x : Coord k} (hx : supp (full a b τ) x) (y : Coord k)
    (i : J) (hi : ¬ i.2 < short a b i.1) :
    fillHigh a b τ y (high a b τ x) i = x i := by
  rw [fillHigh, ite_eq_right hi]
  split
  · rfl
  · rename_i hn
    by_contra h
    have h' := hx i.1 i.2 (Ne.symm h)
    exact hn (Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr h'.1,
      Finset.mem_Ico.mpr ⟨le_of_not_gt hi, h'.2.2⟩⟩)

private theorem corr_zero_away (a b : ℕ) (τ : Fin 6 → ℕ) (x : Coord k)
    {r : D} (hr : r ∉ ws) : corr a b τ x r = 0 := by
  simp [corr, hr]

private theorem jet_fillHigh {x : Coord k} (hx : supp (full a b τ) x) (len : D → ℕ)
    {r : D} (hr : r ∉ ws) :
    jet len (fillHigh a b τ (proj a b τ x) (high a b τ x)) r = jet len x r := by
  unfold jet
  apply congrArg (pack (len r))
  funext j
  by_cases hj : j < short a b r
  · simp [fillHigh, proj, hj, corr_zero_away a b τ x hr]
  · exact fillHigh_ge hx _ (r, j) hj

private theorem corr_fillHigh {x : Coord k} (hx : supp (full a b τ) x) (r : D) :
    corr a b τ (fillHigh a b τ (proj a b τ x) (high a b τ x)) r = corr a b τ x r := by
  unfold corr
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  have hp' := xsNotWs p (List.mem_toFinset.mp hp)
  have hq' := zsNotWs q (List.mem_toFinset.mp hq)
  rw [jet_fillHigh hx _ hp', jet_fillHigh hx _ hp', jet_fillHigh hx _ hq']

theorem recover_proj {x : Coord k} (hx : supp (full a b τ) x) :
    recover a b τ (proj a b τ x) (high a b τ x) = x := by
  funext i
  by_cases hi : i.2 < short a b i.1
  · rw [recover, ite_eq_left hi, corr_fillHigh hx, proj, ite_eq_left hi, add_sub_cancel_right]
  · rw [recover, ite_eq_right hi]
    exact fillHigh_ge hx _ i hi

theorem bounded_locus (k : Type) [Field k] (len : D → ℕ) :
    bounded (locus (k := k) len) := by
  refine ⟨roots.toFinset.biUnion (fun r => (Finset.range (len r)).image (Prod.mk r)), ?_⟩
  rintro x hx ⟨r, j⟩ hj
  obtain ⟨hr, _, hlt⟩ := hx.1 r j hj
  exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt, rfl⟩⟩

end ETS
