import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EBlocks
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightRoot

noncomputable section
open scoped Classical
namespace ECO

variable {a : Fin 120 → Vec 8} {v : Vec 8} {d : ℕ}

set_option maxHeartbeats 10000000 in
private theorem block_data : ∀ d : Fin 30,
    (eBlock d.val).Nodup ∧ ∀ v ∈ eBlock d.val,
      ((∀ i, 0 ≤ v i) ∧ B 5 v v = 1) ∧ ht v = (d.val : ℤ) := by
  simp_rw [B_eight]
  decide +kernel

private theorem block_count : ∑ d : Fin 30, (eBlock d.val).length = 120 := by
  decide +kernel

theorem eBlock_nodup (d : ℕ) : (eBlock d).Nodup := by
  by_cases hd : d < 30
  · exact (block_data ⟨d, hd⟩).1
  · rw [eBlock_ge (le_of_not_gt hd)]
    exact List.nodup_nil

theorem eBlock_lt (hv : v ∈ eBlock d) : d < 30 := by
  by_contra! hd
  rw [eBlock_ge hd] at hv
  exact List.not_mem_nil hv

theorem eBlock_good (hv : v ∈ eBlock d) : (∀ i, 0 ≤ v i) ∧ B 5 v v = 1 :=
  ((block_data ⟨d, eBlock_lt hv⟩).2 v hv).1

theorem eBlock_ht (hv : v ∈ eBlock d) : ht v = (d : ℤ) :=
  ((block_data ⟨d, eBlock_lt hv⟩).2 v hv).2

theorem eBlock_idx (ha : Good 5 a) (hv : v ∈ eBlock d) : a (idx a v) = v :=
  idx_eq ha (eBlock_good hv)

theorem eBlock_wt (ha : Good 5 a) (hv : v ∈ eBlock d) : wt a (idx a v) = d := by
  rw [wt, eBlock_idx ha hv, eBlock_ht hv, Int.toNat_natCast]

/- Within each height the list has no repetitions. Distinct heights are
   disjoint, so we only need the sum of the thirty small list lengths. -/
private def allBlocks : Finset (Vec 8) :=
  Finset.univ.biUnion fun d : Fin 30 => (eBlock d.val).toFinset

private theorem allBlocks_card : allBlocks.card = 120 := by
  have hdis : (↑(Finset.univ : Finset (Fin 30)) : Set (Fin 30)).PairwiseDisjoint
      (fun d => (eBlock d.val).toFinset) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro v hv hw
    apply hde
    apply Fin.ext
    exact_mod_cast (eBlock_ht (List.mem_toFinset.mp hv)).symm.trans
      (eBlock_ht (List.mem_toFinset.mp hw))
  rw [allBlocks, Finset.card_biUnion hdis]
  exact (Finset.sum_congr rfl (fun d _ => List.toFinset_card_of_nodup
    (eBlock_nodup d.val))).trans block_count

private theorem allBlocks_eq (ha : Good 5 a) : allBlocks = Finset.univ.image a := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_image.mpr ⟨idx a v, Finset.mem_univ _,
      eBlock_idx ha (List.mem_toFinset.mp hd)⟩
  · rw [Finset.card_image_of_injective _ ha.1, Finset.card_univ, Fintype.card_fin,
      allBlocks_card]

theorem mem_eBlock_wt (ha : Good 5 a) (i : Fin 120) : a i ∈ eBlock (wt a i) := by
  have hv : a i ∈ allBlocks := by
    rw [allBlocks_eq ha]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp hv
  have hd : a i ∈ eBlock d.val := List.mem_toFinset.mp h
  rw [wt, eBlock_ht hd, Int.toNat_natCast]
  exact hd

theorem e_wt_lt (ha : Good 5 a) (i : Fin 120) : wt a i < 30 :=
  eBlock_lt (mem_eBlock_wt ha i)

theorem mem_eBlock_iff (ha : Good 5 a) : v ∈ eBlock d ↔ v ∈ Set.range a ∧ ht v = (d : ℤ) := by
  constructor
  · intro hv
    exact ⟨⟨idx a v, eBlock_idx ha hv⟩, eBlock_ht hv⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    simpa only [wt, h, Int.toNat_natCast] using mem_eBlock_wt ha i

theorem eBlock_filter (ha : Good 5 a) (d : ℕ) :
    Finset.univ.filter (fun i => wt a i = d) = (eBlock d).toFinset.image (idx a) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨a i, List.mem_toFinset.mpr (mem_eBlock_wt ha i), idx_a ha i⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Finset.mem_univ _, eBlock_wt ha (List.mem_toFinset.mp hv)⟩

variable {M : Type} [AddCommMonoid M]

theorem eBlock_sum_finset (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M) :
    (∑ i with wt a i = d, f i) = ∑ v ∈ (eBlock d).toFinset, f (idx a v) := by
  rw [eBlock_filter ha d]
  apply Finset.sum_image
  intro v hv w hw he
  rw [← eBlock_idx ha (List.mem_toFinset.mp hv), ← eBlock_idx ha (List.mem_toFinset.mp hw), he]

theorem eBlock_sum (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M) :
    (∑ i with wt a i = d, f i) = ((eBlock d).map fun v => f (idx a v)).sum := by
  rw [eBlock_sum_finset ha d f]
  exact List.sum_toFinset _ (eBlock_nodup d)

theorem eBlock_sum_supported (ha : Good 5 a) (d : ℕ) (f : Fin 120 → M)
    (hf : ∀ i, wt a i ≠ d → f i = 0) :
    ∑ i, f i = ((eBlock d).map fun v => f (idx a v)).sum := by
  rw [← eBlock_sum ha d f]
  exact (Finset.sum_filter_of_ne (fun i _ hi => by_contra (fun h => hi (hf i h)))).symm

theorem eBlock_sum_vec (ha : Good 5 a) (d : ℕ) (f : Vec 8 → M)
    (hf : ∀ v ∈ Set.range a, ht v ≠ (d : ℤ) → f v = 0) :
    ∑ i, f (a i) = ((eBlock d).map f).sum := by
  have hs (i : Fin 120) (hi : wt a i ≠ d) : f (a i) = 0 := by
    apply hf _ ⟨i, rfl⟩
    intro h
    exact hi (by rw [wt, h, Int.toNat_natCast])
  rw [eBlock_sum_supported ha d (fun i => f (a i)) hs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [eBlock_idx ha hv]

end ECO
