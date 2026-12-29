import Conjectures.TriangleLogSaving.Eu06.Tree
open Finset Real
open scoped Classical
noncomputable section
namespace EU6.Cost
variable {α : Type} {d k b : ℕ}
variable {A : Finset α} {f : Fin d → α → ℝ} {v : Color d}

lemma refine_chains {W : Finset (Finset α)} (hw : ∀ t ∈ W, t ⊆ A ∧ Chain v f t) :
    ∃ V : Finset (Finset α), V.card ≤ W.card ∧
      (V : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ t ∈ V, t ⊆ A ∧ Chain v f t) ∧ V.biUnion id = W.biUnion id := by
  have hh : ∀ x : α, ∃ t : Finset α, x ∈ W.biUnion id → t ∈ W ∧ x ∈ t := by
    intro x
    by_cases h : x ∈ W.biUnion id
    · obtain ⟨t,ht,hx⟩ := mem_biUnion.mp h
      exact ⟨t,fun _ => ⟨ht,hx⟩⟩
    exact ⟨∅,fun hx => (h hx).elim⟩
  choose g hg using hh
  let cut := fun t : Finset α => t.filter fun x => g x = t
  refine ⟨W.image cut,card_image_le,?_,?_,?_⟩
  · intro a ha b hb hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mpr fun x hx hy =>
      hne (congrArg cut (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2))
  · intro t ht
    obtain ⟨t,ht0,rfl⟩ := mem_image.mp ht
    exact ⟨(filter_subset _ _).trans (hw t ht0).1,fun x hx y hy =>
      (hw t ht0).2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
    obtain ⟨t,ht0,rfl⟩ := mem_image.mp ht
    exact mem_biUnion.mpr ⟨t,ht0,(mem_filter.mp hx).1⟩
  intro hx
  obtain ⟨ht,hz⟩ := hg x hx
  exact mem_biUnion.mpr ⟨cut (g x),mem_image_of_mem _ ht,mem_filter.mpr ⟨hz,rfl⟩⟩

lemma mass_bound (hA : A.Nonempty) {W : Finset (Finset α)}
    (hw : (W : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ t ∈ W, t ⊆ A ∧ Chain v f t)
    (hd : cnt (A \ W.biUnion id) ≤ 1/100000000 * cnt A) :
    (1-1/100000000) * cnt A ≤ ∑ t ∈ W, cnt (A ∩ t) := by
  have h : W.biUnion id ⊆ A := biUnion_subset.mpr fun i hi => (hs i hi).1
  have hle := card_le_card h
  unfold cnt at hd
  rw [card_sdiff_of_subset h,Nat.cast_sub hle] at hd
  have he : ∑ t ∈ W, cnt (A ∩ t) = cnt (W.biUnion id) := by
    simp_rw [← sum_cnt]
    rw [sum_biUnion hw]
    exact sum_congr rfl fun t ht => by rw [inter_eq_right.mpr (hs t ht).1]; rfl
  rw [he]
  unfold cnt
  linarith

lemma lower (hA : A.Nonempty) (hb : 0 < b) (hb' : (b:ℝ) ≤ cnt A)
    {W : Finset (Finset α)}
    (hl : W.card ≤ b) (hw : (W : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ t ∈ W, t ⊆ A ∧ Chain v f t)
    (hd : cnt (A \ W.biUnion id) ≤ 1/100000000 * cnt A) :
    (1-1/100000000) * cnt A * (log (cnt A) - log b) - cnt A / 100000000 ≤
      ∑ t ∈ W, phi (A ∩ t) := by
  have hn := pos hA
  have hbp : (0:ℝ) < b := by positivity
  let z := cnt A / b
  have hz : 0 < z := by unfold z; positivity
  have h (C : Finset α) : cnt C * (log z+1) - z ≤ phi C := by
    by_cases hp : C.Nonempty
    · unfold phi
      linarith [log_bound (pos hp) hz]
    rw [not_nonempty_iff_eq_empty.mp hp]
    simpa [phi,cnt] using hz.le
  have hsum := sum_le_sum (s:=W) fun t _ => h (A ∩ t)
  rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at hsum
  have hcard : (W.card:ℝ) * z ≤ cnt A := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hz.le).trans_eq ?_
    unfold z
    rw [mul_div_cancel₀ _ hbp.ne']
  have hml := mass_bound hA hw hs hd
  have hll : log z = log (cnt A) - log b := log_div hn.ne' hbp.ne'
  have hz' : 0 ≤ log z + 1 := by rw [hll]; linarith [log_le_log hbp hb']
  have h1 := mul_le_mul_of_nonneg_right hml hz'
  rw [hll] at hsum h1
  linarith

lemma entropy (hd : Size k d) : Entropy d (1/100000000) := by
  intro α A f b hA hall
  choose B hb hB he using hall
  choose W hw hD hS hU using fun v => refine_chains (hB v)
  have hδ (v) : cnt (A \ (W v).biUnion id) ≤ 1/100000000 * cnt A := by
    rw [hU v]; exact he v
  have hG : Grid f W := fun v => ⟨hD v,fun C h => (hS v C h).2⟩
  have hn := pos hA
  have hb0 : 0 < b := by
    by_contra! h
    have hw' := (hb (fun _ => true)).trans h
    rw [nonpos_iff_eq_zero,card_eq_zero] at hw'
    have h0 := he (fun _ => true)
    simp [hw'] at h0
    unfold cnt at hn
    linarith
  have hbp : (0:ℝ) < b := by positivity
  change cnt A ≤ _
  have hpos : 1 ≤ cnt A := by unfold cnt; exact_mod_cast (show 1 ≤ A.card from card_pos.mpr hA)
  by_cases hl : cnt A ≤ (b:ℝ)
  · exact hl.trans (le_mul_of_one_le_right hbp.le (Real.one_le_rpow hpos (by norm_num)))
  have hA2 : (2:ℝ) ≤ cnt A := by
    have hh : b < A.card := Nat.cast_lt (α:=ℝ) |>.mp (lt_of_not_ge hl)
    unfold cnt
    exact_mod_cast (show 2 ≤ A.card by omega)
  have hL := log_lwr.trans (log_le_log (by norm_num) hA2)
  have hs := sum_le_sum (s:=univ) fun v _ => lower hA hb0 (le_of_not_ge hl)
    ((hw v).trans (hb v)) (hD v) (hS v) (hδ v)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have hu := hs.trans (upper hd hG A)
  unfold rate phi amount at hu
  have he1 := amount_pos d
  unfold amount at he1
  have hlt : ((1-1/100000000) * (log (cnt A) - log b) - 1/100000000) ≤
      log (cnt A) / 1000000 := by
    apply le_of_mul_le_mul_left _ (mul_pos he1 hn)
    linarith only [hu]
  apply (Real.log_le_log_iff hn (mul_pos hbp (Real.rpow_pos_of_pos hn _))).mp
  rw [Real.log_mul hbp.ne' (Real.rpow_pos_of_pos hn _).ne', Real.log_rpow hn]
  linarith

theorem exists_entropy : ∃ d : ℕ, 0 < d ∧ ∃ η : ℝ, 0 < η ∧ Entropy d η := by
  obtain ⟨k,d,h⟩ := size_exists
  exact ⟨d,h.dim,_,by norm_num,entropy h⟩
end EU6.Cost
