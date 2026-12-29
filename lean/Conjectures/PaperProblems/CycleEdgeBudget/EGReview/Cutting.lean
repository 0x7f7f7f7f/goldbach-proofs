import Mathlib

namespace CyclePartitionProof

/-!
Cut accounting inside a box. The proof charges a cut to the drop of
a logarithmic potential, including when either child crosses the cutoff.
-/

namespace EGReview
open SimpleGraph Finset

noncomputable section

def cutBudget (h x : ℝ) : ℝ :=
  if x < h then x else x * (2 + Real.logb 2 (x / h))

private theorem binary_chord {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.logb 2 (1 + t) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_one,
    mul_zero, zero_add, show (1 - t) * 1 + t * 2 = 1 + t by ring] at hc
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hc

private theorem cut_drop_ordered {h u w : ℝ} (hh : 0 < h) (hu : 0 ≤ u)
    (hle : u ≤ w) (hs : h ≤ u + w) :
    cutBudget h u + cutBudget h w + 2 * u ≤ cutBudget h (u + w) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos := hh.trans_le hs
  have hlog : 0 ≤ Real.logb 2 ((u + w) / h) :=
    Real.logb_nonneg h2 ((one_le_div hh).mpr hs)
  unfold cutBudget
  rw [ite_eq_right (not_lt.mpr hs)]
  by_cases hw : w < h
  · rw [ite_eq_left hw, ite_eq_left (hle.trans_lt hw)]
    linarith only [hle, mul_nonneg hpos.le hlog]
  rw [ite_eq_right hw]
  have hw' : 0 < w := hh.trans_le (le_of_not_gt hw)
  have gain : u ≤ w * (Real.logb 2 ((u + w) / h) - Real.logb 2 (w / h)) := by
    rw [← Real.logb_div (div_pos hpos hh).ne' (div_pos hw' hh).ne',
      div_div_div_cancel_right₀ hh.ne', add_div, div_self hw'.ne', add_comm]
    exact (div_le_iff₀' hw').mp
      (binary_chord (div_nonneg hu hw'.le) ((div_le_one hw').mpr hle))
  split
  · linarith only [gain, mul_nonneg hu hlog]
  · rename_i hlarge
    have hu' := hh.trans_le (le_of_not_gt hlarge)
    have hg : 1 ≤ Real.logb 2 ((u + w) / h) - Real.logb 2 (u / h) := by
      rw [← Real.logb_div (div_pos hpos hh).ne' (div_pos hu' hh).ne',
        div_div_div_cancel_right₀ hh.ne']
      exact (Real.logb_self_eq_one h2).symm.le.trans
        (Real.logb_le_logb_of_le h2 (by norm_num) ((le_div_iff₀ hu').mpr (by linarith)))
    linarith only [gain, mul_le_mul_of_nonneg_left hg hu]

/-- Splitting a large vertex set pays twice the order of the smaller side. -/
theorem cut_drop {h u w : ℝ} (hh : 0 < h) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : h ≤ u + w) :
    cutBudget h u + cutBudget h w + 2 * min u w ≤ cutBudget h (u + w) := by
  rcases le_total u w with hle | hle
  · rw [min_eq_left hle]
    exact cut_drop_ordered hh hu hle hs
  · rw [min_eq_right hle, add_comm (cutBudget h u), add_comm u w]
    exact cut_drop_ordered hh hw hle (by rwa [add_comm])

theorem cutBudget_le {h x Y : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hy : h ≤ Y) (hxy : x ≤ Y) :
    cutBudget h x ≤ x * (2 + Real.logb 2 (Y / h)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  unfold cutBudget
  split
  · have hy' := Real.logb_nonneg h2 ((one_le_div hh).mpr hy)
    exact le_mul_of_one_le_right hx (by linarith)
  · rename_i hlarge
    apply mul_le_mul_of_nonneg_left _ hx
    have hx' := hh.trans_le (le_of_not_gt hlarge)
    exact add_le_add (le_refl _) (Real.logb_le_logb_of_le h2 (div_pos hx' hh)
      (div_le_div_of_nonneg_right hxy hh.le))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Count edges towards A at vertices of B. Equal sides count each
internal edge twice and disjoint sides count each crossing edge once. -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  ∑ v ∈ B, ((G.neighborFinset v ∩ A).card : ℝ)

variable [DecidableRel G.Adj]

private theorem cut_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutSize G A B = ∑ v ∈ B, ∑ u ∈ A, if G.Adj v u then (1 : ℝ) else 0 := by
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  have he : A.filter (G.Adj v) = G.neighborFinset v ∩ A := by ext; simp [and_comm]
  simp [he]

theorem cut_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutSize G A B = cutSize G B A := by
  rw [cut_sum, cut_sum, sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp [G.adj_comm v u]

private theorem cut_mono {R : SimpleGraph V} [DecidableRel R.Adj] (hle : R ≤ G)
    (A B : Finset V) : cutSize R A B ≤ cutSize G A B := by
  apply sum_le_sum
  intro v _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨he, ha⟩ := mem_inter.mp hu
  simp only [mem_neighborFinset] at he
  exact mem_inter.mpr ⟨by simpa only [mem_neighborFinset] using hle he, ha⟩

private theorem cut_split (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hd : Disjoint A B) :
    cutSize G (A ∪ B) (A ∪ B) = cutSize G A A + cutSize G B B + 2 * cutSize G A B := by
  have hb (C : Finset V) : cutSize G C (A ∪ B) = cutSize G C A + cutSize G C B :=
    sum_union hd
  rw [hb, cut_comm G (A ∪ B) A, cut_comm G (A ∪ B) B, hb, hb, cut_comm G B A]
  ring

private theorem cut_small (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S S ≤ (S.card : ℝ) * S.card := by
  calc
    _ ≤ ∑ _v ∈ S, (S.card : ℝ) := by
      apply sum_le_sum
      intro v _
      exact Nat.cast_le.mpr (card_le_card inter_subset_right)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] in
private theorem univ_embed (S : Finset V) :
    (univ : Finset (S : Set V)).map (Function.Embedding.subtype _) = S := by
  ext
  simp

private theorem cut_embed (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A B : Finset (S : Set V)) :
    cutSize G (A.map (Function.Embedding.subtype _)) (B.map (Function.Embedding.subtype _)) =
      cutSize (G.induce (S : Set V)) A B := by
  let f := Function.Embedding.subtype (· ∈ (S : Set V))
  unfold cutSize
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  have hm : ((G.induce (S : Set V)).neighborFinset v ∩ A).map f =
      G.neighborFinset (f v) ∩ A.map f := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨he, ha⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨(G.mem_neighborFinset (f v) (f u)).mpr
        (((G.induce (S : Set V)).mem_neighborFinset v u).mp he),
        mem_map.mpr ⟨u, ha, rfl⟩⟩
    · intro hx
      obtain ⟨he, ha⟩ := mem_inter.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨u, mem_inter.mpr ⟨((G.induce (S : Set V)).mem_neighborFinset v u).mpr
        ((G.mem_neighborFinset (f v) (f u)).mp he),
        hu⟩, rfl⟩
  exact congrArg (Nat.cast : ℕ → ℝ) ((congrArg Finset.card hm.symm).trans (card_map _))

theorem cut_induced_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S S = 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  have hc := cut_embed G S univ univ
  rw [univ_embed] at hc
  rw [hc, cutSize]
  simp only [inter_univ, card_neighborFinset_eq_degree, ← Nat.cast_sum,
    SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Every cut of A has the prescribed edge expansion. -/
def ExpandingOn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (h : ℝ) : Prop :=
  ∀ U W : Finset V, Disjoint U W → U ∪ W = A →
    h * min (U.card : ℝ) (W.card : ℝ) ≤ cutSize G U W

/-- The induced graph formulation used by the routing theorem. -/
theorem ExpandingOn.induced {A : Finset V} {h : ℝ} (hex : ExpandingOn G A h)
    (S : Finset (A : Set V)) :
    h * min (S.card : ℝ) ((univ \ S).card : ℝ) ≤
      ∑ v ∈ univ \ S, (((G.induce (A : Set V)).neighborFinset v ∩ S).card : ℝ) := by
  let f := Function.Embedding.subtype (· ∈ (A : Set V))
  have hd : Disjoint S (univ \ S) := disjoint_sdiff_self_right
  have hu : S.map f ∪ (univ \ S).map f = A := by
    rw [← map_union, show S ∪ (univ \ S) = univ from
      sup_sdiff_cancel_right (show S ≤ univ from subset_univ _)]
    exact univ_embed _
  have hc := hex _ _ ((disjoint_map f).mpr hd) hu
  rw [card_map, card_map] at hc
  exact hc.trans_eq (cut_embed G A S (univ \ S))

/-- Disjoint expanding pieces and a cost bound valid for every retained
graph, allowing up to r incidences per assigned vertex inside each piece. -/
structure CutPlan (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h : ℝ) (L : List (Finset V)) : Prop where
  disjoint : L.Pairwise Disjoint
  inside : ∀ A ∈ L, A ⊆ S
  large : ∀ A ∈ L, h ≤ (A.card : ℝ)
  expands : ∀ A ∈ L, ExpandingOn G A h
  passed : ∀ (R : SimpleGraph V) [DecidableRel R.Adj], R ≤ G →
    ∀ r : ℝ, 0 ≤ r → (∀ A ∈ L, cutSize R A A ≤ r * A.card) →
      cutSize R S S ≤ h * cutBudget h S.card + r * S.card

private theorem cut_join {h : ℝ} (hh : 0 < h) {U W : Finset V} {K L : List (Finset V)}
    (hd : Disjoint U W) (hbig : h ≤ ((U ∪ W).card : ℝ))
    (hcut : cutSize G U W < h * min (U.card : ℝ) (W.card : ℝ))
    (hk : CutPlan G U h K) (hl : CutPlan G W h L) : CutPlan G (U ∪ W) h (K ++ L) := by
  constructor
  · refine List.pairwise_append.mpr ⟨hk.disjoint, hl.disjoint, ?_⟩
    exact fun a ha b hb => hd.mono (hk.inside _ ha) (hl.inside _ hb)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hk.inside _ ha).trans subset_union_left
    · exact (hl.inside _ ha).trans subset_union_right
  · intro a ha
    exact (List.mem_append.mp ha).elim (hk.large a) (hl.large a)
  · intro a ha
    exact (List.mem_append.mp ha).elim (hk.expands a) (hl.expands a)
  · intro R inst hrg r hr hspare
    have hU := hk.passed R hrg r hr (fun A ha => hspare A (List.mem_append.mpr (.inl ha)))
    have hW := hl.passed R hrg r hr (fun A ha => hspare A (List.mem_append.mpr (.inr ha)))
    have hcross := (cut_mono hrg U W).trans hcut.le
    rw [cut_split R hd]
    rw [card_union_of_disjoint hd, Nat.cast_add] at hbig ⊢
    have hpay := cut_drop hh (Nat.cast_nonneg _) (Nat.cast_nonneg _) hbig
    linarith only [hcross, hU, hW, mul_le_mul_of_nonneg_left hpay hh.le]

/-- Repeated sparse cuts always stop in disjoint expanding pieces or
components below the size threshold, with the latter entirely passed on. -/
theorem cut_plan (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {h : ℝ} (hh : 0 < h) : ∃ L, CutPlan G S h L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : (S.card : ℝ) < h
    · refine ⟨[], .nil, by simp, by simp, by simp, ?_⟩
      intro R inst _ r hr _
      rw [cutBudget, ite_eq_left hs]
      exact (cut_small R S).trans ((mul_le_mul_of_nonneg_right hs.le (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    have hbig := le_of_not_gt hs
    by_cases hex : ExpandingOn G S h
    · refine ⟨[S], by simp, by simp, by simpa, by simpa, ?_⟩
      intro R inst _ r _ hret
      have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_div hh).mpr hbig)
      rw [cutBudget, ite_eq_right hs]
      exact (hret S (by simp)).trans (le_add_of_nonneg_left (by positivity))
    unfold ExpandingOn at hex
    push Not at hex
    obtain ⟨U, W, hd, he, hcut⟩ := hex
    have hn : 0 ≤ cutSize G U W := by unfold cutSize; positivity
    have hmin := pos_of_mul_pos_right (hn.trans_lt hcut) hh.le
    obtain ⟨hu, hw⟩ := lt_min_iff.mp hmin
    have hU : 0 < U.card := by exact_mod_cast hu
    have hW : 0 < W.card := by exact_mod_cast hw
    subst S
    have hcard := card_union_of_disjoint hd
    have hsu : U ⊂ U ∪ W := ⟨subset_union_left, fun he => by
      have := card_le_card he
      omega⟩
    have hsw : W ⊂ U ∪ W := ⟨subset_union_right, fun he => by
      have := card_le_card he
      omega⟩
    obtain ⟨K, hk⟩ := ih U hsu
    obtain ⟨L, hl⟩ := ih W hsw
    exact ⟨K ++ L, cut_join hh hd hbig hcut hk hl⟩

/-- Any retained graph including all cut edges and at most one spare edge
per vertex inside each piece satisfies the next average degree budget. -/
theorem CutPlan.next_average {S : Finset V} {h Y D : ℝ} {L : List (Finset V)}
    (hp : CutPlan G S h L) (hh : 0 < h) (hy : h ≤ Y) (hs : (S.card : ℝ) ≤ Y)
    (hD : h * (2 + Real.logb 2 (Y / h)) + 2 ≤ D)
    (R : SimpleGraph V) [DecidableRel R.Adj] (hrg : R ≤ G)
    (hspare : ∀ A ∈ L, (R.induce (A : Set V)).edgeFinset.card ≤ A.card) :
    2 * ((R.induce (S : Set V)).edgeFinset.card : ℝ) ≤ D * S.card := by
  have hret (A : Finset V) (ha : A ∈ L) : cutSize R A A ≤ 2 * A.card := by
    rw [cut_induced_edges]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hspare A ha)) (by norm_num)
  rw [← cut_induced_edges]
  refine (hp.passed R hrg 2 (by norm_num) hret).trans ?_
  have hb := cutBudget_le hh (by positivity) hy hs
  linarith only [mul_le_mul_of_nonneg_left hb hh.le,
    mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) S.card)]

end
end EGReview

end CyclePartitionProof
