import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
noncomputable section

open MeasureTheory Filter Topology Equiv TothP1 TothP1B TothP1C TothP1D RefreshPath
open scoped Classical BigOperators

namespace TothP3

/-! ### Section A: `cycNorm`, `extend_kernel`, and positive-multiset invariance of `rank` -/

/-- Two finitely supported nonnegative sequences with identical positive-value multiset have
    the same `RefreshPath.rank`. -/
lemma rank_eq_of_posMultiset_eq {x y : Y} {Sx Sy : Finset ℕ}
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hxS : ∀ i ∉ Sx, x i = 0) (hyS : ∀ i ∉ Sy, y i = 0)
    (hmult : (∑ i ∈ Sx.filter (fun i => 0 < x i), Finsupp.single (x i) (1 : ℕ)) =
             (∑ j ∈ Sy.filter (fun j => 0 < y j), Finsupp.single (y j) (1 : ℕ))) :
    rank x = rank y := by
  have hcount : ∀ (z : Y) (S : Finset ℕ) (hz0 : ∀ i, 0 ≤ z i) (hzS : ∀ i ∉ S, z i = 0) (t : ℝ),
      0 < t →
      (S.filter (fun i => t ≤ z i)).card =
        ∑ v ∈ (∑ i ∈ S.filter (fun i => 0 < z i), Finsupp.single (z i) (1 : ℕ)).support.filter (fun v => t ≤ v),
          (∑ i ∈ S.filter (fun i => 0 < z i), Finsupp.single (z i) (1 : ℕ)) v := by
    intro z S hz0 hzS t ht
    set F : ℝ →₀ ℕ := ∑ i ∈ S.filter (fun i => 0 < z i), Finsupp.single (z i) (1 : ℕ)
    have hF_apply : ∀ v : ℝ, F v = (S.filter (fun i => 0 < z i ∧ z i = v)).card := by
      intro v
      dsimp only [F]
      have hsum : ∀ (A : Finset ℕ),
          (∑ i ∈ A, Finsupp.single (z i) (1 : ℕ)) v = (A.filter (fun i => z i = v)).card := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih, Finset.filter_insert]
          by_cases hzv : z a = v
          · rw [ite_eq_left hzv, ite_eq_left hzv, Finset.card_insert_of_notMem
              (fun h => ha (Finset.mem_filter.mp h).1)]
            omega
          · rw [ite_eq_right hzv, ite_eq_right hzv, zero_add]
      rw [hsum, Finset.filter_filter]
    have hsub : S.filter (fun i => t ≤ z i) =
        (F.support.filter (fun v => t ≤ v)).biUnion (fun v => S.filter (fun i => 0 < z i ∧ z i = v)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finsupp.mem_support_iff]
      constructor
      · intro ⟨hiS, htz⟩
        have hpos : 0 < z i := lt_of_lt_of_le ht htz
        refine ⟨z i, ⟨?_, htz⟩, hiS, hpos, rfl⟩
        rw [hF_apply]
        exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hpos, rfl⟩⟩).ne'
      · rintro ⟨v, ⟨_, htv⟩, hiS, _, hzi⟩
        exact ⟨hiS, hzi ▸ htv⟩
    have hdisj : (F.support.filter (fun v => t ≤ v) : Set ℝ).PairwiseDisjoint
        (fun v => S.filter (fun i => 0 < z i ∧ z i = v)) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hsub, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => (hF_apply v).symm
  have hlev : ∀ (z : Y) (S : Finset ℕ) (hzS : ∀ i ∉ S, z i = 0) (n : ℕ) (t : ℝ),
      0 < t →
      ((∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ z (e i)) ↔
        n + 1 ≤ (S.filter (fun i => t ≤ z i)).card) := by
    intro z S hzS n t ht
    constructor
    · rintro ⟨e, he, hte⟩
      have hsub : Finset.univ.image e ⊆ S.filter (fun i => t ≤ z i) := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_filter.mpr ⟨?_, hte i⟩
        by_contra hnot
        have hz0 := hzS (e i) hnot
        linarith [hte i]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    · intro hle
      let T := S.filter (fun i => t ≤ z i)
      let eqv := T.equivFin
      refine ⟨fun i => (eqv.symm (Fin.castLE hle i)).1, ?_, ?_⟩
      · intro i j hij
        exact Fin.castLE_injective hle (eqv.symm.injective (Subtype.ext hij))
      · intro i
        exact (Finset.mem_filter.mp (eqv.symm (Fin.castLE hle i)).2).2
  funext n
  unfold rank levels
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hex⟩
    refine ⟨ht, (hlev y Sy hyS n t ht).mpr ?_⟩
    have h1 := (hlev x Sx hxS n t ht).mp hex
    rw [hcount x Sx hx0 hxS t ht, hmult, ← hcount y Sy hy0 hyS t ht] at h1
    exact h1
  · rintro ⟨ht, hex⟩
    refine ⟨ht, (hlev x Sx hxS n t ht).mpr ?_⟩
    have h1 := (hlev y Sy hyS n t ht).mp hex
    rw [hcount y Sy hy0 hyS t ht, ← hmult, ← hcount x Sx hx0 hxS t ht] at h1
    exact h1

/-- Cycle-length multiset of `σ : G n` as a `Finsupp`. -/
def cycFinsupp {n : ℕ} (σ : G n) : ℕ →₀ ℕ :=
  ∑ C ∈ orbits σ, Finsupp.single C.card 1

lemma cycFinsupp_conj {n : ℕ} (σ τ : G n) :
    cycFinsupp (τ * σ * τ⁻¹) = cycFinsupp σ := by
  unfold cycFinsupp
  rw [orbits_conj σ τ, Finset.sum_image]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.card_image_of_injective _ τ.injective]
  · intro C₁ _ C₂ _ h
    exact Finset.image_injective τ.injective h

/-- Raw unsorted normalized cycle-length sequence of `σ : G n`. -/
def cycRaw (n : ℕ) (σ : G n) : Y :=
  fun i =>
    if hi : i < (orbits σ).card then
      ((((orbits σ).equivFin.symm ⟨i, hi⟩).1.card : ℝ) / (n : ℝ))
    else 0

/-- Sorted normalized cycle-length partition `cycNorm n σ ∈ RefreshPath.Y`. -/
def cycNorm (n : ℕ) (σ : G n) : Y := rank (cycRaw n σ)

lemma cycRaw_nonneg (n : ℕ) (σ : G n) (i : ℕ) : 0 ≤ cycRaw n σ i := by
  unfold cycRaw; split_ifs <;> positivity

lemma cycRaw_hasSum {n : ℕ} (hn : 1 ≤ n) (σ : G n) : HasSum (cycRaw n σ) 1 := by
  have hsupp : ∀ i ∉ Finset.range (orbits σ).card, cycRaw n σ i = 0 := fun i hi => by
    unfold cycRaw
    rw [dite_eq_right (mt Finset.mem_range.mpr hi)]
  have hsum : ∑ i ∈ Finset.range (orbits σ).card, cycRaw n σ i =
      ∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) := by
    refine Finset.sum_bij (fun i hi => ((orbits σ).equivFin.symm ⟨i, Finset.mem_range.mp hi⟩).1)
      (fun i hi => ((orbits σ).equivFin.symm ⟨i, Finset.mem_range.mp hi⟩).2)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h' := (orbits σ).equivFin.symm.injective (Subtype.ext h)
        exact congrArg Fin.val h')
      (fun C hC => ⟨((orbits σ).equivFin ⟨C, hC⟩).1, Finset.mem_range.mpr ((orbits σ).equivFin ⟨C, hC⟩).2,
        by simp⟩)
      (fun i hi => by unfold cycRaw; rw [dite_eq_left (Finset.mem_range.mp hi)])
  have hval : ∑ i ∈ Finset.range (orbits σ).card, cycRaw n σ i = 1 := by
    rw [hsum, ← Finset.sum_div, ← Nat.cast_sum, sum_card_orbits σ]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact div_self hn0
  rw [← hval]
  exact hasSum_sum_of_ne_finset_zero hsupp

lemma cycNorm_state {n : ℕ} (hn : 1 ≤ n) (σ : G n) : State (cycNorm n σ) :=
  rank_state (cycRaw_nonneg n σ) (cycRaw_hasSum hn σ)

lemma mapDomain_finset_sum {ι α β M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (g : α → β) :
    (∑ i ∈ s, f i).mapDomain g = ∑ i ∈ s, (f i).mapDomain g := by
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.mapDomain_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add, ih]

/-- Positive-value multiset of `cycRaw n σ` is determined directly by `cycFinsupp σ`. -/
lemma cycRaw_posMultiset {n : ℕ} (hn : 1 ≤ n) (σ : G n) :
    ∑ i ∈ (Finset.range (orbits σ).card).filter (fun i => 0 < cycRaw n σ i),
      Finsupp.single (cycRaw n σ i) (1 : ℕ) =
    (cycFinsupp σ).mapDomain (fun m : ℕ => (m : ℝ) / (n : ℝ)) := by
  have hfilt : (Finset.range (orbits σ).card).filter (fun i => 0 < cycRaw n σ i) =
      Finset.range (orbits σ).card := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hi
    unfold cycRaw; rw [dite_eq_left hi]
    have hc : 0 < (((orbits σ).equivFin.symm ⟨i, hi⟩).1).card :=
      orbitOf_card_pos σ ((orbits σ).equivFin.symm ⟨i, hi⟩).2
    positivity
  rw [hfilt]
  unfold cycFinsupp
  rw [mapDomain_finset_sum]
  refine Finset.sum_bij (fun i hi => ((orbits σ).equivFin.symm ⟨i, Finset.mem_range.mp hi⟩).1)
    (fun i hi => ((orbits σ).equivFin.symm ⟨i, Finset.mem_range.mp hi⟩).2)
    (fun i₁ _ i₂ _ h => congrArg Fin.val ((orbits σ).equivFin.symm.injective (Subtype.ext h)))
    (fun C hC => ⟨((orbits σ).equivFin ⟨C, hC⟩).1, Finset.mem_range.mpr ((orbits σ).equivFin ⟨C, hC⟩).2,
      by simp⟩)
    (fun i hi => by
      unfold cycRaw
      rw [dite_eq_left (Finset.mem_range.mp hi), Finsupp.mapDomain_single])

lemma cycNorm_eq_of_cycFinsupp_eq {n : ℕ} (hn : 1 ≤ n) {σ τ : G n}
    (h : cycFinsupp σ = cycFinsupp τ) : cycNorm n σ = cycNorm n τ := by
  refine rank_eq_of_posMultiset_eq (cycRaw_nonneg n σ) (cycRaw_nonneg n τ)
    (fun i hi => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hi)])
    (fun i hi => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hi)]) ?_
  rw [cycRaw_posMultiset hn σ, cycRaw_posMultiset hn τ, h]

lemma cycNorm_conj {n : ℕ} (hn : 1 ≤ n) (σ τ : G n) :
    cycNorm n (τ * σ * τ⁻¹) = cycNorm n σ :=
  cycNorm_eq_of_cycFinsupp_eq hn (cycFinsupp_conj σ τ)

/-- Sorted enumeration of `orbits σ` realizing `cycNorm n σ` explicitly. -/
lemma exists_sorted_orbits {n : ℕ} (hn : 1 ≤ n) (σ : G n) :
    ∃ (orb : Fin (orbits σ).card ≃ {C // C ∈ orbits σ}),
      (∀ i : Fin (orbits σ).card, cycNorm n σ i.1 = ((orb i).1.card : ℝ) / (n : ℝ)) ∧
      (∀ i : ℕ, (orbits σ).card ≤ i → cycNorm n σ i = 0) := by
  let le_dec : Finset (Fin n) → Finset (Fin n) → Bool := fun C₁ C₂ => decide (C₂.card ≤ C₁.card)
  let L := (orbits σ).toList.mergeSort le_dec
  have hperm : L.Perm (orbits σ).toList := List.mergeSort_perm _ _
  have hlen : L.length = (orbits σ).card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ C, C ∈ L ↔ C ∈ orbits σ := fun C => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hpair : L.Pairwise (fun C₁ C₂ => le_dec C₁ C₂ = true) :=
    List.pairwise_mergeSort (le := le_dec)
      (fun a b c h1 h2 => by
        simp only [le_dec, decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by
        simp only [le_dec, Bool.or_eq_true, decide_eq_true_eq]; omega)
      _
  let orbFun : Fin (orbits σ).card → {C // C ∈ orbits σ} := fun i =>
    ⟨L[i.1]'(by omega), (hmem _).mp (List.getElem_mem _)⟩
  have horb_inj : Function.Injective orbFun := fun i j hij => by
    have hval : L[i.1]'(by omega) = L[j.1]'(by omega) := congrArg Subtype.val hij
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext heq
  let orb : Fin (orbits σ).card ≃ {C // C ∈ orbits σ} :=
    Equiv.ofBijective orbFun ((Fintype.bijective_iff_injective_and_card orbFun).mpr
      ⟨horb_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩)
  let y : Y := fun i => if hi : i < (orbits σ).card then ((orb ⟨i, hi⟩).1.card : ℝ) / (n : ℝ) else 0
  have hy_anti : Antitone y := by
    intro i j hij
    dsimp only [y]
    split_ifs with hj hi hi
    · have hlt : i < j ∨ i = j := lt_or_eq_of_le hij
      rcases hlt with hlt | rfl
      · have hle := List.pairwise_iff_getElem.mp hpair i j (by omega) (by omega) hlt
        simp only [le_dec, decide_eq_true_eq] at hle
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
      · exact le_rfl
    · omega
    · positivity
    · exact le_rfl
  have hy0 : ∀ i, 0 ≤ y i := fun i => by dsimp [y]; split_ifs <;> positivity
  have hy1 : ∀ i, y i ≤ 1 := fun i => by
    dsimp [y]
    split_ifs with hi
    · have hle : (orb ⟨i, hi⟩).1.card ≤ n := by
        simpa using Finset.card_le_univ (orb ⟨i, hi⟩).1
      exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hle)
    · exact zero_le_one
  have hy_eq : cycNorm n σ = y := by
    rw [← rank_fixed hy_anti hy0 hy1]
    refine rank_eq_of_posMultiset_eq (cycRaw_nonneg n σ) hy0
      (fun i hi => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hi)])
      (fun i hi => by dsimp [y]; rw [dite_eq_right (mt Finset.mem_range.mpr hi)]) ?_
    rw [cycRaw_posMultiset hn σ]
    have hfilt_y : (Finset.range (orbits σ).card).filter (fun i => 0 < y i) =
        Finset.range (orbits σ).card := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi
      dsimp [y]; rw [dite_eq_left hi]
      have hc := orbitOf_card_pos σ (orb ⟨i, hi⟩).2
      positivity
    rw [hfilt_y]
    unfold cycFinsupp
    rw [mapDomain_finset_sum]
    symm
    refine Finset.sum_bij (fun i hi => (orb ⟨i, Finset.mem_range.mp hi⟩).1)
      (fun i hi => (orb ⟨i, Finset.mem_range.mp hi⟩).2)
      (fun i₁ _ i₂ _ h => congrArg Fin.val (orb.injective (Subtype.ext h)))
      (fun C hC => ⟨(orb.symm ⟨C, hC⟩).1, Finset.mem_range.mpr (orb.symm ⟨C, hC⟩).2, by simp⟩)
      (fun i hi => by
        dsimp [y]
        rw [dite_eq_left (Finset.mem_range.mp hi), Finsupp.mapDomain_single])
  refine ⟨orb, fun i => ?_, fun i hi => ?_⟩
  · rw [hy_eq]; dsimp [y]; rw [ite_eq_left i.2]
  · rw [hy_eq]; dsimp [y]; rw [dite_eq_right (by omega)]

/-- Power sum on `Y`: `powSumY b x = ∑' i, (x i) ^ b`. -/
def powSumY (b : ℕ) (x : Y) : ℝ := ∑' i : ℕ, (x i) ^ b

/-- Product of power sums on `Y`. -/
def powSumMonY {m : ℕ} (b : Fin m → ℕ) (x : Y) : ℝ := ∏ j : Fin m, powSumY (b j) x

lemma powSumY_cycNorm {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b) (σ : G n) :
    powSumY b (cycNorm n σ) = ∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ b := by
  obtain ⟨orb, hlt, hge⟩ := exists_sorted_orbits hn σ
  unfold powSumY
  rw [tsum_eq_sum (s := Finset.range (orbits σ).card)]
  · refine Finset.sum_bij (fun i hi => (orb ⟨i, Finset.mem_range.mp hi⟩).1)
      (fun i hi => (orb ⟨i, Finset.mem_range.mp hi⟩).2)
      (fun i₁ _ i₂ _ h => congrArg Fin.val (orb.injective (Subtype.ext h)))
      (fun C hC => ⟨(orb.symm ⟨C, hC⟩).1, Finset.mem_range.mpr (orb.symm ⟨C, hC⟩).2, by simp⟩)
      (fun i hi => by rw [hlt ⟨i, Finset.mem_range.mp hi⟩])
  · intro i hi
    rw [hge i (by simpa [Finset.mem_range] using hi), zero_pow (by omega)]

lemma powSumMonY_cycNorm {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, 1 ≤ b j)
    (σ : G n) : powSumMonY b (cycNorm n σ) = powSumMonPerm n b σ := by
  unfold powSumMonY powSumMonPerm
  refine Finset.prod_congr rfl fun j _ => powSumY_cycNorm hn (hb j) σ

/-! ### Continuous extension and properties of `RefreshPath.kernel` -/

lemma kernel_bound {f : Y → ℝ} (hf : Test f) {x : Y} (hx : State x) :
    |kernel f x| ≤ 1 := by
  rw [kernel_eq]
  exact pair_bound (state_mem hx) (payoff_bound hf x)

lemma kernel_congr {f g : Y → ℝ} (h : ∀ x, State x → f x = g x)
    {x : Y} (hx : State x) : kernel f x = kernel g x := by
  have he : payoff f x = payoff g x := by
    funext i j
    unfold payoff
    split
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      exact h _ (rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
    · rename_i hij
      exact h _ (rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))
  rw [kernel_eq, kernel_eq, he]

lemma extend_kernel {f : Y → ℝ} (hf : Test f) :
    ∃ g, Test g ∧ ∀ x, State x → g x = kernel f x := by
  let a : C(simplex, ℝ) :=
    ⟨fun x => f x.val + pairAvg x.val (delta f x.val),
      (hf.1.comp continuous_subtype_val).add (delta_cont hf)⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq closed_simplex a
  refine ⟨fun x => max (-1) (min (g x) 1), ⟨continuous_const.max
    (g.continuous.min continuous_const), fun x => ?_⟩, fun x hx => ?_⟩
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · have he : g x = f x + pairAvg x (delta f x) :=
      DFunLike.congr_fun hg (⟨x, state_mem hx⟩ : simplex)
    rw [delta_state hf hx] at he
    have h' : g x = kernel f x := by linarith
    obtain ⟨h1, h2⟩ := abs_le.mp (kernel_bound hf hx)
    simp only [h', min_eq_left h2, max_eq_right h1]

lemma kernel_iterate_extend (m : ℕ) {f : Y → ℝ} (hf : Test f) :
    ∃ g, Test g ∧ ∀ x, State x → g x = (kernel^[m] f) x := by
  induction m with
  | zero => exact ⟨f, hf, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨g, hg, hgeq⟩ := ih
    obtain ⟨h, hh, hheq⟩ := extend_kernel hg
    refine ⟨h, hh, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply', hheq x hx]
    exact kernel_congr hgeq hx

lemma test_mul {f g : Y → ℝ} (hf : Test f) (hg : Test g) : Test (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2 x)).trans (hg.2 x)

/-! ### Section B: Exact Stick-Breaking Coupling `Unif(G N) → PD(1)` -/

section StickCoupling

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {U P : Θ → Y}

/-- Rectangle measure for half-open intervals `(a i, b i]` from CDF rectangle law. -/
lemma measure_Ioc_pi (hUm : Measurable U) (_hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (s : ℕ) (a b : Fin s → ℝ) (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    (ν {θ | ∀ i : Fin s, U θ i.val ∈ Set.Ioc (a i) (b i)}).toReal =
      ∏ i : Fin s, (b i - a i) := by
  -- Prove by induction on `k ≤ s` that the first `k` coords lie in `(a i, b i]` and the rest `≤ b i`
  have hind : ∀ k ≤ s, ∀ (b' : Fin s → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ b' i ∧ b' i ≤ 1) →
      (ν {θ | (∀ i : Fin s, i.1 < k → U θ i.1 ∈ Set.Ioc (a i) (b' i)) ∧
              (∀ i : Fin s, k ≤ i.1 → U θ i.1 ≤ b' i)}).toReal =
      (∏ i : Fin s, if i.1 < k then b' i - a i else b' i) := by
    intro k
    induction k with
    | zero =>
      intro _ b' hb'
      have hset : {θ | (∀ i : Fin s, i.1 < 0 → U θ i.1 ∈ Set.Ioc (a i) (b' i)) ∧
          (∀ i : Fin s, 0 ≤ i.1 → U θ i.1 ≤ b' i)} = {θ | ∀ i : Fin s, U θ i.1 ≤ b' i} := by
        ext θ; simp
      rw [hset, hlaw s b' (fun i => ⟨(hb' i).1.trans (hb' i).2.1, (hb' i).2.2⟩)]
      refine Finset.prod_congr rfl fun i _ => by simp
    | succ k ih =>
      intro hk b' hb'
      let kFin : Fin s := ⟨k, hk⟩
      let bLo : Fin s → ℝ := Function.update b' kFin (a kFin)
      have hbLo : ∀ i, 0 ≤ a i ∧ a i ≤ bLo i ∧ bLo i ≤ 1 := fun i => by
        dsimp [bLo]
        by_cases hi : i = kFin
        · subst hi; rw [Function.update_self]; exact ⟨(hb' _).1, le_rfl, (hb' _).2.1.trans (hb' _).2.2⟩
        · rw [Function.update_of_ne hi]; exact hb' i
      let E_all := {θ | (∀ i : Fin s, i.1 < k → U θ i.1 ∈ Set.Ioc (a i) (b' i)) ∧
                        (∀ i : Fin s, k ≤ i.1 → U θ i.1 ≤ b' i)}
      let E_lo := {θ | (∀ i : Fin s, i.1 < k → U θ i.1 ∈ Set.Ioc (a i) (bLo i)) ∧
                       (∀ i : Fin s, k ≤ i.1 → U θ i.1 ≤ bLo i)}
      let E_mid := {θ | (∀ i : Fin s, i.1 < k + 1 → U θ i.1 ∈ Set.Ioc (a i) (b' i)) ∧
                        (∀ i : Fin s, k + 1 ≤ i.1 → U θ i.1 ≤ b' i)}
      have hdisj : Disjoint E_lo E_mid := by
        rw [Set.disjoint_left]
        intro θ h1 h2
        have hle : U θ k ≤ a kFin := by
          have := h1.2 kFin le_rfl
          dsimp [bLo] at this; rwa [Function.update_self] at this
        have hgt : a kFin < U θ k := (h2.1 kFin (Nat.lt_succ_self k)).1
        linarith
      have hunion : E_all = E_lo ∪ E_mid := by
        ext θ
        simp only [E_all, E_lo, E_mid, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hle : U θ k ≤ a kFin
          · left
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have hne : i ≠ kFin := fun h => by subst h; dsimp [kFin] at hi; omega
              dsimp [bLo]; rw [Function.update_of_ne hne]; exact h1 i hi
            · dsimp [bLo]
              by_cases hik : i = kFin
              · subst hik; rw [Function.update_self]; exact hle
              · rw [Function.update_of_ne hik]; exact h2 i hi
          · right
            refine ⟨fun i hi => ?_, fun i hi => h2 i (by omega)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact h1 i hlt
            · have hik : i = kFin := Fin.ext heq
              subst hik
              exact ⟨lt_of_not_ge hle, h2 kFin le_rfl⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have hne : i ≠ kFin := fun h => by subst h; dsimp [kFin] at hi; omega
              have := h1 i hi; dsimp [bLo] at this; rwa [Function.update_of_ne hne] at this
            · have := h2 i hi; dsimp [bLo] at this
              by_cases hik : i = kFin
              · subst hik; rw [Function.update_self] at this; exact this.trans (hb' _).2.1
              · rwa [Function.update_of_ne hik] at this
          · refine ⟨fun i hi => h1 i (by omega), fun i hi => ?_⟩
            rcases lt_or_eq_of_le hi with hlt | heq
            · exact h2 i (by omega)
            · have hik : i = kFin := Fin.ext heq.symm
              subst hik; exact (h1 kFin (Nat.lt_succ_self k)).2
      have hmeas_mid : MeasurableSet E_mid := by
        have h1 : E_mid = (⋂ i : Fin s, if i.1 < k + 1 then (fun θ => U θ i.1) ⁻¹' Set.Ioc (a i) (b' i) else Set.univ) ∩
            (⋂ i : Fin s, if k + 1 ≤ i.1 then (fun θ => U θ i.1) ⁻¹' Set.Iic (b' i) else Set.univ) := by
          ext θ; simp [E_mid]
        rw [h1]
        refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)
        · split_ifs
          · exact measurableSet_Ioc.preimage ((measurable_pi_apply i.1).comp hUm)
          · exact MeasurableSet.univ
        · split_ifs
          · exact measurableSet_Iic.preimage ((measurable_pi_apply i.1).comp hUm)
          · exact MeasurableSet.univ
      have hadd : (ν E_all).toReal = (ν E_lo).toReal + (ν E_mid).toReal := by
        rw [hunion, measure_union hdisj hmeas_mid, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hall := ih (Nat.le_of_succ_le hk) b' hb'
      have hlo := ih (Nat.le_of_succ_le hk) bLo hbLo
      have hmid : (ν E_mid).toReal = (ν E_all).toReal - (ν E_lo).toReal := by linarith
      rw [hmid, hall, hlo]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin)]
      simp only [kFin, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, bLo, Function.update_self]
      have hprod_eq : ∏ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), (if i.1 < k then bLo i - a i else bLo i) =
          ∏ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), (if i.1 < k then b' i - a i else b' i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hi).1
        dsimp [bLo]; rw [Function.update_of_ne hne]
      have hprod_eq2 : ∏ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), (if i.1 < k + 1 then b' i - a i else b' i) =
          ∏ i ∈ Finset.univ.erase (⟨k, hk⟩ : Fin s), (if i.1 < k then b' i - a i else b' i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
        simp only [hiff]
      rw [hprod_eq, hprod_eq2]; ring
  have hfull := hind s le_rfl b hab
  have hset : {θ | (∀ i : Fin s, i.1 < s → U θ i.1 ∈ Set.Ioc (a i) (b i)) ∧
      (∀ i : Fin s, s ≤ i.1 → U θ i.1 ≤ b i)} =
      {θ | ∀ i : Fin s, U θ i.1 ∈ Set.Ioc (a i) (b i)} := by
    ext θ; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i => h.1 i i.2, fun h => ⟨fun i _ => h i, fun i hi => absurd hi (not_le_of_gt i.2)⟩⟩
  rw [hset] at hfull
  rw [hfull]
  refine Finset.prod_congr rfl fun i _ => by simp [i.2]

lemma measure_coord_eq_zero (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (j : ℕ) (c : ℝ) : ν {θ | U θ j = c} = 0 := by
  by_cases hc : 0 < c ∧ c ≤ 1
  · have hbound : ∀ m : ℕ, ν.real {θ | U θ j = c} ≤ 1 / ((m : ℝ) + 1) := by
      intro m
      let a : Fin (j + 1) → ℝ := fun i => if i.1 = j then max 0 (c - 1 / ((m : ℝ) + 1)) else 0
      let b : Fin (j + 1) → ℝ := fun i => if i.1 = j then c else 1
      have hab : ∀ i : Fin (j + 1), 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 := fun i => by
        dsimp [a, b]; split_ifs
        · refine ⟨le_max_left _ _, max_le hc.1.le ?_, hc.2⟩
          have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · exact ⟨le_rfl, zero_le_one, le_rfl⟩
      have hsub : {θ | U θ j = c} ⊆ {θ | ∀ i : Fin (j + 1), U θ i.1 ∈ Set.Ioc (a i) (b i)} := by
        intro θ hθ i
        dsimp [a, b]; split_ifs with hi
        · rw [hi, hθ, Set.mem_Ioc]
          refine ⟨max_lt hc.1 ?_, le_rfl⟩
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · exact ⟨(hu θ i.1).1, (hu θ i.1).2.le⟩
      refine (measureReal_mono hsub).trans ?_
      rw [Measure.real, measure_Ioc_pi hUm hu hlaw (j + 1) a b hab]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last j))]
      have hrest : ∏ i ∈ Finset.univ.erase (Fin.last j), (b i - a i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i.1 ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        dsimp [a, b]; simp [hne]
      rw [hrest, mul_one]
      dsimp [a, b]; simp only [↓reduceIte]
      have : c - 1 / ((m : ℝ) + 1) ≤ max 0 (c - 1 / ((m : ℝ) + 1)) := le_max_right _ _
      linarith
    have hle0 : ν.real {θ | U θ j = c} ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hbound
    exact (measureReal_eq_zero_iff (μ := ν)).mp (le_antisymm hle0 measureReal_nonneg)
  · have hemp : {θ | U θ j = c} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hc ⟨h ▸ (hu θ j).1, h ▸ (hu θ j).2.le⟩
    rw [hemp, measure_empty]

lemma measure_Ico_pi (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (s : ℕ) (a b : Fin s → ℝ) (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    (ν {θ | ∀ i : Fin s, U θ i.val ∈ Set.Ico (a i) (b i)}).toReal =
      ∏ i : Fin s, (b i - a i) := by
  let S_ico := {θ | ∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)}
  let S_ioc := {θ | ∀ i : Fin s, U θ i.1 ∈ Set.Ioc (a i) (b i)}
  let Nset : Set Θ := ⋃ i : Fin s, ({θ | U θ i.1 = a i} ∪ {θ | U θ i.1 = b i})
  have hN0 : ν Nset = 0 := by
    refine measure_iUnion_null fun i => measure_union_null ?_ ?_
    · exact measure_coord_eq_zero hUm hu hlaw i.1 (a i)
    · exact measure_coord_eq_zero hUm hu hlaw i.1 (b i)
  have hae : S_ico =ᵐ[ν] S_ioc := by
    have hsub : symmDiff S_ico S_ioc ⊆ Nset := by
      intro θ hθ
      by_contra hnot
      simp only [Nset, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hnot
      have hiff : θ ∈ S_ico ↔ θ ∈ S_ioc := by
        simp only [S_ico, S_ioc, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc]
        refine forall_congr' fun i => ?_
        have ⟨hne1, hne2⟩ := hnot i
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne1), h2.le⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.le, lt_of_le_of_ne h2 hne2⟩
      rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mp h1)
      · exact h2 (hiff.mpr h1)
    exact Filter.mem_of_superset (compl_mem_ae_iff.mpr hN0) fun θ hθ =>
      ⟨fun h => by by_contra h'; exact hθ (hsub (Or.inl ⟨h, h'⟩)),
       fun h => by by_contra h'; exact hθ (hsub (Or.inr ⟨h, h'⟩))⟩
  rw [measure_congr hae]
  exact measure_Ioc_pi hUm hu hlaw s a b hab

/-! #### Exact uniform permutation cycle-length polynomial and stick-breaking process -/

/-- Generating polynomial of the exact cycle-length multiset law of `Unif(G m)`. -/
def permLawPoly (m : ℕ) : MvPolynomial ℕ ℝ :=
  (1 / (m.factorial : ℝ)) • ∑ σ : G m, orbitProd (fun r => MvPolynomial.X (R := ℝ) r) σ

lemma orbitProd_X_eq_monomial {m : ℕ} (σ : G m) :
    orbitProd (fun r => MvPolynomial.X (R := ℝ) r) σ =
      MvPolynomial.monomial (cycFinsupp σ) (1 : ℝ) := by
  unfold orbitProd cycFinsupp
  induction (orbits σ) using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert C s hC ih =>
    rw [Finset.prod_insert hC, Finset.sum_insert hC, ih]
    dsimp only
    rw [show MvPolynomial.X (R := ℝ) C.card = MvPolynomial.monomial (Finsupp.single C.card 1) (1 : ℝ) from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one]

lemma coeff_permLawPoly (m : ℕ) (μ : ℕ →₀ ℕ) :
    (permLawPoly m).coeff μ =
      (1 / (m.factorial : ℝ)) * ∑ σ : G m, if cycFinsupp σ = μ then (1 : ℝ) else 0 := by
  unfold permLawPoly
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [orbitProd_X_eq_monomial, MvPolynomial.coeff_monomial]

lemma permLawPoly_zero : permLawPoly 0 = 1 := by
  unfold permLawPoly
  rw [Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  have h1 : (Finset.univ : Finset (G 0)) = {1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Equiv.ext fun x => Fin.elim0 x
  rw [h1, Finset.sum_singleton]
  have hemp : orbits (1 : G 0) = ∅ := by
    ext C; simp only [orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨x, _⟩; exact Fin.elim0 x
  simp [orbitProd, hemp]

lemma permLawPoly_recurrence (m : ℕ) :
    permLawPoly (m + 1) =
      (1 / ((m + 1 : ℕ) : ℝ)) • ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.X (k + 1) * permLawPoly (m - k) := by
  unfold permLawPoly
  rw [orbitProd_recurrence (fun r => MvPolynomial.X (R := ℝ) r) m, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdesc_nat : m.descFactorial k * (m - k).factorial = m.factorial := by
    clear hk
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.descFactorial_succ]
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hfac := ihk (by omega)
      rw [hsub, Nat.factorial_succ] at hfac
      linarith [show (m - k) * m.descFactorial k * (m - (k + 1)).factorial =
        m.descFactorial k * ((m - (k + 1) + 1) * (m - (k + 1)).factorial) by rw [← hsub]; ring]
  have hdesc : (m.descFactorial k : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast hdesc_nat
  have hfac_succ : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (m.factorial : ℝ) ≠ 0 := by positivity
  have hne3 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_smul_comm, smul_smul]
  have hcast : ((m.descFactorial k : ℕ) : MvPolynomial ℕ ℝ) =
      MvPolynomial.C ((m.descFactorial k : ℕ) : ℝ) := by simp
  rw [hcast, ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, smul_smul]
  congr 1
  field_simp [hne1, hne2, hne3]
  rw [hfac_succ, ← hdesc]; ring

/-- Discrete stick-breaking multiset `stickFinsupp u m s` starting at coordinate `s` with mass `m`. -/
def stickFinsupp (u : Y) (m : ℕ) (s : ℕ) : ℕ →₀ ℕ :=
  match m with
  | 0 => 0
  | m' + 1 =>
    let l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
    Finsupp.single l 1 + stickFinsupp u (m' + 1 - l) (s + 1)
termination_by m
decreasing_by
  have : 1 ≤ min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1) := le_min (Nat.succ_pos _) (Nat.succ_pos _)
  omega

lemma stickFinsupp_zero (u : Y) (s : ℕ) : stickFinsupp u 0 s = 0 := by
  unfold stickFinsupp; rfl

lemma stickFinsupp_succ (u : Y) (m' s : ℕ) :
    stickFinsupp u (m' + 1) s =
      let l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
      Finsupp.single l 1 + stickFinsupp u (m' + 1 - l) (s + 1) := by
  conv_lhs => unfold stickFinsupp

/-- Discrete stick-breaking length sequence `stickSeq u m s k` (0 once stick is exhausted). -/
def stickSeq (u : Y) (m : ℕ) (s : ℕ) (k : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m' + 1 =>
    let l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
    match k with
    | 0 => l
    | k' + 1 => stickSeq u (m' + 1 - l) (s + 1) k'
termination_by m
decreasing_by
  have : 1 ≤ min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1) := le_min (Nat.succ_pos _) (Nat.succ_pos _)
  omega

lemma stickSeq_zero (u : Y) (s k : ℕ) : stickSeq u 0 s k = 0 := by
  unfold stickSeq; rfl

lemma stickSeq_succ_zero (u : Y) (m' s : ℕ) :
    stickSeq u (m' + 1) s 0 = min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1) := by
  conv_lhs => unfold stickSeq

lemma stickSeq_succ_succ (u : Y) (m' s k' : ℕ) :
    stickSeq u (m' + 1) s (k' + 1) =
      stickSeq u (m' + 1 - min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)) (s + 1) k' := by
  conv_lhs => unfold stickSeq

lemma stickSeq_zero_of_ge (u : Y) (m s k : ℕ) (hk : m ≤ k) : stickSeq u m s k = 0 := by
  induction m using Nat.strong_induction_on generalizing s k with
  | ind m ih =>
    cases m with
    | zero => exact stickSeq_zero u s k
    | succ m' =>
      cases k with
      | zero => omega
      | succ k' =>
        rw [stickSeq_succ_succ]
        set l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
        have hl1 : 1 ≤ l := le_min (Nat.succ_pos _) (Nat.succ_pos _)
        exact ih (m' + 1 - l) (by omega) (s + 1) k' (by omega)

lemma stickSeq_sum (u : Y) (m s : ℕ) : ∑ k ∈ Finset.range m, stickSeq u m s k = m := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ', stickSeq_succ_zero]
      set l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
      have hl1 : 1 ≤ l := le_min (Nat.succ_pos _) (Nat.succ_pos _)
      have hle : l ≤ m' + 1 := min_le_right _ _
      have hrest : ∑ k ∈ Finset.range m', stickSeq u (m' + 1) s (k + 1) =
          ∑ k ∈ Finset.range (m' + 1 - l), stickSeq u (m' + 1 - l) (s + 1) k := by
        simp_rw [stickSeq_succ_succ]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        exact stickSeq_zero_of_ge u (m' + 1 - l) (s + 1) k (by simpa [Finset.mem_range] using hk)
      rw [hrest, ih (m' + 1 - l) (by omega) (s + 1)]
      omega

lemma stickSeq_posMultiset (u : Y) (m s : ℕ) :
    (∑ k ∈ (Finset.range m).filter (fun k => 0 < stickSeq u m s k),
      Finsupp.single (stickSeq u m s k) (1 : ℕ)) = stickFinsupp u m s := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    cases m with
    | zero => rw [stickFinsupp_zero]; simp
    | succ m' =>
      set l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
      have hl1 : 1 ≤ l := le_min (Nat.succ_pos _) (Nat.succ_pos _)
      rw [Finset.sum_filter, Finset.sum_range_succ', stickSeq_succ_zero, ite_eq_left (by omega : 0 < l)]
      simp_rw [stickSeq_succ_succ]
      have htail : ∑ k ∈ Finset.range m',
          (if 0 < stickSeq u (m' + 1 - l) (s + 1) k then
            Finsupp.single (stickSeq u (m' + 1 - l) (s + 1) k) (1 : ℕ) else 0) =
          ∑ k ∈ (Finset.range (m' + 1 - l)).filter (fun k => 0 < stickSeq u (m' + 1 - l) (s + 1) k),
            Finsupp.single (stickSeq u (m' + 1 - l) (s + 1) k) (1 : ℕ) := by
        rw [Finset.sum_filter]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        rw [stickSeq_zero_of_ge u (m' + 1 - l) (s + 1) k (by simpa [Finset.mem_range] using hk)]
        simp
      rw [htail, ih (m' + 1 - l) (by omega) (s + 1), add_comm, stickFinsupp_succ]

lemma cycNorm_eq_rank_stickSeq {n : ℕ} (hn : 1 ≤ n) (σ : G n) (u : Y)
    (heq : cycFinsupp σ = stickFinsupp u n 0) :
    cycNorm n σ = rank (fun k => (stickSeq u n 0 k : ℝ) / (n : ℝ)) := by
  refine rank_eq_of_posMultiset_eq (Sx := Finset.range (orbits σ).card) (Sy := Finset.range n)
    (cycRaw_nonneg n σ) (fun k => by positivity)
    (fun i hi => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hi)])
    (fun k hk => by rw [stickSeq_zero_of_ge u n 0 k (by simpa [Finset.mem_range] using hk)]; simp) ?_
  rw [cycRaw_posMultiset hn σ, heq, ← stickSeq_posMultiset u n 0, mapDomain_finset_sum]
  have hfilt : (Finset.range n).filter (fun k => 0 < (stickSeq u n 0 k : ℝ) / (n : ℝ)) =
      (Finset.range n).filter (fun k => 0 < stickSeq u n 0 k) := by
    ext k
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    have hn0 : (0 : ℝ) < n := by positivity
    rw [div_pos_iff_of_pos_right hn0, Nat.cast_pos]
  rw [hfilt]
  refine Finset.sum_congr rfl fun k _ => by rw [Finsupp.mapDomain_single]

/-- Exact law & measurability of `stickFinsupp (U θ) m s` on any initial rectangle! -/
lemma stickFinsupp_law_and_meas (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) :
    ∀ (m s : ℕ) (μ : ℕ →₀ ℕ),
      MeasurableSet {θ | stickFinsupp (U θ) m s = μ} ∧
      ∀ (a b : Fin s → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
        (ν {θ | (∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)) ∧
                stickFinsupp (U θ) m s = μ}).toReal =
        (∏ i : Fin s, (b i - a i)) * (permLawPoly m).coeff μ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s μ
    cases m with
    | zero =>
      simp_rw [stickFinsupp_zero]
      by_cases hμ : (0 : ℕ →₀ ℕ) = μ
      · subst hμ
        refine ⟨by simp, fun a b hab => ?_⟩
        simp only [and_true, permLawPoly_zero, MvPolynomial.coeff_one, ↓reduceIte, mul_one]
        exact measure_Ico_pi hUm hu hlaw s a b hab
      · refine ⟨by simp [hμ], fun a b _ => ?_⟩
        simp [hμ, permLawPoly_zero, MvPolynomial.coeff_one]
    | succ m' =>
      -- Partition by first stick length `k + 1` for `k ∈ range (m' + 1)`
      have hfloor_iff : ∀ (θ : Θ) (k : ℕ), k < m' + 1 →
          (min (Nat.floor (U θ s * (m' + 1 : ℝ)) + 1) (m' + 1) = k + 1 ↔
            U θ s ∈ Set.Ico ((k : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) := by
        intro θ k hk
        have hmpos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hlt_m : U θ s * ((m' + 1 : ℕ) : ℝ) < ((m' + 1 : ℕ) : ℝ) := by
          have := (hu θ s).2
          nlinarith
        have hfl_lt : Nat.floor (U θ s * ((m' + 1 : ℕ) : ℝ)) < m' + 1 :=
          (Nat.floor_lt (by have := (hu θ s).1; positivity)).mpr hlt_m
        have hmin_eq : min (Nat.floor (U θ s * (m' + 1 : ℝ)) + 1) (m' + 1) =
            Nat.floor (U θ s * ((m' + 1 : ℕ) : ℝ)) + 1 := by
          have hcast : (m' + 1 : ℝ) = ((m' + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [hcast]; exact min_eq_left (by omega)
        rw [hmin_eq, Nat.add_right_cancel_iff, Nat.floor_eq_iff (by have := (hu θ s).1; positivity)]
        rw [Set.mem_Ico, div_le_iff₀ hmpos, lt_div_iff₀ hmpos]
        push_cast; rfl
      have hstep_set : {θ | stickFinsupp (U θ) (m' + 1) s = μ} =
          ⋃ k : Fin (m' + 1),
            {θ | U θ s ∈ Set.Ico ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) ∧
                 Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ} := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        set l := min (Nat.floor (U θ s * (m' + 1 : ℝ)) + 1) (m' + 1)
        have hl1 : 1 ≤ l := le_min (Nat.succ_pos _) (Nat.succ_pos _)
        have hle : l ≤ m' + 1 := min_le_right _ _
        have hdef : stickFinsupp (U θ) (m' + 1) s = Finsupp.single l 1 + stickFinsupp (U θ) (m' + 1 - l) (s + 1) :=
          stickFinsupp_succ (U θ) m' s
        rw [hdef]
        constructor
        · intro heq
          refine ⟨⟨l - 1, by omega⟩, ?_, ?_⟩
          · exact (hfloor_iff θ (l - 1) (by omega)).mp (by omega)
          · have hsub1 : l - 1 + 1 = l := by omega
            have hsub2 : m' - (l - 1) = m' + 1 - l := by omega
            rw [hsub1, hsub2]; exact heq
        · rintro ⟨k, hkIco, heq⟩
          have hl_eq : l = k.1 + 1 := (hfloor_iff θ k.1 k.2).mpr hkIco
          have hsub : m' + 1 - (k.1 + 1) = m' - k.1 := by omega
          rw [hl_eq, hsub]; exact heq
      have hpiece_meas : ∀ k : Fin (m' + 1),
          MeasurableSet {θ | U θ s ∈ Set.Ico ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) ∧
                             Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ} := by
        intro k
        have h1 : MeasurableSet {θ | U θ s ∈ Set.Ico ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))} :=
          measurableSet_Ico.preimage ((measurable_pi_apply s).comp hUm)
        by_cases hμk : 1 ≤ μ (k.1 + 1)
        · have heq_set : {θ | Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ} =
              {θ | stickFinsupp (U θ) (m' - k.1) (s + 1) = μ - Finsupp.single (k.1 + 1) 1} := by
            ext θ; simp only [Set.mem_ofPred_eq]
            constructor
            · intro h; ext r
              have := congrArg (fun f : ℕ →₀ ℕ => f r) h
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
              split_ifs at this ⊢ <;> omega
            · intro h; ext r
              have := congrArg (fun f : ℕ →₀ ℕ => f r) h
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
              split_ifs at this ⊢ with hr
              · subst hr; omega
              · omega
          exact h1.inter (heq_set ▸ (ih (m' - k.1) (by omega) (s + 1) (μ - Finsupp.single (k.1 + 1) 1)).1)
        · have hemp : {θ | Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ} = ∅ := by
            ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro h
            have := congrArg (fun f : ℕ →₀ ℕ => f (k.1 + 1)) h
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
            omega
          exact h1.inter (hemp ▸ MeasurableSet.empty)
      refine ⟨hstep_set ▸ MeasurableSet.iUnion hpiece_meas, fun a b hab => ?_⟩
      let E (k : Fin (m' + 1)) : Set Θ :=
        {θ | (∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)) ∧
             U θ s ∈ Set.Ico ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) ∧
             Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ}
      have hrect_meas : MeasurableSet {θ | ∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)} := by
        have : {θ | ∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)} =
            ⋂ i : Fin s, (fun θ => U θ i.1) ⁻¹' Set.Ico (a i) (b i) := by ext θ; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage ((measurable_pi_apply i.1).comp hUm)
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k => hrect_meas.inter (hpiece_meas k)
      have hE_disj : Pairwise (fun k₁ k₂ => Disjoint (E k₁) (E k₂)) := by
        intro k₁ k₂ hne
        rw [Set.disjoint_left]
        intro θ h1 h2
        have h1' := (hfloor_iff θ k₁.1 k₁.2).mpr h1.2.1
        have h2' := (hfloor_iff θ k₂.1 k₂.2).mpr h2.2.1
        exact hne (Fin.ext (by omega))
      have htot_eq : {θ | (∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)) ∧
          stickFinsupp (U θ) (m' + 1) s = μ} = ⋃ k : Fin (m' + 1), E k := by
        ext θ
        have := congrArg (fun S : Set Θ => θ ∈ S) hstep_set
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at this ⊢
        rw [this]
        exact ⟨fun ⟨h1, k, h2⟩ => ⟨k, h1, h2⟩, fun ⟨k, h1, h2⟩ => ⟨h1, k, h2⟩⟩
      rw [htot_eq, measure_iUnion hE_disj hE_meas, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      have hterm : ∀ k : Fin (m' + 1),
          (ν (E k)).toReal =
          (∏ i : Fin s, (b i - a i)) * (1 / ((m' + 1 : ℕ) : ℝ)) *
            (MvPolynomial.X (k.1 + 1) * permLawPoly (m' - k.1)).coeff μ := by
        intro k
        have hcoeff_X : (MvPolynomial.X (k.1 + 1) * permLawPoly (m' - k.1)).coeff μ =
            if 1 ≤ μ (k.1 + 1) then (permLawPoly (m' - k.1)).coeff (μ - Finsupp.single (k.1 + 1) 1) else 0 := by
          rw [show MvPolynomial.X (R := ℝ) (k.1 + 1) = MvPolynomial.monomial (Finsupp.single (k.1 + 1) 1) (1 : ℝ) from rfl,
            MvPolynomial.coeff_monomial_mul', one_mul]
          by_cases hμk : 1 ≤ μ (k.1 + 1)
          · have hle : Finsupp.single (k.1 + 1) 1 ≤ μ := by
              intro r; rw [Finsupp.single_apply]; split_ifs with hr
              · subst hr; exact hμk
              · exact Nat.zero_le _
            rw [ite_eq_left hle, ite_eq_left hμk]
          · have hnot : ¬ Finsupp.single (k.1 + 1) 1 ≤ μ := by
              intro hle; have := hle (k.1 + 1); simp at this; omega
            rw [ite_eq_right hnot, ite_eq_right hμk]
        rw [hcoeff_X]
        by_cases hμk : 1 ≤ μ (k.1 + 1)
        · rw [ite_eq_left hμk]
          let a' : Fin (s + 1) → ℝ := Fin.snoc a ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ))
          let b' : Fin (s + 1) → ℝ := Fin.snoc b (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))
          have hab' : ∀ i : Fin (s + 1), 0 ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ 1 := fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · dsimp [a', b']; simp only [Fin.snoc_last]
              refine ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity),
                (div_le_one (by positivity)).mpr (by exact_mod_cast (show k.1 + 1 ≤ m' + 1 by omega))⟩
            · dsimp [a', b']; simp only [Fin.snoc_castSucc]; exact hab j
          have hE_eq : E k = {θ | (∀ i : Fin (s + 1), U θ i.1 ∈ Set.Ico (a' i) (b' i)) ∧
              stickFinsupp (U θ) (m' - k.1) (s + 1) = μ - Finsupp.single (k.1 + 1) 1} := by
            ext θ; simp only [E, Set.mem_ofPred_eq]
            have hrect_iff : ((∀ i : Fin s, U θ i.1 ∈ Set.Ico (a i) (b i)) ∧
                U θ s ∈ Set.Ico ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) ↔
                (∀ i : Fin (s + 1), U θ i.1 ∈ Set.Ico (a' i) (b' i)) := by
              constructor
              · rintro ⟨h1, h2⟩ i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · dsimp [a', b']; simp only [Fin.snoc_last]; exact h2
                · dsimp [a', b']; simp only [Fin.snoc_castSucc]; exact h1 j
              · intro h
                refine ⟨fun j => ?_, ?_⟩
                · have := h j.castSucc; dsimp [a', b'] at this; simpa using this
                · have := h (Fin.last s); dsimp [a', b'] at this; simpa using this
            have hsub_iff : (Finsupp.single (k.1 + 1) 1 + stickFinsupp (U θ) (m' - k.1) (s + 1) = μ) ↔
                (stickFinsupp (U θ) (m' - k.1) (s + 1) = μ - Finsupp.single (k.1 + 1) 1) := by
              constructor
              · intro h; ext r
                have := congrArg (fun f : ℕ →₀ ℕ => f r) h
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
                split_ifs at this ⊢ <;> omega
              · intro h; ext r
                have := congrArg (fun f : ℕ →₀ ℕ => f r) h
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
                split_ifs at this ⊢ with hr
                · subst hr; omega
                · omega
            tauto
          rw [hE_eq, (ih (m' - k.1) (by omega) (s + 1) (μ - Finsupp.single (k.1 + 1) 1)).2 a' b' hab']
          rw [Fin.prod_univ_castSucc]
          dsimp [a', b']
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hdiff : (((k.1 + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) - ((k.1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) =
              1 / ((m' + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hdiff]
        · rw [ite_eq_right hμk, mul_zero]
          have hemp : E k = ∅ := by
            ext θ; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, _, h⟩
            have := congrArg (fun f : ℕ →₀ ℕ => f (k.1 + 1)) h
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
            omega
          rw [hemp, measure_empty, ENNReal.toReal_zero]
      simp_rw [hterm]
      rw [permLawPoly_recurrence m', MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
      rw [← Finset.mul_sum, mul_assoc]
      congr 2
      exact Fin.sum_univ_eq_sum_range (fun k => (MvPolynomial.X (k + 1) * permLawPoly (m' - k)).coeff μ) (m' + 1)

/-- Exact finite-`N` expectation match between `Unif(G N)` and discrete stick-breaking! -/
lemma integral_rank_stickSeq_eq_unif (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    {n : ℕ} (hn : 1 ≤ n) (f : Y → ℝ) :
    ∫ θ, f (rank (fun k => (stickSeq (U θ) n 0 k : ℝ) / (n : ℝ))) ∂ν =
      (1 / (n.factorial : ℝ)) * ∑ σ : G n, f (cycNorm n σ) := by
  let S : Finset (ℕ →₀ ℕ) := Finset.univ.image (cycFinsupp (n := n))
  let rep : (ℕ →₀ ℕ) → Y := fun μ =>
    if h : ∃ σ : G n, cycFinsupp σ = μ then cycNorm n h.choose else 0
  have hrep_eq : ∀ σ : G n, rep (cycFinsupp σ) = cycNorm n σ := fun σ => by
    dsimp [rep]
    have hex : ∃ τ : G n, cycFinsupp τ = cycFinsupp σ := ⟨σ, rfl⟩
    rw [dite_eq_left hex]
    exact cycNorm_eq_of_cycFinsupp_eq hn hex.choose_spec
  let E (μ : ℕ →₀ ℕ) : Set Θ := {θ | stickFinsupp (U θ) n 0 = μ}
  have hsum_val : ∀ μ ∈ S,
      (ν (E μ)).toReal =
        (1 / (n.factorial : ℝ)) * ∑ σ : G n, if cycFinsupp σ = μ then (1 : ℝ) else 0 := fun μ _ => by
    have hlaw0 := (stickFinsupp_law_and_meas hUm hu hlaw n 0 μ).2 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    have htriv : {θ | (∀ i : Fin 0, U θ i.1 ∈ Set.Ico (Fin.elim0 i) (Fin.elim0 i)) ∧
        stickFinsupp (U θ) n 0 = μ} = E μ := by
      ext θ; simp only [E, Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]
    rw [htriv, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hlaw0
    rw [hlaw0, coeff_permLawPoly]
  have hE_meas : ∀ μ, MeasurableSet (E μ) := fun μ => (stickFinsupp_law_and_meas hUm hu hlaw n 0 μ).1
  have hE_disj : (S : Set (ℕ →₀ ℕ)).PairwiseDisjoint E := fun μ₁ _ μ₂ _ hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro θ h1 h2; exact hne (h1.symm.trans h2)
  have htot_prob : (ν (⋃ μ ∈ S, E μ)).toReal = 1 := by
    rw [measure_biUnion_finset hE_disj (fun μ _ => hE_meas μ),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rw [Finset.sum_congr rfl fun μ hμ => hsum_val μ hμ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ σ : G n, ∑ μ ∈ S, (if cycFinsupp σ = μ then (1 : ℝ) else 0) = 1 := fun σ => by
      rw [Finset.sum_eq_single (cycFinsupp σ)]
      · rw [ite_eq_left rfl]
      · intro μ _ hne; rw [ite_eq_right hne.symm]
      · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ σ)) h
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    exact one_div_mul_cancel hne
  have hcompl_zero : ν (⋃ μ ∈ S, E μ)ᶜ = 0 := by
    have hunion_meas : MeasurableSet (⋃ μ ∈ S, E μ) :=
      Finset.measurableSet_biUnion S fun μ _ => hE_meas μ
    have h1 : (ν (⋃ μ ∈ S, E μ)).toReal + (ν (⋃ μ ∈ S, E μ)ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hunion_meas, measure_univ, ENNReal.toReal_one]
    have h0 : (ν (⋃ μ ∈ S, E μ)ᶜ).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  have hae : (fun θ => f (rank (fun k => (stickSeq (U θ) n 0 k : ℝ) / (n : ℝ)))) =ᵐ[ν]
      (fun θ => ∑ μ ∈ S, (E μ).indicator (fun _ => f (rep μ)) θ) := by
    filter_upwards [compl_mem_ae_iff.mpr hcompl_zero] with θ hθ
    simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hθ
    obtain ⟨μ₀, hμ₀S, hθE⟩ := hθ
    rw [Finset.sum_eq_single μ₀]
    · rw [Set.indicator_of_mem hθE]
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hμ₀S
      rw [← hσ, hrep_eq σ, cycNorm_eq_rank_stickSeq hn σ (U θ) (hσ.trans hθE.symm)]
    · intro μ _ hne
      rw [Set.indicator_of_notMem]
      intro hmem; exact hne (hmem.symm.trans hθE)
    · intro h; exact absurd hμ₀S h
  rw [integral_congr_ae hae, integral_finsetSum S (fun μ _ =>
    (integrable_const (f (rep μ))).indicator (hE_meas μ))]
  have hind_int : ∀ μ ∈ S, ∫ θ, (E μ).indicator (fun _ => f (rep μ)) θ ∂ν =
      (ν (E μ)).toReal * f (rep μ) := fun μ _ => by
    rw [integral_indicator (hE_meas μ), setIntegral_const, smul_eq_mul, Measure.real]
  rw [Finset.sum_congr rfl fun μ hμ => by rw [hind_int μ hμ, hsum_val μ hμ]]
  calc ∑ μ ∈ S, ((1 / (n.factorial : ℝ)) * ∑ σ : G n, if cycFinsupp σ = μ then (1 : ℝ) else 0) * f (rep μ)
      = (1 / (n.factorial : ℝ)) * ∑ μ ∈ S, ∑ σ : G n,
          (if cycFinsupp σ = μ then f (rep μ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    _ = (1 / (n.factorial : ℝ)) * ∑ σ : G n, ∑ μ ∈ S,
          (if cycFinsupp σ = μ then f (rep μ) else 0) := by
        congr 1; exact Finset.sum_comm
    _ = (1 / (n.factorial : ℝ)) * ∑ σ : G n, f (cycNorm n σ) := by
        congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (cycFinsupp σ)]
        · rw [ite_eq_left rfl, hrep_eq σ]
        · intro μ _ hne; rw [ite_eq_right hne.symm]
        · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ σ)) h

/-! #### Pathwise convergence of discrete stick-breaking to `PD(1)` -/

/-- Remaining stick mass before step `k`. -/
def stickRem (u : Y) (m s : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => stickRem u m s k - stickSeq u m s k

lemma stickRem_succ_eq (u : Y) (m s k : ℕ) (hm : 1 ≤ m) :
    let l := min (Nat.floor (u s * (m : ℝ)) + 1) m
    stickRem u m s (k + 1) = stickRem u (m - l) (s + 1) k := by
  cases m with
  | zero => omega
  | succ m' =>
    dsimp only
    induction k with
    | zero =>
      simp only [stickRem, stickSeq_succ_zero, Nat.cast_add, Nat.cast_one]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one] at ih ⊢
      change stickRem u (m' + 1) s (k + 1) - stickSeq u (m' + 1) s (k + 1) = _
      rw [ih, stickSeq_succ_succ]; rfl

lemma stickSeq_eq_step_of_rem (u : Y) (m s k : ℕ) :
    stickSeq u m s k =
      if stickRem u m s k = 0 then 0
      else min (Nat.floor (u (s + k) * (stickRem u m s k : ℝ)) + 1) (stickRem u m s k) := by
  induction k generalizing m s with
  | zero =>
    simp only [stickRem, add_zero]
    cases m with
    | zero => simp [stickSeq_zero]
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      exact stickSeq_succ_zero u m' s
  | succ k ih =>
    cases m with
    | zero =>
      have hr0 : ∀ j, stickRem u 0 s j = 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j' ihj => simp [stickRem, ihj]
      rw [stickSeq_zero, hr0, ite_eq_left rfl]
    | succ m' =>
      set l := min (Nat.floor (u s * (m' + 1 : ℝ)) + 1) (m' + 1)
      have hrem : stickRem u (m' + 1) s (k + 1) = stickRem u (m' + 1 - l) (s + 1) k := by
        have := stickRem_succ_eq u (m' + 1) s k (Nat.succ_pos m')
        simpa [l] using this
      rw [stickSeq_succ_succ, hrem, ih (m' + 1 - l) (s + 1), show s + 1 + k = s + (k + 1) by omega]

lemma stickSeq_le_stickRem (u : Y) (m s k : ℕ) : stickSeq u m s k ≤ stickRem u m s k := by
  rw [stickSeq_eq_step_of_rem]
  split_ifs
  · exact Nat.zero_le _
  · exact min_le_right _ _

lemma stickRem_antitone (u : Y) (m s : ℕ) : Antitone (stickRem u m s) :=
  antitone_nat_of_succ_le fun k => by simp [stickRem]

lemma stickRem_approx {u : Y} (hu : ∀ i, 0 < u i ∧ u i < 1) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |(stickRem u n 0 k : ℝ) / (n : ℝ) - remainder u k| ≤ (k : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  induction k with
  | zero =>
    simp [stickRem, remainder, div_self hn_pos.ne']
  | succ k ih =>
    have hrem_nn : 0 ≤ remainder u k :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu j).2.le
    have hrem_succ : remainder u (k + 1) = remainder u k * (1 - u k) :=
      Finset.prod_range_succ _ _
    have hrem_succ_nn : 0 ≤ remainder u (k + 1) := by
      rw [hrem_succ]; exact mul_nonneg hrem_nn (sub_nonneg.mpr (hu k).2.le)
    have hseq := stickSeq_eq_step_of_rem u n 0 k
    rw [zero_add] at hseq
    have hstep_def : stickRem u n 0 (k + 1) = stickRem u n 0 k - stickSeq u n 0 k := rfl
    generalize hreq : stickRem u n 0 k = r at hseq ih hstep_def
    by_cases hr : r = 0
    · have hr' : stickRem u n 0 (k + 1) = 0 := by rw [hstep_def, hr]; simp
      rw [hr', Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hrem_succ_nn]
      rw [hr, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hrem_nn] at ih
      calc remainder u (k + 1)
          = remainder u k * (1 - u k) := hrem_succ
        _ ≤ remainder u k * 1 := mul_le_mul_of_nonneg_left (by linarith [(hu k).1]) hrem_nn
        _ = remainder u k := mul_one _
        _ ≤ (k : ℝ) / (n : ℝ) := ih
        _ ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
      have hlt_r : u k * (r : ℝ) < (r : ℝ) := by
        have hrpos : (0 : ℝ) < r := by positivity
        nlinarith [(hu k).2]
      have hfl_lt : Nat.floor (u k * (r : ℝ)) < r :=
        (Nat.floor_lt (by have := (hu k).1; positivity)).mpr hlt_r
      have hl_eq : stickSeq u n 0 k = Nat.floor (u k * (r : ℝ)) + 1 := by
        rw [hseq, ite_eq_right hr]; exact min_eq_left (by omega)
      have hl_le : stickSeq u n 0 k ≤ r := by omega
      have hfl_bounds : u k * (r : ℝ) < (stickSeq u n 0 k : ℝ) ∧
          (stickSeq u n 0 k : ℝ) ≤ u k * (r : ℝ) + 1 := by
        rw [hl_eq, Nat.cast_add, Nat.cast_one]
        have hfl_le : (Nat.floor (u k * (r : ℝ)) : ℝ) ≤ u k * (r : ℝ) :=
          Nat.floor_le (by have := (hu k).1; positivity)
        exact ⟨Nat.lt_floor_add_one _, by linarith⟩
      have hstep_sub : ((stickRem u n 0 (k + 1) : ℝ)) = (r : ℝ) - (stickSeq u n 0 k : ℝ) := by
        rw [hstep_def]; exact Nat.cast_sub hl_le
      have h1 : |(stickRem u n 0 (k + 1) : ℝ) / (n : ℝ) - ((r : ℝ) / (n : ℝ)) * (1 - u k)| ≤ 1 / (n : ℝ) := by
        rw [hstep_sub]
        have hrew : ((r : ℝ) - (stickSeq u n 0 k : ℝ)) / (n : ℝ) - (r : ℝ) / (n : ℝ) * (1 - u k) =
            (u k * (r : ℝ) - (stickSeq u n 0 k : ℝ)) / (n : ℝ) := by ring
        rw [hrew, abs_div, abs_of_pos hn_pos]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        rw [abs_le]; constructor <;> linarith [hfl_bounds.1, hfl_bounds.2]
      have h2 : |((r : ℝ) / (n : ℝ) - remainder u k) * (1 - u k)| ≤ (k : ℝ) / (n : ℝ) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hu k).2.le)]
        calc |(r : ℝ) / (n : ℝ) - remainder u k| * (1 - u k)
            ≤ ((k : ℝ) / (n : ℝ)) * 1 :=
              mul_le_mul ih (by linarith [(hu k).1]) (sub_nonneg.mpr (hu k).2.le) (by positivity)
          _ = (k : ℝ) / (n : ℝ) := mul_one _
      have htri : (stickRem u n 0 (k + 1) : ℝ) / (n : ℝ) - remainder u (k + 1) =
          ((stickRem u n 0 (k + 1) : ℝ) / (n : ℝ) - ((r : ℝ) / (n : ℝ)) * (1 - u k)) +
          (((r : ℝ) / (n : ℝ) - remainder u k) * (1 - u k)) := by
        rw [hrem_succ]; ring
      rw [htri]
      calc |_ + _| ≤ 1 / (n : ℝ) + (k : ℝ) / (n : ℝ) := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring

lemma stickSeq_coord_approx {u : Y} (hu : ∀ i, 0 < u i ∧ u i < 1) {n : ℕ} (hn : 1 ≤ n) (K k : ℕ) :
    |(stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * remainder u k| ≤
      remainder u K + ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrem_nn : ∀ j, 0 ≤ remainder u j := fun j =>
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hu i).2.le
  have hrem_anti : Antitone (remainder u) :=
    antitone_nat_of_succ_le fun j => by
      rw [remainder, Finset.prod_range_succ]
      exact mul_le_of_le_one_right (hrem_nn j) (by linarith [(hu j).1])
  by_cases hk : k < K
  · have hrem_k := stickRem_approx hu hn k
    have hseq := stickSeq_eq_step_of_rem u n 0 k
    rw [zero_add] at hseq
    generalize hreq : stickRem u n 0 k = r at hseq hrem_k
    have hbound_k : |(stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * remainder u k| ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      by_cases hr : r = 0
      · rw [hseq, ite_eq_left hr, Nat.cast_zero, zero_div, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (hu k).1.le (hrem_nn k))]
        rw [hr, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (hrem_nn k)] at hrem_k
        calc u k * remainder u k
            ≤ 1 * remainder u k := mul_le_mul_of_nonneg_right (hu k).2.le (hrem_nn k)
          _ = remainder u k := one_mul _
          _ ≤ (k : ℝ) / (n : ℝ) := hrem_k
          _ ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
        have hlt_r : u k * (r : ℝ) < (r : ℝ) := by
          have hrpos : (0 : ℝ) < r := by positivity
          nlinarith [(hu k).2]
        have hfl_lt : Nat.floor (u k * (r : ℝ)) < r :=
          (Nat.floor_lt (by have := (hu k).1; positivity)).mpr hlt_r
        have hl_eq : stickSeq u n 0 k = Nat.floor (u k * (r : ℝ)) + 1 := by
          rw [hseq, ite_eq_right hr]; exact min_eq_left (by omega)
        have hfl_bounds : u k * (r : ℝ) < (stickSeq u n 0 k : ℝ) ∧
            (stickSeq u n 0 k : ℝ) ≤ u k * (r : ℝ) + 1 := by
          rw [hl_eq, Nat.cast_add, Nat.cast_one]
          have hfl_le : (Nat.floor (u k * (r : ℝ)) : ℝ) ≤ u k * (r : ℝ) :=
            Nat.floor_le (by have := (hu k).1; positivity)
          exact ⟨Nat.lt_floor_add_one _, by linarith⟩
        have h1 : |(stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * ((r : ℝ) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
          have hrew : (stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * ((r : ℝ) / (n : ℝ)) =
              ((stickSeq u n 0 k : ℝ) - u k * (r : ℝ)) / (n : ℝ) := by ring
          rw [hrew, abs_div, abs_of_pos hn_pos]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          rw [abs_le]; constructor <;> linarith [hfl_bounds.1, hfl_bounds.2]
        have h2 : |u k * ((r : ℝ) / (n : ℝ) - remainder u k)| ≤ (k : ℝ) / (n : ℝ) := by
          rw [abs_mul, abs_of_pos (hu k).1]
          calc u k * |(r : ℝ) / (n : ℝ) - remainder u k|
              ≤ 1 * ((k : ℝ) / (n : ℝ)) :=
                mul_le_mul (hu k).2.le hrem_k (abs_nonneg _) zero_le_one
            _ = (k : ℝ) / (n : ℝ) := one_mul _
        have htri : (stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * remainder u k =
            ((stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * ((r : ℝ) / (n : ℝ))) +
            u k * ((r : ℝ) / (n : ℝ) - remainder u k) := by ring
        rw [htri]
        calc |_ + _| ≤ 1 / (n : ℝ) + (k : ℝ) / (n : ℝ) := (abs_add_le _ _).trans (add_le_add h1 h2)
          _ = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
    calc |(stickSeq u n 0 k : ℝ) / (n : ℝ) - u k * remainder u k|
        ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := hbound_k
      _ ≤ ((K + 1 : ℕ) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ K + 1 by omega)) hn_pos.le
      _ ≤ remainder u K + ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by linarith [hrem_nn K]
  · have hge : K ≤ k := Nat.le_of_not_lt hk
    have hremK := stickRem_approx hu hn K
    have hseq_le : (stickSeq u n 0 k : ℝ) / (n : ℝ) ≤ remainder u K + ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have h1 : stickSeq u n 0 k ≤ stickRem u n 0 K :=
        (stickSeq_le_stickRem u n 0 k).trans (stickRem_antitone u n 0 hge)
      have h2 : (stickRem u n 0 K : ℝ) / (n : ℝ) ≤ remainder u K + (K : ℝ) / (n : ℝ) := by
        linarith [(abs_sub_le_iff.mp hremK).1]
      calc (stickSeq u n 0 k : ℝ) / (n : ℝ)
          ≤ (stickRem u n 0 K : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) hn_pos.le
        _ ≤ remainder u K + (K : ℝ) / (n : ℝ) := h2
        _ ≤ remainder u K + ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by
            gcongr; exact_mod_cast (Nat.le_succ K)
    have hpd_le : u k * remainder u k ≤ remainder u K + ((K + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have h1 : u k * remainder u k ≤ remainder u K :=
        (mul_le_of_le_one_left (hrem_nn k) (hu k).2.le).trans (hrem_anti hge)
      linarith [show (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (n : ℝ) by positivity]
    have hseq_nn : 0 ≤ (stickSeq u n 0 k : ℝ) / (n : ℝ) := by positivity
    have hpd_nn : 0 ≤ u k * remainder u k := mul_nonneg (hu k).1.le (hrem_nn k)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Convergence of uniform permutation expectations to `PD(1)` expectation for all `Test f`! -/
theorem unif_perm_tendsto_pd (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (f : Y → ℝ) (hf : Test f) :
    Tendsto (fun n => (1 / (n.factorial : ℝ)) * ∑ σ : G n, f (cycNorm n σ))
      atTop (𝓝 (∫ θ, f (P θ) ∂ν)) := by
  have hP_state : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hp
  have hlate : ∀ᵐ θ ∂ν, ∀ m : ℕ, ∃ i ≥ m, (1 : ℝ) / 2 < U θ i := late_cuts hu hlaw
  -- Rewrite LHS for n ≥ 1 as ∫ θ, f (rank (stickSeq (U θ) n 0 / n)) ∂ν
  let F : ℕ → Θ → ℝ := fun n θ =>
    if n = 0 then 0
    else f (rank (fun k => (stickSeq (U θ) n 0 k : ℝ) / (n : ℝ)))
  have hev_eq : ∀ᶠ n in atTop,
      (1 / (n.factorial : ℝ)) * ∑ σ : G n, f (cycNorm n σ) = ∫ θ, F n θ ∂ν := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp only [F, ite_eq_right hne]
    exact (integral_rank_stickSeq_eq_unif hUm hu hlaw hn f).symm
  rw [tendsto_congr' hev_eq]
  -- Dominated convergence!
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) ν := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp only [F, ↓reduceIte]; exact aestronglyMeasurable_const
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      let S : Finset (ℕ →₀ ℕ) := Finset.univ.image (cycFinsupp (n := n))
      let rep : (ℕ →₀ ℕ) → Y := fun μ =>
        if h : ∃ σ : G n, cycFinsupp σ = μ then cycNorm n h.choose else 0
      let E (μ : ℕ →₀ ℕ) : Set Θ := {θ | stickFinsupp (U θ) n 0 = μ}
      have hE_meas : ∀ μ, MeasurableSet (E μ) := fun μ => (stickFinsupp_law_and_meas hUm hu hlaw n 0 μ).1
      have hE_disj : (S : Set (ℕ →₀ ℕ)).PairwiseDisjoint E := fun μ₁ _ μ₂ _ hne => by
        rw [Function.onFun, Set.disjoint_left]
        intro θ h1 h2; exact hne (h1.symm.trans h2)
      have hsum_val : ∀ μ ∈ S,
          (ν (E μ)).toReal = (1 / (n.factorial : ℝ)) * ∑ σ : G n, if cycFinsupp σ = μ then (1 : ℝ) else 0 := fun μ _ => by
        have hlaw0 := (stickFinsupp_law_and_meas hUm hu hlaw n 0 μ).2 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
        have htriv : {θ | (∀ i : Fin 0, U θ i.1 ∈ Set.Ico (Fin.elim0 i) (Fin.elim0 i)) ∧
            stickFinsupp (U θ) n 0 = μ} = E μ := by
          ext θ; simp only [E, Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]
        rw [htriv, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hlaw0
        rw [hlaw0, coeff_permLawPoly]
      have htot_prob : (ν (⋃ μ ∈ S, E μ)).toReal = 1 := by
        rw [measure_biUnion_finset hE_disj (fun μ _ => hE_meas μ),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        rw [Finset.sum_congr rfl fun μ hμ => hsum_val μ hμ]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h1 : ∀ σ : G n, ∑ μ ∈ S, (if cycFinsupp σ = μ then (1 : ℝ) else 0) = 1 := fun σ => by
          rw [Finset.sum_eq_single (cycFinsupp σ)]
          · rw [ite_eq_left rfl]
          · intro μ _ hne; rw [ite_eq_right hne.symm]
          · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ σ)) h
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel (by positivity)
      have hcompl_zero : ν (⋃ μ ∈ S, E μ)ᶜ = 0 := by
        have hunion_meas : MeasurableSet (⋃ μ ∈ S, E μ) :=
          Finset.measurableSet_biUnion S fun μ _ => hE_meas μ
        have h1 : (ν (⋃ μ ∈ S, E μ)).toReal + (ν (⋃ μ ∈ S, E μ)ᶜ).toReal = 1 := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            measure_add_measure_compl hunion_meas, measure_univ, ENNReal.toReal_one]
        have h0 : (ν (⋃ μ ∈ S, E μ)ᶜ).toReal = 0 := by linarith
        exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
      have hae : F n =ᵐ[ν] fun θ => ∑ μ ∈ S, (E μ).indicator (fun _ => f (rep μ)) θ := by
        filter_upwards [compl_mem_ae_iff.mpr hcompl_zero] with θ hθ
        simp only [F, ite_eq_right hn0]
        simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hθ
        obtain ⟨μ₀, hμ₀S, hθE⟩ := hθ
        rw [Finset.sum_eq_single μ₀]
        · rw [Set.indicator_of_mem hθE]
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hμ₀S
          have hrep : rep μ₀ = cycNorm n σ := by
            dsimp [rep]
            have hex : ∃ τ : G n, cycFinsupp τ = μ₀ := ⟨σ, hσ⟩
            rw [dite_eq_left hex]
            exact cycNorm_eq_of_cycFinsupp_eq hn1 (hex.choose_spec.trans hσ.symm)
          rw [hrep, cycNorm_eq_rank_stickSeq hn1 σ (U θ) (hσ.trans hθE.symm)]
        · intro μ _ hne
          rw [Set.indicator_of_notMem]
          intro hmem; exact hne (hmem.symm.trans hθE)
        · intro h; exact absurd hμ₀S h
      refine AEStronglyMeasurable.congr ?_ hae.symm
      exact Finset.aestronglyMeasurable_fun_sum S fun μ _ =>
        aestronglyMeasurable_const.indicator (hE_meas μ)
  have hF_bd : ∀ n, ∀ᵐ θ ∂ν, ‖F n θ‖ ≤ (1 : ℝ) := fun n => ae_of_all ν fun θ => by
    by_cases hn0 : n = 0
    · simp [F, hn0]
    · simp only [F, ite_eq_right hn0, Real.norm_eq_abs]; exact hf.2 _
  have hF_lim : ∀ᵐ θ ∂ν, Tendsto (fun n => F n θ) atTop (𝓝 (f (P θ))) := by
    filter_upwards [hP_state, hlate] with θ hst hlt
    obtain ⟨hPanti, e, he⟩ := hp θ
    have hP_rank : rank (fun k => U θ k * remainder (U θ) k) = P θ := by
      have hcomp : P θ = (fun k => U θ k * remainder (U θ) k) ∘ e := funext he
      rw [← rank_perm (fun k => U θ k * remainder (U θ) k) e, ← hcomp]
      exact rank_fixed hst.1 hst.2.1 (unit (state_mem hst))
    have hrem_tendsto : Tendsto (remainder (U θ)) atTop (𝓝 0) := by
      have hsum := stick_sum (hu θ) hlt
      have htel : ∀ K, ∑ i ∈ Finset.range K, U θ i * remainder (U θ) i = 1 - remainder (U θ) K := by
        intro K
        induction K with
        | zero => simp [remainder]
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [remainder, Finset.prod_range_succ]; ring
      have ht := hsum.tendsto_sum_nat
      simp_rw [htel] at ht
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
      simpa using hsub
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hmod⟩ := modulus hf.1 (half_pos hε)
    obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hrem_tendsto (δ / 2) (half_pos hδ)).exists
    have hremK : remainder (U θ) K < δ / 2 := by
      have hnn : 0 ≤ remainder (U θ) K := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hK
      exact hK
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * ((K + 1 : ℕ) : ℝ) / δ)
    filter_upwards [eventually_ge_atTop (max 1 N0)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
    have hne : n ≠ 0 := by omega
    simp only [F, ite_eq_right hne, Real.dist_eq]
    have hK_div : ((K + 1 : ℕ) : ℝ) / (n : ℝ) ≤ δ / 2 := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hgt : 2 * ((K + 1 : ℕ) : ℝ) / δ < (n : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hnN0)
      rw [div_lt_iff₀ hδ] at hgt
      rw [div_le_iff₀ hn_pos]
      linarith
    have hclose : ∀ i : ℕ, |rank (fun k => (stickSeq (U θ) n 0 k : ℝ) / (n : ℝ)) i - P θ i| ≤ δ := by
      intro i
      rw [← hP_rank]
      have h1 : ∀ k, (stickSeq (U θ) n 0 k : ℝ) / (n : ℝ) ≤ 1 := fun k => by
        have hle : stickSeq (U θ) n 0 k ≤ n :=
          (stickSeq_le_stickRem (U θ) n 0 k).trans (stickRem_antitone (U θ) n 0 (Nat.zero_le k))
        exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hle)
      have h2 : ∀ k, U θ k * remainder (U θ) k ≤ 1 := fun k => by
        have hrem1 : remainder (U θ) k ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hu θ j).2.le) (fun j _ => by linarith [(hu θ j).1])
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hu θ j).2.le) (hu θ k).2.le).trans hrem1
      refine rank_close hδ.le h1 h2 (fun k => ?_) i
      exact (stickSeq_coord_approx (hu θ) hn1 K k).trans (by linarith)
    exact lt_of_le_of_lt (hmod (P θ) (state_mem hst) _ hclose) (half_lt_self hε)
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hF_meas (integrable_const 1) hF_bd hF_lim

end StickCoupling

end TothP3
end
