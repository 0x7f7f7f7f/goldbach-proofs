import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

variable {F : Type} [NontriviallyNormedField F] {a : ℕ}

private abbrev Mat (a : ℕ) (F : Type) := Matrix (Fin a) (Fin a) F

private def sz (X : Mat a F) := ‖fun i j => X i j‖

private lemma sz_nn (X : Mat a F) : 0 ≤ sz X := norm_nonneg _

private lemma entry (X : Mat a F) (i j : Fin a) : ‖X i j‖ ≤ sz X :=
  (norm_le_pi_norm (fun j => X i j) j).trans (norm_le_pi_norm (fun i j => X i j) i)

private lemma sz_le {X : Mat a F} {R : ℝ} (h : 0 ≤ R)
    (e : ∀ i j, ‖X i j‖ ≤ R) : sz X ≤ R :=
  (pi_norm_le_iff_of_nonneg h).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h).mpr (e i)

variable [IsUltrametricDist F]

private lemma sum_le' (f : Fin a → F) {R : ℝ} (h : 0 ≤ R)
    (e : ∀ i, ‖f i‖ ≤ R) (s : Finset (Fin a)) : ‖∑ i ∈ s, f i‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e i) ih)

private lemma sz_mul (X Y : Mat a F) : sz (X*Y) ≤ sz X * sz Y := by
  have h := mul_nonneg (sz_nn X) (sz_nn Y)
  apply sz_le h
  intro i j
  rw [Matrix.mul_apply]
  apply sum_le' _ h
  intro k
  rw [norm_mul]
  exact mul_le_mul (entry X i k) (entry Y k j) (norm_nonneg _) (sz_nn _)

private lemma one_plus (X : Mat a F) : sz (1+X) ≤ max 1 (sz X) := by
  apply sz_le (le_trans zero_le_one (le_max_left _ _))
  intro i j
  rw [Matrix.add_apply]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le_max _ (entry X i j)
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma absorb {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ max y (x/2)) : x ≤ y := by
  rcases le_max_iff.mp h with h|h
  · exact h
  · linarith

private lemma solve (Z W D : Mat a F) (ord : Fin a → ℕ) (C t : ℝ)
    (hC : 1 ≤ C) (ht : 0 ≤ t) (hZ : sz Z ≤ C) (hW : sz W ≤ C)
    (hWZ : W * Z = 1)
    (hsmall : ∀ i k, ord i < ord k → ‖W i k‖ ≤ (2*C)⁻¹)
    (hD : ∀ i j, ord j ≤ ord i → D i j = 0)
    (hE : ∀ i j, ord i < ord j → ‖(Z*D) i j‖ ≤ t) : sz D ≤ C*t := by
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hct := mul_nonneg cp.le ht
  apply absorb hct
  have nn := le_trans hct (le_max_left (C*t) (sz D/2))
  apply sz_le nn
  intro i j
  by_cases hij : ord i < ord j
  · have id : W * (Z*D) = D := by rw [← mul_assoc, hWZ, one_mul]
    conv_lhs => rw [← id, Matrix.mul_apply]
    apply sum_le' _ nn
    intro k
    rw [norm_mul]
    by_cases hk : ord k < ord j
    · exact le_max_of_le_left (mul_le_mul ((entry W i k).trans hW) (hE k j hk)
        (norm_nonneg _) cp.le)
    · apply le_max_of_le_right
      have h1 := hsmall i k (hij.trans_le (le_of_not_gt hk))
      have h2 := (entry (Z*D) k j).trans ((sz_mul Z D).trans
        (mul_le_mul_of_nonneg_right hZ (sz_nn D)))
      calc
        _ ≤ (2*C)⁻¹ * (C * sz D) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = sz D / 2 := by field_simp
  · rw [hD i j (le_of_not_gt hij), norm_zero]
    exact nn

private lemma invert (U V : Mat a F) (h : V*U = 1) (hv : sz (V-1) ≤ 1/2) :
    sz U ≤ 1 ∧ sz V ≤ 1 ∧ sz (U-1) ≤ sz (V-1) := by
  have id : (V-1)*U = -(U-1) := by rw [sub_mul, h, one_mul, neg_sub]
  have e : sz (U-1) ≤ sz (V-1)*sz U := by
    have hh := sz_mul (V-1) U
    rw [id] at hh
    apply sz_le (mul_nonneg (sz_nn _) (sz_nn _))
    intro i j
    have h1 := (entry (-(U-1)) i j).trans hh
    rwa [Matrix.neg_apply, norm_neg] at h1
  have add (X : Mat a F) : sz X ≤ max 1 (sz (X-1)) := by
    have e : (1 : Mat a F) + (X-1) = X := by rw [add_comm, sub_add_cancel]
    have hl := one_plus (X-1)
    rw [e] at hl
    exact hl
  have hu : sz U ≤ 1 := by
    apply absorb zero_le_one
    refine (add U).trans (max_le_max le_rfl (e.trans ?_))
    nlinarith [sz_nn U]
  exact ⟨hu, (add V).trans (max_le le_rfl (by linarith)),
    e.trans (mul_le_of_le_one_right (sz_nn _) hu)⟩

omit [IsUltrametricDist F] in
private lemma compact_aux {G : Type} [TopologicalSpace G] {K O : Set G}
    (hK : IsCompact K) (hO : IsOpen O) (r : G → Mat a F) (ord : Fin a → ℕ)
    (hr : Continuous r) (h : ∀ z, (∀ i j, ord i < ord j → r z i j = 0) → z ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, (∀ i j, ord i < ord j → ‖r z i j‖ ≤ ε) → z ∈ O := by
  let d := fun z i j => if ord i < ord j then r z i j else 0
  have hd : Continuous d := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : ord i < ord j
    · simp only [d, ite_eq_left hij]
      fun_prop
    · simp only [d, ite_eq_right hij]
      exact continuous_const
  by_cases he : (K \ O).Nonempty
  · obtain ⟨w, hw, hm⟩ := (hK.diff hO).exists_isMinOn he hd.norm.continuousOn
    have hp : 0 < ‖d w‖ := by
      apply norm_pos_iff.mpr
      intro e
      apply hw.2
      apply h
      intro i j hij
      simpa [d, hij] using congrFun (congrFun e i) j
    refine ⟨‖d w‖/2, half_pos hp, ?_⟩
    intro z hz hs
    by_contra ho
    have h1 : ‖d w‖ ≤ ‖d z‖ := hm (show z ∈ K \ O from ⟨hz, ho⟩)
    have h2 : ‖d z‖ ≤ ‖d w‖/2 := by
      have nn := (half_pos hp).le
      refine (pi_norm_le_iff_of_nonneg nn).mpr fun i =>
        (pi_norm_le_iff_of_nonneg nn).mpr fun j => ?_
      by_cases hij : ord i < ord j
      · simpa [d, hij] using hs i j hij
      · simpa [d, hij] using nn
    linarith
  · exact ⟨1, one_pos, fun z hz _ => by_contra fun ho => he ⟨z, hz, ho⟩⟩

theorem big : ∀ (F G : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (a : ℕ) (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (ord : Fin a → ℕ) (P N : Subgroup G) (K : Set G),
    let Mat := Matrix (Fin a) (Fin a) F
    let r := fun g : G => (↑(ρ g):Mat)
    let mn := fun M : Mat => ‖fun i j => M i j‖
    Topology.IsClosedEmbedding (fun g : G => (r g,r g⁻¹)) →
    (∀ g, (g ∈ P ↔ (∀ i j, ord i < ord j → r g i j=0)) ∧
      (g ∈ N ↔ (∀ i j, ord j ≤ ord i → r g i j=if i=j then 1 else 0))) →
    IsOpen {g : G | ∃ p ∈ P, ∃ u ∈ N, g=p*u} →
    IsCompact K →
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
      ∀ z ∈ K, (∀ i j, ord i < ord j → ‖r z i j‖ ≤ ε) →
      ∃ p ∈ P, ∃ u ∈ N, z=p*u ∧
        mn (r u-1) ≤ C*(Finset.univ.sup' (by simp : (Finset.univ : Finset (Option (Fin a × Fin a))).Nonempty)
          (fun ij => match ij with
            | none => (0:ℝ)
            | some (i,j) => if ord i < ord j then ‖r z i j‖ else 0)) ∧
        mn (r p) ≤ C ∧ mn (r p⁻¹) ≤ C ∧ mn (r u) ≤ C ∧ mn (r u⁻¹) ≤ C := by
  intro F G _ _ _ _ _ _ a ρ ord P N K Mat r mn hρ hPN hop hK
  have hr : Continuous r := hρ.continuous.fst
  have hi : Continuous (fun g => r g⁻¹) := hρ.continuous.snd
  have hmul (x y : G) : r (x*y) = r x * r y := by
    unfold r
    rw [map_mul, Units.val_mul]
  have h1 : r 1 = 1 := by simp [r]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun g => fun i j => r g i j) hr.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (f := fun g => fun i j => r g⁻¹ i j) hi.continuousOn
  let C := max 1 (max B D)
  have hc : 1 ≤ C := le_max_left _ _
  have cp := zero_lt_one.trans_le hc
  have ep : 0 < (2*C)⁻¹ := by positivity
  let O := {g : G | ∃ p ∈ P, ∃ u ∈ N, g=p*u} ∩
    {g : G | ∀ i j, ord i < ord j → ‖r g⁻¹ i j‖ < (2*C)⁻¹}
  have ho : IsOpen O := by
    apply hop.inter
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt ((hi.matrix_elem i j).norm) continuous_const
  have hin (z : G) (hz : ∀ i j, ord i < ord j → r z i j = 0) : z ∈ O := by
    have hP := (hPN z).1.mpr hz
    refine ⟨⟨z, hP, 1, N.one_mem, (mul_one z).symm⟩, ?_⟩
    intro i j hij
    rw [(hPN _).1.mp (P.inv_mem hP) i j hij, norm_zero]
    exact ep
  obtain ⟨δ, hδ, hsmall⟩ := compact_aux hK ho r ord hr hin
  refine ⟨C, min δ (2*C)⁻¹, hc, lt_min hδ ep, ?_⟩
  intro z hz hs
  obtain ⟨⟨p, hp, u, hu, he⟩, hw⟩ := hsmall z hz
    (fun i j hij => (hs i j hij).trans (min_le_left _ _))
  have hz1 : sz (r z) ≤ C := (hB z hz).trans
    ((le_max_left B D).trans (le_max_right _ _))
  have hz2 : sz (r z⁻¹) ≤ C := (hD z hz).trans
    ((le_max_right B D).trans (le_max_right _ _))
  have e1 : r z * r u⁻¹ = r p := by rw [← hmul, he, mul_inv_cancel_right]
  have e2 : r u * r z⁻¹ = r p⁻¹ := by rw [← hmul, he, mul_inv_rev, mul_inv_cancel_left]
  have key (t : ℝ) (ht : 0 ≤ t) (hs' : ∀ i j, ord i < ord j → ‖r z i j‖ ≤ t) :
      sz (r u⁻¹-1) ≤ C*t := by
    apply solve (r z) (r z⁻¹) _ ord _ _ hc ht hz1 hz2
    · rw [← hmul, inv_mul_cancel, h1]
    · exact fun i j hij => (hw i j hij).le
    · intro i j hij
      rw [Matrix.sub_apply, (hPN _).2.mp (N.inv_mem hu) i j hij, Matrix.one_apply, sub_self]
    · intro i j hij
      rw [mul_sub, e1, mul_one, Matrix.sub_apply, (hPN _).1.mp hp i j hij,
        zero_sub, norm_neg]
      exact hs' i j hij
  have hV : sz (r u⁻¹-1) ≤ 1/2 := by
    refine (key _ ep.le (fun i j hij => (hs i j hij).trans (min_le_right _ _))).trans ?_
    exact le_of_eq (by field_simp)
  obtain ⟨hu1, hu2, hu3⟩ := invert (r u) (r u⁻¹) (by rw [← hmul, inv_mul_cancel, h1]) hV
  refine ⟨p, hp, u, hu, he, ?_, ?_, ?_, hu1.trans hc, hu2.trans hc⟩
  · apply hu3.trans
    let f : Option (Fin a × Fin a) → ℝ := fun ij => match ij with
      | none => (0:ℝ)
      | some (i,j) => if ord i < ord j then ‖r z i j‖ else 0
    apply key
    · exact Finset.le_sup' f (mem_univ (none : Option (Fin a × Fin a)))
    · intro i j hij
      have hle := Finset.le_sup' f (mem_univ (some (i,j)))
      simp only [f, ite_eq_left hij] at hle
      exact hle
  · rw [← e1]
    exact (sz_mul _ _).trans ((mul_le_of_le_one_right (sz_nn _) hu2).trans hz1)
  · rw [← e2]
    exact (sz_mul _ _).trans ((mul_le_of_le_one_left (sz_nn _) hu1).trans hz2)

end OpCell
