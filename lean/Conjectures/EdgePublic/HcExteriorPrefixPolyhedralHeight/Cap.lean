import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

namespace PrefixH

private theorem cap_affine {N d : ℕ} (q : Fin N → Space d →ₗ[ℝ] ℝ)
    (c : Fin N → ℝ) (I : Finset (Fin N)) (r : ℝ) (x y : Space d)
    (a b : ℝ) (h : a + b = 1) :
    (∑ i : Fin N, if i ∈ I then c i + q i (a • x + b • y) else 0) - r =
      a * ((∑ i : Fin N, if i ∈ I then c i + q i x else 0) - r) +
      b * ((∑ i : Fin N, if i ∈ I then c i + q i y else 0) - r) := by
  simp only [← Finset.sum_filter, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [show b = 1 - a by linarith]
  ring

private theorem cap_det {F : Type} [Field F] {N : ℕ} (A : Mat F N)
    (I : Idx (Fin.last N)) : wedge A (Fin.last N) I I = A.det := by
  have hu : I.val = Finset.univ := I.val.eq_univ_of_card (by simp [I.property])
  have he : (id : Fin N → Fin N) = ⇑(I.val.orderEmbOfFin I.property) :=
    Finset.orderEmbOfFin_unique I.property (fun i => by rw [hu]; exact Finset.mem_univ _) strictMono_id
  unfold wedge
  rw [Matrix.of_apply, ← he, Matrix.submatrix_id_id]

theorem cap : ∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℝ)) (N d : ℕ)
 (U : (Mat F N)ˣ) (b : Fin N → ℝ)
 (q : Fin N → Space d →ₗ[ℝ] ℝ) (c : Fin N → ℝ),
 (∀ x : Space d, ((∑ i : Fin N, (c i+q i x):ℝ):WithTop ℝ)=v (↑U:Mat F N).det+
      ((∑ i, b i:ℝ):WithTop ℝ)) →
 let X := Space d
 let S := pref v U b q c
 (∀ x : X, S (Fin.last N) x=0) ∧
 (∀ j : Fin (N+1), ConvexOn ℝ Set.univ (S j)) ∧
    (∀ j : Fin (N+1), ∃ (T : Finset (Idx j)) (ht : T.Nonempty), ∀ x,
      S j x=T.sup' ht (fun (I : Idx j) => (∑ i : Fin N, if i ∈ I.val then (c i+q i x) else 0)-lam v U b j I)) := by
  intro F _ v N d U b q c hd X S
  have hne (j : Fin (N+1)) : (Finset.univ : Finset (Idx j)).Nonempty := by
    obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty (s := Finset.univ (α := Fin N))
      (n := j.val)).2 (by simpa using Nat.le_of_lt_succ j.isLt)
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _⟩
  let L := fun (j : Fin (N+1)) (x : X) (I : Idx j) =>
    (∑ i : Fin N, if i ∈ I.val then c i + q i x else 0) - lam v U b j I
  have he (j : Fin (N+1)) (x : X) : S j x = Finset.univ.sup' (hne j) (L j x) := by
    exact (congrArg (WithBot.unbotD 0) (Finset.coe_sup' (hne j) (L j x)).symm).trans
      (WithBot.unbotD_coe _ _)
  refine ⟨?_, ?_, fun j => ⟨Finset.univ, hne j, he j⟩⟩
  · intro x
    obtain ⟨I, _⟩ := hne (Fin.last N)
    have hu (J : Idx (Fin.last N)) : J.val = Finset.univ :=
      J.val.eq_univ_of_card (by simp [J.property])
    have hone : (Finset.univ : Finset (Idx (Fin.last N))) = {I} := by
      ext J
      simp [Subtype.ext (show J.val = I.val by rw [hu J, hu I])]
    change pref v U b q c (Fin.last N) x = 0
    unfold pref lam normE
    simp only [hone, Finset.sup_singleton, Finset.inf_singleton, cap_det, hu I]
    simp only [Finset.mem_univ, ite_true, ← hd x, WithTop.untopD_coe, sub_self,
      WithBot.unbotD_coe]
  · intro j
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b' ha hb hab
    rw [he, he, he, smul_eq_mul, smul_eq_mul]
    refine Finset.sup'_le _ _ fun I hi => ?_
    have haff : L j (a • x + b' • y) I = a * L j x I + b' * L j y I :=
      cap_affine q c I.val _ x y a b' hab
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (L j x) hi) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (L j y) hi) hb)

end PrefixH
