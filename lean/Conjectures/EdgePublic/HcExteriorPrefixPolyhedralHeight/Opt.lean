import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

namespace PrefixH

variable {F : Type} [Field F] {N : ℕ} {j : Fin (N+1)}

private theorem opt_nonempty (j : Fin (N+1)) : (Finset.univ : Finset (Idx j)).Nonempty := by
  obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty (s := Finset.univ (α := Fin N))
    (n := j.val)).2 (by simpa using Nat.le_of_lt_succ j.isLt)
  exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _⟩

private theorem opt_sum (v : AddValuation F (WithTop ℝ)) (s : Finset (Idx j))
    (f : Idx j → F) (a b : WithTop ℝ) (h : ∀ I ∈ s, a ≤ v (f I) + b) :
    a ≤ v (∑ I ∈ s, f I) + b := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert I s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_left (v.map_add _ _) b)
    rw [← min_add_add_right]
    exact le_min (h I (by simp)) (ih fun J hJ => h J (by simp [hJ]))

private theorem opt_finite (v : AddValuation F (WithTop ℝ)) (b : Fin N → ℝ)
    (z : Idx j → F) (hz : z ≠ 0) : normE v b j z ≠ ⊤ := by
  obtain ⟨I, hI⟩ := Function.ne_iff.mp hz
  change z I ≠ 0 at hI
  have hval : v (z I) ≠ ⊤ := by
    intro h
    have hh := v.map_mul (z I) (z I)⁻¹
    rw [mul_inv_cancel₀ hI, v.map_one, h, top_add] at hh
    exact (WithTop.coe_lt_top (0 : ℝ)).ne hh
  apply WithTop.lt_top_iff_ne_top.mp
  unfold normE
  refine lt_of_le_of_lt (Finset.inf_le (Finset.mem_univ I)) ?_
  exact WithTop.lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hval, WithTop.coe_ne_top⟩)

private theorem opt_single (v : AddValuation F (WithTop ℝ)) (w : Fin N → ℝ)
    (I : Idx j) : normE v w j (Pi.single I 1) = ↑(∑ i ∈ I.val, w i) := by
  unfold normE
  apply le_antisymm
  · refine le_trans (Finset.inf_le (Finset.mem_univ I)) ?_
    simp [v.map_one]
  · refine Finset.le_inf fun J _ => ?_
    by_cases h : J = I
    · simp [h, v.map_one]
    · simp [h, v.map_zero]

private theorem opt_bound (v : AddValuation F (WithTop ℝ)) (b w : Fin N → ℝ)
    (M : Matrix (Idx j) (Idx j) F) (S : ℝ)
    (hw : ∀ I : Idx j, (↑(∑ i ∈ I.val, w i) : WithTop ℝ) ≤ normE v b j (M.col I) + ↑S)
    (y : Idx j → F) : normE v w j y ≤ normE v b j (M.mulVec y) + ↑S := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_mem_eq_inf _ (opt_nonempty j)
    (fun J => v (M.mulVec y J) + (↑(∑ i ∈ J.val, b i) : WithTop ℝ))
  change normE v b j (M.mulVec y) = _ at hJ
  rw [hJ, add_assoc]
  change normE v w j y ≤ v (∑ I, M J I * y I) + _
  apply opt_sum
  intro I _
  have hcol : normE v b j (M.col I) ≤ v (M J I) + ↑(∑ i ∈ J.val, b i) :=
    Finset.inf_le (Finset.mem_univ J)
  calc
    normE v w j y ≤ v (y I) + ↑(∑ i ∈ I.val, w i) := Finset.inf_le (Finset.mem_univ I)
    _ ≤ v (y I) + (normE v b j (M.col I) + ↑S) := add_le_add_right (hw I) _
    _ ≤ v (y I) + ((v (M J I) + ↑(∑ i ∈ J.val, b i)) + ↑S) :=
      by exact add_le_add_right (add_le_add_left hcol _) _
    _ = _ := by rw [v.map_mul]; ac_rfl

private theorem opt_max {d : ℕ} (v : AddValuation F (WithTop ℝ)) (U : (Mat F N)ˣ)
    (b : Fin N → ℝ) (q : Fin N → Space d →ₗ[ℝ] ℝ) (c : Fin N → ℝ)
    (j : Fin (N+1)) (x : Space d) :
    ∃ I : Idx j, (∑ i ∈ I.val, wt q c x i) = lam v U b j I + pref v U b q c j x ∧
      ∀ J : Idx j, (∑ i ∈ J.val, wt q c x i) ≤ lam v U b j J + pref v U b q c j x := by
  let f := fun I : Idx j => (∑ i ∈ I.val, wt q c x i) - lam v U b j I
  have h : pref v U b q c j x =
      (Finset.univ.sup fun I : Idx j => (f I : WithBot ℝ)).unbotD 0 := by
    unfold pref
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, wt, f]
  obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_sup _ (opt_nonempty j)
    (fun I => (f I : WithBot ℝ))
  rw [h, hI, WithBot.unbotD_coe]
  refine ⟨I, by unfold f; ring, fun J => ?_⟩
  have hj : (f J : WithBot ℝ) ≤ ↑(f I) := hI ▸
    (Finset.le_sup (f := fun K => (f K : WithBot ℝ)) (Finset.mem_univ J))
  rw [add_comm (lam v U b j J)]
  exact sub_le_iff_le_add.mp (WithBot.coe_le_coe.mp hj)

theorem opt : ∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℝ)) (N d : ℕ)
 (U : (Mat F N)ˣ) (b : Fin N → ℝ)
 (q : Fin N → Space d →ₗ[ℝ] ℝ) (c : Fin N → ℝ),
 (∀ j : Fin (N+1), ∀ A B : Mat F N, wedge (A*B) j = wedge A j * wedge B j) →
 (∀ j : Fin (N+1), wedge (1 : Mat F N) j = 1) →
 let X := Space d
 let base := normE v b
 let moved := fun (x:X) (j:Fin (N+1)) (z:Idx j → F) =>
    normE v (wt q c x) j ((wedge (↑U⁻¹ : Mat F N) j).mulVec z)
 let S := pref v U b q c
 (∀ (j : Fin (N+1)) (x : X),
   (∀ z, moved x j z≤base j z+(S j x:WithTop ℝ)) ∧
   (∃ z, z≠0 ∧ moved x j z=base j z+(S j x:WithTop ℝ)) ∧
   ∀ t : ℝ, (∀ z, moved x j z≤base j z+(t:WithTop ℝ)) → S j x≤t) := by
  intro F _ v N d U b q c hm ho X base moved S j x
  let M := wedge (U : Mat F N) j
  let W := wedge (↑U⁻¹ : Mat F N) j
  have hMW : M * W = 1 := by
    unfold M W
    rw [← hm, Units.mul_inv, ho]
  have hWM : W * M = 1 := by
    unfold M W
    rw [← hm, Units.inv_mul, ho]
  have hinv (I : Idx j) : W.mulVec (M.col I) = Pi.single I 1 := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hWM, Matrix.one_mulVec]
  have hn (I : Idx j) : M.col I ≠ 0 := by
    intro hz
    have hh := hinv I
    rw [hz, Matrix.mulVec_zero] at hh
    simpa using congrFun hh I
  have hbase (I : Idx j) : base j (M.col I) = ↑(lam v U b j I) := by
    change normE v b j (M.col I) = ↑((normE v b j (M.col I)).untopD 0)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (opt_finite v b _ (hn I))
    rw [← hr, WithTop.untopD_coe]
  obtain ⟨I, hI, hall⟩ := opt_max v U b q c j x
  have heq : moved x j (M.col I) = base j (M.col I) + (S j x : WithTop ℝ) := by
    change normE v (wt q c x) j (W.mulVec (M.col I)) = _
    rw [hinv, opt_single, hI, WithTop.coe_add, hbase]
  refine ⟨?_, ⟨M.col I, hn I, heq⟩, ?_⟩
  · intro z
    have hb (J : Idx j) : (↑(∑ i ∈ J.val, wt q c x i) : WithTop ℝ) ≤
        base j (M.col J) + ↑(S j x) := by
      rw [hbase, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (hall J)
    have he := opt_bound v b (wt q c x) M (S j x) hb (W.mulVec z)
    rw [Matrix.mulVec_mulVec, hMW, Matrix.one_mulVec] at he
    exact he
  · intro t ht
    have h := ht (M.col I)
    rw [heq] at h
    exact WithTop.coe_le_coe.mp ((WithTop.add_le_add_iff_left (opt_finite v b _ (hn I))).mp h)

end PrefixH
