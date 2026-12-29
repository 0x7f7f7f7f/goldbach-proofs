import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrthogonal

/-! Triangular matrices relative to two ordered coordinate frames. -/

namespace LiuSplit

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n : ℕ}
  {g : H →* Mat k n} {w z v : Equiv.Perm (Idx n)} {A C : Mat k n}

def Tri (w z : Equiv.Perm (Idx n)) (A : Mat k n) : Prop :=
  ∀ i j, pos (z j) < pos (w i) → A i j = 0

lemma Tri.mul (ha : Tri w z A) (hc : Tri z v C) : Tri w v (A * C) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge (pos (z l)) (pos (w i)) with hl | hl
  · rw [ha _ _ hl, zero_mul]
  · rw [hc _ _ (h.trans_le hl), mul_zero]

lemma Tri.mul_entry (ha : Tri w z A) (hc : Tri z v C) {i j : Idx n}
    (he : w i = v j) : (A*C) i j = A i (z.symm (w i)) * C (z.symm (w i)) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.symm (w i))]
  · intro l _ hl
    have hn : pos (z l) ≠ pos (w i) := fun h => hl (z.eq_symm_apply.mpr (pos_inj h))
    rcases hn.lt_or_gt with h | h
    · rw [ha _ _ h, zero_mul]
    · rw [he] at h
      rw [hc _ _ h, mul_zero]
  · simp

lemma Tri.borel {a : H} (ha : Tri 1 1 (g a)) : B g a := by
  intro i j hn
  have he : pos j ≤ i.val := le_of_not_gt fun h => hn (ha j _ h)
  rcases j with l | l
  · exact ⟨l, he, rfl⟩
  · change 2*n - 1 - l.val ≤ i.val at he
    omega

lemma TriFrame.tri (ha : TriFrame A w) : Tri 1 w A := ha

lemma TriFrame.inv (hg : model g) (hw : Signed w) {a : H} (ha : TriFrame (g a) w) :
    Tri w 1 (g a⁻¹) := by
  intro i j h
  change pos j < pos (w i) at h
  rw [hg.inv_entry]
  apply ha
  rw [hw]
  have h₁ := pos_opp j
  have h₂ := pos_opp (w i)
  omega

lemma TriFrame.related (hg : model g) (hw : Signed w) {a b : H}
    (ha : TriFrame (g a) w) (hb : TriFrame (g b) w) : B g (a*b⁻¹) := by
  apply Tri.borel
  rw [map_mul]
  exact ha.tri.mul (TriFrame.inv hg hw hb)

lemma UnitUpper.one (g : H →* Mat k n) (w : Equiv.Perm (Idx n)) :
    UnitUpper g w 1 := by
  rw [UnitUpper, map_one]
  refine ⟨fun i j h => Matrix.one_apply_ne (fun he => ?_), ?_⟩
  · subst j
    exact lt_irrefl _ h
  · simp

lemma UnitUpper.mul {a b : H} (ha : UnitUpper g w a) (hb : UnitUpper g w b) :
    UnitUpper g w (a*b) := by
  have h₁ : Tri w w (g a) := ha.1
  have h₂ : Tri w w (g b) := hb.1
  rw [UnitUpper, map_mul]
  refine ⟨h₁.mul h₂, fun i => ?_⟩
  rw [h₁.mul_entry h₂ (i := i) rfl, Equiv.symm_apply_apply, norm_mul, ha.2, hb.2, one_mul]

lemma TriFrame.conj (hg : model g) (hw : Signed w) {a b : H}
    (ha : TriFrame (g a) w) (hb : UnitUpper g w b) : Bunit g (a*b*a⁻¹) := by
  have h₁ := ha.tri
  have h₂ : Tri w w (g b) := hb.1
  have h₃ := TriFrame.inv hg hw ha
  refine ⟨Tri.borel ?_, fun i => ?_⟩
  · rw [map_mul, map_mul]
    exact (h₁.mul h₂).mul h₃
  have he : g a (e i) (w.symm (e i)) * g a⁻¹ (w.symm (e i)) (e i) = 1 := by
    have h := h₁.mul_entry h₃ (i := e i) rfl
    rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq] at h
    exact h.symm
  rw [map_mul, map_mul, (h₁.mul h₂).mul_entry h₃ (i := e i) rfl,
    h₁.mul_entry h₂ (i := e i) (w.apply_symm_apply _).symm]
  change ‖g a (e i) (w.symm (e i)) * g b (w.symm (e i)) (w.symm (e i)) *
    g a⁻¹ (w.symm (e i)) (e i)‖ = 1
  rw [mul_right_comm, he, one_mul, hb.2]

end LiuSplit
