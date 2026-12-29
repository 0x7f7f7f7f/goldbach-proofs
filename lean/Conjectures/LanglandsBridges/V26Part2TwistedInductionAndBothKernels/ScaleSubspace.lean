import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleMatrix

/-! The middle subspace, its polar complement, and the prescribed
subgroup are transported simultaneously by the same equivalence. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

lemma pick_mid {x : Inert.P k n} (hx : R.pick x) : mid x = x := by
  rw [IW.mid_eq]
  intro i hi'
  apply hx i
  · rintro rfl
    apply hi'
    change min (2*n-1) n = n
    have := R.hn
    omega
  · rintro rfl
    apply hi'
    change 2*n - min (2*n-1) n = n
    have := R.hn
    omega
  · rintro rfl
    exact hi' rfl

lemma L₁_mid : ∃ x, mid x = x ∧ R.L₁ x ≠ 0 := by
  obtain ⟨x, hx, hn⟩ := R.hL
  exact ⟨R.Φ x, R.pick_mid ((R.Φ_pick x).mpr hx), (R.L₁_Φ x).trans_ne hn⟩

lemma L₁_std (i : I n) : R.L₁ (std i) = R.coeff i * R.L (std i) := by
  have hs : R.Φ.symm (std i) = R.coeff i • std i := by
    funext j
    rw [R.Φ_symm, Pi.smul_apply, smul_eq_mul, std_ap]
    split
    · subst j; rfl
    · simp
  change R.L (R.Φ.symm (std i)) = _
  rw [hs, map_smul, smul_eq_mul]

lemma L₁_tail (i : Fin (n-1)) :
    R.L₁ (std (e (Inert.tail i))) = 0 ∧ R.L₁ (std (f (Inert.tail i))) = 0 := by
  have hne : Inert.tail i ≠ hi R.hn := by
    simp only [ne_eq, Fin.ext_iff, Inert.tail, hi]
    omega
  obtain ⟨he, hf⟩ := R.htail _ hne
  simp [R.L₁_std, he, hf]

lemma Φ_orth (x : Inert.P k n) :
    (∀ y ∈ Z R.L₁, pol (R.Φ x) y = 0) ↔
      (∀ y ∈ Input.cut R.L, Input.polar R.d x y = 0) := by
  constructor
  · intro h y hy
    rw [← R.Φ_pol, h (R.Φ y) ((R.Φ_Z y).mpr hy), mul_zero]
  · intro h y hy
    obtain ⟨w, rfl⟩ := R.Φ.surjective y
    apply mul_left_cancel₀ R.hd
    rw [R.Φ_pol, h w ((R.Φ_Z w).mp hy), mul_zero]

lemma L₁_nondeg : ∀ x ∈ Z R.L₁, (∀ y ∈ Z R.L₁, pol x y = 0) → x = 0 := by
  intro x hx h
  obtain ⟨v, rfl⟩ := R.Φ.surjective x
  exact R.Φ.map_eq_zero_iff.mpr (R.hZ v ((R.Φ_Z v).mp hx) ((R.Φ_orth v).mp h))

lemma g₁_spec : Hspec R.g₁ R.L₁ R.H := by
  intro a
  rw [R.hs, R.g₁_apply, ← R.C_rank (R.g a - 1), map_sub, map_one]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h x hx
      obtain ⟨v, rfl⟩ := R.Φ.surjective x
      rw [R.C_act, R.Φ_Z]
      exact h v ((R.Φ_Z v).mp hx)
    · intro h x hx
      have hr := h (R.Φ x) ((R.Φ_Z x).mpr hx)
      rwa [R.C_act, R.Φ_Z] at hr
  · constructor
    · intro h x hx
      obtain ⟨v, rfl⟩ := R.Φ.surjective x
      rw [R.C_act, h v ((R.Φ_orth v).mp hx)]
    · intro h x hx
      have hr := h (R.Φ x) ((R.Φ_orth x).mpr hx)
      rwa [R.C_act, R.Φ.injective.eq_iff] at hr

lemma Φ_isotropic (h : ∃ x, R.pick x ∧ R.L x = 0 ∧ x ≠ 0 ∧ R.Q x = 0) :
    ∃ x, R.pick x ∧ R.L₁ x = 0 ∧ x ≠ 0 ∧ Inert.Q x = 0 := by
  obtain ⟨x, hx, hl, hn, hq⟩ := h
  refine ⟨R.Φ x, (R.Φ_pick x).mpr hx, (R.L₁_Φ x).trans hl,
    mt R.Φ.map_eq_zero_iff.mp hn, ?_⟩
  apply mul_left_cancel₀ R.hd
  rw [R.Φ_quad, hq, mul_zero]

end TJ.Raw
