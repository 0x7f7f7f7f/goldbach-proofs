import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrbit

/-! Finite-orbit evaluation. A nonzero quotient of a space of functions
is detected by a sum of translates with conjugated evaluation coefficients. -/

namespace LiuSplit

noncomputable section

variable {H V : Type} [AddCommGroup V] [Module ℂ V]

def packet (O : Set (H → ℂ)) [Fintype ↥O] (h : H) : H → ℂ :=
  ∑ u : O, (starRingEnd ℂ) (u.val h) • u.val

/-- The Gram sum argument is valid for subquotients, including those that do
not come with any invariant inner product. -/
lemma packet_nonzero (O : Set (H → ℂ)) [Fintype ↥O] (p : (H → ℂ) →ₗ[ℂ] V)
    {u : H → ℂ} (hu : u ∈ O) (hp : p u ≠ 0) : ∃ h, p (packet O h) ≠ 0 := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero ℂ hp
  by_contra! hzero
  let c := fun y : O => L (p y.val)
  have he : (∑ y : O, (starRingEnd ℂ) (c y) • y.val) = 0 := by
    funext a
    have ht := congrArg (starRingEnd ℂ) (congrArg L (hzero a))
    simp only [packet, map_sum, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply,
      map_zero] at ht
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c]
    simpa only [mul_comm] using ht
  have hs := congrArg L (congrArg p he)
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hs
  have ht : (∑ y : O, Complex.normSq (c y)) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hs]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.mul_conj, mul_comm]
  have hpos : 0 < ∑ y : O, Complex.normSq (c y) :=
    Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _)
      ⟨⟨u, hu⟩, Finset.mem_univ _, Complex.normSq_pos.mpr hL⟩
  exact hpos.ne' ht

lemma packet_mem (O : Set (H → ℂ)) [Fintype ↥O] (W : Submodule ℂ (H → ℂ))
    (ho : ∀ v ∈ O, v ∈ W) (h : H) : packet O h ∈ W :=
  W.sum_mem fun y _ => W.smul_mem _ (ho _ y.property)

variable [Group H]

lemma rt_orbit (J : Subgroup H) (u : H → ℂ) {a : H} (ha : a ∈ J)
    {v : H → ℂ} (hv : v ∈ orbit J u) : rt a v ∈ orbit J u := by
  obtain ⟨b, rfl⟩ := hv
  exact ⟨⟨a*b.val, J.mul_mem ha b.property⟩, rt_mul _ _ _⟩

lemma packet_fixed (J : Subgroup H) (u : H → ℂ) [Fintype ↥(orbit J u)] (h : H)
    {a : H} (ha : a ∈ J) (he : ∀ v ∈ orbit J u, v (h*a) = v h) :
    rt a (packet (orbit J u) h) = packet (orbit J u) h := by
  let perm : Equiv.Perm ↥(orbit J u) := {
    toFun v := ⟨rt a v.val, rt_orbit J u ha v.property⟩
    invFun v := ⟨rt a⁻¹ v.val, rt_orbit J u (J.inv_mem ha) v.property⟩
    left_inv v := Subtype.ext (by simp [← rt_mul])
    right_inv v := Subtype.ext (by simp [← rt_mul]) }
  funext b
  simp only [rt, packet, Finset.sum_apply, Pi.smul_apply]
  refine Eq.trans ?_ (Equiv.sum_comp perm
    (fun y => (starRingEnd ℂ) (y.val h) • y.val b))
  refine Finset.sum_congr rfl fun y _ => ?_
  change (starRingEnd ℂ) (y.val h) • y.val (b * a) =
    (starRingEnd ℂ) (y.val (h * a)) • y.val (b * a)
  rw [he _ y.property]

end

end LiuSplit
