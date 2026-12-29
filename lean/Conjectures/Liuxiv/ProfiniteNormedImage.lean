import Mathlib

set_option maxHeartbeats 1700000 in
theorem Conjectures.Liuxiv.ProfiniteNormedImage : (∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℂ A] (ρ : G →* A),
  Continuous ρ → (Set.range ρ).Finite) := by
  classical
  intro G A _ _ _ _ _ _ _ _ ρ hρ
  let f : G → ℝ := fun x => ‖ρ x - 1‖
  have cf : Continuous f := (hρ.sub continuous_const).norm
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_lt cf (continuous_const (y := (1/2:ℝ)))) (by change f 1 < (1/2:ℝ);simp only [f,map_one,sub_self,norm_zero];norm_num)
  have cl : IsCompact (H : Set G) := H.isClosed.isCompact
  obtain ⟨z,hz,mx⟩ := cl.exists_isMaxOn (show (H : Set G).Nonempty from ⟨1,H.one_mem⟩) cf.continuousOn
  have h0 : f z < 1/2 := hH hz
  have en : f (z*z) ≤ f z := mx (H.mul_mem hz hz)
  have id : (2:ℂ) • (ρ z-1) = (ρ (z*z)-1) - (ρ z - 1)*(ρ z - 1) := by
    rw [two_smul,map_mul]; noncomm_ring
  have sn := norm_sub_le (ρ (z*z)-1) ((ρ z - 1)*(ρ z - 1))
  rw [← id,norm_smul,Complex.norm_ofNat] at sn
  have bound := norm_mul_le (ρ z - 1) (ρ z - 1)
  have h1 : f z ≤ 0 := by unfold f at *;nlinarith [norm_nonneg (ρ z - 1)]
  have le : H.toSubgroup ≤ ρ.ker := by
    intro x hx
    have hx' : f x ≤ f z := mx hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hx'.trans h1))
  let l := QuotientGroup.lift H.toSubgroup ρ le
  exact (Set.finite_range l).subset (by rintro y ⟨x,rfl⟩;exact ⟨x,rfl⟩)
