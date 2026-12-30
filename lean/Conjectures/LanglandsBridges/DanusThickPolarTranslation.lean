import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusThickPolarTranslation : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (q : V → k) (B : V →ₗ[k] Module.Dual k V)
      (W : Submodule k V) (l : Module.Dual k V),
      (∀ x y, q (x+y) = q x + q y + B x y) →
      IsCompl W (LinearMap.ker B) → (∀ x ∈ LinearMap.ker B, l x = 0) →
      ∃! w : W, ∀ x : V, q (w.val + x) + l x = q w.val + q x) := by
  classical
  intro k V _ _ _ _ _ q B W l hq hw hl
  have symmB (x y : V) : B x y = B y x := by
    have h := hq x y
    rw [add_comm x y,hq,add_comm (q y)] at h
    exact (add_left_cancel h).symm
  have hr : LinearMap.range B = (LinearMap.ker B).dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      change B x y = 0
      rw [symmB, LinearMap.mem_ker.mp hy]
      rfl
    · have h1 := B.finrank_range_add_finrank_ker
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B)
      omega
  have hex : -l ∈ LinearMap.range B := by
    rw [hr,Submodule.mem_dualAnnihilator]
    intro x hx
    change -(l x) = 0
    rw [hl x hx,neg_zero]
  obtain ⟨x,hx⟩ := hex
  obtain ⟨w,hw',y,hy,rfl⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ LinearMap.ker B by
    rw [hw.sup_eq_top];trivial)
  rw [map_add, LinearMap.mem_ker.mp hy,add_zero] at hx
  refine ⟨⟨w,hw'⟩, ?_, ?_⟩
  · intro z
    change q (w + z) + l z = _
    rw [hq, hx,LinearMap.neg_apply,add_assoc,neg_add_cancel,add_zero]
  · intro u hu
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hw.disjoint _ (W.sub_mem u.property hw')
    rw [LinearMap.mem_ker, map_sub, hx, sub_eq_zero]
    ext z
    have h := hu z
    rw [hq,add_assoc] at h
    exact eq_neg_of_add_eq_zero_left (add_left_cancel (h.trans (add_zero _).symm))
