import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.DanusTrivialSummandRank : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k G V),
      let U := Submodule.span k {x | ∃ g v, x = ρ g v - v}
      let W := ρ.invariants
      let t := U.mkQ.comp W.subtype
      ∀ n : ℕ, (n ≤ Module.finrank k (LinearMap.range t) ↔
        ∃ (a : (Fin n → k) →ₗ[k] V) (b : V →ₗ[k] (Fin n → k)),
          (∀ x, b (a x) = x) ∧ (∀ g x, ρ g (a x) = a x) ∧
          ∀ g x, b (ρ g x) = b x)) := by
  intro k G V _ _ _ _ _ ρ U W t n
  conv_lhs => rw [← Module.finrank_fin_fun k (n := n), finrank_le_iff_exists_linearMap]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨s,hs⟩ := t.rangeRestrict.exists_rightInverse_of_surjective t.range_rangeRestrict
    let j := t.range.subtype.comp i
    have hj : Function.Injective j := fun _ _ eq => hi (Subtype.ext eq)
    obtain ⟨b,hb⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
    refine ⟨W.subtype.comp (s.comp i), b.comp U.mkQ, ?_, ?_, ?_⟩
    · intro x
      have he : t (s (i x)) = j x :=
        congrArg Subtype.val (LinearMap.congr_fun hs (i x))
      change b (t (s (i x))) = x
      rw [he]
      exact LinearMap.congr_fun hb x
    · intro g x
      exact (ρ.mem_invariants _).mp (s (i x)).property g
    · intro g x
      apply congrArg b
      exact (Submodule.Quotient.eq U).mpr (Submodule.subset_span ⟨g,x,rfl⟩)
  · rintro ⟨a,b,ba,ha,hb⟩
    have hU : U ≤ LinearMap.ker b := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,v,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,hb,sub_self]
    let a' := a.codRestrict W (fun x => (ρ.mem_invariants _).mpr (fun g => ha g x))
    refine ⟨t.rangeRestrict.comp a', ?_⟩
    intro x y h
    have he : U.mkQ (a x) = U.mkQ (a y) := congrArg Subtype.val h
    have hz := LinearMap.mem_ker.mp (hU ((Submodule.Quotient.eq U).mp he))
    rwa [map_sub,ba,ba,sub_eq_zero] at hz
