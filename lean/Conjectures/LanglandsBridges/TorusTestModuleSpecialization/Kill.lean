import Mathlib

namespace TMSp

private theorem fiber {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (φ : R →+* ℂ) (hs : Function.Surjective φ)
    (hz : ∀ f : V → ℂ, (∀ x y, f (x + y) = f x + f y) →
      (∀ (r : R) x, f (r • x) = φ r * f x) → ∀ x, f x = 0) :
    (⊤ : Submodule R V) ≤ RingHom.ker φ • (⊤ : Submodule R V) := by
  let J := RingHom.ker φ
  let L := J • (⊤ : Submodule R V)
  have : J.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hs
  let : Field (R ⧸ J) := Ideal.Quotient.field J
  let e : R ⧸ J ≃+* ℂ := RingHom.quotientKerEquivOfSurjective hs
  intro v _
  apply (Submodule.Quotient.mk_eq_zero L).mp
  by_contra hv
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero (R ⧸ J) hv
  have he := hz (fun x => e (g (L.mkQ x))) (by
    intro x y
    rw [map_add, map_add, map_add]) (by
    intro r x
    rw [map_smul]
    change e (g (Ideal.Quotient.mk J r • L.mkQ x)) = _
    rw [map_smul, smul_eq_mul, map_mul]
    rfl) v
  exact hg (e.injective (he.trans (map_zero e).symm))

theorem kill {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    {I : Type} (m : I → M) (b : I → R) [Module.Finite R M]
    (φ : R →+* ℂ) (hs : Function.Surjective φ) :
      let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
        fun {_} [_] φ u =>
          (∀ s t : M, u (s + t) = u s + u t) ∧
          (∀ (r : R) (t : M), u (r • t) = φ r * u t) ∧
          (∀ i : I, u (m i) = φ (b i))
      (∃! u : M → ℂ, solves φ u) →
      ∃ p : R, φ p ≠ 0 ∧ ∀ t : M, p • t ∈ Submodule.span R (Set.range m) := by
  classical
  intro solves hu
  obtain ⟨u, hu, huniq⟩ := hu
  let P := Submodule.span R (Set.range m)
  have htop : (⊤ : Submodule R (M ⧸ P)) ≤ RingHom.ker φ • (⊤ : Submodule R (M ⧸ P)) := by
    apply fiber φ hs
    intro f hf hsm x
    have hf0 : f 0 = 0 := by
      have h := hf 0 0
      rw [zero_add] at h
      exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [add_zero, ← h])
    have he : (fun t => u t + f (P.mkQ t)) = u := by
      apply huniq
      refine ⟨?_, ?_, ?_⟩
      · intro s t
        dsimp only
        rw [hu.1, map_add, hf, add_add_add_comm]
      · intro r t
        dsimp only
        rw [hu.2.1, map_smul, hsm, mul_add]
      · intro i
        have hi : P.mkQ (m i) = 0 :=
          (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (Set.mem_range_self i))
        dsimp only
        rw [hi, hf0, add_zero, hu.2.2]
    obtain ⟨t, rfl⟩ := P.mkQ_surjective x
    exact add_left_cancel ((congrFun he t).trans (add_zero (u t)).symm)
  obtain ⟨p, hp, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (RingHom.ker φ) _ Module.Finite.fg_top htop
  refine ⟨p, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
    exact hp.symm ▸ one_ne_zero
  · intro t
    apply (Submodule.Quotient.mk_eq_zero P).mp
    rw [← Submodule.mkQ_apply, map_smul]
    exact hkill _ trivial

end TMSp
