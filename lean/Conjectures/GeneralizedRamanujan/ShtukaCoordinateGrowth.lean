import Mathlib
import Conjectures.GeneralizedRamanujan.LocalShtukaTower


open ResearchSupport.Defs.Ramanujan.C3.Disc

set_option maxHeartbeats 400000 in

theorem Conjectures.GeneralizedRamanujan.ShtukaCoordinateGrowth : (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (R : Type) [CommRing R] [Algebra k R] (H : Type) [CommRing H] [HopfAlgebra (PowerSeries k) H] (I : Ideal R) (d l C : ℕ) (ρ : ResearchSupport.Defs.Ramanujan.C3.Disc.DiscRepresentation k H l), let M := ρ.act H (WithConv.toConv (AlgHom.id _ _)); Algebra.adjoin (PowerSeries k) {h : H | ∃ (b : Bool) (u v : Fin l), h = (if b then (M⁻¹).val u v else M.val u v)} = ⊤ → ∀ (a b : ∀ n : ℕ, Fin d → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n), ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H a → ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H b → (∀ n i, ResearchSupport.Defs.Ramanujan.C3.Disc.MovingBound I n C (ResearchSupport.Defs.Ramanujan.C3.Disc.inMatrix ρ a n i)) → (∀ n i, ResearchSupport.Defs.Ramanujan.C3.Disc.MovingBound I n C (ResearchSupport.Defs.Ramanujan.C3.Disc.inMatrix ρ b n i)) → ∀ y : Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H 0, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H 0) (a 0) (b 0) y → ∃! x : ∀ n, Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n, ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H x ∧ x 0 = y ∧ (∀ n, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H n) (a n) (b n) (x n)) ∧ ∀ h : H, ∀ i, ∃ D : ℕ, ∀ n, ResearchSupport.Defs.Ramanujan.C3.Disc.Pole (D*(n+1)) ((x n i).ofConv h)) := by
  classical
  intro k _ _ R _ _ H _ _ I d l C ρ M hM a b ca cb ha hb y hy
  obtain ⟨x,⟨hc,he,hx⟩,hu⟩ := lift_chain_tower ca cb hy
  obtain ⟨D,_,hp⟩ := matrix_growth ρ ha hb hc hx
  refine ⟨x,⟨hc,he,hx,?_⟩,?_⟩
  · intro h i
    have hh : h ∈ Algebra.adjoin (PowerSeries k)
        {z : H | ∃ (e : Bool) (u v : Fin l), z = (if e then (M⁻¹).val u v else M.val u v)} := by
      rw [hM]; trivial
    induction hh using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨e,u,v,rfl⟩ := hz
      refine ⟨D,fun n => ?_⟩
      have hnat : inMatrix ρ x n i =
          Matrix.GeneralLinearGroup.map (x n i).ofConv.toRingHom M :=
        ρ.natural (x n i).ofConv (WithConv.toConv (AlgHom.id _ _))
      have hh := hp n i
      rw [hnat] at hh
      cases e with
      | false => exact hh.1 u v
      | true =>
        have hi := hh.2
        rw [← map_inv] at hi
        exact hi u v
    | algebraMap r =>
      refine ⟨0,fun n => ?_⟩
      rw [zero_mul, AlgHom.commutes]
      refine ⟨algebraMap (PowerSeries k) (PowerSeries (Thick I n)) r,?_⟩
      rw [pow_zero, map_one, one_mul]
      exact ((inclusion k (Thick I n)).commutes r).symm
    | add p q _ _ hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      refine ⟨u+v,fun n => ?_⟩
      rw [map_add,add_mul]
      exact ((hu n).mono (Nat.le_add_right _ _)).add ((hv n).mono (Nat.le_add_left _ _))
    | mul p q _ _ hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      refine ⟨u+v,fun n => ?_⟩
      rw [map_mul,add_mul]
      exact (hu n).mul (hv n)
  · rintro z ⟨hz,h0,hq,_⟩
    exact hu z ⟨hz,h0,hq⟩
