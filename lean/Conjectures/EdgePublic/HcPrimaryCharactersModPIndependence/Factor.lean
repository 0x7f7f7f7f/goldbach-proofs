import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Pim

theorem factor : (∀ (F:Type) [Field F] (R:Type) [CommRing R] [Algebra F R]
 (S T D G:Type) [Group S] [CommGroup T] [CommGroup D] [Group G]
 (i:D →* S) (j:D →* T) (q:S×T →* G) (a:ℕ)
 (ρ:S →* (Matrix (Fin a) (Fin a) R)ˣ) (χ:T →* Rˣ),
 Function.Injective i → Function.Injective j →
 (∀ d, i d∈Subgroup.center S) → Function.Surjective q →
 (∀ x:S×T,q x=1 ↔ ∃ d:D,x=(i d,(j d)⁻¹)) →
 (∀ d,(ρ (i d):Matrix (Fin a) (Fin a) R)=(χ (j d):R) • 1) →
 ∃! f:G →* (Matrix (Fin a) (Fin a) R)ˣ,
 ∀ s t,(f (q (s,t)):Matrix (Fin a) (Fin a) R)=(χ t:R) • (ρ s:Matrix (Fin a) (Fin a) R)) := by
  intro F _ R _ _ S T D G _ _ _ _ i j q a ρ χ _ _ _ hq hk hρ
  let p : S × T →* Matrix (Fin a) (Fin a) R :=
    { toFun := fun x => (χ x.2 : R) • (ρ x.1 : Matrix (Fin a) (Fin a) R)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul,
          Matrix.smul_mul, Matrix.mul_smul, mul_smul]
        exact smul_comm _ _ _ }
  have hp : q.ker ≤ p.toHomUnits.ker := by
    intro x hx
    obtain ⟨d, rfl⟩ := (hk x).mp hx
    apply Units.ext
    change (χ ((j d)⁻¹) : R) • (ρ (i d) : Matrix (Fin a) (Fin a) R) = 1
    rw [hρ, map_inv, ← mul_smul, Units.inv_mul, one_smul]
  let f := q.liftOfSurjective hq ⟨p.toHomUnits, hp⟩
  have hf (s : S) (t : T) :
      (f (q (s,t)) : Matrix (Fin a) (Fin a) R) = (χ t : R) • (ρ s : Matrix (Fin a) (Fin a) R) := by
    unfold f MonoidHom.liftOfSurjective
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    rfl
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply MonoidHom.ext
  intro y
  obtain ⟨⟨s,t⟩, rfl⟩ := hq y
  exact Units.ext ((hg s t).trans (hf s t).symm)

end Pim
