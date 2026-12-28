import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Scale

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilOrb

theorem descend : ∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g : Mˣ => Ad g J)
    let P := (powMonoidHom (α := Fˣ) a).range
    let Q := Fˣ ⧸ P
    (∀ g : Mˣ, (g : M) * J = J * (g : M) ↔
       (∃ c : Fin a → F, (∀ i, i.val = 0 → c i ≠ 0) ∧
        (g : M) = ∑ i, c i • J ^ i.val ∧
        ∀ i, i.val = 0 → (Matrix.GeneralLinearGroup.det g : F) = (c i) ^ a)) →
    (∀ X : O, ∃ U : Set O, IsOpen U ∧ X ∈ U ∧
      ∃ s : U → Mˣ, Continuous s ∧ ∀ Y : U, Ad (s Y) J = Y.val.val) →
    (∃ δ : O → Q, Continuous δ ∧
      (∀ g : Mˣ, δ ⟨Ad g J, ⟨g, rfl⟩⟩ =
        QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) ∧
      (∀ b : Fˣ, ∃ d : Mˣ,
        (∀ i j, (d : M) i j =
          if i = j then (b : F) ^ (2 * (a - 1 - i.val)) else 0) ∧
        Ad d J = (b : F) ^ 2 • J ∧
        Matrix.GeneralLinearGroup.det d = b ^ (a * (a - 1))) ∧
      ∀ (b : Fˣ) (X : O), ∃ h : (b : F) ^ 2 • X.val ∈ O,
        δ ⟨(b : F) ^ 2 • X.val, h⟩ = δ X) := by
  intro F _ _ _ p a _ _ ha _ M J Ad O P Q hc hs
  let dm : Mˣ →* Fˣ := Matrix.GeneralLinearGroup.det
  let qf : Fˣ →* Q := QuotientGroup.mk' P
  have same (g h : Mˣ) (he : Ad g J = Ad h J) : qf (dm g) = qf (dm h) := by
    have hcomm : ((↑(g⁻¹ * h) : M) * J) = J * ↑(g⁻¹ * h) := by
      have hw := congrArg (fun X : M => (↑(g⁻¹):M) * X * (h:M)) he
      change (↑(g⁻¹):M) * (↑g * J * ↑(g⁻¹)) * ↑h =
        (↑(g⁻¹):M) * (↑h * J * ↑(h⁻¹)) * ↑h at hw
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc J,
        mul_assoc (↑(g⁻¹) : M) _ (h:M), mul_assoc _ (↑(h⁻¹) : M), Units.inv_mul,
        mul_one, ← mul_assoc] at hw
      simpa only [Units.val_mul, mul_assoc] using hw.symm
    obtain ⟨c,hcz,_,hd⟩ := (hc _).mp hcomm
    let i : Fin a := ⟨0,by omega⟩
    have hu : dm (g⁻¹ * h) = (Units.mk0 (c i) (hcz i rfl)) ^ a :=
      Units.ext (hd i rfl)
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul, hu]
    exact ⟨_,rfl⟩
  choose lift hlift using (fun X : O => show ∃ g : Mˣ, Ad g J = X.val from X.property)
  let δ : O → Q := fun X => qf (dm (lift X))
  have hval (X : O) (g : Mˣ) (hg : Ad g J = X.val) : δ X = qf (dm g) :=
    same _ _ ((hlift X).trans hg.symm)
  refine ⟨δ,?_,fun g => hval _ g rfl,scale F a,?_⟩
  · rw [continuous_iff_continuousAt]
    intro X
    obtain ⟨U,ho,hx,s,hcs,hs⟩ := hs X
    apply ContinuousWithinAt.continuousAt _ (ho.mem_nhds hx)
    apply ContinuousOn.continuousWithinAt _ hx
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : U.domRestrict δ = fun Y : U => qf (dm (s Y)) := by
      funext Y
      exact hval Y.val _ (hs Y)
    rw [heq]
    exact QuotientGroup.continuous_mk.comp (Matrix.GeneralLinearGroup.continuous_det.comp hcs)
  · intro b X
    obtain ⟨d,_,hAd,hdet⟩ := scale F a b
    let g := lift X
    have hg : Ad g J = X.val := hlift X
    have hit : Ad (g * d) J = (b:F)^2 • X.val := by
      have hm : Ad (g * d) J = Ad g (Ad d J) := by
        simp [Ad, mul_assoc]
      have ha' : Ad d J = (b:F)^2 • J := hAd
      rw [hm,ha', ← hg]
      simp [Ad]
    refine ⟨⟨g*d,hit⟩,?_⟩
    have hp : qf (dm d) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨b ^ (a-1),?_⟩
      change (b ^ (a-1)) ^ a = Matrix.GeneralLinearGroup.det d
      rw [hdet, Nat.mul_comm, pow_mul]
    rw [hval _ _ hit,map_mul,map_mul,hp]
    exact mul_one (qf (dm g))
end NilOrb
