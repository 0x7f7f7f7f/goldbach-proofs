import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.AffineCubicUnitAndSingleBoundary : (by
  classical
  exact
    ∀ (k X C : Type) [Field k] [CharZero k] [CategoryTheory.Category.{0} C]
      (n : C → X → ℤ → ℕ),
      let V := fun a : ℕ => Fin a → k
      ∀ test : ∀ P Q : C, Quiver.Hom P Q →
          ∀ x i, V (n P x i) →ₗ[k] V (n Q x i),
        (∀ P Q f, ((∀ x i, Function.Bijective (test P Q f x i)) →
          CategoryTheory.IsIso f)) →
        ∀ (T K : C) (unit : Quiver.Hom T K) (t : ℤ → ℕ)
          (Z : Type) (inc : X → Z) (pure : Z) (π : Z → ℕ × ℕ × ℕ)
          (a : Z → ℤ → ℕ),
          let H := fun i : ℤ => V (t i)
          let B := fun i : ℤ => V (3654*t i)
          let P := ℕ × ℕ × ℕ
          let valid := fun p : P =>
            p.1 + p.2.1 + p.2.2 = 3 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1
          let dom := fun p q : P => p.1 ≤ q.1 ∧ q.2.2 ≤ p.2.2
          ∀ (pr : ∀ i, P → Module.End k (B i))
            (u : ∀ i, H i →ₗ[k] B i) (q : ∀ i, B i →ₗ[k] H i)
            (ev : ∀ z i, B i →ₗ[k] V (a z i))
            (src : ∀ x i, V (n T x i) ≃ₗ[k] H i)
            (tgt : ∀ x i, V (n K x i) ≃ₗ[k] V (a (inc x) i)),
            (∀ z, valid (π z)) → π pure = (3,0,0) →
            (∀ x i, a (inc x) i = t i) →
            (∀ i v, ((∀ p, (valid p → pr i p v = 0)) → v = 0)) →
            (∀ z i v, (ev z i v = 0 → ∀ p, (valid p → dom p (π z) → pr i p v = 0))) →
            (∀ i v, q i (u i v) = v ∧ pr i (1,1,1) (u i v) = u i v) →
            (∀ x i v, tgt x i (test T K unit x i v) = ev (inc x) i (u i (src x i v))) →
            CategoryTheory.IsIso unit ∧ (∀ i, Function.Injective (ev pure i)) ∧
            ∀ (F : ℤ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
              [∀ i, FiniteDimensional k (F i)]
              (j : ∀ i, H (i-4) →ₗ[k] B i)
              (r : ∀ i, B i →ₗ[k] F i)
              (s : ∀ i, F i →ₗ[k] H (i+1-4))
              (p : ∀ i, F i →ₗ[k] V (a pure i)),
              (∀ i, (p i).comp (r i) = ev pure i ∧
                LinearMap.range (j i) = LinearMap.ker (r i) ∧
                LinearMap.range (r i) = LinearMap.ker (s i) ∧
                LinearMap.range (s i) = LinearMap.ker (j (i+1))) →
              ∀ i, Function.Injective (r i) ∧ Function.Surjective (s i) ∧
                Module.finrank k (F i) = 3654*t i + t (i-3)) := by
  classical
  intro k X C field ck cat n V test det T K unit t Z inc pure π a H B P valid dom pr u q ev src tgt hv hπ ha hp hev hu htest
  have ep (i) : Function.Injective (ev pure i) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    apply hp
    intro p h
    apply hev pure i x (LinearMap.mem_ker.mp hx) p h
    rw [hπ]
    dsimp only [valid,dom] at *
    omega
  refine ⟨det _ _ _ ?_,ep,?_⟩
  · intro x i
    have e : Module.finrank k (V (n T x i)) = Module.finrank k (V (n K x i)) := by
      rw [(src x i).finrank_eq,(tgt x i).finrank_eq, ha]
    have inj : Function.Injective (test T K unit x i) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro z hz
      change z = 0
      have evz := (htest x i z).symm
      rw [LinearMap.mem_ker.mp hz,map_zero] at evz
      have hi := hv (inc x)
      have h1 := hev (inc x) i _ evz (1,1,1) (by dsimp only [valid];omega)
        (by dsimp only [valid,dom] at *; omega)
      have h2 := (hu i (src x i z)).1
      rw [← (hu i (src x i z)).2,h1,map_zero] at h2
      exact (src x i).injective (h2.symm.trans (map_zero _).symm)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp inj⟩
  intro F af mf ff j r s p ex
  have ri (i) : Function.Injective (r i) := by
    intro x y h
    apply ep i
    rw [← (ex i).1]
    simp only [LinearMap.comp_apply,h]
  intro i
  have ss : Function.Surjective (s i) := by
    apply LinearMap.range_eq_top.mp
    rw [(ex i).2.2.2]
    apply eq_top_iff.mpr
    intro x _
    apply LinearMap.mem_ker.mpr
    change j (i+1) x ∈ (⊥ : Submodule k (B (i+1)))
    rw [← LinearMap.ker_eq_bot.mpr (ri (i+1)), ← (ex (i+1)).2.1]
    exact ⟨x,rfl⟩
  refine ⟨ri i,ss,?_⟩
  have h := (s i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ss,finrank_top,← (ex i).2.2.1,LinearMap.finrank_range_of_inj (ri i)] at h
  rw [← h,add_comm]
  simp [H,B,V,show i+1-4=i-3 by omega]
