import Mathlib

namespace ExcursionCommuteAux

theorem pow_kill_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (X : Module.End R M) (v : M) {n a : ℕ} (h : n ≤ a) (hX : (X ^ n) v = 0) :
    (X ^ a) v = 0 := by
  rw [show a = (a - n) + n by omega, pow_add, Module.End.mul_apply, hX, map_zero]

theorem pow_add_kill {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (X Y : Module.End R M) (hXY : Commute X Y) (v : M) (n : ℕ)
    (hX : (X ^ n) v = 0) (hY : (Y ^ n) v = 0) : ((X + Y) ^ (2 * n)) v = 0 := by
  rw [hXY.add_pow', LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  dsimp only
  rw [LinearMap.smul_apply]
  rcases le_or_gt n a with h | h
  · rw [(hXY.pow_pow a b).eq, Module.End.mul_apply, pow_kill_of_le X v h hX, map_zero,
      smul_zero]
  · have hb : n ≤ b := by omega
    rw [Module.End.mul_apply, pow_kill_of_le Y v hb hY, map_zero, smul_zero]

theorem commute_sub_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A B : Module.End R M) (h : Commute A B) (c d : R) :
    Commute (A - c • 1) (B - d • 1) :=
  (h.sub_right ((Commute.one_right A).smul_right d)).sub_left
    ((Commute.one_left _).smul_left c)

end ExcursionCommuteAux

open ExcursionCommuteAux

theorem Conjectures.Liuxiv.ExcursionAlgebraCommute : (∀ (k G H V : Type) [Field k] [IsAlgClosed k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (S : ∀ n : ℕ, (Fin n → G →* H) → (Fin n → G) →
    ((Fin n → H) → k) →ₗ[k] Module.End k V),
  (∀ n m (u : Fin n → Fin m) (r : Fin m → G →* H) (g : Fin m → G)
    (f : (Fin n → H) → k),
    S n (r ∘ u) (g ∘ u) f = S m r g (fun x => f (x ∘ u))) →
  (∀ n m r g f s h p,
    S n r g f * S m s h p =
      S (n+m) (Fin.append r s) (Fin.append g h)
        (fun x => f (fun i => x (Fin.castAdd m i)) * p (fun j => x (Fin.natAdd n j)))) →
  let B := Algebra.adjoin k {a : Module.End k V | ∃ n r g f, S n r g f = a}
  let E := fun χ : B → k => ⨅ b : B, Module.End.maxGenEigenspace b.val (χ b)
  (∀ a b : B, a * b = b * a) ∧
    (⨆ χ, E χ) = ⊤ ∧ iSupIndep E ∧
    ∀ χ, E χ ≠ ⊥ → ∃ φ : B →ₐ[k] k, ∀ b, φ b = χ b) := by
  intro k G H V _ _ _ _ _ _ _ S hre hprod B E
  have gen_comm : ∀ n m r g f s h p, S n r g f * S m s h p = S m s h p * S n r g f := by
    intro n m r g f s h p
    rw [hprod, hprod]
    let u : Fin (n + m) → Fin (m + n) := Fin.append (Fin.natAdd m) (Fin.castAdd n)
    have hu1 : (Fin.append s r) ∘ u = Fin.append r s := by
      funext i
      induction i using Fin.addCases with
      | left j => simp [u]
      | right j => simp [u]
    have hu2 : (Fin.append h g) ∘ u = Fin.append g h := by
      funext i
      induction i using Fin.addCases with
      | left j => simp [u]
      | right j => simp [u]
    have key := hre (n + m) (m + n) u (Fin.append s r) (Fin.append h g)
      (fun x => (f fun i => x (Fin.castAdd m i)) * p fun j => x (Fin.natAdd n j))
    rw [hu1, hu2] at key
    rw [key]
    congr 1
    funext x
    simp only [Function.comp_apply, u, Fin.append_left, Fin.append_right]
    exact mul_comm _ _
  have hcomm : ∀ a b : B, a * b = b * a := by
    intro a b
    apply Subtype.ext
    have hgen : ∀ x ∈ {a : Module.End k V | ∃ n r g f, S n r g f = a},
        ∀ y ∈ {a : Module.End k V | ∃ n r g f, S n r g f = a}, Commute x y := by
      rintro x ⟨n, r, g, f, rfl⟩ y ⟨m, s, h, p, rfl⟩
      exact gen_comm n m r g f s h p
    have h1 : ∀ y ∈ {a : Module.End k V | ∃ n r g f, S n r g f = a},
        Commute (a : Module.End k V) y := fun y hy =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2
        (fun x hx => hgen y hy x hx)).symm
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 h1).eq
  have hcv : ∀ a b : B, Commute a.val b.val := fun a b => congrArg Subtype.val (hcomm a b)
  refine ⟨hcomm, ?_, ?_, ?_⟩
  · exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun b : B => b.val) (fun a b _ => hcv a b)
      (fun b => Module.End.iSup_maxGenEigenspace_eq_top _)
  · exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun b : B => b.val)
      (fun a b μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcv b a) μ)
  · intro χ hne
    obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvb : ∀ b : B, v ∈ Module.End.maxGenEigenspace b.val (χ b) :=
      fun b => (Submodule.mem_iInf _).mp hvE b
    have huniq : ∀ (f : Module.End k V) (μ ν : k), v ∈ f.maxGenEigenspace μ →
        v ∈ f.maxGenEigenspace ν → μ = ν := by
      intro f μ ν h1 h2
      by_contra hne'
      have hd := Module.End.disjoint_genEigenspace f hne' ⊤ ⊤
      exact hv0 ((Submodule.mem_bot k).mp (hd.le_bot (Submodule.mem_inf.mpr ⟨h1, h2⟩)))
    have hadd : ∀ b1 b2 : B, χ (b1 + b2) = χ b1 + χ b2 := by
      intro b1 b2
      apply huniq (b1 + b2).val _ _ (hvb (b1 + b2))
      obtain ⟨n1, h1⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hvb b1)
      obtain ⟨n2, h2⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hvb b2)
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2 * (n1 + n2), ?_⟩
      have key := pow_add_kill _ _ (commute_sub_smul _ _ (hcv b1 b2) (χ b1) (χ b2)) v (n1 + n2)
        (pow_kill_of_le _ v (by omega) h1) (pow_kill_of_le _ v (by omega) h2)
      have e : (b1 + b2).val - (χ b1 + χ b2) • (1 : Module.End k V) =
          (b1.val - χ b1 • 1) + (b2.val - χ b2 • 1) := by
        rw [Subalgebra.coe_add, add_smul]
        abel
      rw [e]
      exact key
    have hmul : ∀ b1 b2 : B, χ (b1 * b2) = χ b1 * χ b2 := by
      intro b1 b2
      apply huniq (b1 * b2).val _ _ (hvb (b1 * b2))
      obtain ⟨n1, h1⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hvb b1)
      obtain ⟨n2, h2⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hvb b2)
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2 * (n1 + n2), ?_⟩
      have hc12 := commute_sub_smul _ _ (hcv b1 b2) (χ b1) (χ b2)
      have hA : Commute (b1.val - χ b1 • 1) b2.val :=
        (hcv b1 b2).sub_left ((Commute.one_left _).smul_left _)
      have hB : Commute b2.val (b2.val - χ b2 • 1) :=
        (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
      have hXY : Commute ((b1.val - χ b1 • 1) * b2.val) (χ b1 • (b2.val - χ b2 • 1)) :=
        (hc12.mul_left hB).smul_right _
      have hX : (((b1.val - χ b1 • 1) * b2.val) ^ (n1 + n2)) v = 0 := by
        rw [hA.mul_pow, (hA.pow_pow _ _).eq, Module.End.mul_apply,
          pow_kill_of_le _ v (by omega) h1, map_zero]
      have hY : ((χ b1 • (b2.val - χ b2 • 1)) ^ (n1 + n2)) v = 0 := by
        rw [smul_pow, LinearMap.smul_apply, pow_kill_of_le _ v (by omega) h2, smul_zero]
      have key := pow_add_kill _ _ hXY v (n1 + n2) hX hY
      have e : (b1 * b2).val - (χ b1 * χ b2) • (1 : Module.End k V) =
          (b1.val - χ b1 • 1) * b2.val + χ b1 • (b2.val - χ b2 • 1) := by
        rw [Subalgebra.coe_mul, sub_mul, smul_sub, smul_mul_assoc, one_mul, mul_smul]
        abel
      rw [e]
      exact key
    have halg : ∀ c : k, χ (algebraMap k B c) = c := by
      intro c
      apply huniq (algebraMap k B c).val _ _ (hvb _)
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simp [Algebra.algebraMap_eq_smul_one]
    have h1 : χ 1 = 1 := by simpa using halg 1
    have h0 : χ 0 = 0 := by simpa using halg 0
    exact ⟨⟨⟨⟨⟨χ, h1⟩, hmul⟩, h0, hadd⟩, fun c => by simp [halg]⟩, fun b => rfl⟩
