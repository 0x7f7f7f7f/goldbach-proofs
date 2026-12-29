import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Separation.Hausdorff

private theorem ram_cancel {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {x : V} (hx : x ≠ 0) {a b : k} (h : a • x = b • x) : a = b := by
  by_contra hab
  have hz : (a - b) • x = 0 := by rw [sub_smul, h, sub_self]
  apply hx
  calc
    x = (a - b)⁻¹ • ((a - b) • x) := by
      rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]
    _ = 0 := by rw [hz, smul_zero]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V23Part2RecoverRamificationAndSphericalAction : (by
  classical
  exact
    ∀ (Γ B k P I : Type) [Group Γ] [TopologicalSpace Γ]
      [Group B] [TopologicalSpace B] [Field k] [TopologicalSpace k] [T2Space k]
      (K : Subgroup B) (fr : P → Γ) (v : P) (Iv : Subgroup Γ)
      (s : Γ →* B) (ss : B → B) (reg : I → B → k)
      (n : ℕ) (R : B →* Matrix (Fin n) (Fin n) k),
      let eq := fun x y : B => ∃ h ∈ K, ss x = h * ss y * h⁻¹
      let far := fun t : Γ →* B => ∃ S : Finset P, ∀ w, w ∉ S →
        eq (s (fr w)) (t (fr w))
      let sem := fun t : Γ →* B =>
        let stable := fun C : Submodule k (Fin n → k) =>
          ∀ g : Γ, ∀ x ∈ C, (R (t g)).mulVec x ∈ C
        ∀ C, stable C → ∃ D, stable D ∧ IsCompl C D
      let compat := fun t : Γ →* B =>
        Continuous t ∧ sem t ∧ ∀ g, s g * (t g)⁻¹ ∈ K
      (∀ S : Finset P, Dense {x : Γ | ∃ w, w ∉ S ∧
        ∃ g : Γ, x = g * fr w * g⁻¹}) →
      K.Normal → Continuous s → sem s → Function.Injective R →
      (∀ i, Continuous (reg i)) →
      (∀ x y, x * y⁻¹ ∈ K → (eq x y ↔ ∀ i, reg i x = reg i y)) →
      (∀ g x, ss (g*x*g⁻¹) = g * ss x * g⁻¹) →
      (∀ x y, eq x y → (R x).trace = (R y).trace) →
      (∀ t, compat t → (∀ g, (R (s g)).trace = (R (t g)).trace) →
        ∃ A : Matrix (Fin n) (Fin n) k, IsUnit A ∧
          ∀ g, R (s g) * A = A * R (t g)) →
      (∀ t, compat t → far t →
        (Iv ≤ s.ker ↔ Iv ≤ t.ker) ∧ eq (s (fr v)) (t (fr v))) ∧
      ∀ (V J : Type) [AddCommGroup V] [Module k V] (A : Finset J)
        (t : J → Γ →* B) (π : J → Module.End k V)
        (T : P → I → Module.End k V) (f : V) (S : Finset P),
        f ≠ 0 → (∑ j ∈ A, π j f) = f →
        (∀ j ∈ A, compat (t j)) →
        (∀ w, w ∉ S → ∀ i, T w i f = reg i (s (fr w)) • f) →
        (∀ j ∈ A, π j f ≠ 0 → ∀ w, w = v ∨ w ∉ S →
          Iv ≤ (t j).ker ∧ ∀ i,
            π j (T w i f) = T w i (π j f) ∧
            T w i (π j f) = reg i (t j (fr w)) • π j f) →
        Iv ≤ s.ker ∧ (∀ i, T v i f = reg i (s (fr v)) • f) ∧
        ∀ j ∈ A, π j f ≠ 0 → eq (s (fr v)) (t j (fr v))) := by
  classical
  intro Γ B k P I _ _ _ _ _ _ _ K fr v Iv s ss reg n R eq far sem compat
    hdense hK hs _ hR hreg hsep hss htrace hinter
  have recover : ∀ t, compat t → far t →
      (Iv ≤ s.ker ↔ Iv ≤ t.ker) ∧ eq (s (fr v)) (t (fr v)) := by
    intro t ht hf
    obtain ⟨S, hS⟩ := hf
    have hall (x : Γ) : eq (s x) (t x) := by
      apply (hsep _ _ (ht.2.2 x)).mpr
      intro i
      refine congrFun (Continuous.ext_on (hdense S)
        ((hreg i).comp hs) ((hreg i).comp ht.1) ?_) x
      rintro _ ⟨w, hw, g, rfl⟩
      refine (hsep _ _ (ht.2.2 (g * fr w * g⁻¹))).mp ?_ i
      obtain ⟨h, hh, he⟩ := hS w hw
      refine ⟨s g * h * (t g)⁻¹, ?_, ?_⟩
      · simpa [mul_assoc] using K.mul_mem (hK.conj_mem h hh (s g)) (ht.2.2 g)
      · rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hss, hss, he]
        simp [mul_inv_rev, mul_assoc]
    obtain ⟨A, hA, hcomm⟩ := hinter t ht (fun g => htrace _ _ (hall g))
    refine ⟨⟨?_, ?_⟩, hall (fr v)⟩
    · intro h g hg
      have hsg : s g = 1 := h hg
      have hc := hcomm g
      rw [hsg, map_one, one_mul] at hc
      change t g = 1
      apply hR
      apply hA.mul_left_cancel
      rw [map_one, mul_one]
      exact hc.symm
    · intro h g hg
      have htg : t g = 1 := h hg
      have hc := hcomm g
      rw [htg, map_one, mul_one] at hc
      change s g = 1
      apply hR
      apply hA.mul_right_cancel
      rw [map_one, one_mul]
      exact hc
  refine ⟨recover, ?_⟩
  intro V J _ _ A t π T f S hf hsum ht haway hpart
  have hfar (j : J) (hj : j ∈ A) (hn : π j f ≠ 0) : far (t j) := by
    refine ⟨S, ?_⟩
    intro w hw
    apply (hsep _ _ ((ht j hj).2.2 (fr w))).mpr
    intro i
    obtain ⟨hc, he⟩ := (hpart j hj hn w (Or.inr hw)).2 i
    apply ram_cancel hn
    rw [← he, ← hc, haway w hw i, map_smul]
  have heq (j : J) (hj : j ∈ A) (hn : π j f ≠ 0) :
      eq (s (fr v)) (t j (fr v)) :=
    (recover _ (ht j hj) (hfar j hj hn)).2
  refine ⟨?_, ?_, heq⟩
  · have hex : ∃ j ∈ A, π j f ≠ 0 := by
      by_contra h
      apply hf
      exact hsum.symm.trans (Finset.sum_eq_zero fun j hj => by
        by_contra hn
        exact h ⟨j, hj, hn⟩)
    obtain ⟨j, hj, hn⟩ := hex
    exact (recover _ (ht j hj) (hfar j hj hn)).1.mpr
      (hpart j hj hn v (Or.inl rfl)).1
  · intro i
    calc
      T v i f = T v i (∑ j ∈ A, π j f) := congrArg (T v i) hsum.symm
      _ = ∑ j ∈ A, T v i (π j f) := map_sum _ _ _
      _ = ∑ j ∈ A, reg i (s (fr v)) • π j f := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hn : π j f = 0
        · rw [hn, map_zero, smul_zero]
        · have hr := (hsep _ _ ((ht j hj).2.2 (fr v))).mp (heq j hj hn) i
          rw [hr]
          exact ((hpart j hj hn v (Or.inl rfl)).2 i).2
      _ = reg i (s (fr v)) • f := by rw [← Finset.smul_sum, hsum]
