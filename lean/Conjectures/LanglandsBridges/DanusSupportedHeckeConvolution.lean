import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusSupportedHeckeConvolution : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (τ : Representation ℂ (↥P) V)
      (s : Representation.coindV P.subtype τ)
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ)
      (p : ∀ i, Fin (n i) → ↥P) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      (∀ j ∈ J, R j s = s) →
      (∀ x, s.val x ≠ 0 → ∃ a : ↥P, ∃ j : ↥J, x = a.val * j.val) →
      (∀ i l, (p i l).val⁻¹ * g i l ∈ J) →
      (∀ i l, ∀ j ∈ J, ∃ a : ↥P, ∃ k : ↥J, j * (g i l)⁻¹ = a.val * k.val) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∑ l, w i l • τ (p i l) (s.val 1) = c i • s.val 1) →
      ∀ i, (∑ l, w i l • R (g i l) s) = c i • s) := by
  classical
  intro G V I _ _ _ P J τ s n g w p c R hj hs hg ha hperm he i
  have right (x j : G) (h : j ∈ J) : s.val (x*j) = s.val x :=
    congrArg (fun y : Representation.coindV P.subtype τ => y.val x) (hj j h)
  have left (a : P) (x : G) : s.val (a.val*x) = τ a (s.val x) :=
    (Representation.mem_coindV _ _ _).mp s.property a x
  have ev (l) : s.val (g i l) = τ (p i l) (s.val 1) := by
    rw [← left,mul_one]
    simpa using right (p i l).val _ (hg i l)
  have atJ (j) (hj : j ∈ J) : (∑ l, w i l • s.val (j * g i l)) = c i • s.val 1 := by
    obtain ⟨σ,hσ⟩ := hperm i j hj
    rw [← he i]
    apply sum_bijective σ σ.bijective (by simp)
    intro l _
    rw [(hσ l).1,← ev]
    have e := right (g i (σ l)) _ (hσ l).2
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at e
    rw [e]
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  change ∑ l, w i l • s.val (x * g i l) = c i • s.val x
  by_cases h : ∃ a : P, ∃ j : J, x = a.val*j.val
  · obtain ⟨a,j,rfl⟩ := h
    simp_rw [mul_assoc,left,← map_smul]
    rw [← map_sum,atJ _ j.property]
    rw [← right 1 _ j.property,one_mul]
  have hx := not_ne_iff.mp (mt (hs x) h)
  rw [hx,smul_zero]
  apply sum_eq_zero
  intro l _
  suffices hf : s.val (x*g i l) = 0 by rw [hf,smul_zero]
  by_contra hn
  obtain ⟨a,j,hj⟩ := hs _ hn
  obtain ⟨b,k,hk⟩ := ha i l _ j.property
  apply h
  refine ⟨a*b,k,?_⟩
  change x = a.val * b.val * k.val
  rw [mul_assoc,← hk,← mul_assoc,← hj,mul_inv_cancel_right]
