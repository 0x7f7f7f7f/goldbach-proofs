import Mathlib

theorem Conjectures.LanglandsBridges.V23Part5CentralProjectionHeckeFibres : (by
  classical
  exact
    ∀ (G H : Type) [Group G] [Group H] (p : G →* H) (K : Subgroup G)
      (L : Subgroup H) (a : G) (m n : ℕ) (x : Fin m → G) (y : Fin n → H),
      K.map p ≤ L →
      (∀ l ∈ L, ∃ k ∈ K, ∃ z ∈ Subgroup.center H, l = p k * z) →
      (∀ g, Iff (g ∈ DoubleCoset.doubleCoset a K K) (∃ i, (x i)⁻¹*g ∈ K)) →
      (∀ i j, (x i)⁻¹ * x j ∈ K → i = j) →
      (∀ h, Iff (h ∈ DoubleCoset.doubleCoset (p a) L L) (∃ j, (y j)⁻¹*h ∈ L)) →
      (∀ i j, (y i)⁻¹ * y j ∈ L → i = j) →
      ∃ d : ℕ, 0 < d ∧ m = d*n ∧
        (∀ j, (Finset.univ.filter fun i => (y j)⁻¹ * p (x i) ∈ L).card = d) ∧
        ∀ (f : H → ℂ), (∀ h, ∀ l ∈ L, f (h*l) = f h) →
          ∀ g : G, ∑ i, f (p (g*x i)) = (d : ℂ) * ∑ j, f (p g * y j)) := by
  classical
  intro G H _ _ p K L a m n x y hKL hL hx hx_inj hy hy_inj
  have hx_mem : ∀ i : Fin m, x i ∈ DoubleCoset.doubleCoset a K K := fun i =>
    (hx (x i)).mpr ⟨i, by simp⟩
  have hy_mem : ∀ j : Fin n, y j ∈ DoubleCoset.doubleCoset (p a) L L := fun j =>
    (hy (y j)).mpr ⟨j, by simp⟩
  have hpx_mem : ∀ i : Fin m, p (x i) ∈ DoubleCoset.doubleCoset (p a) L L := by
    intro i
    rcases (DoubleCoset.mem_doubleCoset.mp (hx_mem i)) with ⟨k₁, hk₁, k₂, hk₂, h⟩
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨p k₁, hKL ⟨k₁, hk₁, rfl⟩, p k₂, hKL ⟨k₂, hk₂, rfl⟩, by rw [h, map_mul, map_mul]⟩
  have hπ_ex : ∀ i : Fin m, ∃ j : Fin n, (y j)⁻¹ * p (x i) ∈ L := fun i =>
    (hy (p (x i))).mp (hpx_mem i)
  choose π hπ using hπ_ex
  have hπ_uniq : ∀ i j, (y j)⁻¹ * p (x i) ∈ L ↔ π i = j := by
    intro i j
    constructor
    · intro hj
      have hmul : (y (π i))⁻¹ * y j ∈ L := by
        have := L.mul_mem (hπ i) (L.inv_mem hj)
        simpa [mul_assoc] using this
      exact hy_inj (π i) j hmul
    · rintro rfl
      exact hπ i
  have hK_mul_ex : ∀ (k : G) (_ : k ∈ K) (i : Fin m),
      ∃ i' : Fin m, (x i')⁻¹ * (k * x i) ∈ K := by
    intro k hk i
    apply (hx (k * x i)).mp
    rcases DoubleCoset.mem_doubleCoset.mp (hx_mem i) with ⟨k₁, hk₁, k₂, hk₂, h⟩
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨k * k₁, K.mul_mem hk hk₁, k₂, hk₂, by rw [h]; group⟩
  let F : Fin n → Finset (Fin m) := fun j =>
    Finset.univ.filter fun i => (y j)⁻¹ * p (x i) ∈ L
  have htrans : ∀ j₁ j₂ : Fin n, ∃ k ∈ K, (y j₂)⁻¹ * p k * y j₁ ∈ L := by
    intro j₁ j₂
    rcases DoubleCoset.mem_doubleCoset.mp (hy_mem j₁) with ⟨l₁, hl₁, l₂, hl₂, h₁⟩
    rcases DoubleCoset.mem_doubleCoset.mp (hy_mem j₂) with ⟨l₃, hl₃, l₄, hl₄, h₂⟩
    have hl : l₃ * l₁⁻¹ ∈ L := L.mul_mem hl₃ (L.inv_mem hl₁)
    rcases hL (l₃ * l₁⁻¹) hl with ⟨k, hk, z, hz, hl_eq⟩
    refine ⟨k, hk, ?_⟩
    have hzL : z ∈ L := by
      have := L.mul_mem (L.inv_mem (hKL ⟨k, hk, rfl⟩)) hl
      rw [hl_eq] at this
      simpa [mul_assoc] using this
    have hcomm : z⁻¹ * y j₁ = y j₁ * z⁻¹ :=
      (Subgroup.mem_center_iff.mp ((Subgroup.center H).inv_mem hz) (y j₁)).symm
    have hpk : p k = (l₃ * l₁⁻¹) * z⁻¹ := by
      rw [hl_eq]; group
    have hcalc : (y j₂)⁻¹ * p k * y j₁ = (l₄⁻¹ * l₂) * z⁻¹ := by
      rw [hpk, h₁, h₂]
      calc
        (l₃ * p a * l₄)⁻¹ * (l₃ * l₁⁻¹ * z⁻¹) * (l₁ * p a * l₂)
          = (l₃ * p a * l₄)⁻¹ * (l₃ * l₁⁻¹) * (z⁻¹ * (l₁ * p a * l₂)) := by group
        _ = (l₃ * p a * l₄)⁻¹ * (l₃ * l₁⁻¹) * ((l₁ * p a * l₂) * z⁻¹) := by
              rw [h₁] at hcomm; rw [hcomm]
        _ = l₄⁻¹ * l₂ * z⁻¹ := by group
    rw [hcalc]
    exact L.mul_mem (L.mul_mem (L.inv_mem hl₄) hl₂) (L.inv_mem hzL)
  have hcard_eq : ∀ j₁ j₂ : Fin n, (F j₁).card = (F j₂).card := by
    intro j₁ j₂
    rcases htrans j₁ j₂ with ⟨k, hk, hky⟩
    have hσ_ex : ∀ i : Fin m, ∃ i' : Fin m, (x i')⁻¹ * (k * x i) ∈ K := hK_mul_ex k hk
    have hτ_ex : ∀ i : Fin m, ∃ i' : Fin m, (x i')⁻¹ * (k⁻¹ * x i) ∈ K :=
      hK_mul_ex k⁻¹ (K.inv_mem hk)
    choose σ hσ using hσ_ex
    choose τ hτ using hτ_ex
    have hστ : ∀ i : Fin m, τ (σ i) = i := by
      intro i
      have hmem : (x (τ (σ i)))⁻¹ * x i ∈ K := by
        have := K.mul_mem (hτ (σ i)) (hσ i)
        simpa [mul_assoc] using this
      exact hx_inj (τ (σ i)) i hmem
    have hτσ : ∀ i : Fin m, σ (τ i) = i := by
      intro i
      have hmem : (x (σ (τ i)))⁻¹ * x i ∈ K := by
        have := K.mul_mem (hσ (τ i)) (hτ i)
        simpa [mul_assoc] using this
      exact hx_inj (σ (τ i)) i hmem
    have hmap : ∀ i ∈ F j₁, σ i ∈ F j₂ := by
      intro i hi
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hinv : p ((x (σ i))⁻¹ * (k * x i))⁻¹ ∈ L :=
        hKL ⟨_, K.inv_mem (hσ i), rfl⟩
      have hprod : ((y j₂)⁻¹ * p k * y j₁) * ((y j₁)⁻¹ * p (x i)) *
          p ((x (σ i))⁻¹ * (k * x i))⁻¹ ∈ L :=
        L.mul_mem (L.mul_mem hky hi) hinv
      have heq : ((y j₂)⁻¹ * p k * y j₁) * ((y j₁)⁻¹ * p (x i)) *
          p ((x (σ i))⁻¹ * (k * x i))⁻¹ = (y j₂)⁻¹ * p (x (σ i)) := by
        simp only [map_inv, map_mul]; group
      rwa [heq] at hprod
    have hmap_inv : ∀ i ∈ F j₂, τ i ∈ F j₁ := by
      intro i hi
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hky' : (y j₁)⁻¹ * p k⁻¹ * y j₂ ∈ L := by
        have := L.inv_mem hky
        simpa [map_inv, mul_assoc] using this
      have hinv : p ((x (τ i))⁻¹ * (k⁻¹ * x i))⁻¹ ∈ L :=
        hKL ⟨_, K.inv_mem (hτ i), rfl⟩
      have hprod : ((y j₁)⁻¹ * p k⁻¹ * y j₂) * ((y j₂)⁻¹ * p (x i)) *
          p ((x (τ i))⁻¹ * (k⁻¹ * x i))⁻¹ ∈ L :=
        L.mul_mem (L.mul_mem hky' hi) hinv
      have heq : ((y j₁)⁻¹ * p k⁻¹ * y j₂) * ((y j₂)⁻¹ * p (x i)) *
          p ((x (τ i))⁻¹ * (k⁻¹ * x i))⁻¹ = (y j₁)⁻¹ * p (x (τ i)) := by
        simp only [map_inv, map_mul]; group
      rwa [heq] at hprod
    refine Finset.card_bij (fun i _ => σ i) hmap ?_ ?_
    · intro i₁ _ i₂ _ h
      have := congrArg τ h
      rwa [hστ, hστ] at this
    · intro i₂ hi₂
      exact ⟨τ i₂, hmap_inv i₂ hi₂, hτσ i₂⟩
  have ha_mem : a ∈ DoubleCoset.doubleCoset a K K :=
    DoubleCoset.mem_doubleCoset.mpr ⟨1, K.one_mem, 1, K.one_mem, by simp⟩
  rcases (hx a).mp ha_mem with ⟨i₀, _⟩
  let j₀ : Fin n := π i₀
  let d : ℕ := (F j₀).card
  have hd_pos : 0 < d := Finset.card_pos.mpr ⟨i₀, by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hπ i₀⟩
  have hcard : ∀ j : Fin n, (F j).card = d := fun j => hcard_eq j j₀
  have hF_eq : ∀ j : Fin n, F j = Finset.univ.filter (fun i => π i = j) := by
    intro j; ext i; simp [F, hπ_uniq]
  have hmn : m = d * n := by
    have hsum : ∑ j : Fin n, (F j).card = (Finset.univ : Finset (Fin m)).card := by
      simp_rw [hF_eq]
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact hne (hi₁.symm.trans hi₂)
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    linarith
  refine ⟨d, hd_pos, hmn, hcard, ?_⟩
  intro f hf g
  have hstep : ∀ i : Fin m, f (p (g * x i)) = f (p g * y (π i)) := by
    intro i
    have hrw : p (g * x i) = (p g * y (π i)) * ((y (π i))⁻¹ * p (x i)) := by
      rw [map_mul]; group
    rw [hrw, hf _ _ (hπ i)]
  simp_rw [hstep]
  calc
    ∑ i : Fin m, f (p g * y (π i))
      = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i => π i = j), f (p g * y (π i)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (π i)) _
    _ = ∑ j : Fin n, ∑ i ∈ F j, f (p g * y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hF_eq j]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hF_eq j] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi]
    _ = ∑ j : Fin n, ((F j).card : ℂ) * f (p g * y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (d : ℂ) * ∑ j : Fin n, f (p g * y j) := by
          simp_rw [hcard, Finset.mul_sum]
