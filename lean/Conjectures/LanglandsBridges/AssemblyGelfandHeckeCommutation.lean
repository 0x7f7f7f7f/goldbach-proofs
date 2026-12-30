import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyGelfandHeckeCommutation : (by
  classical
  exact
    ∀ (H V : Type) [Group H] [AddCommGroup V] [Module ℂ V]
      (K : Subgroup H) (σ : H → H) (π : Representation ℂ H V),
      let cell := fun h => DoubleCoset.doubleCoset h K K
      let reps := fun h (n : ℕ) (p : Fin n → H) =>
        (∀ z, z ∈ cell h ↔ ∃ i, (p i)⁻¹ * z ∈ K) ∧
        (∀ i j, (p i)⁻¹ * p j ∈ K → i = j)
      Function.Involutive σ → (∀ g h, σ (g*h) = σ h * σ g) →
      (∀ g, σ g ∈ cell g) →
      ∀ (a b : H) (m n : ℕ) (p : Fin m → H) (q : Fin n → H),
        reps a m p → reps b n q → ∀ x : V, (∀ k ∈ K, π k x = x) →
        ∑ i, π (p i) (∑ j, π (q j) x) = ∑ j, π (q j) (∑ i, π (p i) x)) := by
  classical
  intro H V _ _ _ K σ π cell reps hinv hanti hcell a b m n p q hp hq x hx
  have hσK : ∀ k ∈ K, σ k ∈ K := by
    intro k hk
    obtain ⟨u, hu, v, hv, h⟩ := DoubleCoset.mem_doubleCoset.mp (hcell k)
    rw [h]
    exact K.mul_mem (K.mul_mem hu hk) hv
  have hcl : ∀ h z, z ∈ cell h → ∀ k ∈ K, ∀ l ∈ K, k * z * l ∈ cell h := by
    intro h z hz k hk l hl
    obtain ⟨u, hu, v, hv, hz⟩ := DoubleCoset.mem_doubleCoset.mp hz
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k * u, K.mul_mem hk hu, v * l, K.mul_mem hv hl, ?_⟩
    rw [hz]; group
  have hσcell : ∀ h z, z ∈ cell h → σ z ∈ cell h := by
    intro h z hz
    obtain ⟨u, hu, v, hv, h1⟩ := DoubleCoset.mem_doubleCoset.mp (hcell z)
    rw [h1]
    exact hcl h z hz u hu v hv
  have hσ1 : σ 1 = 1 := by
    have h := hanti 1 1
    rw [one_mul] at h
    exact (mul_eq_left.mp h.symm)
  have hσi : ∀ g, σ g⁻¹ = (σ g)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_left (by rw [← hanti, mul_inv_cancel, hσ1])
  have emb : ∀ (a b : H) (m n : ℕ) (p : Fin m → H) (q : Fin n → H), reps a m p → reps b n q →
      ∀ g : H, Nonempty ({z : Fin m × Fin n // (p z.1 * q z.2)⁻¹ * g ∈ K} ↪
        {z : Fin n × Fin m // (q z.1 * p z.2)⁻¹ * g ∈ K}) := by
    intro a b m n p q hp hq g
    obtain ⟨u, hu, v, hv, hg⟩ := DoubleCoset.mem_doubleCoset.mp (hcell g)
    have ex : ∀ z : {z : Fin m × Fin n // (p z.1 * q z.2)⁻¹ * g ∈ K},
        ∃ w : {z : Fin n × Fin m // (q z.1 * p z.2)⁻¹ * g ∈ K},
          (q w.val.1)⁻¹ * (u⁻¹ * (σ g * (σ (p z.val.1))⁻¹)) ∈ K := by
      rintro ⟨⟨i, j⟩, hz⟩
      change (p i * q j)⁻¹ * g ∈ K at hz
      have h1 : (p i)⁻¹ * g ∈ cell b := (hq.1 _).mpr ⟨j, by
        rwa [mul_inv_rev, mul_assoc] at hz⟩
      have h2 : σ g * (σ (p i))⁻¹ ∈ cell b := by
        rw [← hσi, ← hanti]; exact hσcell b _ h1
      have h3 : u⁻¹ * (σ g * (σ (p i))⁻¹) ∈ cell b := by
        have := hcl b _ h2 u⁻¹ (K.inv_mem hu) 1 K.one_mem
        rwa [mul_one] at this
      obtain ⟨j', hj'⟩ := (hq.1 _).mp h3
      have h4 : p i ∈ cell a := (hp.1 _).mpr ⟨i, by rw [inv_mul_cancel]; exact K.one_mem⟩
      have h5 : (q j')⁻¹ * g ∈ cell a := by
        have := hcl a _ (hσcell a _ h4) _ hj' v⁻¹ (K.inv_mem hv)
        have h6 : (q j')⁻¹ * (u⁻¹ * (σ g * (σ (p i))⁻¹)) * σ (p i) * v⁻¹ = (q j')⁻¹ * g := by
          rw [hg]; group
        rwa [h6] at this
      obtain ⟨i', hi'⟩ := (hp.1 _).mp h5
      exact ⟨⟨(j', i'), by
        change (q j' * p i')⁻¹ * g ∈ K
        rw [mul_inv_rev, mul_assoc]; exact hi'⟩, hj'⟩
    choose w hw using ex
    refine ⟨⟨w, ?_⟩⟩
    rintro ⟨⟨i, j⟩, hz⟩ ⟨⟨i2, j2⟩, hz2⟩ h
    have h1 := hw ⟨(i, j), hz⟩
    have h2 := hw ⟨(i2, j2), hz2⟩
    rw [h] at h1
    have h3 := K.mul_mem (K.inv_mem h1) h2
    change ((q _)⁻¹ * (u⁻¹ * (σ g * (σ (p i))⁻¹)))⁻¹ *
      ((q _)⁻¹ * (u⁻¹ * (σ g * (σ (p i2))⁻¹))) ∈ K at h3
    have h4 : σ (p i) * (σ (p i2))⁻¹ ∈ K := by
      convert h3 using 1
      group
    rw [← hσi, ← hanti] at h4
    have h5 := hσK _ h4
    rw [hinv] at h5
    have h6 : i2 = i := hp.2 _ _ h5
    subst h6
    change (p i2 * q j)⁻¹ * g ∈ K at hz
    change (p i2 * q j2)⁻¹ * g ∈ K at hz2
    have h7 : j = j2 := hq.2 _ _ (by
      have := K.mul_mem hz (K.inv_mem hz2)
      convert this using 1
      group)
    subst h7
    rfl
  have hφ : ∀ g h : H, g⁻¹ * h ∈ K → π g x = π h x := by
    intro g h hgh
    have h1 : h = g * (g⁻¹ * h) := by group
    rw [h1, map_mul]
    change π g x = π g (π (g⁻¹ * h) x)
    rw [hx _ hgh]
  let f1 : Fin m × Fin n → H ⧸ K := fun z => QuotientGroup.mk (p z.1 * q z.2)
  let f2 : Fin n × Fin m → H ⧸ K := fun z => QuotientGroup.mk (q z.1 * p z.2)
  have hfib : ∀ c : H ⧸ K, Nonempty ({z // f1 z = c} ≃ {z // f2 z = c}) := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨e1⟩ := emb a b m n p q hp hq g
      obtain ⟨e2⟩ := emb b a n m q p hq hp g
      obtain ⟨e⟩ := e1.antisymm e2
      exact ⟨(Equiv.subtypeEquivRight fun z => QuotientGroup.eq).trans
        (e.trans (Equiv.subtypeEquivRight fun z => QuotientGroup.eq.symm))⟩
  let e : Fin m × Fin n ≃ Fin n × Fin m := Equiv.ofFiberEquiv fun c => (hfib c).some
  have he : ∀ z, f2 (e z) = f1 z := fun z => Equiv.ofFiberEquiv_map _ z
  have h1 : ∑ i, π (p i) (∑ j, π (q j) x) = ∑ z : Fin m × Fin n, π (p z.1 * q z.2) x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; rfl
  have h2 : ∑ j, π (q j) (∑ i, π (p i) x) = ∑ z : Fin n × Fin m, π (q z.1 * p z.2) x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; rfl
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun z => hφ _ _ (QuotientGroup.eq.mp (he z).symm)
