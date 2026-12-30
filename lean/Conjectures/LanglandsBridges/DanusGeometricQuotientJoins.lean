import Mathlib

theorem Conjectures.LanglandsBridges.DanusGeometricQuotientJoins : (by
  classical
  exact
    ∀ (J : Type) [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
      (N H : Subgroup J) [N.Normal] (a : J) (r s : ℕ),
      IsClosed (H : Set J) → N ≤ H → Nat.Coprime r s →
      (∀ U : Set J, IsOpen U → 1 ∈ U →
        ∃ K : Subgroup J, K.Normal ∧ IsOpen (K : Set J) ∧ (K : Set J) ⊆ U) →
      (∀ K : Subgroup J, K.Normal → IsOpen (K : Set J) →
        (∀ x : J, ∃ n : ℤ, x * (a ^ n)⁻¹ ∈ N ⊔ K) ∧
        (∃ x ∈ H, x * (a ^ r)⁻¹ ∈ N ⊔ K) ∧ (∃ y ∈ H, y * (a ^ s)⁻¹ ∈ N ⊔ K)) →
      H = ⊤) := by
  classical
  intro J _ _ _ N H _ a r s hc hn hcop hb ht
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨K,hkn,hko,hk⟩ := hb ((fun k => x * k⁻¹) ⁻¹' (H : Set J)ᶜ)
    (hc.isOpen_compl.preimage (continuous_const.mul continuous_id.inv)) (by simpa)
  letI := hkn
  obtain ⟨h,⟨u,hu,hu'⟩,v,hv,hv'⟩ := ht K hkn hko
  let L := H ⊔ K
  have h1 : N ⊔ K ≤ L := sup_le_sup_right hn K
  have h2 : H ≤ L := le_sup_left
  have ha : a ^ r ∈ L := by
    simpa using L.mul_mem (L.inv_mem (h1 hu')) (h2 hu)
  have hb' : a ^ s ∈ L := by
    simpa using L.mul_mem (L.inv_mem (h1 hv')) (h2 hv)
  have he := Nat.gcd_eq_gcd_ab r s
  rw [hcop.gcd_eq_one] at he
  have hg : a ∈ L := by
    have hz := L.mul_mem (L.zpow_mem ha (r.gcdA s)) (L.zpow_mem hb' (r.gcdB s))
    rw [← zpow_natCast,← zpow_natCast a s, ← zpow_mul, ← zpow_mul, ← zpow_add,← he] at hz
    simpa using hz
  obtain ⟨i,hi⟩ := h x
  have hx' : x ∈ L := by simpa using L.mul_mem (h1 hi) (L.zpow_mem hg i)
  obtain ⟨y,hy,k,hk',rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  exact hk hk' (by simpa using hy)
