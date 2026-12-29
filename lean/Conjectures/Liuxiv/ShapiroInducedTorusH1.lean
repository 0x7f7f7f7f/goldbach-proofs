import Mathlib

theorem Conjectures.Liuxiv.ShapiroInducedTorusH1 : (∀ (G E : Type) [Group G] [Fintype G] [Field E] (H : Subgroup G)
  [DecidableEq (G ⧸ H)] (ρ : G →* (E ≃+* E)), Function.Injective ρ →
  let X := G ⧸ H
  let o : X := (1 : G)
  ∀ c : G → X → Eˣ,
    (∀ g h x, (c (g*h) x).val =
      (c g x).val * ρ g (c h (g⁻¹ • x)).val) →
    let tr := fun (t : E) (x : X) =>
      ∑ g : G, if g⁻¹ • x = o then (c g x).val * ρ g t else 0
    let sol := fun b : X → Eˣ => ∀ g x,
      (b x).val = (c g x).val * ρ g (b (g⁻¹ • x)).val
    (∃ b, sol b) ∧
    (∀ b, sol b ↔ ∃ t, ∀ x, (b x).val = tr t x) ∧
    ∀ t, tr t o ≠ 0 → ∃ b, sol b ∧ ∀ x, (b x).val = tr t x) := by
  classical
  intro G E _ _ _ H _ ρ hρ X o c hc tr sol
  have ht (t : E) (g : G) (x : X) : tr t x = (c g x).val * ρ g (tr t (g⁻¹ • x)) := by
    unfold tr
    rw [map_sum, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    simp only [show (Equiv.mulLeft g) h = g*h from rfl, mul_inv_rev, mul_smul, hc, map_mul ρ]
    split_ifs <;> simp [mul_assoc]
  have htrans (x : X) : ∃ g : G, g⁻¹ • x = o := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G o x
    exact ⟨g, by rw [← hg, inv_smul_smul]⟩
  have hb (t : E) (hn : tr t o ≠ 0) : ∃ b, sol b ∧ ∀ x, (b x).val = tr t x := by
    have hx (x : X) : tr t x ≠ 0 := by
      obtain ⟨g, hg⟩ := htrans x
      rw [ht t g x, hg]
      exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero _).mpr hn)
    exact ⟨fun x => Units.mk0 _ (hx x), ht t, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, tr s o ≠ 0 := by
    by_contra! h0
    have hli : LinearIndependent E (fun g : G => (ρ g : E → E)) :=
      (linearIndependent_monoidHom E E).comp (fun g : G => (ρ g).toMonoidHom)
        (fun g h he => hρ (by ext x; exact DFunLike.congr_fun he x))
    let d (g : G) : E := if g⁻¹ • o = o then (c g o).val else 0
    have hz : ∑ g : G, d g • (ρ g : E → E) = 0 := by
      funext x
      simpa only [d, tr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Pi.zero_apply] using h0 x
    have he := Fintype.linearIndependent_iff.mp hli d hz (1 : G)
    simpa [d] using he
  obtain ⟨b₀, hb₀, _⟩ := hb s hs
  refine ⟨⟨b₀, hb₀⟩, fun b => ⟨?_, ?_⟩, hb⟩
  · intro h
    let z := (b o).val / tr s o
    have hz (g : G) (hg : g⁻¹ • o = o) : ρ g z = z := by
      have h1 := h g o
      have h2 := ht s g o
      rw [hg] at h1 h2
      unfold z
      rw [map_div₀]
      conv_rhs => rw [h1, h2, mul_div_mul_left _ _ (Units.ne_zero _)]
    have hbase : tr (s*z) o = (b o).val := by
      calc
        tr (s*z) o = tr s o * z := by
          unfold tr
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro g _
          split_ifs with hg
          · rw [map_mul, hz g hg, mul_assoc]
          · simp
        _ = _ := by unfold z; field_simp
    refine ⟨s*z, fun x => ?_⟩
    obtain ⟨g, hg⟩ := htrans x
    rw [h g x, ht (s*z) g x, hg, hbase]
  · rintro ⟨t, he⟩ g x
    rw [he, he, ht t g x]
