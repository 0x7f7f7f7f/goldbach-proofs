import Mathlib

theorem Conjectures.LanglandsBridges.WildDiagramDualizingPowerDescent : (by
  classical
  exact
    (∀ (S Γ I : Type) [CommRing S] [Group Γ] [Fintype Γ]
      (σ : Γ →* MulAut Sˣ) (R A : I → I → Subring S)
      (t : I → I → Sˣ) (q : I → Γ → Sˣ),
      let reg := fun (B : Subring S) (u : Sˣ) =>
        (u : S) ∈ B ∧ (↑(u⁻¹) : S) ∈ B
      let norm := fun u : Sˣ => ∏ g : Γ, σ g u
      let n := Fintype.card Γ
      (∀ i j g u, (reg (R i j) u → reg (R i j) (σ g u))) →
      (∀ i j u, (reg (A i j) u ↔ reg (R i j) u ∧ ∀ g, σ g u = u)) →
      (∀ i j, reg (R i j) (t i j)) →
      (∀ i j k, t i j * t j k = t i k) →
      (∀ i g, reg (R i i) (q i g)) →
      (∀ i g h, q i (g*h) = σ g (q i h) * q i g) →
      (∀ i j g, q j g * t i j = σ g (t i j) * q i g) →
      ∃ (J : I → I → Sˣ) (w : I → Sˣ),
        (∀ i j, reg (A i j) (J i j) ∧ J i j = norm (t i j)) ∧
        (∀ i j k, J i j * J j k = J i k) ∧
        (∀ i, reg (R i i) (w i) ∧ w i = ∏ g : Γ, q i g) ∧
        (∀ i g, σ g (w i) * (q i g)^n = w i) ∧
        (∀ i j, w j * (t i j)^n = J i j * w i) ∧
        (∀ u : I → Sˣ, ((∀ i, reg (R i i) (u i)) →
          (∀ i, reg (A i i) (norm (u i))) ∧
          (∀ i j, norm (t i j * u j / u i) = J i j * norm (u j) / norm (u i)) ∧
          ∀ i, (∏ g : Γ, (σ g (u i) * q i g / u i)) * (u i)^n = norm (u i) * w i))) ∧
    (∀ (k R H W : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      [Group H] [AddCommGroup W] [Module k W]
      (ε : R →ₐ[k] k) (t : R) (σ : H →* (R ≃ₐ[k] R))
      (D : R →ₗ[k] W) (ρ : H →* (W ≃ₗ[k] W)),
      let m := RingHom.ker ε.toRingHom
      ε t = 0 → D t ≠ 0 →
      (∀ x y, D (x*y) = ε x • D y + ε y • D x) →
      (∀ x ∈ m, ∃ a : k, x - a • t ∈ m^2) →
      (∀ w : W, ∃ x : R, D x = w) →
      (∀ g x, ε (σ g x) = ε x ∧ ρ g (D x) = D (σ g x)) →
      ∃! χ : H →* kˣ,
        (∀ g, σ g t - (χ g : k) • t ∈ m^2) ∧
        (∀ g, ∀ x ∈ m, σ g x - (χ g : k) • x ∈ m^2) ∧
        (∀ g w, ρ g w = (χ g : k) • w))) := by
  classical
  constructor
  · intro S Γ I _ _ _ σ R A t q reg norm n stable base ht hc hq hq' hqt
    have prod (B : Subring S) (f : Γ → Sˣ) (hf : ∀ g, reg B (f g)) :
        reg B (∏ g, f g) := by
      have aux (s : Finset Γ) : reg B (∏ g ∈ s, f g) := by
        induction s using Finset.induction_on with
        | empty => simp [reg]
        | @insert a s hh ih =>
          rw [Finset.prod_insert hh]
          exact ⟨B.mul_mem (hf a).1 ih.1,by
            rw [mul_inv_rev,Units.val_mul]
            exact B.mul_mem ih.2 (hf a).2⟩
      exact aux _
    have descending (i j) (u : Sˣ) (hu : reg (R i j) u) : reg (A i j) (norm u) := by
      refine (base i j _).mpr ⟨prod _ _ (fun g => stable i j g u hu),?_⟩
      intro g
      unfold norm
      rw [map_prod]
      have h := Equiv.prod_comp (Equiv.mulLeft g) (fun x => σ x u)
      simpa [map_mul] using h
    refine ⟨fun i j => norm (t i j),fun i => ∏ g, q i g,
      fun i j => ⟨descending _ _ _ (ht i j),rfl⟩,?_,
      fun i => ⟨prod _ _ (hq i),rfl⟩,?_,?_,?_⟩
    · intro i j k
      dsimp [norm]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g _ => by rw [← map_mul,hc]
    · intro i g
      dsimp only
      rw [map_prod]
      have h := Equiv.prod_comp (Equiv.mulLeft g) (q i)
      simpa [hq',Finset.prod_mul_distrib,n] using h
    · intro i j
      have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun g _ => hqt i j g)
      simpa [Finset.prod_mul_distrib,n,norm] using h
    · intro u hu
      refine ⟨fun i => descending _ _ _ (hu i),?_,?_⟩
      · intro i j
        simp only [norm,map_div,map_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib]
      · intro i
        simp [Finset.prod_div_distrib,Finset.prod_mul_distrib,n,norm]
  · intro k R H W _ _ _ _ _ _ _ ε t σ D ρ m ht hdt deriv gen onto equiv
    have van (x : R) (hx : x ∈ m^2) : D x = 0 := by
      rw [sq] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have ha' : ε a = 0 := ha
        have hb' : ε b = 0 := hb
        simp [deriv,ha',hb']
      · intro a b ha hb
        rw [map_add,ha,hb,zero_add]
    have mem (x : R) (hx : x ∈ m) : D x = 0 → x ∈ m^2 := by
      intro hz
      obtain ⟨a,ha⟩ := gen x hx
      have h := van _ ha
      rw [map_sub,map_smul,hz,zero_sub,neg_eq_zero,smul_eq_zero] at h
      have := h.resolve_right hdt
      simpa [this] using ha
    have one : D 1 = 0 := by
      have h := deriv 1 1
      simpa using h.symm
    have line (w : W) : ∃ a : k, w = a • D t := by
      obtain ⟨x,rfl⟩ := onto w
      obtain ⟨a,ha⟩ := gen (x - ε x • (1 : R)) (show ε (x - ε x • (1 : R)) = 0 by simp)
      have h := van _ ha
      simp only [map_sub,map_smul,one,smul_zero,sub_zero,sub_eq_zero] at h
      exact ⟨a,h⟩
    choose c hc using fun g : H => line (ρ g (D t))
    have all (g : H) (w : W) : ρ g w = c g • w := by
      obtain ⟨a,rfl⟩ := line w
      rw [map_smul,hc,smul_comm]
    let f : H →* k := {
      toFun := c
      map_one' := smul_left_injective k hdt (by dsimp only; rw [← hc,map_one,one_smul];rfl)
      map_mul' := fun g h => smul_left_injective k hdt (by
        dsimp only
        rw [← hc,map_mul,mul_smul]
        exact (all g (ρ h (D t))).trans (congrArg (c g • ·) (hc h))) }
    have h (g : H) (x : R) (hx : x ∈ m) : σ g x - c g • x ∈ m^2 := by
      apply mem
      · change ε _ = 0
        rw [map_sub,map_smul,(equiv g x).1,show ε x = 0 from hx,smul_zero,sub_zero]
      · rw [map_sub,map_smul,← (equiv g x).2,all,sub_self]
    refine ⟨f.toHomUnits,⟨fun g => h g t ht,h,all⟩,?_⟩
    intro χ hχ
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact smul_left_injective k hdt ((hχ.2.2 g (D t)).symm.trans (hc g))
