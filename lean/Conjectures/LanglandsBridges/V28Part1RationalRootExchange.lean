import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.V28Part1RationalRootExchange : (by
  classical
  exact
    ∀ (G : Type) [Group G] (H : Subgroup G)
      (f : G → ℂ) (χ : ↥H →* ℂˣ)
      (m : (↥H → ℂ) →ₗ[ℂ] ℂ)
      (X Y : Type) (sx : X → G) (sy : Y → G)
      (cx : X → ℂˣ) (cy : Y → ℂˣ)
      (mx : (X → ℂ) →ₗ[ℂ] ℂ)
      (my : (Y → ℂ) →ₗ[ℂ] ℂ),
      let atH := fun (g : G) (u : ↥H) => f (u.val*g) * ((χ u : ℂ)⁻¹)
      let C := fun g => m (atH g)
      let L := fun g => mx (fun x => C (sx x*g) * (cx x : ℂ)⁻¹)
      let W := fun g y => C (sy y*g) * (cy y : ℂ)⁻¹
      let R := fun g => my (W g)
      (∀ g (v : ↥H), m (fun u => atH g (u*v)) = C g) →
      (∀ g, ∃ (J P : Type) (_ : Fintype J) (_ : Fintype P)
          (_ : AddCommGroup P) (o : J) (cell : Y → J)
          (val : J → ℂ) (a : P → G)
          (t : P → (↥H ≃* ↥H)) (b : P → J → ℂˣ)
          (k : P → Y → ↥H),
          (∀ z : J → ℂ,
            (Fintype.card J : ℂ) * my (fun y => z (cell y)) = ∑ j, z j) ∧
          val o = C g ∧
          (∀ y, W g y = val (cell y)) ∧
          (∀ i h, f (a i * h) = f h) ∧
          (∀ i (u : ↥H), u.val*a i = a i * (t i u).val ∧ χ (t i u) = χ u) ∧
          (∀ i h, m (fun u => atH h (t i u)) = C h) ∧
          (∀ i y, sy y * a i = a i * (k i y).val * sy y ∧
            χ (k i y) = b i (cell y)) ∧
          (∀ i, b i o = 1) ∧
          (∀ i l j, b (i+l) j = b i j * b l j) ∧
          (∀ j, (j ≠ o → ∃ i, b i j ≠ 1))) →
      (∃ g, L g ≠ 0) → ∃ g, R g ≠ 0) := by
  classical
  intro G _ H f χ m X Y sx sy cx cy mx my atH C L W R hm hdata hL
  by_contra! hR
  have hχ (v : ↥H) (g : G) : C (v.val*g) = (χ v : ℂ)*C g := by
    have he : atH (v.val*g) = (χ v : ℂ) • (fun u => atH g (u*v)) := by
      funext u
      simp only [Pi.smul_apply,smul_eq_mul,atH,Subgroup.coe_mul,map_mul,Units.val_mul,mul_assoc]
      field_simp
    change m _ = _
    rw [he,map_smul,hm,smul_eq_mul]
  have hC (g : G) : C g = 0 := by
    obtain ⟨J,P,hj,hp,hP,o,cell,val,a,t,b,k,havg,ho,hW,hf,ht,hm',hk,hbo,hb,hsep⟩ := hdata g
    have ha (i : P) (h : G) : C (a i*h) = C h := by
      have he : atH (a i*h) = fun u => atH h (t i u) := by
        funext u
        dsimp only [atH]
        rw [←mul_assoc,(ht i u).1,mul_assoc,hf,(ht i u).2]
      change m _ = _
      rw [he,hm']
    have hi (i : P) : ∑ j, (b i j : ℂ)*val j = 0 := by
      have hw : (fun y => (b i (cell y):ℂ)*val (cell y)) = W (a i*g) := by
        funext y
        rw [←hW]
        dsimp only [W]
        rw [←mul_assoc (sy y),(hk i y).1,mul_assoc _ (sy y) g,mul_assoc (a i),ha,hχ,(hk i y).2,mul_assoc]
      have h := havg (fun j => (b i j : ℂ)*val j)
      rw [hw,show my (W (a i*g)) = 0 from hR _,mul_zero] at h
      exact h.symm
    have he (j : J) (hj : j ≠ o) : ∑ l, (b l j : ℂ) = 0 := by
      obtain ⟨i,hi⟩ := hsep j hj
      have hh : (b i j : ℂ) * (∑ l, (b l j : ℂ)) = ∑ l, (b l j : ℂ) := by
        rw [Finset.mul_sum,←Equiv.sum_comp (Equiv.addLeft i) (fun l => (b l j:ℂ))]
        apply Finset.sum_congr rfl
        intro l _
        change _ = (b (i+l) j : ℂ)
        rw [hb,Units.val_mul]
      have hne : (b i j : ℂ) ≠ 1 := fun eq => hi (Units.ext eq)
      by_contra h0
      exact hne ((mul_eq_right₀ h0).mp hh)
    have hh : (∑ i, ∑ j, (b i j : ℂ)*val j) = 0 := Finset.sum_eq_zero fun i _ => hi i
    rw [Finset.sum_comm] at hh
    simp_rw [←Finset.sum_mul] at hh
    rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun j _ h => by rw [he j h,zero_mul])] at hh
    have hpos : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simpa [hbo,ho,hpos] using hh
  obtain ⟨g,hg⟩ := hL
  apply hg
  simp [L,hC]
  exact map_zero mx
