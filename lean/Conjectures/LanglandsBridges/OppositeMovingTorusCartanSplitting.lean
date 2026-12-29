import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.OppositeMovingTorusCartanSplitting : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      let I := Fin 5
      let V := I → k
      let Ω := fun (r w : k) (x y z t : V) =>
        x 0*t 1 + z 0*y 1 + x 1*t 2 + z 1*y 2 +
        x 2*t 3 + z 2*y 3 + x 3*(t 4+z 4) + z 3*(y 4+x 4) +
        y 0*(r*t 4+w*t 1) + t 0*(r*y 4+w*y 1)
      let critical := ∃ (r w : k) (x y : V),
        r ≠ 0 ∧ (x ≠ 0 ∨ y ≠ 0) ∧ ∀ z t, Ω r w x y z t = 0
      ∀ (R A B U W Z : Type) [Ring R] [Ring A] [Ring B]
        (forward : U → R) (backward : W → R) (prod : W → U → Z)
        (pushZ : Z → R) (one : Z) (p m : R),
        p*p = p → pushZ one = p → Function.Injective pushZ →
        (∀ f g, pushZ (prod g f) = backward g * forward f) →
        (p*m = 0 → ∃ g, backward g = p) →
        ∀ (adj : R → B) (lift : A →+* B)
          (L P e i z v tFix pB b ρ : B)
          (a₀ d₀ d₁ c₀ s₀ q₀ : A) (rest₀ off₀ : A → A)
          (aux₀ : Fin 78 → A) (op₀ recov₀ : Fin 78 → B)
          (a d c s q : A) (rest off : A → A)
          (aux : Fin 78 → A) (op recov : Fin 78 → B),
          (b*pB = 0 → ∃ f, forward f = p) →
          (∀ x, s₀*x*s₀ = x → rest₀ x = 0 → ∃ y, x = a₀*y) →
          a₀*q₀ = a₀ →
          (∀ x, off₀ (q₀*x*c₀) ≠ 0 → critical) →
          (∀ x, off₀ (q₀*x*c₀) = 0 →
            ∃ y w, q₀*x*c₀ = y*d₀ + w*d₁) →
          (∀ y, b * lift (a₀*y*d₀) = 0) →
          (∀ w, z * lift (a₀*w*d₁) = 0 ∧ P * lift (a₀*w*d₁) = lift (a₀*w*d₁)) →
          (∀ j, s₀*aux₀ j*s₀ = aux₀ j ∧ rest₀ (aux₀ j) = 0 ∧
            lift (aux₀ j*c₀) = op₀ j * ρ) →
          (∑ j, op₀ j * ρ * recov₀ j) = pB →
          (∀ x, adj (x*m) = 0 → x*m = 0) →
          adj (p*m) = L * adj m →
          z*e = 0 → v*z = P → P*e = e →
          lift (d*a) = i*e →
          (∀ x, s*x*s = x → rest x = 0 → ∃ y, x = y*a) →
          (∀ x, off (c*x*q) ≠ 0 → critical) →
          (∀ x, off (c*x*q) = 0 → ∃ y, c*x*q = y*d) →
          q*a = a →
          (∀ j, s*aux j*s = aux j ∧ rest (aux j) = 0 ∧
            lift (c*aux j) = tFix * op j * adj m) →
          (∃ k' : B, k'*tFix = L) →
          (∑ j, recov j * L * op j) = L →
          ¬ critical ∧
          ∃ (f : U) (g : W), forward f = p ∧ backward g = p ∧ prod g f = one) := by
  classical
  intro k _ _ I V Ω crit R A B U W Z _ _ _ forward backward prod push one p m hp ho hin hprod hback
    adj lift L P e i z v tFix pB b ρ a₀ d₀ d₁ c₀ s₀ q₀ rest₀ off₀ aux₀ op₀ recov₀
    a d c s q rest off aux op recov hfor h₀ haq hoff₀ hdec₀ hb hzp haux₀ hrec₀
    hadj hpm hze hvz hpe hda h₁ hoff hdec hqa haux ht hrec
  have hc : ¬ crit := by
    rintro ⟨r,w,x,y,hr,hxy,h⟩
    have hy1 : y 1 = 0 := by simpa [Ω] using h ![1,0,0,0,0] ![0,0,0,0,0]
    have hy2 : y 2 = 0 := by simpa [Ω] using h ![0,1,0,0,0] ![0,0,0,0,0]
    have hy3 : y 3 = 0 := by simpa [Ω] using h ![0,0,1,0,0] ![0,0,0,0,0]
    have hx3 : x 3 = 0 := by simpa [Ω] using h ![0,0,0,0,1] ![0,0,0,0,0]
    have hy4 : y 4 = 0 := by simpa [Ω,hy1,hr] using h ![0,0,0,0,0] ![1,0,0,0,0]
    have hy0 : y 0 = 0 := by simpa [Ω,hx3,hr] using h ![0,0,0,0,0] ![0,0,0,0,1]
    have hx0 : x 0 = 0 := by simpa [Ω,hy0] using h ![0,0,0,0,0] ![0,1,0,0,0]
    have hx1 : x 1 = 0 := by simpa [Ω,hy0] using h ![0,0,0,0,0] ![0,0,1,0,0]
    have hx2 : x 2 = 0 := by simpa [Ω,hy0] using h ![0,0,0,0,0] ![0,0,0,1,0]
    have hx4 : x 4 = 0 := by simpa [Ω,hy4] using h ![0,0,0,1,0] ![0,0,0,0,0]
    rcases hxy with hx|hy
    · apply hx
      funext j
      fin_cases j
      · exact hx0
      · exact hx1
      · exact hx2
      · exact hx3
      · exact hx4
    · apply hy
      funext j
      fin_cases j
      · exact hy0
      · exact hy1
      · exact hy2
      · exact hy3
      · exact hy4
  have he : e = 0 := by rw [←hpe,←hvz,mul_assoc,hze,mul_zero]
  have hf : b * pB = 0 := by
    rw [←hrec₀,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨hs,hr,hj⟩ := haux₀ j
    obtain ⟨x,rfl'⟩ := h₀ _ hs hr
    obtain ⟨y,w,hw⟩ := hdec₀ x (by by_contra hn; exact hc (hoff₀ x hn))
    have hkill : lift (a₀*w*d₁) = 0 := by
      rw [←(hzp w).2,←hvz,mul_assoc,(hzp w).1,mul_zero]
    have hx : aux₀ j*c₀ = a₀*y*d₀ + a₀*w*d₁ := by
      calc
        _ = a₀*(q₀*x*c₀) := by rw [rfl',←mul_assoc,←mul_assoc,haq]
        _ = _ := by rw [hw,mul_add,←mul_assoc,←mul_assoc]
    rw [←mul_assoc,←hj,hx,map_add,hkill,add_zero,hb,zero_mul]
  have hg : p*m = 0 := by
    apply hadj
    obtain ⟨k',hk⟩ := ht
    rw [hpm,←hrec,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨hs,hr,hj⟩ := haux j
    obtain ⟨x,hx⟩ := h₁ _ hs hr
    obtain ⟨y,hy⟩ := hdec x (by by_contra hn; exact hc (hoff x hn))
    have hz : c*aux j = y*(d*a) := by rw [hx,←mul_assoc,←mul_assoc,←hy,mul_assoc,mul_assoc,hqa,mul_assoc]
    have hm : tFix*op j*adj m = 0 := by rw [←hj,hz,map_mul,hda,he,mul_zero,mul_zero]
    rw [←hk]
    simp only [mul_assoc] at hm ⊢
    rw [hm,mul_zero,mul_zero]
  obtain ⟨f,hf⟩ := hfor hf
  obtain ⟨g,hg⟩ := hback hg
  exact ⟨hc,f,g,hf,hg,hin (by rw [hprod,hf,hg,hp,ho])⟩
