import Mathlib

set_option maxHeartbeats 1710000 in
theorem Conjectures.LanglandsBridges.DanusSimultaneousCoindVector : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        ∀ i, ∑ l, w i l • R (g i l) s = c i • s) := by
  classical
  intro G V I _ _ _ P J H τ v n g w c R hv hfix hd0 hnorm hg hper hval0
  let D (x : G) := ∃ p : P, p.val⁻¹ * x ∈ J
  let f (x : G) : V := if h : D x then τ h.choose v else 0
  have fe (x : G) (a : P) (ha : a.val⁻¹ * x ∈ J) : f x = τ a v := by
    have h : D x := ⟨a,ha⟩
    unfold f
    rw [dif_pos h]
    have hh : (a⁻¹ * h.choose : P).val ∈ J := by
      have u := J.mul_mem ha (J.inv_mem h.choose_spec)
      simpa [mul_assoc] using u
    calc
      _ = τ (a*(a⁻¹*h.choose)) v := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul,mul_apply_eq_comp,hfix _ hh]
  have fz (x : G) (h : ¬ D x) : f x = 0 := dif_neg h
  have law (a : P) (x : G) : f (a.val*x) = τ a (f x) := by
    by_cases h : D x
    · obtain ⟨b,hb⟩ := h
      rw [fe x b hb,fe _ (a*b) (by simpa [mul_assoc] using hb),map_mul,mul_apply_eq_comp]
    · have h' : ¬ D (a.val*x) := by
        rintro ⟨b,hb⟩
        exact h ⟨a⁻¹*b,by simpa [mul_assoc] using hb⟩
      rw [fz _ h',fz _ h,map_zero]
  let s : Representation.coindV P.subtype τ := ⟨f,law⟩
  have so : s.val 1 = v := by
    change f 1 = _
    rw [fe 1 1 (by simp),map_one,one_apply_eq_self]
  have hs (j : G) (hj : j ∈ J) : R j s = s := by
    apply Subtype.ext
    funext x
    change f (x*j) = f x
    by_cases h : D x
    · obtain ⟨b,hb⟩ := h
      rw [fe x b hb,fe _ b (by rw [← mul_assoc];exact J.mul_mem hb hj)]
    · have h' : ¬ D (x*j) := by
        rintro ⟨b,hb⟩
        exact h ⟨b,by simpa [mul_assoc] using J.mul_mem hb (J.inv_mem hj)⟩
      rw [fz _ h',fz _ h]
  have hsup (x : G) (h : s.val x ≠ 0) : ∃ a : P, ∃ j : J, x = a.val*j.val := by
    obtain ⟨a,ha⟩ : D x := by by_contra h';exact h (fz _ h')
    exact ⟨a,⟨_,ha⟩,(mul_inv_cancel_left _ _).symm⟩
  refine ⟨s,so,fun h => hv (so.symm.trans (by rw [h];rfl)),hs,hsup,?_⟩
  have hd (i : I) (l : Fin (n i)) (j) (hj : j ∈ J) : ∃ a : P, ∃ k : J, j * (g i l)⁻¹ = a.val * k.val := by
    obtain ⟨a,k,he⟩ := hd0 i _ (hnorm i _ hj _ ((H i).inv_mem (hg i l)))
    exact ⟨a,k * ⟨j,hj⟩,by change _ = a.val*(k.val*j);rw [← mul_assoc,← he,inv_mul_cancel_right]⟩
  have ex (i : I) (l : Fin (n i)) : D (g i l) := by
    obtain ⟨a,j,he⟩ := hd0 i _ (hg i l)
    exact ⟨a,by rw [he,inv_mul_cancel_left]; exact j.property⟩
  choose p hp using ex
  have hval (i : I) : ∑ l, w i l • τ (p i l) (s.val 1) = c i • s.val 1 := by
    rw [so]; exact hval0 i _ (hp i)
  intro i
  let t := ∑ l, w i l • R (g i l) s
  have jfix (j : G) (hj : j ∈ J) : R j t = t := by
    obtain ⟨σ,hσ⟩ := hper i j hj
    unfold t
    rw [map_sum, ← Equiv.sum_comp σ (fun l => w i l • R (g i l) s)]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨hw,h⟩ := hσ l
    rw [hw,map_smul]
    congr 1
    calc
      _ = R (g i (σ l)) (R ((g i (σ l))⁻¹ * j * g i l) s) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        rw [← mul_assoc, mul_inv_cancel_left]
      _ = _ := by rw [hs _ h]
  have sx (j : G) (hj : j ∈ J) (x : G) : s.val (x*j) = s.val x :=
    congrArg (fun z => z.val x) (hs _ hj)
  have te (x : G) : t.val x = ∑ l, w i l • s.val (x * g i l) := by
    unfold t
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  have val : t.val 1 = c i • s.val 1 := by
    rw [te, ← hval i]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := sx _ (hp i l) (p i l).val
    rw [mul_inv_cancel_left] at h
    have hh : s.val ((p i l).val * 1) = τ (p i l) (s.val 1) := s.property _ _
    rw [mul_one] at hh
    rw [one_mul,h,hh]
  apply Subtype.ext
  funext x
  change t.val x = c i • s.val x
  by_cases hx : ∃ a : P, ∃ j : J, x = a.val * j.val
  · obtain ⟨a,j,rfl⟩ := hx
    have ht : t.val (a.val*j.val) = t.val a.val :=
      congrArg (fun z => z.val a.val) (jfix _ j.property)
    rw [ht,sx _ j.property,← mul_one a.val]
    change t.val (P.subtype a * 1) = c i • s.val (P.subtype a * 1)
    rw [t.property a 1,s.property a 1,val,map_smul]
  · have h0 := not_ne_iff.mp (mt (hsup x) hx)
    rw [h0,smul_zero,te]
    refine Finset.sum_eq_zero fun l _ => ?_
    suffices s.val (x*g i l) = 0 by simp [this]
    by_contra h
    obtain ⟨a,j,hj⟩ := hsup _ h
    obtain ⟨b,k,hk⟩ := hd i l j j.property
    apply hx
    refine ⟨a*b,k,?_⟩
    change x = a.val*b.val*k.val
    rw [mul_assoc,← hk,← mul_assoc,← hj,mul_inv_cancel_right]
