import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.SingleRootCubicPreparation : (by
  classical
  exact
    ∀ (R S k : Type) [CommRing R] [CommRing S] [Algebra R S]
      [Field k] [CharP k 2] (σ : R →+* k) (D : Fin 2 → R →+ k)
      (t g₀ : R) (x G : S) (basis : Module.Basis (Fin 3) R S),
      let a := algebraMap R S
      let vec := fun (v : S) (i : Fin 3) => σ (basis.repr v i)
      let M := Matrix.of (fun i j : Fin 3 => vec (x ^ j.val) i)
      (∀ r : R, (IsUnit r ↔ σ r ≠ 0)) →
      (∀ i u v, D i (u*v) = σ u * D i v + σ v * D i u) →
      σ t = 0 → D 0 t = 1 → D 1 t = 0 → D 1 g₀ ≠ 0 →
      x * G = a t → G - a g₀ ∈ Ideal.span ({x} : Set S) →
      (∀ r : R, (a r ∈ Ideal.span ({x} : Set S) →
        r ∈ Ideal.span ({t} : Set R))) →
      M.det ≠ 0 →
      (∃ u : k, u ≠ 0 ∧ ∀ i, vec G i = u * vec (x^2) i) →
      ∃ c A B : R,
        σ c = 0 ∧ σ A = 0 ∧ σ B = 0 ∧
        D 0 A * D 1 B - D 1 A * D 0 B ≠ 0 ∧
        let y := x + a c
        y^3 + a A * y + a B = 0 ∧
        ∀ z : S, ∃! w : Fin 3 → R, z = ∑ i, a (w i) * y ^ i.val) := by
  classical
  intro R S k _ _ _ _ _ σ D t g₀ x G basis a vec M hu hD ht h0 h1 hg hx hG hdiv hM hvec
  have vadd (z y : S) (i) : vec (z+y) i = vec z i + vec y i := by
    simp [vec]
  have vmul (s : R) (z : S) (i) : vec (a s * z) i = σ s * vec z i := by
    change vec (algebraMap R S s * z) i = _
    rw [←Algebra.smul_def]
    simp [vec]
  have base (y : S) (hy : ∀ i (j : Fin 3), vec (y^j.val) i = vec (x^j.val) i) :
      ∀ z : S, ∃! w : Fin 3 → R, z = ∑ i, a (w i) * y ^ i.val := by
    let v := fun i : Fin 3 => y ^ i.val
    have hd : IsUnit (basis.det v) := by
      rw [hu,basis.det_apply,RingHom.map_det]
      have hm : σ.mapMatrix (basis.toMatrix v) = M := by
        ext i j
        change σ (basis.toMatrix v i j) = vec (x^j.val) i
        rw [Module.Basis.toMatrix_apply]
        exact hy i j
      rwa [hm]
    obtain ⟨hi,hs⟩ := basis.is_basis_iff_det.mpr hd
    let b := Module.Basis.mk hi hs.ge
    have hh (w : Fin 3 → R) : b.equivFun.symm w = ∑ i, a (w i) * y ^ i.val := by
      rw [Module.Basis.equivFun_symm_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def]
      simp [b,Module.Basis.mk_apply,v,a]
    intro z
    refine ⟨b.equivFun z,by dsimp only;rw [←hh,LinearEquiv.symm_apply_apply],?_⟩
    intro w hw
    apply b.equivFun.symm.injective
    rw [hh,←hw,LinearEquiv.symm_apply_apply]
  obtain ⟨w,hw,_⟩ := base x (fun _ _ => rfl) G
  rw [Fin.sum_univ_three] at hw
  have hform : G = a (w 0) + a (w 1)*x + a (w 2)*x^2 := by simpa using hw
  obtain ⟨u,hu',hv⟩ := hvec
  have hs : (fun j => σ (w j)) = (![0,0,u] : Fin 3 → k) := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det M |>.mpr
      (isUnit_iff_ne_zero.mpr hM)))
    ext i
    have hv' := hv i
    rw [hw] at hv'
    simp only [vadd,vmul] at hv'
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,M,mul_comm]
    simpa [mul_comm] using hv'
  have sw₀ : σ (w 0) = 0 := congrFun hs 0
  have sw₁ : σ (w 1) = 0 := congrFun hs 1
  have sw₂ : σ (w 2) ≠ 0 := by rw [congrFun hs 2];exact hu'
  obtain ⟨d,hd⟩ := ((hu _).mpr sw₂).exists_right_inv
  have sd : σ d ≠ 0 := by
    intro e
    have h := congrArg σ hd
    rw [map_mul,e,mul_zero,map_one] at h
    exact zero_ne_one h
  have h₃ : IsUnit (3:R) := by
    rw [hu]
    have h₂ : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [show (3:R)=2+1 by norm_num,map_add,map_one,map_ofNat,h₂,zero_add]
    exact one_ne_zero
  obtain ⟨d₃,hd₃⟩ := h₃.exists_right_inv
  let c := d₃ * (d*w 1)
  have hc : 3*c = d*w 1 := by unfold c;rw [←mul_assoc,hd₃,one_mul]
  have sc : σ c = 0 := by simp [c,sw₁]
  let A := d*w 0 - 3*(c*c)
  let B := -(d*t) - c*(c*c) - A*c
  have sA : σ A = 0 := by simp [A,sc,sw₀]
  have sB : σ B = 0 := by simp [B,sc,ht]
  have ht' : t ∣ w 0 - g₀ := by
    apply Ideal.mem_span_singleton.mp
    apply hdiv
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hG
    refine ⟨r-a (w 1)-a (w 2)*x,?_⟩
    rw [map_sub]
    rw [hform] at hr
    linear_combination hr
  obtain ⟨r,hr⟩ := ht'
  have hw₀ : D 1 (w 0) = D 1 g₀ := by
    rw [←sub_eq_zero,←map_sub,hr,hD,ht,h1]
    ring
  have dcc (i) : D i (c*c) = 0 := by rw [hD,sc];ring
  have dA : D 1 A = σ d * D 1 g₀ := by
    unfold A
    rw [map_sub,hD,hD 1 3,hw₀,sw₀,dcc,map_mul,sc]
    ring
  have dB (i) : D i B = -(σ d * D i t) := by
    unfold B
    rw [map_sub,map_sub,map_neg,hD,hD i c,hD i A,ht,sc,sA,map_mul σ c c,sc]
    ring
  refine ⟨c,A,B,sc,sA,sB,?_,?_,?_⟩
  · rw [dB,dB,h1,h0,dA]
    simpa using mul_ne_zero (mul_ne_zero sd hg) sd
  · have hr : x^3 + a (d*w 1)*x^2 + a (d*w 0)*x - a (d*t) = 0 := by
      have he : a d * a (w 2) = 1 := by rw [←map_mul,mul_comm,hd,map_one]
      rw [hform] at hx
      rw [map_mul,map_mul,map_mul]
      linear_combination a d * hx - x^3 * he
    change (x + a c)^3 + a A * (x + a c) + a B = 0
    rw [←hc,map_mul,map_ofNat] at hr
    unfold B A
    simp only [map_sub,map_mul,map_neg,map_ofNat]
    simp only [map_mul] at hr
    linear_combination hr
  · apply base
    intro i j
    fin_cases j
    · simp
    · simp only [Fin.isValue,Fin.mk_one,Fin.val_one,pow_one]
      have hz : vec (a c) i = 0 := by simpa [sc] using vmul c 1 i
      rw [vadd,hz,add_zero]
    · change vec ((x+a c)^2) i = vec (x^2) i
      rw [show (x+a c)^2=x^2+a c*(2*x+a c) by ring,vadd,vmul,sc,zero_mul,add_zero]
