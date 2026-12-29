import Mathlib

private theorem flagDistrib (e h d : ℕ) (le : h ≤ d * e) :
    ∃ r : Fin e → ℕ, (∀ i, r i ≤ d) ∧ (∑ i, r i) = h := by
  induction e generalizing h with
  | zero =>
    rw [Nat.mul_zero] at le
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [Nat.eq_zero_of_le_zero le]⟩
  | succ e ih =>
    rw [Nat.mul_succ] at le
    obtain ⟨r,b,s⟩ := ih (h-d) (by omega)
    refine ⟨Fin.cons (min d h) r,?_,?_⟩
    · intro i;cases i using Fin.cases with
      | zero => exact min_le_left _ _
      | succ i => exact b i
    · simp [Fin.sum_univ_succ,s];omega

set_option maxHeartbeats 1250000 in
theorem Conjectures.LanglandsBridges.SecondaryFlagLatticeFactorization : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : Subring F) (p : F),
      p ≠ 0 → p ∈ O →
      let integral := fun x : F × F => x.1 ∈ O ∧ x.2 ∈ O
      let lattice := fun r : F => fun L : Set (F × F) =>
        ∃ a b c d : F, a*d-b*c = r ∧
          L = {x | ∃ i ∈ O, ∃ j ∈ O, x = (a*i+b*j,c*i+d*j)}
      let scale := fun (r s : F) (L : Set (F × F)) =>
        (fun x : F × F => (r*x.1,s*x.2)) '' L
      let std := {x : F × F | integral x}
      ∀ (conic : Bool) (d : ℕ), (d = 1 ∨ d = 2) → (conic = true → d = 2) →
        let a := fun x : F => if conic then x else 1
        let b := fun x : F => if conic then x else x^d
        let source := {L : Set (F × F) | lattice 1 L ∧
          (∀ x ∈ L, integral (b p*x.1,b p*x.2)) ∧
          (conic = false → ((0,1) : F × F) ∈ L)}
        let target := {L : Set (F × F) | lattice (p^d) L ∧ L ⊆ std}
        let down := fun x => scale (a x) (b x)
        let up := scale (a p)⁻¹ (b p)⁻¹
        Set.BijOn (down p) source target ∧
        Set.BijOn up target source ∧
        Set.LeftInvOn up (down p) source ∧
        Set.LeftInvOn (down p) up target ∧
        std ∈ source ∧
        down p std = {x | ∃ i ∈ O, ∃ j ∈ O, x = (a p*i,b p*j)} ∧
        (∀ v : F, (v ∈ O → v⁻¹ ∈ O → v ≠ 0 → ∀ L ∈ source,
          down (p*v) L =
            if conic then down p L else scale 1 (v^d) (down p L))) ∧
        ∀ (k : Type) [Field k] [Infinite k] (e h : ℕ), h ≤ d*e →
          ∃ (z : Fin e → k) (r : Fin e → ℕ), Function.Injective z ∧
            (∀ i, r i ≤ d) ∧ (∑ i, r i) = h ∧
            ∀ s : k,
              let f := fun i => (Polynomial.X : Polynomial k) - Polynomial.C (s*z i)
              let x := ∏ i, f i ^ r i
              let y := ∏ i, f i ^ (d-r i)
              x * y = (∏ i, f i)^d ∧
              (s = 0 → x = Polynomial.X^h ∧ y = Polynomial.X^(d*e-h)) ∧
              (s ≠ 0 → ∀ i j, (i ≠ j → IsCoprime (f i) (f j)))) := by
  classical
  intro F _ O p np hp integral lattice scale std conic d _ hd a b source target down up
  have aa : a p ≠ 0 := by cases conic <;> simp [a,np]
  have bb : b p ≠ 0 := by cases conic <;> simp [b,np]
  have bo : b p ∈ O := by
    cases conic
    · exact O.pow_mem hp d
    · exact hp
  have ab : a p*b p = p^d := by
    cases conic
    · simp [a,b]
    · rw [hd rfl];simp [a,b,pow_two]
  have scal (r s k l) (L : Set (F × F)) :
      scale r s (scale k l L) = scale (r*k) (s*l) L := by
    simp only [scale,Set.image_image,mul_assoc]
  have ident (L : Set (F × F)) : scale 1 1 L = L := by
    simp [scale]
  have sl (u v r) (L) (h : lattice r L) : lattice (u*v*r) (scale u v L) := by
    obtain ⟨A,B,C,D,det,rfl⟩ := h
    refine ⟨u*A,u*B,v*C,v*D,by rw [← det];ring,?_⟩
    ext z
    constructor
    · rintro ⟨x,⟨i,hi,j,hj,rfl⟩,rfl⟩
      exact ⟨i,hi,j,hj,by simp [mul_add,mul_assoc]⟩
    · rintro ⟨i,hi,j,hj,rfl⟩
      exact ⟨_,⟨i,hi,j,hj,rfl⟩,by simp [mul_add,mul_assoc]⟩
  have inv1 (L) : up (down p L) = L := by
    dsimp only [up,down]
    rw [scal,inv_mul_cancel₀ aa,inv_mul_cancel₀ bb,ident]
  have inv2 (L) : down p (up L) = L := by
    dsimp only [up,down]
    rw [scal,mul_inv_cancel₀ aa,mul_inv_cancel₀ bb,ident]
  have pr (L) (lat : lattice 1 L) (x y : F × F) (hx : x ∈ L) (hy : y ∈ L) :
      x.1*y.2-x.2*y.1 ∈ O := by
    obtain ⟨A,B,C,D,e,rfl⟩ := lat
    obtain ⟨i,hi,j,hj,rfl⟩ := hx
    obtain ⟨u,hu,v,hv,rfl⟩ := hy
    dsimp
    convert O.sub_mem (O.mul_mem hi hv) (O.mul_mem hj hu) using 1
    linear_combination (i*v-j*u)*e
  have dm : Set.MapsTo (down p) source target := by
    rintro L ⟨lat,integ,ex⟩
    refine ⟨by simpa only [ab,mul_one] using sl (a p) (b p) 1 L lat,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,(integ x hx).2⟩
    cases conic
    · simpa [a] using pr L lat x (0,1) hx (ex rfl)
    · exact (integ x hx).1
  have um : Set.MapsTo up target source := by
    rintro L ⟨lat,sub⟩
    refine ⟨?_,?_,?_⟩
    · have h := sl (a p)⁻¹ (b p)⁻¹ (p^d) L lat
      rw [← mul_inv,ab,inv_mul_cancel₀ (pow_ne_zero _ np)] at h
      exact h
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨h1,h2⟩ := sub hx
      refine ⟨?_,?_⟩
      · change b p * ((a p)⁻¹ * x.1) ∈ O
        cases conic
        · simpa [a] using O.mul_mem bo h1
        · simpa [b,a,← mul_assoc,np] using h1
      · change b p * ((b p)⁻¹ * x.2) ∈ O
        rwa [mul_inv_cancel_left₀ bb]
    · intro eq
      obtain ⟨A,B,C,D,e,rfl⟩ := lat
      have ma : (A,C) ∈ std := sub ⟨1,O.one_mem,0,O.zero_mem,by simp⟩
      have mb : (B,D) ∈ std := sub ⟨0,O.zero_mem,1,O.one_mem,by simp⟩
      refine ⟨(0,p^d),⟨-B,O.neg_mem mb.1,A,ma.1,?_⟩,?_⟩
      · rw [← e];congr 1 <;> ring
      · simp [a,b,eq,np]
  have st : std ∈ source := by
    refine ⟨⟨1,0,0,1,by simp,?_⟩,fun x hx => ⟨O.mul_mem bo hx.1,O.mul_mem bo hx.2⟩,
      fun _ => ⟨O.zero_mem,O.one_mem⟩⟩
    ext x
    constructor
    · exact fun hx => ⟨x.1,hx.1,x.2,hx.2,by simp⟩
    · rintro ⟨i,hi,j,hj,rfl⟩
      simpa [std,integral] using And.intro hi hj
  refine ⟨⟨dm,Function.LeftInverse.injective inv1 |>.injOn,
      fun L h => ⟨_,um h,inv2 L⟩⟩,
    ⟨um,Function.LeftInverse.injective inv2 |>.injOn,fun L h => ⟨_,dm h,inv1 L⟩⟩,
    fun _ _ => inv1 _,fun _ _ => inv2 _,st,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.1,hx.1,x.2,hx.2,rfl⟩
    · rintro ⟨i,hi,j,hj,rfl⟩;exact ⟨(i,j),⟨hi,hj⟩,rfl⟩
  · intro v hv hvi vn L hl
    cases conic
    · simp [down,a,b,scal,mul_pow,mul_comm (v^d)]
    · have cl (r) (hr : r ∈ O) (x : F × F) (hx : x ∈ L) : (r*x.1,r*x.2) ∈ L := by
        obtain ⟨A,B,C,D,_,e⟩ := hl.1
        rw [e] at hx ⊢
        obtain ⟨i,hi,j,hj,rfl⟩ := hx
        exact ⟨r*i,O.mul_mem hr hi,r*j,O.mul_mem hr hj,by dsimp;congr 1 <;> ring⟩
      have sc : scale v v L = L := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩;exact cl v hv y hy
        · intro h;exact ⟨_,cl _ hvi x h,by simp [vn]⟩
      simpa [a,b,down,sc] using (scal p p v v L).symm
  · intro k _ _ e h le
    obtain ⟨r,hr,hs⟩ := flagDistrib e h d le
    let z := fun i : Fin e => Infinite.natEmbedding k i.val
    have inj : Function.Injective z := (Infinite.natEmbedding k).injective.comp Fin.val_injective
    refine ⟨z,r,inj,hr,hs,?_⟩
    intro s f x y
    refine ⟨?_,?_,?_⟩
    · dsimp only [x,y]
      rw [← Finset.prod_mul_distrib,← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [← pow_add,Nat.add_sub_of_le (hr i)]
    · rintro rfl
      have rem : (∑ i, (d-r i)) = d*e-h := by
        rw [Finset.sum_tsub_distrib _ (fun i _ => hr i),hs,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
      simp [x,y,f,Finset.prod_pow_eq_pow_sum,hs,rem]
    · intro sn i j ij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (fun eq => ij (inj (mul_left_cancel₀ sn eq)))).isUnit
