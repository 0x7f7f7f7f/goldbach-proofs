import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.OppositeAxisAdditiveProjection : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [CharP k 2] [Field E] [CharZero E]
      (m : ℕ), 0 < m →
      let I := Fin m
      let V := I → k
      (∀ (T : Type) [CommRing T] [Algebra k T] (r : I → T),
        let R := MvPolynomial I T
        let X : I → R := MvPolynomial.X
        let J : Ideal R := Ideal.span (Set.range (fun i : I =>
          (X i)^3 + (MvPolynomial.C (r i) : R) * X i))
        Submodule.span T (Set.range (fun a : I → Fin 3 =>
          Ideal.Quotient.mk J (∏ i, X i ^ (a i).val))) = ⊤) ∧
      ∀ (A B : Type) [Ring A] [Ring B] (c : E) (obj : Type)
        (U W : Type) (liftIn : U → A) (liftOut : W → A)
        (j u v source target target' : A) (θ : U → W → B)
        (d : obj → ℕ) (ev : ∀ x, B →+* Matrix (Fin (d x)) (Fin (d x)) E),
        c ≠ 0 →
        (∀ b : B, (∀ x, IsUnit (ev x b)) → IsUnit b) →
        (u*j = 0 → ∃ f, liftIn f = u) →
        (v*source = 0 → ∃ g, liftOut g = v) →
        (∃ b d b' d' : A, u*j = b * target * d ∧ v*source = b' * target' * d') →
        ((target ≠ 0 ∨ target' ≠ 0) →
          ∃ (a b : V) (i : I) (x y : Fin 5 → k) (w : k),
            a i * b i ≠ 0 ∧ (x ≠ 0 ∨ y ≠ 0) ∧
            ∀ z t : Fin 5 → k,
              x 0*t 1 + z 0*y 1 + x 1*t 2 + z 1*y 2 + x 2*t 3 + z 2*y 3 +
              x 3*(t 4+z 4) + z 3*(y 4+x 4) +
              y 0*((b i/(a i)^2)*t 4+w*t 1) + t 0*((b i/(a i)^2)*y 4+w*y 1) = 0) →
        let Word := fun r : ℕ => Fin r → Bool
        let H := fun x => Fin (d x) → E
        let add := fun {r : ℕ} (w : Word r) (b : Bool) => (fun i : Fin (r+1) => if h : i.val < r then w ⟨i.val,h⟩ else b)
        let count := fun w : Word m => (Finset.univ.filter (fun i => w i = true)).card
        (∀ f g, liftIn f = u → liftOut g = v →
          ∀ x, ∃ (D : ∀ r : ℕ, Word r → Module.End E (H x))
            (pull : H x →ₗ[E] (Word m → H x)) (tr : (Word m → H x) →ₗ[E] H x),
            (∀ w : Word 0, D 0 w = 1) ∧
            (∀ r : ℕ, r < m → ∀ w : Word r,
              (2 : E) • D (r+1) (add w true) + D (r+1) (add w false) = c • D r w) ∧
            (∀ y w, pull y w = ((2 : E)^count w) • y) ∧
            (∀ w y, tr (Pi.single w y) = D m w y) ∧
            (∀ y, (ev x (θ f g)).mulVec y = tr (pull y))) →
        ∃ (f : U) (g : W) (inv : B),
          liftIn f = u ∧ liftOut g = v ∧
          inv * θ f g = 1 ∧ θ f g * inv = 1 ∧
          ∀ (C S : Type) [Ring C] [Ring S] (pull : B → S)
            (bang star : C → S) (τ : S) (e f' p a h : C) (unit tr : S),
            (∀ x y, pull (x*y) = pull x * pull y) →
            (∀ x y, bang (x*y) = bang x * bang y ∧ star (x*y) = star x * star y) →
            (∀ x, τ * bang x = star x * τ) →
            f' * e = f' → τ * bang e = star e → star e * unit = unit →
            p*a = f' →
            tr * star (h*f') * unit = pull (θ f g) →
            (pull inv * tr) * star h * τ * bang p * bang a * unit = pull 1) := by
  classical
  intro k E _ _ _ _ m hm I V
  constructor
  · intro T _ _ r R X J
    let f : R →ₐ[T] R ⧸ J := Ideal.Quotient.mkₐ T J
    let z := fun i => f (X i)
    let gen := fun a : I → Fin 3 => ∏ i, z i ^ (a i).val
    let S := Submodule.span T (Set.range gen)
    have hz (i : I) : z i ^ 3 = (-r i) • z i := by
      have he : f (X i ^ 3 + MvPolynomial.C (r i) * X i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      rw [map_add,map_pow,map_mul,← MvPolynomial.algebraMap_eq,AlgHom.commutes] at he
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at he
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left he
    have one : (1 : R ⧸ J) ∈ S := by
      have h : gen 0 ∈ S := Submodule.subset_span (Set.mem_range_self _)
      simpa [gen] using h
    have step (i : I) (y : R ⧸ J) (hy : y ∈ S) : y * z i ∈ S := by
      induction hy using Submodule.span_induction with
      | zero => simp
      | add x y hx hy ih jh => rw [add_mul];exact S.add_mem ih jh
      | smul a x hx ih => rw [smul_mul_assoc];exact S.smul_mem a ih
      | mem v hv =>
        obtain ⟨a,rfl⟩ := hv
        let u := ∏ j ∈ Finset.univ.erase i, z j ^ (a j).val
        have ha (b : Fin 3) : z i ^ b.val * u ∈ S := by
          have hb : gen (Function.update a i b) ∈ S := Submodule.subset_span (Set.mem_range_self _)
          unfold gen at hb
          rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self] at hb
          convert hb using 1
          congr 1
          exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
        unfold gen
        rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_right_comm,←pow_succ]
        change z i ^ ((a i).val+1) * u ∈ S
        by_cases h : (a i).val+1 < 3
        · exact ha ⟨_,h⟩
        · rw [show (a i).val+1 = 3 by omega,hz,smul_mul_assoc]
          exact S.smul_mem _ (by simpa using ha 1)
    have hall (p : R) : f p ∈ S := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
        rw [Algebra.algebraMap_eq_smul_one];exact S.smul_mem a one
      | add p q hp hq => rw [map_add];exact S.add_mem hp hq
      | mul_X p i hp => rw [map_mul];exact step i _ hp
    change Submodule.span T (Set.range fun a : I → Fin 3 => f (∏ i, X i ^ (a i).val)) = ⊤
    simp_rw [map_prod, map_pow]
    refine top_unique fun x _ => ?_
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall p
  intro A B _ _ c obj U W liftIn liftOut j u v source target target' θ d ev
    hc reflect hin hout fact witness Word H add count data
  have hn : ¬ (target ≠ 0 ∨ target' ≠ 0) := by
    intro h
    obtain ⟨a,b,i,x,y,w,hab,hxy,hw⟩ := witness h
    have hr : b i/(a i)^2 ≠ 0 := div_ne_zero (right_ne_zero_of_mul hab)
      (pow_ne_zero _ (left_ne_zero_of_mul hab))
    have x3 : x 3 = 0 := by simpa using hw ![0,0,0,0,1] 0
    have y0 : y 0 = 0 := by
      exact (mul_eq_zero.mp (show y 0 * (b i/(a i)^2) = 0 by
        simpa [x3] using hw 0 ![0,0,0,0,1])).resolve_right hr
    have x0 : x 0 = 0 := by simpa [y0] using hw 0 ![0,1,0,0,0]
    have x1 : x 1 = 0 := by simpa using hw 0 ![0,0,1,0,0]
    have x2 : x 2 = 0 := by simpa using hw 0 ![0,0,0,1,0]
    have y1 : y 1 = 0 := by simpa using hw ![1,0,0,0,0] 0
    have y2 : y 2 = 0 := by simpa using hw ![0,1,0,0,0] 0
    have y3 : y 3 = 0 := by simpa using hw ![0,0,1,0,0] 0
    have y4 : y 4 = 0 := by
      exact (mul_eq_zero.mp (show b i/(a i)^2 * y 4 = 0 by
        simpa [y1] using hw 0 ![1,0,0,0,0])).resolve_left hr
    have x4 : x 4 = 0 := by simpa [y4] using hw ![0,0,0,1,0] 0
    rcases hxy with h|h
    · apply h;ext j;fin_cases j <;> simp_all only [Pi.zero_apply] <;> assumption
    · apply h;ext j;fin_cases j <;> simp_all only [Pi.zero_apply] <;> assumption
  obtain ⟨ht,ht'⟩ := not_or.mp hn
  obtain ⟨l,r,l',r',hu,hv⟩ := fact
  obtain ⟨f,hf⟩ := hin (by simpa [not_not.mp ht] using hu)
  obtain ⟨g,hg⟩ := hout (by simpa [not_not.mp ht'] using hv)
  have unit : IsUnit (θ f g) := by
    apply reflect
    intro x
    obtain ⟨D,pull,tr,hD,hstep,hpull,htr,hM⟩ := data f g hf hg x
    let wt := fun {r} (w : Word r) => (Finset.univ.filter (fun i => w i = true)).card
    have hw {r : ℕ} (w : Word r) (b : Bool) :
        wt (add w b) = wt w + if b then 1 else 0 := by
      unfold wt
      rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_castSucc]
      simp [add,Fin.castSucc,Fin.last]
    have hsum (y : H x) (r : ℕ) (hr : r ≤ m) :
        ∑ w : Word r, (2:E)^wt w • D r w y = c^r • y := by
      induction r with
      | zero =>
        letI : Unique (Word 0) := inferInstanceAs (Unique (Fin 0 → Bool))
        rw [Fintype.sum_unique,hD]
        simp [wt]
      | succ r ih =>
        let e : Bool × Word r ≃ Word (r+1) := Fin.snocEquiv (fun _ => Bool)
        have he (b) (w : Word r) : e (b,w) = add w b := by
          change Fin.snoc (α:=fun _ : Fin (r+1) => Bool) w b = add w b
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last];simp [add]
          · rw [Fin.snoc_castSucc];simp [add]
        rw [←Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_comm]
        calc
          _ = ∑ w : Word r, c • ((2:E)^wt w • D r w y) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [Fintype.sum_bool,he,he,hw,hw]
            simp only [↓reduceIte,Bool.false_eq_true,add_zero,pow_succ,mul_smul]
            have hd := DFunLike.congr_fun (hstep r hr w) y
            simp only [LinearMap.add_apply,LinearMap.smul_apply] at hd
            rw [←smul_add,hd,smul_comm]
          _ = _ := by rw [←Finset.smul_sum,ih (by omega),pow_succ',mul_smul]
    have happ (y : H x) : (ev x (θ f g)).mulVec y = c^m • y := by
      have hs : pull y = ∑ w : Word m, Pi.single w (pull y w) := by
        ext1 w
        rw [Finset.sum_apply]
        exact (Fintype.sum_pi_single w (pull y)).symm
      rw [hM,hs,map_sum,←hsum y m le_rfl]
      apply Finset.sum_congr rfl
      intro w _
      rw [htr,hpull,map_smul]
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro y z h
    rw [happ,happ] at h
    exact smul_right_injective (H x) (pow_ne_zero m hc) h
  refine ⟨f,g,↑unit.unit⁻¹,hf,hg,unit.val_inv_mul,unit.mul_val_inv,?_⟩
  intro C S _ _ pull bang star τ e f' p a h u₀ tr hm₁ hm₂ hτ he he' hu₀ hpa htr
  have hz : τ * bang f' = star f' := by
    calc
      _ = τ * bang (f' * e) := by rw [he]
      _ = star f' * star e := by rw [(hm₂ f' e).1,←mul_assoc,hτ,mul_assoc,he']
      _ = star f' := by rw [←(hm₂ f' e).2,he]
  rw [mul_assoc _ (bang p),←(hm₂ p a).1,hpa,mul_assoc _ τ,hz,
      mul_assoc _ (star h),←(hm₂ h f').2]
  rw [mul_assoc (pull _) tr, mul_assoc (pull _),htr,←hm₁,unit.val_inv_mul]
