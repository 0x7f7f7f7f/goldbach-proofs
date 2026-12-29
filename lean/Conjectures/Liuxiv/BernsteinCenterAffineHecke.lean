import Mathlib


namespace RankHecke

abbrev P := Polynomial ℂ
abbrev M := Matrix (Fin 2) (Fin 2) P
noncomputable def xM : M := !![0, -1; 1, Polynomial.X]
noncomputable def yM : M := !![Polynomial.X, 1; -1, 0]
noncomputable def tM (q : ℂ) : M := !![Polynomial.C q, Polynomial.C q * Polynomial.X; 0, -1]
noncomputable def H (q : ℂ) := Algebra.adjoin ℂ ({xM,yM,tM q} : Set M)
noncomputable def F (q : ℂ) (a : Fin 4 → P) : M :=
  ∑ i : Fin 4, a i • (![1,xM,tM q,xM*tM q] i)
noncomputable def nf {R : Type} [Ring R] [Algebra ℂ R] (x y u : R) (a : Fin 4 → P) : R :=
  ∑ i : Fin 4, Polynomial.aeval (x+y) (a i) * (![1,x,u,x*u] i)


def normRep {R : Type} [Ring R] [Algebra ℂ R] (x y u b : R) : Prop :=
  ∃ c : Fin 4 → P, nf x y u c = b

variable {R : Type} [Ring R] [Algebra ℂ R] {x y u a b : R}

theorem normAdd (ha : normRep x y u a) (hb : normRep x y u b) :
    normRep x y u (a + b) := by
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hb
  exact ⟨fun i => c i + d i, by simp only [nf,map_add,add_mul,Finset.sum_add_distrib]⟩

theorem normSub (ha : normRep x y u a) (hb : normRep x y u b) :
    normRep x y u (a - b) := by
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hb
  exact ⟨fun i => c i - d i, by simp only [nf,map_sub,sub_mul,Finset.sum_sub_distrib]⟩

theorem normPoly (p : P) (ha : normRep x y u a) :
    normRep x y u (Polynomial.aeval (x+y) p * a) := by
  obtain ⟨c,rfl⟩ := ha
  exact ⟨fun i => p * c i, by simp only [nf,map_mul,Finset.mul_sum,mul_assoc]⟩

theorem normScale (r : ℂ) (ha : normRep x y u a) : normRep x y u (r • a) := by
  rw [Algebra.smul_def]
  simpa only [Polynomial.aeval_C] using normPoly (Polynomial.C r) ha

theorem normShift (ha : normRep x y u a) : normRep x y u ((x+y)*a) := by
  simpa only [Polynomial.aeval_X] using normPoly Polynomial.X ha

theorem normRight (h₁ : normRep x y u b) (h₂ : normRep x y u (x*b))
    (h₃ : normRep x y u (u*b)) (h₄ : normRep x y u (x*u*b)) (ha : normRep x y u a) :
    normRep x y u (a*b) := by
  obtain ⟨c,rfl⟩ := ha
  have h := normAdd (normAdd (normAdd (normPoly (c 0) h₁)
    (normPoly (c 1) h₂)) (normPoly (c 2) h₃)) (normPoly (c 3) h₄)
  simpa [nf, Fin.sum_univ_four, add_mul, mul_assoc] using h

theorem normal (q : ℂ) (R : Type) [Ring R] [Algebra ℂ R] (x y u : R)
    (hxy : x*y=1) (hyx : y*x=1) (hu : u^2=(q-1) • u + q • (1:R))
    (hux : u*x-y*u=(q-1) • x) (b:R) (hb : b ∈ Algebra.adjoin ℂ ({x,y,u} : Set R)) :
    ∃ c : Fin 4 → P, nf x y u c = b := by
  have h1 : normRep x y u 1 :=
    ⟨![1,0,0,0],by simp [nf,Fin.sum_univ_four]⟩
  have hx : normRep x y u x :=
    ⟨![0,1,0,0],by simp [nf,Fin.sum_univ_four]⟩
  have ht : normRep x y u u :=
    ⟨![0,0,1,0],by simp [nf,Fin.sum_univ_four]⟩
  have hxt : normRep x y u (x*u) :=
    ⟨![0,0,0,1],by simp [nf,Fin.sum_univ_four]⟩
  have hy : normRep x y u y := by
    simpa using normSub (normShift h1) hx
  have hxx : normRep x y u (x*x) := by
    simpa only [add_mul,hyx,add_sub_cancel_right] using normSub (normShift hx) h1
  have hyt : normRep x y u (y*u) := by
    simpa only [add_mul,add_sub_cancel_left] using normSub (normShift ht) hxt
  have htx : normRep x y u (u*x) := by
    rw [sub_eq_iff_eq_add.mp hux]
    exact normAdd (normScale _ hx) hyt
  have eqx : x*u*x = (q-1) • (x*x) + u := by
    rw [mul_assoc, sub_eq_iff_eq_add.mp hux, mul_add,mul_smul_comm,← mul_assoc x y u,hxy,one_mul]
  have hxtx : normRep x y u (x*u*x) := by
    rw [eqx]
    exact normAdd (normScale _ hxx) ht
  have eqy : u*y = x*u - (q-1) • x := by
    have he := congrArg (fun z => z*y) eqx
    change x*u*x*y = ((q-1) • (x*x) + u)*y at he
    rw [mul_assoc (x*u) x y, hxy, mul_one, add_mul, smul_mul_assoc,
      mul_assoc x x y,hxy,mul_one] at he
    rw [he,add_sub_cancel_left]
  have hty : normRep x y u (u*y) := by
    rw [eqy]
    exact normSub hxt (normScale _ hx)
  have hxty : normRep x y u (x*u*y) := by
    rw [mul_assoc, eqy, mul_sub,mul_smul_comm]
    refine normSub ?_ (normScale _ hxx)
    have he : x*(x*u) = (x+y)*(x*u) - u := by
      rw [add_mul,← mul_assoc y x u,hyx,one_mul,add_sub_cancel_right]
    rw [he]
    exact normSub (normShift hxt) ht
  have htt : normRep x y u (u*u) := by
    rw [← pow_two,hu]
    exact normAdd (normScale _ ht) (normScale _ h1)
  have hxtt : normRep x y u (x*u*u) := by
    rw [mul_assoc, ← pow_two,hu,mul_add,mul_smul_comm,mul_smul_comm,mul_one]
    exact normAdd (normScale _ hxt) (normScale _ hx)
  have stable : ∀ a : R, normRep x y u a → normRep x y u (a*b) := by
    refine Algebra.adjoin_induction
      (p := fun z _ => ∀ a : R, normRep x y u a → normRep x y u (a*z)) ?_ ?_ ?_ ?_ hb
    · intro z hz a ha
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact normRight hx hxx htx hxtx ha
      · exact normRight hy (hxy.symm ▸ h1) hty hxty ha
      · exact normRight ht hxt htt hxtt ha
    · intro r a ha
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact normScale r ha
    · intro z v _ _ hz hv a ha
      rw [mul_add]
      exact normAdd (hz a ha) (hv a ha)
    · intro z v _ _ hz hv a ha
      rw [← mul_assoc]
      exact hv _ (hz a ha)
  simpa only [one_mul, normRep] using stable 1 h1



theorem graphNF {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x y u : A) (a : Fin 4 → P) :
    f (nf x y u a) = nf (f x) (f y) (f u) a := by
  unfold nf
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← Polynomial.aeval_algHom_apply, map_add]
  congr 1
  fin_cases i <;> simp

theorem graph (q : ℂ) (hinj : Function.Injective (nf xM yM (tM q)))
    (R : Type) [Ring R] [Algebra ℂ R] (x y u : R)
    (hn : ∀ b ∈ Algebra.adjoin ℂ ({(xM,x),(yM,y),(tM q,u)} : Set (M × R)),
      ∃ a : Fin 4 → P, nf (xM,x) (yM,y) (tM q,u) a = b) :
    ∃! φ : H q →ₐ[ℂ] R, ∀ A : H q,
      (A.val = xM → φ A = x) ∧ (A.val = yM → φ A = y) ∧ (A.val = tM q → φ A = u) := by
  let D := Algebra.adjoin ℂ ({(xM,x),(yM,y),(tM q,u)} : Set (M × R))
  let p := AlgHom.fst ℂ M R
  have hp : D.map p = H q := by
    unfold D H
    rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  let f := (p.comp D.val).codRestrict (H q) (fun z => by
    rw [← hp]
    exact Subalgebra.mem_map.mpr ⟨z.val, z.property, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro z w he
      have eq : p z.val = p w.val := congrArg Subtype.val he
      obtain ⟨a, ha⟩ := hn z.val z.property
      obtain ⟨b, hb⟩ := hn w.val w.property
      rw [← ha, ← hb, graphNF, graphNF] at eq
      have h := hinj (a₁ := a) (a₂ := b) eq
      exact Subtype.ext (ha.symm.trans (h ▸ hb))
    · intro z
      have hz : z.val ∈ D.map p := hp.ge z.property
      obtain ⟨w, hw, ew⟩ := Subalgebra.mem_map.mp hz
      exact ⟨⟨w, hw⟩, Subtype.ext ew⟩
  let e := AlgEquiv.ofBijective f hf
  let φ := ((AlgHom.snd ℂ M R).comp D.val).comp e.symm.toAlgHom
  have hval (A : H q) (w : R) (hw : (A.val,w) ∈ D) : φ A = w := by
    have he : e.symm A = (⟨(A.val,w), hw⟩ : D) := e.injective (by rw [e.apply_symm_apply]; rfl)
    change (e.symm A).val.2 = w
    rw [he]
  have hφ (A : H q) :
      (A.val = xM → φ A = x) ∧ (A.val = yM → φ A = y) ∧ (A.val = tM q → φ A = u) := by
    refine ⟨fun h => hval A x ?_, fun h => hval A y ?_, fun h => hval A u ?_⟩ <;>
      apply Algebra.subset_adjoin <;> simp [h]
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply AlgHom.ext_of_eq_adjoin (show H q = Algebra.adjoin ℂ ({xM,yM,tM q} : Set M) from rfl)
  intro A hA
  let B : H q := ⟨A, Algebra.subset_adjoin hA⟩
  change ψ B = φ B
  rcases (show A = xM ∨ A = yM ∨ A = tM q by simpa only [Set.mem_insert_iff,
    Set.mem_singleton_iff] using hA) with h | h | h
  · exact ((hψ B).1 h).trans ((hφ B).1 h).symm
  · exact ((hψ B).2.1 h).trans ((hφ B).2.1 h).symm
  · exact ((hψ B).2.2 h).trans ((hφ B).2.2 h).symm



open Polynomial

theorem condEntries (q : ℂ) (a : Fin 4 → P) :
    F q a 0 0 = a 0 + C q * a 2 ∧
    F q a 0 1 = -a 1 + C q * X * a 2 + a 3 ∧
    F q a 1 0 = a 1 + C q * a 3 ∧
    F q a 1 1 = a 0 + X * a 1 - a 2 + (C q - 1) * X * a 3 := by
  simp [F, Fin.sum_univ_succ, xM, tM]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem condAdj (q : ℂ) (a : Fin 4 → P) :
    let A := F q a
    let l := A 0 1 + A 1 0
    let r := A 0 0 - A 1 1 + X * A 1 0
    let D := C q * X ^ 2 - C ((q + 1)^2)
    D * a 2 = X * l - (C q + 1) * r ∧
    D * a 3 = C q * X * r - (C q + 1) * l := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := condEntries q a
  simp only [h₀, h₁, h₂, h₃, map_pow, map_add, map_one]
  constructor <;> ring

theorem condNe (q : ℂ) (hq : q ≠ 0) : C q * X ^ 2 - C ((q + 1)^2) ≠ 0 := by
  intro h
  have hh := congrArg (fun p : P => p.coeff 2) h
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at hh
  simp at hh
  exact hq hh

theorem inject (q : ℂ) (hq : q ≠ 0) (hm : q ≠ -1) : Function.Injective (F q) := by
  have _ := hm
  intro a b he
  have e := condAdj q a
  dsimp only at e
  rw [he] at e
  have h₂ := mul_left_cancel₀ (condNe q hq) (e.1.trans (condAdj q b).1.symm)
  have h₃ := mul_left_cancel₀ (condNe q hq) (e.2.trans (condAdj q b).2.symm)
  obtain ⟨h₀, _, h₁, _⟩ := condEntries q a
  rw [he, (condEntries q b).1, h₂] at h₀
  rw [he, (condEntries q b).2.2.1, h₃] at h₁
  funext i
  fin_cases i
  · exact (add_right_cancel h₀).symm
  · exact (add_right_cancel h₁).symm
  · exact h₂
  · exact h₃

theorem condScale (q : ℂ) (A : M) : ∃ a, F q a = (C q * X ^ 2 - C ((q+1)^2)) • A := by
  let l := A 0 1 + A 1 0
  let r := A 0 0 - A 1 1 + X * A 1 0
  let D := C q * X ^ 2 - C ((q+1)^2)
  let b := X * l - (C q + 1) * r
  let c := C q * X * r - (C q + 1) * l
  let a : Fin 4 → P := ![D * A 0 0 - C q * b, D * A 1 0 - C q * c, b, c]
  refine ⟨a, ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := condEntries q a
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h₀,h₁,h₂,h₃] <;> simp [a, b, c, l, r, D] <;> ring

theorem conductor (q : ℂ) (hq : q ≠ 0) (hm : q ≠ -1) (f : P) :
    (∀ A : M, ∃ a, F q a = f • A) ↔ C q * X^2 - C ((q+1)^2) ∣ f := by
  have _ := hq
  constructor
  · intro hall
    obtain ⟨a, ha⟩ := hall !![1, 0; 0, 0]
    have h := (condAdj q a).1
    rw [ha] at h
    change _ = X * (f * 0 + f * 0) - (C q + 1) * (f * 1 - f * 0 + X * (f * 0)) at h
    have hplus : q + 1 ≠ 0 := fun e => hm (eq_neg_of_add_eq_zero_left e)
    have hu : (C q + 1) * C ((q + 1)⁻¹) = 1 := by
      rw [← map_one (C (R := ℂ)), ← map_add, ← map_mul, mul_inv_cancel₀ hplus, map_one]
    refine ⟨-(a 2 * C ((q + 1)⁻¹)), ?_⟩
    rw [mul_neg, ← mul_assoc, h]
    linear_combination -f * hu
  · rintro ⟨g, rfl⟩ A
    rw [mul_smul]
    exact condScale q (g • A)


open Polynomial

theorem relXY : xM * yM = 1 ∧ yM * xM = 1 := by
  constructor <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, xM, yM]

theorem relU (q : ℂ) :
    tM q ^ 2 = (q-1) • tM q + q • (1:M) ∧
    tM q*xM - yM*tM q = (q-1) • xM := by
  constructor <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, xM, yM, tM,
      Polynomial.smul_eq_C_mul] <;> ring

theorem polyEq : Polynomial.aeval (xM + yM) = IsScalarTower.toAlgHom ℂ P M := by
  apply Polynomial.algHom_ext
  rw [Polynomial.aeval_X, IsScalarTower.toAlgHom_apply, Algebra.algebraMap_eq_smul_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [xM, yM]

theorem nfEq (q : ℂ) : nf xM yM (tM q) = F q := by
  funext a
  unfold nf F
  rw [polyEq]
  exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def (a i) _).symm

theorem xmem (q : ℂ) : xM ∈ H q := Algebra.subset_adjoin (by simp)
theorem ymem (q : ℂ) : yM ∈ H q := Algebra.subset_adjoin (by simp)
theorem umem (q : ℂ) : tM q ∈ H q := Algebra.subset_adjoin (by simp)

theorem smem (q : ℂ) (f : P) : f • (1 : M) ∈ H q := by
  rw [← Algebra.algebraMap_eq_smul_one]
  change IsScalarTower.toAlgHom ℂ P M f ∈ H q
  rw [← polyEq]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (H q).add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact (H q).mul_mem ((H q).algebraMap_mem a)
      ((H q).pow_mem ((H q).add_mem (xmem q) (ymem q)) n)

theorem inH (q : ℂ) (a : Fin 4 → P) : F q a ∈ H q := by
  unfold F
  apply (H q).sum_mem
  intro i _
  rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
  refine (H q).mul_mem (smem q _) ?_
  fin_cases i
  · exact (H q).one_mem
  · exact xmem q
  · exact umem q
  · exact (H q).mul_mem (xmem q) (umem q)

theorem spanEq (q : ℂ) (A : M) : A ∈ H q ↔ ∃ a, F q a = A := by
  constructor
  · intro h
    rw [← nfEq]
    exact normal q M xM yM (tM q) relXY.1 relXY.2 (relU q).1 (relU q).2 A h
  · rintro ⟨a,rfl⟩
    exact inH q a

theorem cen (q : ℂ) (hm : q ≠ -1) (A : M) :
    (A ∈ H q ∧ ∀ D ∈ H q, A * D = D * A) ↔ ∃ f : P, A = f • (1 : M) := by
  constructor
  · rintro ⟨_, hc⟩
    have h1 := congrArg (fun m : M => m 1 0) (hc (tM q) (umem q))
    have h2 := congrArg (fun m : M => m 0 0) (hc xM (xmem q))
    have h3 := congrArg (fun m : M => m 1 0) (hc xM (xmem q))
    simp [tM, xM, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
    have hq1 : C q + 1 ≠ 0 := by
      rw [← map_one (C : ℂ →+* P), ← map_add]
      exact C_ne_zero.mpr (mt eq_neg_of_add_eq_zero_left hm)
    have hz : A 1 0 = 0 := (mul_eq_zero.mp (show A 1 0 * (C q + 1) = 0 by
      rw [mul_add, mul_one, h1, neg_add_cancel])).resolve_right hq1
    refine ⟨A 0 0, ?_⟩
    simp [hz] at h2 h3
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [hz, h2, h3]
  · rintro ⟨f,rfl⟩
    exact ⟨smem q f, fun D _ => by rw [smul_mul_assoc, mul_smul_comm, mul_one, one_mul]⟩

theorem special (q : ℂ) (hq : q ≠ 0) (hm : q ≠ -1) (t : ℂ) :
    (∀ D : Matrix (Fin 2) (Fin 2) ℂ, ∃ A ∈ H q, A.map (Polynomial.eval t) = D) ↔
    q*t^2 ≠ (q+1)^2 := by
  constructor
  · intro h eq
    obtain ⟨A, hA, he⟩ := h !![1,0;0,0]
    obtain ⟨a, rfl⟩ := (spanEq q A).mp hA
    have h00 : (F q a 0 0).eval t = 1 := congrArg (fun m => m 0 0) he
    have h01 : (F q a 0 1).eval t = 0 := congrArg (fun m => m 0 1) he
    have h10 : (F q a 1 0).eval t = 0 := congrArg (fun m => m 1 0) he
    have h11 : (F q a 1 1).eval t = 0 := congrArg (fun m => m 1 1) he
    have hbad := congrArg (Polynomial.eval t) (condAdj q a).1
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one,
      h00,h01,h10,h11,eq,sub_self,zero_mul,add_zero,mul_zero,sub_zero,mul_one] at hbad
    exact hm (by linear_combination hbad)
  · intro ht D
    let Δ := C q * X ^ 2 - C ((q+1)^2)
    have hd : Δ.eval t ≠ 0 := by simpa [Δ] using sub_ne_zero.mpr ht
    let B : M := D.map (fun c => C (c / Δ.eval t))
    obtain ⟨a, ha⟩ := (conductor q hq hm Δ).mpr (dvd_refl Δ) B
    refine ⟨F q a, inH q a, ?_⟩
    rw [ha]
    ext i j
    change (Δ * C (D i j / Δ.eval t)).eval t = D i j
    rw [eval_mul, eval_C, mul_div_cancel₀ _ hd]

end RankHecke

theorem Conjectures.Liuxiv.BernsteinCenterAffineHecke : (∀ q : ℂ, q ≠ 0 → q ≠ -1 →
  let P := Polynomial ℂ
  let C := Polynomial.C (R := ℂ)
  let z : P := Polynomial.X
  let M := Matrix (Fin 2) (Fin 2) P
  let X : M := !![0, -1; 1, z]
  let Y : M := !![z, 1; -1, 0]
  let T : M := !![C q, C q * z; 0, -1]
  let H := Algebra.adjoin ℂ ({X,Y,T} : Set M)
  let B : Fin 4 → M := ![1,X,T,X*T]
  let F := fun a : Fin 4 → P => ∑ i, a i • B i
  (∀ A : M, A ∈ H ↔ ∃! a, F a = A) ∧
  (∀ A : M, (A ∈ H ∧ ∀ D ∈ H, A * D = D * A) ↔ ∃ f : P, A = f • (1 : M)) ∧
  (∀ t : ℂ, (∀ D : Matrix (Fin 2) (Fin 2) ℂ,
    ∃ A ∈ H, A.map (Polynomial.eval t) = D) ↔ q*t^2 ≠ (q+1)^2) ∧
  (∀ (R : Type) [Ring R] [Algebra ℂ R] (x y u : R),
    x*y = 1 → y*x = 1 → u^2 = (q-1) • u + q • (1 : R) →
    u*x - y*u = (q-1) • x →
    ∃! φ : H →ₐ[ℂ] R, ∀ A : H,
      (A.val = X → φ A = x) ∧ (A.val = Y → φ A = y) ∧ (A.val = T → φ A = u)) ∧
  (∀ f : P, (∀ A : M, f • A ∈ H) ↔ C q * z^2 - C ((q+1)^2) ∣ f)) := by
  intro q hq hm P C z M X Y T H B F
  refine ⟨?_, RankHecke.cen q hm, RankHecke.special q hq hm, ?_, ?_⟩
  · intro A
    constructor
    · intro ha
      obtain ⟨a,he⟩ := (RankHecke.spanEq q A).mp ha
      exact ⟨a, he, fun b hb => RankHecke.inject q hq hm (hb.trans he.symm)⟩
    · rintro ⟨a,ha,_⟩
      exact (RankHecke.spanEq q A).mpr ⟨a,ha⟩
  · intro R _ _ x y u hxy hyx hu hux
    have hi : Function.Injective (RankHecke.nf RankHecke.xM RankHecke.yM (RankHecke.tM q)) := by
      rw [RankHecke.nfEq]
      exact RankHecke.inject q hq hm
    apply RankHecke.graph q hi R x y u
    apply RankHecke.normal q
    · exact Prod.ext RankHecke.relXY.1 hxy
    · exact Prod.ext RankHecke.relXY.2 hyx
    · exact Prod.ext (RankHecke.relU q).1 hu
    · exact Prod.ext (RankHecke.relU q).2 hux
  · intro f
    exact (forall_congr' fun A => RankHecke.spanEq q (f • A)).trans
      (RankHecke.conductor q hq hm f)
