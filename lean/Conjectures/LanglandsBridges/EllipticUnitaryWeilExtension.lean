import Mathlib

section
namespace UnExt

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Rect (k : Type) (n m : ℕ) := Matrix (Fin n) (Fin m) k

def Stable {k A : Type} [Field k] {n : ℕ} (r : A → M k n)
    (U : Submodule k (Fin n → k)) :=
  ∀ x v, v ∈ U → (r x).mulVec v ∈ U

def CR {k A : Type} [Field k] {n : ℕ} (r : A → M k n) :=
  ∀ U, Stable r U → ∃ V, Stable r V ∧ IsCompl U V

def SelfAdj {k A : Type} [Field k] {n : ℕ} (r : A → M k n) (B : M k n) :=
  ∀ X : M k n, (∀ a, X * r a = r a * X) → X.transpose * B = B * X

def Smooth {k A : Type} [TopologicalSpace k] [TopologicalSpace A] {n : ℕ} (r : A → M k n) :=
  ∀ i j, Continuous (fun a => r a i j)

def Coeff (l : ℕ) [Fact l.Prime] {k A : Type} [Field k] [Algebra (Padic l) k] {n : ℕ}
    (r : A → M k n) :=
  ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥L ∧ ∀ x i j, r x i j ∈ L

end UnExt
end

section
namespace UnExt

def std (k : Type) [Field k] (n : ℕ) : M k n := Matrix.of fun i j =>
  if i.val+j.val+1 = n then (-1 : k)^i.val else 0


theorem std_sq (k : Type) [Field k] (n : ℕ) :
    std k n * std k n = ((-1:k)^(n-1)) • (1 : M k n) := by
  ext i j
  let l : Fin n := ⟨n-1-i.val, by omega⟩
  have hil : i.val+l.val+1 = n := by dsimp [l]; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _),
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  · by_cases hij : i = j
    · subst j
      have hli : l.val+i.val+1 = n := by omega
      simp only [std, Matrix.of_apply, hil, hli, ite_true, mul_one, ← pow_add]
      rw [show i.val+l.val = n-1 by omega]
    · have hlj : l.val+j.val+1 ≠ n := by omega
      simp [std, hlj, hij]
  · intro p _ hpl
    have hip : i.val+p.val+1 ≠ n := by omega
    simp [std, hip]

theorem std_tr (k : Type) [Field k] (n : ℕ) :
    (std k n).transpose = ((-1:k)^(n-1)) • std k n := by
  ext i j
  simp only [Matrix.transpose_apply, std, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i.val+j.val+1 = n
  · have hji : j.val+i.val+1 = n := by omega
    rw [ite_eq_left hij, ite_eq_left hji, show n-1 = j.val+i.val by omega,
      pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  · have hji : j.val+i.val+1 ≠ n := by omega
    rw [ite_eq_right hij, ite_eq_right hji, mul_zero]

theorem std_unit (k : Type) [Field k] (n : ℕ) : IsUnit (std k n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hd := congrArg Matrix.det (std_sq k n)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hd.symm


variable {k W : Type} [Field k] [Group W] {n : ℕ}

open scoped Classical in
noncomputable def twist (D : Subgroup W) (g : W) (X : M k n) : M k n :=
  if g ∈ D then X else std k n * Matrix.transpose X⁻¹ * (std k n)⁻¹

def law (D : Subgroup W) (r : W → M k n) : Prop :=
  ∀ v w, r (v*w) = r v * twist D v (r w)

def ell (D : Subgroup W) (r : W → M k n) : Prop :=
  Set.Finite {A : M k n | IsUnit A ∧ ∀ w, A * r w = r w * twist D w A}

theorem inner_mul {D : Subgroup W} {r : W → M k n} (hr : law D r) (v w : W) (h : v ∈ D) :
    r (v*w) = r v * r w := by rw [hr v w]; simp [twist,h]

def rest (D : Subgroup W) (r : W → M k n) (h1 : r 1 = 1) (h : law D r) :
    D →* M k n where
  toFun d := r d.val
  map_one' := h1
  map_mul' x y := inner_mul h x.val y.val x.property

theorem mn {X : M k n} (hx : IsUnit X) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)

theorem nm {X : M k n} (hx : IsUnit X) : X⁻¹ * X = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)

theorem unit_tr {X : M k n} (hx : IsUnit X) : IsUnit X.transpose := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hx

theorem tr_mn {X : M k n} (hx : IsUnit X) : X.transpose * (X⁻¹).transpose = 1 := by
  rw [← Matrix.transpose_mul,nm hx,Matrix.transpose_one]

theorem tr_nm {X : M k n} (hx : IsUnit X) : (X⁻¹).transpose * X.transpose = 1 := by
  rw [← Matrix.transpose_mul,mn hx,Matrix.transpose_one]

end UnExt
end

section
namespace UnExt

variable {k A : Type} [Field k] [CharZero k] {n : ℕ}

private theorem cayley_inj (Y g : M k n) (hne : Y ≠ 0) (t u : k)
    (ht : g * (t • (1 : M k n) - Y) = t • (1 : M k n) + Y)
    (hu : g * (u • (1 : M k n) - Y) = u • (1 : M k n) + Y) : t = u := by
  by_contra htu
  have hdiff := congrArg₂ (· - ·) ht hu
  rw [← mul_sub, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← sub_smul,
    mul_smul_comm, mul_one] at hdiff
  have hg : g = 1 := smul_right_injective _ (sub_ne_zero.mpr htu) hdiff
  have hzero : (2 : k) • Y = 0 := by
    rw [hg, one_mul] at ht
    rw [two_smul]
    rw [sub_eq_add_neg] at ht
    have hneg : -Y = Y := add_left_cancel ht
    exact (congrArg (· + Y) hneg.symm).trans (neg_add_cancel Y)
  exact hne ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)

private theorem cayley_zero (r : A → M k n) (B Y : M k n)
    (hc : ∀ a, Y * r a = r a * Y) (hsk : Y.transpose * B = -(B * Y))
    (hf : Set.Finite {X : M k n | IsUnit X ∧ (∀ a, X*r a = r a*X) ∧ X.transpose * B * X = B}) :
    Y = 0 := by
  by_contra hne
  let U := fun t : k => t • (1 : M k n) - Y
  let V := fun t : k => t • (1 : M k n) + Y
  let C := fun t : k => V t * (U t)⁻¹
  let S := (spectrum k Y ∪ spectrum k (-Y))ᶜ
  have hS : S.Infinite := (Y.finite_spectrum.union (-Y).finite_spectrum).infinite_compl
  have hU (t : k) (ht : t ∈ S) : IsUnit (U t) := by
    have h : t ∉ spectrum k Y := fun h => ht (Or.inl h)
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp h
  have hV (t : k) (ht : t ∈ S) : IsUnit (V t) := by
    have h : t ∉ spectrum k (-Y) := fun h => ht (Or.inr h)
    simpa only [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] using spectrum.notMem_iff.mp h
  have hC (t : k) (ht : t ∈ S) : C t * U t = V t := by
    exact (U t).nonsing_inv_mul_cancel_right (V t) ((U t).isUnit_iff_isUnit_det.mp (hU t ht))
  apply hS
  refine Set.Finite.of_injOn (f := C) ?_ ?_ hf
  · intro t ht
    refine ⟨(hV t ht).mul (Matrix.isUnit_nonsing_inv_iff.mpr (hU t ht)), ?_, ?_⟩
    · intro a
      have hcu : r a * U t = U t * r a := by
        simp only [U, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hc]
      apply (hU t ht).mul_right_cancel
      rw [mul_assoc, hcu, ← mul_assoc, hC t ht, mul_assoc, hC t ht]
      simp only [V, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hc]
    · apply (hU t ht).mul_right_cancel
      apply ((Matrix.isUnit_transpose (U t)).mpr (hU t ht)).mul_left_cancel
      have heq : (V t).transpose * B * V t = (U t).transpose * B * U t := by
        simp only [V, U, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
          smul_mul_assoc, mul_smul_comm, hsk, neg_mul, smul_add, smul_sub, smul_neg]
        abel
      calc
        _ = (C t * U t).transpose * B * (C t * U t) := by
          rw [Matrix.transpose_mul (C t) (U t)]; simp only [mul_assoc]
        _ = _ := by rw [hC t ht, heq, mul_assoc]
  · intro t ht u hu he
    exact cayley_inj Y (C t) hne t u (hC t ht) (he.symm ▸ hC u hu)

theorem self_adj (r : A → M k n) (B : M k n) (hu : IsUnit B)
    (hc : ∀ X : M k n, (∀ a, X*r a = r a*X) →
      ∀ a, (B⁻¹ * X.transpose * B)*r a = r a*(B⁻¹ * X.transpose * B))
    (hi : ∀ X : M k n, (∀ a, X*r a = r a*X) →
      B⁻¹ * (B⁻¹ * X.transpose * B).transpose * B = X)
    (hf : Set.Finite {X : M k n | IsUnit X ∧ (∀ a, X*r a = r a*X) ∧ X.transpose * B * X = B}) :
    SelfAdj r B := by
  intro X hX
  let T := B⁻¹ * X.transpose * B
  have hT : B * T = X.transpose * B := by
    rw [show T = B⁻¹ * X.transpose * B from rfl, ← mul_assoc,
      ← mul_assoc, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hu), one_mul]
  have hT' : B * X = T.transpose * B := by
    calc
      _ = B * (B⁻¹ * T.transpose * B) := congrArg (B * ·) (hi X hX).symm
      _ = _ := by rw [← mul_assoc, ← mul_assoc, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hu), one_mul]
  have hzero : X - T = 0 := by
    apply cayley_zero r B _ _ _ hf
    · intro a
      rw [sub_mul, mul_sub, hX, show T * r a = r a * T from hc X hX a]
    · rw [Matrix.transpose_sub, sub_mul, mul_sub, hT', hT, neg_sub]
  exact hT.symm.trans (congrArg (B * ·) (sub_eq_zero.mp hzero).symm)

end UnExt
end

section
namespace UnExt

theorem dual_adj {k : Type} [Field k] [CharZero k] {n : ℕ} {H : Type} [Group H]
    (r : H →* M k n) (B : M k n) (hu : IsUnit B) (s : H → H) (hs : Function.Surjective s)
    (u : H) (e : k) (he : e*e=1) (hp : ∀ h, (r h).transpose * B * r (s h) = B)
    (ht : B.transpose = e • (B * r u))
    (hf : Set.Finite {X : M k n | IsUnit X ∧ (∀ a, X*r a = r a*X) ∧ X.transpose * B * X = B}) :
    SelfAdj r B := by
  let T := fun X : M k n => B⁻¹ * X.transpose * B
  have hT (X : M k n) : B * T X = X.transpose * B := by
    dsimp only [T]
    rw [← mul_assoc, ← mul_assoc, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hu), one_mul]
  refine self_adj r B hu ?_ ?_ hf
  · intro X hX a
    obtain ⟨h, hah⟩ := hs a⁻¹
    have hrel : (r h).transpose * B = B * r a := by
      have hp' := hp h
      rw [hah] at hp'
      calc
        _ = (r h).transpose * B * r a⁻¹ * r a := by
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
        _ = _ := by rw [hp']
    have hc := congrArg Matrix.transpose (hX h)
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at hc
    change T X * r a = r a * T X
    apply hu.mul_left_cancel
    calc
      B * (T X * r a) = X.transpose * (B * r a) := by rw [← mul_assoc, hT, mul_assoc]
      _ = X.transpose * ((r h).transpose * B) := by rw [hrel]
      _ = (r h).transpose * (X.transpose * B) := by rw [← mul_assoc, ← hc, mul_assoc]
      _ = B * (r a * T X) := by rw [← hT, ← mul_assoc, hrel, mul_assoc]
  · intro X hX
    change T (T X) = X
    apply hu.mul_left_cancel
    rw [hT]
    have hXT := congrArg Matrix.transpose (hT X)
    rw [Matrix.transpose_mul B (T X), Matrix.transpose_mul X.transpose B, Matrix.transpose_transpose, ht,
      mul_smul_comm, smul_mul_assoc] at hXT
    have he0 : e ≠ 0 := left_ne_zero_of_mul (he ▸ one_ne_zero)
    have hr : IsUnit (r u) := (Group.isUnit u).map r
    apply hr.mul_right_cancel
    rw [mul_assoc (T X).transpose B]
    exact (smul_right_injective _ he0 hXT).trans (by rw [mul_assoc, ← hX, ← mul_assoc])

end UnExt
end

section
namespace UnExt

theorem polar {k W : Type} [Field k] [CharZero k] [Group W] {n : ℕ}
    (D : Subgroup W) (c : W) (hc : c ∉ D) (hcase : ∀ g, g ∈ D ∨ g*c⁻¹ ∈ D)
    (s : D → D) (hs : ∀ d : D, (s d).val = c*d.val*c⁻¹)
    (u : D) (hu : u.val = c*c) (r : W → M k n) (hr : law D r)
    (hunit : ∀ w, IsUnit (r w)) (hf : ell D r) (a : D →* M k n) (ha : ∀ d, a d = r d.val) :
    ∃ B : M k n, IsUnit B ∧ SelfAdj a B ∧ (∀ d, (a d).transpose * B * a (s d) = B) ∧
      B.transpose = ((-1:k)^(n-1)) • (B * a u) := by
  let S := r c * std k n
  let B := S⁻¹
  let e := (-1 : k)^(n-1)
  have hsU : IsUnit S := (hunit c).mul (std_unit k n)
  have hBS : B * S = 1 := nm hsU
  have hSB : S * B = 1 := mn hsU
  have hbU : IsUnit B := .of_mul_eq_one _ hBS
  have he : e * e = 1 := by unfold e; rw [← mul_pow,neg_mul_neg,mul_one,one_pow]
  have act (A : M k n) : r c * twist D c A * std k n = S * (A⁻¹).transpose := by
    have h : twist D c A = std k n * (A⁻¹).transpose * (std k n)⁻¹ := by simp [twist,hc]
    rw [h]
    simp only [S,mul_assoc,nm (std_unit k n),mul_one]
  have hp (d : D) : (a d).transpose * B * a (s d) = B := by
    have hd : a (s d) * S = S * ((a d)⁻¹).transpose := by
      rw [ha,ha,← act]
      unfold S
      rw [← mul_assoc,← inner_mul hr _ c (s d).property,hs,inv_mul_cancel_right,hr c d.val]
    apply hsU.mul_right_cancel
    rw [mul_assoc _ (a (s d)),hd,← mul_assoc, mul_assoc _ B S, hBS, mul_one,
      tr_mn (show IsUnit (a d) by rw [ha]; exact hunit _)]
  have ht : B.transpose = e • (B * a u) := by
    have hru : a u * S.transpose = e • S := by
      have h : (std k n).transpose = e • std k n := std_tr k n
      change a u * (r c * std k n).transpose = _
      rw [Matrix.transpose_mul,h,smul_mul_assoc,mul_smul_comm,← mul_assoc,ha,hu,hr c c,
        act,mul_assoc,tr_nm (hunit c),mul_one]
    apply (unit_tr hsU).mul_right_cancel
    rw [← Matrix.transpose_mul,hSB,Matrix.transpose_one,smul_mul_assoc,mul_assoc,hru,
      mul_smul_comm,hBS,smul_smul,he,one_smul]
  refine ⟨B,hbU,?_,hp,ht⟩
  have hsur : Function.Surjective s := by
    intro d
    let v : D := u⁻¹ * (s d) * u
    refine ⟨v,Subtype.ext ?_⟩
    rw [hs]
    change c * (u.val⁻¹ * (s d).val * u.val) * c⁻¹ = d.val
    rw [hs,hu]
    group
  apply dual_adj a B hbU s hsur u e he hp ht
  apply Set.Finite.subset hf
  rintro X ⟨hx,hcomm,hiso⟩
  have heq : X * r c = r c * twist D c X := by
    apply (std_unit k n).mul_right_cancel
    rw [act,mul_assoc]
    change X * S = _
    apply ((unit_tr hx).mul hbU).mul_left_cancel
    rw [← mul_assoc,hiso, hBS, ← mul_assoc, mul_assoc _ B S,hBS,mul_one,tr_mn hx]
  refine ⟨hx,?_⟩
  have hh (v : W) (hv : v ∈ D) : X * r v = r v * X := by
    simpa only [ha] using hcomm ⟨v,hv⟩
  intro w
  by_cases hw : w ∈ D
  · simpa only [twist,ite_eq_left hw] using hh w hw
  · have hv := (hcase w).resolve_left hw
    have eq : r w = r (w*c⁻¹)*r c := by rw [← inner_mul hr _ _ hv,inv_mul_cancel_right]
    have he' : twist D w X = twist D c X := by simp [twist,hw,hc]
    rw [eq,he',←mul_assoc,hh _ hv,mul_assoc,heq,mul_assoc]

end UnExt
end

section
namespace UnExt

open scoped Matrix

theorem intertwiner_left_inverse {k A : Type} [Field k] {n m : ℕ}
    (r : A → M k n) (hcr : CR r) (a : A → M k m) (T : Rect k n m)
    (ht : ∀ d, r d * T = T * a d) (hinj : Function.Injective T.mulVec) :
    ∃ L : Rect k m n, L * T = 1 ∧ ∀ d, L * r d = a d * L := by
  let U := LinearMap.range T.mulVecLin
  have hU : Stable r U := by
    rintro d _ ⟨x, rfl⟩
    refine ⟨(a d) *ᵥ x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ht]
  obtain ⟨V,hV,hUV⟩ := hcr U hU
  let e := LinearEquiv.ofInjective T.mulVecLin hinj
  let p := U.projectionOnto V hUV
  let L := LinearMap.toMatrix' (e.symm.toLinearMap.comp p)
  have hL (x : Fin m → k) : L *ᵥ (T *ᵥ x) = x := by
    unfold L
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    have hp : p (T *ᵥ x) = e x := Submodule.projectionOnto_apply_left hUV (e x)
    rw [hp]
    exact e.symm_apply_apply x
  have hLV (x : Fin n → k) (hx : x ∈ V) : L *ᵥ x = 0 := by
    unfold L p
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_right hUV hx, map_zero]
  refine ⟨L, Matrix.mulVec_injective (funext fun x => ?_), ?_⟩
  · rw [← Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  · intro d
    apply Matrix.mulVec_injective
    funext x
    have hx : x ∈ U ⊔ V := by rw [hUV.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    have hty : r d *ᵥ (T *ᵥ y) = T *ᵥ (a d *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, ht, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      hty, hL, hLV z hz, hLV _ (hV d z hz), Matrix.mulVec_zero, add_zero]

private theorem schur_scalar {k A : Type} [Field k] [IsAlgClosed k] {m : ℕ}
    (a : A → M k m) (hm : 0 < m)
    (hir : ∀ U, Stable a U → U = ⊥ ∨ U = ⊤)
    (C : M k m) (hc : ∀ d, C * a d = a d * C) : ∃ c : k, C = c • (1 : M k m) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨c,hc'⟩ := Module.End.exists_eigenvalue C.mulVecLin
  have hs : Stable a (Module.End.eigenspace C.mulVecLin c) := by
    intro d x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  have ht := (hir _ hs).resolve_left (Module.End.hasEigenvalue_iff.mp hc')
  refine ⟨c, Matrix.mulVec_injective (funext fun x => ?_)⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp (show x ∈ Module.End.eigenspace C.mulVecLin c by
    rw [ht]; exact Submodule.mem_top)

private theorem central_commute {k A : Type} [Field k] {n : ℕ}
    (r : A → M k n) (B : M k n) (hu : IsUnit B) (hs : SelfAdj r B)
    (X Y : M k n) (hx : ∀ d, X * r d = r d * X) (hy : ∀ d, Y * r d = r d * Y) :
    X * Y = Y * X := by
  have hxy : ∀ d, X * Y * r d = r d * (X * Y) := by
    intro d
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  apply hu.mul_left_cancel
  rw [← hs _ hxy, Matrix.transpose_mul, mul_assoc, hs _ hx, ← mul_assoc, hs _ hy, mul_assoc]

theorem multiplicity {k A : Type} [Field k] [IsAlgClosed k] {n m : ℕ}
    (r : A → M k n) (B : M k n) (hu : IsUnit B) (hcr : CR r) (hs : SelfAdj r B)
    (a : A → M k m) (hm : 0 < m) (hir : ∀ U, Stable a U → U = ⊥ ∨ U = ⊤)
    (h : Submodule.span k {T : Rect k n m | ∀ d, r d * T = T * a d} ≠ ⊥) :
    Module.finrank k ↥(Submodule.span k {T : Rect k n m | ∀ d, r d * T = T * a d}) = 1 ∧
    ∃ T : Rect k n m, (∀ d, r d * T = T * a d) ∧ Function.Injective T.mulVec := by
  rw [Ne, Submodule.span_eq_bot] at h
  push Not at h
  obtain ⟨T,ht,ht0⟩ := h
  change ∀ d, r d * T = T * a d at ht
  have hk : Stable a (LinearMap.ker T.mulVecLin) := by
    intro d x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, ← ht, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hi : Function.Injective T.mulVec := by
    change Function.Injective T.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply (hir _ hk).resolve_right
    intro he
    apply ht0
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec]
    exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker T.mulVecLin by
      rw [he]; exact Submodule.mem_top)
  refine ⟨?_, T,ht,hi⟩
  obtain ⟨L,hlt,hl⟩ := intertwiner_left_inverse r hcr a T ht hi
  have hcl (S : Rect k n m) (hs' : ∀ d, r d * S = S * a d) :
      ∀ d, S * L * r d = r d * (S * L) := by
    intro d
    rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, ← hs', Matrix.mul_assoc]
  have hspan : Submodule.span k {S : Rect k n m | ∀ d, r d * S = S * a d} =
      Submodule.span k {T} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.singleton_subset_iff.mpr ht))
    intro S hS
    change ∀ d, r d * S = S * a d at hS
    have hcomm := central_commute r B hu hs _ _ (hcl S hS) (hcl T ht)
    have hc : ∀ d, L * S * a d = a d * (L * S) := by
      intro d
      rw [Matrix.mul_assoc, ← hS, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    obtain ⟨c,he⟩ := schur_scalar a hm hir (L * S) hc
    have hmul := congrArg (fun X : M k n => X * T) hcomm
    have hsl : S * L * T = S := by rw [Matrix.mul_assoc, hlt, Matrix.mul_one]
    have htl : T * L * T = T := by rw [Matrix.mul_assoc, hlt, Matrix.mul_one]
    change S * L * (T * L) * T = T * L * (S * L) * T at hmul
    rw [Matrix.mul_assoc, htl, hsl, Matrix.mul_assoc, hsl, Matrix.mul_assoc, he,
      Matrix.mul_smul, Matrix.mul_one] at hmul
    exact Submodule.mem_span_singleton.mpr ⟨c,hmul.symm⟩
  rw [hspan, finrank_span_singleton ht0]

end UnExt
end

section
namespace UnExt

variable {k A : Type} [Field k] {n m : ℕ}

theorem nondeg (r : A → M k n) (B : M k n) (hu : IsUnit B)
    (hcr : CR r) (hs : SelfAdj r B) (T : Rect k n m)
    (hst : Stable r (LinearMap.range T.mulVecLin)) :
    ∀ x, (T.transpose * B * T).mulVec x = 0 → T.mulVec x = 0 := by
  let U := LinearMap.range T.mulVecLin
  obtain ⟨W,hw,hc⟩ := hcr U hst
  let p := U.projection W hc
  let P := LinearMap.toMatrix' p
  have hP (v : Fin n → k) : P.mulVec v = p v := LinearMap.toMatrix'_mulVec p _
  have hL (v : Fin n → k) (hv : v ∈ U) : p v = v :=
    Submodule.projection_apply_left hc ⟨v,hv⟩
  have hR (v : Fin n → k) (hv : v ∈ W) : p v = 0 :=
    Submodule.projection_apply_right hc ⟨v,hv⟩
  have hcomm (a : A) : P * r a = r a * P := by
    apply Matrix.mulVec_injective
    funext v
    have hv : v ∈ U ⊔ W := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hP,hP,Matrix.mulVec_add,
      map_add,map_add,hL y hy,hR z hz,hL _ (hst a y hy),hR _ (hw a z hz),add_zero,add_zero]
  have hPT : P * T = T := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,hP]
    exact hL _ ⟨x,rfl⟩
  have lift (j : Fin n) : ∃ x, T.mulVec x = P.col j := by
    rw [← Matrix.mulVec_single_one,hP]
    exact (U.projectionOnto W hc (Pi.single j 1)).property
  choose Y hY using lift
  let S : Rect k m n := Matrix.of fun i j => Y j i
  have hTS : T * S = P := by
    ext i j
    exact congrFun (hY j) i
  have hfactor : B * T = S.transpose * (T.transpose * B * T) := by
    calc
      B * T = B * (P * T) := by rw [hPT]
      _ = P.transpose * B * T := by rw [hs P hcomm, Matrix.mul_assoc]
      _ = S.transpose * (T.transpose * B * T) := by
        rw [← hTS,Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
  intro x hx
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_mulVec,hfactor,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero,
    Matrix.mulVec_zero]

theorem nondeg_unit (r : A → M k n) (B : M k n) (hu : IsUnit B)
    (hcr : CR r) (hs : SelfAdj r B) (T : Rect k n m)
    (hst : Stable r (LinearMap.range T.mulVecLin)) (hinj : Function.Injective T.mulVec) :
    IsUnit (T.transpose * B * T) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply hinj
  rw [Matrix.mulVec_zero]
  exact nondeg r B hu hcr hs T hst (x-y) (by rw [Matrix.mulVec_sub,hxy,sub_self])

end UnExt
end

section
namespace UnExt

open Filter Topology
open scoped Matrix.Norms.Elementwise

private theorem bounded_by_limits (F : Type) [NontriviallyNormedField F]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace F E] [ProperSpace E]
    (f : H → E)
    (h : ∀ (x : ℕ → H) (c : ℕ → F) (t : E), Tendsto c atTop (𝓝 0) →
      Tendsto (fun i => c i • f (x i)) atTop (𝓝 t) → t = 0) :
    ∃ C : Set E, IsCompact C ∧ ∀ y, f y ∈ C := by
  by_contra hn
  have big : ∀ i : ℕ, ∃ y, (i : ℝ) + 1 < ‖f y‖ := by
    intro i
    by_contra! hbound
    exact hn ⟨_, isCompact_closedBall (0 : E) ((i : ℝ) + 1),
      fun y => by simpa [Metric.mem_closedBall] using hbound y⟩
  choose x hx using big
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  have hnz (i : ℕ) : f (x i) ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) (hx i))
  choose c _ hc hd _ using fun i => rescale_to_shell ha zero_lt_one (hnz i)
  have hcz : Tendsto c atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < i + 1)).mpr
    have hh := hc i
    rw [norm_smul] at hh
    exact le_trans (mul_le_mul_of_nonneg_left (hx i).le (norm_nonneg _)) hh.le
  obtain ⟨t, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq
    (x := fun i => c i • f (x i)) (fun i => by simpa [Metric.mem_closedBall] using (hc i).le)
  have ht0 := h (x ∘ φ) (c ∘ φ) t (hcz.comp hφ.tendsto_atTop) ht
  have htpos : 1 / ‖a‖ ≤ ‖t‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht.norm (fun i => hd (φ i))
  rw [ht0, norm_zero] at htpos
  exact (not_le.mpr (div_pos zero_lt_one (lt_trans zero_lt_one ha))) htpos

private theorem limit_zero (l : ℕ) [Fact l.Prime] {k H : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Group H] {n : ℕ} (r : H →* M k n) (B : M k n)
    (hcon : ∀ h : H, ∃ C : Set (M k n), IsCompact C ∧ ∀ x : H, r (x⁻¹*h*x) ∈ C)
    (hgr : ∃ C : Set (M k n), IsCompact C ∧ ∀ x : H, (r x).transpose * B * r x ∈ C)
    (hnd : ∀ T : M k n, Stable r (LinearMap.range T.mulVecLin) → T.transpose * B * T = 0 → T = 0)
    (x : ℕ → H) (c : ℕ → Padic l) (T : M k n)
    (hc : Tendsto c atTop (𝓝 0)) (ht : Tendsto (fun i => c i • r (x i)) atTop (𝓝 T)) :
    T = 0 := by
  have : FirstCountableTopology (M k n) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → k))
  apply hnd
  · rintro h _ ⟨w, rfl⟩
    obtain ⟨C, hC, hmem⟩ := hcon h
    obtain ⟨S, _, φ, hφ, hs⟩ := hC.tendsto_subseq (x := fun i => r ((x i)⁻¹ * h * x i))
      (fun i => hmem (x i))
    have ht' := ht.comp hφ.tendsto_atTop
    have heq : r h * T = T * S := by
      apply tendsto_nhds_unique ((tendsto_const_nhds (x := r h)).mul ht')
      refine (ht'.mul hs).congr' (Eventually.of_forall fun i => ?_)
      simp only [Function.comp_apply, smul_mul_assoc, mul_smul_comm, ← map_mul, ← mul_assoc,
        mul_inv_cancel, one_mul]
    refine ⟨S.mulVec w, ?_⟩
    change T.mulVec (S.mulVec w) = (r h).mulVec (T.mulVec w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq]
  · obtain ⟨C, hC, hmem⟩ := hgr
    obtain ⟨S, _, φ, hφ, hs⟩ := hC.tendsto_subseq (x := fun i => (r (x i)).transpose * B * r (x i))
      (fun i => hmem (x i))
    have ht' := ht.comp hφ.tendsto_atTop
    have hc' := hc.comp hφ.tendsto_atTop
    have httr := ((continuous_id (X := M k n)).matrix_transpose.tendsto T).comp ht'
    apply tendsto_nhds_unique ((httr.mul (tendsto_const_nhds (x := B))).mul ht')
    have hz := (hc'.mul hc').smul hs
    rw [zero_mul, zero_smul] at hz
    refine hz.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, id_eq, Matrix.transpose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul]

theorem compact_mat (l : ℕ) [Fact l.Prime] {k H : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Group H] {n : ℕ} (r : H →* M k n) (B : M k n)
    (hc : Coeff l r)
    (hcon : ∀ h : H, ∃ C : Set (M k n), IsCompact C ∧ ∀ x : H, r (x⁻¹*h*x) ∈ C)
    (hgr : ∃ C : Set (M k n), IsCompact C ∧ ∀ x : H, (r x).transpose * B * r x ∈ C)
    (hnd : ∀ T : M k n, Stable r (LinearMap.range T.mulVecLin) → T.transpose * B * T = 0 → T = 0) :
    ∃ C : Set (M k n), IsCompact C ∧ ∀ x : H, r x ∈ C := by
  obtain ⟨L, hL, hmem⟩ := hc
  let := FiniteDimensional.proper (Padic l) (M L n)
  let f : H → M L n := fun x => Matrix.of fun i j => ⟨r x i j, hmem x i j⟩
  let j : M L n →ₗ[Padic l] M k n := L.val.toLinearMap.mapMatrix
  have hj : Continuous j := j.continuous_of_finiteDimensional
  have hji : Function.Injective j := Matrix.map_injective (f := fun z : L => (z : k)) Subtype.val_injective
  have hjf (x : H) : j (f x) = r x := rfl
  suffices hh : ∃ C : Set (M L n), IsCompact C ∧ ∀ y, f y ∈ C by
    obtain ⟨C, hC, hy⟩ := hh
    exact ⟨_, hC.image hj, fun x => ⟨f x, hy x, hjf x⟩⟩
  apply bounded_by_limits (Padic l) f
  intro x c T hcz ht
  apply hji
  rw [map_zero]
  apply limit_zero l r B hcon hgr hnd x c _ hcz
  refine ((hj.tendsto T).comp ht).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, map_smul, hjf]

end UnExt
end

section
namespace UnExt

theorem bound (l : ℕ) [Fact l.Prime] {k W : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Group W] [TopologicalSpace W] {n : ℕ}
    (deg : W →* Multiplicative ℤ) (hk : IsCompact (deg.ker : Set W)) (H : Subgroup W)
    (r : W → M k n) (hc : Smooth r) (hf : Coeff l r)
    (a : H →* M k n) (ha : ∀ h, a h = r h.val)
    (B : M k n) (hu : IsUnit B) (hcr : CR a) (hs : SelfAdj a B)
    (s : H → H) (hdeg : ∀ h, deg (s h).val = deg h.val)
    (hp : ∀ h, (a h).transpose * B * a (s h) = B) :
    ∃ C : Set (M k n), IsCompact C ∧ ∀ h : H, a h ∈ C := by
  have hok (A : M k n) : ∃ C : Set (M k n), IsCompact C ∧
      ∀ h : H, deg h.val = 1 → A * a h ∈ C := by
    have hr : Continuous r := continuous_matrix hc
    refine ⟨_, hk.image ((continuous_const (y := A)).mul hr), ?_⟩
    intro h hh
    exact ⟨h.val, hh, congrArg (A * ·) (ha h).symm⟩
  apply compact_mat l a B
  · obtain ⟨L, hL, hm⟩ := hf
    exact ⟨L, hL, fun h i j => by rw [ha]; exact hm _ i j⟩
  · intro h
    obtain ⟨C, hC, hm⟩ := hok (a h)
    refine ⟨C, hC, fun x => ?_⟩
    have hh := hm (h⁻¹ * (x⁻¹ * h * x)) (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [mul_comm (deg x.val)⁻¹, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel])
    rwa [← map_mul, mul_inv_cancel_left] at hh
  · obtain ⟨C, hC, hm⟩ := hok B
    refine ⟨C, hC, fun h => ?_⟩
    have hh := hm ((s h)⁻¹ * h) (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hdeg, inv_mul_cancel])
    rwa [← hp h, mul_assoc, ← map_mul, mul_inv_cancel_left] at hh
  · intro T hst ht
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec]
    exact nondeg a B hu hcr hs T hst x (by rw [ht, Matrix.zero_mulVec])

end UnExt
end

section
namespace UnExt

theorem lift_compact (l : ℕ) [Fact l.Prime] {k H : Type}
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
    (r : H →* M k n) (hr : Smooth r)
    (hc : ∃ C : Set (M k n), IsCompact C ∧ ∀ h, r h ∈ C) :
    ∃ φ : H →* (M k n)ˣ, Continuous φ ∧ (∀ h, (φ h).val = r h) ∧
      IsCompact (closure (Set.range φ)) := by
  obtain ⟨C, hC, hmem⟩ := hc
  have hcont : Continuous r := continuous_matrix hr
  refine ⟨r.toHomUnits, Units.continuous_iff.mpr ⟨hcont, hcont.comp continuous_inv⟩,
    fun _ => rfl, ?_⟩
  have hpair := hC.prod (hC.image MulOpposite.continuous_op)
  have hboth := Units.isClosedEmbedding_embedProduct.isCompact_preimage hpair
  refine hboth.of_isClosed_subset isClosed_closure (closure_minimal ?_ hboth.isClosed)
  rintro _ ⟨h, rfl⟩
  exact ⟨hmem h, r h⁻¹, hmem h⁻¹, rfl⟩

theorem tdisc (l : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    (n : ℕ) : TotallyDisconnectedSpace (M k n)ˣ := by
  have : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra (Padic l)
  refine ⟨fun S _ hS x hx y hy => Units.ext (Matrix.ext fun i j => ?_)⟩
  have he : Continuous (fun u : (M k n)ˣ => u.val i j) :=
    Units.continuous_val.matrix_elem i j
  exact (hS.image _ he.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

end UnExt
end

section
namespace UnExt
open Topology

variable {PiGroup G : Type} [Group PiGroup] [TopologicalSpace PiGroup]
    [IsTopologicalGroup PiGroup] [CompactSpace PiGroup] [T2Space PiGroup]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem graph_extend {W : Type} [Group W] (i : W →* PiGroup) (σ : W →* G)
    (hd : DenseRange i)
    (hbound : ∃ K : Set G, IsCompact K ∧ ∀ w : W, σ w ∈ K)
    (hsmall : ∀ V : Set G, IsOpen V → 1 ∈ V →
      ∃ U : Set PiGroup, IsOpen U ∧ 1 ∈ U ∧ ∀ w : W, i w ∈ U → σ w ∈ V) :
    ∃! f : PiGroup →* G, Continuous f ∧ ∀ w : W, f (i w) = σ w := by
  let γ := i.prod σ
  let S := γ.range.topologicalClosure
  obtain ⟨K, hK, hr⟩ := hbound
  have hs : IsCompact (S : Set (PiGroup × G)) := by
    apply (isCompact_univ.prod hK).of_isClosed_subset γ.range.isClosed_topologicalClosure
    refine closure_minimal ?_ (isClosed_univ.prod hK.isClosed)
    rintro _ ⟨w,rfl⟩
    exact ⟨Set.mem_univ _, hr w⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let p := (MonoidHom.fst PiGroup G).comp S.subtype
  let q := (MonoidHom.snd PiGroup G).comp S.subtype
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cq : Continuous q := continuous_snd.comp continuous_subtype_val
  let point (w : W) : S := ⟨γ w, subset_closure (show γ w ∈ γ.range from ⟨w,rfl⟩)⟩
  have ps : Function.Surjective p := by
    have hsub : Set.range i ⊆ Set.range p := by rintro _ ⟨w,rfl⟩; exact ⟨point w,rfl⟩
    exact fun x => closure_minimal hsub (isCompact_range cp).isClosed (hd x)
  have pi : Function.Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    apply eq_bot_iff.mpr
    intro x hx
    change x.val.1 = 1 at hx
    change x = 1
    apply Subtype.ext
    apply Prod.ext hx
    change x.val.2 = 1
    by_contra hne
    obtain ⟨V, J, ho, hj, hv, hxj, hdis⟩ := t2_separation (Ne.symm hne)
    obtain ⟨U, hu, h1, hw⟩ := hsmall V ho hv
    have huj : U ×ˢ J ∈ 𝓝 x.val :=
      (hu.prod hj).mem_nhds ⟨hx.symm ▸ h1, hxj⟩
    have hm : x.val ∈ closure (γ.range : Set (PiGroup × G)) := x.property
    obtain ⟨y,hy,hy'⟩ := (mem_closure_iff_nhds.mp hm) _ huj
    obtain ⟨w,rfl⟩ := MonoidHom.mem_range.mp hy'
    exact Set.disjoint_left.mp hdis (hw w hy.1) hy.2
  let E := MulEquiv.ofBijective p ⟨pi, ps⟩
  have hc : Continuous E.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cp
  let f := q.comp E.symm.toMonoidHom
  have hf : Continuous f := cq.comp hc
  have hσ (w : W) : f (i w) = σ w := by
    change q (E.symm (E (point w))) = σ w
    rw [E.symm_apply_apply]
    rfl
  refine ⟨f, ⟨hf, hσ⟩, ?_⟩
  rintro g ⟨hg,he⟩
  exact DFunLike.coe_injective (hd.equalizer hg hf (funext fun w => (he w).trans (hσ w).symm))

theorem extend_finite {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    [TotallyDisconnectedSpace G] (i : W →* PiGroup) (σ : W →* G)
    (hd : DenseRange i) (hc : Continuous σ)
    (hbound : IsCompact (closure (Set.range σ)))
    (ho : ∀ U : Subgroup W, IsOpen (U : Set W) → U.FiniteIndex →
      ∃ V : Set PiGroup, IsOpen V ∧ 1 ∈ V ∧ ∀ w, i w ∈ V → w ∈ U) :
    ∃! f : PiGroup →* G, Continuous f ∧ ∀ w, f (i w) = σ w := by
  apply graph_extend i σ hd ⟨_,hbound,fun w => subset_closure (Set.mem_range_self w)⟩
  intro V hv h1
  let S := σ.range.topologicalClosure
  have : CompactSpace S := isCompact_iff_compactSpace.mp (show IsCompact (S : Set G) from hbound)
  let f : W →* S := σ.codRestrict S (fun w => subset_closure (Set.mem_range_self w))
  have cf : Continuous f := hc.subtype_mk _
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hv.preimage (continuous_subtype_val (p := fun x => x ∈ S))) (show (1 : S).val ∈ V from h1)
  have : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  obtain ⟨U,hU,hU1,hu⟩ := ho (H.toSubgroup.comap f) (H.isOpen.preimage cf) (by infer_instance)
  exact ⟨U,hU,hU1,fun w hw => hH (show f w ∈ H from hu w hw)⟩

end UnExt
end

section
namespace UnExt

theorem open_kernel {W G : Type} [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
    [IsTopologicalGroup W] [IsTopologicalGroup G] [CompactSpace G]
    (i : W →* G) (hi : Continuous i)
    (hf : ∀ (B : Type) [Group B] [Finite B] (f : W →* B), IsOpen (f.ker : Set W) →
      ∃ h : G →* B, IsOpen (h.ker : Set G) ∧ ∀ w, h (i w) = f w)
    (D : Subgroup G) (ho : IsOpen (D : Set G)) (U : Subgroup (D.comap i))
    (hu : IsOpen (U : Set (D.comap i))) (hindex : U.FiniteIndex) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ w : D.comap i, i w.val ∈ V → w ∈ U := by
  let H := D.comap i
  have hH : IsOpen (H : Set W) := ho.preimage hi
  have hq : Finite (G ⧸ D) := D.quotient_finite_of_isOpen ho
  have hD : D.FiniteIndex := D.finiteIndex_of_finite_quotient
  let K := U.map H.subtype
  have hK : IsOpen (K : Set W) := hH.isOpenMap_subtype_val _ hu
  have hfin : K.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hindex.index_ne_zero (D.comap i).index_ne_zero
  have hcore : IsOpen (K.normalCore : Set W) :=
    K.normalCore.isOpen_of_isClosed_of_finiteIndex
      (K.normalCore_isClosed (K.isClosed_of_isOpen hK))
  obtain ⟨h, hh, he⟩ := hf (W ⧸ K.normalCore) (QuotientGroup.mk' K.normalCore)
    (by rw [QuotientGroup.ker_mk']; exact hcore)
  refine ⟨h.ker, hh, h.ker.one_mem, ?_⟩
  intro w hw
  change h (i w.val) = 1 at hw
  rw [he] at hw
  have hmem : w.val ∈ K.normalCore := by
    rw [← QuotientGroup.ker_mk' K.normalCore]
    exact hw
  obtain ⟨x, hx, hxe⟩ := K.normalCore_le hmem
  exact (show x = w from Subtype.ext hxe) ▸ hx

end UnExt
end

section
namespace UnExt

theorem cosets {G : Type} [Group G] (D : Subgroup G) (c : G) (hc : c ∉ D)
    (hcase : ∀ g : G, g ∈ D ∨ g*c⁻¹ ∈ D) :
    D.Normal ∧ (∀ x : G, x ∉ D → x*x ∈ D) ∧
      (∀ x : G, x ∉ D → ∀ g : G, g ∈ D ∨ g*x⁻¹ ∈ D) := by
  have other (x : G) : x ∉ D ↔ x * c⁻¹ ∈ D :=
    ⟨(hcase x).resolve_left, fun h hx => hc (D.inv_mem_iff.mp ((D.mul_mem_cancel_left hx).mp h))⟩
  have outside (x y : G) (hx : x ∉ D) (hy : y ∉ D) : x * y⁻¹ ∈ D := by
    have h := D.mul_mem ((other x).mp hx) (D.inv_mem ((other y).mp hy))
    simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using h
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro n hn g
    by_cases hg : g ∈ D
    · exact D.mul_mem (D.mul_mem hg hn) (D.inv_mem hg)
    · exact outside (g*n) g (fun h => hg ((D.mul_mem_cancel_right hn).mp h)) hg
  · intro x hx
    simpa only [inv_inv] using outside x x⁻¹ hx (fun h => hx (D.inv_mem_iff.mp h))
  · intro x hx g
    exact or_iff_not_imp_left.mpr (fun hg => outside g x hg hx)

theorem dense_sub {W G : Type} [Group W] [Group G] [TopologicalSpace G]
    (i : W →* G) (D : Subgroup G) (ho : IsOpen (D : Set G)) (hd : DenseRange i) :
    DenseRange (fun h : D.comap i => (⟨i h.val,h.property⟩ : D)) := by
  intro x
  refine mem_closure_iff.mpr fun U hU hx => ?_
  obtain ⟨w, y, hy, he⟩ := hd.exists_mem_open (ho.isOpenMap_subtype_val U hU)
    ⟨x.val, x, hx, rfl⟩
  have hw : i w ∈ D := he ▸ y.property
  exact ⟨y, hy, ⟨w, hw⟩, Subtype.ext he.symm⟩

end UnExt
end

section
namespace UnExt

theorem glue {k W G : Type} [NormedField k] [Group W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} (i : W →* G) (D : Subgroup G) (ho : IsOpen (D : Set G))
    (w : W) (hcase : ∀ g : G, g ∈ D ∨ g * (i w)⁻¹ ∈ D) (_hw : i w ∉ D)
    (r : W → M k n) (hu : ∀ v, IsUnit (r v))
    (hm : ∀ v z, i v ∈ D → r (v*z) = r v * r z)
    (f : D →* (M k n)ˣ) (hc : Continuous f)
    (hf : ∀ (v : W) (h : i v ∈ D), (f ⟨i v,h⟩).val = r v) :
    ∃ P : G → (M k n)ˣ, Continuous P ∧ (∀ v, (P (i v)).val = r v) ∧
      (∀ d : D, P d.val = f d) := by
  classical
  let P (g : G) : (M k n)ˣ :=
    if h : g ∈ D then f ⟨g,h⟩
    else f ⟨g * (i w)⁻¹, (hcase g).resolve_left h⟩ * (hu w).unit
  have hD (d : D) : P d.val = f d := by simp [P, d.property]
  refine ⟨P, ?_, ?_, hD⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (D : Set G),
      continuousOn_union_iff_of_isOpen ho (D.isClosed_of_isOpen ho).isOpen_compl]
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun d : D => P d.val)
      simpa only [hD] using hc
    · rw [continuousOn_iff_continuous_domRestrict]
      let Y := (D : Set G)ᶜ
      let g (x : Y) : D := ⟨x.val * (i w)⁻¹, (hcase x.val).resolve_left x.property⟩
      have hg : Continuous g :=
        (continuous_subtype_val.mul continuous_const).subtype_mk _
      change Continuous (fun x : Y => P x.val)
      have he (x : Y) : P x.val = f (g x) * (hu w).unit := by
        have hx : x.val ∉ D := x.property
        simp [P, g, hx]
      simp_rw [he]
      exact (hc.comp hg).mul continuous_const
  · intro v
    by_cases hv : i v ∈ D
    · exact (congrArg Units.val (hD ⟨i v, hv⟩)).trans (hf v hv)
    · have hvs : i (v * w⁻¹) ∈ D := by
        rw [map_mul, map_inv]
        exact (hcase _).resolve_left hv
      have he : (⟨i v * (i w)⁻¹, (hcase _).resolve_left hv⟩ : D) = ⟨i (v * w⁻¹), hvs⟩ :=
        Subtype.ext (by simp)
      unfold P
      rw [dite_eq_right hv, he, Units.val_mul, hf, IsUnit.unit_spec, ← hm _ _ hvs,
        inv_mul_cancel_right]

end UnExt
end

section
namespace UnExt

variable {k W G : Type} [NormedField k] [Group W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem twist_pull (D : Subgroup G) (i : W →* G) (w : W) (A : M k n) :
    twist D (i w) A = twist (D.comap i) w A := by
  classical
  by_cases h : i w ∈ D <;> simp [twist,Subgroup.mem_comap,h]

theorem dense_law (D : Subgroup G) (ho : IsOpen (D : Set G))
    (i : W →* G) (hd : DenseRange i) (P : G → (M k n)ˣ) (hc : Continuous P)
    (r : W → M k n) (hl : law (D.comap i) r) (he : ∀ v, (P (i v)).val = r v) :
    law D (fun g => (P g).val) := by
  classical
  have cp := Units.continuous_val.comp hc
  have ci : Continuous (fun g => (P g).val⁻¹) := by
    have e (g : G) : (P g).val⁻¹ = ((P g)⁻¹).val := by
      apply (P g).isUnit.mul_left_cancel
      rw [mn (P g).isUnit,Units.mul_inv]
    simp only [e]
    exact Units.continuous_val.comp hc.inv
  have ct : Continuous (fun z : G × G => twist D z.1 (P z.2).val) := by
    unfold twist
    apply Continuous.if
    · intro x hx
      have hf : IsClopen (Prod.fst ⁻¹' (D : Set G) : Set (G × G)) :=
        ⟨(D.isClosed_of_isOpen ho).preimage continuous_fst,ho.preimage continuous_fst⟩
      exact False.elim (show x ∈ (∅ : Set (G × G)) from hf.frontier_eq ▸ hx)
    · exact cp.comp continuous_snd
    · exact (continuous_const.mul (ci.comp continuous_snd).matrix_transpose).mul continuous_const
  intro x y
  refine hd.induction_on₂ (p := fun g h => (P (g*h)).val = (P g).val * twist D g (P h).val)
    (isClosed_eq (cp.comp (continuous_fst.mul continuous_snd)) ((cp.comp continuous_fst).mul ct))
    ?_ x y
  intro v w
  rw [← map_mul,he,he,he,twist_pull,hl v w]

omit [IsTopologicalGroup G] in
theorem dense_coeff (l : ℕ) [Fact l.Prime] [NormedAlgebra (Padic l) k]
    (i : W →* G) (hd : DenseRange i) (P : G → M k n) (hc : Smooth P)
    (r : W → M k n) (hf : Coeff l r) (he : ∀ v, P (i v) = r v) : Coeff l P := by
  obtain ⟨L,hL,h⟩ := hf
  refine ⟨L,hL,?_⟩
  intro g a b
  apply hd.induction_on (p := fun z => P z a b ∈ L) g
  · have : FiniteDimensional (Padic l) L.toSubmodule := hL
    exact L.toSubmodule.isClosed_of_finiteDimensional.preimage (hc a b)
  · intro w
    rw [he]
    exact h w a b

theorem coord_closed (U : Submodule k (Fin n → k)) : IsClosed (U : Set (Fin n → k)) := by
  obtain ⟨V,hc⟩ := Submodule.exists_isCompl U
  let p := U.projection V hc
  let A := LinearMap.toMatrix' p
  have he : (U : Set (Fin n → k)) = {v | A.mulVec v = v} := by
    ext v
    have hA : A.mulVec v = p v := LinearMap.toMatrix'_mulVec p _
    change v ∈ U ↔ A.mulVec v = v
    rw [hA]
    exact ⟨fun hv => Submodule.projection_apply_left hc ⟨v,hv⟩,
      fun hv => hv ▸ (show p v ∈ U from (U.projectionOnto V hc v).property)⟩
  rw [he]
  exact isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id

omit [IsTopologicalGroup G] in
theorem dense_cr (i : W →* G) (hd : DenseRange i) (D : Subgroup G) (ho : IsOpen (D : Set G))
    (P : G → M k n) (hc : Continuous P)
    (r : W → M k n) (he : ∀ v, P (i v) = r v) (hr : CR (fun h : D.comap i => r h.val)) :
    CR (fun d : D => P d.val) := by
  intro U hU
  have h : Stable (fun h : D.comap i => r h.val) U := by
    intro w v hv
    change (r w.val).mulVec v ∈ U
    rw [← he]
    exact hU ⟨i w.val,w.property⟩ v hv
  obtain ⟨V,hV,hcV⟩ := hr U h
  refine ⟨V,?_,hcV⟩
  intro d v hv
  refine (dense_sub i D ho hd).induction_on (p := fun d : D => (P d.val).mulVec v ∈ V)
    d ((coord_closed V).preimage ((hc.comp continuous_subtype_val).matrix_mulVec continuous_const)) ?_
  intro w
  change (P (i w.val)).mulVec v ∈ V
  rw [he]
  exact hV w v hv

end UnExt
end

section
namespace UnExt

theorem produce (l : ℕ) [Fact l.Prime] {k W G : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [CharZero k]
    [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
    [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] {n : ℕ}
    (i : W →* G) (deg : W →* Multiplicative ℤ) (D : Subgroup G)
    (hi : Continuous i) (hd : DenseRange i) (hk : IsCompact (deg.ker : Set W))
    (hext : ∀ (B : Type) [Group B] [Finite B] (f : W →* B),
      IsOpen (f.ker : Set W) → ∃ h : G →* B, IsOpen (h.ker : Set G) ∧ ∀ w, h (i w) = f w)
    (ho : IsOpen (D : Set G)) (c : G) (hc : c ∉ D) (hcase : ∀ g, g ∈ D ∨ g*c⁻¹ ∈ D)
    (r : W → M k n) (h1 : r 1 = 1) (hu : ∀ v, IsUnit (r v)) (hl : law (D.comap i) r)
    (hs : Smooth r) (hcoeff : Coeff l r) (hcr : CR (fun h : D.comap i => r h.val))
    (hf : ell (D.comap i) r) :
    ∃ P : G → M k n, Smooth P ∧ Coeff l P ∧ (∀ w, P (i w) = r w) ∧
      (∀ g, IsUnit (P g)) ∧ law D P ∧ CR (fun d : D => P d.val) ∧ ell D P := by
  have hex : ∃ w, i w ∉ D := by
    by_contra! hh
    exact hc (hd.induction_on (p := fun g => g ∈ D) c (D.isClosed_of_isOpen ho) hh)
  obtain ⟨w,hw⟩ := hex
  have hc' := (cosets D c hc hcase).2.2 (i w) hw
  let H := D.comap i
  have hcase' (v : W) : v ∈ H ∨ v*w⁻¹ ∈ H := by
    simpa only [H,Subgroup.mem_comap,map_mul,map_inv] using hc' (i v)
  obtain ⟨hn,hww,_⟩ := cosets H w hw hcase'
  let f (h : H) : H := ⟨w*h.val*w⁻¹,hn.conj_mem _ h.property w⟩
  let a := rest H r h1 hl
  obtain ⟨B,hb,hadj,hp,_⟩ := polar H w hw hcase' f (fun _ => rfl)
    ⟨w*w,hww w hw⟩ rfl r hl hu hf a (fun _ => rfl)
  have hfdeg (h : H) : deg (f h).val = deg h.val := by
    change deg (w*h.val*w⁻¹) = _
    rw [map_mul,map_mul,map_inv,mul_comm (deg w),mul_assoc,mul_inv_cancel,mul_one]
  have hcompact := bound l deg hk H r hs hcoeff a (fun _ => rfl) B hb hcr hadj f hfdeg hp
  have hsa : Smooth a := fun x y => (hs x y).comp continuous_subtype_val
  obtain ⟨φ,hφ,hφa,hcl⟩ := lift_compact l a hsa hcompact
  let i' : H →* D := (i.comp H.subtype).codRestrict D (fun v => v.property)
  have hop (U : Subgroup H) (hU : IsOpen (U : Set H)) (hidx : U.FiniteIndex) :
      ∃ V : Set D, IsOpen V ∧ 1 ∈ V ∧ ∀ h, i' h ∈ V → h ∈ U := by
    obtain ⟨V,hV,hV1,he⟩ := open_kernel i hi hext D ho U hU hidx
    exact ⟨(fun d : D => d.val) ⁻¹' V,hV.preimage continuous_subtype_val,hV1,he⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp (D.isClosed_of_isOpen ho).isCompact
  have : TotallyDisconnectedSpace (M k n)ˣ := tdisc l k n
  obtain ⟨F,⟨hF,hFφ⟩,_⟩ := extend_finite i' φ (dense_sub i D ho hd) hφ hcl hop
  have hFr (v : W) (h : i v ∈ D) : (F ⟨i v,h⟩).val = r v :=
    (congrArg Units.val (hFφ ⟨v,h⟩)).trans (hφa ⟨v,h⟩)
  obtain ⟨P,hP,hPr,_⟩ := glue i D ho w hc' hw r hu (inner_mul hl) F hF hFr
  have hPc : Continuous (fun g => (P g).val) := Units.continuous_val.comp hP
  have hPs : Smooth (fun g => (P g).val) := fun x y => hPc.matrix_elem x y
  refine ⟨_,hPs,dense_coeff l i hd _ hPs r hcoeff hPr,hPr,fun g => (P g).isUnit,
    dense_law D ho i hd P hP r hl hPr,dense_cr i hd D ho _ hPc r hPr hcr,?_⟩
  apply Set.Finite.subset hf
  rintro X ⟨hx,heq⟩
  refine ⟨hx,?_⟩
  intro v
  have he := heq (i v)
  simpa only [hPr,twist_pull] using he

end UnExt
end

section
namespace UnExt

theorem block {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ}
    {H : Type} [Group H] (r : H →* M k n) (B : M k n) (hu : IsUnit B)
    (hcr : CR r) (hs : SelfAdj r B) (s : H → H) (u : H)
    (hp : ∀ h, (r h).transpose * B * r (s h) = B)
    (ht : B.transpose = ((-1:k)^(n-1)) • (B * r u))
    (a : H →* M k m) (hm : 0 < m) (hir : ∀ U, Stable a U → U = ⊥ ∨ U = ⊤)
    (h : Submodule.span k {T : Rect k n m | ∀ d, r d * T = T * a d} ≠ ⊥) :
    Module.finrank k ↥(Submodule.span k {T : Rect k n m | ∀ d, r d * T = T * a d}) = 1 ∧
    (∃ T : Rect k n m, (∀ d, r d * T = T * a d) ∧ Function.Injective T.mulVec) ∧
    ∃ X : M k m, IsUnit X ∧ (∀ d, (a d).transpose * X * a (s d) = X) ∧
      X.transpose = ((-1:k)^(n-1)) • (X * a u) := by
  obtain ⟨hd,T,hT,hi⟩ := multiplicity r B hu hcr hs a hm hir h
  have hst : Stable r (LinearMap.range T.mulVecLin) := by
    rintro d _ ⟨v,rfl⟩
    refine ⟨(a d).mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hT]
  refine ⟨hd, ⟨T,hT,hi⟩, T.transpose * B * T, nondeg_unit r B hu hcr hs T hst hi, ?_, ?_⟩
  · intro d
    calc
      _ = (T * a d).transpose * B * (T * a (s d)) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = T.transpose * ((r d).transpose * B * r (s d)) * T := by
        rw [← hT, ← hT, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ht,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc, hT]

end UnExt
end

section
namespace UnExt

private theorem det_inside {F k : Type} [Field F] [Field k] [Algebra F k]
    (L : Subalgebra F k) {m : ℕ} (M : Matrix (Fin m) (Fin m) k)
    (hM : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  rw [Matrix.det_apply]
  refine L.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact L.zsmul_mem (L.prod_mem (fun i _ => hM _ _)) _

private theorem extend_field {F k : Type} [Field F] [Field k] [Algebra F k]
    [Algebra.IsAlgebraic F k] (L : Subalgebra F k) (hL : FiniteDimensional F ↥L)
    (S : Set k) (hS : S.Finite) :
    ∃ K : Subalgebra F k, FiniteDimensional F ↥K ∧ L ≤ K ∧ S ⊆ K := by
  obtain ⟨s,hs⟩ : L.toSubmodule.FG := Module.Finite.iff_fg.mp hL
  let K := Algebra.adjoin F ((s : Set k) ∪ S)
  refine ⟨K,Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.union hS)
    (fun x _ => Algebra.IsAlgebraic.isIntegral.isIntegral x),?_,?_⟩
  · change L.toSubmodule ≤ K.toSubmodule
    rw [← hs]
    exact Submodule.span_le.mpr fun x hx => Algebra.subset_adjoin (Or.inl hx)
  · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)

theorem char_input (l : ℕ) [Fact l.Prime] {k H X : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [Group H]
    [TopologicalSpace H] {n m : ℕ} (r : H → M k n) (a : H →* M k m)
    (T : Rect k n m) (hint : ∀ h, r h * T = T * a h)
    (hinj : Function.Injective T.mulVec) (hc : Smooth r) (hf : Coeff l r)
    (I : X → Set H) (hr : Set.Finite {v : X | ∃ h ∈ I v, r h ≠ 1}) :
    Smooth a ∧ ∃ χ : H →* kˣ, (∀ h, (χ h : k) = (a h).det) ∧
      Continuous (fun h => (χ h : k)) ∧
      (∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥L ∧ ∀ h, (χ h : k) ∈ L) ∧
      Set.Finite {v : X | ∃ h ∈ I v, χ h ≠ 1} := by
  classical
  obtain ⟨s,hs⟩ := T.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let S := LinearMap.toMatrix' s
  have hST : S * T = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    unfold S
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hs x
  have hform (h : H) : S * r h * T = a h := by
    rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, hST, one_mul]
  have ha : Continuous a := by
    have hr' : Continuous r := continuous_matrix hc
    have hcont : Continuous (fun h => S * r h * T) :=
      (continuous_const.matrix_mul hr').matrix_mul continuous_const
    simpa only [hform] using hcont
  let χ : H →* kˣ := (Matrix.detMonoidHom.comp a).toHomUnits
  have hχ (h : H) : (χ h : k) = (a h).det := rfl
  refine ⟨fun i j => ha.matrix_elem i j,χ,hχ,ha.matrix_det,?_,?_⟩
  · obtain ⟨L,hL,hcoeff⟩ := hf
    let U := Set.range (fun x : Fin m × Fin n => S x.1 x.2)
    let V := Set.range (fun x : Fin n × Fin m => T x.1 x.2)
    obtain ⟨K,hK,hLK,hmem⟩ := extend_field L hL (U ∪ V)
      ((Set.finite_range _).union (Set.finite_range _))
    refine ⟨K,hK,fun h => ?_⟩
    rw [hχ, ← hform]
    apply det_inside
    intro i j
    rw [Matrix.mul_apply]
    refine K.sum_mem fun u _ => K.mul_mem ?_ (hmem (Or.inr ⟨(u,j),rfl⟩))
    rw [Matrix.mul_apply]
    exact K.sum_mem fun v _ => K.mul_mem (hmem (Or.inl ⟨(i,v),rfl⟩)) (hLK (hcoeff h v u))
  · apply hr.subset
    rintro v ⟨h,hI,hne⟩
    refine ⟨h,hI,fun he => hne (Units.ext ?_)⟩
    rw [hχ, ← hform,he,Matrix.mul_one,hST, Matrix.det_one,Units.val_one]

end UnExt
end

section
namespace UnExt

private theorem det_twisted {k D : Type} [Field k] [Group D] {m : ℕ}
    (s : D →* D) (a : D →* M k m) (X : M k m)
    (hu : IsUnit X) (hp : ∀ d, (a d).transpose * X * a (s d) = X)
    (x d : D) : (a d).det * (a (x * s d * x⁻¹)).det = 1 := by
  have hh : (a (x * s d * x⁻¹)).det = (a (s d)).det := by
    have hx : (a x).det * (a x⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    rw [map_mul,map_mul,Matrix.det_mul,Matrix.det_mul]
    calc
      _ = ((a x).det * (a x⁻¹).det) * (a (s d)).det := by ring
      _ = _ := by rw [hx,one_mul]
  rw [hh]
  have he := congrArg Matrix.det (hp d)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at he
  apply (X.isUnit_iff_isUnit_det.mp hu).mul_right_cancel
  rw [one_mul, mul_right_comm]
  exact he

theorem det_order {k W G : Type} [Field k] [Group W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {m : ℕ} (i : W →* G) (deg : W →* Multiplicative ℤ) (D : Subgroup G)
    (ho : IsOpen (D : Set G)) (hd : DenseRange i) (c : G) (hc : c ∉ D)
    (hcase : ∀ g : G, g ∈ D ∨ g*c⁻¹ ∈ D) (s : D →* D)
    (hs : ∀ d : D, (s d).val = c*d.val*c⁻¹)
    (a : D →* M k m) (ha : Smooth a) (X : M k m) (hu : IsUnit X)
    (hp : ∀ d, (a d).transpose * X * a (s d) = X)
    (χ : D.comap i →* kˣ)
    (he : ∀ h : D.comap i, (χ h : k) = (a ⟨i h.val,h.property⟩).det)
    (hfin : Set.Finite {z : kˣ | ∃ h : D.comap i, deg h.val = 1 ∧ z = χ h}) :
    ∃ q : ℕ, 0 < q ∧ ∀ d, (a d).det ^ q = 1 := by
  classical
  have hdo : IsOpen ((D : Set G)ᶜ) := (D.isClosed_of_isOpen ho).isOpen_compl
  obtain ⟨w,hw⟩ := hd.exists_mem_open hdo ⟨c,hc⟩
  let x : D := ⟨i w * c⁻¹,(hcase (i w)).resolve_left hw⟩
  let H := D.comap i
  let ι := fun h : H => (⟨i h.val,h.property⟩ : D)
  let S := (deg.comp H.subtype).ker.map χ
  have hS : (S : Set kˣ).Finite := by
    apply hfin.subset
    rintro z ⟨h,hh,hz⟩
    exact ⟨h,hh,hz.symm⟩
  have : Finite ↥S := hS.to_subtype
  have hsq (h : H) : (χ h)^2 ∈ S := by
    let t := x * s (ι h) * x⁻¹
    have ht : i (w * h.val * w⁻¹) = t.val := by
      simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, hs, x, ι, map_mul, map_inv]
      group
    let h' : H := ⟨w * h.val * w⁻¹,show i (w * h.val * w⁻¹) ∈ D by rw [ht]; exact t.property⟩
    have heq : ι h' = t := Subtype.ext ht
    have hχ : χ h * χ h' = 1 := by
      apply Units.ext
      rw [Units.val_mul, he, he, Units.val_one]
      change (a (ι h)).det * (a (ι h')).det = 1
      rw [heq]
      exact det_twisted s a X hu hp x (ι h)
    refine Subgroup.mem_map.mpr ⟨h * h'⁻¹,?_,?_⟩
    · change deg (h.val * (w * h.val * w⁻¹)⁻¹) = 1
      simp only [map_mul,map_inv]
      rw [mul_comm (deg w)]
      group
    · rw [map_mul,map_inv,inv_eq_of_mul_eq_one_left hχ,sq]
  refine ⟨2 * Nat.card ↥S,Nat.mul_pos (by decide) Nat.card_pos,fun d => ?_⟩
  refine (dense_sub i D ho hd).induction_on (p := fun y => (a y).det ^ (2 * Nat.card ↥S) = 1) d ?_ ?_
  · exact isClosed_eq (((continuous_matrix ha).matrix_det).pow _) continuous_const
  · intro h
    have ht : (⟨(χ h)^2,hsq h⟩ : S)^Nat.card ↥S = 1 := pow_card_eq_one'
    rw [← he, pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    exact congrArg (fun z : S => (z.val : k)) ht

end UnExt
end

theorem Conjectures.LanglandsBridges.EllipticUnitaryWeilExtension : (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      (W G : Type) [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
      [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
      (i : W →* G) (deg : W →* Multiplicative ℤ) (D : Subgroup G) (s : D →* D)
      (c : G) (u : D) (X : Type) (I : X → Subgroup W),
      0 < n → Continuous i → Function.Injective i → DenseRange i →
      Function.Surjective deg → IsOpen (deg.ker : Set W) → IsCompact (deg.ker : Set W) →
      (∀ (B : Type) [Group B] [Finite B] (f : W →* B),
        (IsOpen (f.ker : Set W) → ∃ h : G →* B, IsOpen (h.ker : Set G) ∧
          ∀ w, h (i w) = f w)) →
      IsOpen (D : Set G) → c ∉ D → (∀ g : G, g ∈ D ∨ g * c⁻¹ ∈ D) →
      (∀ d : D, (s d).val = c * d.val * c⁻¹) → u.val = c*c →
      let H := D.comap i
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let finiteCoeff := fun {A : Type} {m : ℕ} (r : A → M m) =>
        ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥L ∧
          ∀ x a b, r x a b ∈ L
      let smooth := fun {A : Type} [TopologicalSpace A] {m : ℕ} (r : A → M m) =>
        ∀ a b, Continuous (fun x => r x a b)
      let J : M n := Matrix.of fun a b =>
        if a.val + b.val + 1 = n then (-1 : k)^a.val else 0
      let act := fun (g : G) (A : M n) =>
        if g ∈ D then A else J * Matrix.transpose A⁻¹ * J⁻¹
      let stable := fun {A : Type} {m : ℕ} (r : A → M m)
          (U : Submodule k (Fin m → k)) =>
        ∀ (x : A) (v : Fin m → k), (v ∈ U → (r x).mulVec v ∈ U)
      (∀ χ : H →* kˣ,
        (Continuous (fun h => (χ h : k)) →
         (∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥L ∧
           ∀ h, (χ h : k) ∈ L) →
         Set.Finite {v : X | ∃ h : H, h.val ∈ I v ∧ χ h ≠ 1} →
         Set.Finite {z : kˣ | ∃ h : H, deg h.val = 1 ∧ z = χ h})) →
      ∀ r : W → M n, (r 1 = 1 → (∀ w, IsUnit (r w)) →
        (∀ v w, r (v*w) = r v * act (i v) (r w)) →
        smooth r → finiteCoeff r →
        Set.Finite {v : X | ∃ w ∈ I v, i w ∉ D ∨ r w ≠ 1} →
        (∀ U, (stable (fun h : H => r h.val) U →
          ∃ V, stable (fun h : H => r h.val) V ∧ IsCompl U V)) →
        Set.Finite {A : M n | IsUnit A ∧ ∀ w, A * r w = r w * act (i w) A} →
        ∃! P : G → M n, smooth P ∧ finiteCoeff P ∧
          (∀ w, P (i w) = r w) ∧ (∀ g, IsUnit (P g)) ∧
          (∀ g h, P (g*h) = P g * act g (P h)) ∧
          (∀ U, (stable (fun h : D => P h.val) U →
            ∃ V, stable (fun h : D => P h.val) V ∧ IsCompl U V)) ∧
          ∀ (m : ℕ) (a : D →* M m), (0 < m →
            (∀ U, (stable (fun d : D => a d) U → U = ⊥ ∨ U = ⊤)) →
            let B := Submodule.span k {A : Matrix (Fin n) (Fin m) k |
              ∀ d : D, P d.val * A = A * a d}
            B ≠ ⊥ →
              Module.finrank k ↥B = 1 ∧
              (∃ q : ℕ, 0 < q ∧ ∀ d, (a d).det ^ q = 1) ∧
              ∃ T : M m, IsUnit T ∧
                (∀ d : D, (a d).transpose * T * a (s d) = T) ∧
                T.transpose = ((-1 : k) ^ (n-1)) • (T * a u)))) := by
  classical
  intro l n _ k _ _ _ _ W G _ _ _ _ _ _ _ _ i deg D s c u X I
    _hn hi _inj hd _hdeg _hopen hk hf ho hc hcase hs hu
    H M finiteCoeff smooth J act stable hcl r h1 hr hmul hsm hcoef hram hcr hell
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  have hl : UnExt.law H r := by
    intro v w
    rw [hmul]
    exact congrArg (r v * ·) (UnExt.twist_pull D i v (r w))
  have he : UnExt.ell H r := by
    apply Set.Finite.subset hell
    rintro A ⟨ha,hA⟩
    refine ⟨ha,fun w => ?_⟩
    rw [hA]
    exact congrArg (r w * ·) (UnExt.twist_pull D i w A).symm
  obtain ⟨P,hP,hF,heq,hunit,hPL,hPC,hPE⟩ := UnExt.produce l i deg D hi hd hk hf ho c hc hcase
    r h1 hr hl hsm hcoef hcr he
  refine ⟨P,⟨hP,hF,heq,hunit,hPL,hPC,?_⟩,?_⟩
  · intro m a hm hir B hB
    have hp1 : P 1 = 1 := by rw [← map_one i,heq,h1]
    let R := UnExt.rest D P hp1 hPL
    obtain ⟨Y,hY,hy,hp,ht⟩ := UnExt.polar D c hc hcase s hs u hu P hPL hunit hPE R (fun _ => rfl)
    obtain ⟨hmul1,⟨T,hT,hiT⟩,Z,hZ,hpair,htr⟩ :=
      UnExt.block R Y hY hPC hy s u hp ht a hm hir hB
    refine ⟨hmul1,?_,Z,hZ,hpair,htr⟩
    let e : H →* D := (i.comp H.subtype).codRestrict D (fun h => h.property)
    have ce : Continuous e := (hi.comp continuous_subtype_val).subtype_mk _
    let I' (v : X) : Set D := {d | ∃ h : H, h.val ∈ I v ∧ e h = d}
    have hram' : Set.Finite {v : X | ∃ d ∈ I' v, R d ≠ 1} := by
      apply hram.subset
      rintro v ⟨d,⟨h,hh,rfl⟩,hne⟩
      refine ⟨h.val,hh,Or.inr ?_⟩
      exact fun hx => hne ((heq h.val).trans hx)
    have cf : UnExt.Coeff l R := by
      obtain ⟨L,hL,hl'⟩ := hF
      exact ⟨L,hL,fun d => hl' d.val⟩
    have cs : UnExt.Smooth R := fun x y => (hP x y).comp continuous_subtype_val
    obtain ⟨ha,χ,hχ,hcont,⟨K,hK,hKχ⟩,hfinite⟩ :=
      UnExt.char_input l R a T hT hiT cs cf I' hram'
    have hχfin : Set.Finite {v : X | ∃ h : H, h.val ∈ I v ∧ (χ.comp e) h ≠ 1} := by
      apply hfinite.subset
      rintro v ⟨h,hh,hne⟩
      exact ⟨e h,⟨h,hh,rfl⟩,hne⟩
    have hb := hcl (χ.comp e) (hcont.comp ce) ⟨K,hK,fun h => hKχ (e h)⟩ hχfin
    exact UnExt.det_order i deg D ho hd c hc hcase s hs a ha Z hZ hpair (χ.comp e)
      (fun h => hχ (e h)) hb
  · intro Q hQ
    exact hd.equalizer (continuous_matrix hQ.1) (continuous_matrix hP)
      (funext fun w => (hQ.2.2.1 w).trans (heq w).symm)
