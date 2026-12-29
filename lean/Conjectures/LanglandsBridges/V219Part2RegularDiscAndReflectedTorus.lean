import Mathlib

namespace ToroDisc

abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K

variable {K : Type} [Field K]

private def basis (u : K) : Mat K := !![u, -u; 1, 1]
private def splitDiag (v : K) : Mat K := !![v, 0; 0, -v]
private def scale (r : Kˣ) : Mat K := !![(r : K), 0; 0, 1]
private def entries (A : Subring K) (m : Mat K) : Prop := ∀ i j, m i j ∈ A

private lemma scale_det (r : Kˣ) : (scale r).det ≠ 0 := by
  simp [scale, Matrix.det_fin_two]

private lemma scale_one : scale (1 : Kˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale]

private lemma scale_inverse (r : Kˣ) : scale r * scale r⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scale, Matrix.mul_apply, Fin.sum_univ_two]

private lemma scale_entries (A : Subring K) (r : Kˣ) (hr : (r : K) ∈ A) :
    entries A (scale r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [scale, hr]

private lemma scale_commutes (v : K) (r : Kˣ) : Commute (scale r) (splitDiag v) := by
  show scale r * splitDiag v = splitDiag v * scale r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scale, splitDiag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma diagonal_of_commute [CharZero K] {v : K} (hv : v ≠ 0)
    {m : Mat K} (hm : Commute m (splitDiag v)) :
    ∀ i j, i ≠ j → m i j = 0 := by
  intro i j hij
  have e := congrArg (fun n : Mat K => n i j) hm.eq
  have h2 : (2 : K) * v ≠ 0 := mul_ne_zero (by norm_num) hv
  apply mul_left_cancel₀ h2
  rw [mul_zero]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [splitDiag, Matrix.mul_apply, Fin.sum_univ_two] at e
    change 2 * v * m 0 1 = 0
    linear_combination -e
  · simp [splitDiag, Matrix.mul_apply, Fin.sum_univ_two] at e
    change 2 * v * m 1 0 = 0
    linear_combination e
  · exact (hij rfl).elim

private lemma swap_basis {Q J W V : Mat K} (hw : W * V = 1) (hv : V * W = 1)
    (h : Q * W = W * J) : J * V = V * Q := by
  calc
    J * V = V * (W * J) * V := by rw [← mul_assoc V W J, hv, one_mul]
    _ = V * Q := by rw [← h, mul_assoc V, mul_assoc Q, hw, mul_one]

private lemma move_commute {Q J W V m : Mat K}
    (h : Q * W = W * J) (h' : J * V = V * Q) (hm : Commute m Q) :
    Commute (V * m * W) J := by
  show V * m * W * J = J * (V * m * W)
  rw [mul_assoc (V*m) W J, ← h, ← mul_assoc (V*m) Q W, mul_assoc V m Q, hm.eq,
    ← mul_assoc V Q m, ← h']
  simp only [mul_assoc]

private lemma conjugate_product {G : Type} [Group G] {w z : G} (hz : Commute w z)
    (y a : G) : y*w*(a*z)*(y*w)⁻¹ = y*(w*a*w⁻¹*z)*y⁻¹ := by
  rw [mul_inv_rev, mul_assoc (w*a) w⁻¹ z, hz.inv_left.eq]
  simp only [mul_assoc]

-- Acting on the two columns of the eigenbasis avoids expanding matrix inverses.
private def reflected (u : K) (r : Kˣ) : Mat K :=
  !![((r : K)+1)/2, u*((r : K)-1)/2;
     ((r : K)-1)/u/2, ((r : K)+1)/2]

private lemma reflected_action [CharZero K] {u : K} (hu : u ≠ 0) (r : Kˣ) :
    reflected u r * basis u = basis u * scale r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflected, basis, scale, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private lemma reflected_entries {A : Subring K} {u : K} (hu : u ∈ A)
    (h2 : (2 : K)⁻¹ ∈ A) {r : Kˣ} (hr : (r : K) ∈ A)
    (he : ((r : K)-1)/u ∈ A) : entries A (reflected u r) := by
  have half (x : K) (hx : x ∈ A) : x / 2 ∈ A := by
    rw [div_eq_mul_inv]
    exact A.mul_mem hx h2
  intro i j
  fin_cases i <;> fin_cases j
  · exact half _ (A.add_mem hr A.one_mem)
  · exact half _ (A.mul_mem hu (A.sub_mem hr A.one_mem))
  · exact half _ he
  · exact half _ (A.add_mem hr A.one_mem)

private lemma integral_pair [CharZero K] {A : Subring K} {u : K} (hu : u ≠ 0)
    (hua : u ∈ A) (h2 : (2 : K)⁻¹ ∈ A) {r : Kˣ} (hr : (r : K) ∈ A)
    (hi : (r : K)⁻¹ ∈ A) (he : ((r : K)-1)/u ∈ A)
    {V : Mat K} (hv : basis u * V = 1) :
    ∃ n : Mat K, basis u * scale r * V * n = 1 ∧
      entries A (basis u * scale r * V) ∧ entries A n := by
  have form (s : Kˣ) : basis u * scale s * V = reflected u s := by
    rw [← reflected_action hu, mul_assoc, hv, mul_one]
  have back : (((r⁻¹ : Kˣ) : K)-1)/u ∈ A := by
    have eq : (((r⁻¹ : Kˣ) : K)-1)/u = -((r : K)⁻¹ * (((r : K)-1)/u)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [r.ne_zero]
      ring
    rw [eq]
    exact A.neg_mem (A.mul_mem hi he)
  rw [form]
  refine ⟨reflected u r⁻¹, ?_, reflected_entries hua h2 hr he,
    reflected_entries hua h2 (r := r⁻¹) (by simpa only [Units.val_inv_eq_inv_val] using hi) back⟩
  rw [← form r⁻¹, ← mul_assoc, ← mul_assoc, reflected_action hu, mul_assoc (basis u),
    scale_inverse, mul_one, hv]

private lemma reflected_congruence {A : Subring K} {u : K} (hu : u ≠ 0)
    (σ : K ≃+* K) (hσ : ∀ v ∈ A, (σ v - v)/u ∈ A)
    {I : Type} {a j : I} {h : I → ℤ} (ha : h a = 2) (hj : h j = -1)
    (x : I → Kˣ) (hx : (x j : K) ∈ A) (hi : (x j : K)⁻¹ ∈ A)
    (hf : ∀ i, Units.map σ.toMonoidHom (x i) *
      Units.map σ.toMonoidHom (x a) ^ (-h i) = x i) :
    ((x a : K)-1)/u ∈ A := by
  have ea := hf a
  rw [ha] at ea
  have ex : Units.map σ.toMonoidHom (x a) = (x a)⁻¹ := by
    have aux (w : Kˣ) : w * w ^ (-(2 : ℤ)) = w⁻¹ := by group
    rw [aux] at ea
    simpa using congrArg Inv.inv ea
  have ej := hf j
  rw [hj, neg_neg, zpow_one, ex] at ej
  have rel : σ (x j : K) = (x j : K) * (x a : K) :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp ej)
  have eq : ((x a : K)-1)/u = ((σ (x j : K) - (x j : K))/u) * (x j : K)⁻¹ := by
    rw [rel]
    field_simp [(x j).ne_zero]
  rw [eq]
  exact A.mul_mem (hσ _ hx) hi

end ToroDisc

open ToroDisc

theorem Conjectures.LanglandsBridges.V219Part2RegularDiscAndReflectedTorus : (by
  classical
  exact
    ∀ (G V K I : Type) [Group G] [MulAction G V] [Field K] [CharZero K]
      (A : Subring K) (σ : K ≃+* K) (τ : G ≃* G) (t u : K)
      (U : Subgroup G) (intg : Set V) (φ κ : V) (l : ℕ)
      (dim : V → ℕ) (ram : Bool) (d : K),
      let M := Matrix (Fin 2) (Fin 2) K
      let X := I → Kˣ
      let invA := fun x : K => x ∈ A ∧ x⁻¹ ∈ A
      let integral := fun x : K => ∃ (n : ℕ) (c : Fin n → K),
        (∀ i, c i ∈ A) ∧ x^n + (∑ i, c i * x^i.val) = 0
      let small := fun x : K => ∃ y ∈ A, x = t*y
      let good := fun m : M => ∀ i j, m i j ∈ A
      let H : M := !![u, -u; 1, 1]
      let P : M := !![0, 1; 1, 0]
      let D := fun x : Kˣ => ( !![(x : K), 0; 0, 1] : M)
      let Q : M := if ram = true then !![0, u^2; 1, 0] else !![1, 0; 0, -1]
      φ ∈ intg → (∀ x, integral x → x ∈ A) → (2 : K)⁻¹ ∈ A → t ≠ 0 → u ≠ 0 → u ∈ A → σ u = -u →
      (∀ x ∈ A, (σ x - x) / u ∈ A) →
      (ram = true → ¬ ∃ y ∈ A, d = t^2*y) →
      (∀ g : G, τ g = g → g⁻¹ • φ ∈ intg →
        (if ram = true then ∃ a b c z : K,
          a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ z ∈ A ∧ d = (a^2 + b*c)*z ∧
          (dim (g⁻¹ • φ) = l ↔ ¬ (small a ∧ small b ∧ small c))
        else dim (g⁻¹ • φ) = l)) →
      (∀ v ∈ intg, dim v = l → (∃ g : G, τ g = g ∧ g⁻¹ • φ = v) →
        ∃ k ∈ U, τ k = k ∧ k • κ = v) →
      (∀ k ∈ U, τ k = k → k • φ ∈ intg) →
      (dim φ = l ∧
        (∀ g : G, τ g = g →
          (g⁻¹ • φ ∈ intg ↔ ∃ z k : G,
            τ z = z ∧ z • φ = φ ∧ k ∈ U ∧ τ k = k ∧ g = z*k))) ∧
      ∀ (a : I) (h : I → ℤ) (T : X →* G)
        (e : M → G) (y : G),
        let twist := fun x : X => fun i => x i * x a ^ (-h i)
        let conj := fun (m : G) (x : X) => m * T x * m⁻¹
        let p := y * (if ram = true then e H else 1)
        h a = 2 → (∃ j, h j = -1) →
        Function.Injective T → y ∈ U → τ y = y →
        (∀ x, τ (T x) = T (fun i => Units.map σ.toMonoidHom (x i))) →
        (∀ x, (T x ∈ U ↔ ∀ i, invA (x i : K))) →
        (∀ g x, conj g x ∈ U → ∀ i,
          integral (x i : K) ∧ integral ((x i : K)⁻¹)) →
        (∀ m n : M, m.det ≠ 0 → n.det ≠ 0 → e (m*n) = e m * e n) →
        (∀ m : M, m.det ≠ 0 → τ (e m) = e (m.map σ)) →
        (∀ m n : M, m*n = 1 → good m → good n → e m ∈ U) →
        (∀ x, e P * T x * (e P)⁻¹ = T (twist x)) →
        (∀ (m : M) x, m.det ≠ 0 → Commute (e m) (T x * (e (D (x a)))⁻¹)) →
        (∀ x, ∃ z : X, z a = 1 ∧ T x = e (D (x a)) * T z) →
        (∀ m : M, m.det ≠ 0 → (∀ i j, i ≠ j → m i j = 0) → ∃ x, T x = e m) →
        (∀ g : G, g • φ = φ ↔ ∃ (m : M) (z : X),
          m.det ≠ 0 ∧ Commute m Q ∧ z a = 1 ∧ g = y * (e m * T z) * y⁻¹) →
        (∀ g : G, g • φ = φ ↔ ∃! x : X, g = conj p x) ∧
        (∀ x, τ (conj p x) =
          conj p (if ram = true then twist (fun i => Units.map σ.toMonoidHom (x i))
            else fun i => Units.map σ.toMonoidHom (x i))) ∧
        (∀ x, τ (conj p x) = conj p x →
          (conj p x ∈ U ↔ ∀ i, invA (x i : K)))) := by
  classical
  intro G V K I _ _ _ _ A σ τ t u U intg φ κ l dim ram d M X invA integral small
    good H P D Q hφ hint h2 _ hu hua hσu hσA hbad hdisc horbit hkeep
  have regular (g : G) (hg : τ g = g) (hv : g⁻¹ • φ ∈ intg) :
      dim (g⁻¹ • φ) = l := by
    have localData := hdisc g hg hv
    split at localData
    · rename_i hr
      obtain ⟨a,b,c,z,_,_,_,hz,eq,hreg⟩ := localData
      apply hreg.mpr
      rintro ⟨⟨r,hrA,er⟩,⟨s,hsA,es⟩,⟨v,hvA,ev⟩⟩
      refine hbad hr ⟨(r^2 + s*v)*z, A.mul_mem (A.add_mem (A.pow_mem hrA 2)
        (A.mul_mem hsA hvA)) hz, ?_⟩
      rw [eq, er, es, ev]
      ring
    · exact localData
  have base : dim φ = l := by
    simpa using regular 1 (map_one τ) (by simpa using hφ)
  refine ⟨⟨base, ?_⟩, ?_⟩
  · obtain ⟨b, hb, tb, eb⟩ := horbit φ hφ base ⟨1, map_one τ, by simp⟩
    intro g tg
    constructor
    · intro hv
      obtain ⟨k, hk, tk, ek⟩ := horbit _ hv (regular g tg hv) ⟨g,tg,rfl⟩
      refine ⟨g*k*b⁻¹, b*k⁻¹, by rw [map_mul, map_mul, map_inv, tg, tk, tb],
        ?_, U.mul_mem hb (U.inv_mem hk), by rw [map_mul, map_inv, tb, tk], by group⟩
      have back : b⁻¹ • φ = κ := by rw [← eb, inv_smul_smul]
      rw [mul_smul, back, mul_smul, ek, smul_inv_smul]
    · rintro ⟨z,k,_,hz,hk,tk,rfl⟩
      have back : z⁻¹ • φ = φ := (inv_smul_eq_iff.mpr hz.symm)
      rw [mul_inv_rev, mul_smul, back]
      exact hkeep _ (U.inv_mem hk) (by rw [map_inv, tk])
  intro a h T e y twist conj p ha hj inj hy ty tT hT hInt emul te eint flip
    central decomp lift stab
  have eone : e 1 = 1 := by
    have eq := emul 1 1 (by simp) (by simp)
    rw [one_mul] at eq
    exact mul_left_cancel (eq.symm.trans (mul_one (e 1)).symm)
  have hH : H.det ≠ 0 := by
    have eq : H.det = 2 * u := by
      simp [H, Matrix.det_fin_two]
      ring
    rw [eq]
    exact mul_ne_zero (by norm_num) hu
  let W : M := if ram = true then H else 1
  let R : M := W⁻¹
  let v : K := if ram = true then u else 1
  have hv : v ≠ 0 := by unfold v; split <;> simp [hu]
  have hW : W.det ≠ 0 := by unfold W; split <;> simp [hH]
  have hWR : W * R = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW)
  have hRW : R * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hW)
  have hR : R.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hWR).ne_zero
  have eR : e R = (e W)⁻¹ := by
    have eq := (emul W R hW hR).symm
    rw [hWR, eone] at eq
    exact (inv_eq_of_mul_eq_one_right eq).symm
  have hp : p = y * e W := by
    unfold p W
    split <;> simp [eone]
  have changeBasis : Q * W = W * splitDiag v := by
    by_cases hr : ram = true
    · simp only [Q, W, v, hr, ite_true]
      change (!![0,u^2;1,0] : Mat K) * basis u = basis u * splitDiag u
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [basis, splitDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · simp [Q, W, v, hr, splitDiag]
  have opposite := swap_basis hWR hRW changeBasis
  have inject : Function.Injective (conj p) := by
    intro x z eq
    exact inj (mul_left_cancel (mul_right_cancel eq))
  have torus (x z : X) (hz : z a = 1) (m : M) (hm : m.det ≠ 0)
      (eq : T x = e m * T z) :
      conj p x = y * (e (W*m*R) * T z) * y⁻¹ := by
    have hD : D 1 = 1 := scale_one
    have comm := central W z hW
    rw [hz, hD, eone, inv_one, mul_one] at comm
    have hwm : (W*m).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hW hm
    unfold conj
    rw [hp, eq, emul _ _ hwm hR, emul _ _ hW hm, eR]
    exact conjugate_product comm y (e m)
  have equivariance (x : X) :
      τ (conj p x) = conj p (if ram = true then twist (fun i => Units.map σ.toMonoidHom (x i))
        else fun i => Units.map σ.toMonoidHom (x i)) := by
    unfold conj
    rw [map_mul, map_mul, map_inv, tT]
    by_cases hr : ram = true
    · have hP : P.det ≠ 0 := by simp [P, Matrix.det_fin_two]
      have hHP : H.map σ = H * P := by
        change (basis u).map σ = basis u * (!![0,1;1,0] : Mat K)
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [basis, hσu, Matrix.mul_apply, Fin.sum_univ_two]
      have tp : τ p = p * e P := by
        simp only [p, ite_eq_left hr, map_mul, ty, te H hH, hHP, emul H P hH hP, mul_assoc]
      rw [ite_eq_left hr, tp, ← flip]
      group
    · have tp : τ p = p := by simp [p, hr, ty]
      rw [ite_eq_right hr, tp]
  refine ⟨?_, equivariance, ?_⟩
  · intro g
    rw [stab]
    constructor
    · rintro ⟨m,z,hm,hmQ,hz,rfl⟩
      have hN : (R*m*W).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero hR hm) hW
      have diag := diagonal_of_commute hv (move_commute changeBasis opposite hmQ)
      obtain ⟨x,hx⟩ := lift _ hN diag
      have eq := torus (x*z) z hz _ hN (by rw [map_mul, hx])
      have cancel : W*(R*m*W)*R = m := by
        simp only [mul_assoc, hWR, mul_one]
        rw [← mul_assoc, hWR, one_mul]
      rw [cancel] at eq
      exact ⟨x*z, eq.symm, fun b hb => inject (hb.symm.trans eq.symm)⟩
    · rintro ⟨x,rfl,_⟩
      obtain ⟨z,hz,eq⟩ := decomp x
      refine ⟨W*D (x a)*R, z, ?_, ?_, hz, torus x z hz _ (scale_det (x a)) eq⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero hW (scale_det (x a))) hR
      · exact move_commute opposite changeBasis (scale_commutes v (x a))
  · intro x hfix
    constructor
    · intro member i
      obtain ⟨hi,hj⟩ := hInt _ _ member i
      exact ⟨hint _ hi, hint _ hj⟩
    · intro hx
      obtain ⟨z,hz,eq⟩ := decomp x
      have hr := hx a
      have hD : e (D (x a)) ∈ U :=
        eint _ _ (scale_inverse (x a)) (scale_entries A (x a) hr.1)
          (scale_entries A (x a)⁻¹ (by simpa only [Units.val_inv_eq_inv_val] using hr.2))
      have hZ : T z ∈ U := by
        have hm := U.mul_mem (U.inv_mem hD) ((hT x).mpr hx)
        rwa [eq, inv_mul_cancel_left] at hm
      have hm : e (W*D (x a)*R) ∈ U := by
        by_cases hram : ram = true
        · obtain ⟨j,hj'⟩ := hj
          have fixed := inject ((equivariance x).symm.trans hfix)
          rw [ite_eq_left hram] at fixed
          have residue := reflected_congruence hu σ hσA ha hj' x (hx j).1 (hx j).2
            (fun i => congrFun fixed i)
          have hwh : W = H := ite_eq_left hram
          rw [hwh] at hWR ⊢
          obtain ⟨n,prod,gm,gn⟩ := integral_pair hu hua h2 hr.1 hr.2 residue hWR
          exact eint _ n prod gm gn
        · have hw : W = 1 := ite_eq_right hram
          rw [hw, one_mul] at hWR
          rw [hw, hWR, one_mul, mul_one]
          exact hD
      rw [torus x z hz _ (scale_det (x a)) eq]
      exact U.mul_mem (U.mul_mem hy (U.mul_mem hm hZ)) (U.inv_mem hy)
