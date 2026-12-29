import Mathlib

namespace RootSeat

theorem infinity : (by
  classical
  exact
    ∀ (k F G : Type) [Field k] [CharP k 2] [Field F] [Algebra k F] [Group G]
      (O : Subring F) (t : F) (U : Subgroup G),
      let C := algebraMap k F
      let T := Fin 4 → ℤ
      let M := Matrix (Fin 2) (Fin 2) F
      let pos := fun c : F => (!![1, c; 0, 1] : M)
      let neg := fun c : F => (!![1, 0; c, 1] : M)
      let eu := fun h : T => (![h 3, h 0 - h 3, -h 0 + h 1 - h 3,
        -h 1 + 2*h 2 - h 3] : T)
      let pair := fun a b : T => ∑ i, eu a i * eu b i
      let dom := fun h : T =>
        let v := eu h
        0 ≤ v 3 ∧ v 3 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 + v 2 + v 3 ≤ v 0
      t ≠ 0 → t ∈ O → t⁻¹ ∉ O → (∀ c, C c ∈ O) →
      ∀ (tor : T → G) (sl : T → M → G) (cartan : G → T),
        (∀ h l, tor (h+l) = tor h * tor l) →
        (∀ h, (dom h → cartan (tor h) = h)) →
        (∀ g u v, (u ∈ U → v ∈ U → cartan (u*g*v) = cartan g)) →
        (∀ a, (pair a a = 2 →
          (∀ A B : M, (A.det = 1 → B.det = 1 → sl a (A*B) = sl a A * sl a B)) ∧
          (∀ A : M, (A.det = 1 → (sl a A ∈ U ↔ ∀ i j, A i j ∈ O))) ∧
          sl a (!![t, 0; 0, t⁻¹] : M) = tor a ∧
          ∀ (h : T) (c : F),
            (tor h)⁻¹ * sl a (pos c) * tor h =
              sl a (pos (t^(-pair a h) * c)) ∧
            (tor h)⁻¹ * sl a (neg c) * tor h =
              sl a (neg (t^(pair a h) * c)))) →
        ∀ (x y h : T) (d : ℤ) (b : k), pair x x = 2 → pair y y = 2 → pair y h = 1 →
          (sl y (pos (C b * t)) * sl x (neg (C 0 * t^(-d))) * tor h)⁻¹ * tor h ∈ U) := by
  intro k F G _ _ _ _ _ O t U C T M pos neg eu pair dom ht _ _ hc
    tor sl cartan _ _ _ hs x y h d b hxx hyy hyh
  have conj (a b c : G) :
      (a * b * c)⁻¹ * c = ((c⁻¹ * a * c) * (c⁻¹ * b * c))⁻¹ := by group
  rw [conj, ((hs y hyy).2.2.2 h _).1, ((hs x hxx).2.2.2 h _).2,
    hyh, zpow_neg, zpow_one, map_zero, zero_mul, mul_zero,
    show t⁻¹ * (C b * t) = C b by field_simp]
  apply U.inv_mem
  apply U.mul_mem
  · have hd : (pos (C b)).det = 1 := by simp [pos, Matrix.det_fin_two]
    apply ((hs y hyy).2.1 _ hd).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pos, hc]
  · have hd : (neg 0).det = 1 := by simp [neg, Matrix.det_fin_two]
    apply ((hs x hxx).2.1 _ hd).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [neg]

end RootSeat

namespace RootSeat

theorem transition : (by
  classical
  exact
    ∀ (k F G : Type) [Field k] [CharP k 2] [Field F] [Algebra k F] [Group G]
      (O : Subring F) (t : F) (U : Subgroup G),
      let C := algebraMap k F
      let T := Fin 4 → ℤ
      let M := Matrix (Fin 2) (Fin 2) F
      let pos := fun c : F => (!![1, c; 0, 1] : M)
      let neg := fun c : F => (!![1, 0; c, 1] : M)
      let eu := fun h : T => (![h 3, h 0 - h 3, -h 0 + h 1 - h 3,
        -h 1 + 2*h 2 - h 3] : T)
      let pair := fun a b : T => ∑ i, eu a i * eu b i
      let dom := fun h : T =>
        let v := eu h
        0 ≤ v 3 ∧ v 3 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 + v 2 + v 3 ≤ v 0
      t ≠ 0 → t ∈ O → t⁻¹ ∉ O → (∀ c, C c ∈ O) →
      ∀ (tor : T → G) (sl : T → M → G) (cartan : G → T),
        (∀ h l, tor (h+l) = tor h * tor l) →
        (∀ h, (dom h → cartan (tor h) = h)) →
        (∀ g u v, (u ∈ U → v ∈ U → cartan (u*g*v) = cartan g)) →
        (∀ a, (pair a a = 2 →
          (∀ A B : M, (A.det = 1 → B.det = 1 → sl a (A*B) = sl a A * sl a B)) ∧
          (∀ A : M, (A.det = 1 → (sl a A ∈ U ↔ ∀ i j, A i j ∈ O))) ∧
          sl a (!![t, 0; 0, t⁻¹] : M) = tor a ∧
          ∀ (h : T) (c : F),
            (tor h)⁻¹ * sl a (pos c) * tor h =
              sl a (pos (t^(-pair a h) * c)) ∧
            (tor h)⁻¹ * sl a (neg c) * tor h =
              sl a (neg (t^(pair a h) * c)))) →
        ∀ (x h l : T) (d : ℤ) (g : G) (q : k),
          pair x x = 2 → pair x h = d-1 → l = h+x → q ≠ 0 →
          (g * sl x (neg (C q⁻¹ * t^(-d))) * tor h)⁻¹ *
            (g * sl x (pos (C q * t^d)) * tor l) ∈ U) := by
  classical
  intro k F G _ _ _ _ _ O t U C T M pos neg eu pair dom ht hO _ hC
    tor sl cartan htor _ _ hsl x h l d g q hx hx' hl hq
  obtain ⟨hm, hu, htori, conj⟩ := hsl x hx
  let A := neg (C q⁻¹ * t^(-d))
  let B := pos (C q * t^d)
  let P := neg (C q⁻¹ * t⁻¹)
  let Q := pos (C q * t)
  let D : M := !![t, 0; 0, t⁻¹]
  let K : M := !![t, C q; -C q⁻¹, 0]
  have hA : sl x A * tor h = tor h * sl x P := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    unfold A P
    rw [(conj h _).2, hx', mul_left_comm, ← zpow_add₀ ht,
      show d - 1 + -d = -(1 : ℤ) by omega, zpow_neg_one]
  have hB : sl x B * tor h = tor h * sl x Q := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    unfold B Q
    rw [(conj h _).1, hx', mul_left_comm, ← zpow_add₀ ht,
      show -(d-1) + d = (1 : ℤ) by omega, zpow_one]
  have hq' : C q ≠ 0 := (map_ne_zero_iff C C.injective).mpr hq
  have hK : K.det = 1 := by
    simp [K, Matrix.det_fin_two, map_inv₀, hq']
  have hD : D.det = 1 := by simp [D, Matrix.det_fin_two, ht]
  have hP : P.det = 1 := by simp [P, neg, Matrix.det_fin_two]
  have hQ : Q.det = 1 := by simp [Q, pos, Matrix.det_fin_two]
  have he : P * K = Q * D := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [P, K, Q, D, pos, neg, map_inv₀, mul_assoc, ht]
    field_simp
  have he' : sl x P * sl x K = sl x Q * tor x := by
    rw [← hm P K hP hK, he, hm Q D hQ hD]
    exact congrArg (sl x Q * ·) htori
  have hKmem : sl x K ∈ U := by
    apply (hu K hK).mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hO
    · exact hC q
    · exact O.neg_mem (hC q⁻¹)
    · exact O.zero_mem
  have hid : g * sl x B * tor l = g * sl x A * tor h * sl x K := by
    rw [hl, htor, ← mul_assoc, mul_assoc g (sl x B), hB, mul_assoc g (sl x A), hA]
    simp only [mul_assoc, he']
  change (g * sl x A * tor h)⁻¹ * (g * sl x B * tor l) ∈ U
  rw [hid, inv_mul_cancel_left]
  exact hKmem

end RootSeat

namespace RootSeat

theorem separate : (by
  classical
  exact
    ∀ (k F G : Type) [Field k] [CharP k 2] [Field F] [Algebra k F] [Group G]
      (O : Subring F) (t : F) (U : Subgroup G),
      let C := algebraMap k F
      let T := Fin 4 → ℤ
      let M := Matrix (Fin 2) (Fin 2) F
      let pos := fun c : F => (!![1, c; 0, 1] : M)
      let neg := fun c : F => (!![1, 0; c, 1] : M)
      let eu := fun h : T => (![h 3, h 0 - h 3, -h 0 + h 1 - h 3,
        -h 1 + 2*h 2 - h 3] : T)
      let pair := fun a b : T => ∑ i, eu a i * eu b i
      let dom := fun h : T =>
        let v := eu h
        0 ≤ v 3 ∧ v 3 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 + v 2 + v 3 ≤ v 0
      t ≠ 0 → t ∈ O → t⁻¹ ∉ O → (∀ c, C c ∈ O) →
      ∀ (tor : T → G) (sl : T → M → G) (cartan : G → T),
        (∀ h l, tor (h+l) = tor h * tor l) →
        (∀ h, (dom h → cartan (tor h) = h)) →
        (∀ g u v, (u ∈ U → v ∈ U → cartan (u*g*v) = cartan g)) →
        (∀ a, (pair a a = 2 →
          (∀ A B : M, (A.det = 1 → B.det = 1 → sl a (A*B) = sl a A * sl a B)) ∧
          (∀ A : M, (A.det = 1 → (sl a A ∈ U ↔ ∀ i j, A i j ∈ O))) ∧
          sl a (!![t, 0; 0, t⁻¹] : M) = tor a ∧
          ∀ (h : T) (c : F),
            (tor h)⁻¹ * sl a (pos c) * tor h =
              sl a (pos (t^(-pair a h) * c)) ∧
            (tor h)⁻¹ * sl a (neg c) * tor h =
              sl a (neg (t^(pair a h) * c)))) →
        ∀ (x l : T) (d : ℤ) (g : G) (q r : k),
          pair x x = 2 → pair x l = d+1 →
          (g * sl x (pos (C q * t^d)) * tor l)⁻¹ *
            (g * sl x (pos (C r * t^d)) * tor l) ∈ U → q = r) := by
  classical
  intro k F G _ _ _ _ _ O t U C T M pos neg eu pair dom ht _ hti hc
    tor sl cartan _ _ _ hs x l d g q r hx hl hm
  obtain ⟨hmul, hmem, _, hconj⟩ := hs x hx
  have hdet (u : F) : (pos u).det = 1 := by
    simp [pos, Matrix.det_fin_two]
  have hdiff : (sl x (pos (C q * t^d)))⁻¹ * sl x (pos (C r * t^d)) =
      sl x (pos (C (r-q) * t^d)) := by
    rw [inv_mul_eq_iff_eq_mul, ← hmul _ _ (hdet _) (hdet _)]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pos]
    ring
  have hm' : (tor l)⁻¹ * ((sl x (pos (C q * t^d)))⁻¹ * sl x (pos (C r * t^d))) *
      tor l ∈ U := by
    convert hm using 1
    group
  have hexp : t^(-pair x l) * (C (r-q) * t^d) = C (r-q) * t⁻¹ := by
    rw [mul_left_comm, ← zpow_add₀ ht, hl, show -(d+1)+d = (-1 : ℤ) by omega, zpow_neg_one]
  rw [hdiff, (hconj l _).1, hexp, hmem _ (hdet _)] at hm'
  have hr : C (r-q) * t⁻¹ ∈ O := by
    simpa [pos] using hm' 0 1
  by_contra hne
  have hne' : r - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  apply hti
  have hi := O.mul_mem (hc (r-q)⁻¹) hr
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at hi

end RootSeat

theorem Conjectures.LanglandsBridges.TwoRootLinesCommonLattice : (by
  classical
  exact
    ∀ (k F G : Type) [Field k] [CharP k 2] [Field F] [Algebra k F] [Group G]
      (O : Subring F) (t : F) (U : Subgroup G),
      let C := algebraMap k F
      let T := Fin 4 → ℤ
      let M := Matrix (Fin 2) (Fin 2) F
      let pos := fun c : F => (!![1, c; 0, 1] : M)
      let neg := fun c : F => (!![1, 0; c, 1] : M)
      let eu := fun h : T => (![h 3, h 0 - h 3, -h 0 + h 1 - h 3,
        -h 1 + 2*h 2 - h 3] : T)
      let pair := fun a b : T => ∑ i, eu a i * eu b i
      let dom := fun h : T =>
        let v := eu h
        0 ≤ v 3 ∧ v 3 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 + v 2 + v 3 ≤ v 0
      t ≠ 0 → t ∈ O → t⁻¹ ∉ O → (∀ c, C c ∈ O) →
      ∀ (tor : T → G) (sl : T → M → G) (cartan : G → T),
        (∀ h l, tor (h+l) = tor h * tor l) →
        (∀ h, (dom h → cartan (tor h) = h)) →
        (∀ g u v, (u ∈ U → v ∈ U → cartan (u*g*v) = cartan g)) →
        (∀ a, (pair a a = 2 →
          (∀ A B : M, (A.det = 1 → B.det = 1 → sl a (A*B) = sl a A * sl a B)) ∧
          (∀ A : M, (A.det = 1 → (sl a A ∈ U ↔ ∀ i j, A i j ∈ O))) ∧
          sl a (!![t, 0; 0, t⁻¹] : M) = tor a ∧
          ∀ (h : T) (c : F),
            (tor h)⁻¹ * sl a (pos c) * tor h =
              sl a (pos (t^(-pair a h) * c)) ∧
            (tor h)⁻¹ * sl a (neg c) * tor h =
              sl a (neg (t^(pair a h) * c)))) →
        ∀ (b α : k), α ≠ 0 →
          let th : T := ![2,3,2,1]
          let nu : T := ![2,4,3,2]
          let r : T := ![0,1,1,1]
          let a : T := ![1,0,0,0]
          let root := fun i : Bool => if i then r else th
          let top := fun i : Bool => if i then nu else th + th
          let lead := fun i : Bool =>
            if i then sl (a+r) (pos (C α*t)) else sl a (pos (C b*t))
          let d := fun i : Bool => if i then (1 : ℤ) else 3
          let affine := fun (i : Bool) (q : k) =>
            lead i * sl (root i) (pos (C q * t^(d i))) * tor (top i)
          let other := fun (i : Bool) (v : k) =>
            lead i * sl (root i) (neg (C v * t^(-d i))) * tor th
          let same := fun g h : G => g⁻¹ * h ∈ U
          let point : Option (Bool × k) → G :=
            fun z => z.elim (tor th) (fun p => affine p.1 p.2)
          (∀ i : Bool, same (other i 0) (tor th) ∧
            ∀ q : k, (q ≠ 0 → same (other i q⁻¹) (affine i q))) ∧
          (∀ x y, (same (point x) (point y) ↔ x = y))) := by
  classical
  intro k F G _ _ _ _ _ O t U C T M pos neg eu pair dom ht htO hti hC tor sl cartan
    htor hdom hcart hsl b α _ th nu r a root top lead d affine other same point
  have rr (i : Bool) : pair (root i) (root i) = 2 := by
    cases i <;> decide
  have rt (i : Bool) : pair (root i) th = d i - 1 := by
    cases i <;> decide
  have rl (i : Bool) : pair (root i) (top i) = d i + 1 := by
    cases i <;> decide
  have tl (i : Bool) : top i = th + root i := by
    cases i <;> funext j <;> fin_cases j <;> decide
  have dual : dom th := by decide
  have dl (i : Bool) : dom (top i) := by cases i <;> decide
  have nht (i : Bool) : th ≠ top i := by
    cases i <;> intro e <;> have ho := congrFun e 2 <;> revert ho <;> decide
  have ti : Function.Injective top := by
    intro i j h
    cases i <;> cases j
    · rfl
    · have ho := congrFun h 1
      revert ho
      decide
    · have ho := congrFun h 1
      revert ho
      decide
    · rfl
  have unit (x : T) (hx : pair x x = 2) (z : F) (hz : z ∈ O) : sl x (pos z) ∈ U := by
    apply ((hsl x hx).2.1 (pos z) (by simp [pos, Matrix.det_fin_two])).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pos, hz]
  have in_lead (i : Bool) : lead i ∈ U := by
    cases i
    · exact unit a (by decide) _ (O.mul_mem (hC b) htO)
    · exact unit (a+r) (by decide) _ (O.mul_mem (hC α) htO)
  have card (i : Bool) (q : k) : cartan (affine i q) = top i := by
    have hm : C q * t ^ d i ∈ O := by
      apply O.mul_mem (hC q)
      cases i
      · rw [show d false = ((3 : ℕ) : ℤ) by decide, zpow_natCast]
        exact O.pow_mem htO 3
      · rw [show d true = ((1 : ℕ) : ℤ) by decide, zpow_natCast]
        exact O.pow_mem htO 1
    have h := U.mul_mem (in_lead i) (unit _ (rr i) _ hm)
    exact (by simpa only [mul_one] using hcart (tor (top i)) _ 1 h U.one_mem :
      cartan (affine i q) = cartan (tor (top i))).trans (hdom _ (dl i))
  have hsame {g h : G} (he : same g h) : cartan g = cartan h := by
    have hh := hcart g 1 (g⁻¹ * h) U.one_mem he
    rw [one_mul, mul_inv_cancel_left] at hh
    exact hh.symm
  have hr := RootSeat.transition k F G O t U ht htO hti hC tor sl cartan htor hdom hcart hsl
  have he := RootSeat.separate k F G O t U ht htO hti hC tor sl cartan htor hdom hcart hsl
  have hi := RootSeat.infinity k F G O t U ht htO hti hC tor sl cartan htor hdom hcart hsl
  constructor
  · intro i
    constructor
    · cases i
      · exact hi th a th (d false) b (rr false) (by decide) (by decide)
      · exact hi r (a+r) th (d true) α (rr true) (by decide) (by decide)
    · exact fun q hq => hr _ _ _ (d i) (lead i) q (rr i) (rt i) (tl i) hq
  · intro x y
    constructor
    · intro h
      have eq := hsame h
      rcases x with _ | ⟨i,q⟩ <;> rcases y with _ | ⟨j,s⟩
      · rfl
      · change cartan (tor th) = cartan (affine j s) at eq
        rw [hdom _ dual, card] at eq
        exact (nht j eq).elim
      · change cartan (affine i q) = cartan (tor th) at eq
        rw [hdom _ dual, card] at eq
        exact (nht i eq.symm).elim
      · change cartan (affine i q) = cartan (affine j s) at eq
        rw [card, card] at eq
        have hij := ti eq
        subst j
        have hs := he _ _ (d i) (lead i) q s (rr i) (rl i) h
        rw [hs]
    · rintro rfl
      exact show (point x)⁻¹ * point x ∈ U by rw [inv_mul_cancel]; exact U.one_mem
