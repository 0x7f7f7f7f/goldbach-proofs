import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.RootRotationCubicIdentity : (by
  classical
  exact
    let I := Fin 27
    let R := Fin 8 → ℤ
    let D := fun a b : R =>
      (∑ i, a i * b i) - a 0 * (b 1 + b 2 + b 4) - a 2 * b 3 -
        a 4 * b 5 - a 5 * b 6 - a 6 * b 7
    let eps := fun a b : R => if D a b % 2 = 0 then (1 : ℤ) else -1
    let θ : R := ![6,3,4,2,5,4,3,2]
    let α : R := ![0,0,0,0,0,0,0,1]
    let β := θ - α
    ∀ a : I → R, Function.Injective a →
      (∀ r : R, (r ∈ Set.range a ↔ D r r = 1 ∧ r 6 = 1 ∧ r 7 = 0)) →
      let v := fun i => a i + α
      let c := fun i => eps (-α) (v i)
      let q := fun i j => c i * eps (a i) (v j)
      let p := fun i => c i * eps (a i) (β - a i) * eps (-α) θ
      let X := fun i : I => (MvPolynomial.X i : MvPolynomial I ℤ)
      let Q := fun l : I =>
        ∑ i : I, ∑ j : I, if i < j ∧ a i + v j = β - a l then
          MvPolynomial.C (q i j) * X i * X j else 0
      let N := ∑ i : I, ∑ j : I, ∑ l : I,
        if i < j ∧ j < l ∧ a i + a j + a l = β - α then
          MvPolynomial.C (q i j * eps (a i + v j) (v l)) * X i * X j * X l else 0
      let C₃ := ∑ i : I, ∑ j : I, ∑ l : I,
        if i < j ∧ j < l ∧ a i + a j + a l = β - α then
          MvPolynomial.C (p i * q j l) * X i * X j * X l else 0
      (∀ i : I, D (v i) (v i) = 1 ∧ D (β - a i) (β - a i) = 1 ∧ IsUnit (p i)) ∧
      2 * C₃ = N + ∑ i : I, MvPolynomial.C (p i) * X i * Q i ∧
      ∃ i j l : I, i < j ∧ j < l ∧
        IsUnit (MvPolynomial.eval (fun t : I => if t = i ∨ t = j ∨ t = l then (1 : ℤ) else 0) C₃) ∧
        IsUnit (MvPolynomial.eval (fun t : I => if t = i ∨ t = j ∨ t = l then (1 : ℤ) else 0) N) ∧
        IsUnit (MvPolynomial.eval (fun t : I => if t = j ∨ t = l then (1 : ℤ) else 0) (Q i))) := by
  classical
  intro I R D eps θ α β a _ hr v c q p X Q N C₃
  have radd (x y : R) (i : Fin 8) : (x + y) i = x i + y i := rfl
  have rsub (x y : R) (i : Fin 8) : (x - y) i = x i - y i := rfl
  have addL (x y z : R) : D (x + y) z = D x z + D y z := by
    simp only [D, radd, add_mul, Finset.sum_add_distrib]
    ring
  have addR (x y z : R) : D x (y + z) = D x y + D x z := by
    simp only [D, radd, mul_add, Finset.sum_add_distrib]
    ring
  have subL (x y z : R) : D (x - y) z = D x z - D y z := by
    rw [eq_sub_iff_add_eq, ← addL, sub_add_cancel]
  have subR (x y z : R) : D x (y - z) = D x y - D x z := by
    rw [eq_sub_iff_add_eq, ← addR, sub_add_cancel]
  have diff (x y : R) : D (x-y) (x-y) = D x x + D y y - (D x y + D y x) := by
    rw [subL x y, subR x x y, subR y x y]
    ring
  have root (i : I) : D (a i) (a i) = 1 ∧ a i 6 = 1 ∧ a i 7 = 0 :=
    (hr _).mp ⟨i, rfl⟩
  have aa : D α α = 1 := by decide +kernel
  have bb : D β β = 1 := by decide +kernel
  have ax (i : I) : D α (a i) = 0 := by
    simp [D, α, Fin.sum_univ_succ, (root i).2.2]
  have xa (i : I) : D (a i) α = -1 := by
    simp [D, α, Fin.sum_univ_succ, (root i).2.1, (root i).2.2]
  have bx (i : I) : D β (a i) + D (a i) β = 1 := by
    simp [D, β, θ, α, rsub, Fin.sum_univ_succ, (root i).2.1, (root i).2.2]
    ring
  have unit (x y : R) : IsUnit (eps x y) := by
    unfold eps
    split <;> simp
  have hq (i j : I) : IsUnit (q i j) := (unit _ _).mul (unit _ _)
  have hp (i : I) : IsUnit (p i) := ((unit _ _).mul (unit _ _)).mul (unit _ _)
  refine ⟨fun i => ⟨?_, ?_, hp i⟩, ?_⟩
  · dsimp [v]
    rw [addL, addR, addR, xa, ax, aa, (root i).1]
    norm_num
  · rw [diff β (a i), bb, (root i).1]
    have := bx i
    omega
  let good := fun i j l : I => a i + a j + a l = β - α
  have orth (i j l : I) (h : good i j l) :
      D (a i) (a j) + D (a j) (a i) = 0 := by
    have eq : a i + a j = β - α - a l := eq_sub_of_add_eq h
    have f := congrArg (fun z => D z z) eq
    rw [addL, addR, addR, diff (β - α) (a l), diff β α, subL β α, subR _ β α,
      (root i).1, (root j).1, (root l).1, bb, aa, ax, xa] at f
    have ba : D β α = -2 := by decide +kernel
    have ab : D α β = 1 := by decide +kernel
    have := bx l
    omega
  have comm (i j l : I) (h : good i j l) : eps (a i) (a j) = eps (a j) (a i) := by
    have := orth i j l h
    unfold eps
    split_ifs <;> omega
  have ne (i j l : I) (h : good i j l) : i ≠ j := by
    rintro rfl
    have f := orth i i l h
    rw [(root i).1] at f
    omega
  have parity (x y z : R) (h : D x y = D x z - 1) : eps x y = -eps x z := by
    unfold eps
    split_ifs <;> omega
  have combine (x y t u z w : R) (h : D x y = D t u + D z w - 1) :
      eps x y = -(eps t u * eps z w) := by
    unfold eps
    split_ifs <;> omega
  have hc (i : I) : c i = -1 := by
    have e : D (-α) (v i) = -1 := by
      rw [← zero_sub α, subL, show D 0 (v i) = 0 by simp [D, show ∀ k : Fin 8, (0 : R) k = 0 from fun _ => rfl], show v i = a i + α by rfl,
        addR, aa, ax]
      norm_num
    simp [c, eps, e]
  have qeq (i j : I) : q i j = eps (a i) (a j) := by
    have h := parity (a i) (v j) (a j) (by unfold v; rw [addR, xa]; ring)
    simp [q, hc, h]
  have peq (i j l : I) (h : good i j l) : p i = q i j * q i l := by
    have eq : β - a i = a j + a l + α := by
      rw [sub_eq_iff_eq_add.mp (show a i + a j + a l = β - α from h).symm]
      abel
    have hm := combine (a i) (β - a i) (a i) (a j) (a i) (a l)
      (by rw [eq, addR, addR, xa]; ring)
    have et : eps (-α) θ = 1 := by decide +kernel
    simp [p, hc, hm, et, qeq]
  have rot (i j l : I) : eps (a i + v j) (v l) = -(q i l * q j l) := by
    rw [qeq, qeq]
    apply combine
    unfold v
    simp only [addL, addR, aa, xa, ax]
    ring
  have cs (i j l : I) (h : good i j l) : q i j = q j i := by
    rw [qeq, qeq, comm i j l h]
  have swap (i j l : I) (h : good i j l) : good j i l := by
    unfold good at *
    rwa [add_comm (a j) (a i)]
  have cyc (i j l : I) (h : good i j l) : good j l i := by
    unfold good at *
    rw [← h]
    abel
  have equiv (i j l : I) : a j + v l = β - a i ↔ good i j l := by
    unfold good
    rw [show a j + v l = β - a i ↔ a j + v l + a i = β from eq_sub_iff_add_eq,
      show a i + a j + a l = β - α ↔ a i + a j + a l + α = β from eq_sub_iff_add_eq,
      show a j + v l + a i = a i + a j + a l + α by unfold v; abel]
  let F := fun i j l : I => if i < j ∧ j < l ∧ good i j l then
      MvPolynomial.C (p i * q j l) * X i * X j * X l else 0
  have Fdef : C₃ = ∑ i, ∑ j, ∑ l, F i j l := rfl
  have ndef : N = -C₃ := by
    unfold N
    rw [Fdef]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    unfold F good
    split
    · next h =>
        rw [peq i j l h.2.2, rot, show q i j * -(q i l * q j l) =
          -(q i j * q i l * q j l) by ring, map_neg]
        ring
    · simp
  have tw (i j l : I) (h : good i j l) : p i * q j l = p j * q i l := by
    rw [peq i j l h, peq j i l (swap i j l h), cs i j l h]
    ring
  have rt (i j l : I) (h : good i j l) : p i * q j l = p j * q l i := by
    rw [tw i j l h, cs i l j (cyc _ _ _ (swap i j l h))]
  have collect (i j l : I) :
      MvPolynomial.C (p i) * X i *
        (if j < l ∧ a j + v l = β - a i then MvPolynomial.C (q j l) * X j * X l else 0) =
      F i j l + F j i l + F j l i := by
    unfold F
    simp only [equiv]
    by_cases h : good i j l
    · have hij := ne i j l h
      have hli := ne l i j (cyc _ _ _ (cyc _ _ _ h))
      have hji := swap i j l h
      have hjl := cyc i j l h
      by_cases hlt : j < l
      · rcases lt_or_gt_of_ne hij with h1|h1
        · rw [ite_eq_left ⟨hlt,h⟩, ite_eq_left ⟨h1, hlt, h⟩,
            ite_eq_right (fun H => (not_lt_of_ge h1.le) H.1),
            ite_eq_right (fun H => (not_lt_of_ge (h1.trans hlt).le) H.2.1), map_mul _ (p i) (q j l)]
          ring
        rcases lt_or_gt_of_ne hli with h2|h2
        · rw [ite_eq_left ⟨hlt,h⟩, ite_eq_right (fun H => (not_lt_of_ge h1.le) H.1),
            ite_eq_right (fun H => (not_lt_of_ge h2.le) H.2.1), ite_eq_left ⟨hlt,h2,hjl⟩, ← rt i j l h, map_mul _ (p i) (q j l)]
          ring
        · rw [ite_eq_left ⟨hlt,h⟩, ite_eq_right (fun H => (not_lt_of_ge h1.le) H.1),
            ite_eq_left ⟨h1,h2,hji⟩, ite_eq_right (fun H => (not_lt_of_ge h2.le) H.2.1), ← tw i j l h,
            map_mul _ (p i) (q j l)]
          ring
      · rw [ite_eq_right (fun H => hlt H.1), ite_eq_right (fun H => hlt H.2.1),
          ite_eq_right (fun H => hlt (H.1.trans H.2.1)), ite_eq_right (fun H => hlt H.1)]
        ring
    · have hji : ¬good j i l := fun h' => h (swap _ _ _ h')
      have hjl : ¬good j l i := fun h' => h (cyc _ _ _ (cyc _ _ _ h'))
      simp [h, hji, hjl]
  have euler : (∑ i : I, MvPolynomial.C (p i) * X i * Q i) = C₃ + C₃ + C₃ := by
    unfold Q
    simp only [Finset.mul_sum, collect, Finset.sum_add_distrib]
    have f2 : (∑ i, ∑ j, ∑ l, F j i l) = C₃ := by rw [Finset.sum_comm]
    have f3 : (∑ i, ∑ j, ∑ l, F j l i) = C₃ := by
      rw [Finset.sum_comm, Fdef]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [f2, f3, Fdef]
  refine ⟨by rw [ndef, euler]; ring, ?_⟩
  have ex : ∃ i j l, i < j ∧ j < l ∧ good i j l := by
    let u : R := ![0,0,0,0,0,0,1,0]
    let y : R := ![2,1,1,0,2,2,1,0]
    let z : R := ![4,2,3,2,3,2,1,0]
    obtain ⟨i, hi⟩ := (hr u).mpr (by decide +kernel)
    obtain ⟨j, hj⟩ := (hr y).mpr (by decide +kernel)
    obtain ⟨l, hl⟩ := (hr z).mpr (by decide +kernel)
    have h : good i j l := by
      unfold good
      rw [hi, hj, hl]
      decide +kernel
    have hjl := cyc _ _ _ h
    have hli := cyc _ _ _ hjl
    have hij := ne i j l h
    have hjl' := ne j l i hjl
    have hli' := ne l i j hli
    rcases lt_or_gt_of_ne hij with s|s
    · rcases lt_or_gt_of_ne hjl' with t|t
      · exact ⟨i,j,l,s,t,h⟩
      rcases lt_or_gt_of_ne hli' with r|r
      · exact ⟨l,i,j,r,s,hli⟩
      · exact ⟨i,l,j,r,t,swap _ _ _ hli⟩
    · rcases lt_or_gt_of_ne hli' with r|r
      · rcases lt_or_gt_of_ne hjl' with t|t
        · exact ⟨j,l,i,t,r,hjl⟩
        · exact ⟨l,j,i,t,s,swap _ _ _ hjl⟩
      · exact ⟨j,i,l,s,r,swap _ _ _ h⟩
  obtain ⟨i,j,l,hij,hjl,hg⟩ := ex
  let u := fun t : I => if t = i ∨ t = j ∨ t = l then (1 : ℤ) else 0
  let w := fun t : I => if t = j ∨ t = l then (1 : ℤ) else 0
  have one (k : I) (f : I → ℤ) (h : ∀ x, f x ≠ 0 → x = k) : (∑ x, f x) = f k :=
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      (fun x _ hn => Classical.byContradiction fun h' => hn (h x h'))
  have cut (g : I → I → ℤ) (y z : I) (h : ∀ s t, g s t ≠ 0 → s = y ∧ t = z) :
      (∑ s, ∑ t, g s t) = g y z := by
    refine (one y _ ?_).trans (one z _ (fun t ht => (h y t ht).2))
    intro s hs
    obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (h s t ht).1
  have three {a b c x y z : Fin 27} (ab : a < b) (bc : b < c) (xy : x < y) (yz : y < z)
      (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
      (hz : z = a ∨ z = b ∨ z = c) : x = a ∧ y = b ∧ z = c := by omega
  have two {a b x y : Fin 27} (ab : a < b) (xy : x < y)
      (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : x = a ∧ y = b := by omega
  have key (x y z : I) (h : MvPolynomial.eval u (F x y z) ≠ 0) :
      x = i ∧ y = j ∧ z = l := by
    by_cases e : x < y ∧ y < z ∧ good x y z
    · have a₁ : x = i ∨ x = j ∨ x = l := by
        by_contra hn
        simp [F, e, X, u, hn] at h
      have a₂ : y = i ∨ y = j ∨ y = l := by
        by_contra hn
        simp [F, e, X, u, hn] at h
      have a₃ : z = i ∨ z = j ∨ z = l := by
        by_contra hn
        simp [F, e, X, u, hn] at h
      exact three hij hjl e.1 e.2.1 a₁ a₂ a₃
    · simp [F, e] at h
  have ec : MvPolynomial.eval u C₃ = p i * q j l := by
    rw [Fdef]
    simp only [map_sum]
    have onlyi (x : I) (hx : (∑ y, ∑ z, MvPolynomial.eval u (F x y z)) ≠ 0) : x = i := by
      obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact (key x y z hz).1
    rw [one i _ onlyi, cut (fun y z => MvPolynomial.eval u (F i y z)) j l
      (fun y z hz => (key i y z hz).2)]
    simp [F, hij, hjl, hg, X, u]
  have eq : MvPolynomial.eval w (Q i) = q j l := by
    unfold Q
    simp only [map_sum, equiv]
    refine (cut _ j l ?_).trans ?_
    · intro y z hz
      by_cases e : y < z ∧ good i y z
      · have a₂ : y = j ∨ y = l := by
          by_contra hn
          simp [e, X, w, hn] at hz
        have a₃ : z = j ∨ z = l := by
          by_contra hn
          simp [e, X, w, hn] at hz
        exact two hjl e.1 a₂ a₃
      · simp [e] at hz
    · simp [hjl, hg, X, w]
  refine ⟨i,j,l,hij,hjl,?_,?_,?_⟩
  · exact ec.symm ▸ (hp i).mul (hq j l)
  · change IsUnit (MvPolynomial.eval u N)
    rw [ndef, map_neg, ec]
    exact ((hp i).mul (hq j l)).neg
  · exact eq.symm ▸ hq j l
