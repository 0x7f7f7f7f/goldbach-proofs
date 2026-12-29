import Mathlib

set_option maxHeartbeats 400000 in
private theorem uni73Table (k : Type) [Field k] [CharZero k] :
    let M := Matrix (Fin 2) (Fin 2) k
    let D : M := !![1,0;0,-1]
    let S : M := !![0,1;1,0]
    let eqv := fun X Y : M => ∃ c : k, c ≠ 0 ∧ X = c • Y
    let A := fun a b : ℤˣ => (if a = 1 then (1 : M) else D) * (if b = 1 then 1 else S)
    (∀ a b, IsUnit (A a b)) ∧
    (∀ a b c d, eqv (A (a*c) (b*d)) (A a b * A c d)) ∧
    (∀ a b c d, (eqv (A a b) (A c d) ↔ a = c ∧ b = d)) := by
  intro M D S eqv A
  let U (a : ℤˣ) := if a = 1 then (1 : M) else D
  let W (b : ℤˣ) := if b = 1 then (1 : M) else S
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  have hd : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hs : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hds : D * S = (-1:k) • (S * D) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, D, M, Matrix.mul_apply, Fin.sum_univ_two]
  have hu (a c : ℤˣ) : U (a*c) = U a * U c := by
    obtain rfl | rfl := Int.units_eq_one_or a <;>
      obtain rfl | rfl := Int.units_eq_one_or c <;> simp [U, hn, hd]
  have hw (b d : ℤˣ) : W (b*d) = W b * W d := by
    obtain rfl | rfl := Int.units_eq_one_or b <;>
      obtain rfl | rfl := Int.units_eq_one_or d <;> simp [W, hn, hs]
  have hcomm (c b : ℤˣ) : eqv (U c * W b) (W b * U c) := by
    by_cases hc : c = 1
    · exact ⟨1, one_ne_zero, by simp [U, hc]⟩
    by_cases hb : b = 1
    · exact ⟨1, one_ne_zero, by simp [W, hb]⟩
    exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa [U, W, hc, hb] using hds⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change IsUnit (U a * W b)
    apply IsUnit.mul
    · exact ⟨⟨U a, U a, by rw [← hu, Int.units_mul_self]; simp [U],
          by rw [← hu, Int.units_mul_self]; simp [U]⟩,rfl⟩
    · exact ⟨⟨W b, W b, by rw [← hw, Int.units_mul_self]; simp [W],
          by rw [← hw, Int.units_mul_self]; simp [W]⟩,rfl⟩
  · intro a b c d
    obtain ⟨r, hr, he⟩ := hcomm c b
    refine ⟨r, hr, ?_⟩
    change U (a*c) * W (b*d) = r • (U a * W b * (U c * W d))
    rw [hu, hw, mul_assoc, ← mul_assoc (U c), he, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_assoc]
  · have hrow (a b : ℤˣ) : A a b 0 0 + A a b 0 1 = 1 ∧
        A a b 0 0 = (if b = 1 then 1 else 0) ∧
        A a b 1 0 + A a b 1 1 = (if a = 1 then 1 else -1) := by
      by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
        simp [A, ha, hb, D, S, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    intro a b c d
    constructor
    · rintro ⟨r, hr, he⟩
      have h1 := (hrow a b).1
      rw [he, Matrix.smul_apply, Matrix.smul_apply, ← smul_add, (hrow c d).1,
        smul_eq_mul, mul_one] at h1
      rw [h1, one_smul] at he
      have hb := (hrow a b).2.1
      have ha := (hrow a b).2.2
      rw [he, (hrow c d).2.1] at hb
      rw [he, (hrow c d).2.2] at ha
      constructor
      · obtain rfl | rfl := Int.units_eq_one_or a <;>
          obtain rfl | rfl := Int.units_eq_one_or c <;> first | rfl | norm_num [hn] at ha
      · obtain rfl | rfl := Int.units_eq_one_or b <;>
          obtain rfl | rfl := Int.units_eq_one_or d <;> first | rfl | norm_num [hn] at hb
    · rintro ⟨rfl,rfl⟩
      exact ⟨1, one_ne_zero, by simp⟩

private theorem uni73Twist {k : Type} [Field k] [CharZero k]
    (P : Matrix (Fin 2) (Fin 2) k) (hp : IsUnit P) :
    let J : Matrix (Fin 2) (Fin 2) k := !![0,1;-1,0]
    ∃ c : k, c ≠ 0 ∧ J * (P⁻¹).transpose * J⁻¹ = c • P := by
  intro J
  refine ⟨P.det⁻¹, inv_ne_zero (P.isUnit_iff_isUnit_det.mp hp).ne_zero, ?_⟩
  have hj : J⁻¹ = -J := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hj, Matrix.inv_def P, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [J]

private theorem uni73Central {k : Type} [Field k] [CharZero k]
    (P : Matrix (Fin 2) (Fin 2) k) (hp : IsUnit P) :
    let M := Matrix (Fin 2) (Fin 2) k
    let D : M := !![1,0;0,-1]
    let S : M := !![0,1;1,0]
    let eqv := fun X Y : M => ∃ c : k, c ≠ 0 ∧ X = c • Y
    eqv (P*D) (D*P) → eqv (P*S) (S*P) →
      eqv P 1 ∨ eqv P D ∨ eqv P S ∨ eqv P (D*S) := by
  intro M
  unfold M
  intro D S eqv hd hs
  have he (A : Matrix (Fin 2) (Fin 2) k) (ha : A*A = 1) (h : eqv (P*A) (A*P)) :
      P*A = A*P ∨ P*A = -(A*P) := by
    obtain ⟨c,_,hc⟩ := h
    have ht : P = c^2 • P := by
      calc
        P = (P*A)*A := by rw [mul_assoc,ha,mul_one]
        _ = c • (A*(P*A)) := by rw [← mul_assoc,← smul_mul_assoc,← hc]
        _ = c^2 • P := by rw [hc,mul_smul_comm,← mul_assoc,ha,one_mul,smul_smul,sq]
    have hz : (c^2 - 1) • P = 0 := by rw [sub_smul,one_smul,← ht,sub_self]
    have hc' : c^2 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hp.ne_zero)
    rcases sq_eq_one_iff.mp hc' with rfl|rfl
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  have hD := he D (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]) hd
  have hS := he S (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]) hs
  have build (A : Matrix (Fin 2) (Fin 2) k) (c : k) (h : P = c • A) : eqv P A := by
    refine ⟨c,?_,h⟩
    rintro rfl
    exact hp.ne_zero (by simpa using h)
  have hD' : (P 0 1 = 0 ∧ P 1 0 = 0) ∨ (P 0 0 = 0 ∧ P 1 1 = 0) := by
    rcases hD with h|h
    · left
      have h1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 0 1) h
      have h2 := congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 0) h
      simp [D, Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] at h1 h2
      constructor
      · linear_combination -h1/2
      · linear_combination h2/2
    · right
      have h1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 0 0) h
      have h2 := congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 1) h
      simp [D, Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] at h1 h2
      constructor
      · linear_combination h1/2
      · linear_combination -h2/2
  have hS' : (P 1 1 = P 0 0 ∧ P 1 0 = P 0 1) ∨
      (P 1 1 = -P 0 0 ∧ P 1 0 = -P 0 1) := by
    rcases hS with h|h
    · left
      exact ⟨by simpa [S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] using congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 0) h,
        by simpa [S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] using congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 1) h⟩
    · right
      exact ⟨by simpa [S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] using congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 0) h,
        by simpa [S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] using congrArg (fun X : Matrix (Fin 2) (Fin 2) k => X 1 1) h⟩
  rcases hD' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hS' with ⟨h3,h4⟩|⟨h3,h4⟩
  · refine Or.inl (build _ (P 0 0) ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,h1,h2,h3]
  · refine Or.inr (Or.inl (build _ (P 0 0) ?_))
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,h1,h2,h3]
  · refine Or.inr (Or.inr (Or.inl (build _ (P 0 1) ?_)))
    ext i j; fin_cases i <;> fin_cases j <;> simp [S,h1,h2,h4]
  · refine Or.inr (Or.inr (Or.inr (build _ (P 0 1) ?_)))
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,S,Matrix.mul_apply,Fin.sum_univ_two,h1,h2,h4]

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.UnitaryEllipticRankTwoUnramifiedObstruction : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [CharZero k] [Group Γ]
      [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (u v δ : Γ →* ℤˣ),
      (∀ c, IsOpen {g | u g = c} ∧ IsOpen {g | v g = c} ∧ IsOpen {g | δ g = c}) →
      (∃ s, δ s = -1) →
      (∃ x y : Γ, Commute x y ∧ δ x = 1 ∧ δ y = 1 ∧
        u x = -1 ∧ v x = 1 ∧ u y = 1 ∧ v y = -1) →
      let M := Matrix (Fin 2) (Fin 2) k
      let J : M := !![0,1;-1,0]
      let D : M := !![1,0;0,-1]
      let S : M := !![0,1;1,0]
      let twist := fun (g : Γ) (A : M) =>
        if δ g = 1 then A else J * (A⁻¹).transpose * J⁻¹
      let eqv := fun X Y : M => ∃ c : k, c ≠ 0 ∧ X = c • Y
      let A := fun g : Γ =>
        (if u g = 1 then (1 : M) else D) * (if v g = 1 then 1 else S)
      (∀ g, IsUnit (A g) ∧ IsOpen {h | A h = A g}) ∧
      (∀ g h, eqv (A (g*h)) (A g * twist g (A h))) ∧
      (∀ g h, (eqv (A g) (A h) ↔ u g = u h ∧ v g = v h)) ∧
      (∀ a b c : ℤˣ, ∃ g, u g = a ∧ v g = b ∧ δ g = c) ∧
      (∀ P : M, (IsUnit P →
        ((∀ g, eqv (P * A g) (A g * twist g P)) ↔ ∃ g, eqv P (A g)))) ∧
      ¬ ∃ B : Γ → M, (∀ g, IsUnit (B g) ∧ eqv (B g) (A g)) ∧
        ∀ g h, B (g*h) = B g * twist g (B h)) := by
  classical
  intro k Γ _ _ _ _ _ u v δ ho hs hxy M J D S twist eqv A
  obtain ⟨s,hs⟩ := hs
  obtain ⟨x,y,hcomm,hdx,hdy,hux,hvx,huy,hvy⟩ := hxy
  have neg : (-1 : ℤˣ) ≠ 1 := by decide
  have ax : A x = D := by simp [A,hux,hvx,neg]
  have ay : A y = S := by simp [A,huy,hvy,neg]
  have hf (a b : ℤˣ) : ∃ g, u g = a ∧ v g = b ∧ δ g = 1 := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨1,map_one _,map_one _,map_one _⟩
    · exact ⟨y,huy,hvy,hdy⟩
    · exact ⟨x,hux,hvx,hdx⟩
    · exact ⟨x*y,by simp [hux,huy,hvx,hvy,hdx,hdy]⟩
  have hall (a b c : ℤˣ) : ∃ g, u g = a ∧ v g = b ∧ δ g = c := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact hf a b
    obtain ⟨g,hu,hv,hd⟩ := hf (a * (u s)⁻¹) (b * (v s)⁻¹)
    exact ⟨g*s,by simp only [map_mul,hu,hv,hd,hs,one_mul,inv_mul_cancel_right, and_self]⟩
  obtain ⟨hun,hmul,hpair⟩ := uni73Table k
  have unit (g : Γ) : IsUnit (A g) := hun (u g) (v g)
  have prod (g h : Γ) : eqv (A (g*h)) (A g * A h) := by
    dsimp only [A]
    rw [map_mul,map_mul]
    exact hmul _ _ _ _
  have refl (P : M) : eqv P P := ⟨1,one_ne_zero,(one_smul k P).symm⟩
  have sym {P Q : M} (h : eqv P Q) : eqv Q P := by
    obtain ⟨c,hc,he⟩ := h
    exact ⟨c⁻¹,inv_ne_zero hc,by rw [he,inv_smul_smul₀ hc]⟩
  have tr {P Q T : M} (h : eqv P Q) (h' : eqv Q T) : eqv P T := by
    obtain ⟨c,hc,he⟩ := h
    obtain ⟨d,hd,hf⟩ := h'
    exact ⟨c*d,mul_ne_zero hc hd,by rw [he,hf,mul_smul]⟩
  have left (P : M) {Q T : M} (h : eqv Q T) : eqv (P*Q) (P*T) := by
    obtain ⟨c,hc,he⟩ := h
    exact ⟨c,hc,by rw [he,mul_smul_comm]⟩
  have right {Q T : M} (h : eqv Q T) (P : M) : eqv (Q*P) (T*P) := by
    obtain ⟨c,hc,he⟩ := h
    exact ⟨c,hc,by rw [he,smul_mul_assoc]⟩
  have tw (g : Γ) (P : M) (hp : IsUnit P) : eqv (twist g P) P := by
    dsimp only [twist]
    split
    · exact refl _
    · exact uni73Twist P hp
  have pairs (g h : Γ) : eqv (A g) (A h) ↔ u g = u h ∧ v g = v h :=
    hpair (u g) (v g) (u h) (v h)
  refine ⟨?_,?_,pairs,hall,?_,?_⟩
  · intro g
    refine ⟨unit g,?_⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro h he
    refine ⟨{z | u z = u h} ∩ {z | v z = v h},?_,(ho _).1.inter (ho _).2.1,⟨rfl,rfl⟩⟩
    rintro z ⟨hu,hv⟩
    change u z = u h at hu
    change v z = v h at hv
    change A h = A g at he
    change A z = A g
    rw [← he]
    simp only [A,hu,hv]
  · intro g h
    exact tr (prod g h) (left _ (sym (tw g _ (unit h))))
  · intro P hp
    constructor
    · intro h
      have hx := h x
      have hy := h y
      rw [ax,show twist x P = P by simp [twist,hdx]] at hx
      rw [ay,show twist y P = P by simp [twist,hdy]] at hy
      rcases uni73Central P hp hx hy with hz | hz | hz | hz
      · exact ⟨1,by simpa only [show A 1 = 1 by simp [A]] using hz⟩
      · exact ⟨x,by rw [ax]; exact hz⟩
      · exact ⟨y,by rw [ay]; exact hz⟩
      · refine ⟨x*y,?_⟩
        have hxy' := prod x y
        rw [ax,ay] at hxy'
        exact tr hz (sym hxy')
    · rintro ⟨h,hh⟩ g
      have he : eqv (A (h*g)) (A (g*h)) :=
        (pairs _ _).mpr ⟨by simp [mul_comm],by simp [mul_comm]⟩
      exact tr (right hh _) (tr (sym (prod h g)) (tr he
        (tr (prod g h) (left _ (sym (tr (tw g P hp) hh))))))
  · rintro ⟨B,hB,hc⟩
    obtain ⟨c,hc',hcx⟩ := (hB x).2
    obtain ⟨d,hd',hdy'⟩ := (hB y).2
    have he : B x * twist x (B y) = B y * twist y (B x) :=
      (hc x y).symm.trans ((congrArg B hcomm.eq).trans (hc y x))
    rw [show twist x (B y) = B y by simp [twist,hdx],
        show twist y (B x) = B x by simp [twist,hdy],hcx,hdy',ax,ay] at he
    have he' := congrArg (fun T : M => T 0 1) he
    simp only [M,D,S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] at he'
    simp at he'
    exact (mul_ne_zero hc' hd') (by linear_combination he' / 2)

