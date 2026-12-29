import Mathlib

private theorem e76Reg {k : Type} [Field k] (a : ℤ) :
    (∀ j : ℤ, j < 0 → (HahnSeries.single a (1 : k) : LaurentSeries k).coeff j = 0) ↔
      0 ≤ a := by
  constructor
  · intro h
    by_contra! ha
    exact one_ne_zero ((HahnSeries.coeff_single_same a (1 : k)).symm.trans (h a ha))
  · intro ha j hj
    rw [HahnSeries.coeff_single, if_neg (ne_of_lt (lt_of_lt_of_le hj ha))]

private theorem e76Mul {k : Type} [Field k] (c : LaurentSeries k)
    (hc : ∀ j : ℤ, j < 0 → c.coeff j = 0) (hz : c.coeff 0 = 0) (b : ℤ) (hb : b ≤ 1) :
    ∀ j : ℤ, j < 0 →
      (c * (HahnSeries.single (-b) (1 : k) : LaurentSeries k)).coeff j = 0 := by
  intro j hj
  rw [HahnSeries.coeff_mul_single,mul_one]
  rcases (show j - -b ≤ 0 by omega).eq_or_lt with he|he
  · rwa [he]
  · exact hc _ he

set_option maxHeartbeats 400000 in
private theorem e76Inj : (by
  classical
  exact
      let J := Fin 6
      let L := J → ℤ
      let cj := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4] : L)
      Function.Injective cj) := by
  intro J L cj x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [cj, J, L] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> simp [J, L] <;> omega

set_option maxHeartbeats 400000 in
private theorem e76Nonneg (a b c d e f p q u v w x y z : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1) (hpos : p+q ≤ c+d+e+f)
    (h0 : 2*u-v-w-y = a) (h1 : 2*v-u = b)
    (h2 : 2*w-u-x = c) (h3 : 2*x-w = d-p)
    (h4 : 2*y-u-z = e) (h5 : 2*z-y = f-q) :
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have hu : u = 6*a + 3*b + 4*c + 2*(d-p) + 4*e + 2*(f-q) := by omega
  have hu0 : 0 ≤ u := by omega
  have hx : 3*x = u+c+2*(d-p) := by omega
  have hz : 3*z = u+e+2*(f-q) := by omega
  exact ⟨hu0, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem e76Six : (by
  classical
  exact
      let J := Fin 6
      let L := J → ℤ
      let cj := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4] : L)
      let δ := fun i j : J => if i = j then (1 : ℤ) else 0
      ∀ (a : L), 0 ≤ a →
        let r := (2*a 2 + a 3 + a 4 + 2*a 5) % 3
        let mark := if r = 0 then (0 : L) else if r = 1 then δ 3 else δ 5
        ∃! u : L, cj u = a - mark ∧ 0 ≤ u ∧
          (∀ i : J, max 0 ((a i - (δ 3 i + δ 5 i) + 1) / 2) ≤ u i)) := by
  intro J L cj δ a ha r mark
  let b := a - mark
  let q := (2*b 2 + b 3 + b 4 + 2*b 5) / 3
  have hdiv : 3*q = 2*b 2 + b 3 + b 4 + 2*b 5 := by
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by unfold r; omega
    rcases hr with hr | hr | hr <;> norm_num [q,b,mark,hr,δ,J,L] <;> unfold r at hr <;> omega
  let x := 2*b 0+b 1+b 2+b 3+b 4+q
  let z := 2*b 0+b 1+b 4+2*q
  let u : L := ![6*b 0+3*b 1+4*b 2+2*b 3+4*b 4+2*b 5,
    3*b 0+2*b 1+2*b 2+b 3+2*b 4+b 5, 2*x-b 3, x, 2*z-b 5, z]
  have heq : cj u = a - mark := by
    change cj u = b
    funext i
    fin_cases i <;> norm_num [cj,u,x,z,J,L] <;> omega
  have hi : Function.Injective cj := e76Inj
  refine ⟨u, ⟨heq, ?_⟩, fun y hy => hi (hy.1.trans heq.symm)⟩
  have hm : 0 ≤ mark 3 ∧ 0 ≤ mark 5 ∧ mark 3 + mark 5 ≤ 1 ∧
      mark 3 + mark 5 ≤ a 2 + a 3 + a 4 + a 5 ∧
      mark 0 = 0 ∧ mark 1 = 0 ∧ mark 2 = 0 ∧ mark 4 = 0 := by
    have h2 : 0 ≤ a 2 := ha 2
    have h3 : 0 ≤ a 3 := ha 3
    have h4 : 0 ≤ a 4 := ha 4
    have h5 : 0 ≤ a 5 := ha 5
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by unfold r; omega
    rcases hr with hr | hr | hr <;> norm_num [mark,hr,δ,J,L] <;> unfold r at hr <;> omega
  obtain ⟨hp,hq,hpq,hpos,m0,m1,m2,m4⟩ := hm
  have e0 := congrFun heq 0
  have e1 := congrFun heq 1
  have e2 := congrFun heq 2
  have e3 := congrFun heq 3
  have e4 := congrFun heq 4
  have e5 := congrFun heq 5
  simp [cj,m0,m1,m2,m4,J,L] at e0 e1 e2 e3 e4 e5
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := e76Nonneg (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    (mark 3) (mark 5) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (ha 0) (ha 1) (ha 2) (ha 3) (ha 4) (ha 5) hp hq hpq hpos e0 e1 e2 e3 e4 e5
  constructor
  · intro i
    change 0 ≤ u i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  · intro i
    fin_cases i <;> norm_num [δ,J,L] <;> omega

private theorem e76Max : (by
  classical
  exact
      let W := Fin 8 → ℤ
      let J := Fin 6
      let L := J → ℤ
      let ct := fun x : W =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4-x 6, 2*x 6-x 5-x 7, 2*x 7-x 6] : W)
      let cj := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4] : L)
      let incl := fun i : J => (Fin.castAdd 2 i : Fin 8)
      let small := fun x : W => fun i : J => x (incl i)
      let top := fun a : L => 3*a 0 + 2*a 1 + 2*a 2 + a 3 + 2*a 4 + a 5
      let δ := fun i j : J => if i = j then (1 : ℤ) else 0
      ∀ (γ d : W), d ≤ γ → 0 ≤ small (ct d) → top (small (ct d)) ≤ 1 →
        let a := small (ct γ)
        let r := (2*a 2 + a 3 + a 4 + 2*a 5) % 3
        let mark := if r = 0 then (0 : L) else if r = 1 then δ 3 else δ 5
        ∀ u : L, cj u = a - mark → ∀ i : J, u i ≤ γ (incl i) - d (incl i)) := by
  classical
  intro W J L ct cj incl small top δ γ d hd hds hdt a r mark u hu
  let b := small (ct d)
  have hb : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 4 = 0 ∧ b 3 + b 5 ≤ 1 ∧
      0 ≤ b 3 ∧ 0 ≤ b 5 := by
    have hh : 3*b 0 + 2*b 1 + 2*b 2 + b 3 + 2*b 4 + b 5 ≤ 1 := hdt
    have hd0 : 0 ≤ b 0 := hds 0
    have hd1 : 0 ≤ b 1 := hds 1
    have hd2 : 0 ≤ b 2 := hds 2
    have hd3 : 0 ≤ b 3 := hds 3
    have hd4 : 0 ≤ b 4 := hds 4
    have hd5 : 0 ≤ b 5 := hds 5
    omega
  have hm : mark 0 = 0 ∧ mark 1 = 0 ∧ mark 2 = 0 ∧ mark 4 = 0 ∧
      0 ≤ mark 3 ∧ 0 ≤ mark 5 := by
    unfold mark
    split_ifs <;> norm_num [δ, J, L]
  let x : L := fun i => γ (incl i) - d (incl i) - u i
  let q := mark 3 - b 3
  let p := mark 5 - b 5 + (γ 6 - d 6)
  have hqp : -1 ≤ q ∧ -1 ≤ p ∧ -1 ≤ q + p := by
    have h6 : d 6 ≤ γ 6 := hd 6
    unfold q p
    omega
  have h0 : 2*x 0-x 1-x 2-x 4 = 0 := by
    have h : 2*u 0-u 1-u 2-u 4 = 2*γ 0-γ 1-γ 2-γ 4 - mark 0 := congrFun hu 0
    have hb' : b 0 = 2*d 0-d 1-d 2-d 4 := rfl
    change 2*(γ 0 - d 0 - u 0)-(γ 1 - d 1 - u 1)-(γ 2 - d 2 - u 2)-(γ 4 - d 4 - u 4) = 0
    omega
  have h1 : 2*x 1-x 0 = 0 := by
    have h : 2*u 1-u 0 = 2*γ 1-γ 0 - mark 1 := congrFun hu 1
    have hb' : b 1 = 2*d 1-d 0 := rfl
    change 2*(γ 1 - d 1 - u 1)-(γ 0 - d 0 - u 0) = 0
    omega
  have h2 : 2*x 2-x 0-x 3 = 0 := by
    have h : 2*u 2-u 0-u 3 = 2*γ 2-γ 0-γ 3 - mark 2 := congrFun hu 2
    have hb' : b 2 = 2*d 2-d 0-d 3 := rfl
    change 2*(γ 2 - d 2 - u 2)-(γ 0 - d 0 - u 0)-(γ 3 - d 3 - u 3) = 0
    omega
  have h3 : 2*x 3-x 2 = q := by
    have h : 2*u 3-u 2 = 2*γ 3-γ 2 - mark 3 := congrFun hu 3
    have hb' : b 3 = 2*d 3-d 2 := rfl
    change 2*(γ 3 - d 3 - u 3)-(γ 2 - d 2 - u 2) = mark 3 - b 3
    omega
  have h4 : 2*x 4-x 0-x 5 = 0 := by
    have h : 2*u 4-u 0-u 5 = 2*γ 4-γ 0-γ 5 - mark 4 := congrFun hu 4
    have hb' : b 4 = 2*d 4-d 0-d 5 := rfl
    change 2*(γ 4 - d 4 - u 4)-(γ 0 - d 0 - u 0)-(γ 5 - d 5 - u 5) = 0
    omega
  have h5 : 2*x 5-x 4 = p := by
    have h : 2*u 5-u 4 = 2*γ 5-γ 4 - γ 6 - mark 5 := congrFun hu 5
    have hb' : b 5 = 2*d 5-d 4 - d 6 := rfl
    change 2*(γ 5 - d 5 - u 5)-(γ 4 - d 4 - u 4) = mark 5 - b 5 + (γ 6 - d 6)
    omega
  have hn : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 := by
    clear hds hd hdt hu hb hm
    have hq : 3*x 2 = 5*q+4*p := by linarith
    have hp : 3*x 4 = 4*q+5*p := by linarith
    have ht : 0 ≤ q+p := by omega
    omega
  intro i
  apply sub_nonneg.mp
  change 0 ≤ x i
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hn
  fin_cases i <;> assumption

set_option maxHeartbeats 400000 in
private theorem e76Flat : (by
  classical
  exact
      let W := Fin 8 → ℤ
      let J := Fin 6
      let L := J → ℤ
      let ct := fun x : W =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4-x 6, 2*x 6-x 5-x 7, 2*x 7-x 6] : W)
      let cj := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4] : L)
      let incl := fun i : J => (Fin.castAdd 2 i : Fin 8)
      let small := fun x : W => fun i : J => x (incl i)
      let top := fun a : L => 3*a 0 + 2*a 1 + 2*a 2 + a 3 + 2*a 4 + a 5
      let δ := fun i j : J => if i = j then (1 : ℤ) else 0
      ∀ (γ : W), 0 ≤ ct γ →
        let a := small (ct γ)
        let r := (2*a 2 + a 3 + a 4 + 2*a 5) % 3
        let mark := if r = 0 then (0 : L) else if r = 1 then δ 3 else δ 5
        ∀ u : L, cj u = a - mark → 0 ≤ u →
          let flat : W := fun i => γ i -
            (if p : i.val < 6 then u ⟨i.val,p⟩ else 0)
          flat ≤ γ ∧ 0 ≤ ct flat ∧ top (small (ct flat)) ≤ 1) := by
  classical
  intro W J L ct cj incl small top δ γ hγ a r mark u hu hu0 flat
  have hdiff (i : J) : small (ct flat) i = a i - cj u i := by
    fin_cases i
    · change 2*(γ 0 - u 0)-(γ 1 - u 1)-(γ 2 - u 2)-(γ 4 - u 4) =
        2*γ 0-γ 1-γ 2-γ 4 - (2*u 0-u 1-u 2-u 4)
      ring
    · change 2*(γ 1 - u 1)-(γ 0 - u 0) =
        2*γ 1-γ 0 - (2*u 1-u 0)
      ring
    · change 2*(γ 2 - u 2)-(γ 0 - u 0)-(γ 3 - u 3) =
        2*γ 2-γ 0-γ 3 - (2*u 2-u 0-u 3)
      ring
    · change 2*(γ 3 - u 3)-(γ 2 - u 2) =
        2*γ 3-γ 2 - (2*u 3-u 2)
      ring
    · change 2*(γ 4 - u 4)-(γ 0 - u 0)-(γ 5 - u 5) =
        2*γ 4-γ 0-γ 5 - (2*u 4-u 0-u 5)
      ring
    · change 2*(γ 5 - u 5)-(γ 4 - u 4)-(γ 6 - 0) =
        2*γ 5-γ 4-γ 6 - (2*u 5-u 4)
      ring
  have he : small (ct flat) = mark := by
    funext i
    rw [hdiff,hu,Pi.sub_apply,sub_sub_cancel]
  have hm : 0 ≤ mark ∧ top mark ≤ 1 := by
    dsimp only [mark]
    split_ifs <;> constructor
    all_goals first | (intro i; change (0 : ℤ) ≤ _; norm_num [δ,J,L] <;> split <;> norm_num) | norm_num [top,δ,J,L]
  refine ⟨?_,?_,he.symm ▸ hm.2⟩
  · intro i
    apply sub_le_self
    split
    · exact hu0 _
    · exact le_rfl
  · have hsmall : 0 ≤ small (ct flat) := he.symm ▸ hm.1
    intro i
    by_cases hi : i.val < 6
    · exact hsmall ⟨i.val,hi⟩
    have h6 : ct flat 6 = ct γ 6 + u 5 := by
      norm_num [ct,flat]
      ring
    have h7 : ct flat 7 = ct γ 7 := by norm_num [ct,flat]
    have h : i = 6 ∨ i = 7 := by
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hi (by decide))
    rcases h with rfl|rfl
    · rw [h6]
      exact add_nonneg (hγ 6) (hu0 5)
    · rw [h7]; exact hγ 7

theorem Conjectures.LanglandsBridges.E8IntegralSupportSharpPrefixBound : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let O := LaurentSeries k
      let regular := fun f : O => ∀ j : ℤ, j < 0 → f.coeff j = 0
      let t := fun a : ℤ => (HahnSeries.single a (1 : k) : O)
      let W := Fin 8 → ℤ
      let J := Fin 6
      let L := J → ℤ
      let ct := fun x : W =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4-x 6, 2*x 6-x 5-x 7, 2*x 7-x 6] : W)
      let cj := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4] : L)
      let incl := fun i : J => (Fin.castAdd 2 i : Fin 8)
      let small := fun x : W => fun i : J => x (incl i)
      let top := fun a : L => 3*a 0 + 2*a 1 + 2*a 2 + a 3 + 2*a 4 + a 5
      let δ := fun i j : J => if i = j then (1 : ℤ) else 0
      let pass := fun (c : O) (x : W) =>
        (∀ i, regular (t (ct x i))) ∧ regular (c * t (-top (small (ct x))))
      ∀ (γ : W) (c : O),
        0 ≤ ct γ → regular c → c.coeff 0 = 0 → c.coeff 1 ≠ 0 →
        let a := small (ct γ)
        let r := (2*a 2 + a 3 + a 4 + 2*a 5) % 3
        let mark := if r = 0 then (0 : L) else if r = 1 then δ 3 else δ 5
        ∃! u : L,
          cj u = a - mark ∧
          let flat : W := fun i => γ i -
            (if p : i.val < 6 then u ⟨i.val,p⟩ else 0)
          0 ≤ u ∧ flat ≤ γ ∧ 0 ≤ ct flat ∧ pass c flat ∧
          (∀ i : J, max 0 ((a i - (δ 3 i + δ 5 i) + 1) / 2) ≤ u i) ∧
          ∀ (T : Type) [AddCommGroup T] [Module k T]
            (d : W) (z : Fin 248 → O) (v : Fin 248 → ℕ → T)
            (df : T →ₗ[k] k) (A B : ℤ → Type) (sp : ∀ j, A j → B j),
            (∀ i, regular (t (γ i - d i))) →
            (∀ j n, df (v j n) = (z j).coeff (-(n : ℤ)-1)) →
            (Function.Surjective df → ∀ j, Function.Bijective (sp j)) →
            ((∀ j, regular (z j)) →
              0 ≤ small (ct d) ∧ top (small (ct d)) ≤ 1) →
            ((∃ j, ¬ Function.Bijective (sp j)) ∨ (∀ j, regular (z j))) →
            (∀ j, regular (z j)) ∧ d ≤ flat ∧
              (∀ i : J, u i ≤ γ (incl i) - d (incl i))) := by
  classical
  intro k _ _ _ O regular t W J L ct cj incl small top δ pass γ c hγ hc hz h1 a r mark
  have ha : 0 ≤ a := fun i => hγ (incl i)
  obtain ⟨u,⟨hu,hu0,hbound⟩,_⟩ := e76Six a ha
  have he : cj u = a - mark := hu
  have hinj : Function.Injective cj := e76Inj
  refine ⟨u,⟨he,?_⟩,?_⟩
  · intro flat
    have hh : flat ≤ γ ∧ 0 ≤ ct flat ∧ top (small (ct flat)) ≤ 1 :=
      e76Flat γ hγ u he hu0
    refine ⟨hu0,hh.1,hh.2.1,⟨fun i => (e76Reg (k := k) _).mpr (hh.2.1 i),
      e76Mul c hc hz _ hh.2.2⟩,hbound,?_⟩
    intro T _ _ d z v df A B sp hd hv hsp hsmall hdef
    have hreg : ∀ j, regular (z j) := by
      rcases hdef with ⟨i,hi⟩|hr
      · intro j l hl
        by_contra hne
        apply hi
        apply hsp
        have hval : df (v j (-l-1).toNat) = (z j).coeff l := by
          rw [hv,show -(((-l-1).toNat : ℕ) : ℤ)-1 = l by omega]
        intro b
        exact ⟨(b / (z j).coeff l) • v j (-l-1).toNat,by
          rw [map_smul,hval,smul_eq_mul,div_mul_cancel₀ _ hne]⟩
      · exact hr
    have hdγ : d ≤ γ := fun i => sub_nonneg.mp ((e76Reg (k := k) _).mp (hd i))
    have hle : ∀ i : J, u i ≤ γ (incl i) - d (incl i) :=
      e76Max γ d hdγ (hsmall hreg).1 (hsmall hreg).2 u he
    refine ⟨hreg,?_,hle⟩
    intro i
    dsimp only [flat]
    split
    · next hp =>
        have hh' : u ⟨i.val,hp⟩ ≤ γ i - d i := hle ⟨i.val,hp⟩
        omega
    · rw [sub_zero]; exact hdγ i
  · intro u' hu'
    exact hinj (hu'.1.trans he.symm)

