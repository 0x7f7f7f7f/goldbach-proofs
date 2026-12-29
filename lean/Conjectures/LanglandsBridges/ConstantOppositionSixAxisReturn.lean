import Mathlib

set_option maxHeartbeats 950000 in
private theorem parity_test :
    ∀ a b c d : Bool,
    let σ : Fin 6 → Fin 6 := ![0,1,4,5,2,3]
    let x : Fin 6 → Bool := ![a,b,c,d,c,d]
    let y : Fin 4 → Bool := ![a,b,c,d]
    let A := Finset.univ.filter (fun i => x i = false)
    (A.card + ((A ×ˢ A).filter
       (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card) % 2 =
       (Finset.univ.filter (fun i => y i = false)).card % 2 := by
  decide

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.ConstantOppositionSixAxisReturn : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (q e : ℕ), 1 < q →
      let I := Fin 6
      let J := Fin 4
      let σ : I → I := ![0,1,4,5,2,3]
      let orbit : I → J := ![0,1,2,3,2,3]
      let corner := I → Bool
      let fixed := fun x : corner => ∀ i, x (σ i) = x i
      let sign := fun x : corner =>
        let A := Finset.univ.filter (fun i => x i = false)
        (-1 : E)^(A.card + ((A ×ˢ A).filter
          (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card)
      let close := fun t : corner → E =>
        ∑ x : corner, if fixed x then sign x * t x else 0
      (∀ (k B : Type) [Field k] [Nonempty B] (δ : I → B → kˣ),
        let desc := fun j : J =>
          ∃ (a : I → k) (b : k), b ≠ 0 ∧
            ∀ i, (orbit i = j → ∀ v, a i = (δ i v : k) * b)
        ((∀ j, desc j) ↔ (∃ c : I → kˣ, ∀ i v, δ i v = c i)) ∧
        ∀ t : corner → E,
          (∀ j, (¬desc j → ∀ x y : corner,
            ((∀ i, (orbit i ≠ j → x i = y i)) → t x = t y))) →
          (¬(∀ j, desc j) → close t = 0)) ∧
      let a := (q : E)
      let G := ∑ b : Bool, if b then (-1:E) else a
      let pair := ∑ x : Bool × Bool,
        if x.1 = x.2 then
          (if x.1 then (-1:E) else a) * (if x.2 then (-1:E) else a) *
            (if x.1 && x.2 then (-1:E) else 1)
        else 0
      let weight := fun (x : corner) (y : J → Bool) (i : J) =>
        let j := Fin.castAdd 2 i
        if i.val < 2 then (if y i = x j then G else (0 : E))
        else if x j then (if y i then pair-G else G)
        else if y i then 0 else pair
      ∀ (f : (J → Bool) → E) (t : corner → E),
        let μ := ∑ y : J → Bool,
          (-1 : E)^((Finset.univ.filter fun i => y i = false).card) * f y
        μ ≠ 0 →
        (∀ x : corner, (fixed x →
          t x = a^e * ∑ y : J → Bool, (∏ i, weight x y i) * f y)) →
        G = a-1 ∧ pair = a^2-1 ∧
        (∀ x : corner, (fixed x → sign x =
          (-1 : E)^((Finset.univ.filter
            fun i : J => x (Fin.castAdd 2 i) = false).card))) ∧
        close t = a^(e+2) * (a-1)^4 * μ ∧ close t ≠ 0) := by
  classical
  intro E _ _ q e hq I J σ orbit corner fixed sign close
  let Y := J → Bool
  let up := fun y : Y => fun i : I => y (orbit i)
  let dn := fun x : corner => fun j : J => x (Fin.castAdd 2 j)
  let sg := fun y : Y => (-1:E)^((Finset.univ.filter fun j => y j = false).card)
  let u := fun b : Bool => if b = false then (-1 : E) else 1
  have prod (y : Y) : sg y = ∏ i, u (y i) := by
    dsimp only [sg,u]
    rw [← Finset.prod_filter,Finset.prod_const]
  have du (y : Y) : dn (up y) = y := by
    funext i
    fin_cases i <;> rfl
  have ud (x : corner) (h : fixed x) : up (dn x) = x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h 4
    · exact h 5
  have fx (y : Y) : fixed (up y) := by
    intro i
    fin_cases i <;> rfl
  have su (y : Y) : sign (up y) = sg y := by
    have vx : up y = ![y 0,y 1,y 2,y 3,y 2,y 3] := by funext i;fin_cases i <;> rfl
    have vy : y = ![y 0,y 1,y 2,y 3] := by funext j;fin_cases j <;> rfl
    rw [vx,congrArg sg vy]
    dsimp only [sign,sg]
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=E)
      (Finset.univ.filter (fun j : J => (![y 0,y 1,y 2,y 3] : J → Bool) j = false)).card]
    exact congrArg ((-1:E)^·) (parity_test (y 0) (y 1) (y 2) (y 3))
  have sf (x : corner) (h : fixed x) : sign x = sg (dn x) :=
    (congrArg sign (ud x h)).symm.trans (su (dn x))
  have cl (t : corner → E) : close t = ∑ y : Y, sg y * t (up y) := by
    unfold close
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun x _ => dn x) (fun y _ => up y) (fun _ _ => Finset.mem_univ _)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fx y⟩)
      (fun x hx => ud x (Finset.mem_filter.mp hx).2) (fun y _ => du y) ?_
    intro x hx
    rw [ud x (Finset.mem_filter.mp hx).2,sf x (Finset.mem_filter.mp hx).2]
  constructor
  · intro k B _ _ δ desc
    constructor
    · constructor
      · intro all
        let w := Classical.arbitrary B
        refine ⟨fun i => δ i w,fun i v => ?_⟩
        obtain ⟨a,b,b0,h⟩ := all (orbit i)
        exact Units.ext (mul_right_cancel₀ b0 ((h i rfl v).symm.trans (h i rfl w)))
      · rintro ⟨c,hc⟩ j
        exact ⟨fun i => c i,1,one_ne_zero,fun i _ v => by rw [hc,mul_one]⟩
    intro t h nd
    obtain ⟨j,hj⟩ := not_forall.mp nd
    let flip := fun y : Y => fun i => if i = j then !(y i) else y i
    have invol (y : Y) : flip (flip y) = y := by
      funext i;by_cases a : i=j <;> simp [flip,a]
    have ne (y : Y) : flip y ≠ y := by
      intro eq
      have n := congrFun eq j
      cases e : y j <;> simp [flip,e] at n
    have neg (y : Y) : sg (flip y) = -sg y := by
      rw [prod,prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => u (y i)) (Finset.mem_univ j)]
      have rest : (∏ i ∈ Finset.univ.erase j, u (flip y i)) =
          ∏ i ∈ Finset.univ.erase j, u (y i) := by
        exact Finset.prod_congr rfl fun i hi => by simp [flip,(Finset.mem_erase.mp hi).1]
      rw [rest]
      cases v : y j <;> simp [flip,u,v]
    rw [cl]
    refine Finset.sum_involution (fun y _ => flip y) ?_ (fun y _ _ => ne y)
      (fun _ _ => Finset.mem_univ _) (fun y _ => invol y)
    intro y _
    have he := h j hj (up y) (up (flip y)) (fun i hi => by simp [up,flip,hi])
    rw [neg,← he,neg_mul,add_neg_cancel]
  intro a G pair weight f t μ hn ht
  have ge : G = a-1 := by simp [G];ring
  have pe : pair = a^2-1 := by
    simp [pair,Fintype.sum_prod_type]
    ring
  refine ⟨ge,pe,sf,?_⟩
  let v := fun (i : J) (b c : Bool) =>
    if i.val < 2 then (if c = b then G else (0:E))
    else if b then (if c then pair-G else G)
    else if c then 0 else pair
  have wv (y z : Y) (i : J) : weight (up z) y i = v i (z i) (y i) := by
    exact congrArg (fun b => v i b (y i)) (congrFun (du z) i)
  have each (i : J) (c : Bool) : (∑ b : Bool, u b * v i b c) =
      (if i.val < 2 then 1 else a)*(a-1)*u c := by
    by_cases h : i.val ≤ 1 <;> cases c <;>
      simp [v,u,h,ge,pe] <;> ring
  have total (y : Y) : (∑ z : Y, sg z * ∏ i, weight (up z) y i) =
      a^2*(a-1)^4*sg y := by
    calc
      _ = ∏ i : J, ∑ b : Bool, u b * v i b (y i) := by
        rw [Fintype.prod_sum (κ:=fun _ : J => Bool) (fun i b => u b * v i b (y i))]
        exact Finset.sum_congr rfl fun z _ => by simp_rw [prod,wv,Finset.prod_mul_distrib]
      _ = _ := by
        simp_rw [each,Finset.prod_mul_distrib,← prod]
        have fac : (∏ i : J, if i.val < 2 then (1:E) else a) = a^2 := by
          norm_num [J,Fin.prod_univ_four,pow_two]
        rw [fac,Finset.prod_const,Finset.card_univ]
        rfl
  have main : close t = a^(e+2)*(a-1)^4*μ := by
    rw [cl]
    simp_rw [fun z => ht (up z) (fx z),Finset.mul_sum]
    rw [Finset.sum_comm]
    change _ = _ * (∑ y : Y, sg y * f y)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [pow_add]
    calc
      _ = a^e * (∑ z : Y, sg z * ∏ i, weight (up z) y i) * f y := by
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [total]; ring
  have ap : a ≠ 0 := by unfold a; exact_mod_cast (show q ≠ 0 by omega)
  have aq : a-1 ≠ 0 := sub_ne_zero.mpr (by unfold a; exact_mod_cast (show q ≠ 1 by omega))
  exact ⟨main,main.symm ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _ ap) (pow_ne_zero _ aq)) hn⟩
