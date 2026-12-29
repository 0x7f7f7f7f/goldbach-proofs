import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.PinnedMiddleReturnAndFramedDetection : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (q u : ℕ), 1 < q →
      let X := Fin 6 → Bool
      let perm := fun (a : Bool) (i : Fin 6) =>
        if a then (![0,1,4,5,2,3] : Fin 6 → Fin 6) i else i
      let oddN := fun x : X => (Finset.univ.filter (fun i => x i = true)).card
      let swap := fun (a : Bool) (x : X) =>
        if a then (if x 2 && x 4 then (1 : ℕ) else 0) +
          (if x 3 && x 5 then (1 : ℕ) else 0) else 0
      let tor := fun a : Bool => fun x y : X =>
        if (∀ i, x i = y (perm a i)) then
          (-1 : E) ^ (swap a y) * (q : E) ^ (6 - oddN y) else 0
      let fac := fun a : Bool =>
        if a then ((q : E) - 1) ^ 2 * ((q : E) ^ 2 - 1) ^ 2
        else ((q : E) - 1) ^ 6
      (∀ a, (∑ x, (-1 : E) ^ oddN x * tor a x x) = fac a ∧ fac a ≠ 0) ∧
      ∀ (I : Type) [Fintype I] (grade : I → ℤ) (R : Matrix I I E)
        (opp middle : Bool) (C G J : Type) (fr : C → G) (j : G → J)
        (chart : C → J) (tr : J → E) (fib : X → Finset C)
        (coeff : X → E) (special : E),
        let old := ∑ i, (-1 : E) ^ grade i * R i i
        let shifted := ∑ i : I, ∑ x : X,
          (-1 : E) ^ (grade i + (oddN x : ℤ) + 2 * (u : ℤ)) *
            R i i * tor opp x x * (q : E) ^ u
        (∀ w, j (fr w) = chart w) →
        (∀ x, ((∃ i, x i ≠ x (perm opp i)) → coeff x = 0)) →
        special = (if middle then shifted else old) →
        special = (∑ x, coeff x * ∑ w ∈ fib x, tr (chart w)) →
        shifted = old * ((q : E) ^ u * fac opp) ∧
        special = old * (if middle then (q : E) ^ u * fac opp else 1) ∧
        (old ≠ 0 →
          special ≠ 0 ∧
          ∃ x : X, (∀ i, x i = x (perm opp i)) ∧
            ∃ w ∈ fib x, tr (chart w) ≠ 0 ∧ j (fr w) = chart w ∧
              tr (j (fr w)) ≠ 0)) := by
  classical
  intro E _ _ q u hq X perm oddN swap tor fac
  let B := Bool × Bool
  let e : (B × B × B) ≃ X :=
    { toFun := fun b => ![b.1.1,b.1.2,b.2.1.1,b.2.2.1,b.2.1.2,b.2.2.2]
      invFun := fun x => ((x 0,x 1),(x 2,x 4),(x 3,x 5))
      left_inv := fun _ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  let z : Bool → E := fun b => if b then -1 else q
  let f := fun (a : Bool) (x : B) =>
    if a then (if x.1 = x.2 then (-1:E) ^ (if x.1 && x.2 then (1:ℕ) else 0) *
      (z x.1 * z x.2) else 0) else z x.1 * z x.2
  have mulZ (x : X) : (-1:E) ^ oddN x * (q:E) ^ (6 - oddN x) = ∏ i, z (x i) := by
    have hc : ((Finset.univ : Finset (Fin 6)).filter (fun i => ¬ x i = true)).card =
        6 - oddN x := by
      have := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => x i = true)
      simp only [Finset.card_univ,Fintype.card_fin] at this
      unfold oddN
      omega
    symm
    change (∏ i, if x i then (-1:E) else (q:E)) = _
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,hc]
  have hf (a : Bool) (b : B × B × B) :
      (-1:E) ^ oddN (e b) * tor a (e b) (e b) = f false b.1 * (f a b.2.1 * f a b.2.2) := by
    let x := e b
    have hp : (∏ i, z (x i)) = z b.1.1 * z b.1.2 * z b.2.1.1 * z b.2.2.1 *
        z b.2.1.2 * z b.2.2.2 := by
      simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,←mul_assoc]
      rfl
    have he : (∀ i, x i = x (perm true i)) ↔ (b.2.1.1 = b.2.1.2 ∧ b.2.2.1 = b.2.2.2) := by
      refine ⟨fun h => ⟨h 2,h 3⟩,?_⟩
      rintro ⟨h,g⟩ i
      fin_cases i
      · rfl
      · rfl
      · exact h
      · exact g
      · exact h.symm
      · exact g.symm
    unfold tor
    cases a
    · rw [ite_eq_left (show ∀ i, e b i = e b (perm false i) from fun _ => rfl)]
      change (-1:E) ^ oddN x * ((-1:E) ^ (0:ℕ) * (q:E) ^ (6 - oddN x)) = _
      rw [pow_zero,one_mul,mulZ,hp]
      simp only [f,Bool.false_eq_true,ite_false]
      ring
    · change (-1:E) ^ oddN x * (if ∀ i, x i = x (perm true i) then _ else _) = _
      by_cases h : b.2.1.1 = b.2.1.2 ∧ b.2.2.1 = b.2.2.2
      · rw [ite_eq_left (he.mpr h),mul_left_comm,mulZ,hp]
        have sw : swap true x = (if b.2.1.1 && b.2.1.2 then (1:ℕ) else 0) +
            (if b.2.2.1 && b.2.2.2 then (1:ℕ) else 0) := rfl
        change (-1:E) ^ swap true x * _ = _
        rw [sw,pow_add]
        simp only [f,ite_eq_left h.1,ite_eq_left h.2,Bool.false_eq_true,ite_false,ite_true]
        ring
      · rw [ite_eq_right (mt he.mp h),mul_zero]
        simp only [f,Bool.false_eq_true,ite_false,ite_true]
        by_cases h1 : b.2.1.1 = b.2.1.2
        · rw [ite_eq_right (fun h2 => h ⟨h1,h2⟩),mul_zero,mul_zero]
        rw [ite_eq_right h1,zero_mul,mul_zero]
  have s0 : (∑ i, f false i) = ((q:E)-1)^2 := by
    unfold B at *
    simp [Fintype.sum_prod_type,f,z]
    <;> ring
  have s1 : (∑ i, f true i) = (q:E)^2-1 := by
    unfold B at *
    simp [Fintype.sum_prod_type,f,z]
    <;> ring
  have torSum (a : Bool) : (∑ x, (-1 : E) ^ oddN x * tor a x x) = fac a := by
    rw [←Equiv.sum_comp e (fun x => (-1 : E) ^ oddN x * tor a x x)]
    simp_rw [hf]
    rw [Fintype.sum_prod_type]
    have aux (b : B) : (∑ i : B × B, f false b * (f a i.1 * f a i.2)) =
        f false b * ((∑ i, f a i) * ∑ i, f a i) := by
      rw [←Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [aux]
    rw [←Finset.sum_mul,s0]
    cases a <;> simp only [s0,s1,fac,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have fn (a : Bool) : fac a ≠ 0 := by
    have h1 : (q:E) ≠ 1 := by exact_mod_cast hq.ne'
    have h2 : (q:E)^2 ≠ 1 := by
      exact_mod_cast (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)).ne'
    cases a <;> simp [fac,sub_ne_zero.mpr h1,sub_ne_zero.mpr h2]
  refine ⟨fun a => ⟨torSum a,fn a⟩,?_⟩
  intro I _ grade R opp middle C G J fr j chart tr fib coeff special old shifted hfr hz hspec hsum
  have shift : shifted = old * ((q:E)^u * fac opp) := by
    unfold shifted old
    rw [←torSum opp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zpow_add₀ (by norm_num : (-1:E) ≠ 0),zpow_add₀ (by norm_num : (-1:E) ≠ 0),
      zpow_natCast,zpow_mul,show (-1:E)^(2:ℤ) = 1 by norm_num,one_zpow]
    ring
  have good : special = old * (if middle then (q:E)^u * fac opp else 1) := by
    rw [hspec,shift]
    split <;> simp
  refine ⟨shift,good,?_⟩
  intro ho
  have hn : special ≠ 0 := by
    rw [good]
    apply mul_ne_zero ho
    split
    · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))) (fn opp)
    · exact one_ne_zero
  refine ⟨hn,?_⟩
  rw [hsum] at hn
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hxc := left_ne_zero_of_mul hx
  obtain ⟨w,hw,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
  exact ⟨x,fun i => Classical.byContradiction fun hi => hxc (hz x ⟨i,hi⟩),w,hw,hne,hfr w,by rwa [hfr]⟩
