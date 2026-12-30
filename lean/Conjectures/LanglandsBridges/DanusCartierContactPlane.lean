import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusCartierContactPlane : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (D : k →+ k) (h i : k),
      (∀ a b, D (a*b) = a * D b + b * D a) →
      (∀ a, (D a = 0 ↔ ∃ b, a = b^2)) →
      (∀ a, D (D a) = 0) → D h ≠ 0 →
      let K := {v : Fin 4 → k // v 3^2 + h*v 1^2 + i*v 2^2 + i*h*v 0^2 = 0}
      ∃ e : k ≃ K, ∀ a, let v := (e a).val
        v 0^2 = D a ∧ v 2^2 = D (h*a) ∧ v 1^2 = D (i*a) ∧
        v 3^2 = D (h*i*a) ∧ (v 2^2 + h*v 0^2) / D h = a) := by
  classical
  intro k _ _ D h i prod ker nil nz K
  have dvd (b : k) : D (h*b) + h*D b = b * D h := by
    rw [prod,add_comm (h * D b),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have pair (b p q : k) (e : b * D h = p^2 + h*q^2) :
      D b = q^2 ∧ D (h*b) = p^2 := by
    have a := congrArg D e
    rw [prod,nil,mul_zero,zero_add,map_add,(ker _).mpr ⟨p,rfl⟩,zero_add,prod,
      (ker _).mpr ⟨q,rfl⟩,mul_zero,zero_add] at a
    have z : D b = q^2 := mul_left_cancel₀ nz (a.trans (mul_comm _ _))
    exact ⟨z,add_right_cancel ((dvd b).trans (e.trans (by rw [z])))⟩
  choose r hr using (fun a => (ker _).mp (nil a))
  let v (a : k) : Fin 4 → k := ![r a,r (i*a),r (h*a),r (h*i*a)]
  have mem (a : k) : v a ∈ {x : Fin 4 → k | x 3^2 + h*x 1^2 + i*x 2^2 + i*h*x 0^2 = 0} := by
    change (r (h*i*a))^2+h*(r (i*a))^2+i*(r (h*a))^2+i*h*(r a)^2 = 0
    rw [←hr,←hr,←hr,←hr,mul_assoc h i,dvd]
    rw [mul_assoc i h,add_assoc,←mul_add,dvd,←mul_assoc,CharTwo.add_self_eq_zero]
  let g (x : K) := (x.val 2^2 + h*x.val 0^2) / D h
  have left (a : k) : g ⟨v a,mem a⟩ = a := by
    change ((r (h*a))^2+h*(r a)^2)/D h = a
    rw [←hr,←hr,dvd,mul_div_cancel_right₀ _ nz]
  have right (x : K) : v (g x) = x.val := by
    have t : g x * D h = x.val 2^2 + h*x.val 0^2 := div_mul_cancel₀ _ nz
    have u : (i*g x) * D h = x.val 3^2 + h*x.val 1^2 := by
      have a := x.property
      rw [mul_assoc,t,mul_add,←mul_assoc i h]
      have e : x.val 3^2 + h*x.val 1^2 + (i*x.val 2^2 + i*h*x.val 0^2) = 0 := by rw [←add_assoc];exact a
      rw [←CharTwo.neg_eq (i*x.val 2^2 + i*h*x.val 0^2)]
      exact (eq_neg_of_add_eq_zero_left e).symm
    obtain ⟨a,b⟩ := pair _ _ _ t
    obtain ⟨c,d⟩ := pair _ _ _ u
    funext j
    apply CharTwo.sq_inj.mp
    fin_cases j <;> simp [v,←hr,a,b,c,d,mul_assoc]
  let E : k ≃ K := ⟨fun a => ⟨v a,mem a⟩,g,left,fun x => Subtype.ext (right x)⟩
  exact ⟨E,fun a => ⟨(hr _).symm,(hr _).symm,(hr _).symm,(hr _).symm,left a⟩⟩
