import Conjectures.Collatz.InverseUniformGrowth.G056
section
 



noncomputable section

namespace Ternary.Syracuse.Controlled

open Finset Filter Real
open scoped Topology

open Ternary.ModBlock Ternary.Words Ternary.Syracuse.Rows
open Ternary.Syracuse.Geometric (tag tail slope tag_tail short_tag separated_row)

 
structure Profile where
  size : ℕ
  prob : Fin size → ℝ


 
structure Valid (θ : Profile) : Prop where
  law : Law θ.prob
  atom : ∀ i, θ.prob i ≤ (3:ℝ)⁻¹
  exp : ∑ i, θ.prob i * (9/8:ℝ)^(i.val+1) ≤ 3

variable {θ : Profile} {n m : ℕ} {q : ℝ}

def mass (θ : Profile) (n : ℕ) : (Fin n → Fin θ.size) → ℝ := iid θ.prob n

def mu (θ : Profile) : Family 3 := (model θ.size).dist θ.prob

theorem mass_law (hθ : Valid θ) (n : ℕ) : Law (mass θ n) := iid_law hθ.law _

theorem tower (hθ : Valid θ) (hq : 1 < q) : Tower (mu θ) q :=
  (model θ.size).tower hθ.law hq

theorem mu_law (hθ : Valid θ) (n : ℕ) : Law (mu θ n) := (model θ.size).dist_law hθ.law n

theorem input_moment (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    moment q (mass θ n) ≤ (3:ℝ)^(-((q-1)*n)) := by
  obtain ⟨i,_⟩ := hθ.law.exists_pos
  let _ : Nonempty (Fin θ.size) := ⟨i⟩
  have hw := hθ.law
  have hpeak : peak (θ.prob) ≤ (3:ℝ)⁻¹ := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (θ.prob)
    exact h.le.trans (hθ.atom i)
  have hm := (peak_sandwich hw hq).2.trans
    (Real.rpow_le_rpow (peak_pos hw).le hpeak (sub_nonneg.mpr hq.le))
  rw [mass, iid_moment hw, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), ← inv_pow]
  rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3)] at hm
  exact pow_le_pow_left₀ (moment_pos hw q).le hm n

theorem product_exp (hθ : Valid θ) (n : ℕ) :
    (∑ v, mass θ n v * (9/8:ℝ)^(letters v).sum) ≤ 3^n := by
  let f := fun i : Fin θ.size => θ.prob i * (9/8:ℝ)^(i.val+1)
  have he (v : Fin n → Fin θ.size) :
      mass θ n v * (9/8:ℝ)^(letters v).sum = ∏ j, f (v j) := by
    simp only [mass, iid, letters, List.sum_reverse, List.sum_ofFn, f,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => f), prod_const, card_univ, Fintype.card_fin]
  have h0 : 0 ≤ ∑ i, f i :=
    sum_nonneg fun i _ => mul_nonneg (hθ.law.nonneg _) (by positivity)
  exact pow_le_pow_left₀ h0 hθ.exp n

 
theorem tail_mass (hθ : Valid θ) (n : ℕ) :
    (∑ v, if 20*n < (letters v).sum then mass θ n v else 0) ≤ ((3:ℝ)⁻¹)^n := by
  apply le_of_mul_le_mul_left _ (show 0 < (9/8:ℝ)^(20*n) by positivity)
  rw [mul_sum]
  refine le_trans ?_ ((product_exp hθ n).trans ?_)
  · apply sum_le_sum
    intro v _
    have h0 := (mass_law hθ n).nonneg v
    split
    next hs =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hs.le) h0
    next => exact (mul_zero _).le.trans (mul_nonneg h0 (by positivity))
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem tag_mass (hθ : Valid θ) (n : ℕ) :
    push tag (mass θ n) (tail n) ≤ (3:ℝ)⁻¹^n := by
  simpa only [push, tag_tail] using tail_mass hθ n

theorem tag_charge (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    (push tag (mass θ n) (tail n))^q ≤ (3:ℝ)^(-((q-1)*n)) := by
  have he := Real.rpow_le_rpow (((mass_law hθ n).push tag).nonneg _) (tag_mass hθ n)
    (zero_lt_one.trans hq).le
  refine he.trans ?_
  rw [inv_pow, Real.inv_rpow (by positivity : 0 ≤ (3:ℝ)^n), ← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

theorem component (hθ : Valid θ) (hq : 1 < q) (y : ZMod (3^n)) (i : Fin (20*n+2)) :
    Component (mu θ) q m
      (mix (slope m) ((model θ.size).offset n m)
        (row (mass θ n) (pair ((model θ.size).code n) tag) (y,i)) (mu θ m))
      (cost (mass θ n) ((model θ.size).code n) tag ((model θ.size).offset n m) (tail n) q y i) := by
  let f := pair ((model θ.size).code n) tag
  let a := row (mass θ n) f (y,i)
  have hw := mass_law hθ n
  have ha : Law a := row_law hw f _
  unfold cost
  split
  next => exact Or.inl ⟨rfl, mix_moment _ _ ha (mu_law hθ _) hq⟩
  next hh =>
    obtain ⟨hi,hp⟩ := not_or.mp hh
    have hw' : 0 < push f (mass θ n) (y,i) := lt_of_le_of_ne
      ((hw.push f).nonneg _) (Ne.symm hp)
    let u := (unit_two m i.val).unit
    have he (v : Fin n → Fin θ.size) (hv : 0 < a v) : slope m v = u := by
      have h : tag v = i := congrArg Prod.snd (row_support f _ hw' hv)
      exact congrArg (fun d => (unit_two m d).unit) (short_tag h hi).1
    refine Or.inr ⟨push ((model θ.size).offset n m) a,u,0,ha.push _,?_,rfl⟩
    simp only [add_zero]
    exact mix_convolution _ _ ha _ _ he


 
theorem joint_recombine (hθ : Valid θ) (n m : ℕ) (y : ZMod (3^n)) (z : ZMod (3^m)) :
    push (splitEquiv 3 n m) (mu θ (n+m)) (y,z) =
      ∑ i, push (pair ((model θ.size).code n) tag) (mass θ n) (y,i) *
        mix (slope m) ((model θ.size).offset n m)
          (row (mass θ n) (pair ((model θ.size).code n) tag) (y,i)) (mu θ m) z := by
  rw [recombine _ _ (mass_law hθ _)]
  refine ((model θ.size).split_distribution (θ.prob) n m y z).trans ?_
  apply sum_congr rfl
  intro v _
  by_cases h : (model θ.size).code n v = y
  · rw [← h]
    rfl
  · simp only [h,ite_false,mul_zero]


 
theorem grouped (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    Grouped (mu θ) q n (20*n) (20*n+2) (2*(3:ℝ)^(-((q-1)*n))) := by
  let f := (model θ.size).code n
  let g := (model θ.size).offset n (20*n)
  let w := mass θ n
  let a := row w (pair f tag)
  have hw : Law w := mass_law hθ n
  refine ⟨fun y i => push (pair f tag) w (y,i),
    fun y i => mix (slope (20*n)) g (a (y,i)) (mu θ (20*n)),
    cost w f tag g (tail n) q, fun y i => (hw.push _).nonneg _, ?_,
    fun y i => mix_law _ _ (row_law hw _ _) (mu_law hθ _),
    fun y i => component hθ hq y i, joint_recombine hθ _ _, ?_⟩
  · intro y
    exact congrFun (left_push f tag w) y
  · have hc := total_charge hw hq f tag g (tail n) separated_row
    refine hc.trans ?_
    rw [two_mul]
    exact add_le_add (input_moment hθ hq n) (tag_charge hθ hq n)

end Ternary.Syracuse.Controlled
end
end
