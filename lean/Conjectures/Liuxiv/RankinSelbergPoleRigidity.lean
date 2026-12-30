import Mathlib

theorem Conjectures.Liuxiv.RankinSelbergPoleRigidity : (∀ (V : Type) (n : ℕ) (d : V → ℕ) (S : Finset V) (R : ℝ)
    (a b : V → Fin n → ℂ) (L M : ℝ → ℂ) (c : ℂ),
  0 < R → R < 1 → (∀ v, 0 < d v) →
  (∀ v i, ‖a v i‖ ≤ 1 ∧ ‖b v i‖ ≤ 1) →
  let P := fun (u : V → Fin n → ℂ) (v : V) =>
    ∏ i, (1 - Polynomial.C (u v i) * Polynomial.X)
  let D := fun (u : V → Fin n → ℂ) (v : V) (x : ℝ) =>
    ∏ i, (P u v).eval (star (a v i) * (x : ℂ)^(d v))
  let F := fun (u : V → Fin n → ℂ) (x : ℝ) => ∏ v ∈ S, D u v x
  let left := nhdsWithin R (Set.Iio R)
  let res := fun (f : ℝ → ℂ) (x : ℝ) => ((R - x : ℝ) : ℂ) * f x
  (∀ v ∉ S, P a v = P b v) →
  (∀ x : ℝ, 0 < x → x < R →
    HasProd (fun v => (D a v x)⁻¹) (L x) ∧ HasProd (fun v => (D b v x)⁻¹) (M x)) →
  c ≠ 0 → Filter.Tendsto (res L) left (nhds c) →
  (P a ≠ P b → ∃ y, Filter.Tendsto M left (nhds y)) →
  (∀ x : ℝ, 0 < x → x < R → L x * F a x = M x * F b x) ∧
  F a R ≠ 0 ∧ F b R ≠ 0 ∧
  Filter.Tendsto (res M) left (nhds (c * F a R / F b R)) ∧
  ∀ v, P a v = P b v) := by
  classical
  intro V n d S R a b L M c hR hR1 hd hab P D F left res ho hp hc hl hbad
  have nz (u : V → Fin n → ℂ) (hu : ∀ v i, ‖u v i‖ ≤ 1) (x : ℝ)
      (hx : 0 < x) (hx1 : x < 1) (v : V) : D u v x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp only [P]
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]
    apply sub_ne_zero.mpr
    intro e
    have h : ‖u v j * (star (a v i) * (x : ℂ) ^ d v)‖ < 1 := by
      rw [norm_mul,norm_mul,norm_star,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
      rw [← mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg hx.le _)
        (mul_le_one₀ (hu v j) (norm_nonneg _) (hab v i).1))
        (pow_lt_one₀ hx.le hx1 (hd v).ne')
    rw [← e,norm_one] at h
    exact (lt_irrefl _ h)
  have na := nz a (fun v i => (hab v i).1)
  have nb := nz b (fun v i => (hab v i).2)
  have za : F a R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => na R hR hR1 v
  have zb : F b R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => nb R hR hR1 v
  have ident (x : ℝ) (hx : 0 < x) (hxR : x < R) : L x * F a x = M x * F b x := by
    have finite (u : V → Fin n → ℂ) :
        HasProd (fun v => if v ∈ S then D u v x else 1) (F u x) := by
      have t : HasProd (fun v => if v ∈ S then D u v x else 1)
          (∏ v ∈ S, if v ∈ S then D u v x else 1) :=
        hasProd_prod_of_ne_finset_one (fun v hv => if_neg hv)
      rw [Finset.prod_congr rfl (g:=fun v => D u v x) (fun v hv => if_pos hv)] at t
      exact t
    obtain ⟨ha,hb⟩ := hp x hx hxR
    apply (ha.mul (finite a)).unique
    apply (hb.mul (finite b)).congr_fun
    intro v
    by_cases h : v ∈ S
    · simp [h,na x hx (hxR.trans hR1),nb x hx (hxR.trans hR1)]
    · simp [h,D,ho v h]
  have ev : ∀ᶠ x in left, 0 < x ∧ x < R :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)) self_mem_nhdsWithin
  have ct (u : V → Fin n → ℂ) : Filter.Tendsto (F u) left (nhds (F u R)) := by
    have h : Continuous (F u) := by
      dsimp only [F,D]
      fun_prop
    exact h.continuousAt.continuousWithinAt
  have hm : Filter.Tendsto (res M) left (nhds (c * F a R / F b R)) := by
    apply ((hl.mul (ct a)).div (ct b) zb).congr'
    filter_upwards [ev] with x hx
    have z : F b x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
      nb x hx.1 (hx.2.trans hR1) v
    dsimp only [res,Pi.div_apply]
    rw [div_eq_iff z,mul_assoc,ident x hx.1 hx.2,mul_assoc]
  refine ⟨ident,za,zb,hm,?_⟩
  by_cases eq : P a = P b
  · exact fun v => congrFun eq v
  obtain ⟨y,hy⟩ := hbad eq
  have zero : Filter.Tendsto (res M) left (nhds 0) := by
    have t : Continuous (fun x : ℝ => ((R - x : ℝ) : ℂ)) := by fun_prop
    have f : Filter.Tendsto (fun x : ℝ => ((R - x : ℝ) : ℂ)) left (nhds 0) := by
      have r : Filter.Tendsto (fun x : ℝ => ((R - x : ℝ) : ℂ)) left (nhds ((R - R : ℝ) : ℂ)) := t.continuousWithinAt
      simpa only [sub_self,Complex.ofReal_zero] using r
    simpa only [zero_mul] using f.mul hy
  haveI : left.NeBot := inferInstanceAs (Filter.NeBot (nhdsWithin R (Set.Iio R)))
  exact False.elim (div_ne_zero (mul_ne_zero hc za) zb (tendsto_nhds_unique hm zero))
