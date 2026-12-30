import Mathlib

namespace ECInfl
open Finset
open scoped Classical
noncomputable section
variable {F J : Type} [Group F] [Fintype F] [Fintype J]

def ci (j : J → F) (w : J → ℂ) (g : F) :=
  (∑ a : F, ∑ i : J, @ite ℂ (g * a = a * j i) (Classical.propDecidable _) (w i) 0) /
    (Fintype.card J : ℂ)

theorem ci_cyclic (j : J → F) (w : J → ℂ) (g h : F) :
    ci j w (g*h) = ci j w (h*g) := by
  unfold ci
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro a
  apply sum_congr rfl
  intro i _
  have eq : g * h * a = a * j i ↔ h * g * (h * a) = h * a * j i := by
    simp only [mul_assoc, mul_right_inj]
  change (if g * h * a = a * j i then w i else 0) =
    (if h * g * (h * a) = h * a * j i then w i else 0)
  simp only [eq]

theorem ci_pair (j : J → F) (w : J → ℂ) (χ : F → ℂ)
    (cy : ∀ g h, χ (g * h) = χ (h * g)) :
    (∑ g, χ g⁻¹ * ci j w g) =
      (Fintype.card F : ℂ) * (∑ i, χ (j i)⁻¹ * w i) / Fintype.card J := by
  simp only [ci,← mul_div_assoc,← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  trans ∑ _a : F, ∑ i, χ (j i)⁻¹ * w i
  · apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_eq_single (a * j i * a⁻¹)]
    · rw [ite_eq_left (by group : a * j i * a⁻¹ * a = a * j i),mul_inv_rev, inv_inv,
        cy a, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    · intro g ne
      rw [ite_eq_right (show ¬ g * a = a * j i from fun h =>
        ne (by rw [← h]; group)),mul_zero]
  · rw [sum_const,card_univ,nsmul_eq_mul, Finset.mul_sum]

theorem ci_central {D : Type} [Group D] [Fintype D] (i : D →* F)
    (ξ : D →* ℂˣ) (s : D) (hs : ∀ g, i s * g = g * i s) (g : F) :
    ci i (fun d => (ξ d).val) (i s * g) = (ξ s).val * ci i (fun d => (ξ d).val) g := by
  unfold ci
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ ?_
  intro d
  have c : i s * g * a = a * i ((Equiv.mulLeft s) d) ↔ g * a = a * i d := by
    change i s * g * a = a * i (s*d) ↔ _
    rw [map_mul,← mul_assoc a,← hs a,mul_assoc,mul_assoc,mul_right_inj]
  split
  · rename_i h
    rw [ite_eq_left (c.mpr h)]; simp
  · rename_i h
    rw [ite_eq_right (mt c.mp h),mul_zero]

theorem ci_one {D : Type} [Group D] [Fintype D] (i : D →* F)
    (hi : Function.Injective i) (ξ : D →* ℂˣ) :
    ci i (fun d => (ξ d).val) 1 = (Fintype.card F : ℂ) / Fintype.card D := by
  unfold ci
  congr 1
  have t (a : F) : (∑ d : D, if 1 * a = a * i d then (ξ d).val else (0:ℂ)) = 1 := by
    rw [Fintype.sum_eq_single (1:D)]
    · simp
    · intro d hd
      exact ite_eq_right (fun he => hd (hi (by simpa using he.symm)))
  simp only [t, sum_const, card_univ, nsmul_eq_mul, mul_one]
end
end ECInfl

namespace ECInfl
open Matrix Finset
open scoped Classical
noncomputable section
variable {k E : Type} [Field k] [Field E] [Algebra k E]
abbrev V (k : Type) := Fin 2 → k
abbrev F (k : Type) [Field k] := GeneralLinearGroup (Fin 2) k
def scalar : kˣ →* Eˣ := Units.map (algebraMap k E).toMonoidHom
def col : V k := ![1,0]

section
variable (b : V k ≃ₗ[k] E) (t : Eˣ →* F k) (u : k → F k)
    (ht : ∀ a v, b ((t a).val.mulVec v) = a.val * b v)
    (hu : ∀ x, (u x).val = !![1,x;0,1])

include ht in
theorem scalar_val (c : kˣ) : (t (scalar c)).val = c.val • (1 : Matrix (Fin 2) (Fin 2) k) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply b.injective
  rw [ht, Matrix.smul_mulVec, one_mulVec, map_smul, Algebra.smul_def]
  rfl

include ht in
theorem commute_scalar (c : kˣ) (g : F k) : t (scalar c) * g = g * t (scalar c) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,scalar_val b t ht,smul_mul,Matrix.mul_smul,one_mul,mul_one]

include ht in
theorem t_inj : Function.Injective t := by
  intro a d e
  apply Units.ext
  have h := ht a (b.symm 1)
  rw [e,ht,b.apply_symm_apply,mul_one,mul_one] at h
  exact h.symm

include hu in
theorem u_mul (x y : k) : u (x+y) = u x * u y := by
  apply Units.ext
  rw [Units.val_mul,hu,hu,hu]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [add_comm]

include hu in
theorem u_zero : u 0 = 1 := by
  have h := u_mul u hu 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (show u 0 * u 0 = u 0 * 1 from h.symm.trans (mul_one _).symm))

include hu in
theorem u_inj : Function.Injective u := by
  intro x y eq
  have h := congrArg (fun g : F k => g.val 0 1) eq
  simpa [hu] using h

def upper (ht : ∀ a v, b ((t a).val.mulVec v) = a.val * b v)
    (hu : ∀ x, (u x).val = !![1,x;0,1]) : (kˣ × Multiplicative k) →* F k where
  toFun v := t (scalar v.1) * u v.2.toAdd
  map_one' := by simp [u_zero u hu]
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,map_mul,u_mul u hu]
    rw [mul_assoc,←mul_assoc (t (scalar y.1)),commute_scalar b t ht y.1,mul_assoc,mul_assoc]

include ht hu in
theorem upper_inj : Function.Injective (upper b t u ht hu) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ eq
  change t (scalar c) * u x.toAdd = t (scalar d) * u y.toAdd at eq
  have h := congrArg (fun g : F k => g.val 1 1) eq
  have he : c = d := by
    apply Units.ext
    simpa [scalar_val b t ht,Matrix.smul_mul,hu] using h
  subst d
  have z := u_inj u hu (mul_left_cancel eq)
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd z)

include ht hu in
theorem elliptic_disjoint {x : k} (hx : x ≠ 0) (g : F k) (d : Eˣ) : u x * g ≠ g * t d := by
  intro h
  have eq : t d * g⁻¹ = g⁻¹ * u x := by
    calc
      _ = g⁻¹ * (g * t d) * g⁻¹ := by group
      _ = _ := by rw [← h];group
  have fixed : (u x).val.mulVec col = col := by
    rw [hu];funext i;fin_cases i <;> simp [col,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  let v := g⁻¹.val.mulVec col
  have ev : (t d).val.mulVec v = v := by
    unfold v
    rw [mulVec_mulVec,← Units.val_mul,eq,Units.val_mul,← mulVec_mulVec,fixed]
  have v0 : v ≠ 0 := by
    intro z
    have h0 : (g.val.mulVec v) = col := by
      unfold v;rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
    rw [z,mulVec_zero] at h0
    simpa [col] using congrFun h0 0
  have h1 := ht d v
  rw [ev] at h1
  have de : d = 1 := Units.ext (mul_right_cancel₀ (show b v ≠ 0 by simpa using v0)
    (show d.val * b v = (1 : E) * b v by rw [← h1,one_mul]))
  rw [de,map_one,mul_one] at h
  have one : u x = 1 := mul_right_cancel (h.trans (one_mul _).symm)
  exact hx (u_inj u hu (one.trans (u_zero u hu).symm))
end
end
end ECInfl

namespace ECInfl
open Matrix Finset
open scoped Classical
noncomputable section
variable {k E : Type} [Field k] [Field E] [Algebra k E]
    (b : V k ≃ₗ[k] E) (t : Eˣ →* F k) (u : k → F k)
    (ht : ∀ a v, b ((t a).val.mulVec v) = a.val * b v)
    (hu : ∀ x, (u x).val = !![1,x;0,1])

include ht hu in
theorem shear_scalar (x : k) (g : F k) (c : kˣ) (y : k)
    (h : u x * g = g * (t (scalar c) * u y)) : c = 1 := by
  have eq := congrArg Units.val h
  simp only [Units.val_mul,scalar_val b t ht,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,hu] at eq
  have eq1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) eq
  have eq0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) eq
  simp [Matrix.mul_apply,Fin.sum_univ_two] at eq1 eq0
  by_cases hc : g.val 1 0 = 0
  · have a : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero
    rw [det_fin_two,hc,mul_zero,sub_zero] at a
    apply Units.ext
    apply mul_right_cancel₀ (left_ne_zero_of_mul a)
    simpa [hc] using eq0.symm
  exact Units.ext (mul_right_cancel₀ hc (by simpa using eq1.symm : c.val * g.val 1 0 = (1 : kˣ).val * g.val 1 0))

def witness (x y : kˣ) (p : kˣ × k) : F k :=
  GeneralLinearGroup.mkOfDetNeZero !![x.val*p.1.val,p.2;0,y.val*p.1.val]
    (by simp [det_fin_two])
include hu in
theorem witness_eq (x y : kˣ) (g : F k) :
    u x.val * g = g * u y.val ↔ g.val 1 0 = 0 ∧ x.val * g.val 1 1 = g.val 0 0 * y.val := by
  rw [← Units.val_inj,Units.val_mul,Units.val_mul,hu,hu]
  constructor
  · intro h
    have a := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) h
    have b := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) h
    simp [Matrix.mul_apply,Fin.sum_univ_two] at a b
    exact ⟨a,by linear_combination b⟩
  · rintro ⟨h,l⟩
    ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h,l,add_comm]

include hu in
theorem count_witness [Fintype k] [DecidableEq k] [Fintype (F k)] (x y : kˣ) (z : ℂ) :
    (∑ g : F k, if u x.val * g = g * u y.val then z else 0) =
      (Fintype.card (kˣ × k) : ℂ) * z := by
  classical
  rw [← sum_filter]
  trans ∑ _ : kˣ × k, z
  · symm
    apply Finset.sum_bij (fun p _ => witness x y p)
    · intro p _
      apply mem_filter.mpr
      refine ⟨mem_univ _, (witness_eq u hu _ _ _).mpr ?_⟩
      change (0 : k) = 0 ∧ x.val * (y.val * p.1.val) = x.val * p.1.val * y.val
      exact ⟨rfl,by ring⟩
    · intro p _ q _ h
      have h0 : x.val * p.1.val = x.val * q.1.val :=
        congrArg (fun a : F k => a.val 0 0) h
      exact Prod.ext (Units.ext (mul_left_cancel₀ x.ne_zero h0)) (congrArg (fun a : F k => a.val 0 1) h)
    · intro g hg
      obtain ⟨hc,he⟩ := (witness_eq u hu _ _ _).mp (mem_filter.mp hg).2
      have a : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero
      rw [det_fin_two,hc,mul_zero,sub_zero] at a
      let d := Units.mk0 (g.val 0 0 / x.val) (div_ne_zero (left_ne_zero_of_mul a) x.ne_zero)
      refine ⟨(d,g.val 0 1),mem_univ _,Units.ext ?_⟩
      change (!![x.val*d.val,g.val 0 1;0,y.val*d.val] : Matrix (Fin 2) (Fin 2) k) = g.val
      have u1 : x.val * d.val = g.val 0 0 := mul_div_cancel₀ _ x.ne_zero
      have u2 : y.val * d.val = g.val 1 1 := by
        apply mul_left_cancel₀ x.ne_zero;rw [he,←u1];ring
      ext i j;fin_cases i <;> fin_cases j <;> simp [hc,u1,u2]
    · intros; rfl
  · simp
end
end ECInfl

namespace ECInfl
open Matrix Finset
open scoped Classical
noncomputable section
variable {k E : Type} [Field k] [Field E] [Algebra k E]
  (b : V k ≃ₗ[k] E) (t : Eˣ →* F k) (u : k → F k) (θ : Eˣ →* ℂˣ) (ψ : k → ℂˣ)
  (ht : ∀ a v, b ((t a).val.mulVec v) = a.val * b v)
  (hu : ∀ x, (u x).val = !![1,x;0,1])
  (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)

include hψ in
theorem psi_zero : ψ 0 = 1 :=
  mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← hψ,zero_add,mul_one])

def weight (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) :
    (kˣ × Multiplicative k) →* ℂˣ where
  toFun p := θ (scalar p.1) * ψ p.2.toAdd
  map_one' := by simp [psi_zero ψ hψ]
  map_mul' a c := by simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,map_mul,hψ];ac_rfl

variable [Fintype k] [DecidableEq k] [Fintype E] [DecidableEq E] [Fintype (F k)]

omit [DecidableEq k] [Fintype (F k)] in
include hψ hne in
theorem psi_sum : ∑ x, (ψ x).val = 0 := by
  obtain ⟨a,ha⟩ := hne
  have e : ∑ x, (ψ x).val = (ψ a).val * ∑ x, (ψ x).val := by
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft a) (fun x => (ψ x).val)).symm.trans
      (sum_congr rfl (fun x _ => by simp [hψ]))
  exact (mul_eq_zero.mp (show ((ψ a).val-1) * (∑ x, (ψ x).val) = 0 by
    rw [sub_mul,one_mul,←e,sub_self])).resolve_left (sub_ne_zero.mpr (fun eq => ha (Units.ext eq)))

include ht hu hψ hne in
theorem ci_shear (x : k) (hx : x ≠ 0) :
    ci (upper b t u ht hu) (fun p => (weight θ ψ hψ p).val) (u x) -
        ci t (fun a => (θ a).val) (u x) = -1 := by
  classical
  let j := upper b t u ht hu
  let ξ := weight θ ψ hψ
  have zero : ci t (fun a => (θ a).val) (u x) = 0 := by
    unfold ci
    simp only [ite_eq_right (elliptic_disjoint b t u ht hu hx _ _),sum_const_zero,zero_div]
  rw [zero,sub_zero,ci,sum_comm]
  let C := (Fintype.card (kˣ × k) : ℂ)
  have part (p : kˣ × Multiplicative k) :
      (∑ g : F k, @ite ℂ (u x * g = g * j p) (Classical.propDecidable _) (ξ p).val 0) =
        if p.1 = 1 then C * ((ψ p.2.toAdd).val - if p.2.toAdd = 0 then 1 else 0) else 0 := by
    obtain ⟨c,y⟩ := p
    change _ = if c = 1 then _ else _
    by_cases he : c = 1
    · subst c
      have e1 : j (1,y) = u y.toAdd := by simp [j,upper]
      have e2 : ξ (1,y) = ψ y.toAdd := by simp [ξ,weight]
      simp only [e1,e2,ite_true]
      by_cases h : y.toAdd = 0
      · rw [ite_eq_left h,h,psi_zero ψ hψ]
        have neq : u x ≠ 1 := fun eq => hx (u_inj u hu (eq.trans (u_zero u hu).symm))
        simp [u_zero u hu,neq]
      · rw [ite_eq_right h,sub_zero]
        exact count_witness u hu (Units.mk0 x hx) (Units.mk0 _ h) (ψ y.toAdd).val
    · rw [ite_eq_right he]
      exact sum_eq_zero fun a _ => ite_eq_right (fun eq => he (shear_scalar b t u ht hu x a c y.toAdd eq))
  rw [Fintype.card_congr (Equiv.prodCongr (Equiv.refl kˣ) (Multiplicative.toAdd : Multiplicative k ≃ k))]
  change (∑ p, ∑ g : F k, @ite ℂ (u x * g = g * j p) (Classical.propDecidable _) (ξ p).val 0) / C = -1
  simp_rw [part]
  rw [Fintype.sum_prod_type]
  simp_rw [← (Multiplicative.ofAdd : k ≃ Multiplicative k).sum_comp]
  change (∑ c : kˣ, ∑ y : k, if c = 1 then C * ((ψ y).val - if y = 0 then 1 else 0) else 0) / C = -1
  have nC : C ≠ 0 := by unfold C; exact_mod_cast Fintype.card_ne_zero
  simp [← Finset.mul_sum,Finset.sum_ite_irrel,Finset.sum_sub_distrib,psi_sum ψ hψ hne,nC]

include b in
theorem card_ratio :
    (Fintype.card (F k) : ℂ) / Fintype.card (kˣ × Multiplicative k) -
    (Fintype.card (F k) : ℂ) / Fintype.card Eˣ = (Fintype.card k : ℂ) - 1 := by
  have hE : Fintype.card E = (Fintype.card k)^2 := by
    simpa [V] using (Fintype.card_congr b.toEquiv).symm
  have hF : Fintype.card (F k) =
      (Fintype.card k ^ 2 - 1) * (Fintype.card k ^ 2 - Fintype.card k) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have big : 1 < Fintype.card k := Fintype.one_lt_card
  have powbig := one_lt_pow₀ big (by decide : (2:ℕ) ≠ 0)
  have le : Fintype.card k ≤ Fintype.card k ^ 2 := by nlinarith
  have no : (Fintype.card k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast big.ne')
  have no2 : (Fintype.card k : ℂ)^2 - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast powbig.ne')
  have nz : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hF,Fintype.card_prod,Fintype.card_units,Fintype.card_units,hE,
    Fintype.card_congr (Multiplicative.toAdd : Multiplicative k ≃ k)]
  simp only [Nat.cast_mul,Nat.cast_sub powbig.le,Nat.cast_sub big.le,Nat.cast_sub le,
    Nat.cast_pow,Nat.cast_one]
  field_simp
  ring
end
end ECInfl

noncomputable section
open scoped MonoidAlgebra Classical
open Representation Finset

namespace CuspCharacters

variable {F : Type} [Group F] [Fintype F]

private theorem nonzero : (Nat.card F : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.card_pos (α := F)).ne'

private def pair (b : F → ℂ) : (F → ℂ) →ₗ[ℂ] ℂ where
  toFun a := (Nat.card F : ℂ)⁻¹ * ∑ g, a g * b g⁻¹
  map_add' a c := by simp [add_mul, sum_add_distrib, mul_add]
  map_smul' c a := by simp [mul_assoc, ← mul_sum, mul_left_comm]

private def Irr (F : Type) [Group F] : Set (F → ℂ) :=
  {a | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ F V), Representation.IsIrreducible ρ ∧ ρ.character = a}

private theorem ortho (a b : Irr F) : pair b.val a.val = if a = b then 1 else 0 := by
  let : Invertible (Nat.card F : ℂ) := invertibleOfNonzero nonzero
  obtain ⟨V, av, mv, fv, ρ, hρ, eρ⟩ := a.property
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ← eρ]
    simpa only [pair, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left (Nonempty.intro (Representation.Equiv.refl ρ))] using
      char_orthonormal ρ ρ
  obtain ⟨W, aw, mw, fw, σ, hσ, eσ⟩ := b.property
  have hne : ¬ Nonempty (Representation.Equiv σ ρ) := by
    rintro ⟨e⟩
    exact h (Subtype.ext (eρ.symm.trans ((char_iso e).symm.trans eσ)))
  rw [ite_eq_right h, ← eρ, ← eσ]
  simpa only [pair, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hne] using char_orthonormal ρ σ

private theorem irrFinite : Finite (Irr F) := by
  have hl : LinearIndependent ℂ (fun a : Irr F => a.val) := by
    apply linearIndependent_iff'.mpr
    intro s f h i hi
    have he := congrArg (pair i.val) h
    simpa [map_sum, ortho, hi] using he
  exact hl.finite

private theorem charSep (ψ : F → ℂ) (hψ : ∀ g h, ψ (h * g * h⁻¹) = ψ g)
    (hz : ∀ a : Irr F, pair a.val ψ = 0) : ψ = 0 := by
  let z : ℂ[F] := ∑ g : F, MonoidAlgebra.single g (ψ g⁻¹)
  have zvan (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ F V) [Representation.IsIrreducible ρ] : ρ.asAlgebraHom z = 0 := by
    have comm (g : F) : (ρ.asAlgebraHom z) * ρ g = ρ g * (ρ.asAlgebraHom z) := by
      simp only [z, map_sum, asAlgebraHom_single, sum_mul, mul_sum, smul_mul_assoc,
        mul_smul_comm, ← map_mul]
      refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ (fun x => ?_)
      have e : (MulAut.conj g⁻¹).toEquiv x = g⁻¹ * x * g := by
        change g⁻¹ * x * (g⁻¹)⁻¹ = _
        rw [inv_inv]
      have hh : ψ (g⁻¹ * x * g)⁻¹ = ψ x⁻¹ := by
        simpa [mul_assoc] using hψ x⁻¹ g⁻¹
      rw [e, hh]
      simp [mul_assoc]
    let A : IntertwiningMap ρ ρ := ⟨ρ.asAlgebraHom z, comm⟩
    obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ) |>.2 A
    have he : ρ.asAlgebraHom z = c • (1 : Module.End ℂ V) :=
      congrArg IntertwiningMap.toLinearMap hc.symm
    have ht : LinearMap.trace ℂ V (ρ.asAlgebraHom z) = 0 := by
      have h := hz ⟨ρ.character, V, inferInstance, inferInstance, inferInstance, ρ, inferInstance, rfl⟩
      change (Nat.card F : ℂ)⁻¹ * ∑ g, ψ g * ρ.character g⁻¹ = 0 at h
      rw [mul_eq_zero, or_iff_right (inv_ne_zero nonzero)] at h
      simp only [z, map_sum, asAlgebraHom_single, map_smul, smul_eq_mul]
      refine Eq.trans (Fintype.sum_equiv (Equiv.inv F) _ (fun g => ψ g * ρ.character g⁻¹) ?_) h
      intro g
      simp [character]
    by_cases hV : Nontrivial V
    · rw [he, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
      have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
      rw [he, (mul_eq_zero.mp ht).resolve_right hd, zero_smul]
    · have := not_nontrivial_iff_subsingleton.mp hV
      exact Subsingleton.elim _ _
  have ann (M : Type) [AddCommGroup M] [Module ℂ[F] M] [IsSimpleModule ℂ[F] M] :
      z ∈ Module.annihilator ℂ[F] M := by
    let : Module ℂ M := Module.restrictScalars ℂ ℂ[F] M
    let ρ : Representation ℂ F M := Representation.ofModule (k := ℂ) (G := F) M
    have hρ : Representation.IsIrreducible ρ :=
      (isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := F) M).mp inferInstance
    have : FiniteDimensional ℂ M := ρ.asModuleEquiv.finiteDimensional
    apply Module.mem_annihilator.mpr
    intro x
    have hh := DFunLike.congr_fun (zvan M ρ) x
    have hsm : ρ.asAlgebraHom z x = z • x :=
      Representation.ofModule_asAlgebraHom_apply_apply (k := ℂ) (G := F) M z x
    exact hsm.symm.trans hh
  have hz' : z ∈ Module.annihilator ℂ[F] ℂ[F] := by
    rw [← Submodule.annihilator_top, ← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup',
      Submodule.annihilator_iSup]
    refine Ideal.mem_iInf.mpr ?_
    rintro ⟨M, hM⟩
    change IsSimpleModule ℂ[F] M at hM
    exact ann M
  have hzero : z = 0 := by simpa using Module.mem_annihilator.mp hz' 1
  funext x
  have he := congrArg (fun a : ℂ[F] => a.coeff x⁻¹) hzero
  simpa [z, MonoidAlgebra.coeff_sum, Finsupp.single_apply] using he

private def ind {S : Type} [Group S] [Fintype S] (i : S →* F) (ξ : S →* ℂˣ) (g : F) :=
  (∑ a : F, ∑ s : S, @ite ℂ (g * a = a * i s) (Classical.propDecidable _)
    (ξ s).val 0) / (Fintype.card S : ℂ)

private theorem indClass {S : Type} [Group S] [Fintype S] (i : S →* F) (ξ : S →* ℂˣ)
    (g h : F) : ind i ξ (h * g * h⁻¹) = ind i ξ g := by
  unfold ind
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun a => ?_)
  simp [mul_assoc]

private theorem indInt {S : Type} [Group S] [Fintype S] (i : S →* F) (ξ : S →* ℂˣ)
    (a : Irr F) : ∃ n : ℕ, pair a.val (ind i ξ) = n := by
  let : Invertible (Nat.card S : ℂ) := invertibleOfNonzero nonzero
  obtain ⟨V, av, mv, fv, ρ, hρ, eρ⟩ := a.property
  let σ : Representation ℂ S ℂ := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    ((Units.coeHom ℂ).comp ξ)
  have hσ (s : S) : σ.character s = (ξ s).val := by
    change LinearMap.trace ℂ ℂ ((ξ s).val • (1 : Module.End ℂ ℂ)) = _
    simp
  refine ⟨Module.finrank ℂ (IntertwiningMap (ρ.comp i) σ), ?_⟩
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, ← eρ]
  have hsum (x : F) (s : S) :
      (∑ g : F, (@ite ℂ (g * x = x * i s) (Classical.propDecidable _) (ξ s).val 0) *
        ρ.character g⁻¹) = σ.character s * Representation.character (ρ.comp i) s⁻¹ := by
    rw [Finset.sum_eq_single (x * i s * x⁻¹), hσ]
    · rw [ite_eq_left (by group), mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, char_conj]
      change _ = _ * ρ.character (i s⁻¹)
      rw [map_inv]
    · intro y _ hy
      rw [ite_eq_right (fun h => hy (eq_mul_inv_iff_mul_eq.mpr h)), zero_mul]
    · simp
  change (Nat.card F : ℂ)⁻¹ * ∑ g, ind i ξ g * ρ.character g⁻¹ = _
  simp only [ind, div_mul_eq_mul_div, ← sum_div, Finset.sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (γ := F) (α := S)]
  simp only [hsum, sum_const, card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have nF := nonzero (F := F)
  have nS := nonzero (F := S)
  field_simp
  simp only [Finset.mul_sum, mul_assoc]

omit [Fintype F] in
private theorem realize {n : ℕ} (a : Irr F) (h1 : a.val 1 = (n : ℂ)) :
    ∃ ρ : Representation ℂ F (Fin n → ℂ), Representation.IsIrreducible ρ ∧
      ρ.character = a.val := by
  obtain ⟨V, av, mv, fv, ρ, hρ, eρ⟩ := a.property
  rw [← eρ, char_one] at h1
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofFinrankEq _ _ (by
    simpa using (Nat.cast_injective (R := ℂ) h1))
  let σ : Representation ℂ F (Fin n → ℂ) := (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  let φ : Representation.Equiv ρ σ := Representation.Equiv.mk e (by
    intro g
    apply LinearMap.ext
    intro v
    change e (ρ g v) = e (ρ g (e.symm (e v)))
    rw [e.symm_apply_apply])
  let E : ρ.asModule ≃ₗ[ℂ[F]] σ.asModule := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule ρ σ φ.toIntertwiningMap) e.bijective
  exact ⟨σ, (irreducible_iff_isSimpleModule_asModule σ).mpr (IsSimpleModule.congr E.symm),
    (char_iso φ).symm.trans eρ⟩

private theorem criterion {n : ℕ} (hn : 0 < n) (χ : F → ℂ)
    (hc : ∀ g h, χ (h*g*h⁻¹) = χ g)
    (hint : ∀ a : Irr F, ∃ m : ℤ, pair a.val χ = (m : ℂ))
    (h1 : χ 1 = (n:ℂ)) (hnorm : ∑ g, χ g⁻¹ * χ g = (Fintype.card F : ℂ)) :
    ∃ ρ : Representation ℂ F (Fin n → ℂ), Representation.IsIrreducible ρ ∧ ρ.character = χ := by
  have := irrFinite (F := F)
  let := Fintype.ofFinite (Irr F)
  choose t ht using hint
  have expansion : χ = ∑ a : Irr F, (t a : ℂ) • a.val := by
    apply sub_eq_zero.mp
    apply charSep
    · intro g h
      have hconj (a : Irr F) : a.val (h*g*h⁻¹) = a.val g := by
        obtain ⟨V, av, mv, fv, ρ, _, eρ⟩ := a.property
        rw [← eρ, char_conj]
      simp only [Pi.sub_apply, hc, Finset.sum_apply, Pi.smul_apply, hconj]
    · intro a
      simp [map_sub, ht, map_sum, ortho]
  have scale (a : Irr F) : pair χ a.val = (t a : ℂ) := by
    rw [← ht]
    change (Nat.card F : ℂ)⁻¹ * ∑ g, a.val g * χ g⁻¹ =
      (Nat.card F : ℂ)⁻¹ * ∑ g, χ g * a.val g⁻¹
    congr 1
    exact Fintype.sum_equiv (Equiv.inv F) _ _ (by simp [mul_comm])
  have ss : ∑ a, (t a)^2 = 1 := by
    have e : pair χ χ = 1 := by
      change (Nat.card F : ℂ)⁻¹ * ∑ g, χ g * χ g⁻¹ = 1
      simp_rw [mul_comm (χ _) (χ _)] at hnorm
      rw [hnorm, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ nonzero]
    have e' := congrArg (pair χ) expansion
    rw [e, map_sum] at e'
    simp only [map_smul, scale, smul_eq_mul, ← sq] at e'
    exact_mod_cast e'.symm
  obtain ⟨a, ha⟩ : ∃ a, t a ≠ 0 := by
    by_contra! h
    simp [h] at ss
  have ha1 : t a ^ 2 = 1 := by
    have le := single_le_sum (f := fun i => (t i)^2) (fun _ _ => sq_nonneg _) (mem_univ a)
    rw [ss] at le
    have pos := sq_pos_of_ne_zero ha
    omega
  have hz (b : Irr F) (hne : b ≠ a) : t b = 0 := by
    have hs := sum_erase_add univ (fun i => t i ^ 2) (mem_univ a)
    rw [ss, ha1] at hs
    have le := single_le_sum (f := fun i => (t i)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hne, mem_univ b⟩)
    nlinarith [sq_nonneg (t b)]
  rw [Fintype.sum_eq_single a (fun b hb => by rw [hz b hb]; simp)] at expansion
  have hpos : t a = 1 := by
    rcases sq_eq_one_iff.mp ha1 with h | h
    · exact h
    obtain ⟨V, av, mv, fv, ρ, _, eρ⟩ := a.property
    rw [expansion, h, Pi.smul_apply, ← eρ, char_one] at h1
    have e : -(Module.finrank ℂ V : ℂ) = n := by simpa using h1
    have e' : -(Module.finrank ℂ V : ℤ) = n := by exact_mod_cast e
    omega
  rw [hpos, Int.cast_one, one_smul] at expansion
  rw [expansion] at h1 ⊢
  exact realize a h1

end CuspCharacters

open CuspCharacters in
private theorem cuspIrr {F : Type} [Group F] [Fintype F] {n : ℕ} (hn : 0 < n)
    {S T : Type} [Group S] [Group T] [Fintype S] [Fintype T]
    (i : S →* F) (j : T →* F) (_hi : Function.Injective i) (_hj : Function.Injective j)
    (ξ : S →* ℂˣ) (η : T →* ℂˣ) (χ : F → ℂ)
    (eq : ∀ g, χ g =
      (∑ a : F, ∑ s : S, @ite ℂ (g * a = a * i s) (Classical.propDecidable _)
          (ξ s).val 0) / (Fintype.card S : ℂ) -
      (∑ a : F, ∑ t : T, @ite ℂ (g * a = a * j t) (Classical.propDecidable _)
          (η t).val 0) / (Fintype.card T : ℂ))
    (h1 : χ 1 = (n:ℂ)) (norm : ∑ g, χ g⁻¹ * χ g = (Fintype.card F : ℂ)) :
    ∃ ρ : Representation ℂ F (Fin n → ℂ), Representation.IsIrreducible ρ ∧ ρ.character = χ := by
  have e : χ = ind i ξ - ind j η := funext eq
  refine criterion hn χ ?_ ?_ h1 norm
  · intro g h
    rw [e, Pi.sub_apply, Pi.sub_apply, indClass, indClass]
  · intro a
    obtain ⟨s, hs⟩ := indInt i ξ a
    obtain ⟨t, ht⟩ := indInt j η a
    exact ⟨(s : ℤ) - t, by rw [e, map_sub, hs, ht]; push_cast; rfl⟩

end

private theorem cuspSemi (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] (hd : Module.finrank k E = 2) (a x : Eˣ)
    (ha : ∀ c : kˣ, Units.map (algebraMap k E).toMonoidHom c ≠ a)
    (A : E ≃ₗ[k] E) (hA : ∀ y : E, A (a.val * y) = x.val * A y) :
    ∃ s : Eˣ, (x = a ∧ ∀ y, A y = s.val * y) ∨
      (x = a ^ Fintype.card k ∧ ∀ y, A y = s.val * y ^ Fintype.card k) := by
  have hli : LinearIndependent k ![a.val, (1 : E)] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro u hu
    change u • (1 : E) = a.val at hu
    rw [Algebra.smul_def, mul_one] at hu
    have hne : u ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hu
      exact a.ne_zero hu.symm
    exact ha (Units.mk0 u hne) (Units.ext hu)
  have hs : Submodule.span k ({a.val, (1 : E)} : Set E) = ⊤ := by
    rw [← Matrix.range_cons_cons_empty _ _ ![]]
    exact hli.span_eq_top_of_card_eq_finrank (by simp [hd])
  have hne : A 1 ≠ 0 := by simp
  let s := Units.mk0 (A 1) hne
  let L : E →ₗ[k] E := (A 1)⁻¹ • A.toLinearMap
  have hL (v : E) : L v = (A 1)⁻¹ * A v := rfl
  have h1 : L 1 = 1 := by rw [hL, inv_mul_cancel₀ hne]
  have hax (y : E) : L (a.val * y) = x.val * L y := by
    rw [hL, hL, hA]; ring
  have he : L a.val = x.val := by simpa [h1] using hax 1
  have hmul : ∀ v w, L (v * w) = L v * L w := by
    intro v w
    obtain ⟨u, t, rfl⟩ := Submodule.mem_span_pair.mp
      (show v ∈ Submodule.span k ({a.val, (1 : E)} : Set E) by rw [hs]; trivial)
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul, map_smul,
      hax, map_add, map_smul, map_smul, he, h1, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  let σ := AlgHom.ofLinearMap L h1 hmul
  obtain ⟨⟨i, hi⟩, hσ⟩ := (FiniteField.bijective_frobeniusAlgHom_pow k E).surjective σ
  change FiniteField.frobeniusAlgHom k E ^ i = σ at hσ
  have hx : σ a.val = x.val := he
  have hv (v : E) : A v = s.val * σ v := by
    change A v = A 1 * L v
    rw [hL, mul_inv_cancel_left₀ hne]
  rw [← hσ] at hx hv
  refine ⟨s, ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [pow_zero] at hx hv
    exact Or.inl ⟨Units.ext hx.symm, hv⟩
  · rw [pow_one] at hx hv
    exact Or.inr ⟨Units.ext hx.symm, hv⟩

private theorem cuspTorSum {F D : Type} [Group F] [Fintype F] [Fintype D] [Nonempty D]
    (t : D → F) (a d : D) (τ : F) (ht : Function.Injective t)
    (hτ : ∀ v w, t v ≠ t w * τ)
    (hc : ∀ g x, g * t a = t x * g ↔
      ∃ s, (x = a ∧ g = t s) ∨ (x = d ∧ g = t s * τ)) (w : D → ℂ) :
    (∑ g : F, ∑ x : D, @ite ℂ (t a * g = g * t x) (Classical.propDecidable _) (w x) 0) /
      (Fintype.card D : ℂ) = w a + w d := by
  classical
  let i : D ⊕ D → F × D := Sum.elim (fun s => ((t s)⁻¹, a)) (fun s => ((t s * τ)⁻¹, d))
  have hinj : Function.Injective i := by
    rintro (s|s) (r|r) he
    · exact congrArg Sum.inl (ht (inv_injective (congrArg Prod.fst he)))
    · exact (hτ s r (inv_injective (congrArg Prod.fst he))).elim
    · exact (hτ r s (inv_injective (congrArg Prod.fst he.symm))).elim
    · exact congrArg Sum.inr (ht (mul_right_cancel (inv_injective (congrArg Prod.fst he))))
  have hr (g : F) (x : D) : t a * g = g * t x ↔ ∃ p, i p = (g,x) := by
    rw [show t a * g = g * t x ↔ g⁻¹ * t a = t x * g⁻¹ by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq], hc]
    constructor
    · rintro ⟨s, (⟨rfl, hs⟩|⟨rfl, hs⟩)⟩
      · exact ⟨Sum.inl s, Prod.ext (show (t s)⁻¹ = g by rw [← hs, inv_inv]) rfl⟩
      · exact ⟨Sum.inr s, Prod.ext (show (t s * τ)⁻¹ = g by rw [← hs, inv_inv]) rfl⟩
    · rintro ⟨s|s, he⟩
      · change ((t s)⁻¹, a) = (g,x) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨s, Or.inl ⟨rfl, inv_inv _⟩⟩
      · change ((t s * τ)⁻¹, d) = (g,x) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨s, Or.inr ⟨rfl, inv_inv _⟩⟩
  have he : (∑ p : D ⊕ D, w (i p).2) =
      ∑ p ∈ (Finset.univ : Finset (F × D)).filter (fun p => t a * p.1 = p.1 * t p.2), w p.2 := by
    refine Finset.sum_bij (fun p _ => i p) ?_ (fun _ _ _ _ e => hinj e) ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr _ _).mpr ⟨p, rfl⟩⟩
    · rintro ⟨g, x⟩ hp
      obtain ⟨p, e⟩ := (hr g x).mp (Finset.mem_filter.mp hp).2
      exact ⟨p, Finset.mem_univ _, e⟩
  rw [Finset.sum_filter, Fintype.sum_prod_type] at he
  have hcD : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_iff hcD]
  refine he.symm.trans ?_
  rw [Fintype.sum_sum_type]
  simp only [i, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem cuspTorus : ∀ (k E : Type) [Field k] [Fintype k] [DecidableEq k] [Field E] [Fintype E] [DecidableEq E] [Algebra k E]
    (b : (Fin 2 → k) ≃ₗ[k] E),
    let q := Fintype.card k
    let F := Matrix.GeneralLinearGroup (Fin 2) k
    ∀ [Fintype F] (t : Eˣ →* F) (u : k → F) (θ : Eˣ →* ℂˣ) (ψ : k → ℂˣ),
      (∀ a v, b ((t a).val.mulVec v) = a.val * b v) →
      (∀ x, (u x).val = !![1,x;0,1]) →
      (∃ a, θ (a ^ q) ≠ θ a) → (∀ x y, ψ (x + y) = ψ x * ψ y) → (∃ x, ψ x ≠ 1) →
      let z := Units.map (algebraMap k E).toMonoidHom
      let ind := fun (J : Type) [Fintype J] (j : J → F) (w : J → ℂ) (g : F) =>
        (∑ a : F, ∑ i : J, @ite ℂ (g * a = a * j i) (Classical.propDecidable _)
          (w i) 0) / (Fintype.card J : ℂ)
      let χ := fun g => ind (kˣ × k) (fun p => t (z p.1) * u p.2)
          (fun p => (θ (z p.1)).val * (ψ p.2).val) g -
        ind Eˣ t (fun a => (θ a).val) g
      ∀ a : Eˣ, (∀ c, z c ≠ a) → χ (t a) = -((θ a).val + (θ (a ^ q)).val) := by
  classical
  intro k E _ _ _ _ _ _ _ b q F _ t u θ ψ ht hu hθ _ _ z ind χ a ha
  let e : F ≃* (E ≃ₗ[k] E) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.congrLinearEquiv b)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k E)
  have he (g : F) (y : E) : e g y = b (g.val.mulVec (b.symm y)) := rfl
  have hte (v : Eˣ) (y : E) : e (t v) y = v.val * y := by
    rw [he, ht, b.apply_symm_apply]
  have hti : Function.Injective t := by
    intro v w hv
    apply Units.ext
    simpa only [hte, mul_one] using congrArg (fun g => e g 1) hv
  have hd : Module.finrank k E = 2 := by rw [← b.finrank_eq]; simp
  let τ : F := e.symm (FiniteField.frobeniusAlgEquivOfAlgebraic k E).toLinearEquiv
  have hτ (y : E) : e τ y = y ^ q := by
    dsimp only [τ]
    rw [e.apply_symm_apply]
    rfl
  have hdis (v w : Eˣ) : t v ≠ t w * τ := by
    intro heq
    have h1 := congrArg (fun g => e g 1) heq
    simp only [map_mul, mul_apply_eq_comp, hte, hτ, one_pow, mul_one] at h1
    have eq : v = w := Units.ext h1
    subst v
    have ho : τ = 1 := mul_left_cancel (heq.symm.trans (mul_one _).symm)
    obtain ⟨r, hr⟩ := hθ
    apply hr
    apply congrArg θ
    apply Units.ext
    change r.val ^ q = r.val
    rw [← hτ, ho, map_one]
    rfl
  have hc (g : F) (x : Eˣ) : g * t a = t x * g ↔
      ∃ s, (x = a ∧ g = t s) ∨ (x = a ^ q ∧ g = t s * τ) := by
    constructor
    · intro h
      have hlin (y : E) : e g (a.val * y) = x.val * e g y := by
        simpa only [map_mul, mul_apply_eq_comp, hte] using congrArg (fun w => e w y) h
      obtain ⟨s, hh⟩ := cuspSemi k E hd a x ha (e g) hlin
      refine ⟨s, ?_⟩
      rcases hh with ⟨hx, hs⟩ | ⟨hx, hs⟩
      · exact Or.inl ⟨hx, e.injective (LinearEquiv.ext fun y => (hs y).trans (hte s y).symm)⟩
      · refine Or.inr ⟨hx, e.injective (LinearEquiv.ext fun y => ?_)⟩
        rw [hs, map_mul, mul_apply_eq_comp, hte, hτ]
    · rintro ⟨s, (⟨rfl, rfl⟩|⟨rfl, rfl⟩)⟩
      · rw [← map_mul, ← map_mul, mul_comm]
      · apply e.injective
        apply LinearEquiv.ext
        intro y
        simp only [map_mul, mul_apply_eq_comp, hte, hτ, mul_pow, Units.val_pow_eq_pow_val]
        ring
  have hno (g : F) (p : kˣ × k) : t a * g ≠ g * (t (z p.1) * u p.2) := by
    intro hh
    let y := b ![1, 0]
    have hy0 : (![1, 0] : Fin 2 → k) ≠ 0 := by
      intro h
      simpa using congrFun h 0
    have hy : y ≠ 0 := by simpa only [map_zero] using b.injective.ne hy0
    have heg : e g y ≠ 0 := by simpa only [map_zero] using (e g).injective.ne hy
    have hfix : e (u p.2) y = y := by
      rw [he]
      dsimp only [y]
      rw [b.symm_apply_apply, hu]
      apply congrArg b
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsc : (z p.1).val * y = p.1.val • y := (Algebra.smul_def _ _).symm
    have heq := congrArg (fun w => e w y) hh
    simp only [map_mul, mul_apply_eq_comp, hte, hfix, hsc] at heq
    rw [map_smul, Algebra.smul_def] at heq
    apply ha p.1
    apply Units.ext
    exact mul_right_cancel₀ heg heq.symm
  have hzero : ind (kˣ × k) (fun p => t (z p.1) * u p.2)
      (fun p => (θ (z p.1)).val * (ψ p.2).val) (t a) = 0 := by
    simp [ind, hno]
  dsimp only [χ]
  rw [hzero, zero_sub]
  exact congrArg Neg.neg (cuspTorSum t a (a ^ q) τ hti hdis hc (fun x => (θ x).val))

private lemma cuspTN (k E : Type) [Field k] [Fintype k] [DecidableEq k]
    [Field E] [Fintype E] [DecidableEq E] [Algebra k E]
    (b : (Fin 2 → k) ≃ₗ[k] E) {F : Type} [Group F] (t : Eˣ →* F)
    (θ : Eˣ →* ℂˣ) (χ : F → ℂ) :
    let q := Fintype.card k
    let z := Units.map (algebraMap k E).toMonoidHom
    (∃ a, θ (a ^ q) ≠ θ a) →
    (∀ c, χ (t (z c)) = (θ (z c)).val * ((q : ℂ) - 1)) →
    (∀ a : Eˣ, (∀ c, z c ≠ a) → χ (t a) = -((θ a).val + (θ (a ^ q)).val)) →
    ∑ a, χ (t a)⁻¹ * (θ a).val = 0 := by
  classical
  intro q z hreg hsc hns
  let ratio : Eˣ →* ℂ := (Units.coeHom ℂ).comp ((θ.comp (powMonoidHom q))⁻¹ * θ)
  have hr (a : Eˣ) : ratio a = ((θ (a ^ q))⁻¹).val * (θ a).val := rfl
  have hsum : ∑ a, ratio a = 0 := by
    apply sum_hom_units_eq_zero
    intro h
    obtain ⟨a, ha⟩ := hreg
    have heq : (θ (a ^ q))⁻¹ * θ a = 1 := Units.ext (congrArg (fun f : Eˣ →* ℂ => f a) h)
    exact ha (inv_mul_eq_one.mp heq)
  let Z := Finset.univ.image z
  have hz : Function.Injective z := by
    intro c d h
    exact Units.ext ((algebraMap k E).injective (congrArg Units.val h))
  have hcard : Z.card = q - 1 := by
    rw [show Z = Finset.univ.image z from rfl, Finset.card_image_of_injective _ hz,
      Finset.card_univ, Fintype.card_units]
  have hval (a : Eˣ) :
      χ (t a)⁻¹ * (θ a).val = (if a ∈ Z then (q : ℂ) + 1 else 0) - 1 - ratio a := by
    rw [hr, ← map_inv]
    by_cases ha : a ∈ Z
    · rw [ite_eq_left ha]
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      have hc : c ^ q = c := Units.ext (FiniteField.pow_card c.val)
      rw [← map_inv, hsc, map_inv, map_inv, ← map_pow, hc, Units.inv_mul]
      rw [mul_right_comm, Units.inv_mul, one_mul]
      ring
    · have hn (c : kˣ) : z c ≠ a⁻¹ := by
        intro he
        exact ha (Finset.mem_image.mpr ⟨c⁻¹, Finset.mem_univ _, by rw [map_inv, he, inv_inv]⟩)
      rw [ite_eq_right ha, hns _ hn, inv_pow, map_inv, map_inv, neg_mul, add_mul, Units.inv_mul]
      ring
  have hE : Fintype.card E = q ^ 2 := by
    rw [← Fintype.card_congr b.toEquiv]
    simp [q]
  simp_rw [hval]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, hcard, Fintype.card_units, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_sub Fintype.card_pos, hE]
  push_cast
  ring

open Finset in
private theorem cuspSN {k F E : Type} [Field k] [Fintype k] [DecidableEq k] [Group F] [Field E]
    (j : (kˣ × Multiplicative k) →* F) (θ : Eˣ →* ℂˣ) (z : kˣ →* Eˣ)
    (ψ : k → ℂˣ) (χ : F → ℂ) (hp : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)
    (hu : ∀ (c : kˣ) (x : Multiplicative k),
      χ (j (c,x)) = (θ (z c)).val * (if x.toAdd = 0 then (Fintype.card k:ℂ)-1 else -1)) :
    (∑ a : kˣ × Multiplicative k, χ (j a)⁻¹ * ((θ (z a.1)).val * (ψ a.2.toAdd).val)) =
      (Fintype.card (kˣ × Multiplicative k) : ℂ) := by
  have h0 : ψ 0 = 1 := by
    apply mul_left_cancel (a := ψ 0)
    rw [← hp, add_zero, mul_one]
  have hs : ∑ x : k, (ψ x).val = 0 := by
    obtain ⟨t, ht⟩ := hne
    have h : (ψ t).val * (∑ x : k, (ψ x).val) = ∑ x : k, (ψ x).val := by
      rw [mul_sum]
      simp_rw [← Units.val_mul, ← hp]
      exact Equiv.sum_comp (Equiv.addLeft t) (fun x => (ψ x).val)
    exact (mul_eq_zero.mp (show ((ψ t).val - 1) * (∑ x : k, (ψ x).val) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left
        (sub_ne_zero.mpr (fun e => ht (Units.ext e)))
  have term (c : kˣ) (x : Multiplicative k) :
      χ (j (c,x))⁻¹ * ((θ (z c)).val * (ψ x.toAdd).val) =
        (if x.toAdd = 0 then (Fintype.card k : ℂ) else 0) - (ψ x.toAdd).val := by
    rw [← map_inv, Prod.inv_mk, hu, map_inv, map_inv, Units.val_inv_eq_inv_val]
    rw [show (x⁻¹).toAdd = -x.toAdd from rfl]
    have hz : (θ (z c)).val ≠ 0 := Units.ne_zero _
    by_cases hx : x.toAdd = 0 <;> simp [hx, h0]
    field_simp
  rw [Fintype.sum_prod_type]
  simp only [term]
  have hi : (∑ x : Multiplicative k,
      ((if x.toAdd = 0 then (Fintype.card k : ℂ) else 0) - (ψ x.toAdd).val)) =
      (Fintype.card k : ℂ) := by
    rw [← Multiplicative.ofAdd.sum_comp]
    simp [sum_sub_distrib, hs]
  rw [hi, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative k ≃ k)]

open Filter MeasureTheory

private theorem cuspShrink {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ K : Subgroup G) [DiscreteTopology Γ] (H : ℕ → Subgroup K)
    (hc : IsClosed (Γ : Set G)) (hk : IsCompact (K : Set G)) (hanti : Antitone H)
    (htr : ∀ h : K, h.val ∈ Γ → (∀ n, h ∈ H n) → h = 1) :
    ∃ n₀, ∀ n ≥ n₀, ∀ γ : Γ, γ.val ∈ (H n).map K.subtype → γ = 1 := by
  have fin : {γ : Γ | γ.val ∈ K}.Finite :=
    (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hk).finite_of_discrete
  have ev : ∀ᶠ n : ℕ in atTop, ∀ γ ∈ {γ : Γ | γ.val ∈ K},
      γ.val ∈ (H n).map K.subtype → γ = 1 := by
    apply (eventually_all_finite fin).mpr
    intro γ hγ
    let x : K := ⟨γ.val, hγ⟩
    by_cases h : ∀ n, x ∈ H n
    · have e := htr x γ.property h
      exact Eventually.of_forall fun _ _ => Subtype.ext (congrArg (fun t : K => t.val) e)
    push Not at h
    obtain ⟨m, hm⟩ := h
    filter_upwards [eventually_ge_atTop m] with n hn ht
    obtain ⟨z, hz, he⟩ := Subgroup.mem_map.mp ht
    have eq : z = x := Subtype.ext he
    exact (hm (eq ▸ hanti hn hz)).elim
  obtain ⟨m, hm⟩ := eventually_atTop.1 ev
  exact ⟨m, fun n hn γ h => hm n hn γ (Subgroup.map_subtype_le (H n) h) h⟩

private theorem cuspLocal {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (ho : IsOpen (K : Set G)) (S : Set K) (hs : IsOpen S) (hone : 1 ∈ S)
    (f : G → ℂ) (hf : ∀ g : G, ∀ h ∈ S, f (g * h.val) = f g) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  refine ⟨(fun t : G => g * t) '' (Subtype.val '' S),
    (Homeomorph.mulLeft g).isOpenMap _ (ho.isOpenMap_subtype_val _ hs), ?_, ?_⟩
  · exact ⟨1, ⟨1, hone, rfl⟩, mul_one _⟩
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact hf g h hh

private theorem cuspAverage {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] {k : Type} [Fintype k] [Nonempty k]
    (φ : G → ℂ) (hl : IsLocallyConstant φ) (hc : HasCompactSupport φ)
    (U : Subgroup G) [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [Measure.IsHaarMeasure μ] (hu : IsClosed (U : Set G))
    (y g : G) (s : k → U)
    (hz : ∀ v : U, (∑ x : k, φ (y * (s x * v).val * g)) = 0) :
    Integrable (fun v : U => φ (y * v.val * g)) μ ∧
      integral μ (fun v : U => φ (y * v.val * g)) = 0 := by
  let f (v : U) := φ (y * v.val * g)
  have emb : Topology.IsClosedEmbedding (fun v : U => y * v.val * g) :=
    (Homeomorph.mulRight g).isClosedEmbedding.comp
      ((Homeomorph.mulLeft y).isClosedEmbedding.comp hu.isClosedEmbedding_subtypeVal)
  have int : Integrable f μ :=
    (hl.continuous.comp emb.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding emb)
  refine ⟨int, ?_⟩
  have ints (x : k) : Integrable (fun v => f (s x * v)) μ := by
    exact (int.mono_measure (map_mul_left_eq_self μ (s x)).le).comp_measurable
      (measurable_const_mul (s x))
  have eq : (∑ x : k, ∫ v, f (s x * v) ∂μ) = 0 := by
    rw [← integral_finsetSum Finset.univ (f := fun x v => f (s x * v)) (fun x _ => ints x)]
    change (∫ v : U, ∑ x : k, φ (y * (s x * v).val * g) ∂μ) = 0
    simp only [hz, integral_zero]
  simp only [integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem cuspTop {q : ℕ} (hq : 1 < q) {F k : Type} [Group F] [Finite F]
    [Fintype k] [Nonempty k] (u : k → F) (χ : F → ℂ) (h1 : χ 1 = (q:ℂ) - 1)
    (hvan : ∀ a d : F, (∑ x : k, χ (a * u x * d)) = 0) :
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
        (Γ K : Subgroup G) [DiscreteTopology Γ] (red : K →* F) (H : ℕ → Subgroup K),
        IsClosed (Γ : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
        IsOpen (red.ker : Set K) → Antitone H →
        (∀ n, IsOpen (H n : Set K) ∧ ∀ a, ∃ h ∈ H n, red h = a) →
        (∀ h : K, h.val ∈ Γ → (∀ n, h ∈ H n) → h = 1) →
        ∃ n₀, ∀ n ≥ n₀,
          let L := (H n).map K.subtype
          let φ : G → ℂ := fun g => @dite ℂ (g ∈ L) (Classical.propDecidable _)
            (fun h => χ (red ⟨g, Subgroup.map_subtype_le (H n) h⟩)) (fun _ => 0)
          let P := fun g : G => ∑' γ : Γ, φ (γ.val * g)
          (∀ a b : Γ, ∀ s t : L, a.val * s.val = b.val * t.val → a = b ∧ s = t) ∧
          IsLocallyConstant φ ∧ HasCompactSupport φ ∧ IsLocallyConstant P ∧
          P 1 = (q : ℂ) - 1 ∧ P 1 ≠ 0 ∧
          (∀ γ ∈ Γ, ∀ g, ∀ h ∈ H n, red h = 1 → P (γ * g * h.val) = P g) ∧
          ∀ (U : Subgroup G) [MeasurableSpace U] [BorelSpace U]
            (μ : MeasureTheory.Measure U) [MeasureTheory.Measure.IsHaarMeasure μ],
            IsClosed (U : Set G) →
            ∀ y : G, (∃ a : F, ∀ x : k, ∃ h ∈ H n, red h = a * u x * a⁻¹ ∧
              y⁻¹ * h.val * y ∈ U) →
              ∀ g : G, MeasureTheory.Integrable (fun v : U => φ (y * v.val * g)) μ ∧
                MeasureTheory.integral μ (fun v : U => φ (y * v.val * g)) = 0 := by
  classical
  intro G _ _ _ _ _ _ Γ K _ red H hΓ hK ho hker hanti hH htr
  obtain ⟨m, hm⟩ := cuspShrink Γ K H hΓ hK hanti htr
  refine ⟨m, ?_⟩
  intro n hn L φ P
  have sep (γ : Γ) (h : γ.val ∈ L) : γ = 1 := hm n hn γ h
  have mem {x : K} (h : x ∈ H n) : x.val ∈ L := ⟨x, h, rfl⟩
  have val (x : K) (hx : x ∈ H n) : φ x.val = χ (red x) := by
    unfold φ
    rw [dite_eq_left (mem hx)]
  have zero {x : G} (h : x ∉ L) : φ x = 0 := by
    unfold φ
    rw [dite_eq_right h]
  have right (g : G) (x : K) (hx : x ∈ H n) (hr : red x = 1) :
      φ (g * x.val) = φ g := by
    by_cases hg : g ∈ L
    · obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hg
      change φ (b * x).val = φ b.val
      rw [val _ ((H n).mul_mem hb hx), val _ hb, map_mul, hr, mul_one]
    · rw [zero (mt (L.mul_mem_cancel_right (mem hx)).mp hg), zero hg]
  have pright (g : G) (x : K) (hx : x ∈ H n) (hr : red x = 1) :
      P (g * x.val) = P g := by
    unfold P
    apply tsum_congr
    intro γ
    rw [← mul_assoc, right _ _ hx hr]
  have lc : IsLocallyConstant φ := by
    exact cuspLocal K ho ((H n : Set K) ∩ (red.ker : Set K)) ((hH n).1.inter hker)
      ⟨(H n).one_mem, red.ker.one_mem⟩ φ (fun g x hx => right g x hx.1 hx.2)
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro g hg
    exact Subgroup.map_subtype_le (H n) (by_contra fun h => hg (zero h))
  have lp : IsLocallyConstant P := by
    exact cuspLocal K ho ((H n : Set K) ∩ (red.ker : Set K)) ((hH n).1.inter hker)
      ⟨(H n).one_mem, red.ker.one_mem⟩ P (fun g x hx => pright g x hx.1 hx.2)
  have p1 : P 1 = (q : ℂ) - 1 := by
    unfold P
    rw [tsum_eq_single (1 : Γ)]
    · change φ (1 * 1) = _
      rw [one_mul]
      simpa only [Subgroup.coe_one, map_one, h1] using val 1 (H n).one_mem
    · intro γ hγ
      rw [mul_one]
      exact zero (mt (sep γ) hγ)
  refine ⟨?_, lc, hc, lp, p1, ?_, ?_, ?_⟩
  · intro a b s t he
    have h : (b⁻¹ * a : Γ).val ∈ L := by
      have eq : b.val⁻¹ * a.val = t.val * s.val⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
      change b.val⁻¹ * a.val ∈ L
      rw [eq]
      exact L.mul_mem t.property (L.inv_mem s.property)
    have eq : a = b := (inv_mul_eq_one.mp (sep _ h)).symm
    subst b
    exact ⟨rfl, Subtype.ext (mul_left_cancel he)⟩
  · rw [p1]
    exact sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  · intro γ hγ g x hx hr
    rw [pright _ _ hx hr]
    unfold P
    simp only [← mul_assoc]
    exact (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq (fun z : Γ => φ (z.val * g))
  · intro U _ _ μ _ hu y hy g
    obtain ⟨a, ha⟩ := hy
    choose t ht htred htu using ha
    let s : k → U := fun x => ⟨y⁻¹ * (t x).val * y, htu x⟩
    apply cuspAverage φ lc hc U μ hu y g s
    intro v
    have act (x : k) : y * (s x * v).val * g = (t x).val * (y * v.val * g) := by
      change y * (y⁻¹ * (t x).val * y * v.val) * g = _
      simp only [mul_assoc, mul_inv_cancel_left]
    simp_rw [act]
    generalize y * v.val * g = z
    by_cases h : z ∈ L
    · obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp h
      have ev (x : k) : φ ((t x).val * K.subtype d) = χ (a * u x * (a⁻¹ * red d)) := by
        change φ (t x * d).val = _
        rw [val _ ((H n).mul_mem (ht x) hd), map_mul, htred, mul_assoc (a * u x)]
      simp_rw [ev]
      exact hvan a _
    · exact Finset.sum_eq_zero fun x _ =>
        zero (mt (L.mul_mem_cancel_left (mem (ht x))).mp h)

open Finset in
private theorem cuspVan {F k : Type} [Group F] [Field k] [Fintype k] (u : k → F)
    (um : ∀ x y, u (x+y) = u x * u y) (n : ℕ)
    (ρ : Representation ℂ F (Fin n → ℂ)) (χ : F → ℂ) (hc : ρ.character = χ)
    (one : χ 1 = (Fintype.card k : ℂ) - 1) (off : ∀ x ≠ 0, χ (u x) = -1) :
    ∀ a d : F, (∑ x : k, χ (a * u x * d)) = 0 := by
  classical
  have hu : u 0 = 1 := by
    apply mul_left_cancel (a := u 0)
    rw [← um, add_zero, mul_one]
  let q := (Fintype.card k : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ x : k, χ (u x)) = 0 := by
    have ev (x : k) : χ (u x) = (if x = 0 then q else 0) - 1 := by
      by_cases hx : x = 0
      · simp [hx, hu, one, q]
      · simp [hx, off x hx]
    simp_rw [ev]
    simp [sum_sub_distrib, q]
  let M := ∑ x : k, ρ (u x)
  have htr : LinearMap.trace ℂ (Fin n → ℂ) M = 0 := by
    unfold M
    rw [map_sum]
    rw [← hc] at hsum
    exact hsum
  have fix (x : k) : ρ (u x) * M = M := by
    unfold M
    simp only [mul_sum, ← map_mul, ← um]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun t => ρ (u t))
  have sq : M * M = q • M := by
    change (∑ x : k, ρ (u x)) * M = _
    simp only [sum_mul, fix, sum_const, card_univ, q, Nat.cast_smul_eq_nsmul]
  have proj : IsIdempotentElem (q⁻¹ • M) := by
    unfold IsIdempotentElem
    rw [smul_mul_assoc, mul_smul_comm, sq, inv_smul_smul₀ hq]
  have hz : q⁻¹ • M = 0 := by
    apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff proj).mp
    rw [map_smul, htr, smul_zero]
  have hM : M = 0 := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hq)
  intro a d
  rw [← hc]
  simp only [Representation.character, map_mul, ← map_sum, ← sum_mul, ← mul_sum]
  change LinearMap.trace ℂ (Fin n → ℂ) (ρ a * M * ρ d) = 0
  rw [hM, mul_zero, zero_mul, map_zero]

set_option maxHeartbeats 1500000 in

theorem Conjectures.Liuxiv.EllipticCuspidalInflation : (∀ (k E : Type) [Field k] [Fintype k] [DecidableEq k] [Field E] [Fintype E] [DecidableEq E] [Algebra k E]
    (b : (Fin 2 → k) ≃ₗ[k] E),
    let q := Fintype.card k
    let F := Matrix.GeneralLinearGroup (Fin 2) k
    ∀ [Fintype F] (t : Eˣ →* F) (u : k → F) (θ : Eˣ →* ℂˣ) (ψ : k → ℂˣ),
      (∀ a v, b ((t a).val.mulVec v) = a.val * b v) →
      (∀ x, (u x).val = !![1,x;0,1]) →
      (∃ a, θ (a ^ q) ≠ θ a) → (∀ x y, ψ (x + y) = ψ x * ψ y) → (∃ x, ψ x ≠ 1) →
      let z := Units.map (algebraMap k E).toMonoidHom
      let ind := fun (J : Type) [Fintype J] (j : J → F) (w : J → ℂ) (g : F) =>
        (∑ a : F, ∑ i : J, @ite ℂ (g * a = a * j i) (Classical.propDecidable _)
          (w i) 0) / (Fintype.card J : ℂ)
      let χ := fun g => ind (kˣ × k) (fun p => t (z p.1) * u p.2)
          (fun p => (θ (z p.1)).val * (ψ p.2).val) g -
        ind Eˣ t (fun a => (θ a).val) g
      (∃ ρ : Representation ℂ F (Fin (q - 1) → ℂ),
        Representation.IsIrreducible ρ ∧ ρ.character = χ) ∧
      (∀ a d : F, (∑ x : k, χ (a * u x * d)) = 0) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
        (Γ K : Subgroup G) [DiscreteTopology Γ] (red : K →* F) (H : ℕ → Subgroup K),
        IsClosed (Γ : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
        IsOpen (red.ker : Set K) → Antitone H →
        (∀ n, IsOpen (H n : Set K) ∧ ∀ a, ∃ h ∈ H n, red h = a) →
        (∀ h : K, h.val ∈ Γ → (∀ n, h ∈ H n) → h = 1) →
        ∃ n₀, ∀ n ≥ n₀,
          let L := (H n).map K.subtype
          let φ : G → ℂ := fun g => @dite ℂ (g ∈ L) (Classical.propDecidable _)
            (fun h => χ (red ⟨g, Subgroup.map_subtype_le (H n) h⟩)) (fun _ => 0)
          let P := fun g : G => ∑' γ : Γ, φ (γ.val * g)
          (∀ a b : Γ, ∀ s t : L, a.val * s.val = b.val * t.val → a = b ∧ s = t) ∧
          IsLocallyConstant φ ∧ HasCompactSupport φ ∧ IsLocallyConstant P ∧
          P 1 = (q : ℂ) - 1 ∧ P 1 ≠ 0 ∧
          (∀ γ ∈ Γ, ∀ g, ∀ h ∈ H n, red h = 1 → P (γ * g * h.val) = P g) ∧
          ∀ (U : Subgroup G) [MeasurableSpace U] [BorelSpace U]
            (μ : MeasureTheory.Measure U) [MeasureTheory.Measure.IsHaarMeasure μ],
            IsClosed (U : Set G) →
            ∀ y : G, (∃ a : F, ∀ x : k, ∃ h ∈ H n, red h = a * u x * a⁻¹ ∧
              y⁻¹ * h.val * y ∈ U) →
              ∀ g : G, MeasureTheory.Integrable (fun v : U => φ (y * v.val * g)) μ ∧
                MeasureTheory.integral μ (fun v : U => φ (y * v.val * g)) = 0) := by
  intro k E _ _ _ _ _ _ _ b q G _ t u θ ψ ht hu hr hp hne z ind χ
  classical
  let j := ECInfl.upper b t u ht hu
  let ξ := ECInfl.weight θ ψ hp
  have hj : Function.Injective j := ECInfl.upper_inj b t u ht hu
  have hi : Function.Injective t := ECInfl.t_inj b t ht
  have form (g : G) : χ g = ECInfl.ci j (fun d => (ξ d).val) g -
      ECInfl.ci t (fun a => (θ a).val) g := by
    unfold χ ind ECInfl.ci
    congr 1
    let e := Equiv.prodCongr (Equiv.refl kˣ) (Multiplicative.ofAdd : k ≃ Multiplicative k)
    rw [Fintype.card_congr e]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact Fintype.sum_equiv e _ _ (fun x => rfl)
  have h1 : χ 1 = (q:ℂ) - 1 := by
    rw [form, ECInfl.ci_one j hj ξ,ECInfl.ci_one t hi θ]
    exact ECInfl.card_ratio b
  have off (x : k) (hx : x ≠ 0) : χ (u x) = -1 := by
    rw [form]
    exact ECInfl.ci_shear b t u θ ψ ht hu hp hne x hx
  have center (c : kˣ) (g : G) : χ (t (z c) * g) = (θ (z c)).val * χ g := by
    have a : j (c,1) = t (z c) := by
      change t (z c) * u 0 = _
      rw [ECInfl.u_zero u hu,mul_one]
    have b1 : ξ (c,1) = θ (z c) := by
      change θ (z c) * ψ 0 = _
      rw [ECInfl.psi_zero ψ hp,mul_one]
    have co : ∀ y, t (z c) * y = y * t (z c) := ECInfl.commute_scalar b t ht c
    have z1 := ECInfl.ci_central j ξ (c,1) (by rw [a]; exact co) g
    rw [a,b1] at z1
    rw [form,form,z1,ECInfl.ci_central t θ (z c) co g,mul_sub]
  have tor := cuspTN k E b t θ χ hr (fun c => by simpa only [mul_one,h1] using center c 1)
    (cuspTorus k E b t u θ ψ ht hu hr hp hne)
  have up : (∑ d, χ (j d)⁻¹ * (ξ d).val) = (Fintype.card (kˣ × Multiplicative k) : ℂ) := by
    refine cuspSN j θ z ψ χ hp hne ?_
    intro c x
    change χ (t (z c) * u x.toAdd) = _
    rw [center]
    by_cases hx : x.toAdd = 0
    · rw [ite_eq_left hx,hx,ECInfl.u_zero u hu,h1]
    rw [ite_eq_right hx,off _ hx]
  have cy (a d : G) : χ (a*d) = χ (d*a) := by
    rw [form,form, ECInfl.ci_cyclic _ _ a d, ECInfl.ci_cyclic t _ a d]
  have norm : (∑ g, χ g⁻¹ * χ g) = (Fintype.card G:ℂ) := by
    conv_lhs =>
      arg 2;ext g;rhs;rw [form]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [ECInfl.ci_pair _ _ χ cy,ECInfl.ci_pair _ _ χ cy,up,tor,mul_zero,zero_div,sub_zero]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero)
  have hq : 1 < q := Fintype.one_lt_card
  have h1' : χ 1 = ((q-1:ℕ):ℂ) := by rw [h1,Nat.cast_sub hq.le,Nat.cast_one]
  obtain ⟨ρ,hρ,hχ⟩ := cuspIrr (show 0 < q-1 by omega) j t hj hi ξ θ χ form h1' norm
  have hv := cuspVan u (ECInfl.u_mul u hu) (q-1) ρ χ hχ h1 off
  exact ⟨⟨ρ,hρ,hχ⟩,hv,cuspTop (q:=q) hq u χ h1 hv⟩
