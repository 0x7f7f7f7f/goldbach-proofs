import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

namespace PReflection

variable {E : Type} [Field E] {m n : ℕ}

private abbrev Slots (m n : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin n)

private def shift (E : Type) [Field E] (g : Slots m n) : Module.End E (Ten E m n) where
  toFun T x y := T (x ∘ g.1) (y ∘ g.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_mul (g h : Slots m n) (T : Ten E m n) :
    shift E g (shift E h T) = shift E (g*h) T := rfl

private theorem shift_one (T : Ten E m n) : shift E 1 T = T := rfl

private def average (P : Module.End E (Ten E m n)) : Module.End E (Ten E m n) :=
  ∑ g : Slots m n, (shift E g).comp (P.comp (shift E g⁻¹))

private theorem average_apply (P : Module.End E (Ten E m n)) (T : Ten E m n) :
    average P T = ∑ g : Slots m n, shift E g (P (shift E g⁻¹ T)) := by
  rw [average, LinearMap.sum_apply]
  rfl

private theorem average_comm (P : Module.End E (Ten E m n)) (h : Slots m n) (T : Ten E m n) :
    shift E h (average P T) = average P (shift E h T) := by
  rw [average_apply, map_sum, average_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change shift E h (shift E g (P (shift E g⁻¹ T))) =
    shift E (h*g) (P (shift E (h*g)⁻¹ (shift E h T)))
  rw [shift_mul, shift_mul, mul_inv_rev, inv_mul_cancel_right]

-- The unnormalized sum of conjugates has the required kernel because the
-- group order is invertible. The sum acts by that order on the quotient.
private theorem get_kernel [CharZero E] (W : Submodule E (Ten E m n))
    (hs : ∀ T ∈ W, ∀ g : Slots m n, shift E g T ∈ W) :
    ∃ Q : Module.End E (Ten E m n),
      (∀ T, Q T = 0 ↔ T ∈ W) ∧ (∀ g T, shift E g (Q T) = Q (shift E g T)) := by
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let P := U.projection W hU.symm
  refine ⟨average P, ?_, average_comm P⟩
  intro T
  rw [average_apply]
  constructor
  · intro h
    have hsum : ∑ g : Slots m n, (T - shift E g (P (shift E g⁻¹ T))) ∈ W := by
      refine W.sum_mem fun g _ => ?_
      have hw := hs _ (Submodule.sub_projection_mem hU.symm (shift E g⁻¹ T)) g
      simpa only [P, map_sub, shift_mul, mul_inv_cancel, shift_one] using hw
    rw [Finset.sum_sub_distrib, h, sub_zero, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul E] at hsum
    have hn : (Fintype.card (Slots m n) : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (W.smul_mem_iff hn).mp hsum
  · intro h
    refine Finset.sum_eq_zero fun g _ => ?_
    have he : P (shift E g⁻¹ T) = 0 :=
      Submodule.projection_apply_of_mem_right hU.symm (hs T h g⁻¹)
    rw [he, map_zero]

private def atom (E : Type) [Field E] (x : Word m) (y : Word n) : Ten E m n :=
  fun u v => if u = x ∧ v = y then 1 else 0

private theorem expansion (T : Ten E m n) : ∑ x, ∑ y, T x y • atom E x y = T := by
  funext u v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · simp [atom]
  · exact fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [atom, Ne.symm hx]

private theorem shift_atom (g : Slots m n) (x : Word m) (y : Word n) :
    shift E g (atom E (x ∘ g.1) (y ∘ g.2)) = atom E x y := by
  funext u v
  have hl : u ∘ g.1 = x ∘ g.1 ↔ u = x := g.1.surjective.injective_comp_right.eq_iff
  have hr : v ∘ g.2 = y ∘ g.2 ↔ v = y := g.2.surjective.injective_comp_right.eq_iff
  change atom E (x ∘ g.1) (y ∘ g.2) (u ∘ g.1) (v ∘ g.2) = atom E x y u v
  simp only [atom, hl, hr]

private abbrev Variables := (I × I) ⊕ (I × I)

-- The two halves record the multiplicities of the matrix entries in a monomial.
private def marks (r x : Word m) (s y : Word n) : Variables →₀ ℕ :=
  (∑ i, Finsupp.single (.inl (r i, x i)) 1) + ∑ j, Finsupp.single (.inr (s j, y j)) 1

private theorem move_pairs {m' : ℕ} (r x : Word m) (r' x' : Word m')
    (hc : ∀ c : I × I, Fintype.card {i // (r i, x i) = c} =
      Fintype.card {i // (r' i, x' i) = c}) :
    ∃ g : Fin m ≃ Fin m', r' ∘ g = r ∧ x' ∘ g = x := by
  let e (c : I × I) : {i // (r i, x i) = c} ≃ {i // (r' i, x' i) = c} :=
    Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i),
    funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)⟩

private theorem match_marks {m' n' : ℕ} (r x : Word m) (s y : Word n)
    (r' x' : Word m') (s' y' : Word n') (he : marks r x s y = marks r' x' s' y') :
    (∃ g : Fin m ≃ Fin m', r' ∘ g = r ∧ x' ∘ g = x) ∧
    (∃ h : Fin n ≃ Fin n', s' ∘ h = s ∧ y' ∘ h = y) := by
  constructor
  · refine move_pairs _ _ _ _ fun c => ?_
    simpa only [marks, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, Finset.sum_const_zero,
      zero_add, add_zero, Fintype.card_subtype, Finset.card_filter] using DFunLike.congr_fun he (.inl c)
  · refine move_pairs _ _ _ _ fun c => ?_
    simpa only [marks, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, Finset.sum_const_zero,
      zero_add, add_zero, Fintype.card_subtype, Finset.card_filter] using DFunLike.congr_fun he (.inr c)

private theorem common_value (Q : ∀ a b, Module.End E (Ten E a b))
    (hQ : ∀ a b g T, shift E g (Q a b T) = Q a b (shift E g T))
    {m' n' : ℕ} (r x : Word m) (s y : Word n) (r' x' : Word m') (s' y' : Word n')
    (he : marks r x s y = marks r' x' s' y') :
    Q m n (atom E x y) r s = Q m' n' (atom E x' y') r' s' := by
  obtain ⟨⟨g,hg,hx⟩,⟨h,hh,hy⟩⟩ := match_marks r x s y r' x' s' y' he
  have hm : m = m' := by simpa using Fintype.card_congr g
  have hn : n = n' := by simpa using Fintype.card_congr h
  subst m' n'
  subst r x s y
  let p : Slots m n := (g,h)
  change shift E p (Q m n (atom E (x' ∘ p.1) (y' ∘ p.2))) r' s' =
    Q m n (atom E x' y') r' s'
  rw [hQ, shift_atom]

-- A monomial determines the matrix entry of Q in any presentation of either degree.
private theorem assign_weights (Q : ∀ a b, Module.End E (Ten E a b))
    (hQ : ∀ a b g T, shift E g (Q a b T) = Q a b (shift E g T)) :
    ∃ w : (Variables →₀ ℕ) → E,
      ∀ m n (r x : Word m) (s y : Word n), w (marks r x s y) = Q m n (atom E x y) r s := by
  have hw (p : Variables →₀ ℕ) : ∃ c : E, ∀ m n (r x : Word m) (s y : Word n),
      marks r x s y = p → c = Q m n (atom E x y) r s := by
    by_cases h : ∃ (m n : ℕ) (r x : Word m) (s y : Word n), marks r x s y = p
    · obtain ⟨m,n,r,x,s,y,hp⟩ := h
      exact ⟨_, fun _ _ r' x' s' y' he => common_value Q hQ r x s y r' x' s' y' (hp.trans he.symm)⟩
    · exact ⟨0, fun m n r x s y he => (h ⟨m,n,r,x,s,y,he⟩).elim⟩
  choose w hw' using hw
  exact ⟨w, fun m n r x s y => hw' _ m n r x s y rfl⟩

open MvPolynomial

private def assign (A B : Mat E) : Variables → E :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

private def value (E : Type) [Field E] :
    MvPolynomial Variables E →ₗ[E] (Mat E → Mat E → E) where
  toFun P A B := eval (assign A B) P
  map_add' P Q := by funext A B; exact map_add (eval (assign A B)) P Q
  map_smul' c P := by
    funext A B
    change eval (assign A B) (c • P) = c * eval (assign A B) P
    rw [smul_eq_C_mul, map_mul, eval_C]

private theorem value_injective (E : Type) [Field E] [CharZero E] :
    Function.Injective (value E) := by
  intro P Q he
  apply MvPolynomial.funext
  intro f
  let A : Mat E := Matrix.of (fun i j => f (.inl (i,j)))
  let B : Mat E := Matrix.of (fun i j => f (.inr (i,j)))
  have hf : assign A B = f := by
    funext x
    rcases x with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
  rw [← hf]
  exact congrFun (congrFun he A) B

private theorem one_monomial {α : Type} (E : Type) [Field E] (f : α → Variables)
    (s : Finset α) :
    monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : E) = ∏ i ∈ s, X (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih, X, monomial_mul_monomial, one_mul]

private theorem value_basis (E : Type) [Field E] (r x : Word m) (s y : Word n) :
    value E (basisMonomials Variables E (marks r x s y)) =
      fun A B : Mat E => liftMat A r x * liftMat B s y := by
  funext A B
  change eval (assign A B) (monomial (marks r x s y) (1 : E)) = _
  rw [marks, ← one_mul (1 : E), ← monomial_mul_monomial, one_monomial, one_monomial]
  simp only [map_mul, map_prod, eval_X, assign, Sum.elim_inl, Sum.elim_inr, liftMat]

-- Polynomial evaluation is injective. A linear left inverse extends the
-- prescribed weights to a functional on all functions of two matrices.
private theorem realize [CharZero E] (w : (Variables →₀ ℕ) → E) :
    ∃ f : (Mat E → Mat E → E) →ₗ[E] E,
      ∀ m n (r x : Word m) (s y : Word n),
        f (fun A B : Mat E => liftMat A r x * liftMat B s y) = w (marks r x s y) := by
  obtain ⟨back,hback⟩ := LinearMap.exists_leftInverse_of_injective (value E)
    (LinearMap.ker_eq_bot.mpr (value_injective E))
  refine ⟨((basisMonomials Variables E).constr E w).comp back, ?_⟩
  intro m n r x s y
  have he := LinearMap.congr_fun hback (basisMonomials Variables E (marks r x s y))
  rw [LinearMap.comp_apply, LinearMap.id_apply] at he
  rw [← value_basis, LinearMap.comp_apply, he, Module.Basis.constr_basis]

private theorem act_expansion (T : Ten E m n) (r : Word m) (s : Word n) :
    (fun A B : Mat E => act A B T r s) =
      ∑ x, ∑ y, T x y • (fun A B : Mat E => liftMat A r x * liftMat B s y) := by
  funext A B
  simp only [act, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem realize_action [CharZero E] (Q : ∀ a b, Module.End E (Ten E a b))
    (hQ : ∀ a b g T, shift E g (Q a b T) = Q a b (shift E g T)) :
    ∃ f : (Mat E → Mat E → E) →ₗ[E] E, ∀ m n (T : Ten E m n) r s,
      f (fun A B : Mat E => act A B T r s) = Q m n T r s := by
  obtain ⟨w,hw⟩ := assign_weights Q hQ
  obtain ⟨f,hf⟩ := realize w
  refine ⟨f, ?_⟩
  intro m n T r s
  rw [act_expansion]
  have he := congrArg (Q m n) (expansion T)
  simpa only [map_sum, map_smul, hf, hw, Finset.sum_apply, Pi.smul_apply] using
    congrFun (congrFun he r) s

end PReflection

open PReflection in
theorem poly_reflect (E : Type) [Field E] [CharZero E]
    (W : ∀ m n, Submodule E (Ten E m n))
    (hW : ∀ (m n : ℕ) (T : Ten E m n), T ∈ W m n →
      ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
        (fun x y => T (x ∘ σ) (y ∘ τ)) ∈ W m n)
    {m n : ℕ} {T : Ten E m n}
    (h : ∀ r s, (fun A B : Mat E => act A B T r s) ∈
      Submodule.span E {P | ∃ (m' n' : ℕ) (G : Ten E m' n'), G ∈ W m' n' ∧
        ∃ u v, P = fun A B : Mat E => act A B G u v}) : T ∈ W m n := by
  have hp := fun a b => get_kernel (W a b) fun T ht g => hW a b T ht g.1 g.2
  choose Q hk hQ using hp
  obtain ⟨f,hf⟩ := realize_action Q hQ
  apply (hk m n T).mp
  funext r s
  change Q m n T r s = 0
  rw [← hf]
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_) (h r s)
  rintro _ ⟨a,b,G,hG,u,v,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [hf, (hk a b G).mpr hG]
  rfl

end MCV
