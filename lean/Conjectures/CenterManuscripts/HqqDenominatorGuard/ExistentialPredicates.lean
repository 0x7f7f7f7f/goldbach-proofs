import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.FormalParameter
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Heights
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalPoints

/-! Finite rational coordinates and existential polynomial predicates. -/

namespace HqqDSL

open MvPolynomial

/-- A finite list of rational coordinates with a total decoder. -/
class Chart (X : Type) where
  Idx : Type
  [fin : Finite Idx]
  rep : X ≃ (Idx → ℚ)

instance finiteIdx (X : Type) [Chart X] : Finite (Chart.Idx X) := Chart.fin

namespace Chart

instance rat : Chart ℚ where
  Idx := Unit
  rep := (Equiv.funUnique Unit ℚ).symm

variable {X Y : Type} [Chart X] [Chart Y]

instance prod : Chart (X × Y) where
  Idx := Idx X ⊕ Idx Y
  rep := (Equiv.prodCongr (rep (X := X)) (rep (X := Y))).trans
    (Equiv.sumArrowEquivProdArrow (Idx X) (Idx Y) ℚ).symm

@[simp] theorem rep_rat (q : ℚ) (i : Unit) : rep q i = q := rfl

@[simp] theorem rep_inl (t : X × Y) (i : Idx X) :
    rep t (Sum.inl i) = rep t.1 i := rfl

@[simp] theorem rep_inr (t : X × Y) (i : Idx Y) :
    rep t (Sum.inr i) = rep t.2 i := rfl

theorem eq_iff (x y : X) : x = y ↔ ∀ i, rep x i = rep y i :=
  ⟨fun h => h ▸ fun _ => rfl, fun h => rep.injective (funext h)⟩

end Chart

open Chart

/-- A single integer polynomial, with separate input and witness coordinates. -/
def DP {X : Type} [Chart X] (p : X → Prop) : Prop :=
  ∃ β : Type, Finite β ∧ ∃ P : MvPolynomial (Idx X ⊕ β) ℤ,
    ∀ x, p x ↔ ∃ w : β → ℚ, aeval (Sum.elim (rep x) w) P = 0

namespace DP

variable {X Y : Type} [Chart X] [Chart Y] {p q : X → Prop}

theorem congr (hp : DP p) (h : ∀ x, p x ↔ q x) : DP q :=
  (show p = q from funext fun x => propext (h x)) ▸ hp

theorem ofPolynomial (P : MvPolynomial (Idx X) ℤ)
    (h : ∀ x, p x ↔ aeval (rep x) P = 0) : DP p := by
  refine ⟨Empty, inferInstance, rename Sum.inl P, fun x => ?_⟩
  rw [h]
  simp only [aeval_rename]
  exact ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem nonzero (P : MvPolynomial (Idx X) ℤ) :
    DP (fun x : X => aeval (rep x) P ≠ 0) := by
  refine ⟨Unit, inferInstance, rename Sum.inl P * MvPolynomial.X (Sum.inr ()) - 1,
    fun x => ?_⟩
  simp only [map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero]
  change aeval (rep x) P ≠ 0 ↔ ∃ w : Unit → ℚ, aeval (rep x) P * w () = 1
  exact ⟨fun h => ⟨fun _ => (aeval (rep x) P)⁻¹, mul_inv_cancel₀ h⟩,
    fun ⟨_, h⟩ h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h⟩

/-- Reuse or discard input coordinates without adding any witness variables. -/
theorem reindex (hp : DP p) (f : Y → X) (σ : Idx X → Idx Y)
    (h : ∀ y i, rep (f y) i = rep y (σ i)) : DP (fun y => p (f y)) := by
  obtain ⟨β, hβ, P, hP⟩ := hp
  refine ⟨β, hβ, rename (Sum.map σ id) P, fun y => ?_⟩
  refine (hP (f y)).trans ?_
  apply exists_congr
  intro w
  rw [aeval_rename]
  have he : Sum.elim (rep y) w ∘ Sum.map σ id = Sum.elim (rep (f y)) w := by
    funext i
    cases i with
    | inl i => exact (h y i).symm
    | inr _ => rfl
  rw [he]

/-- Both operations use the same disjoint witness blocks. An unused block
in a disjunction can always be filled with zero, even for an empty index. -/
private theorem and_or (hp : DP p) (hq : DP q) :
    DP (fun x => p x ∧ q x) ∧ DP (fun x => p x ∨ q x) := by
  obtain ⟨β, hβ, P, hP⟩ := hp
  obtain ⟨γ, hγ, Q, hQ⟩ := hq
  let P' : MvPolynomial (Idx X ⊕ (β ⊕ γ)) ℤ := rename (Sum.map id Sum.inl) P
  let Q' : MvPolynomial (Idx X ⊕ (β ⊕ γ)) ℤ := rename (Sum.map id Sum.inr) Q
  have left (x : X) (w : β ⊕ γ → ℚ) :
      aeval (Sum.elim (rep x) w) P' = aeval (Sum.elim (rep x) (w ∘ Sum.inl)) P := by
    unfold P'
    rw [aeval_rename]
    congr 2
    funext i
    cases i <;> rfl
  have right (x : X) (w : β ⊕ γ → ℚ) :
      aeval (Sum.elim (rep x) w) Q' = aeval (Sum.elim (rep x) (w ∘ Sum.inr)) Q := by
    unfold Q'
    rw [aeval_rename]
    congr 2
    funext i
    cases i <;> rfl
  constructor
  · refine ⟨β ⊕ γ, inferInstance, P'^2 + Q'^2, fun x => ?_⟩
    simp only [hP, hQ, map_add, map_pow, sq_add_sq_eq_zero, left, right]
    constructor
    · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
      exact ⟨Sum.elim v w, hv, hw⟩
    · rintro ⟨w, hv, hw⟩
      exact ⟨⟨w ∘ Sum.inl, hv⟩, ⟨w ∘ Sum.inr, hw⟩⟩
  · refine ⟨β ⊕ γ, inferInstance, P' * Q', fun x => ?_⟩
    simp only [hP, hQ, map_mul, mul_eq_zero, left, right]
    constructor
    · rintro (⟨v, hv⟩ | ⟨w, hw⟩)
      · exact ⟨Sum.elim v 0, Or.inl hv⟩
      · exact ⟨Sum.elim 0 w, Or.inr hw⟩
    · rintro ⟨w, hv | hw⟩
      · exact Or.inl ⟨w ∘ Sum.inl, hv⟩
      · exact Or.inr ⟨w ∘ Sum.inr, hw⟩

theorem and (hp : DP p) (hq : DP q) : DP (fun x => p x ∧ q x) :=
  (and_or hp hq).1

theorem or (hp : DP p) (hq : DP q) : DP (fun x => p x ∨ q x) :=
  (and_or hp hq).2

/-- Move the second input block into the witnesses. -/
theorem ex {p : X → Y → Prop} (h : DP (fun t : X × Y => p t.1 t.2)) :
    DP (fun x => ∃ y, p x y) := by
  obtain ⟨β, hβ, P, hP⟩ := h
  let σ := Equiv.sumAssoc (Idx X) (Idx Y) β
  refine ⟨Idx Y ⊕ β, inferInstance, rename σ P, fun x => ?_⟩
  have he (y : Y) (w : β → ℚ) :
      aeval (Sum.elim (rep x) (Sum.elim (rep y) w)) (rename σ P) =
        aeval (Sum.elim (rep (x, y)) w) P := by
    rw [aeval_rename]
    congr 2
    funext i
    rcases i with (i | i) | i <;> rfl
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (hP (x, y)).mp hy
    exact ⟨Sum.elim (rep y) w, (he y w).trans hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := (rep (X := Y)).surjective (w ∘ Sum.inl)
    have hw' : Sum.elim (rep y) (w ∘ Sum.inr) = w := by
      rw [hy]
      funext i
      cases i <;> rfl
    refine ⟨y, (hP (x, y)).mpr ⟨w ∘ Sum.inr, ?_⟩⟩
    rw [← he, hw']
    exact hw

variable {ι : Type} [Finite ι]

theorem all (p : X → ι → Prop) (h : ∀ i, DP (fun x => p x i)) :
    DP (fun x => ∀ i, p x i) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : DP (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact ofPolynomial 0 (by simp)
    | @insert i s _ ih => exact ((h i).and ih).congr (by simp)
  simpa using aux Finset.univ

theorem any (p : X → ι → Prop) (h : ∀ i, DP (fun x => p x i)) :
    DP (fun x => ∃ i, p x i) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : DP (fun x => ∃ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact ofPolynomial 1 (by simp)
    | @insert i s _ ih => exact ((h i).or ih).congr (by simp)
  simpa using aux Finset.univ

end DP

end HqqDSL

/-! Definable maps via their graphs, including the total rational field operations. -/

namespace HqqDSL

open Chart MvPolynomial

variable {X Y Z : Type} [Chart X] [Chart Y] [Chart Z]

/-- Definability of the graph, with the input block first. -/
def DF (f : X → Y) : Prop :=
  DP (fun t : X × Y => f t.1 = t.2)

theorem DF.graph {f : X → Y} (hf : DF f) : DP (fun t : X × Y => f t.1 = t.2) :=
  hf

theorem DP.comp {p : Y → Prop} {f : X → Y} (hp : DP p) (hf : DF f) :
    DP (fun x => p (f x)) := by
  have h := hf.graph.and (hp.reindex (Prod.snd : X × Y → Y) Sum.inr (fun _ _ => rfl))
  exact (DP.ex (p := fun x y => f x = y ∧ p y) h).congr (by simp)

namespace DF

/-- Coordinate selection includes permutations, diagonals and projections. -/
theorem reindex (f : X → Y) (σ : Idx Y → Idx X)
    (h : ∀ x i, rep (f x) i = rep x (σ i)) : DF f := by
  unfold DF
  refine (DP.all (fun t : X × Y => fun i => rep (f t.1) i = rep t.2 i) ?_).congr
    (fun t => (Chart.eq_iff _ _).symm)
  intro i
  refine DP.ofPolynomial (MvPolynomial.X (Sum.inl (σ i)) - MvPolynomial.X (Sum.inr i)) ?_
  intro t
  simp only [h, map_sub, aeval_X, sub_eq_zero, rep_inl, rep_inr]

theorem id : DF (fun x : X => x) :=
  reindex _ (fun i => i) (fun _ _ => rfl)

theorem transport (e : X ≃ Y) (e' : Idx X ≃ Idx Y)
    (h : ∀ x i, rep (e x) (e' i) = rep x i) : DF e := by
  refine reindex e e'.symm (fun x i => ?_)
  simpa only [Equiv.apply_symm_apply] using h x (e'.symm i)

theorem const (c : Y) : DF (fun _ : X => c) := by
  unfold DF
  refine (DP.all (fun t : X × Y => fun i => rep t.2 i = rep c i) ?_).congr
    (fun t => (Chart.eq_iff _ _).symm.trans eq_comm)
  intro i
  let q := rep c i
  refine DP.ofPolynomial (MvPolynomial.X (Sum.inr i) * C (q.den : ℤ) - C q.num) ?_
  intro t
  simp [sub_eq_zero]
  change rep t.2 i = q ↔ rep t.2 i * (q.den : ℚ) = q.num
  rw [← Rat.mul_den_eq_num q, mul_left_inj' (Nat.cast_ne_zero.mpr q.den_ne_zero)]

theorem pair {f : X → Y} {g : X → Z} (hf : DF f) (hg : DF g) :
    DF (fun x => (f x, g x)) := by
  have h₁ := hf.graph.reindex (fun t : X × (Y × Z) => (t.1, t.2.1))
    (Sum.map (fun i => i) Sum.inl) (by intro t i; cases i <;> rfl)
  have h₂ := hg.graph.reindex (fun t : X × (Y × Z) => (t.1, t.2.2))
    (Sum.map (fun i => i) Sum.inr) (by intro t i; cases i <;> rfl)
  unfold DF
  apply (h₁.and h₂).congr
  rintro ⟨x, y, z⟩
  simp

theorem comp {g : Y → Z} {f : X → Y} (hg : DF g) (hf : DF f) :
    DF (fun x => g (f x)) := by
  have h₁ : DF (fun t : X × Z => f t.1) :=
    hf.graph.reindex (fun t : (X × Z) × Y => (t.1.1, t.2))
      (Sum.map Sum.inl (fun i => i)) (by intro t i; cases i <;> rfl)
  have h₂ : DF (Prod.snd : X × Z → Z) := reindex _ Sum.inr (fun _ _ => rfl)
  exact hg.graph.comp (h₁.pair h₂)

theorem fst {f : X → Y × Z} (hf : DF f) : DF (fun x => (f x).1) :=
  (reindex (Prod.fst : Y × Z → Y) Sum.inl (fun _ _ => rfl)).comp hf

theorem snd {f : X → Y × Z} (hf : DF f) : DF (fun x => (f x).2) :=
  (reindex (Prod.snd : Y × Z → Z) Sum.inr (fun _ _ => rfl)).comp hf

theorem eq {f g : X → Y} (hf : DF f) (hg : DF g) :
    DP (fun x => f x = g x) :=
  (DF.id (X := Y)).graph.comp (hf.pair hg)

theorem ne {f g : X → Y} (hf : DF f) (hg : DF g) :
    DP (fun x => f x ≠ g x) := by
  have h : DP (fun t : Y × Y => t.1 ≠ t.2) := by
    refine (DP.any (fun t : Y × Y => fun i => rep t.1 i ≠ rep t.2 i) ?_).congr ?_
    · intro i
      refine (DP.nonzero (X := Y × Y) (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i))).congr ?_
      simp [sub_ne_zero]
    · intro t
      rw [Ne, Chart.eq_iff, not_forall]
  exact h.comp (hf.pair hg)

theorem ite {c : X → Prop} [DecidablePred c] {f g : X → Y}
    (hc : DP c) (hnc : DP (fun x => ¬ c x)) (hf : DF f) (hg : DF g) :
    DF (fun x => if c x then f x else g x) := by
  have h₁ := hc.reindex (Prod.fst : X × Y → X) Sum.inl (fun _ _ => rfl)
  have h₂ := hnc.reindex (Prod.fst : X × Y → X) Sum.inl (fun _ _ => rfl)
  unfold DF
  apply ((h₁.and hf.graph).or (h₂.and hg.graph)).congr
  intro t
  by_cases ht : c t.1 <;> simp [ht]

/-- Use an input polynomial as a rational-valued function. -/
theorem ofPolynomial {f : X → ℚ} (P : MvPolynomial (Idx X) ℤ)
    (h : ∀ x, aeval (rep x) P = f x) : DF f := by
  unfold DF
  refine DP.ofPolynomial (rename Sum.inl P - MvPolynomial.X (Sum.inr ())) ?_
  intro t
  rw [map_sub, aeval_rename, aeval_X, sub_eq_zero]
  change f t.1 = t.2 ↔ aeval (rep t.1) P = t.2
  rw [h]

variable {f g : X → ℚ}

theorem add (hf : DF f) (hg : DF g) : DF (fun x => f x + g x) := by
  have h : DF (fun t : ℚ × ℚ => t.1 + t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) + MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_add, aeval_X, aeval_X]
      rfl)
  exact h.comp (hf.pair hg)

theorem sub (hf : DF f) (hg : DF g) : DF (fun x => f x - g x) := by
  have h : DF (fun t : ℚ × ℚ => t.1 - t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_sub, aeval_X, aeval_X]
      rfl)
  exact h.comp (hf.pair hg)

theorem mul (hf : DF f) (hg : DF g) : DF (fun x => f x * g x) := by
  have h : DF (fun t : ℚ × ℚ => t.1 * t.2) :=
    ofPolynomial (MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ())) (by
      intro t
      rw [map_mul, aeval_X, aeval_X]
      rfl)
  exact h.comp (hf.pair hg)

theorem neg (hf : DF f) : DF (fun x => -f x) := by
  have h : DF (fun x : ℚ => -x) := ofPolynomial (-MvPolynomial.X ()) (by simp)
  exact h.comp hf

theorem pow (hf : DF f) (n : ℕ) : DF (fun x => f x ^ n) := by
  have h : DF (fun x : ℚ => x ^ n) := ofPolynomial (MvPolynomial.X () ^ n) (by simp)
  exact h.comp hf

/-- The graph includes the value zero at zero, as required by the total field inverse. -/
theorem inv (hf : DF f) : DF (fun x => (f x)⁻¹) := by
  have h : DF (fun x : ℚ => x⁻¹) := by
    have hx := (DF.id (X := ℚ × ℚ)).fst
    have hy := (DF.id (X := ℚ × ℚ)).snd
    have hzero := (hx.eq (DF.const 0)).and (hy.eq (DF.const 0))
    have hone := (hx.mul hy).eq (DF.const 1)
    unfold DF
    apply (hzero.or hone).congr
    rintro ⟨x, y⟩
    change (x = 0 ∧ y = 0 ∨ x * y = 1) ↔ x⁻¹ = y
    by_cases h : x = 0
    · simp [h, eq_comm]
    · simp only [h, false_and, false_or]
      rw [mul_comm, mul_eq_one_iff_eq_inv₀ h, eq_comm]
  exact h.comp hf

theorem div (hf : DF f) (hg : DF g) : DF (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

end DF

end HqqDSL

/-! Put the rational input at coordinate zero and enumerate the existential block. -/

namespace HqqDSL

open Chart MvPolynomial

theorem DP.projects {p : ℚ → Prop} (h : DP p) : HqqRepair.Projects p := by
  obtain ⟨β, hβ, P, hP⟩ := h
  let := Fintype.ofFinite β
  let m := Fintype.card β
  let e : β ≃ Fin m := Fintype.equivFin β
  let σ : Unit ⊕ β → Fin (m + 1) := Sum.elim (fun _ => 0) (fun i => (e i).succ)
  refine ⟨m, rename σ P, fun q => ?_⟩
  have he (w : Fin m → ℚ) :
      aeval (Fin.cons q w : Fin (m + 1) → ℚ) (rename σ P) =
        aeval (Sum.elim (rep q) (w ∘ e)) P := by
    rw [aeval_rename]
    congr 2
    funext i
    cases i <;> simp [σ]
  refine Iff.trans ?_ (hP q).symm
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w ∘ e, (he w).symm.trans hw⟩
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ e.symm, ?_⟩
    have hv' : (v ∘ e.symm) ∘ e = v := by
      funext i
      simp
    rw [he, hv']
    exact hv

end HqqDSL

/-! Definable field arithmetic in a tower of quadratic algebras. -/

namespace HqqDSL

/-- Arithmetic on definable functions, with a common input of any charted type.
The derived operations use the field laws, including total division at zero. -/
class DField (F : Type) [Field F] [Chart F] : Prop where
  add : ∀ {X : Type} [Chart X] {f g : X → F},
    DF f → DF g → DF (fun x => f x + g x)
  neg : ∀ {X : Type} [Chart X] {f : X → F},
    DF f → DF (fun x => -f x)
  mul : ∀ {X : Type} [Chart X] {f g : X → F},
    DF f → DF g → DF (fun x => f x * g x)
  inv : ∀ {X : Type} [Chart X] {f : X → F},
    DF f → DF (fun x => (f x)⁻¹)
  sub : ∀ {X : Type} [Chart X] {f g : X → F},
    DF f → DF g → DF (fun x => f x - g x) := fun hf hg => by
      simpa only [sub_eq_add_neg] using add hf (neg hg)
  div : ∀ {X : Type} [Chart X] {f g : X → F},
    DF f → DF g → DF (fun x => f x / g x) := fun hf hg => by
      simpa only [div_eq_mul_inv] using mul hf (inv hg)
  pow : ∀ {X : Type} [Chart X] {f : X → F},
    DF f → ∀ n : ℕ, DF (fun x => f x ^ n) := fun hf n => by
      induction n with
      | zero =>
        simp only [pow_zero]
        exact DF.const 1
      | succ n ih => simpa only [pow_succ] using mul ih hf

instance DField.rat : DField ℚ where
  add := DF.add
  neg := DF.neg
  mul := DF.mul
  inv := DF.inv
  sub := DF.sub
  div := DF.div
  pow := DF.pow

variable {X F : Type} [Chart X]

namespace DF

variable [Field F] [Chart F] [DField F] {f g : X → F}

theorem fadd (hf : DF f) (hg : DF g) : DF (fun x => f x + g x) :=
  DField.add hf hg

theorem fsub (hf : DF f) (hg : DF g) : DF (fun x => f x - g x) :=
  DField.sub hf hg

theorem fmul (hf : DF f) (hg : DF g) : DF (fun x => f x * g x) :=
  DField.mul hf hg

theorem fneg (hf : DF f) : DF (fun x => -f x) :=
  DField.neg hf

theorem fdiv (hf : DF f) (hg : DF g) : DF (fun x => f x / g x) :=
  DField.div hf hg

theorem finv (hf : DF f) : DF (fun x => (f x)⁻¹) :=
  DField.inv hf

theorem fpow (hf : DF f) (n : ℕ) : DF (fun x => f x ^ n) :=
  DField.pow hf n

end DF

/-- Keep the real and imaginary coefficient blocks in that order at every level. -/
instance Chart.quadratic [Chart F] {a b : F} : Chart (QuadraticAlgebra F a b) where
  Idx := Chart.Idx (F × F)
  rep := (QuadraticAlgebra.equivProd a b).trans (Chart.rep (X := F × F))

namespace DF

section Coordinates

variable [Chart F] {a b : F} {f : X → QuadraticAlgebra F a b}

theorem re (hf : DF f) : DF (fun x => (f x).re) :=
  (DF.reindex (QuadraticAlgebra.re : QuadraticAlgebra F a b → F)
    Sum.inl (fun _ _ => rfl)).comp hf

theorem im (hf : DF f) : DF (fun x => (f x).im) :=
  (DF.reindex (QuadraticAlgebra.im : QuadraticAlgebra F a b → F)
    Sum.inr (fun _ _ => rfl)).comp hf

theorem mk {u v : X → F} (hu : DF u) (hv : DF v) :
    DF (fun x => (⟨u x, v x⟩ : QuadraticAlgebra F a b)) :=
  (DF.transport (QuadraticAlgebra.equivProd a b).symm
    (Equiv.refl _) (fun _ _ => rfl)).comp (hu.pair hv)

end Coordinates

section Quadratic

variable [Field F] [Chart F] [DField F] {a b : F} {f : X → QuadraticAlgebra F a b}

theorem star (hf : DF f) : DF (fun x => star (f x)) :=
  (hf.re.fadd ((DF.const b).fmul hf.im)).mk hf.im.fneg

theorem norm (hf : DF f) : DF (fun x => QuadraticAlgebra.norm (f x)) :=
  ((hf.re.fmul hf.re).fadd (((DF.const b).fmul hf.re).fmul hf.im)).fsub
    (((DF.const a).fmul hf.im).fmul hf.im)

end Quadratic

end DF

/-- Mathlib supplies the no-root hypothesis in particular from a nonsquare
discriminant when two is nonzero. Inversion is conjugation scaled by the
inverse norm, which also gives the prescribed value at zero. -/
instance DField.quadratic [Field F] [Chart F] [DField F] {a b : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + b * r)] : DField (QuadraticAlgebra F a b) where
  add hf hg := (hf.re.fadd hg.re).mk (hf.im.fadd hg.im)
  neg hf := hf.re.fneg.mk hf.im.fneg
  mul hf hg := by
    have h₁ := (hf.re.fmul hg.re).fadd (((DF.const a).fmul hf.im).fmul hg.im)
    have h₂ := ((hf.re.fmul hg.im).fadd (hf.im.fmul hg.re)).fadd
      (((DF.const b).fmul hf.im).fmul hg.im)
    exact h₁.mk h₂
  inv hf := by
    have hs := hf.star
    have hd := hf.norm.finv
    exact (hd.fmul hs.re).mk (hd.fmul hs.im)

namespace DF

open HqqField HqqExtension

theorem incl {f : X → K} (hf : DF f) :
    DF (fun x => HqqExtension.incl (f x)) :=
  hf.mk (DF.const 0)

theorem sigma {f : X → L} (hf : DF f) :
    DF (fun x => HqqExtension.sigma (f x)) :=
  hf.re.star.mk hf.im.star

theorem normQ {f : X → L} (hf : DF f) :
    DF (fun x => HqqExtension.normQ (f x)) :=
  hf.norm.norm

theorem ratK {f : X → ℚ} (hf : DF f) : DF (fun x => (f x : K)) := by
  have h : DF (fun x => algebraMap ℚ K (f x)) := hf.mk (DF.const 0)
  have he (q : ℚ) : algebraMap ℚ K q = (q : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
  simpa only [he] using h

theorem ratL {f : X → ℚ} (hf : DF f) : DF (fun x => (f x : L)) := by
  simpa only [map_ratCast] using hf.ratK.incl

end DF

end HqqDSL

/-! Definable point-valued maps on the short model, using two projective
x-coordinates and one affine ordinate. -/

namespace HqqDSL
noncomputable section

open HqqShort WeierstrassCurve Affine

variable {F X Y : Type} [Field F] {d : F}

/-- Set the ordinate at infinity to zero. The second x-coordinate distinguishes
infinity from affine points with zero ordinate. -/
def ordinate : (C d).Point → F
  | 0 => 0
  | .some _ y _ => y

@[simp] theorem ordinate_zero : ordinate (0 : (C d).Point) = 0 := rfl

@[simp] theorem ordinate_some {x y : F} (h : (C d).Nonsingular x y) :
    ordinate (.some x y h) = y := rfl

@[simp] theorem ordinate_neg (P : (C d).Point) : ordinate (-P) = -ordinate P := by
  cases P with
  | zero => exact (neg_zero : -(0 : F) = 0).symm
  | some x y h => exact HqqShort.ny (d := d) x y

/-- Quantify over the entire affine plane, sending every invalid pair to infinity. -/
def decode (d : F) (t : F × F) : (C d).Point := by
  classical
  exact if h : (C d).Nonsingular t.1 t.2 then .some t.1 t.2 h else 0

theorem decode_some {x y : F} (h : (C d).Nonsingular x y) :
    decode d (x, y) = .some x y h := by
  simp [decode, h]

theorem decode_of_not_nonsingular {x y : F} (h : ¬(C d).Nonsingular x y) :
    decode d (x, y) = 0 := by
  simp [decode, h]

@[simp] theorem decode_zero_one (d : F) : decode d (0, 1) = 0 := by
  apply decode_of_not_nonsingular
  intro h
  simpa using on_curve h

theorem decode_surjective (d : F) : Function.Surjective (decode d) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨(0, 1), decode_zero_one d⟩
  · exact ⟨(x, y), decode_some h⟩

variable [Chart F] [Chart X] [Chart Y]

def PF (f : X → (C d).Point) : Prop :=
  DF (fun x => (f x).xRep 0) ∧ DF (fun x => (f x).xRep 1) ∧ DF (fun x => ordinate (f x))

namespace PF

variable {f g : X → (C d).Point}

theorem congr (hf : PF f) (h : ∀ x, f x = g x) : PF g :=
  funext h ▸ hf

theorem const (P : (C d).Point) : PF (fun _ : X => P) :=
  ⟨DF.const _, DF.const _, DF.const _⟩

theorem comp {u : Y → X} (hf : PF f) (hu : DF u) : PF (fun y => f (u y)) :=
  ⟨hf.1.comp hu, hf.2.1.comp hu, hf.2.2.comp hu⟩

theorem ite {c : X → Prop} [DecidablePred c] (hc : DP c) (hnc : DP (fun x => ¬ c x))
    (hf : PF f) (hg : PF g) : PF (fun x => if c x then f x else g x) := by
  have branch (k : (C d).Point → F)
      (h₁ : DF (fun x => k (f x))) (h₂ : DF (fun x => k (g x))) :
      DF (fun x => k (if c x then f x else g x)) := by
    simp only [apply_ite]
    exact DF.ite hc hnc h₁ h₂
  exact ⟨branch (fun P => P.xRep 0) hf.1 hg.1,
    branch (fun P => P.xRep 1) hf.2.1 hg.2.1, branch ordinate hf.2.2 hg.2.2⟩

variable [DField F]

theorem neg (hf : PF f) : PF (fun x => -f x) := by
  unfold PF
  simp only [Point.xRep_neg, ordinate_neg]
  exact ⟨hf.1, hf.2.1, hf.2.2.fneg⟩

/-- On an elliptic short model the equation is an exact test for nonsingularity. -/
theorem decode (d : F) [(C d).IsElliptic] : PF (HqqDSL.decode d) := by
  classical
  let test (t : F × F) := t.2 ^ 2 = t.1 * (t.1 ^ 2 - d ^ 2)
  have hx := (DF.id (X := F × F)).fst
  have hy := (DF.id (X := F × F)).snd
  have hr := hx.fmul ((hx.fpow 2).fsub (DF.const (d ^ 2)))
  have hit : DP test := (hy.fpow 2).eq hr
  have miss : DP (fun t => ¬ test t) := (hy.fpow 2).ne hr
  let coords (P : (C d).Point) := (P.xRep 0, P.xRep 1, ordinate P)
  have he (t : F × F) : coords (HqqDSL.decode d t) =
      if test t then (t.1, 1, t.2) else (1, 0, 0) := by
    rcases t with ⟨x, y⟩
    by_cases h : test (x, y)
    · rw [ite_eq_left h, decode_some (mk_curve (d := d) h)]
      rfl
    · have hn : ¬ (C d).Nonsingular x y := fun hxy => h (on_curve hxy)
      rw [ite_eq_right h, decode_of_not_nonsingular hn]
      rfl
  have hc : DF (fun t => coords (HqqDSL.decode d t)) := by
    simp_rw [he]
    exact DF.ite hit miss (hx.pair ((DF.const 1).pair hy)) (DF.const (1, 0, 0))
  exact ⟨hc.fst, hc.snd.fst, hc.snd.snd⟩

variable [DecidableEq F]

/-- The slope is total, including the vertical case. -/
private theorem slopeDF (d : F) {x u y v : X → F}
    (hx : DF x) (hu : DF u) (hy : DF y) (hv : DF v) :
    DF (fun t => (C d).slope (x t) (u t) (y t) (v t)) := by
  have he (x u y v : F) : (C d).slope x u y v =
      if x = u then (if y = -v then 0 else (3 * x ^ 2 - d ^ 2) / (2 * y))
      else (y - v) / (x - u) := by
    by_cases h : x = u
    · rw [ite_eq_left h]
      by_cases k : y = -v
      · rw [ite_eq_left k, slope_of_Y_eq h (by rwa [ny])]
      · rw [ite_eq_right k, tangent h k]
    · rw [ite_eq_right h, secant h]
  simp_rw [he]
  have ht := (((DF.const 3).fmul (hx.fpow 2)).fsub (DF.const (d ^ 2))).fdiv
    ((DF.const 2).fmul hy)
  exact DF.ite (hx.eq hu) (hx.ne hu)
    (DF.ite (hy.eq hv.fneg) (hy.ne hv.fneg) (DF.const 0) ht)
    ((hy.fsub hv).fdiv (hx.fsub hu))

/-- This branch is used only for two finite points on a nonvertical line. -/
private def affineSum (d x u y v : F) : (C d).Point :=
  let l := (C d).slope x u y v
  HqqDSL.decode d ((C d).addX x u l, (C d).addY x u y l)

private theorem affineSumPF (d : F) [(C d).IsElliptic] {x u y v : X → F}
    (hx : DF x) (hu : DF u) (hy : DF y) (hv : DF v) :
    PF (fun t => affineSum d (x t) (u t) (y t) (v t)) := by
  have hl := slopeDF d hx hu hy hv
  have hX := ((hl.fpow 2).fsub hx).fsub hu
  have hY := ((hl.fmul (hX.fsub hx)).fadd hy).fneg
  simp only [affineSum, ax, ay]
  exact (PF.decode d).comp (hX.pair hY)

omit [Chart F] [DField F] in
private theorem add_cases (P Q : (C d).Point) :
    (if P.xRep 1 = 0 then Q else
     if Q.xRep 1 = 0 then P else
     if (P.xRep 0, ordinate P) = (Q.xRep 0, -ordinate Q) then 0 else
     affineSum d (P.xRep 0) (Q.xRep 0) (ordinate P) (ordinate Q)) = P + Q := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y hp =>
    rw [ite_eq_right (show (Point.some x y hp).xRep 1 ≠ 0 from one_ne_zero)]
    cases Q with
    | zero => simp [← Point.zero_def]
    | some u v hq =>
      rw [ite_eq_right (show (Point.some u v hq).xRep 1 ≠ 0 from one_ne_zero)]
      change (if (x, y) = (u, -v) then 0 else affineSum d x u y v) = _
      have hv : (x, y) = (u, -v) ↔ x = u ∧ y = (C d).negY u v := by
        simp only [Prod.mk.injEq, ny]
      by_cases h : x = u ∧ y = (C d).negY u v
      · rw [ite_eq_left (hv.mpr h), Point.add_of_Y_eq h.1 h.2]
      · rw [ite_eq_right (mt hv.mp h), Point.add_some h]
        exact decode_some (nonsingular_add hp hq h)

variable [(C d).IsElliptic]

theorem add (hf : PF f) (hg : PF g) : PF (fun x => f x + g x) := by
  have hp := hf.1.pair hf.2.2
  have hq := hg.1.pair hg.2.2.fneg
  have hs := affineSumPF d hf.1 hg.1 hf.2.2 hg.2.2
  have hfinite := PF.ite (hp.eq hq) (hp.ne hq) (PF.const 0) hs
  have hleft := PF.ite (hg.2.1.eq (DF.const 0)) (hg.2.1.ne (DF.const 0)) hf hfinite
  exact (PF.ite (hf.2.1.eq (DF.const 0)) (hf.2.1.ne (DF.const 0)) hg hleft).congr
    (fun x => add_cases (f x) (g x))

theorem sub (hf : PF f) (hg : PF g) : PF (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem zsmul (hf : PF f) (n : ℤ) : PF (fun x => n • f x) := by
  have h (m : ℕ) : PF (fun x => m • f x) := by
    induction m with
    | zero =>
      simp only [zero_smul]
      exact PF.const 0
    | succ m ih => simpa only [succ_nsmul] using ih.add hf
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h m
  | negSucc m => simpa only [negSucc_zsmul] using (h (m + 1)).neg

theorem spin (hf : PF f) {i : F} (hi : i ^ 2 = -1) :
    PF (fun x => HqqShort.spin d i hi (f x)) := by
  have ha := (PF.decode d).comp (hf.1.fneg.pair ((DF.const i).fmul hf.2.2))
  apply (PF.ite (hf.2.1.eq (DF.const 0)) (hf.2.1.ne (DF.const 0)) (PF.const 0) ha).congr
  intro t
  cases f t with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    obtain ⟨h', he⟩ := spin_some i hi h
    rw [ite_eq_right (show (Point.some x y h).xRep 1 ≠ 0 from one_ne_zero), he]
    exact decode_some h'

open HqqField HqqExtension

theorem incl {d : K} [(C (HqqExtension.incl d)).IsElliptic]
    {f : X → (C d).Point} (hf : PF f) :
    PF (fun x => HqqShort.base d HqqExtension.incl (f x)) := by
  have ha := (PF.decode (HqqExtension.incl d)).comp (hf.1.incl.pair hf.2.2.incl)
  apply (PF.ite (hf.2.1.eq (DF.const 0)) (hf.2.1.ne (DF.const 0)) (PF.const 0) ha).congr
  intro t
  cases f t with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    obtain ⟨h', he⟩ := base_some HqqExtension.incl h
    rw [ite_eq_right (show (Point.some x y h).xRep 1 ≠ 0 from one_ne_zero), he]
    exact decode_some h'

end PF
end
end HqqDSL
