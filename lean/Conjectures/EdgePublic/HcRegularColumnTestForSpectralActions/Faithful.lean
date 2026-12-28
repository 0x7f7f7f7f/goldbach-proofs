import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Col

private abbrev MatHom {X : Type} (U V : X →₀ ℕ) :=
  ∀ x : X, Matrix (Fin (V x)) (Fin (U x)) ℂ

private theorem dimensions {X : Type} (U V : X →₀ ℕ) :
    FiniteDimensional ℂ (MatHom U V) ∧
    Module.finrank ℂ (MatHom U V) = U.sum (fun k m => m * V k) := by
  let E : MatHom U V ≃ₗ[ℂ]
      (∀ x : U.support, Matrix (Fin (V x)) (Fin (U x)) ℂ) :=
    { toFun := fun f x => f x
      invFun := fun f x => if hx : x ∈ U.support then f ⟨x,hx⟩ else 0
      left_inv := by
        intro f
        funext x
        by_cases h : x ∈ U.support
        · exact dite_eq_left h
        · apply Matrix.ext
          intro r c
          have hc := c.isLt
          have hx := Finsupp.notMem_support_iff.mp h
          omega
      right_inv := by
        intro f
        funext x
        exact dite_eq_left x.property
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, Module.finrank_pi_fintype, Finsupp.sum,
    Finset.sum_subtype U.support (p := fun x => x ∈ U.support) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  simp [Module.finrank_matrix, mul_comm]

private theorem squeeze {A : Type} (U V : A →₀ ℕ) (a : A)
    (r : Fin (V a)) (c : Fin (U a)) :
    let S := Finsupp.single a 1
    ∃ (p : MatHom S U) (q : MatHom V S), ∀ f : MatHom U V,
      (fun x => q x * (f x * p x)) = f a r c • (fun x => (1 : Matrix (Fin (S x)) (Fin (S x)) ℂ)) := by
  intro S
  refine ⟨fun _ => Matrix.of fun j _ => if j.val = c.val then 1 else 0,
    fun _ => Matrix.of fun _ j => if j.val = r.val then 1 else 0, ?_⟩
  intro f
  funext x
  apply Matrix.ext
  intro i j
  have h := i.isLt
  by_cases hx : a = x
  · subst x
    have h' := j.isLt
    simp only [S, Finsupp.single_eq_same] at h h'
    have hij : i = j := Fin.ext (by omega)
    simp [Matrix.mul_apply, hij, ← Fin.ext_iff]
  · simp [S, hx] at h
theorem faithful :     ∀ (A J Λ : Type) [DecidableEq A] [DecidableEq J] [AddCommGroup Λ]
      (e : A) (dual : A → A) (d : A → ℕ) (z : A → Λ) (w : J → Λ)
      (N : A → A → A →₀ ℕ) (M : A → J → J →₀ ℕ) (R : Finset A),
      d e = 1 → z e = 0 → (∀ a, 0 < d a) →
      (∀ a, a ∈ R ↔ z a = 0) → Function.Surjective z →
      (∀ a b, N (dual a) b e = if a = b then 1 else 0) →
      (∀ i, M e i = Finsupp.single i 1) →
      (∀ a i j, M a i j ≠ 0 → w j = w i + z a) →
      (∀ a i j, M (dual a) j i = M a i j) →
      (∀ a b i j,
        (M b i).sum (fun k n => n*M a k j) =
        (N a b).sum (fun t n => n*M t i j)) →
      let F := fun j i => ∑ a ∈ R, d a*M a i j
      let H := fun {X : Type} (U V : X →₀ ℕ) => U.sum (fun k m => m*V k)
      let atI := fun (i : J) (U : A →₀ ℕ) => U.sum (fun a m => m • M a i)
      let Hom := fun {X : Type} (U V : X →₀ ℕ) =>
        ∀ x : X, Matrix (Fin (V x)) (Fin (U x)) ℂ
      ∀ i, w i = 0 →
      ∀ act : ∀ U V : A →₀ ℕ, Hom U V →ₗ[ℂ] Hom (atI i U) (atI i V),
      (∀ U j, act U U (fun _ => 1) j = 1) →
      (∀ (U V W : A →₀ ℕ) (f : Hom U V) (g : Hom V W) j,
        act U W (fun a => g a * f a) j = act V W g j * act U V f j) →
      let ff := ∀ U V, Function.Bijective (act U V)
      let ess := ∀ V : J →₀ ℕ, ∃ U, atI i U = V
      ((∀ U V, H (atI i U) (atI i V) = H U V) → ff) ∧
      (ff → ∀ a, M a i i = if a = e then 1 else 0) := by
  intro A J Λ _ _ _ e dual d z w N M R _ _ _ _ _ _ hunit _ _ _
    _ H atI Hom i _ act hId hComp ff _
  have simple (a : A) : atI i (Finsupp.single a 1) = M a i := by
    simp [atI]
  constructor
  · intro hh U V
    have inj : Function.Injective (act U V) := by
      intro f g he
      funext a
      apply Matrix.ext
      intro r c
      let S : A →₀ ℕ := Finsupp.single a 1
      obtain ⟨p,q,hpq⟩ := squeeze U V a r c
      have hne : atI i S ≠ 0 := by
        intro hz
        have h := hh S S
        rw [hz] at h
        simp [H, S] at h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (atI i S : J → ℕ) ≠ 0 from
        fun h => hne (Finsupp.ext (congrFun h)))
      let k : Fin (atI i S j) := ⟨0, Nat.pos_of_ne_zero hj⟩
      have key (b : Hom U V) :
          act V S q j * (act U V b j * act S U p j) =
            b a r c • (1 : Matrix (Fin (atI i S j)) (Fin (atI i S j)) ℂ) := by
        rw [← hComp S U V p b, ← hComp S V S, hpq b, map_smul, Pi.smul_apply, hId]
      have h := key f
      rw [he, key g] at h
      simpa using congrArg (fun m : Matrix (Fin (atI i S j)) (Fin (atI i S j)) ℂ =>
        m k k) h.symm
    let : FiniteDimensional ℂ (Hom U V) := (dimensions U V).1
    let : FiniteDimensional ℂ (Hom (atI i U) (atI i V)) :=
      (dimensions (atI i U) (atI i V)).1
    have hr : Module.finrank ℂ (Hom U V) =
        Module.finrank ℂ (Hom (atI i U) (atI i V)) :=
      (dimensions U V).2.trans ((hh U V).symm.trans (dimensions _ _).2.symm)
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp inj⟩
  · intro hff a
    have heq (U V : A →₀ ℕ) : H (atI i U) (atI i V) = H U V :=
      (dimensions _ _).2.symm.trans
        ((LinearEquiv.ofBijective (act U V) (hff U V)).finrank_eq.symm.trans (dimensions U V).2)
    have h := heq (Finsupp.single e 1) (Finsupp.single a 1)
    rw [simple, simple, hunit] at h
    simpa [H, Finsupp.single_apply] using h

end Col
