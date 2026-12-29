import Mathlib

open CategoryTheory

theorem Conjectures.LanglandsBridges.HomotheticFourierNearbyCommutation : (by
  classical
  exact
    ∀ (E A : Type) [Field E] [IsAlgClosed E] [CharZero E]
      [CommGroup A] [Infinite A] (n : ℕ)
      (T G V : Fin n → Type) [∀ i, Group (T i)] [∀ i, Group (G i)]
      [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
      [∀ i, FiniteDimensional E (V i)]
      (perm : A →* Equiv.Perm (Fin n)) (inc : ∀ i, T i →* G i)
      (ρ : ∀ i, G i →* Module.End E (V i))
      (cut : ∀ i, ℕ → Set (G i))
      (genus poles : Fin n → ℕ → ℕ)
      (aut : Fin n → ℕ → Type) (scale : ∀ i j, aut i j → A),
      let prod := fun i => ∃ χ : T i →* E,
        ∀ x y, ρ i (inc i x * y) = χ x • ρ i y
      (∀ a : A, ∀ m : ℕ, (0 < m → ∃ b : A, b^m = a)) →
      (∀ i, Nontrivial (V i)) →
      (∀ i, ∀ U : Submodule E (V i),
        ((∀ g x, (x ∈ U → ρ i g x ∈ U)) → U = ⊥ ∨ U = ⊤)) →
      (∀ i g, ((∀ j, g ∈ cut i j) → ρ i g = 1)) →
      (∀ i j, 2 ≤ poles i j) →
      (∀ i j, ((0 < genus i j ∨ 2 < poles i j) → Finite (aut i j))) →
      (∀ i, ((∀ a, perm a i = i) → ∀ j, Function.Surjective (scale i j))) →
      (∀ i j, (genus i j = 0 → poles i j = 2 → ∀ (x : T i) (y : G i),
        y * inc i x * y⁻¹ * (inc i x)⁻¹ ∈ cut i j)) →
      (∀ i, prod i) ∧
      ∀ (J C : Type) [CategoryTheory.Category.{0} C]
        (X Y : J → C) (u : ∀ j, Quiver.Hom (X j) (Y j))
        (R : J → Type) (dim : ∀ j, R j → ℕ → ℕ)
        (term : ∀ j, R j → Fin n → ℕ)
        (base aux : ∀ j, R j → Fin n → ℕ),
        let H := fun a b : C => Quiver.Hom a b
        let c := fun {a b d : C} (f : H a b) (g : H b d) =>
          CategoryTheory.CategoryStruct.comp f g
        (∀ j r, dim j r 0 = 0) →
        (∀ j r (i : Fin n), dim j r (i.val+1) ≤ dim j r i.val + term j r i) →
        (∀ j r i, aux j r i = 0) →
        (∀ j r i, (prod i → term j r i = base j r i * aux j r i)) →
        (∀ j, ((∀ r, dim j r n = 0) → CategoryTheory.IsIso (u j))) →
        (∃ v : ∀ j, H (Y j) (X j),
          (∀ j, (∀ r, dim j r n = 0) ∧ c (u j) (v j) = CategoryTheory.CategoryStruct.id (X j) ∧
            c (v j) (u j) = CategoryTheory.CategoryStruct.id (Y j)) ∧
          (∀ j l (a : H (X j) (X l)) (b : H (Y j) (Y l)),
            (c a (u l) = c (u j) b → c b (v l) = c (v j) a)) ∧
          (∀ j, ((∀ Z : C, Subsingleton (H Z (X j))) ↔
                    ∀ Z : C, Subsingleton (H Z (Y j)))) ∧
          ∀ (r : ℕ) (f : ℕ → J)
            (a : ∀ i, H (X (f i)) (X (f (i+1))))
            (b : ∀ i, H (Y (f i)) (Y (f (i+1)))),
            ((∀ i, (i < r → c (a i) (u (f (i+1))) = c (u (f i)) (b i))) →
              ∀ i, (i < r → c (b i) (v (f (i+1))) = c (v (f i)) (a i))))) := by
  classical
  intro E A _ _ _ _ _ n T G V _ _ _ _ _ perm inc ρ cut genus poles aut scale prod hdiv hv hirr hcut hpol hfin hsur hcomm
  have fixed (a : A) : perm a = 1 := by
    obtain ⟨b,rfl⟩ := hdiv a (Fintype.card (Equiv.Perm (Fin n))) Fintype.card_pos
    rw [map_pow,pow_card_eq_one]
  have prod' (i : Fin n) : prod i := by
    haveI := hv i
    have good (j : ℕ) : genus i j = 0 ∧ poles i j = 2 := by
      have bad : ¬ (0 < genus i j ∨ 2 < poles i j) := by
        intro h
        haveI := hfin i j h
        haveI : Finite A := Finite.of_surjective (scale i j) (hsur i (fun a => by rw [fixed]; rfl) j)
        exact not_finite A
      have := hpol i j
      omega
    have comm (x : T i) (y : G i) :
        ρ i (inc i x) * ρ i y = ρ i y * ρ i (inc i x) := by
      have h := hcut i (y * inc i x * y⁻¹ * (inc i x)⁻¹)
        (fun j => hcomm i j (good j).1 (good j).2 x y)
      rw [← map_mul,← map_mul,← one_mul (ρ i (inc i x * y)),← h,← map_mul]
      congr 1
      group
    have ex (x : T i) : ∃ m : E, ∀ t, ρ i (inc i x) t = m • t := by
      obtain ⟨m,hm⟩ := (ρ i (inc i x)).exists_eigenvalue
      have stable (g : G i) (t : V i) (ht : t ∈ (ρ i (inc i x)).eigenspace m) :
          ρ i g t ∈ (ρ i (inc i x)).eigenspace m := by
        rw [Module.End.mem_eigenspace_iff] at ht ⊢
        rw [← Module.End.mul_apply,comm,Module.End.mul_apply,ht,map_smul]
      have eq := (hirr i _ stable).resolve_left (Module.End.hasEigenvalue_iff.mp hm)
      exact ⟨m,fun t => Module.End.mem_eigenspace_iff.mp (by rw [eq]; exact Submodule.mem_top)⟩
    choose χ hχ using ex
    obtain ⟨v,hv'⟩ := exists_ne (0 : V i)
    let μ : T i →* E := {
      toFun := χ
      map_one' := by
        apply smul_left_injective E hv'
        dsimp only
        rw [← hχ,map_one,map_one,one_smul]
        rfl
      map_mul' := by
        intro x y
        apply smul_left_injective E hv'
        dsimp only
        rw [← hχ,map_mul,map_mul,Module.End.mul_apply,hχ,hχ,mul_smul] }
    refine ⟨μ,fun x y => ?_⟩
    rw [map_mul]
    ext t
    exact hχ x (ρ i y t)
  refine ⟨prod',?_⟩
  intro J C _ X Y u R dim term base aux H c h₀ hstep ha ht hui
  dsimp only [c,H] at *
  have hd (j : J) (r : R j) : dim j r n = 0 := by
    suffices ∀ m, m ≤ n → dim j r m = 0 from this n le_rfl
    intro m hm
    induction m with
    | zero => exact h₀ j r
    | succ l ih =>
      let i : Fin n := ⟨l,hm⟩
      have h := hstep j r i
      rw [ht _ _ _ (prod' i),ha,mul_zero,add_zero] at h
      exact Nat.eq_zero_of_le_zero (h.trans_eq (ih (by omega)))
  haveI hi (j : J) : IsIso (u j) := hui j (hd j)
  have back (j l : J) (a : X j ⟶ X l) (b : Y j ⟶ Y l)
      (h : a ≫ u l = u j ≫ b) : b ≫ inv (u l) = inv (u j) ≫ a := by
    apply (cancel_epi (u j)).mp
    rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  refine ⟨fun j => inv (u j),fun j => ⟨hd j,IsIso.hom_inv_id _,IsIso.inv_hom_id _⟩,back,?_,?_⟩
  · intro j
    constructor
    · intro h Z
      haveI := h Z
      exact ⟨fun f g => (cancel_mono (inv (u j))).mp (Subsingleton.elim _ _)⟩
    · intro h Z
      haveI := h Z
      exact ⟨fun f g => (cancel_mono (u j)).mp (Subsingleton.elim _ _)⟩
  · exact fun r f a b h i hi' => back _ _ _ _ (h i hi')
