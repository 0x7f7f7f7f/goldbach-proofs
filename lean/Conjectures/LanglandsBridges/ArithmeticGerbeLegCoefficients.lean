import Mathlib

open scoped Classical

namespace GerbeLegMatrices

variable {k A R : Type*} [Field k] [Group A] [Fintype A]
  [Fintype R] [DecidableEq R] (ι : R ≃ A)
  (L : A →* Matrix R R k) (T : A → Matrix R R k)
  (hl : ∀ g a b, L g a b = if ι a = g * ι b then (1 : k) else 0)
  (ht : ∀ g a b, T g a b = if ι a = ι b * g⁻¹ then (1 : k) else 0)

include hl in
private theorem left_row {B : Type*} (g : A) (M : Matrix R B k) (a : R) (b : B) :
    (L g * M) a b = M (ι.symm (g⁻¹ * ι a)) b := by
  have hc (j : R) : ι a = g * ι j ↔ j = ι.symm (g⁻¹ * ι a) := by
    rw [ι.eq_symm_apply, eq_inv_mul_iff_mul_eq, eq_comm]
  simp only [Matrix.mul_apply, hl, hc, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

include ht in
private theorem right_row {B : Type*} (g : A) (M : Matrix R B k) (a : R) (b : B) :
    (T g * M) a b = M (ι.symm (ι a * g)) b := by
  have hc (j : R) : ι a = ι j * g⁻¹ ↔ j = ι.symm (ι a * g) := by
    rw [ι.eq_symm_apply, eq_mul_inv_iff_mul_eq, eq_comm]
  simp only [Matrix.mul_apply, ht, hc, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

include ht in
private theorem right_laws :
    T 1 = 1 ∧ ∀ g h, T (g * h) = T g * T h := by
  constructor
  · ext a b
    simp [ht, Matrix.one_apply]
  · intro g h
    ext a b
    rw [right_row ι T ht]
    simp only [ht, Equiv.apply_symm_apply, eq_mul_inv_iff_mul_eq, mul_assoc]

include hl ht in
private theorem commute (g h : A) : T g * L h = L h * T g := by
  ext a b
  rw [right_row ι T ht, left_row ι L hl]
  simp only [hl, ht, Equiv.apply_symm_apply, eq_mul_inv_iff_mul_eq, mul_assoc,
    inv_mul_eq_iff_eq_mul]

variable {B : Type*} [Fintype B] [DecidableEq B]
    (P : A →* Matrix B B k)
    (E : B → Matrix R B k) (M : B → Matrix B R k)
    (he : ∀ b x y, E b x y = P (ι x)⁻¹ b y)
    (hm : ∀ b x y, M b x y = P (ι y) x b)

include hl he in
private theorem eval_intertwines (b : B) (g : A) : E b * P g = L g * E b := by
  ext x y
  rw [left_row ι L hl]
  simp only [he, Equiv.apply_symm_apply, mul_inv_rev, inv_inv, map_mul, Matrix.mul_apply]

include hl hm in
private theorem column_intertwines (b : B) (g : A) : M b * L g = P g * M b := by
  have hc (a y : R) : ι a = g * ι y ↔ a = ι.symm (g * ι y) := (ι.eq_symm_apply).symm
  ext x y
  simp only [Matrix.mul_apply, hl, hc, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
    hm, Equiv.apply_symm_apply, map_mul]

include he hm in
private theorem sum_split :
    ∑ b, M b * E b = (Fintype.card A : k) • (1 : Matrix B B k) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, hm, he]
  rw [Finset.sum_comm]
  have h (a : R) :
      (∑ b, P (ι a) x b * P (ι a)⁻¹ b y) = (1 : Matrix B B k) x y := by
    rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_congr ι, Matrix.smul_apply,
    smul_eq_mul, nsmul_eq_mul]

include ht he hm in
private theorem transfer (a b : B) :
    E a * M b = ∑ g, P g a b • T g := by
  ext x y
  have hc (g : A) : ι x = ι y * g⁻¹ ↔ g = (ι x)⁻¹ * ι y := by
    rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ht, hc, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Fintype.sum_ite_eq', map_mul, Matrix.mul_apply, he, hm]

include ht he in
private theorem fixed_row (g : A) (a : B) :
    ∑ b, P g a b • (T g * E b) = E a := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, right_row ι T ht, he, Equiv.apply_symm_apply, smul_eq_mul]
  rw [← Matrix.mul_apply, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

include he in
private theorem natural_row {B' : Type*} [Fintype B'] [DecidableEq B']
    (P' : A →* Matrix B' B' k) (E' : B' → Matrix R B' k)
    (he' : ∀ b x y, E' b x y = P' (ι x)⁻¹ b y)
    (f : Matrix B' B k) (hf : ∀ g, f * P g = P' g * f) (a : B') :
    E' a * f = ∑ b, f a b • E b := by
  ext x y
  have h := congrArg (fun m : Matrix B' B k => m a y) (hf (ι x)⁻¹).symm
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, he, he', smul_eq_mul] using h

include hl in
private theorem regular_test {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : A →* Module.End k Y) (y : R → Y) :
    (∀ g a, (∑ b, L g a b • σ g (y b)) = y a) ↔
      ∀ a, y a = σ (ι a) (y (ι.symm 1)) := by
  have row (g : A) (a : R) :
      (∑ b, L g a b • σ g (y b)) = σ g (y (ι.symm (g⁻¹ * ι a))) := by
    have hc (j : R) : ι a = g * ι j ↔ j = ι.symm (g⁻¹ * ι a) := by
      rw [ι.eq_symm_apply, eq_inv_mul_iff_mul_eq, eq_comm]
    simp only [hl, hc, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq']
  constructor
  · intro h a
    simpa only [row, inv_mul_cancel] using (h (ι a) a).symm
  · intro h g a
    rw [row, h (ι.symm _), Equiv.apply_symm_apply, h a]
    change (σ g * σ (g⁻¹ * ι a)) (y (ι.symm 1)) = _
    rw [← map_mul, mul_inv_cancel_left]

include hl in
private theorem from_regular {Y C : Type*} [AddCommGroup C] [Module k C]
    [AddCommGroup Y] [Module k Y] (σ : A →* Module.End k Y) (Z : C →ₗ[k] (R → Y))
    (hz : Function.Injective Z ∧ ∀ y : R → Y, (y ∈ Set.range Z ↔
      ∀ g a, (∑ b, L g a b • σ g (y b)) = y a)) :
    ∃ F : C ≃ₗ[k] Y, (∀ x, F x = Z x (ι.symm 1)) ∧
      ∀ x a, Z x a = σ (ι a) (F x) := by
  let p : C →ₗ[k] Y :=
    { toFun := fun x => Z x (ι.symm 1)
      map_add' := by intro x x'; simp only [map_add, Pi.add_apply]
      map_smul' := by intro c x; simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have orb (x : C) : ∀ a, Z x a = σ (ι a) (p x) :=
    (regular_test ι L hl σ (Z x)).mp ((hz.2 _).mp ⟨x, rfl⟩)
  have hbij : Function.Bijective p := by
    constructor
    · intro x y hxy
      apply hz.1
      funext a
      rw [orb x a, orb y a, hxy]
    · intro y
      let z (a : R) := σ (ι a) y
      have h1 : z (ι.symm 1) = y := by
        dsimp only [z]
        rw [Equiv.apply_symm_apply, map_one]
        rfl
      have hmem : z ∈ Set.range Z := by
        apply (hz.2 z).mpr
        apply (regular_test ι L hl σ z).mpr
        intro a
        rw [h1]
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      change Z x (ι.symm 1) = y
      rw [hx, h1]
  exact ⟨LinearEquiv.ofBijective p hbij, fun _ => rfl, orb⟩

end GerbeLegMatrices

open GerbeLegMatrices

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.ArithmeticGerbeLegCoefficients : (by
  classical
  exact
    ∀ (k A J : Type*) [Field k] [CharZero k] [Group A] [Fintype A]
      (I : J → Type*) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      (r t : J) (ι : I r ≃ A) (e : I t)
      (W : ∀ i, A →* Matrix (I i) (I i) k)
      (X : J → ℤ → Type*) [∀ i q, AddCommGroup (X i q)] [∀ i q, Module k (X i q)]
      (H : ∀ i j q, Matrix (I j) (I i) k →ₗ[k] (X i q →ₗ[k] X j q)),
      let eqv := fun i j (f : Matrix (I j) (I i) k) => ∀ g, f * W i g = W j g * f
      let right := fun g : A =>
        Matrix.of (fun a b : I r => if ι a = ι b * g⁻¹ then (1 : k) else 0)
      let ev := fun i (b : I i) =>
        Matrix.of (fun a : I r => fun c : I i => W i (ι a)⁻¹ b c)
      let lin := fun i j q (f : Matrix (I j) (I i) k) (x : X i q) =>
        H i j q f x
      (∀ g a b, W r g a b = if ι a = g * ι b then (1 : k) else 0) →
      (∀ a : I t, a = e) → (∀ g, W t g = 1) →
      FiniteDimensional k (X t 0) → (∀ q, (q ≠ 0 → Subsingleton (X t q))) →
      (∀ i q, H i i q 1 = LinearMap.id) →
      (∀ i j l q f g, (eqv i j f → eqv j l g →
        H i l q (g * f) = (H j l q g).comp (H i j q f))) →
      ∀ q : ℤ,
        let C := X r q
        let U := fun i (x : X i q) (a : I i) => lin i r q (ev i a) x
        ∃ ρ : A →* Module.End k C,
          (∀ g, ρ g = H r r q (right g)) ∧
          (∀ i, Function.Injective (U i) ∧
            ∀ y : I i → C,
              (y ∈ Set.range (U i) ↔
                ∀ g a, (∑ b, W i g a b • ρ g (y b)) = y a)) ∧
          (∀ i j f, (eqv i j f → ∀ x a,
            U j (lin i j q f x) a = ∑ b, f a b • U i x b)) ∧
          (∃ N : Submodule k C,
            (∀ x, (x ∈ N ↔ ∀ g, ρ g x = x)) ∧
            Nonempty (X t q ≃ₗ[k] ↥N) ∧ FiniteDimensional k ↥N ∧
            (q ≠ 0 → N = ⊥)) ∧
          ∀ (Y : Type*) [AddCommGroup Y] [Module k Y] (σ : A →* Module.End k Y)
            (Z : ∀ i, X i q →ₗ[k] (I i → Y)),
            ((∀ i, Function.Injective (Z i) ∧
              ∀ y : I i → Y,
                (y ∈ Set.range (Z i) ↔
                  ∀ g a, (∑ b, W i g a b • σ g (y b)) = y a)) →
            (∀ i j f, (eqv i j f → ∀ x a,
              Z j (lin i j q f x) a = ∑ b, f a b • Z i x b)) →
            ∃! F : C ≃ₗ[k] Y, (∀ g x, F (ρ g x) = σ g (F x)) ∧
              ∀ i x a, F (U i x a) = Z i x a)) := by
  classical
  intro k A J _ _ _ _ I _ _ r t ι e W X _ _ H eqv right ev lin
  intro hreg heq htriv hdim hvan hone hcomp q C U
  let col : ∀ i, I i → Matrix (I i) (I r) k :=
    fun i b => Matrix.of (fun x z => W i (ι z) x b)
  have ht (g : A) (a b : I r) :
      right g a b = if ι a = ι b * g⁻¹ then (1 : k) else 0 := rfl
  have he (i : J) (b : I i) (x : I r) (y : I i) :
      ev i b x y = W i (ι x)⁻¹ b y := rfl
  have hm (i : J) (b : I i) (x : I i) (y : I r) :
      col i b x y = W i (ι y) x b := rfl
  have er (g : A) : eqv r r (right g) :=
    GerbeLegMatrices.commute ι (W r) right hreg ht g
  have ee (i : J) (b : I i) : eqv i r (ev i b) :=
    eval_intertwines ι (W r) hreg (W i) (ev i) (he i) b
  have ec (i : J) (b : I i) : eqv r i (col i b) :=
    column_intertwines ι (W r) hreg (W i) (col i) (hm i) b
  obtain ⟨h1, hmul⟩ := right_laws ι right ht
  let ρ : A →* Module.End k C :=
    { toFun := fun g => H r r q (right g)
      map_one' := by rw [h1]; exact hone r q
      map_mul' := by
        intro g h
        rw [hmul]
        exact hcomp r r r q (right h) (right g) (er h) (er g) }
  have hr (g : A) : ρ g = H r r q (right g) := rfl
  have nc : (Fintype.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let back (i : J) (y : I i → C) : X i q := ∑ b, H r i q (col i b) (y b)
  have split (i : J) (x : X i q) :
      back i (U i x) = (Fintype.card A : k) • x := by
    calc
      _ = (∑ b, H i i q (col i b * ev i b)) x := by
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro b _
        exact (DFunLike.congr_fun
          (hcomp i r i q (ev i b) (col i b) (ee i b) (ec i b)) x).symm
      _ = _ := by
        rw [← map_sum, sum_split ι (W i) (ev i) (col i) (he i) (hm i), map_smul, hone,
          LinearMap.smul_apply, LinearMap.id_apply]
  have inj (i : J) : Function.Injective (U i) := by
    intro x y hxy
    have h := congrArg (back i) hxy
    rw [split, split] at h
    exact (smul_right_injective _ nc) h
  have invariant (i : J) (x : X i q) (g : A) (a : I i) :
      (∑ b, W i g a b • ρ g (U i x b)) = U i x a := by
    calc
      _ = (∑ b, W i g a b • H i r q (right g * ev i b)) x := by
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro b _
        rw [LinearMap.smul_apply, hcomp i r r q _ _ (ee i b) (er g)]
        rfl
      _ = _ := by
        have h := congrArg (H i r q) (fixed_row ι right ht (W i) (ev i) (he i) g a)
        simp only [map_sum, map_smul] at h
        exact DFunLike.congr_fun h x
  have image (i : J) (y : I i → C) :
      (y ∈ Set.range (U i) ↔ ∀ g a, (∑ b, W i g a b • ρ g (y b)) = y a) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact invariant i x
    · intro hy
      refine ⟨(Fintype.card A : k)⁻¹ • back i y, ?_⟩
      funext a
      have key (b : I i) :
          H i r q (ev i a) (H r i q (col i b) (y b)) =
            ∑ g, W i g a b • ρ g (y b) := by
        calc
          _ = H r r q (ev i a * col i b) (y b) :=
            (DFunLike.congr_fun
              (hcomp r i r q (col i b) (ev i a) (ec i b) (ee i a)) (y b)).symm
          _ = _ := by
            rw [transfer ι right ht (W i) (ev i) (col i) (he i) (hm i) a b]
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hr]
      change H i r q (ev i a) ((Fintype.card A : k)⁻¹ •
        ∑ b, H r i q (col i b) (y b)) = y a
      rw [map_smul, map_sum]
      simp only [key]
      rw [Finset.sum_comm]
      simp only [hy, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ nc]
  have natural (i j : J) (f : Matrix (I j) (I i) k) (hf : eqv i j f)
      (x : X i q) (a : I j) :
      U j (lin i j q f x) a = ∑ b, f a b • U i x b := by
    calc
      _ = H i r q (ev j a * f) x :=
        (DFunLike.congr_fun (hcomp i j r q f (ev j a) hf (ee j a)) x).symm
      _ = _ := by
        rw [natural_row ι (W i) (ev i) (he i) (W j) (ev j) (he j) f hf a]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, U, lin]
  refine ⟨ρ, hr, fun i => ⟨inj i, image i⟩, natural, ?_, ?_⟩
  · let f : X t q →ₗ[k] C := H t r q (ev t e)
    have hf : Function.Injective f := by
      intro x y hxy
      apply inj t
      funext a
      rw [heq a]
      exact hxy
    have hfix (x : C) : (x ∈ LinearMap.range f ↔ ∀ g, ρ g x = x) := by
      constructor
      · rintro ⟨z, rfl⟩ g
        have h := invariant t z g e
        simpa [htriv, Matrix.one_apply, ite_smul] using h
      · intro hx
        have hmem : (fun _ : I t => x) ∈ Set.range (U t) := by
          apply (image t _).mpr
          intro g a
          simp [htriv, Matrix.one_apply, ite_smul, hx]
        obtain ⟨z, hz⟩ := hmem
        exact ⟨z, congrFun hz e⟩
    letI : FiniteDimensional k (X t q) := by
      by_cases hq : q = 0
      · subst q
        exact hdim
      · letI : Subsingleton (X t q) := hvan q hq
        exact FiniteDimensional.of_surjective (0 : k →ₗ[k] X t q)
          (fun x => ⟨0, Subsingleton.elim _ _⟩)
    let L := LinearEquiv.ofInjective f hf
    refine ⟨LinearMap.range f, hfix, ⟨L⟩,
      FiniteDimensional.of_surjective L.toLinearMap L.surjective, ?_⟩
    intro hq
    apply bot_unique
    rintro x ⟨z, rfl⟩
    rw [(hvan q hq).elim z 0, map_zero]
    exact Submodule.zero_mem _
  · intro Y _ _ σ Z hz hn
    obtain ⟨F, hF, hZ⟩ := from_regular ι (W r) hreg σ (Z r) (hz r)
    have matrix (g : A) : ev r (ι.symm g) = right g := by
      ext a b
      simp only [he, hreg, ht, Equiv.apply_symm_apply,
        eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    have coord (i : J) (x : X i q) (a : I i) : F (U i x a) = Z i x a := by
      rw [hF]
      change Z r (lin i r q (ev i a) x) (ι.symm 1) = Z i x a
      rw [hn i r (ev i a) (ee i a)]
      simp [he, Matrix.one_apply, ite_smul]
    have orbit (g : A) (x : C) : U r x (ι.symm g) = ρ g x := by
      change H r r q (ev r (ι.symm g)) x = ρ g x
      rw [matrix, hr]
    refine ⟨F, ⟨?_, coord⟩, ?_⟩
    · intro g x
      rw [← orbit g x, coord, hZ x (ι.symm g), Equiv.apply_symm_apply]
    · intro F' hF'
      apply LinearEquiv.ext
      intro x
      have hx : U r x (ι.symm 1) = x := by
        rw [orbit, map_one]
        rfl
      exact (congrArg F' hx.symm).trans ((hF'.2 r x (ι.symm 1)).trans (hF x).symm)
