import Mathlib

namespace WSjoin
open scoped Kronecker
noncomputable section
variable {X D E : Type} [Fintype X] [DecidableEq X] [Group D] [Group E] [Fintype D] [Fintype E]
    {a b : ℕ}

def pack : (Fin a → Matrix X (Fin b) ℂ) ≃ₗ[ℂ] Matrix X (Fin a × Fin b) ℂ where
  toFun F := Matrix.of fun x ij => F ij.1 x ij.2
  invFun F i := Matrix.of fun x j => F x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prodrep (α : D →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (β : E →* Matrix.GeneralLinearGroup (Fin b) ℂ) :
    D × E →* Matrix.GeneralLinearGroup (Fin a × Fin b) ℂ :=
  MonoidHom.toHomUnits ({
    toFun := fun u : D × E => (α u.1).val ⊗ₖ (β u.2).val
    map_one' := by simp
    map_mul' := by
      intro p q
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Matrix.mul_kronecker_mul]
  } : D × E →* Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ)
variable (ω : D × E →* Matrix.GeneralLinearGroup X ℂ)
    (α : D →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (β : E →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (F : Fin a → Matrix X (Fin b) ℂ)

omit [Fintype X] [DecidableEq X] [Fintype D] [Fintype E] in
theorem entries (g : D) (h : E) (x : X) (i : Fin a) (j : Fin b) :
    (pack F * (prodrep α β (g,h)).val) x (i,j) =
      ∑ k, (α g).val k i * (F k * (β h).val) x j := by
  change (pack F * ((α g).val ⊗ₖ (β h).val)) x (i,j) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.kronecker_apply]
  exact mul_left_comm _ _ _

omit [Fintype D] [Fintype E] in
theorem inter :
    ((∀ i h, (ω (1,h)).val * F i = F i * (β h).val) ∧
      (∀ g i, (ω (g,1)).val * F i = ∑ j, (α g).val j i • F j)) ↔
    ∀ u, (ω u).val * pack F = pack F * (prodrep α β u).val := by
  have he (u : D × E) (x : X) (i : Fin a) (j : Fin b) :
      ((ω u).val * pack F) x (i,j) = ((ω u).val * F i) x j := rfl
  constructor
  · rintro ⟨hr, hl⟩ ⟨g,h⟩
    apply Matrix.ext
    rintro x ⟨i,j⟩
    rw [he, entries, show (g,h) = (g,1) * (1,h) from by simp, map_mul, Units.val_mul,
      Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hl, Matrix.sum_mul, Matrix.sum_apply]
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · intro hu
    constructor
    · intro i h
      apply Matrix.ext
      intro x j
      have e := congrArg (fun M : Matrix X (Fin a × Fin b) ℂ => M x (i,j)) (hu (1,h))
      change ((ω (1,h)).val * pack F) x (i,j) = (pack F * (prodrep α β (1,h)).val) x (i,j) at e
      rw [he, entries] at e
      simpa [Matrix.one_apply] using e
    · intro g i
      apply Matrix.ext
      intro x j
      rw [Matrix.sum_apply]
      have e := congrArg (fun M : Matrix X (Fin a × Fin b) ℂ => M x (i,j)) (hu (g,1))
      change ((ω (g,1)).val * pack F) x (i,j) = (pack F * (prodrep α β (g,1)).val) x (i,j) at e
      rw [he, entries] at e
      simpa [Matrix.smul_apply, smul_eq_mul] using e
theorem dim (hm : ∀ (L' : Submodule ℂ (Matrix X (Fin a × Fin b) ℂ)),
    (∀ M, M ∈ L' ↔ ∀ u, (ω u).val * M = M * (prodrep α β u).val) →
    (Module.finrank ℂ L' : ℂ) * Fintype.card (D × E) =
      ∑ u, (ω u).val.trace * star (prodrep α β u).val.trace)
    (L : Submodule ℂ (Fin a → Matrix X (Fin b) ℂ))
    (hL : ∀ M, M ∈ L ↔ (∀ i h, (ω (1,h)).val * M i = M i * (β h).val) ∧
      (∀ g i, (ω (g,1)).val * M i = ∑ j, (α g).val j i • M j)) :
    (Module.finrank ℂ L : ℂ) * Fintype.card D * Fintype.card E =
      ∑ g, ∑ h, (ω (g,h)).val.trace * star (α g).val.trace * star (β h).val.trace := by
  have h := hm (L.map pack.toLinearMap) (by
    intro M
    obtain ⟨W, rfl⟩ := pack.surjective M
    rw [← inter, ← hL]
    constructor
    · rintro ⟨P, hp, he⟩
      exact pack.injective he ▸ hp
    · intro hw
      exact ⟨W, hw, rfl⟩)
  rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc, Fintype.sum_prod_type] at h
  rw [(pack.submoduleMap L).finrank_eq, h]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h' _
  change (ω (g,h')).val.trace * star ((α g).val ⊗ₖ (β h').val).trace = _
  rw [Matrix.trace_kronecker, star_mul]
  ring

end
end WSjoin


namespace WSavg
open Matrix

variable {X : Type} [Fintype X] {a b : ℕ}

def flip (F : Fin a → Matrix X (Fin b) ℂ) (j : Fin b) : Matrix X (Fin a) ℂ :=
  Matrix.of fun x i => F i x j

theorem flip_iff (A : Matrix X X ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (F : Fin a → Matrix X (Fin b) ℂ) :
    (∀ i, A * F i = F i * B) ↔
      (∀ j, A * flip F j = ∑ i, B i j • flip F i) := by
  constructor
  · intro h j
    apply Matrix.ext
    intro x i
    simpa only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      flip,Matrix.of_apply,mul_comm] using
      congrArg (fun M : Matrix X (Fin b) ℂ => M x j) (h i)
  · intro h i
    apply Matrix.ext
    intro x j
    simpa only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      flip,Matrix.of_apply,mul_comm] using
      congrArg (fun M : Matrix X (Fin a) ℂ => M x i) (h j)

theorem identity {D : Type} [Group D] [Fintype D] [DecidableEq X]
    (T : D → Matrix X X ℂ) (hm : ∀ g h, T (g*h) = T g * T h)
    (ht : ∀ g, (T g).conjTranspose * T g = 1)
    (α : D →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ha : ∀ g, (α g).val.conjTranspose * (α g).val = 1) :
    let avg := fun A : Matrix X (Fin a) ℂ =>
      (Fintype.card D : ℂ)⁻¹ • ∑ g, T g * A * (α g).val.conjTranspose
    ∀ A B, (avg A * (avg B).conjTranspose).trace =
      (Fintype.card D : ℂ)⁻¹ * ∑ g, (T g * A * (α g).val.conjTranspose * B.conjTranspose).trace := by
  intro avg A B
  have hfix (g : D) : T g * avg A * (α g).val.conjTranspose = avg A := by
    unfold avg
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    apply congrArg (fun M : Matrix X (Fin a) ℂ => (Fintype.card D : ℂ)⁻¹ • M)
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft g) (fun h => T h * A * (α h).val.conjTranspose))
    apply Finset.sum_congr rfl
    intro h _
    change _ = T (g*h) * A * (α (g*h)).val.conjTranspose
    rw [hm,map_mul,Units.val_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcov (g : D) : avg A * (α g).val = T g * avg A := by
    calc
      _ = (T g * avg A * (α g).val.conjTranspose) * (α g).val := by rw [hfix]
      _ = _ := by rw [Matrix.mul_assoc,ha,Matrix.mul_one]
  have htr (g : D) : (avg A * (T g * B * (α g).val.conjTranspose).conjTranspose).trace =
      (avg A * B.conjTranspose).trace := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc,hcov,Matrix.trace_mul_cycle',← Matrix.mul_assoc,
      ← Matrix.mul_assoc,ht,Matrix.one_mul]
  calc
    _ = (avg A * B.conjTranspose).trace := by
      have hb : avg B = (Fintype.card D : ℂ)⁻¹ • ∑ g, T g * B * (α g).val.conjTranspose := rfl
      rw [hb,Matrix.conjTranspose_smul,star_inv₀,star_natCast,Matrix.conjTranspose_sum,
        Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul]
      simp only [htr, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
    _ = _ := by
      unfold avg
      rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.sum_mul,Matrix.trace_sum]

theorem both {X D E : Type} [Fintype X] [DecidableEq X] [Group D] [Group E]
    [Fintype D] [Fintype E] (ω : D × E →* Matrix.GeneralLinearGroup X ℂ) :
    let T := fun g h => (ω (g,h)).val
    (∀ g h, (T g h).conjTranspose * T g h = 1) →
    ∀ (a b : ℕ) (α : D →* Matrix.GeneralLinearGroup (Fin a) ℂ)
      (β : E →* Matrix.GeneralLinearGroup (Fin b) ℂ),
    (∀ g, (α g).val.conjTranspose * (α g).val = 1) →
    let avg := fun A : Matrix X (Fin a) ℂ =>
      (Fintype.card D : ℂ)⁻¹ • ∑ g, T g 1 * A * (α g).val.conjTranspose
    (∀ A B, (avg A * (avg B).conjTranspose).trace =
      (Fintype.card D : ℂ)⁻¹ * ∑ g, (T g 1 * A * (α g).val.conjTranspose * B.conjTranspose).trace) ∧
    ∀ (L : Submodule ℂ (Fin a → Matrix X (Fin b) ℂ))
      (R : Submodule ℂ (Fin b → Matrix X (Fin a) ℂ)),
    (∀ F, F ∈ L ↔ (∀ i h, T 1 h * F i = F i * (β h).val) ∧
      (∀ g i, T g 1 * F i = ∑ j, (α g).val j i • F j)) →
    (∀ F, F ∈ R ↔ (∀ j g, T g 1 * F j = F j * (α g).val) ∧
      (∀ h j, T 1 h * F j = ∑ i, (β h).val i j • F i)) →
    (∃ e : L ≃ₗ[ℂ] R, ∀ F i j x, (e F).val j x i = F.val i x j) := by
  intro T ht a b α β ha avg
  have hm (g h : D) : T (g*h) 1 = T g 1 * T h 1 := by
    have e : (g*h, (1 : E)) = (g,1) * (h,1) := by simp
    unfold T
    rw [e,map_mul]
    rfl
  refine ⟨identity (fun g => T g 1) hm (fun g => ht g 1) α ha, ?_⟩
  intro L R hL hR
  have hl (F : L) : flip F.val ∈ R := by
    obtain ⟨h₁,h₂⟩ := (hL F.val).mp F.property
    apply (hR _).mpr
    exact ⟨fun j g => (flip_iff (T g 1) (α g).val (flip F.val)).mpr (h₂ g) j,
      fun h => (flip_iff (T 1 h) (β h).val F.val).mp (fun i => h₁ i h)⟩
  have hr (F : R) : flip F.val ∈ L := by
    obtain ⟨h₁,h₂⟩ := (hR F.val).mp F.property
    apply (hL _).mpr
    exact ⟨fun i h => (flip_iff (T 1 h) (β h).val (flip F.val)).mpr (h₂ h) i,
      fun g => (flip_iff (T g 1) (α g).val F.val).mp (fun j => h₁ j g)⟩
  let e : L ≃ₗ[ℂ] R := {
    toFun := fun F => ⟨flip F.val,hl F⟩
    invFun := fun F => ⟨flip F.val,hr F⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact ⟨e,fun _ _ _ _ => rfl⟩

end WSavg

namespace WSmult
open Matrix Representation
open scoped ComplexOrder
noncomputable section

theorem invTrace {G Y : Type} [Group G] [Fintype G] [Fintype Y] [DecidableEq Y]
    (α : G →* Matrix.GeneralLinearGroup Y ℂ) (g : G) :
    (α g⁻¹).val.trace = star (α g).val.trace := by
  let A (h : G) := (α h).val
  have hm (u v : G) : A (u * v) = A u * A v := by
    unfold A
    rw [map_mul]
    rfl
  have hi : A g * A g⁻¹ = 1 := by
    rw [← hm, mul_inv_cancel]
    unfold A
    rw [map_one]
    rfl
  let B := ∑ h : G, (A h)ᴴ * A h
  have hp : B.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro h _
    exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr
      (α h).isUnit)
  have hconj : (A g)ᴴ * B * A g = B := by
    unfold B
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun h : G => (A h)ᴴ * A h))
    apply Finset.sum_congr rfl
    intro h _
    change _ = (A (h*g))ᴴ * A (h*g)
    rw [hm, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  have hinter : B * A g⁻¹ = (A g)ᴴ * B := by
    calc
      B * A g⁻¹ = (A g)ᴴ * B * A g * A g⁻¹ :=
        congrArg (fun M => M * A g⁻¹) hconj.symm
      _ = _ := by rw [mul_assoc, hi, mul_one]
  obtain ⟨C, hC⟩ := hp.isUnit
  have hl : (C⁻¹).val * B = 1 := by rw [← hC]; exact C.inv_val
  have hr : B * (C⁻¹).val = 1 := by rw [← hC]; exact C.val_inv
  change (A g⁻¹).trace = star (A g).trace
  calc
    (A g⁻¹).trace = ((C⁻¹).val * (B * A g⁻¹)).trace := by rw [← mul_assoc, hl, one_mul]
    _ = star (A g).trace := by
      rw [hinter, trace_mul_comm, mul_assoc, hr, mul_one, trace_conjTranspose]

def rep {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ω : G →* Matrix.GeneralLinearGroup X ℂ) : Representation ℂ G (X → ℂ) where
  toFun g := Matrix.toLin' (ω g).val
  map_one' := by
    rw [map_one]
    exact Matrix.toLin'_one
  map_mul' g h := by
    rw [map_mul]
    exact Matrix.toLin'_mul _ _

theorem repChar {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ω : G →* Matrix.GeneralLinearGroup X ℂ) (g : G) :
    (rep ω).character g = (ω g).val.trace :=
  Matrix.trace_toLin'_eq _

theorem mult {G X Y : Type} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ω : G →* Matrix.GeneralLinearGroup X ℂ)
    (α : G →* Matrix.GeneralLinearGroup Y ℂ) (L : Submodule ℂ (Matrix X Y ℂ))
    (hL : ∀ F, F ∈ L ↔ ∀ g, (ω g).val * F = F * (α g).val) :
    (Module.finrank ℂ L : ℂ) * Fintype.card G =
      ∑ g, (ω g).val.trace * star (α g).val.trace := by
  let φ : L →ₗ[ℂ] IntertwiningMap (rep α) (rep ω) :=
    { toFun := fun F => ⟨Matrix.toLin' F.val, by
        intro g
        change Matrix.toLin' F.val ∘ₗ Matrix.toLin' (α g).val =
          Matrix.toLin' (ω g).val ∘ₗ Matrix.toLin' F.val
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, (hL _).mp F.property g]⟩
      map_add' := by
        intro F H
        apply IntertwiningMap.toLinearMap_injective
        exact map_add Matrix.toLin' F.val H.val
      map_smul' := by
        intro c F
        apply IntertwiningMap.toLinearMap_injective
        exact map_smul Matrix.toLin' c F.val }
  have hi : Function.Injective φ := by
    intro A B he
    apply Subtype.ext
    apply Matrix.toLin'.injective
    exact congrArg (fun t : IntertwiningMap (rep α) (rep ω) => t.toLinearMap) he
  have hs : Function.Surjective φ := by
    intro F
    obtain ⟨A, hA⟩ := Matrix.toLin'.surjective F.toLinearMap
    have hmem : A ∈ L := by
      apply (hL A).mpr
      intro g
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hA]
      exact (F.isIntertwining' g).symm
    exact ⟨⟨A, hmem⟩, IntertwiningMap.toLinearMap_injective _ _ hA⟩
  let e := LinearEquiv.ofBijective φ ⟨hi, hs⟩
  have hn : (Nat.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  let _ := invertibleOfNonzero hn
  have he := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (rep α) (rep ω)
  simp only [repChar, invTrace] at he
  rw [e.finrank_eq, Fintype.card_eq_nat_card, ← he, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

end
end WSmult

namespace WSfixed
open Finset
noncomputable section
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {n m : ℕ}

private abbrev Space (k : Type) (n m : ℕ) := Matrix (Fin n) (Fin m) k
private abbrev Phase (k : Type) (n m : ℕ) := Space k n m × Space k n m
private def dot (x y : Space k n m) := ∑ i, ∑ j, x i j * y i j
private def symp (u v : Phase k n m) := dot u.1 v.2 - dot u.2 v.1
private def weyl (n m : ℕ) (ψ : k → ℂ) (u : Phase k n m) :
    Matrix (Space k n m) (Space k n m) ℂ := Matrix.of fun x y =>
  if y = x + u.1 then ψ (dot x u.2 + dot u.1 u.2 / 2) else 0

omit [Fintype k] [DecidableEq k] in
private theorem dotSym (x y : Space k n m) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype k] [DecidableEq k] in
private theorem dotPlus (x y z : Space k n m) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Matrix.add_apply, add_mul, sum_add_distrib]

omit [Fintype k] [DecidableEq k] in
private theorem dotPlusRight (x y z : Space k n m) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Matrix.add_apply, mul_add, sum_add_distrib]

omit [Fintype k] [DecidableEq k] in
private theorem dotNegRight (x y : Space k n m) : dot x (-y) = -dot x y := by
  simp only [dot, Matrix.neg_apply, mul_neg, sum_neg_distrib]

omit [Fintype k] [DecidableEq k] in
private theorem dotZero (x : Space k n m) : dot 0 x = 0 := by
  simp [dot]

omit [Fintype k] [DecidableEq k] in
private theorem dotZeroRight (x : Space k n m) : dot x 0 = 0 := by
  simp [dot]


private theorem weylOrth (ψ : k → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∃ u, ψ u ≠ 1) (x : Space k n m) :
    (∑ y, ψ (dot x y)) = if x = 0 then (Fintype.card (Space k n m) : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, dotZero, h0]
  rw [ite_eq_right hx]
  have hi : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext h)
  obtain ⟨i, j, hi⟩ := hi
  obtain ⟨u, hu⟩ := hn
  let t : Space k n m := Matrix.single i j (u / x i j)
  have ht : dot x t = u := by
    unfold dot
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single j]
      · rw [show t i j = u / x i j from Matrix.single_apply_same i j _, mul_div_cancel₀ _ hi]
      · intro b hb
        simp [t, Ne.symm hb]
    · intro a ha'
      simp [t, Ne.symm ha']
  have hs := Equiv.sum_comp (Equiv.addRight t) (fun y => ψ (dot x y))
  change (∑ y, ψ (dot x (y+t))) = ∑ y, ψ (dot x y) at hs
  simp only [dotPlusRight, ht, ha, ← sum_mul] at hs
  by_contra hne
  exact hu (mul_left_cancel₀ hne (hs.trans (mul_one _).symm))

omit [Fintype k] in
private theorem weylZero (n m : ℕ) (ψ : k → ℂ) (h0 : ψ 0 = 1) : weyl n m ψ 0 = 1 := by
  ext x y
  simp only [weyl, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, dotZeroRight, zero_div, add_zero, h0, Matrix.one_apply]
  simp only [eq_comm]

private theorem weylProduct (hp : (2 : k) ≠ 0) (ψ : k → ℂ)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (u v : Phase k n m) :
    weyl n m ψ u * weyl n m ψ v = ψ (symp u v / 2) • weyl n m ψ (u+v) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x+u.1)]
  · simp only [weyl, Matrix.of_apply, ite_true, Matrix.smul_apply, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, add_assoc x u.1 v.1]
    by_cases hy : y = x + (u.1+v.1)
    · rw [ite_eq_left hy, ite_eq_left hy, ← ha, ← ha]
      congr 1
      simp only [symp, dotPlus, dotPlusRight, dotSym v.1 u.2]
      field_simp
      ring
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero]
  · intro z hz
    simp [weyl, hz]

private theorem weylTraceAway (ψ : k → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∃ u, ψ u ≠ 1)
    (u : Phase k n m) (hu : u ≠ 0) : (weyl n m ψ u).trace = 0 := by
  rw [Matrix.trace]
  by_cases h : u.1 = 0
  · have hd : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    have ho := weylOrth ψ h0 ha hn u.2
    rw [ite_eq_right hd] at ho
    rw [← ho]
    apply sum_congr rfl
    intro x _
    simp only [Matrix.diag_apply, weyl, Matrix.of_apply, h, dotZero, zero_div, add_zero,
      ite_true, dotSym x u.2]
  · apply sum_eq_zero
    intro x _
    have hx : x ≠ x + u.1 := fun e => h (add_left_cancel (e.symm.trans (add_zero x).symm))
    simp only [Matrix.diag_apply, weyl, Matrix.of_apply, ite_eq_right hx]

private theorem weylBasis (hp : (2 : k) ≠ 0) (n m : ℕ) (ψ : k → ℂ)
    (h0 : ψ 0 = 1) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∃ u, ψ u ≠ 1) :
    ∃ b : Module.Basis (Phase k n m) ℂ (Matrix (Space k n m) (Space k n m) ℂ),
      ∀ u, b u = weyl n m ψ u := by
  have li : LinearIndependent ℂ (weyl n m ψ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun A => Matrix.trace (A * weyl n m ψ (-i))) hg
    rw [sum_mul, Matrix.trace_sum, zero_mul, Matrix.trace_zero,
      Fintype.sum_eq_single i] at h
    · have hsym : symp i (-i) = 0 := by
        simp only [symp, Prod.fst_neg, Prod.snd_neg, dotNegRight, dotSym i.1 i.2, sub_self]
      rw [Matrix.smul_mul, weylProduct hp ψ ha, hsym, zero_div, h0, add_neg_cancel, one_smul, weylZero n m ψ h0, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    · intro u hu
      have he : u + -i ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hu
      rw [Matrix.smul_mul, weylProduct hp ψ ha, Matrix.trace_smul, Matrix.trace_smul,
        weylTraceAway ψ h0 ha hn _ he, smul_zero, smul_zero]
  have hcard : Fintype.card (Phase k n m) =
      Module.finrank ℂ (Matrix (Space k n m) (Space k n m) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    exact Fintype.card_prod _ _
  exact ⟨Module.Basis.mk li (ge_of_eq (li.span_eq_top_of_card_eq_finrank hcard)),
    fun i => Module.Basis.mk_apply _ _ i⟩


private def unpack (k : Type) (n m : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin m) k ≃ Phase k n m where
  toFun v := (v.submatrix Sum.inl id, v.submatrix Sum.inr id)
  invFun p := Matrix.of (fun i j => Sum.elim (fun a => p.1 a j) (fun b => p.2 b j) i)
  left_inv v := by ext i j; cases i <;> rfl
  right_inv p := by rfl

private theorem fullBasis (hp : (2 : k) ≠ 0) (n m : ℕ) (ψ : k → ℂ)
    (h0 : ψ 0 = 1) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∃ u, ψ u ≠ 1) :
    ∃ b : Module.Basis (Matrix (Fin n ⊕ Fin n) (Fin m) k) ℂ
      (Matrix (Space k n m) (Space k n m) ℂ),
      ∀ u, b u = weyl n m ψ (unpack k n m u) := by
  obtain ⟨b,hb⟩ := weylBasis hp n m ψ h0 ha hn
  refine ⟨b.reindex (unpack k n m).symm, fun u => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hb _

section
variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

private theorem stdCoord (A : Matrix X X ℂ) (i j : X) :
    (Matrix.stdBasis ℂ X X).repr A (i,j) = A i j := by
  have h := congrArg (fun B : Matrix X X ℂ => B i j) ((Matrix.stdBasis ℂ X X).sum_repr A)
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.stdBasis_eq_single,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul] at h
  simpa [ite_and] using h

private def sandwich (A B : Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := A * M * B
  map_add' M N := by rw [mul_add, add_mul]
  map_smul' c M := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private theorem sandwichTrace (A B : Matrix X X ℂ) :
    LinearMap.trace ℂ _ (sandwich A B) = A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ X X), Matrix.trace,
    Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, stdCoord, Matrix.stdBasis_eq_single]
  change (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j
  rw [Matrix.mul_apply, Fintype.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro l hl
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]

private theorem countFixed (b : Module.Basis V ℂ (Matrix X X ℂ))
    (a : V → V) (T : Matrix X X ℂ)
    (hint : ∀ v, T * b v = b (a v) * T) (hu : T.conjTranspose * T = 1) :
    T.trace * star T.trace = (Fintype.card {v : V // a v = v} : ℂ) := by
  have he (v : V) : sandwich T T.conjTranspose (b v) = b (a v) := by
    change T * b v * T.conjTranspose = _
    rw [hint, mul_assoc, mul_eq_one_comm.mp hu, mul_one]
  rw [← Matrix.trace_conjTranspose, ← sandwichTrace, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace, Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, he, Module.Basis.repr_self_apply]

end

theorem fixed : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], (2 : k) ≠ 0 →
    ∀ (n m : ℕ) (ψ : k → ℂ), ψ 0 = 1 → (∀ u v, ψ (u+v) = ψ u * ψ v) → (∃ u, ψ u ≠ 1) →
    let N := Fin n
    let M := Fin m
    let I := N ⊕ N
    let X := Matrix N M k
    let V := Matrix I M k
    let J : Matrix I I k := Matrix.fromBlocks 0 1 (-1) 0
    let dot := fun x y : X => ∑ i, ∑ j, x i j * y i j
    let W : V → Matrix X X ℂ := fun v =>
      let u := v.submatrix Sum.inl id
      let w := v.submatrix Sum.inr id
      Matrix.of fun x y => if y = x + u then ψ (dot x w + dot u w / 2) else 0
    ∀ (D E : Type) [Group D] [Group E] [Fintype D] [Fintype E]
      (s : D →* Matrix.GeneralLinearGroup I k) (o : E →* Matrix.GeneralLinearGroup M k)
      (ω : D × E →* Matrix.GeneralLinearGroup X ℂ),
    (∀ g, (s g).val.transpose * J * (s g).val = J) →
    (∀ h, (o h).val.transpose * (o h).val = 1) →
    let act := fun (g : D) (h : E) (v : V) => (s g).val * v * (o h).val.transpose
    let T := fun g h => (ω (g,h)).val
    (∀ g h v, T g h * W v = W (act g h v) * T g h) →
    (∀ g h, (T g h).conjTranspose * T g h = 1) →
    (∀ g h, (T g h).trace * star (T g h).trace =
      (Fintype.card {v : V // act g h v = v} : ℂ)) := by
  intro k _ _ _ hp n m ψ h0 ha hn N M I X V J dot W D E _ _ _ _ s o ω _ _ act T hint hu g h
  obtain ⟨b,hb⟩ := fullBasis hp n m ψ h0 ha hn
  have he (v : V) : b v = W v := hb v
  refine countFixed b (act g h) (T g h) ?_ (hu g h)
  intro v
  rw [he, he]
  exact hint g h v

end
end WSfixed

theorem Conjectures.Liuxiv.WeilSeesawMultiplicity : (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], (2 : k) ≠ 0 →
    ∀ (n m : ℕ) (ψ : k → ℂ), ψ 0 = 1 → (∀ u v, ψ (u+v) = ψ u * ψ v) → (∃ u, ψ u ≠ 1) →
    let N := Fin n
    let M := Fin m
    let I := N ⊕ N
    let X := Matrix N M k
    let V := Matrix I M k
    let J : Matrix I I k := Matrix.fromBlocks 0 1 (-1) 0
    let dot := fun x y : X => ∑ i, ∑ j, x i j * y i j
    let W : V → Matrix X X ℂ := fun v =>
      let u := v.submatrix Sum.inl id
      let w := v.submatrix Sum.inr id
      Matrix.of fun x y => if y = x + u then ψ (dot x w + dot u w / 2) else 0
    ∀ (D E : Type) [Group D] [Group E] [Fintype D] [Fintype E]
      (s : D →* Matrix.GeneralLinearGroup I k) (o : E →* Matrix.GeneralLinearGroup M k)
      (ω : D × E →* Matrix.GeneralLinearGroup X ℂ),
    (∀ g, (s g).val.transpose * J * (s g).val = J) →
    (∀ h, (o h).val.transpose * (o h).val = 1) →
    let act := fun (g : D) (h : E) (v : V) => (s g).val * v * (o h).val.transpose
    let T := fun g h => (ω (g,h)).val
    (∀ g h v, T g h * W v = W (act g h v) * T g h) →
    (∀ g h, (T g h).conjTranspose * T g h = 1) →
    (∀ g h, (T g h).trace * star (T g h).trace =
      (Fintype.card {v : V // act g h v = v} : ℂ)) ∧
    ∀ (a b : ℕ) (α : D →* Matrix.GeneralLinearGroup (Fin a) ℂ)
      (β : E →* Matrix.GeneralLinearGroup (Fin b) ℂ),
    (∀ g, (α g).val.conjTranspose * (α g).val = 1) →
    let avg := fun A : Matrix X (Fin a) ℂ =>
      (Fintype.card D : ℂ)⁻¹ • ∑ g, T g 1 * A * (α g).val.conjTranspose
    (∀ A B, (avg A * (avg B).conjTranspose).trace =
      (Fintype.card D : ℂ)⁻¹ * ∑ g, (T g 1 * A * (α g).val.conjTranspose * B.conjTranspose).trace) ∧
    ∀ (L : Submodule ℂ (Fin a → Matrix X (Fin b) ℂ))
      (R : Submodule ℂ (Fin b → Matrix X (Fin a) ℂ)),
    (∀ F, F ∈ L ↔ (∀ i h, T 1 h * F i = F i * (β h).val) ∧
      (∀ g i, T g 1 * F i = ∑ j, (α g).val j i • F j)) →
    (∀ F, F ∈ R ↔ (∀ j g, T g 1 * F j = F j * (α g).val) ∧
      (∀ h j, T 1 h * F j = ∑ i, (β h).val i j • F i)) →
    (∃ e : L ≃ₗ[ℂ] R, ∀ F i j x, (e F).val j x i = F.val i x j) ∧
      (Module.finrank ℂ L : ℂ) * Fintype.card D * Fintype.card E =
        ∑ g, ∑ h, (T g h).trace * star (α g).val.trace * star (β h).val.trace) := by
  intro k _ _ _ hp n m ψ h0 ha hn N M I X V J dot W D E _ _ _ _ s o ω hs ho act T hw ht
  refine ⟨WSfixed.fixed k hp n m ψ h0 ha hn D E s o ω hs ho hw ht, ?_⟩
  intro a b α β hu avg
  obtain ⟨havg, he⟩ := WSavg.both ω ht a b α β hu
  refine ⟨havg, ?_⟩
  intro L R hL hR
  exact ⟨he L R hL hR,
    WSjoin.dim ω α β (WSmult.mult ω (WSjoin.prodrep α β)) L hL⟩

