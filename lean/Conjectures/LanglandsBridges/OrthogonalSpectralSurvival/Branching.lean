import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Tensor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Embedding

/- 限制到较小的对称群。由杨算子的非零平移在余下位置直接截取行和列两组算子，并重标张量位置。 -/

section
noncomputable section
namespace OS
open Equiv
abbrev S (n : ℕ) := Perm (Fin n)
abbrev Mat (E : Type) (L : ℕ) := Matrix (Fin L) (Fin L) E

variable {E : Type} [Field E] {n L d r : ℕ}
def Irr (Z : S n →* Mat E L) : Prop :=
  0 < L ∧ ∀ U : Submodule E (Fin L → E),
    (∀ g : S n, ∀ v ∈ U, (Z g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤
def Mult (Z : S n →* Mat E L) (B : S n → Mat E d) : ℕ :=
  Module.finrank E (Submodule.span E
    {F : Matrix (Fin d) (Fin L) E | ∀ g, B g * F = F * Z g})
def symmAlt {A : Type} [Fintype A] [DecidableEq A]
    (R : Perm A → Mat E L) (a : A → Fin r) (b : A → ℕ) : Mat E L :=
  (∑ s ∈ OW.blocks a, R s) * (∑ t ∈ OW.blocks b, OW.sgn E t • R t)
def young {l : Fin r → ℕ} (e : OW.Box l ≃ Fin n) (R : S n → Mat E L) : Mat E L :=
  symmAlt (fun s => R (e.permCongr s)) (fun x => x.1) (fun x => x.2.val)
def extendsPerm {m n : ℕ} (h : S m) (g : S n) : Prop :=
  (∀ (i : Fin m) (k : Fin n), i.val = k.val → (h i).val = (g k).val) ∧
  (∀ k : Fin n, m ≤ k.val → g k = k)
end OS
end
end

section
namespace OS

/-- A nonzero map out of an irreducible representation detects some
translate of any given nonzero operator. -/
theorem detect_translate {E : Type} [Field E] {n d L : ℕ} (Z : S n →* Mat E L)
    (hir : Irr Z) (F : Matrix (Fin d) (Fin L) E) (hf : F ≠ 0) (Y : Mat E L)
    (hy : Y ≠ 0) : ∃ g, F * Z g * Y ≠ 0 := by
  let U : Submodule E (Fin L → E) :=
    ⟨⟨⟨{v | ∀ g, (F * Z g).mulVec v = 0}, by
        intro x y hx hy g
        rw [Matrix.mulVec_add, hx g, hy g, add_zero]⟩,
      fun _ => Matrix.mulVec_zero _⟩, by
      intro a x hx g
      rw [Matrix.mulVec_smul, hx g, smul_zero]⟩
  have hu (g : S n) (v : Fin L → E) (hv : v ∈ U) : (Z g).mulVec v ∈ U := by
    intro h
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← map_mul]
    exact hv (h*g)
  have hbot : U = ⊥ := by
    rcases hir.2 U hu with h | h
    · exact h
    · exfalso
      apply hf
      ext i j
      have hv : Pi.single j 1 ∈ U := by rw [h]; exact Submodule.mem_top
      have hv' := hv 1
      rw [map_one, Matrix.mul_one, Matrix.mulVec_single_one] at hv'
      exact congrFun hv' i
  by_contra! hz
  apply hy
  ext i j
  have hv : Y.mulVec (Pi.single j 1) ∈ U := by
    intro g
    rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  rw [hbot, Submodule.mem_bot, Matrix.mulVec_single_one] at hv
  exact congrFun hv i

end OS
end

section
noncomputable section
namespace OS

open Equiv Finset

variable {E A J : Type} [Field E] [Fintype A] [DecidableEq A] {m n L d : ℕ}

/-- The labels seen on the first m letters after transporting the diagram. -/
def branchLabels (hm : m ≤ n) (e : A ≃ Fin n) (g : S n) (a : A → J) (i : Fin m) : J :=
  a ((e.trans g).symm (Fin.castLE hm i))

theorem lift_block (E : Type) [Field E] (hm : m ≤ n) (e : A ≃ Fin n) (g : S n)
    (a : A → J) (h : S m) (hh : h ∈ OW.blocks (branchLabels hm e g a)) :
    ∃ s ∈ OW.blocks a, OW.sgn E s = OW.sgn E h ∧
      extendsPerm h ((e.trans g).permCongr s) := by
  let f := Fin.castLEEmb hm
  let v := h.viaFintypeEmbedding f
  let u := e.trans g
  let s := u.symm.permCongr v
  have hv (i : Fin m) : v (f i) = f (h i) := h.viaFintypeEmbedding_apply_image f i
  have hout (x : Fin n) (hx : x ∉ Set.range f) : v x = x :=
    h.viaFintypeEmbedding_apply_notMem_range f hx
  have hu : u.permCongr s = v := by ext x; simp [s]
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [OW.mem_blocks] at hh ⊢
    intro x
    have hs : s x = u.symm (v (u x)) := rfl
    rw [hs]
    by_cases hx : u x ∈ Set.range f
    · obtain ⟨i, hi⟩ := hx
      rw [← hi, hv]
      have ht : a (u.symm (f (h i))) = a (u.symm (f i)) := hh i
      rw [ht, hi, u.symm_apply_apply]
    · rw [hout _ hx, u.symm_apply_apply]
  · simp only [s, v, OW.sgn, Perm.sign_permCongr, Perm.viaFintypeEmbedding, Perm.sign_extendDomain]
  · change extendsPerm h (u.permCongr s)
    rw [hu]
    constructor
    · intro i k hik
      have hfk : f i = k := Fin.ext hik
      rw [← hfk, hv]
      rfl
    · intro k hk
      refine hout _ ?_
      rintro ⟨i, rfl⟩
      exact (not_lt.mpr hk) i.isLt

theorem branch_move (hm : m ≤ n) (e : A ≃ Fin n) (g : S n)
    (Z : S n →* Mat E L) (R : S m →* Mat E d) (F : Matrix (Fin d) (Fin L) E)
    (hi : ∀ (u : S n) (v : S m), extendsPerm v u → R v * F = F * Z u)
    (a : A → J) {h : S m} (hh : h ∈ OW.blocks (branchLabels hm e g a)) :
    ∃ s ∈ OW.blocks a, OW.sgn E s = OW.sgn E h ∧
      R h * (F * Z g) = F * Z g * Z (e.permCongr s) := by
  obtain ⟨s, hs, hsign, hext⟩ := lift_block E hm e g a h hh
  have he : (e.trans g).permCongr s * g = g * e.permCongr s := by
    ext x
    simp
  refine ⟨s, hs, hsign, ?_⟩
  rw [← Matrix.mul_assoc, hi _ h hext, Matrix.mul_assoc, ← map_mul, he, map_mul, Matrix.mul_assoc]

def branchRow (e : A ≃ Fin n) (Z : S n →* Mat E L) (a : A → J) : Mat E L :=
  ∑ s ∈ OW.blocks a, Z (e.permCongr s)

def branchCol (e : A ≃ Fin n) (Z : S n →* Mat E L) (a : A → J) : Mat E L :=
  ∑ s ∈ OW.blocks a, OW.sgn E s • Z (e.permCongr s)

theorem branchRow_act (e : A ≃ Fin n) (Z : S n →* Mat E L)
    (a : A → J) {s : Perm A} (h : s ∈ OW.blocks a) :
    Z (e.permCongr s) * branchRow e Z a = branchRow e Z a := by
  rw [branchRow, Matrix.mul_sum]
  refine sum_bij' (fun t _ => s * t) (fun t _ => s⁻¹ * t)
    (fun _ ht => OW.blocks_mul h ht) (fun _ ht => OW.blocks_mul (OW.blocks_inv h) ht)
    (fun t _ => inv_mul_cancel_left s t) (fun t _ => mul_inv_cancel_left s t) ?_
  intro t _
  rw [e.permCongr_mul, map_mul]

theorem branchCol_act (e : A ≃ Fin n) (Z : S n →* Mat E L)
    (a : A → J) {s : Perm A} (h : s ∈ OW.blocks a) :
    Z (e.permCongr s) * branchCol e Z a = OW.sgn E s • branchCol e Z a := by
  rw [branchCol, Matrix.mul_sum, Finset.smul_sum]
  refine sum_bij' (fun t _ => s * t) (fun t _ => s⁻¹ * t)
    (fun _ ht => OW.blocks_mul h ht) (fun _ ht => OW.blocks_mul (OW.blocks_inv h) ht)
    (fun t _ => inv_mul_cancel_left s t) (fun t _ => mul_inv_cancel_left s t) ?_
  intro t _
  rw [Matrix.mul_smul, smul_smul, e.permCongr_mul, map_mul, OW.sgn_mul,
    ← mul_assoc, OW.sgn_sq, one_mul]

end OS
end
end

section
namespace OS

open Equiv Finset

variable {E A J : Type} [Field E] [Fintype A] [DecidableEq A]
    {m n L d r M : ℕ}

theorem block_card_ne_zero (E : Type) [Field E] [CharZero E] (a : A → J) :
    ((OW.blocks a).card : E) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, OW.blocks_one a⟩).ne'

theorem branchRow_preserves (hm : m ≤ n) (e : A ≃ Fin n) (g : S n)
    (Z : S n →* Mat E L) (R : S m →* Mat E d) (F : Matrix (Fin d) (Fin L) E)
    (hi : ∀ (u : S n) (v : S m), extendsPerm v u → R v * F = F * Z u)
    (a : A → J) (B : Mat E L) :
    (∑ s ∈ OW.blocks (branchLabels hm e g a), R s) * (F * Z g * (branchRow e Z a * B)) =
      ((OW.blocks (branchLabels hm e g a)).card : E) • (F * Z g * (branchRow e Z a * B)) := by
  rw [Matrix.sum_mul, Nat.cast_smul_eq_nsmul, ← sum_const]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨s, hs, _, he⟩ := branch_move hm e g Z R F hi a hh
  rw [← Matrix.mul_assoc, he, Matrix.mul_assoc (F * Z g), ← Matrix.mul_assoc (Z _),
    branchRow_act e Z a hs]

theorem branchCol_preserves (hm : m ≤ n) (e : A ≃ Fin n) (g : S n)
    (Z : S n →* Mat E L) (R : S m →* Mat E d) (F : Matrix (Fin d) (Fin L) E)
    (hi : ∀ (u : S n) (v : S m), extendsPerm v u → R v * F = F * Z u)
    (b : A → J) :
    (∑ t ∈ OW.blocks (branchLabels hm e g b), OW.sgn E t • R t) * (F * Z g * branchCol e Z b) =
      ((OW.blocks (branchLabels hm e g b)).card : E) • (F * Z g * branchCol e Z b) := by
  rw [Matrix.sum_mul, Nat.cast_smul_eq_nsmul, ← sum_const]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨s, hs, hsign, he⟩ := branch_move hm e g Z R F hi b hh
  rw [Matrix.smul_mul, ← Matrix.mul_assoc, he, Matrix.mul_assoc (F * Z g),
    branchCol_act e Z b hs, hsign, Matrix.mul_smul, smul_smul, OW.sgn_sq, one_smul]

/-- A translated Young operator is detected by the restricted representation.
First transport the rows, then select a single row permutation and transport
the columns along that new translate. -/
theorem restrict_detect [CharZero E] {l : Fin r → ℕ}
    (hm : m ≤ n) (hl : ∀ i, l i ≤ M) (e : OW.Box l ≃ Fin n) (Z : S n →* Mat E L)
    (hir : Irr Z) (hy : young e Z ≠ 0)
    (R : S m →* Mat E d) (F : Matrix (Fin d) (Fin L) E)
    (hf : F ≠ 0) (hi : ∀ (g : S n) (h : S m), extendsPerm h g → R h * F = F * Z g) :
    ∃ (a : Fin m → Fin r) (b : Fin m → ℕ), (∀ x, b x < M) ∧ symmAlt R a b ≠ 0 := by
  let p (x : OW.Box l) := x.1
  let q (x : OW.Box l) := x.2.val
  let B := branchCol e Z q
  obtain ⟨g, hg⟩ := detect_translate Z hir F hf (branchRow e Z p * B) hy
  let a := branchLabels hm e g p
  let U := ∑ s ∈ OW.blocks a, R s
  have hU : U * (F * Z g * (branchRow e Z p * B)) ≠ 0 := by
    dsimp only [U, a]
    rw [branchRow_preserves hm e g Z R F hi p B]
    exact smul_ne_zero (block_card_ne_zero E a) hg
  have hs : ∃ s ∈ OW.blocks p, U * (F * Z (g * e.permCongr s) * B) ≠ 0 := by
    by_contra! h
    apply hU
    have expand : F * Z g * (branchRow e Z p * B) =
        ∑ s ∈ OW.blocks p, F * Z (g * e.permCongr s) * B := by
      rw [← Matrix.mul_assoc, branchRow, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_assoc F (Z g), ← map_mul]
    rw [expand, Matrix.mul_sum]
    exact sum_eq_zero h
  obtain ⟨s, _, hs⟩ := hs
  let g' := g * e.permCongr s
  let b := branchLabels hm e g' q
  refine ⟨a, b, fun x => ?_, fun hzero => ?_⟩
  · let y := (e.trans g').symm (Fin.castLE hm x)
    exact lt_of_lt_of_le y.2.isLt (hl y.1)
  · have h := congrArg (fun X : Mat E d => X * (F * Z g' * B)) hzero
    change U * (∑ t ∈ OW.blocks b, OW.sgn E t • R t) * (F * Z g' * B) = 0 * _ at h
    dsimp only [b, B] at h
    rw [Matrix.zero_mul, Matrix.mul_assoc U, branchCol_preserves hm e g' Z R F hi q,
      Matrix.mul_smul] at h
    exact smul_ne_zero (block_card_ne_zero E b) hs h

end OS
end

section
noncomputable section
namespace OS
open OW (permM Maps)

variable {E G : Type} [Field E] {I : Type} [Fintype I] [DecidableEq I]

abbrev Tensor (E I : Type) (n m : ℕ) := OW.Mat E I (Fin n) (Fin m)

structure Grades (ρ : G → Matrix I I E) (d : ℕ → ℤ → ℕ) where
  t : ∀ (n m : ℕ) (j : ℤ), Tensor E I n m →ₗ[E] Matrix (Fin (d n j)) (Fin (d m j)) E
  ident : ∀ n j, t n n j 1 = 1
  comp : ∀ (n m p : ℕ) (j : ℤ) (f : Tensor E I n m) (h : Tensor E I m p),
    Maps ρ f → Maps ρ h → t n p j (f * h) = t n m j f * t m p j h

variable {ρ : G → Matrix I I E} {d : ℕ → ℤ → ℕ}
variable {r n m : ℕ}

def labels (l : Fin r → ℕ) : OW.Box l ≃ Fin (∑ i, l i) :=
  Fintype.equivFinOfCardEq (by simp only [OW.Box, Fintype.card_sigma, Fintype.card_fin])

namespace Grades

def action (T : Grades ρ d) (n : ℕ) (j : ℤ) : S n →* Mat E (d n j) where
  toFun g := T.t n n j (permM E I g)
  map_one' := by rw [OW.permM_one, T.ident]
  map_mul' g h := by
    rw [← OW.permM_prod, T.comp _ _ _ _ _ _ (Maps.perm _) (Maps.perm _)]

theorem action_eq (T : Grades ρ d) (n : ℕ) (j : ℤ) :
    ⇑(T.action n j) = fun g => T.t n n j
      (Matrix.of fun i k : Fin n → I => if (∀ b, i (g b) = k b) then 1 else 0) := by
  funext g
  change T.t _ _ _ (permM E I g) = _
  congr 1
  ext i k
  simp only [OW.permM_apply, Matrix.of_apply, funext_iff, Function.comp_apply]

def boxes (T : Grades ρ d) (l k : Fin r → ℕ) (j : ℤ) :
    OW.Mat E I (OW.Box l) (OW.Box k) →ₗ[E]
      Matrix (Fin (d (∑ i, l i) j)) (Fin (d (∑ i, k i) j)) E where
  toFun f := T.t _ _ j (permM E I (labels l) * f * permM E I (labels k).symm)
  map_add' f h := by rw [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c f := by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

theorem boxes_one (T : Grades ρ d) (l : Fin r → ℕ) (j : ℤ) :
    T.boxes l l j 1 = 1 := by
  change T.t _ _ j (permM E I (labels l) * 1 * permM E I (labels l).symm) = 1
  rw [Matrix.mul_one, OW.permM_comp, Equiv.symm_trans_self, OW.permM_refl, T.ident]

theorem boxes_comp (T : Grades ρ d) (l k h : Fin r → ℕ) (j : ℤ)
    (f : OW.Mat E I (OW.Box l) (OW.Box k)) (g : OW.Mat E I (OW.Box k) (OW.Box h))
    (hf : Maps ρ f) (hg : Maps ρ g) :
    T.boxes l h j (f * g) = T.boxes l k j f * T.boxes k h j g := by
  have hh : permM E I (labels k).symm * permM E I (labels k) = 1 := by
    rw [OW.permM_comp, Equiv.self_trans_symm, OW.permM_refl]
  simp only [boxes, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← T.comp _ _ _ _ _ _ (((Maps.perm _).mul hf).mul (Maps.perm _))
    (((Maps.perm _).mul hg).mul (Maps.perm _))]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (permM E I (labels k).symm), hh, Matrix.mul_one]

-- A nonzero factorization through a diagram stays nonzero in its corresponding graded component.
theorem through (T : Grades ρ d) (l : Fin r → ℕ) (j : ℤ)
    (U : OW.Mat E I (Fin m) (OW.Box l)) (V : OW.Mat E I (OW.Box l) (Fin m))
    (hu : Maps ρ U) (hv : Maps ρ V) (hn : T.t m m j (U * OW.Y E I l * V) ≠ 0) :
    T.boxes l l j (OW.Y E I l) ≠ 0 := by
  let P := permM E I (labels l)
  let Q := permM E I (labels l).symm
  have hq : Q * P = 1 := by
    unfold P Q; rw [OW.permM_comp, Equiv.self_trans_symm, OW.permM_refl]
  have he : U * OW.Y E I l * V = (U * Q) * (P * OW.Y E I l * Q) * (P * V) := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Q P, hq, Matrix.mul_one, Matrix.mul_assoc _ Q P, hq, Matrix.mul_one]
  intro hz
  apply hn
  change T.t _ _ j (P * OW.Y E I l * Q) = 0 at hz
  have hp : Maps ρ P := Maps.perm _
  have hq' : Maps ρ Q := Maps.perm _
  have hy := (hp.mul (Maps.young l)).mul hq'
  rw [he, T.comp _ _ _ _ _ _ ((hu.mul hq').mul hy) (hp.mul hv),
    T.comp _ _ _ _ _ _ (hu.mul hq') hy, hz, Matrix.mul_zero, Matrix.zero_mul]

theorem symmAlt_eq (T : Grades ρ d) (n : ℕ) (j : ℤ) (a : Fin n → Fin r) (b : Fin n → ℕ) :
    symmAlt (T.action n j) a b = T.t n n j (OW.rows E I a * OW.cols E I b) := by
  rw [T.comp _ _ _ _ _ _ (Maps.rows _) (Maps.cols _)]
  simp only [symmAlt, OW.rows, OW.cols, map_sum, map_smul]
  rfl

theorem young_eq (T : Grades ρ d) (l : Fin r → ℕ) (j : ℤ) :
    young (labels l) (T.action (∑ i, l i) j) = T.boxes l l j (OW.Y E I l) := by
  let P := permM E I (labels l)
  let Q := permM E I (labels l).symm
  have hp (g : Equiv.Perm (OW.Box l)) : P * permM E I g * Q =
      permM E I ((labels l).permCongr g) := by
    unfold P Q
    rw [OW.permM_comp, OW.permM_comp]
    rfl
  change _ = T.t _ _ j (P * OW.Y E I l * Q)
  rw [OW.Y_expand, Matrix.mul_sum, Matrix.sum_mul, map_sum, young, symmAlt, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hp, map_smul, ← map_mul]
  have he : (labels l).permCongr s * (labels l).permCongr t =
      (labels l).permCongr (s * t) := by ext i; simp
  rw [he]
  rfl

end Grades
end OS
end
end
