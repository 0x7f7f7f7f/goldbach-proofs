import Conjectures.Bsd.PortErStripZeroFree.L001

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Sites/Independence.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α β : Type*} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site}
  {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' R R' : L.Sub Unit}

theorem GaussianFoundations.tens_inf_tens (X X' : L.Sub ι) (Y Y' : L.Sub κ) : X.tens Y ⊓ X'.tens Y' = (X ⊓ X').tens (Y ⊓ Y') := (tens_inf ..).symm
theorem GaussianFoundations.comap_inf_pow (X : L.Sub ι) (Q : L.Sub Unit) (f : Mat κ ι) : X.comap f ⊓ Q.pow κ = (X ⊓ Q.pow ι).comap f ⊓ Q.pow κ := by
  rw [comap_inf, inf_assoc, inf_eq_right.2 (pow_le_comap Q f)]
theorem GaussianFoundations.comap_tens (X : L.Sub ι) (Y : L.Sub κ) (f : Mat μ ι) : (X.comap f).tens Y = (X.tens Y).comap (f.left κ) ⊓ Y.right μ := by
  rw [tens, tens, comap_inf, inf_assoc, inf_eq_right.2 (right_le_comap Y f), left_comap]
theorem GaussianFoundations.tens_comap (X : L.Sub ι) (Y : L.Sub κ) (f : Mat μ κ) : X.tens (Y.comap f) = X.left μ ⊓ (X.tens Y).comap (f.right ι) := by
  rw [tens, tens, comap_inf, ← inf_assoc, inf_eq_left.2 (left_le_comap X f), right_comap]
theorem GaussianFoundations.tens_inf_ker_left (X : L.Sub ι) (Y : L.Sub κ) (f : Mat ι μ) : X.tens Y ⊓ ker (f.left κ) = (X ⊓ ker f).tens Y := by
  simp only [tens, left_inf, left_comap, left_bot]; exact inf_right_comm ..
theorem GaussianFoundations.tens_inf_ker_right (X : L.Sub ι) (Y : L.Sub κ) (f : Mat κ μ) : X.tens Y ⊓ ker (f.right ι) = X.tens (Y ⊓ ker f) := by
  simp only [tens, right_inf, right_comap, right_bot]; exact inf_assoc ..

section
variable [Sited L]

def GaussianFoundations.Indep (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∃ S, On S X ∧ On Sᶜ Y

theorem GaussianFoundations.On.indep_compl (hX : On S X) (hY : On Sᶜ Y) : Indep X Y := ⟨S, hX, hY⟩
theorem GaussianFoundations.On.indep (hX : On S X) (hY : On T Y) (h : Disjoint S T) : Indep X Y := ⟨S, hX, On.compl hY h⟩
theorem GaussianFoundations.Indep.symm (h : Indep X Y) : Indep Y X := let ⟨_, hX, hY⟩ := h; On.indep hY hX disjoint_compl_left
theorem GaussianFoundations.indep_comm : Indep X Y ↔ Indep Y X := ⟨.symm, .symm⟩

protected theorem GaussianFoundations.Indep.perm (h : Indep X Y) (g : Perm Site) : Indep (perm g X) (perm g Y) :=
  let ⟨_, hX, hY⟩ := h; On.indep (On.image hX g) (On.image hY g) ((Set.disjoint_image_iff g.injective).2 disjoint_compl_right)

theorem GaussianFoundations.Indep.exists_countable (h : Indep X Y) : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ On S X ∧ On T Y := by
  obtain ⟨A, hX, hY⟩ := h
  obtain ⟨S, lS, cS, hX⟩ := On.exists_countable hX
  obtain ⟨T, lT, cT, hY⟩ := On.exists_countable hY
  exact ⟨S, T, cS, cT, disjoint_compl_right.mono lS lT, hX, hY⟩

def GaussianFoundations.Apart (Y : L.Sub κ) : Class L where
  Mem X := Indep X Y
  top := ⟨∅, by simp, by simp⟩
  inf := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, (On _).inf (On.inl h) (On.inr h'), Set.compl_union .. ▸ On.inter k k'⟩
  map := fun ⟨S, h, k⟩ => ⟨S, (On _).map h, k⟩
  comap := fun ⟨S, h, k⟩ => ⟨S, (On _).comap h, k⟩

theorem GaussianFoundations.Indep.apart (h : Indep X Y) : Apart Y X := h
theorem GaussianFoundations.Indep.of_apart (h : Apart Y X) : Indep X Y := h

namespace GaussianFoundations.Indep
end GaussianFoundations.Indep
section
open GaussianFoundations GaussianFoundations.Indep

@[simp] theorem GaussianFoundations.Indep.top_left : Indep (⊤ : L.Sub ι) Y := (Apart Y).top
@[simp] theorem GaussianFoundations.Indep.bot_left : Indep (⊥ : L.Sub ι) Y := (Apart Y).bot
@[simp] theorem GaussianFoundations.Indep.top_right : Indep X (⊤ : L.Sub κ) := top_left.symm
@[simp] theorem GaussianFoundations.Indep.bot_right : Indep X (⊥ : L.Sub κ) := bot_left.symm
theorem GaussianFoundations.Indep.inf_left (h : Indep X Y) (h' : Indep X' Y) : Indep (X ⊓ X') Y := (Apart Y).inf h h'
theorem GaussianFoundations.Indep.sup_left (h : Indep X Y) (h' : Indep X' Y) : Indep (X ⊔ X') Y := (Apart Y).sup h h'
theorem GaussianFoundations.Indep.inf_right (h : Indep X Y) (h' : Indep X Y') : Indep X (Y ⊓ Y') := (h.symm.inf_left h'.symm).symm
theorem GaussianFoundations.Indep.sup_right (h : Indep X Y) (h' : Indep X Y') : Indep X (Y ⊔ Y') := (h.symm.sup_left h'.symm).symm

theorem GaussianFoundations.On.iInter [Finite α] {S : α → Set Site} (h : ∀ a, On (S a) X) : On (⋂ a, S a) X := by
  have := Fintype.ofFinite α
  simpa using Finset.inf_induction (s := .univ) (f := S) (p := (On · X)) (on_univ X) (fun _ h _ h' => On.inter h h') fun a _ => h a

theorem GaussianFoundations.Indep.exists_common [Finite α] [Finite β] {ι : α → Type} {κ : β → Type} [∀ a, Finite (ι a)] [∀ b, Finite (κ b)]
    {X : ∀ a, L.Sub (ι a)} {Y : ∀ b, L.Sub (κ b)} (h : ∀ a b, Indep (X a) (Y b)) : ∃ S, (∀ a, On S (X a)) ∧ ∀ b, On Sᶜ (Y b) := by
  choose S hX hY using h
  refine ⟨⋃ a, ⋂ b, S a b, fun a => On.mono (On.iInter (hX a)) (Set.subset_iUnion (fun a => ⋂ b, S a b) a), fun b => ?_⟩
  rw [Set.compl_iUnion]; exact On.iInter fun a => On.mono (hY a b) (Set.compl_subset_compl.2 (Set.iInter_subset ..))

end

theorem GaussianFoundations.exists_indep (X : L.Sub ι) (Y : L.Sub κ) : ∃ g : Perm Site, Indep X (perm g Y) :=
  let ⟨S, c, h⟩ := exists_on X; (exists_on_compl c Y).imp fun _ k => ⟨S, h, k⟩

end

variable [Tensor L]

theorem GaussianFoundations.rk_tens (h : Indep X Y) : rk (X.tens Y) = rk X * rk Y := let ⟨_, hX, hY⟩ := h; Tensor.rk_tens hX hY
theorem GaussianFoundations.rk_inf_pow (h : Indep X Q) : rk (X ⊓ Q.pow ι) = rk X * rk Q := by rw [← tens_unit, rk_reindex, rk_tens h]
theorem GaussianFoundations.Indep.rk_inf (h : Indep R Q) : rk (R ⊓ Q) = rk R * rk Q := by simpa using rk_inf_pow h
theorem GaussianFoundations.Indep.rk_sup (h : Indep R Q) : rk (R ⊔ Q) = 1 - (1 - rk R) * (1 - rk Q) := by linarith [h.rk_inf, rk_sup_add_inf R Q]

theorem GaussianFoundations.isProduct_tens : IsProduct Indep fun (X : L.Sub ι) (Y : L.Sub κ) => X.tens Y :=
  ⟨tens_inf_tens, rk_tens, fun h k => ⟨h.sup_left k, h.inf_left k⟩, fun h k => ⟨h.sup_right k, h.inf_right k⟩, by simp, by simp⟩

theorem GaussianFoundations.isProduct_inf_pow : IsProduct Indep fun (X : L.Sub ι) (Q : L.Sub Unit) => X ⊓ Q.pow ι :=
  { isProduct_tens (L := L) (ι := ι) (κ := Unit) with inf := fun _ _ _ _ => by rw [Lin.Sub.pow_inf, inf_inf_inf_comm], rk_eq := rk_inf_pow }

theorem GaussianFoundations.isProduct_inf : IsProduct Indep fun R Q : L.Sub Unit => R ⊓ Q := by simpa using isProduct_inf_pow (L := L) (ι := Unit)

theorem GaussianFoundations.sup_tens (h : Indep X Y) (h' : Indep X' Y) : (X ⊔ X').tens Y = X.tens Y ⊔ X'.tens Y := isProduct_tens.sup h h'
theorem GaussianFoundations.tens_sup (h : Indep X Y) (h' : Indep X Y') : X.tens (Y ⊔ Y') = X.tens Y ⊔ X.tens Y' := isProduct_tens.flip.sup h h'
theorem GaussianFoundations.finsetSup_tens {s : Finset α} {X : α → L.Sub ι} (h : ∀ a ∈ s, Indep (X a) Y) : (s.sup X).tens Y = s.sup fun a => (X a).tens Y :=
  isProduct_tens.finsetSup h
theorem GaussianFoundations.tens_finsetSup {s : Finset α} {Y : α → L.Sub κ} (h : ∀ a ∈ s, Indep X (Y a)) : X.tens (s.sup Y) = s.sup fun a => X.tens (Y a) :=
  isProduct_tens.flip.finsetSup h

theorem GaussianFoundations.map_tens (h : Indep X Y) (f : Mat ι μ) : (X.map f).tens Y = (X.tens Y).map (f.left κ) := by
  refine (eq_of_le_of_rk_le (map_le_iff.2 ((tens_mono ((gc f).le_u_l X) le_rfl).trans ((comap_tens ..).trans_le inf_le_left))) ?_).symm
  have := rk_exact (f.left κ) (X.tens Y)
  rw [tens_inf_ker_left, rk_tens h, rk_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), ← rk_exact f X] at this
  rw [rk_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; linarith

theorem GaussianFoundations.tens_map (h : Indep X Y) (f : Mat κ μ) : X.tens (Y.map f) = (X.tens Y).map (f.right ι) := by
  rw [← tens_comm, map_tens h.symm, ← tens_comm Y X]; simp only [reindex_eq_map, Lin.Sub.map_map]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem GaussianFoundations.exc_tens_left_eq_mul_rk (h : Indep X Y) (h' : Indep X' Y) : exc (X.tens Y) (X'.tens Y) = exc X X' * rk Y := isProduct_tens.excess_tensor_eq h h'
theorem GaussianFoundations.exc_tens_right_eq_rk_mul (h : Indep X Y) (h' : Indep X Y') : exc (X.tens Y) (X.tens Y') = rk X * exc Y Y' :=
  (isProduct_tens.flip.excess_tensor_eq h h').trans (mul_comm ..)
theorem GaussianFoundations.dist_tens_left (h : Indep X Y) (h' : Indep X' Y) : dist (X.tens Y) (X'.tens Y) = dist X X' * rk Y := isProduct_tens.dist_eq h h'
theorem GaussianFoundations.dist_tens_right (h : Indep X Y) (h' : Indep X Y') : dist (X.tens Y) (X.tens Y') = rk X * dist Y Y' :=
  (isProduct_tens.flip.dist_eq h h').trans (mul_comm ..)
theorem GaussianFoundations.tens_le_iff_left (h : Indep X Y) (h' : Indep X' Y) (n : Y ≠ ⊥) : X.tens Y ≤ X'.tens Y ↔ X ≤ X' := isProduct_tens.le_iff h h' n
theorem GaussianFoundations.tens_le_iff_right (h : Indep X Y) (h' : Indep X Y') (n : X ≠ ⊥) : X.tens Y ≤ X.tens Y' ↔ Y ≤ Y' := isProduct_tens.flip.le_iff h h' n

theorem GaussianFoundations.rk_tens_sup_tens (h : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (lX : X' ≤ X) (lY : Y' ≤ Y) :
    rk (X'.tens Y ⊔ X.tens Y') = rk X * rk Y - (rk X - rk X') * (rk Y - rk Y') := by
  rw [sup_comm, isProduct_tens.rk_sup k k' h lX lY]; ring

theorem GaussianFoundations.rk_left_sup_right (h : Indep X Y) :
    rk (X.left κ ⊔ Y.right ι) = Nat.card ι * Nat.card κ - (Nat.card ι - rk X) * (Nat.card κ - rk Y) := by
  simpa using rk_tens_sup_tens .top_left .top_right h le_top le_top

theorem GaussianFoundations.sup_inf_pow (h : Indep X Q) (h' : Indep X' Q) : (X ⊔ X') ⊓ Q.pow ι = X ⊓ Q.pow ι ⊔ X' ⊓ Q.pow ι := isProduct_inf_pow.sup h h'
theorem GaussianFoundations.inf_pow_sup (h : Indep X Q) (h' : Indep X Q') : X ⊓ (Q ⊔ Q').pow ι = X ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι := isProduct_inf_pow.flip.sup h h'
theorem GaussianFoundations.finsetSup_inf_pow {s : Finset α} {X : α → L.Sub ι} (h : ∀ a ∈ s, Indep (X a) Q) : s.sup X ⊓ Q.pow ι = s.sup fun a => X a ⊓ Q.pow ι :=
  isProduct_inf_pow.finsetSup h
theorem GaussianFoundations.inf_pow_finsetSup {s : Finset α} {Q : α → L.Sub Unit} (h : ∀ a ∈ s, Indep X (Q a)) :
    X ⊓ (s.sup Q).pow ι = s.sup fun a => X ⊓ (Q a).pow ι := isProduct_inf_pow.flip.finsetSup h

theorem GaussianFoundations.map_inf_pow (h : Indep X Q) (f : Mat ι κ) : (X ⊓ Q.pow ι).map f = X.map f ⊓ Q.pow κ := by
  refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_inf ((gc f).le_u_l X) (pow_le_comap Q f))) ?_
  have := rk_exact f (X ⊓ Q.pow ι)
  rw [inf_right_comm, rk_inf_pow h, rk_inf_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), ← rk_exact f X] at this
  rw [rk_inf_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; linarith

theorem GaussianFoundations.excess_inf_pow₃ (h : Indep X Q) (h' : Indep X' Q) : exc (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = exc X X' * rk Q := isProduct_inf_pow.excess_tensor_eq h h'
theorem GaussianFoundations.dist_inf_pow (h : Indep X Q) (h' : Indep X' Q) : dist (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = dist X X' * rk Q := isProduct_inf_pow.dist_eq h h'
theorem GaussianFoundations.exc_inf_pow_eq_rk_mul (h : Indep X Q) (h' : Indep X Q') : exc (X ⊓ Q.pow ι) (X ⊓ Q'.pow ι) = rk X * exc Q Q' :=
  (isProduct_inf_pow.flip.excess_tensor_eq h h').trans (mul_comm ..)
theorem GaussianFoundations.dist_inf_pow_right (h : Indep X Q) (h' : Indep X Q') : dist (X ⊓ Q.pow ι) (X ⊓ Q'.pow ι) = rk X * dist Q Q' :=
  (isProduct_inf_pow.flip.dist_eq h h').trans (mul_comm ..)
theorem GaussianFoundations.inf_pow_le_iff (h : Indep X Q) (h' : Indep X' Q) (n : Q ≠ ⊥) : X ⊓ Q.pow ι ≤ X' ↔ X ≤ X' := by
  simpa using isProduct_inf_pow.le_iff h h' n
theorem GaussianFoundations.inf_pow_inj (h : Indep X Q) (h' : Indep X' Q) (n : Q ≠ ⊥) : X ⊓ Q.pow ι = X' ⊓ Q.pow ι ↔ X = X' := isProduct_inf_pow.eq_iff h h' n

theorem GaussianFoundations.rk_sup_inf_pow (h : Indep X Q) (h' : Indep X' Q) (l : X' ≤ X) : rk (X' ⊔ X ⊓ Q.pow ι) = rk X' + rk Q * (rk X - rk X') := by
  simpa using isProduct_inf_pow.flip.rk_layer h h' l

theorem GaussianFoundations.Indep.sup_inf (h : Indep R Q) (h' : Indep R' Q) : (R ⊔ R') ⊓ Q = R ⊓ Q ⊔ R' ⊓ Q := isProduct_inf.sup h h'
theorem GaussianFoundations.Indep.inf_sup (h : Indep R Q) (h' : Indep R Q') : R ⊓ (Q ⊔ Q') = R ⊓ Q ⊔ R ⊓ Q' := isProduct_inf.flip.sup h h'

theorem GaussianFoundations.rk_sup_pow (h : Indep X Q) : rk (X ⊔ Q.pow ι) = Nat.card ι * rk Q + rk X * (1 - rk Q) := by
  simpa [sup_comm] using isProduct_inf_pow.rk_layer .top_right h le_top
theorem GaussianFoundations.exc_pow_eq_rk_mul_one_sub (h : Indep X Q) : exc X (Q.pow ι) = rk X * (1 - rk Q) := by simp [exc, rk_sup_pow h]
theorem GaussianFoundations.inf_sup_pow (h : Indep X Q) (h' : Indep X' Q) : X ⊓ X' ⊔ Q.pow ι = (X ⊔ Q.pow ι) ⊓ (X' ⊔ Q.pow ι) := by
  simpa [sup_comm] using isProduct_inf_pow.layer_inf .top_right h .top_right h' le_top
theorem GaussianFoundations.excess_sup_pow₂ (h : Indep X Q) (h' : Indep X' Q) : exc (X ⊔ Q.pow ι) (X' ⊔ Q.pow ι) = exc X X' * (1 - rk Q) := by
  simpa [sup_comm] using isProduct_inf_pow.excess_layer₂ .top_right h .top_right h' le_top
theorem GaussianFoundations.dist_sup_pow (h : Indep X Q) (h' : Indep X' Q) : dist (X ⊔ Q.pow ι) (X' ⊔ Q.pow ι) = dist X X' * (1 - rk Q) := by
  simp only [dist_eq_excess_add_excess, excess_sup_pow₂, h, h', add_mul]

theorem GaussianFoundations.comap_sup_pow (h : Indep X Q) (f : Mat κ ι) : (X ⊔ Q.pow ι).comap f = X.comap f ⊔ Q.pow κ := by
  refine (eq_of_le_of_rk_le (sup_le (comap_mono f le_sup_left) ((pow_le_comap Q f).trans (comap_mono f le_sup_right))) ?_).symm
  have e : exc (map f ⊤) (X ⊔ Q.pow ι) = exc (map f ⊤ ⊔ Q.pow ι) (X ⊔ Q.pow ι) := by unfold exc; congr 2; order
  rw [rk_sup_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), rk_comap, rk_comap, e, excess_sup_pow₂ (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) h]; linarith

theorem GaussianFoundations.rk_layer_tens (h : Indep X Y) (h' : Indep X Y') (l : Y' ≤ Y) :
    rk (Y'.right ι ⊔ X.tens Y) = Nat.card ι * rk Y' + rk X * (rk Y - rk Y') := by simpa using isProduct_tens.rk_layer h h' l
theorem GaussianFoundations.layer_tens_sup (h : Indep X Y) (k : Indep X' Y) :
    Y'.right ι ⊔ (X ⊔ X').tens Y = (Y'.right ι ⊔ X.tens Y) ⊔ (Y'.right ι ⊔ X'.tens Y) := by rw [sup_tens h k, sup_sup_distrib_left]
theorem GaussianFoundations.layer_tens_inf (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    Y'.right ι ⊔ (X ⊓ X').tens Y = (Y'.right ι ⊔ X.tens Y) ⊓ (Y'.right ι ⊔ X'.tens Y) := by simpa using isProduct_tens.layer_inf h h' k k' l
theorem GaussianFoundations.exc_right_sup_tens (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    exc (Y'.right ι ⊔ X.tens Y) (Y'.right ι ⊔ X'.tens Y) = exc X X' * (rk Y - rk Y') := by simpa using isProduct_tens.excess_layer₂ h h' k k' l
theorem GaussianFoundations.dist_layer_tens (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    dist (Y'.right ι ⊔ X.tens Y) (Y'.right ι ⊔ X'.tens Y) = dist X X' * (rk Y - rk Y') := by simpa using isProduct_tens.dist_layer h h' k k' l

theorem GaussianFoundations.rk_layer_pow (h : Indep X Q) (h' : Indep X Q') (l : Q' ≤ Q) :
    rk (Q'.pow ι ⊔ X ⊓ Q.pow ι) = Nat.card ι * rk Q' + rk X * (rk Q - rk Q') := by simpa using isProduct_inf_pow.rk_layer h h' l
theorem GaussianFoundations.layer_pow_sup (h : Indep X Q) (k : Indep X' Q) :
    Q'.pow ι ⊔ (X ⊔ X') ⊓ Q.pow ι = (Q'.pow ι ⊔ X ⊓ Q.pow ι) ⊔ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) := by rw [sup_inf_pow h k, sup_sup_distrib_left]
theorem GaussianFoundations.layer_pow_inf (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    Q'.pow ι ⊔ X ⊓ X' ⊓ Q.pow ι = (Q'.pow ι ⊔ X ⊓ Q.pow ι) ⊓ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) := by simpa using isProduct_inf_pow.layer_inf h h' k k' l
theorem GaussianFoundations.exc_pow_sup_inf_pow (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    exc (Q'.pow ι ⊔ X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = exc X X' * (rk Q - rk Q') := by simpa using isProduct_inf_pow.excess_layer₂ h h' k k' l
theorem GaussianFoundations.dist_layer_pow (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    dist (Q'.pow ι ⊔ X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = dist X X' * (rk Q - rk Q') := by simpa using isProduct_inf_pow.dist_layer h h' k k' l

theorem GaussianFoundations.layer_pow_map (h : Indep X Q) (f : Mat ι κ) : Q'.pow κ ⊔ (Q'.pow ι ⊔ X ⊓ Q.pow ι).map f = Q'.pow κ ⊔ X.map f ⊓ Q.pow κ := by
  rw [Lin.Sub.map_sup, map_inf_pow h, ← sup_assoc, sup_eq_left.2 (map_le_iff.2 (pow_le_comap Q' f))]

theorem GaussianFoundations.layer_pow_comap (h : Indep X Q') (l : Q' ≤ Q) (f : Mat κ ι) :
    (Q'.pow ι ⊔ X ⊓ Q.pow ι).comap f ⊓ Q.pow κ = Q'.pow κ ⊔ X.comap f ⊓ Q.pow κ := by
  rw [← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), ← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), ← comap_inf_pow, sup_comm,
    comap_sup_pow h, sup_comm]

example (f : Mat κ ι) (Z : ℕ → L.Sub ι) (h : On S X) (hZ : ∀ n, On S (Z n)) (k : On T Y) (q : On Sᶜ Q) (d : Disjoint S T) :
    Indep (Y.map f ⊓ Q.pow ι) (X ⊔ Z 3) ∧ Indep (X ⊔ Z 3) (Y.map f ⊓ Q.pow ι) := by constructor <;> (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))

end
end
end

-- Sites/Packing.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Ψ : L.Sub (ι ⊕ κ)} {Φ : L.Sub (ι ⊕ Unit)}
  {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q R : L.Sub Unit}

def pack (Ψ : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : L.Sub κ := (Ψ ⊓ X.comap .fst).map .snd
def unpack (Ψ : L.Sub (ι ⊕ κ)) (Y : L.Sub κ) : L.Sub ι := (Ψ ⊓ Y.comap .snd).map .fst

def packBase (Ψ : L.Sub (ι ⊕ κ)) : L.Sub Unit := (Ψ.map .fst).comap (.pull fun _ => ())

def packAlong (κ : Type) [Finite κ] (Φ : L.Sub (ι ⊕ Unit)) : L.Sub (κ × ι ⊕ κ) :=
  inter fun k : κ => Φ.comap (.pull (Sum.map (k, ·) fun _ => k))

private theorem exists_elim {M : Type} {p : (ι ⊕ κ → M) → Prop} : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) :=
  ⟨fun ⟨z, h⟩ => ⟨z ∘ .inl, z ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

theorem mem_pack {y} : y ∈ pack Ψ X ↔ ∃ x ∈ X, Sum.elim x y ∈ Ψ := by simp [pack, exists_elim, and_comm]
theorem mem_unpack {x} : x ∈ unpack Ψ Y ↔ ∃ y ∈ Y, Sum.elim x y ∈ Ψ := by simp [unpack, exists_elim, and_comm]

theorem mem_packAlong {x y} : Sum.elim x y ∈ packAlong κ Φ ↔ ∀ k, Sum.elim (fun i => x (k, i)) (fun _ => y k) ∈ Φ := by
  simp [packAlong, Sum.elim_map, Function.comp_def]

theorem pack_mono (h : X ≤ X') : pack Ψ X ≤ pack Ψ X' := by unfold pack; exact map_mono _ (inf_le_inf le_rfl (comap_mono _ h))
theorem unpack_mono (h : Y ≤ Y') : unpack Ψ Y ≤ unpack Ψ Y' := by unfold unpack; exact map_mono _ (inf_le_inf le_rfl (comap_mono _ h))

protected theorem Class.pack (P : Class L) (h : P Ψ) (hX : P X) : P (pack Ψ X) := P.map (P.inf h (P.comap hX))
protected theorem Class.unpack (P : Class L) (h : P Ψ) (hY : P Y) : P (unpack Ψ Y) := P.map (P.inf h (P.comap hY))
protected theorem Class.packBase (P : Class L) (h : P Ψ) : P (packBase Ψ) := P.comap (P.map h)
protected theorem Class.packAlong (P : Class L) (h : P Φ) : P (packAlong κ Φ) := P.inter fun _ => P.comap h

@[simp] theorem Hom.map_pack (φ : Hom L L') : φ (pack Ψ X) = pack (φ Ψ) (φ X) := by simp [pack]
@[simp] theorem Hom.map_unpack (φ : Hom L L') : φ (unpack Ψ Y) = unpack (φ Ψ) (φ Y) := by simp [unpack]
@[simp] theorem Hom.map_packBase (φ : Hom L L') : φ (packBase Ψ) = packBase (φ Ψ) := by simp [packBase]
@[simp] theorem Hom.map_packAlong (φ : Hom L L') : φ (packAlong κ Φ) = packAlong κ (φ Φ) := by simp [packAlong]

theorem continuous_pack [Ranked L] : Continuous (pack Ψ) := (continuous_map _).comp (continuous_const.inf (continuous_comap _))
theorem continuous_unpack [Ranked L] : Continuous (unpack Ψ) := (continuous_map _).comp (continuous_const.inf (continuous_comap _))

structure Packs (Ψ : L.Sub (ι ⊕ κ)) (Q : L.Sub Unit) : Prop where
  source (x) : (∃ y, Sum.elim x y ∈ Ψ) ↔ x ∈ Q.pow ι
  target (y) : ∃ x, Sum.elim x y ∈ Ψ
  zero_iff {x y} : Sum.elim x y ∈ Ψ → (x = 0 ↔ y = 0)

namespace Packs
variable (h : Packs Ψ Q)
include h

theorem eq_iff {x y x' y'} (m : Sum.elim x y ∈ Ψ) (m' : Sum.elim x' y' ∈ Ψ) : x = x' ↔ y = y' := by
  simpa only [sub_eq_zero] using h.zero_iff (x := x - x') (y := y - y') (by simpa only [Sum.elim_sub_sub] using sub_mem m m')

theorem mem_pack_iff {x y} (m : Sum.elim x y ∈ Ψ) : y ∈ pack Ψ X ↔ x ∈ X :=
  mem_pack.trans ⟨fun ⟨_, k, m'⟩ => (h.eq_iff m m').2 rfl ▸ k, fun k => ⟨x, k, m⟩⟩

theorem mem_unpack_iff {x y} (m : Sum.elim x y ∈ Ψ) : x ∈ unpack Ψ Y ↔ y ∈ Y :=
  mem_unpack.trans ⟨fun ⟨_, k, m'⟩ => (h.eq_iff m m').1 rfl ▸ k, fun k => ⟨y, k, m⟩⟩

theorem pack_eq (e : ∀ x y, Sum.elim x y ∈ Ψ → (x ∈ X ↔ y ∈ Y)) : pack Ψ X = Y :=
  Lin.Sub.ext fun y => let ⟨x, m⟩ := h.target y; (h.mem_pack_iff m).trans (e x y m)

theorem pack_top : pack Ψ ⊤ = ⊤ := h.pack_eq (by simp)
theorem pack_bot : pack Ψ ⊥ = ⊥ := h.pack_eq fun _ _ => h.zero_iff
theorem pack_inf (X X') : pack Ψ (X ⊓ X') = pack Ψ X ⊓ pack Ψ X' := h.pack_eq fun _ _ m => by simp [h.mem_pack_iff m]
theorem pack_unpack (Y) : pack Ψ (unpack Ψ Y) = Y := h.pack_eq fun _ _ => h.mem_unpack_iff
theorem unpack_top : unpack Ψ ⊤ = Q.pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_unpack, h.source]
theorem unpack_le (Y) : unpack Ψ Y ≤ Q.pow ι := h.unpack_top ▸ unpack_mono le_top

theorem unpack_pack (X) : unpack Ψ (pack Ψ X) = X ⊓ Q.pow ι := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; rw [mem_unpack, mem_inf, ← h.source, ← exists_and_left]; exact exists_congr fun _ => and_congr_left h.mem_pack_iff

theorem pack_inf_base (X) : pack Ψ (X ⊓ Q.pow ι) = pack Ψ X := by rw [← h.unpack_pack, h.pack_unpack]

theorem gc : GaloisConnection (unpack Ψ) (pack Ψ) :=
  .monotone_intro (fun _ _ => pack_mono) (fun _ _ => unpack_mono) (fun Y => (h.pack_unpack Y).ge) (by simp [h.unpack_pack])

theorem unpack_bot : unpack Ψ ⊥ = ⊥ := h.gc.l_bot
theorem unpack_sup (Y Y') : unpack Ψ (Y ⊔ Y') = unpack Ψ Y ⊔ unpack Ψ Y' := h.gc.l_sup
theorem unpack_le_iff : unpack Ψ Y ≤ unpack Ψ Y' ↔ Y ≤ Y' := by rw [h.gc, h.pack_unpack]

theorem unpack_inf (Y Y') : unpack Ψ (Y ⊓ Y') = unpack Ψ Y ⊓ unpack Ψ Y' := by
  simpa [h.pack_inf, h.pack_unpack, inf_assoc, h.unpack_le] using h.unpack_pack (unpack Ψ Y ⊓ unpack Ψ Y')

theorem map_fst : Ψ.map .fst = Q.pow ι := by simpa [unpack] using h.unpack_top
theorem map_snd : Ψ.map .snd = ⊤ := by simpa [pack] using h.pack_top

section
variable [Ranked L] (Y Y')

theorem rk_unpack : rk (unpack Ψ Y) = rk Y := by
  have inj z (m : z ∈ Ψ) : (Mat.fst.app z = 0 → z = 0) ∧ (Mat.snd.app z = 0 → z = 0) := by
    have := h.zero_iff (x := z ∘ .inl) (y := z ∘ .inr) (by simpa)
    simp only [funext_iff, Sum.forall, Mat.pull_app] at this ⊢
    exact ⟨fun e => ⟨e, this.1 e⟩, fun e => ⟨this.2 e, e⟩⟩
  rw [unpack, rk_map_eq (X := Ψ ⊓ _) fun z m => (inj z m.1).1, ← rk_map_eq (X := Ψ ⊓ _) fun z m => (inj z m.1).2, map_inf_comap, h.map_snd, top_inf_eq]

theorem exc_unpack_unpack : exc (unpack Ψ Y) (unpack Ψ Y') = exc Y Y' := by simp only [exc, ← h.unpack_sup, h.rk_unpack]
theorem dist_unpack : dist (unpack Ψ Y) (unpack Ψ Y') = dist Y Y' := by simp only [dist_eq_excess_add_excess, h.exc_unpack_unpack]

end

variable [Tensor L]

theorem rk_pack (i : Indep X Q) : rk (pack Ψ X) = rk X * rk Q := by rw [← h.rk_unpack, h.unpack_pack, rk_inf_pow i]

theorem excess_pack_eq_mul_rank (i : Indep X Q) (i' : Indep X' Q) : exc (pack Ψ X) (pack Ψ X') = exc X X' * rk Q := by
  rw [← h.exc_unpack_unpack, h.unpack_pack, h.unpack_pack, excess_inf_pow₃ i i']

theorem dist_pack (i : Indep X Q) (i' : Indep X' Q) : dist (pack Ψ X) (pack Ψ X') = dist X X' * rk Q := by
  simp only [dist_eq_excess_add_excess, h.excess_pack_eq_mul_rank, i, i', add_mul]

theorem pack_sup (i : Indep X Q) (i' : Indep X' Q) : pack Ψ (X ⊔ X') = pack Ψ X ⊔ pack Ψ X' := by
  rw [← h.pack_inf_base, sup_inf_pow i i', ← h.unpack_pack, ← h.unpack_pack, ← h.unpack_sup, h.pack_unpack]

theorem pack_le_iff (i : Indep X Q) (i' : Indep X' Q) (n : Q ≠ ⊥) : pack Ψ X ≤ pack Ψ X' ↔ X ≤ X' := by
  rw [← h.gc, h.unpack_pack, inf_pow_le_iff i i' n]

theorem pack_pow (i : Indep Ψ R) : pack Ψ (R.pow ι) = R.pow κ := by
  refine le_antisymm ?_ ?_
  · rw [← h.pack_inf_base, ← h.pack_unpack (R.pow κ), inf_comm, ← h.map_fst, ← map_inf_pow i]
    exact pack_mono (map_mono _ (inf_le_inf_left _ (pow_le_comap ..)))
  · rw [← top_inf_eq (R.pow κ), ← h.map_snd, ← map_inf_pow i]; exact map_mono _ (inf_le_inf_left _ (pow_le_comap ..))

theorem pack_inf_pow (i : Indep Ψ R) (X) : pack Ψ (X ⊓ R.pow ι) = pack Ψ X ⊓ R.pow κ := by rw [h.pack_inf, h.pack_pow i]

theorem unpack_inf_pow (i : Indep Ψ R) (Y) : unpack Ψ (Y ⊓ R.pow κ) = unpack Ψ Y ⊓ R.pow ι := by
  rw [h.unpack_inf, ← h.pack_pow i, h.unpack_pack, ← inf_assoc, inf_right_comm, inf_eq_left.2 (h.unpack_le Y)]

end Packs

theorem Indep.base [Sited L] {X : L.Sub μ} (i : Indep X Ψ) : Indep X (packBase Ψ) := .symm ((Apart X).packBase i.symm)

theorem packAlong_natural (f : Mat κ μ) {x y} (m : Sum.elim x y ∈ packAlong κ Φ) : Sum.elim ((f.left ι).app x) (f.app y) ∈ packAlong μ Φ := by
  refine mem_packAlong.2 fun k => ?_
  convert fun_app_mem f (mem_packAlong.1 m) k using 1
  ext (i | i) <;> simp

namespace IsPacking
variable (h : IsPacking Φ)
include h

protected theorem hom (φ : Hom L L') : IsPacking (φ Φ) where
  source := let ⟨Q, e⟩ := h.source; ⟨φ Q, by simpa using congrArg (φ ·) e⟩
  target := by simpa using congrArg (φ ·) h.target
  functional := by simpa using congrArg (φ ·) h.functional
  injective := by simpa using congrArg (φ ·) h.injective

protected theorem perm [Sited L] (g) : IsPacking (perm g Φ) := h.hom (perm g).toHom

theorem packs : Packs Φ (packBase Φ) where
  source x := by
    obtain ⟨Q, e⟩ := h.source
    have : (packBase Φ).pow ι = Q.pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simpa [packBase, e] using ⟨fun h i => h i i, fun h i _ => h i⟩
    rw [this, ← e]; simp [exists_elim]
  target y := by simpa [exists_elim] using h.target.ge (mem_top (x := y))
  zero_iff {x y} m :=
    ⟨fun e => congrArg (· ∘ Sum.inr) (mem_bot.1 (h.functional.le (mem_inf.2 ⟨m, by simpa⟩))),
      fun e => congrArg (· ∘ Sum.inl) (mem_bot.1 (h.injective.le (mem_inf.2 ⟨m, by simpa⟩)))⟩

theorem along (κ : Type) [Finite κ] : Packs (packAlong κ Φ) (packBase Φ) where
  source x := by
    simp only [mem_packAlong, ← pow_right, mem_right, ← h.packs.source, Classical.skolem]
    exact ⟨fun ⟨_, m⟩ => ⟨_, m⟩, fun ⟨y, m⟩ => ⟨(y · ()), m⟩⟩
  target y := by
    choose x m using fun k => h.packs.target fun _ => y k
    exact ⟨fun p => x p.1 p.2, mem_packAlong.2 m⟩
  zero_iff m := by simpa [funext_iff] using forall_congr' fun k => h.packs.zero_iff (mem_packAlong.1 m k)

theorem rk_base [Ranked L] : rk (packBase Φ) = (Nat.card ι : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [h.packs.unpack_top] using h.packs.rk_unpack ⊤)

theorem base_ne_bot [Ranked L] : packBase Φ ≠ ⊥ := fun e => by simpa [h.packs.unpack_top, e] using h.packs.rk_unpack ⊤

theorem nonempty [Ranked L] : Nonempty ι := not_isEmpty_iff.1 fun _ => h.base_ne_bot (by simpa using h.rk_base)

theorem pack_right (X : L.Sub ι) : pack (packAlong κ Φ) (X.right κ) = (pack Φ X).pow κ :=
  (h.along κ).pack_eq fun _ _ m => by simp [fun k => h.packs.mem_pack_iff (X := X) (mem_packAlong.1 m k)]

theorem pack_comap (f : Mat κ μ) (X : L.Sub (μ × ι)) : pack (packAlong κ Φ) (X.comap (f.left ι)) = (pack (packAlong μ Φ) X).comap f :=
  (h.along κ).pack_eq fun _ _ m => ((h.along μ).mem_pack_iff (packAlong_natural f m)).symm

theorem unpack_map (f : Mat κ μ) (Y : L.Sub κ) : unpack (packAlong μ Φ) (Y.map f) = (unpack (packAlong κ Φ) Y).map (f.left ι) :=
  eq_of_forall_ge_iff fun X => by rw [(h.along μ).gc, map_le_iff, map_le_iff, (h.along κ).gc, h.pack_comap]

variable [Tensor L]

theorem pack_map (f : Mat κ μ) {X : L.Sub (κ × ι)} (i : Indep X Φ) :
    pack (packAlong μ Φ) (X.map (f.left ι)) = (pack (packAlong κ Φ) X).map f := by
  rw [← (h.along μ).pack_inf_base, ← map_inf_pow i.base, ← (h.along κ).unpack_pack, ← h.unpack_map, (h.along μ).pack_unpack]

theorem rk_pack (i : Indep X Φ) : rk (pack Φ X) = rk X / Nat.card ι := by rw [h.packs.rk_pack i.base, h.rk_base, div_eq_mul_inv]

theorem excess_pack_eq_div_card (i : Indep X Φ) (i' : Indep X' Φ) : exc (pack Φ X) (pack Φ X') = exc X X' / Nat.card ι := by
  rw [h.packs.excess_pack_eq_mul_rank i.base i'.base, h.rk_base, div_eq_mul_inv]

theorem dist_pack (i : Indep X Φ) (i' : Indep X' Φ) : dist (pack Φ X) (pack Φ X') = dist X X' / Nat.card ι := by
  rw [h.packs.dist_pack i.base i'.base, h.rk_base, div_eq_mul_inv]

theorem rk_packAlong {X : L.Sub (κ × ι)} (i : Indep X Φ) : rk (pack (packAlong κ Φ) X) = rk X / Nat.card ι := by
  rw [(h.along κ).rk_pack i.base, h.rk_base, div_eq_mul_inv]

theorem pack_left (i : Indep Y Φ) : pack (packAlong κ Φ) (Y.left ι) = Y := by
  have := h.nonempty
  refine (eq_of_le_of_rk_le (fun y m => ?_) (by rw [h.rk_packAlong (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; simp [Nat.card_pos.ne'])).symm
  obtain ⟨z, m, e⟩ := mem_map.1 ((tens_map i .snd).le (show (fun p => y p.1) ∈ Y.tens (Φ.map .snd) by simpa [h.target]))
  rw [mem_tens] at m
  refine mem_pack.2 ⟨fun p => z (p.1, .inl p.2), mem_left.2 fun i => m.1 (.inl i), mem_packAlong.2 fun k => ?_⟩
  convert m.2 k using 1
  ext (i | i)
  · rfl
  · simpa using (congrFun e (k, i)).symm

theorem pack_tens (i : Indep Y Φ) (X : L.Sub ι) : pack (packAlong κ Φ) (Y.tens X) = Y ⊓ (pack Φ X).pow κ := by
  rw [tens, (h.along κ).pack_inf, h.pack_left i, h.pack_right]

end IsPacking

theorem exists_fresh_packing (L : Lin) [World L] (ι : Type) [Finite ι] [Nonempty ι] {A : Set Site} (hA : A.Countable) :
    ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0 ∧ On Aᶜ Φ := by
  obtain ⟨Φ, h, b, e⟩ := World.exists_packing (L := L) ι
  obtain ⟨g, o⟩ := exists_on_compl hA Φ
  exact ⟨_, h.perm g, Invariant.bdl_perm g b, (Invariant.ht_perm g b).trans e, o⟩

end GaussianFoundations
end
end

-- Sites/Binomial.lean
section
noncomputable section
namespace GaussianFoundations
open Finset Filter Topology Real

def binTail (p : ℝ) : (m k : ℕ) → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => (1 - p) * binTail p m (k + 1) + p * binTail p m k

variable {p q ε t : ℝ} {m k : ℕ}

@[simp] theorem binTail_zero (p m) : binTail p m 0 = 1 := by simp [binTail]
@[simp] theorem binTail_nil (p k) : binTail p 0 (k + 1) = 0 := by simp [binTail]
theorem binTail_succ (p m k) : binTail p (m + 1) (k + 1) = (1 - p) * binTail p m (k + 1) + p * binTail p m k := by simp [binTail]

theorem binTail_eq_zero (p) (h : m < k) : binTail p m k = 0 := by fun_induction binTail p m k <;> simp_all [Nat.le_of_lt]
theorem binTail_one (p m) : binTail p m 1 = 1 - (1 - p) ^ m := by induction m <;> simp [binTail_succ, *]; ring
theorem binTail_self (p m) : binTail p m m = p ^ m := by induction m <;> simp [binTail_succ, binTail_eq_zero, pow_succ', *]

theorem binTail_sub (p m k) : binTail p m k - binTail p m (k + 1) = m.choose k * p ^ k * (1 - p) ^ (m - k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k
    · simp [binTail_one]
    have : (m.choose (k + 1) : ℝ) * (1 - p) ^ (m - k) = m.choose (k + 1) * ((1 - p) ^ (m - (k + 1)) * (1 - p)) := by
      obtain l | l := lt_or_ge m (k + 1)
      · simp [Nat.choose_eq_zero_of_lt l]
      · rw [← pow_succ]; congr 2; omega
    rw [binTail_succ, binTail_succ, Nat.choose_succ_succ', Nat.add_sub_add_right]; push_cast
    linear_combination (1 - p) * ih (k + 1) + p * ih k - p ^ (k + 1) * this

theorem binTail_eq_sum (p m k) : binTail p m k = ∑ i ∈ Icc k m, m.choose i * p ^ i * (1 - p) ^ (m - i) := by
  obtain l | l := lt_or_ge m k
  · simp [binTail_eq_zero, l]
  have := sum_Icc_sub l (-binTail p m ·)
  simp only [neg_sub_neg, binTail_sub] at this; simp [this, binTail_eq_zero]

theorem one_sub_binTail (p m k) : 1 - binTail p m k = binTail (1 - p) m (m + 1 - k) := by
  fun_induction binTail p m k with
  | case1 | case2 => simp [binTail_eq_zero]
  | case3 m k h h' =>
    obtain l | l := lt_or_ge m k
    · simp [binTail_eq_zero, l, Nat.lt_succ_of_lt l, Nat.sub_eq_zero_of_le l]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.sub_add_comm l] at *
    rw [binTail_succ, ← h, ← h']; ring

theorem sum_binTail (p m) : ∑ r ∈ range m, binTail p m (r + 1) = m * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [binTail_succ, sum_add_distrib, ← mul_sum]
    rw [sum_range_succ, sum_range_succ', ih]; simp [binTail_eq_zero]; ring

theorem sum_choose_mul_eq_binTail (p : ℝ) (m k : ℕ) :
    ∑ i ∈ Icc (k + 1) (m + 1), (m + 1).choose i * i * p ^ (i - 1) * (1 - p) ^ (m + 1 - i) = (m + 1) * binTail p m k := by
  rw [binTail_eq_sum, mul_sum, ← map_add_right_Icc, sum_map]
  refine sum_congr rfl fun i _ => ?_
  have : ((m + 1).choose (i + 1) : ℝ) * (i + 1) = (m + 1) * m.choose i := mod_cast (Nat.add_one_mul_choose_eq m i).symm
  simp [this, mul_assoc]

theorem sum_choose_mul_pow_le (hp : 0 ≤ p) (ht : 1 ≤ t) (m k : ℕ) : ∑ i ∈ Icc k m, m.choose i * p ^ i ≤ exp (t * p * m) / t ^ k := by
  rw [le_div_iff₀ (by positivity), sum_mul, mul_comm _ (m : ℝ), exp_nat_mul]
  calc _ ≤ ∑ i ∈ Icc k m, m.choose i * p ^ i * t ^ i := by gcongr with i h; exact (mem_Icc.1 h).1
    _ ≤ ∑ i ∈ range (m + 1), m.choose i * p ^ i * t ^ i := sum_le_sum_of_subset_of_nonneg (by grind) (by intros; positivity)
    _ = (t * p + 1) ^ m := by rw [add_pow]; congr! 1; ring
    _ ≤ _ := by gcongr; exact add_one_le_exp _

variable (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

theorem binTail_antitone (m) : Antitone (binTail p m) := antitone_nat_of_succ_le fun k => by
  have := sub_nonneg.2 h1
  rw [← sub_nonneg, binTail_sub]; positivity

theorem binTail_le_one (m k) : binTail p m k ≤ 1 := by simpa using binTail_antitone h0 h1 m k.zero_le
theorem binTail_nonneg (m k) : 0 ≤ binTail p m k :=
  (binTail_eq_zero p (by omega)).ge.trans (binTail_antitone h0 h1 m (k.le_add_right (m + 1)))

omit h1 in
theorem binTail_mono (l : p ≤ q) (h1 : q ≤ 1) (m k) : binTail p m k ≤ binTail q m k := by
  fun_induction binTail p m k with
  | case1 | case2 => simp
  | case3 m k h h' =>
    rw [binTail_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 (binTail_antitone (h0.trans l) h1 m k.le_succ)),
      mul_nonneg h0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 (l.trans h1)) (sub_nonneg.2 h)]

open MeasureTheory ProbabilityTheory in
theorem bernoulli_mgf_le (t : ℝ) : 1 - p + p * exp t ≤ exp (p * t + t ^ 2 / 8) := by
  let μ : Measure Bool := ENNReal.ofReal p • .dirac true + ENNReal.ofReal (1 - p) • .dirac false
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩
  have e (f : Bool → ℝ) : ∫ b, f b ∂μ = p * f true + (1 - p) * f false := by
    rw [integral_fintype .of_finite]; simp [μ, Measure.real, h0, h1]
  have := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun b => cond b 1 0) (a := 0) (b := 1) .of_discrete (.of_forall (by simp))).mgf_le t
  simp only [mgf, e] at this; norm_num at this
  convert mul_le_mul_of_nonneg_left this (exp_pos (p * t)).le using 1
  · rw [mul_add, mul_left_comm, mul_left_comm (exp _), ← exp_add, ← exp_add]; ring_nf; simp; ring
  · rw [← exp_add]; ring_nf

theorem binTail_le_exp (ht : 0 ≤ t) (m k : ℕ) : binTail p m k * exp t ^ k ≤ (1 - p + p * exp t) ^ m := by
  fun_induction binTail p m k with
  | case1 => simpa using one_le_pow₀ (by nlinarith [one_le_exp ht])
  | case2 => simp
  | case3 m k h h' =>
    have := sub_nonneg.2 h1
    simp only [Nat.succ_eq_add_one]; linear_combination (1 - p) * h + p * exp t * h'

theorem binTail_hoeffding (hε : 0 ≤ ε) (h : (p + ε) * m ≤ k) : binTail p m k ≤ exp (-2 * ε ^ 2 * m) := by
  have := sub_nonneg.2 h1
  have := (binTail_le_exp h0 h1 (t := 4 * ε) (by positivity) m k).trans (pow_le_pow_left₀ (by positivity) (bernoulli_mgf_le h0 h1 _) m)
  rw [← le_div_iff₀ (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_sub] at this
  exact this.trans (exp_le_exp.2 (by nlinarith))

theorem one_sub_binTail_hoeffding (hε : 0 ≤ ε) (h : k ≤ (p - ε) * m + 1) : 1 - binTail p m k ≤ exp (-2 * ε ^ 2 * m) := by
  have : (m + 1 : ℝ) ≤ (m + 1 - k : ℕ) + k := by norm_cast; omega
  rw [one_sub_binTail]; exact binTail_hoeffding (by linarith) (by linarith) hε (by linarith)

omit h0 h1 in
theorem tendsto_hoeffding (hε : 0 < ε) : Tendsto (fun m : ℕ => exp (-2 * ε ^ 2 * m)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith))

theorem tendsto_binTail_zero {k : ℕ → ℕ} (h : p < t) (hk : ∀ᶠ m : ℕ in atTop, t * m ≤ k m) :
    Tendsto (fun m => binTail p m (k m)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => binTail_nonneg h0 h1 ..) (hk.mono fun m l => binTail_hoeffding h0 h1 (sub_pos.2 h).le (by linarith))
    (tendsto_hoeffding (sub_pos.2 h))

theorem tendsto_binTail_one {k : ℕ → ℕ} (h : t < p) (hk : ∀ᶠ m : ℕ in atTop, k m ≤ t * m + 1) :
    Tendsto (fun m => binTail p m (k m)) atTop (𝓝 1) := by
  simpa using (squeeze_zero' (.of_forall fun m => sub_nonneg.2 (binTail_le_one h0 h1 m (k m)))
    (hk.mono fun m l => one_sub_binTail_hoeffding h0 h1 (sub_pos.2 h).le (by linarith)) (tendsto_hoeffding (sub_pos.2 h))).const_sub 1

omit h0 h1

theorem card_range_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : #{r ∈ range j | ((r : ℕ) + 1 : ℝ) ≤ x} ≤ x :=
  le_trans (Nat.cast_le.2 ((card_le_card fun r h => mem_range.2 (Nat.le_floor (by simpa using (mem_filter.1 h).2))).trans (card_range _).le))
    (Nat.floor_le hx)

theorem eventually_sum_min_binTail (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ p a w : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ a → 0 ≤ w →
    ∑ r ∈ range j, min a (w * binTail p j (r + 1)) ≤ j * ((p + ε) * a + ε * w) := by
  filter_upwards [(tendsto_hoeffding hε).eventually_le_const hε] with j hj p a w h0 h1 ha hw
  have := card_range_le j (x := (p + ε) * j) (by positivity)
  calc _ ≤ ∑ r ∈ range j, ((if (r + 1 : ℝ) ≤ (p + ε) * j then 1 else 0) * a + w * ε) := sum_le_sum fun r _ => ?_
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_range, nsmul_eq_mul]; nlinarith
  split
  · exact (min_le_left ..).trans (by nlinarith)
  · have := binTail_hoeffding h0 h1 hε.le (m := j) (k := r + 1) (by push_cast; linarith)
    exact (min_le_right ..).trans (by nlinarith)

theorem eventually_sum_binTail (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∑ r ∈ range j with j * p < (r : ℕ) + 1, binTail p j (r + 1) ≤ ε * j := by
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [(tendsto_hoeffding hδ).eventually_le_const hδ,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop 1] with j hj big p h0 h1
  let I := Ico ⌊j * p⌋₊ (⌊j * p⌋₊ + ⌈ε / 3 * j⌉₊)
  have : #{r ∈ range j | r ∈ I} ≤ ε / 3 * j + 1 :=
    le_trans (Nat.cast_le.2 ((card_le_card fun r h => (mem_filter.1 h).2).trans (by simp [I]))) (Nat.ceil_lt_add_one (by positivity)).le
  rw [sum_filter]
  calc _ ≤ ∑ r ∈ range j, ((if r ∈ I then 1 else 0) + ε / 3) := sum_le_sum fun r _ => ?_
    _ ≤ _ := by rw [sum_add_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]; linarith
  split_ifs with l m <;> try linarith [binTail_le_one h0 h1 j (r + 1)]
  have f : ⌊j * p⌋₊ < r + 1 := (Nat.floor_lt (by positivity)).2 (by simpa)
  have : (⌊j * p⌋₊ + ⌈ε / 3 * j⌉₊ : ℝ) ≤ r := by rw [mem_Ico] at m; exact_mod_cast (by omega)
  linarith [binTail_hoeffding h0 h1 hδ.le (m := j) (k := r + 1) (by push_cast; linarith [Nat.lt_floor_add_one (j * p), Nat.le_ceil (ε / 3 * j)])]

end GaussianFoundations
end
end

-- Sites/SortedChain.lean
section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Finset
variable {α β σ : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] {X Y : ℕ → α} {j r : ℕ} {a : α}

def GaussianFoundations.sorted (X : ℕ → α) : ℕ → ℕ → α
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | j + 1, r + 1 => sorted X j (r + 1) ⊔ sorted X j r ⊓ X j

@[simp] theorem GaussianFoundations.sorted_zero (X : ℕ → α) (j) : sorted X j 0 = ⊤ := by simp [sorted]
@[simp] theorem GaussianFoundations.sorted_nil (X : ℕ → α) (r) : sorted X 0 (r + 1) = ⊥ := by simp [sorted]
theorem GaussianFoundations.sorted_succ (X : ℕ → α) (j r) : sorted X (j + 1) (r + 1) = sorted X j (r + 1) ⊔ sorted X j r ⊓ X j := by simp [sorted]

theorem GaussianFoundations.sorted_eq_bot (X : ℕ → α) (h : j < r) : sorted X j r = ⊥ := by
  fun_induction sorted X j r <;> simp_all [Nat.le_of_lt]

theorem GaussianFoundations.sorted_antitone (X : ℕ → α) (j) : Antitone (sorted X j) := by
  refine antitone_nat_of_succ_le ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rintro (_ | r)
    · simp
    · rw [sorted_succ, sorted_succ]; exact sup_le_sup (ih _) (inf_le_inf_right _ (ih _))

theorem GaussianFoundations.sorted_monotone (X : ℕ → α) (r) : Monotone (sorted X · r) := monotone_nat_of_le_succ fun j => by cases r <;> simp [sorted_succ]

theorem GaussianFoundations.sorted_rel' (R : α → β → Prop) {Y : ℕ → β} (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (inf : ∀ {a b c d}, R a c → R b d → R (a ⊓ b) (c ⊓ d)) (h : ∀ i < j, R (X i) (Y i)) (h0 : 0 < r) (hr : r ≤ j) :
    R (sorted X j r) (sorted Y j r) := by
  induction j generalizing r with
  | zero => omega
  | succ j ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 h0
    replace ih r := @ih r fun i l => h i (by omega)
    have : R (sorted X j r ⊓ X j) (sorted Y j r ⊓ Y j) := by
      obtain rfl | p := r.eq_zero_or_pos
      · simpa using h j (by omega)
      · exact inf (ih r p (by omega)) (h j (by omega))
    rw [sorted_succ, sorted_succ]
    obtain l | l := lt_or_ge j (r + 1)
    · simpa [sorted_eq_bot, l]
    · exact sup (ih _ h0 l) this

theorem GaussianFoundations.sorted_rel (R : α → β → Prop) {Y : ℕ → β} (top : R ⊤ ⊤) (bot : R ⊥ ⊥) (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (inf : ∀ {a b c d}, R a c → R b d → R (a ⊓ b) (c ⊓ d)) (h : ∀ i < j, R (X i) (Y i)) (r) : R (sorted X j r) (sorted Y j r) := by
  obtain rfl | p := r.eq_zero_or_pos
  · simpa
  obtain l | l := lt_or_ge j r
  · simpa [sorted_eq_bot, l]
  · exact sorted_rel' R sup inf h p l

theorem GaussianFoundations.sorted_induction' (p : α → Prop) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (h : ∀ i < j, p (X i)) (h0 : 0 < r) (hr : r ≤ j) : p (sorted X j r) := sorted_rel' (fun a _ => p a) (Y := X) sup inf h h0 hr

theorem GaussianFoundations.sorted_induction (p : α → Prop) (top : p ⊤) (bot : p ⊥) (sup : ∀ {a b}, p a → p b → p (a ⊔ b))
    (inf : ∀ {a b}, p a → p b → p (a ⊓ b)) (h : ∀ i < j, p (X i)) (r) : p (sorted X j r) :=
  sorted_rel (fun a _ => p a) (Y := X) top bot sup inf h r

theorem GaussianFoundations.sorted_mono (h : ∀ i < j, X i ≤ Y i) (r) : sorted X j r ≤ sorted Y j r := sorted_rel (· ≤ ·) le_rfl le_rfl sup_le_sup inf_le_inf h r

theorem GaussianFoundations.sorted_congr (h : ∀ i < j, X i = Y i) (r) : sorted X j r = sorted Y j r :=
  (sorted_mono (fun i l => (h i l).le) r).antisymm (sorted_mono (fun i l => (h i l).ge) r)

theorem GaussianFoundations.sorted_one (X : ℕ → α) (j) : sorted X j 1 = (range j).sup X := by
  induction j <;> simp [sorted_succ, range_add_one, sup_comm, *]

theorem GaussianFoundations.sorted_self (X : ℕ → α) (j) : sorted X j j = (range j).inf X := by
  induction j <;> simp [sorted_succ, sorted_eq_bot, range_add_one, inf_comm, *]

theorem GaussianFoundations.sorted_le (h : ∀ i < j, X i ≤ a) (h0 : 0 < r) : sorted X j r ≤ a := (sorted_antitone X j h0).trans (by simpa [sorted_one])
theorem GaussianFoundations.le_sorted (h : ∀ i < j, a ≤ X i) (hr : r ≤ j) : a ≤ sorted X j r := le_trans (by simpa [sorted_self]) (sorted_antitone X j hr)

theorem GaussianFoundations.map_sorted (f : α → β) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (X : ℕ → α) (j r) : f (sorted X j r) = sorted (fun i => f (X i)) j r :=
  sorted_rel (f · = ·) top bot (by simp_all) (by simp_all) (fun _ _ => rfl) r

theorem GaloisConnection.l_sorted_le {l : α → β} {u : β → α} (gc : GaloisConnection l u) (X : ℕ → α) (j r) :
    l (sorted X j r) ≤ sorted (fun i => l (X i)) j r :=
  sorted_rel (l · ≤ ·) le_top gc.l_bot.le (fun h k => gc.l_sup.trans_le (sup_le_sup h k))
    (fun h k => (gc.monotone_l.map_inf_le ..).trans (inf_le_inf h k)) (fun _ _ => le_rfl) r

theorem GaussianFoundations.sum_sorted_le (p : α → Prop) (f : α → ℝ) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (hf : ∀ {a b}, p a → p b → f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (h : ∀ i < j, p (X i)) :
    ∑ r ∈ range j, f (sorted X j (r + 1)) ≤ ∑ i ∈ range j, f (X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h' i (l : i < j) := h i (by omega)
    have m r := @sorted_induction' _ _ _ X j r p sup inf h'
    have step : ∀ r ∈ range j, f (sorted X (j + 1) (r + 1)) + (f (sorted X j (r + 1) ⊓ X j) - f (sorted X j r ⊓ X j)) ≤
        f (sorted X j (r + 1)) := fun r hr => by
      rw [mem_range] at hr
      have := hf (b := sorted X j r ⊓ X j) (m (r + 1) (by omega) hr) (by
        obtain rfl | p := r.eq_zero_or_pos
        · simpa using h j (by omega)
        · exact inf (m r p hr.le) (h j (by omega)))
      rw [← inf_assoc, inf_eq_left.2 (sorted_antitone X j r.le_succ), ← sorted_succ] at this; linarith
    have := sum_le_sum step
    rw [sum_add_distrib, sum_range_sub fun r => f (sorted X j r ⊓ X j), sorted_zero, top_inf_eq] at this
    rw [sum_range_succ, sum_range_succ, sorted_succ, sorted_eq_bot X j.lt_add_one, bot_sup_eq]; linarith [ih h']

theorem GaussianFoundations.sum_sorted (p : α → Prop) (f : α → ℝ) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (hf : ∀ {a b}, p a → p b → f (a ⊔ b) + f (a ⊓ b) = f a + f b) (h : ∀ i < j, p (X i)) :
    ∑ r ∈ range j, f (sorted X j (r + 1)) = ∑ i ∈ range j, f (X i) :=
  (sum_sorted_le p f sup inf (fun h k => (hf h k).le) h).antisymm <| by
    simpa using sum_sorted_le p (-f ·) sup inf (fun h k => by linarith [hf h k]) h

section
variable [RankLattice α] (X Y : ℕ → α) (j : ℕ)

theorem GaussianFoundations.sum_rk_sorted : ∑ r ∈ range j, rk (sorted X j (r + 1)) = ∑ i ∈ range j, rk (X i) :=
  sum_sorted (fun _ => True) rk (by simp) (by simp) (fun _ _ => rk_sup_add_inf ..) (by simp)

theorem GaussianFoundations.sum_excess_sorted_le₂ : ∑ r ∈ range j, exc (sorted X j (r + 1)) (sorted Y j (r + 1)) ≤ ∑ i ∈ range j, exc (X i) (Y i) := by
  simp only [exc, sum_sub_distrib, sum_rk_sorted]
  rw [← sum_rk_sorted fun i => X i ⊔ Y i]; gcongr; apply rk_mono
  exact sup_le (sorted_mono (by simp) _) (sorted_mono (by simp) _)

theorem GaussianFoundations.sum_dist_sorted_le : ∑ r ∈ range j, dist (sorted X j (r + 1)) (sorted Y j (r + 1)) ≤ ∑ i ∈ range j, dist (X i) (Y i) := by
  simp only [dist_eq_excess_add_excess, sum_add_distrib]; exact add_le_add (sum_excess_sorted_le₂ ..) (sum_excess_sorted_le₂ ..)

end

def GaussianFoundations.atLeast (s : Finset σ) (X : σ → α) (k : ℕ) : α := (s.powersetCard k).sup fun t => t.inf X

variable {s t : Finset σ} {X Y : σ → α} {k : ℕ}

theorem GaussianFoundations.atLeast_le_iff : atLeast s X k ≤ a ↔ ∀ t ⊆ s, #t = k → t.inf X ≤ a := by simp [atLeast]

theorem GaussianFoundations.inf_le_atLeast (h : t ⊆ s) (hk : k ≤ #t) : t.inf X ≤ atLeast s X k :=
  let ⟨u, l, e⟩ := exists_subset_card_eq hk; (inf_mono l).trans (atLeast_le_iff.1 le_rfl u (l.trans h) e)

@[simp] theorem GaussianFoundations.atLeast_zero : atLeast s X 0 = ⊤ := by simp [atLeast]
theorem GaussianFoundations.atLeast_one : atLeast s X 1 = s.sup X := by simp [atLeast, powersetCard_one, Function.comp_def]
@[simp] theorem GaussianFoundations.atLeast_card : atLeast s X #s = s.inf X := by simp [atLeast]
theorem GaussianFoundations.atLeast_eq_bot (h : #s < k) : atLeast s X k = ⊥ := by simp [atLeast, powersetCard_eq_empty.2 h]
@[simp] theorem GaussianFoundations.atLeast_empty : atLeast ∅ X (k + 1) = ⊥ := atLeast_eq_bot (by simp)

theorem GaussianFoundations.atLeast_antitone (s : Finset σ) (X : σ → α) : Antitone (atLeast s X) := fun _ _ l =>
  atLeast_le_iff.2 fun _ h e => inf_le_atLeast h (e ▸ l)

theorem GaussianFoundations.atLeast_mono (l : s ⊆ t) (h : ∀ i ∈ s, X i ≤ Y i) (k) : atLeast s X k ≤ atLeast t Y k :=
  atLeast_le_iff.2 fun _ m e => (inf_mono_fun fun i hi => h i (m hi)).trans (inf_le_atLeast (m.trans l) e.ge)

theorem GaussianFoundations.atLeast_congr (h : ∀ i ∈ s, X i = Y i) (k) : atLeast s X k = atLeast s Y k :=
  (atLeast_mono le_rfl (fun i l => (h i l).le) k).antisymm (atLeast_mono le_rfl (fun i l => (h i l).ge) k)

theorem GaussianFoundations.atLeast_map {τ : Type*} (e : τ ↪ σ) (s : Finset τ) : atLeast (s.map e) X k = atLeast s (fun i => X (e i)) k := by
  simp only [atLeast, powersetCard_map, sup_map]; exact sup_congr rfl fun t _ => inf_map t e X

theorem GaussianFoundations.atLeast_insert [DecidableEq σ] {i : σ} (h : i ∉ s) :
    atLeast (insert i s) X (k + 1) = atLeast s X (k + 1) ⊔ (s.powersetCard k).sup fun t => t.inf X ⊓ X i := by
  simp [atLeast, powersetCard_succ_insert h, sup_union, Function.comp_def, inf_comm]

theorem GaussianFoundations.atLeast_le_sorted (X : ℕ → α) (j k) : atLeast (range j) X k ≤ sorted X j k := by
  fun_induction sorted X j k with
  | case1 | case2 => simp
  | case3 j k h h' =>
    rw [range_add_one, atLeast_insert (by simp)]
    exact sup_le_sup h (Finset.sup_le fun t m => inf_le_inf_right _ ((le_sup (f := fun t => t.inf X) m).trans h'))

end
end

-- Sites/Words.lean
section
namespace GaussianFoundations
open Finset Lin.Sub
variable {L L' : Lin} {ι κ : Type} {σ : Type*} [Finite ι] [Finite κ] {s t : Finset σ} {j k : ℕ}

protected theorem Class.sorted (P : Class L) {X : ℕ → L.Sub ι} (h : ∀ i < j, P (X i)) : P (sorted X j k) :=
  sorted_induction (P ·) P.top P.bot P.sup P.inf h k

protected theorem Class.atLeast (P : Class L) {X : σ → L.Sub ι} (h : ∀ i ∈ s, P (X i)) : P (atLeast s X k) :=
  P.finsetSup fun _ m => P.finsetInf fun i l => h i ((mem_powersetCard.1 m).1 l)

@[simp] protected theorem Hom.map_sorted (φ : Hom L L') (X : ℕ → L.Sub ι) : φ (sorted X j k) = sorted (fun i => φ (X i)) j k :=
  map_sorted (φ ·) φ.map_top φ.map_bot φ.map_sup φ.map_inf ..

@[simp] theorem Hom.map_atLeast (φ : Hom L L') (X : σ → L.Sub ι) : φ (atLeast s X k) = atLeast s (fun i => φ (X i)) k := by simp [atLeast]

theorem pow_sorted (B : ℕ → L.Sub Unit) : (sorted B j k).pow ι = sorted (fun i => (B i).pow ι) j k :=
  map_sorted _ pow_top pow_bot Lin.Sub.pow_sup Lin.Sub.pow_inf ..

theorem pow_atLeast (B : σ → L.Sub Unit) : (atLeast s B k).pow ι = atLeast s (fun i => (B i).pow ι) k := by
  simp [atLeast, pow_finsetSup, pow_finsetInf]

section
variable [Sited L] {S T : Set Site} {g : σ → Equiv.Perm Site} {X : L.Sub ι} {Y : L.Sub κ}

theorem Copies.indep (c : Copies S T g) (hX : On T X) (hY : On T Y) : Pairwise fun a b => Indep (perm (g a) X) (perm (g b) Y) :=
  fun _ _ n => On.indep (On.image hX _) (On.image hY _) (c.pairwise n)

theorem Copies.indep_shared (c : Copies S T g) (hX : On S X) (hY : On T Y) (a) : Indep X (perm (g a) Y) :=
  On.indep hX (On.image hY _) (c.shared a)

theorem Indep.finsetInf {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (s.inf X) Y := (Apart Y).finsetInf h
theorem Indep.finsetSup {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (s.sup X) Y := (Apart Y).finsetSup h
protected theorem Indep.atLeast {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (atLeast s X k) Y := (Apart Y).atLeast h
protected theorem Indep.sorted {X : ℕ → L.Sub ι} (h : ∀ i < j, Indep (X i) Y) : Indep (sorted X j k) Y := (Apart Y).sorted h

end

variable [Tensor L] {B : σ → L.Sub Unit} {p : ℝ}

private theorem split [DecidableEq σ] {i} {R : σ → σ → Prop} (n : i ∉ s) (h : Set.Pairwise ↑(insert i s) R) :
    Set.Pairwise s R ∧ ∀ a ∈ s, R a i := ⟨h.mono (by simp), fun a m => h (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n)⟩

theorem atLeast_insert_indep [DecidableEq σ] {i} (n : i ∉ s) (h : ∀ a ∈ s, Indep (B a) (B i)) :
    atLeast (insert i s) B (k + 1) = atLeast s B (k + 1) ⊔ atLeast s B k ⊓ B i := by
  rw [atLeast_insert n]; congr 1
  exact (isProduct_inf.finsetSup fun t m => Indep.finsetInf fun a l => h a ((mem_powersetCard.1 m).1 l)).symm

theorem rk_atLeast_insert [DecidableEq σ] {i} (n : i ∉ s) (h : ∀ a ∈ s, Indep (B a) (B i)) :
    rk (atLeast (insert i s) B (k + 1)) = (1 - rk (B i)) * rk (atLeast s B (k + 1)) + rk (B i) * rk (atLeast s B k) := by
  have := rk_sup_inf_pow (.atLeast h) (.atLeast h) (atLeast_antitone s B k.le_succ)
  rw [pow_unit] at this; rw [atLeast_insert_indep n h, this]; ring

section
variable (h : Set.Pairwise s fun a b => Indep (B a) (B b))
include h

theorem rk_finsetInf_indep : rk (s.inf B) = ∏ a ∈ s, rk (B a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih => rw [inf_insert, prod_insert n, (Indep.finsetInf (split n h).2).symm.rk_inf, ih (split n h).1]

theorem rk_finsetSup_indep : rk (s.sup B) = 1 - ∏ a ∈ s, (1 - rk (B a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih => rw [sup_insert, prod_insert n, (Indep.finsetSup (split n h).2).symm.rk_sup, ih (split n h).1, sub_sub_cancel]

theorem rk_atLeast_le (h1 : p ≤ 1) (hp : ∀ a ∈ s, rk (B a) ≤ p) (k) : rk (atLeast s B k) ≤ binTail p #s k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp
  | insert i s n ih =>
    obtain _ | k := k
    · simp
    rw [forall_mem_insert] at hp
    replace ih k := sub_nonneg.2 (ih (split n h).1 hp.2 k)
    rw [rk_atLeast_insert n (split n h).2, card_insert_of_notMem n, binTail_succ]
    linarith [mul_nonneg (sub_nonneg.2 h1) (ih (k + 1)), mul_nonneg ((rk_nonneg _).trans hp.1) (ih k),
      mul_nonneg (sub_nonneg.2 hp.1) (sub_nonneg.2 (rk_mono (atLeast_antitone s B (k.le_add_right 1))))]

theorem le_rk_atLeast (h0 : 0 ≤ p) (hp : ∀ a ∈ s, p ≤ rk (B a)) (k) : binTail p #s k ≤ rk (atLeast s B k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp
  | insert i s n ih =>
    obtain _ | k := k
    · simp
    rw [forall_mem_insert] at hp
    replace ih k := sub_nonneg.2 (ih (split n h).1 hp.2 k)
    rw [rk_atLeast_insert n (split n h).2, card_insert_of_notMem n, binTail_succ]
    linarith [mul_nonneg (sub_nonneg.2 (hp.1.trans (rk_le_one _))) (ih (k + 1)), mul_nonneg h0 (ih k),
      mul_nonneg (sub_nonneg.2 hp.1) (sub_nonneg.2 (rk_mono (atLeast_antitone s B (k.le_add_right 1))))]

theorem rk_atLeast (hp : ∀ a ∈ s, rk (B a) = p) (k) : rk (atLeast s B k) = binTail p #s k := by
  obtain rfl | ⟨a, m⟩ := s.eq_empty_or_nonempty
  · cases k <;> simp
  exact (rk_atLeast_le h (hp a m ▸ rk_le_one _) (fun a m => (hp a m).le) k).antisymm
    (le_rk_atLeast h (hp a m ▸ rk_nonneg _) (fun a m => (hp a m).ge) k)

variable [DecidableEq σ] (l : t ⊆ s)
include l

theorem indep_word : ∀ a ∈ s \ t, Indep (t.inf B) (B a) := fun _ m =>
  .finsetInf fun _ k => h (l k) (mem_sdiff.1 m).1 (ne_of_mem_of_not_mem k (mem_sdiff.1 m).2)

omit h l in
theorem word_le_sup {u : Finset σ} (l : u ⊆ s) (n : ¬u ⊆ t) : u.inf B ≤ (s \ t).sup B :=
  let ⟨_, m, n⟩ := not_subset.1 n; (inf_le m).trans (le_sup (mem_sdiff.2 ⟨l m, n⟩))

theorem word_inf_atLeast : t.inf B ⊓ atLeast s B (#t + 1) = t.inf B ⊓ (s \ t).sup B := by
  refine le_antisymm (inf_le_inf_left _ (atLeast_le_iff.2 fun u l e => word_le_sup l fun m => by have := card_le_card m; omega))
    (le_inf inf_le_left ((isProduct_inf.flip.finsetSup (indep_word h l)).trans_le (Finset.sup_le fun a m => ?_)))
  rw [mem_sdiff] at m
  rw [inf_comm, ← inf_insert]; exact inf_le_atLeast (insert_subset m.1 l) (by simp [m.2])

theorem exc_inf_atLeast_eq_prod_mul_prod : exc (t.inf B) (atLeast s B (#t + 1)) = (∏ a ∈ t, rk (B a)) * ∏ a ∈ s \ t, (1 - rk (B a)) := by
  rw [excess_eq_rank_sub_rank_inf₂, word_inf_atLeast h l, (Indep.finsetSup fun a m => (indep_word h l a m).symm).symm.rk_inf,
    rk_finsetInf_indep (h.mono l), rk_finsetSup_indep (h.mono (coe_subset.2 sdiff_subset))]; ring

end

variable {B : ℕ → L.Sub Unit} {N N' : L.Sub ι}

theorem sorted_eq_atLeast (h : Set.Pairwise (range j) fun a b => Indep (B a) (B b)) (k) : sorted B j k = atLeast (range j) B k := by
  fun_induction sorted B j k with
  | case1 | case2 => simp
  | case3 j k e e' =>
    rw [range_add_one] at h ⊢
    have := split (by simp) h
    rw [atLeast_insert_indep (by simp) this.2, e this.1, e' this.1]

theorem rk_sorted (h : Pairwise fun a b => Indep (B a) (B b)) (hp : ∀ a, rk (B a) = p) (j k) : rk (sorted B j k) = binTail p j k := by
  rw [sorted_eq_atLeast (h.set_pairwise _), rk_atLeast (h.set_pairwise _) fun a _ => hp a, card_range]

protected theorem Copies.rk_sorted {S T : Set Site} {g : ℕ → Equiv.Perm Site} (c : Copies S T g) {B : L.Sub Unit} (h : On T B) (j k) :
    rk (sorted (fun i => perm (g i) B) j k) = binTail (rk B) j k := rk_sorted (c.indep h h) (by simp) j k

theorem sorted_layer (h : ∀ i < j, Indep N (B i)) (h' : ∀ i < j, Indep N' (B i)) (l : N' ≤ N) (h0 : 0 < k) (hk : k ≤ j) :
    sorted (fun i => N' ⊔ N ⊓ (B i).pow ι) j k = N' ⊔ N ⊓ (sorted B j k).pow ι := by
  refine (sorted_rel' (fun X (Q : L.Sub Unit) => X = N' ⊔ N ⊓ Q.pow ι ∧ Indep N Q ∧ Indep N' Q) ?_ ?_ (fun i m => ⟨rfl, h i m, h' i m⟩) h0 hk).1
  all_goals rintro _ _ Q R ⟨rfl, q, q'⟩ ⟨rfl, r, r'⟩
  · exact ⟨by rw [inf_pow_sup q r, ← sup_sup_distrib_left], q.sup_right r, q'.sup_right r'⟩
  · exact ⟨by simpa using (isProduct_inf_pow.flip.layer_inf q q' r r' l).symm, q.inf_right r, q'.inf_right r'⟩

theorem sorted_inf_pow (h : ∀ i < j, Indep N (B i)) (h0 : 0 < k) : sorted (fun i => N ⊓ (B i).pow ι) j k = N ⊓ (sorted B j k).pow ι := by
  obtain l | l := lt_or_ge j k
  · simp [sorted_eq_bot, l]
  · simpa using sorted_layer h (by simp) bot_le h0 l

theorem sorted_sup_pow (h : ∀ i < j, Indep N (B i)) (hk : k ≤ j) : sorted (fun i => N ⊔ (B i).pow ι) j k = N ⊔ (sorted B j k).pow ι := by
  obtain rfl | l := k.eq_zero_or_pos
  · simp
  · simpa using sorted_layer (by simp) h le_top l hk

end GaussianFoundations
end

-- Sites/PermutationStableClasses.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Set

section lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem exists_chain_of_dense [CompleteSpace α] {p : Set α} (hp : IsClosed p) (bot : ⊥ ∈ p) (top : ⊤ ∈ p)
    (h : ∀ a ∈ p, ∀ b ∈ p, a < b → ∃ c ∈ p, a < c ∧ c < b) : ∃ C ⊆ p, IsChain (· ≤ ·) C ∧ Icc 0 (rk (⊤ : α)) ⊆ rk '' C := by
  obtain ⟨C, ⟨sub, ch⟩, max⟩ := zorn_subset {C : Set α | C ⊆ p ∧ IsChain (· ≤ ·) C} fun F hF c =>
    ⟨⋃₀ F, ⟨sUnion_subset fun _ m => (hF m).1, (pairwise_sUnion c.directedOn).2 fun _ m => (hF m).2⟩, fun _ => subset_sUnion_of_mem⟩
  have mem {a} (m : a ∈ p) (k : ∀ b ∈ C, a ≤ b ∨ b ≤ a) : a ∈ C :=
    max (y := insert a C) ⟨insert_subset m sub, ch.insert fun b m _ => k b m⟩ (subset_insert ..) (mem_insert ..)
  have cl : IsClosed C := isClosed_of_closure_subset fun a m => mem (closure_minimal sub hp m) fun b k =>
    closure_minimal (t := Iic b ∪ Ici b) (fun _ m => ch.total m k) (isClosed_Iic.union isClosed_Ici) m
  have iso : Isometry fun a : C => rk a.1 := .of_dist_eq fun a b => by
    obtain l | l := ch.total a.2 b.2
    · rw [Subtype.dist_eq, dist_of_le l, dist_comm]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono l))
    · rw [dist_comm a, Subtype.dist_eq, dist_of_le l]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono l))
  have := cl.completeSpace_coe
  have closed : IsClosed (rk '' C) := image_eq_range rk C ▸ iso.isClosedEmbedding.isClosed_range
  refine ⟨C, sub, ch, fun t m => ?_⟩
  obtain ⟨_, ⟨⟨a, ma, rfl⟩, la⟩, ha⟩ := ((isCompact_Icc (a := 0) (b := t)).inter_left closed).exists_isGreatest
    ⟨0, ⟨⊥, mem bot (by simp), rk_bot⟩, le_rfl, m.1⟩
  obtain ⟨_, ⟨⟨b, mb, rfl⟩, lb⟩, hb⟩ := ((isCompact_Icc (a := t) (b := rk (⊤ : α))).inter_left closed).exists_isLeast
    ⟨_, ⟨⊤, mem top (by simp), rfl⟩, m.2, le_rfl⟩
  have le {a b} (ma : a ∈ C) (mb : b ∈ C) (l : rk a ≤ rk b) : a ≤ b := (ch.total ma mb).elim id fun k => (eq_of_le_of_rk_le k l).ge
  have side c (mc : c ∈ C) : c ≤ a ∨ b ≤ c := (le_total (rk c) t).imp (fun l => le mc ma (ha ⟨⟨c, mc, rfl⟩, rk_nonneg c, l⟩))
    fun l => le mb mc (hb ⟨⟨c, mc, rfl⟩, l, rk_mono le_top⟩)
  obtain rfl | l := (le ma mb (la.2.trans lb.1)).eq_or_lt
  · exact ⟨a, ma, la.2.antisymm lb.1⟩
  obtain ⟨c, pc, l, l'⟩ := h a (sub ma) b (sub mb) l
  exact ((side c (mem pc fun d md => (side d md).symm.imp l'.le.trans l.le.trans')).elim l.not_ge l'.not_ge).elim

end lattice

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y : L.Sub κ} {Q Q' : L.Sub Unit} {A : Set Site} {t : ℝ}

structure IsScale [Ranked L] (F : ℝ → L.Sub Unit) : Prop where
  mono : Monotone F
  rk_eq {t : ℝ} : 0 ≤ t → t ≤ 1 → rk (F t) = t

namespace IsScale
variable [Ranked L] {F : ℝ → L.Sub Unit} (h : IsScale F)
include h

theorem eq_bot (l : t ≤ 0) : F t = ⊥ := le_bot_iff.1 ((h.mono l).trans (rk_eq_zero.1 (h.rk_eq le_rfl zero_le_one)).le)
theorem eq_top (l : 1 ≤ t) : F t = ⊤ := eq_of_le_of_rk_le le_top (by simpa [h.rk_eq zero_le_one le_rfl] using rk_mono (h.mono l))

theorem rk_eq_max (t) : rk (F t) = max 0 (min 1 t) := by
  obtain l | l := le_total t 0
  · simp [h.eq_bot l, l]
  obtain k | k := le_total t 1
  · simp [h.rk_eq l k, l, k]
  · simp [h.eq_top k, k]

theorem lipschitz : LipschitzWith 1 F := .mk_one fun s t => by
  wlog l : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t s (le_of_not_ge l)
  rw [dist_of_le (h.mono l), h.rk_eq_max, h.rk_eq_max, Real.dist_eq]; grind

protected theorem continuous : Continuous F := h.lipschitz.continuous

end IsScale

variable [Tensor L]

structure Class.IsCopyClosedClass (P : Class L) : Prop where
  closed : P.Closed
  perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X)

structure Class.Ample (P : Class L) : Prop extends P.IsCopyClosedClass where
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ

namespace Class.IsCopyClosedClass
variable {P : Class L} (h : P.IsCopyClosedClass)
include h

theorem of_layer (i : Indep X Q) (i' : Indep X Q') (l : Q' < Q) (m : P (Q'.pow ι ⊔ X ⊓ Q.pow ι)) : P X := by
  obtain ⟨S, T, cS, cT, d, oX, o⟩ := (show Indep X (Q.prod Q') by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))).exists_countable
  have oQ : On T Q := by simpa using (On T).map (f := .fst) o
  have oQ' : On T Q' := by simpa using (On T).map (f := .snd) o
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS cT cS d
  obtain ⟨t, l', l⟩ := exists_between (rk_strictMono l)
  have t0 := (rk_nonneg _).trans_lt l'
  have lim := (tendsto_binTail_one (rk_nonneg Q) (rk_le_one Q) l (k := fun j => ⌈t * j⌉₊)
    (.of_forall fun j => (Nat.ceil_lt_add_one (by positivity)).le)).const_sub 1
  have lim' := tendsto_binTail_zero (rk_nonneg Q') (rk_le_one Q') l' (.of_forall fun j => Nat.le_ceil (t * j))
  refine (h.closed ι).mem_of_tendsto (b := atTop) (f := fun j : ℕ => sorted (fun a => Sited.perm (g a) (Q'.pow ι ⊔ X ⊓ Q.pow ι)) j ⌈t * j⌉₊)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [sub_self, mul_zero, add_zero] using (lim'.const_mul (Nat.card ι : ℝ)).add (lim.const_mul (rk X)))))
    (.of_forall fun j => P.sorted fun a _ => h.perm _ m)
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Hom.map_sup, Hom.map_inf, Lax.map_pow, On.fixed oX (c.fix _), dist_eq_excess_add_excess]
  rw [← c.rk_sorted oQ, ← c.rk_sorted oQ', ← rk_pow]
  gcongr
  · refine (excess_mono₃ (sorted_mono (Y := fun a => X ⊔ (Sited.perm (g a) Q').pow ι) (fun _ _ => by order) _) le_rfl).trans ?_
    grw [sorted_sup_pow (fun a _ => c.indep_shared oX oQ' a) (Nat.ceil_le.2 (mul_le_of_le_one_left j.cast_nonneg (l.le.trans (rk_le_one Q)))),
      excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂]
  · rw [← exc_pow_eq_rk_mul_one_sub (.symm (.sorted fun a _ => (c.indep_shared oX oQ a).symm))]
    refine (excess_mono₃ le_rfl (sorted_mono (fun _ _ => le_sup_right) _)).trans ?_
    grw [sorted_inf_pow (fun a _ => c.indep_shared oX oQ a) (by positivity), excess_inf_le₂, excess_self₃, zero_add]

theorem of_inf_pow (i : Indep X Q) (n : Q ≠ ⊥) (m : P (X ⊓ Q.pow ι)) : P X := h.of_layer i .bot_right n.bot_lt (by simpa)

theorem of_sup_pow (i : Indep X Q) (n : Q ≠ ⊤) (m : P (X ⊔ Q.pow ι)) : P X := h.of_layer .top_right i n.lt_top (by simpa [sup_comm] using m)

theorem of_tens (i : Indep X Y) (n : Y ≠ ⊥) (m : P (X.tens Y)) : P X := by
  obtain ⟨k, n⟩ : ∃ k, Y.map (.pull fun _ : Unit => k) ≠ ⊥ := by
    contrapose! n
    exact le_bot_iff.1 fun y m => mem_bot.2 (funext fun k => by simpa using congrFun (mem_bot.1 ((n k).le ⟨y, m, rfl⟩)) ())
  refine h.of_inf_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) n ?_
  rw [← tens_unit, tens_map i]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))

theorem of_tens_right (i : Indep X Y) (n : X ≠ ⊥) (m : P (X.tens Y)) : P Y := h.of_tens i.symm n (tens_comm X Y ▸ P.reindex m)

end Class.IsCopyClosedClass

namespace Class.Ample
variable {P : Class L} (h : P.Ample)
include h

theorem exists_packing (ι : Type) [Finite ι] [Nonempty ι] (hA : A.Countable) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ ∧ On Aᶜ Φ :=
  let ⟨Φ, p, m⟩ := h.packing ι; let ⟨g, o⟩ := exists_on_compl hA Φ; ⟨_, p.perm g, h.perm g m, o⟩

variable [Complete L]

theorem exists_scale (hA : A.Countable) : ∃ F : ℝ → L.Sub Unit, IsScale F ∧ (∀ t, P (F t)) ∧
    ∃ T : Set Site, T.Countable ∧ Disjoint A T ∧ ∀ t, On T (F t) := by
  obtain ⟨C, sub, ch, all⟩ := exists_chain_of_dense (h.closed Unit) P.bot P.top fun X mX Y mY l => by
    obtain ⟨S, c, oX, oY⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨Φ, p, m, o⟩ := h.exists_packing Bool c
    have e := rk_sup_inf_pow (On.indep_compl oY o).base (On.indep_compl oX o).base l.le
    have := rk_strictMono l
    simp [p.rk_base] at e
    exact ⟨_, P.sup mX (P.inf mY (P.packBase m)), le_sup_left.lt_of_ne (ne_of_apply_ne rk (by linarith)),
      (sup_le l.le inf_le_left).lt_of_ne (ne_of_apply_ne rk (by linarith))⟩
  choose F m e using fun t : ℝ => all (a := max 0 (min 1 t)) (by simp)
  have s : IsScale F := ⟨fun s t l => (ch.total (m s) (m t)).elim id fun k => (eq_of_le_of_rk_le k (by rw [e, e]; gcongr)).ge,
    fun l k => by simp [e, l, k]⟩
  obtain ⟨T, c, o⟩ := exists_on_of_continuous s.continuous
  obtain ⟨g, d⟩ := Site.exists_disjoint c hA
  exact ⟨fun t => Sited.perm g (F t), ⟨fun _ _ l => Lax.mono _ (s.mono l), fun l k => by simp [s.rk_eq l k]⟩, fun t => h.perm g (sub (m t)),
    _, c.image g, d, fun t => On.image (o t) g⟩

theorem exists_rk (hA : A.Countable) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ Q : L.Sub Unit, P Q ∧ On Aᶜ Q ∧ rk Q = t :=
  let ⟨F, s, m, _, _, d, o⟩ := h.exists_scale hA; ⟨F t, m t, On.compl (o t) d, s.rk_eq h0 h1⟩

end Class.Ample
end GaussianFoundations
end
end

-- Ultralimits/Basic.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Lax.Surjective (φ : Lax L L') : Prop := ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), ∃ X, φ X = Y

theorem Lax.Surjective.comp {ψ : Lax L' L''} {φ : Lax L L'} (hψ : ψ.Surjective) (hφ : φ.Surjective) : (ψ.comp φ).Surjective := by
  intro ι _ Z; obtain ⟨Y, rfl⟩ := hψ Z; obtain ⟨X, rfl⟩ := hφ Y; exact ⟨X, rfl⟩

theorem Hom.exists_lax (φ : Hom L L') (hφ : φ.Surjective) (ψ : Lax L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Lax L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨F, e⟩ : ∃ F : ∀ {ι : Type} [Finite ι], L'.Sub ι → L''.Sub ι, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), F (φ X) = ψ X :=
    ⟨fun Y => ψ (hφ Y).choose, fun X => (h _ _ (hφ _).choose_spec.le).antisymm (h _ _ (hφ _).choose_spec.ge)⟩
  refine ⟨⟨F, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊤, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊥, ?_⟩, e⟩
  intro ι κ _ _ f X Y l
  obtain ⟨X, rfl⟩ := hφ X; obtain ⟨Y, rfl⟩ := hφ Y
  rw [e, e]; exact (h _ _ (by simpa using l)).trans (ψ.comap_le Y f)

theorem Hom.exists_hom (φ : Hom L L') (hφ : φ.Surjective) (ψ : Hom L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Hom L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨χ, e⟩ := φ.exists_lax hφ ψ.toLax h
  refine ⟨⟨χ, fun f X => ?_, fun f X => ?_⟩, e⟩ <;> obtain ⟨X, rfl⟩ := hφ X
  · rw [← φ.map_map, e, e, ψ.map_map]
  · rw [← φ.map_comap, e, e, ψ.map_comap]

theorem Lin.exists_image {M : Type} [AddCommGroup M] (F : ∀ {ι : Type} [Finite ι], L.Sub ι → AddSubgroup (ι → M))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f.app)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f.app) :
    ∃ (L' : Lin) (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y ↔ F X ≤ F Y := by
  let L' : Lin :=
    { M, IsSub := fun {ι} A => ∃ (_ : Finite ι) (X : L.Sub ι), F X = A
      top := fun {ι} _ => ⟨‹_›, _, (comap (0 : Mat ι ι) ⊤).trans (by ext; simp)⟩
      inf := by rintro ι _ _ _ ⟨_, X, rfl⟩ ⟨_, Y, rfl⟩; exact ⟨_, _, inf X Y⟩
      map := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, map f X⟩
      comap := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, comap f X⟩ }
  refine ⟨L', .mk' (fun X => ⟨F X, _, X, rfl⟩) (fun X Y => ext (AddSubgroup.ext_iff.1 (inf X Y)))
    (fun f X => ext (AddSubgroup.ext_iff.1 (map f X))) (fun f X => ext (AddSubgroup.ext_iff.1 (comap f X))), ?_, fun _ _ => .rfl⟩
  rintro ι _ ⟨_, _, X, rfl⟩; exact ⟨X, rfl⟩

abbrev Ranked.of (r : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ) (top : r (⊤ : L.Sub Unit) = 1)
    (exact : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), r (X ⊓ ker f) + r (X.map f) = r X)
    (mono : ∀ {ι : Type} [Finite ι], StrictMono (r (ι := ι))) : Ranked L where
  rank {ι} X := by classical exact if _ : Finite ι then r X else 0
  rank_top := (dite_eq_left (c := Finite Unit) inferInstance).trans top
  rank_exact f X := by rw [dite_eq_left ‹_›, dite_eq_left ‹_›, dite_eq_left ‹_›, exact]
  rank_strictMono := by intro ι _ X Y h; dsimp only; rw [dite_eq_left ‹_›, dite_eq_left ‹_›]; exact mono h

theorem Ranked.rk_of (r : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ) (top exact mono) (X : L.Sub ι) :
    letI := Ranked.of @r top @exact @mono; rk X = r X := dite_eq_left ‹Finite ι›

section Module
variable (R : Type*) [Ring R] {M : Type} [AddCommGroup M] [Module R M]

@[simp] theorem Mat.app_smul {ι κ : Type} (f : Mat ι κ) (r : R) (x : ι → M) : f.app (r • x) = r • f.app x :=
  funext (f.app_natural (DistribSMul.toAddMonoidHom M r) x)

def Mat.linearMap {ι κ : Type} (f : Mat ι κ) : (ι → M) →ₗ[R] (κ → M) := { f.app with map_smul' := f.app_smul R }

@[simp] theorem Mat.linearMap_apply {ι κ : Type} (f : Mat ι κ) (x : ι → M) : f.linearMap R x = f.app x := rfl

variable (M) in
abbrev Lin.ofModule : Lin where
  M := M
  IsSub X := ∀ (r : R), ∀ x ∈ X, r • x ∈ X
  top _ _ _ := trivial
  inf h h' r x m := ⟨h r x m.1, h' r x m.2⟩
  map f _ h r := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, h r x m, by simp⟩
  comap f _ h r x m := by simpa using h r _ m

variable {R}

def Lin.Sub.ofModule {ι : Type} : Submodule R (ι → M) ≃o (Lin.ofModule R M).Sub ι where
  toFun X := ⟨X.toAddSubgroup, fun r _ => X.smul_mem r⟩
  invFun X := ⟨X.group.toAddSubmonoid, X.isSub⟩
  map_rel_iff' := .rfl

@[simp] theorem Lin.Sub.mem_ofModule {ι : Type} {X : Submodule R (ι → M)} {x : ι → M} : x ∈ ofModule X ↔ x ∈ X := .rfl
@[simp] theorem Lin.Sub.mem_ofModule_symm {ι : Type} {X : (Lin.ofModule R M).Sub ι} {x : ι → M} : x ∈ ofModule.symm X ↔ x ∈ X := .rfl
theorem Lin.Sub.map_ofModule (f : Mat ι κ) (X : Submodule R (ι → M)) : (ofModule X).map f = ofModule (X.map (f.linearMap R)) := rfl
theorem Lin.Sub.comap_ofModule (f : Mat ι κ) (X : Submodule R (κ → M)) : (ofModule X).comap f = ofModule (X.comap (f.linearMap R)) := rfl

end Module

namespace Class
variable (P : Class L)

def lin : Lin where
  M := L.M
  IsSub {ι} A := ∃ (_ : Finite ι) (h : L.IsSub A), P ⟨A, h⟩
  top := ⟨_, _, P.top⟩
  inf := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, P.inf h h'⟩
  map f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.map (f := f) h⟩
  comap f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.comap (f := f) h⟩

def incl : Hom P.lin L := .mk' (fun X => ⟨X.group, X.isSub.2.1⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

def toLin (X : L.Sub ι) (h : P X) : P.lin.Sub ι := ⟨X.group, _, X.isSub, h⟩

@[simp] theorem incl_mem (X : P.lin.Sub ι) : P (P.incl X) := X.isSub.2.2
@[simp] theorem incl_toLin (X : L.Sub ι) (h : P X) : P.incl (P.toLin X h) = X := rfl
@[simp] theorem toLin_incl (X : P.lin.Sub ι) (h) : P.toLin (P.incl X) h = X := rfl
@[simp] theorem incl_le_iff {X Y : P.lin.Sub ι} : P.incl X ≤ P.incl Y ↔ X ≤ Y := .rfl
@[simp] theorem incl_eq_iff {X Y : P.lin.Sub ι} : P.incl X = P.incl Y ↔ X = Y := by simp only [le_antisymm_iff, incl_le_iff]

theorem range_incl : Set.range (fun X : P.lin.Sub ι => P.incl X) = {X | P X} :=
  Set.ext fun X => ⟨by rintro ⟨X, rfl⟩; exact P.incl_mem X, fun h => ⟨P.toLin X h, rfl⟩⟩

variable [Ranked L]

instance : Ranked P.lin where
  rank X := Ranked.rank (L := L) ⟨X.group, X.isSub.2.1⟩
  rank_top := Ranked.rank_top (L := L)
  rank_exact f X := rk_exact f (P.incl X)
  rank_strictMono := by intro ι _ X Y h; exact rk_strictMono (a := P.incl X) (b := P.incl Y) h

def emb : Emb P.lin L := ⟨P.incl, fun _ => rfl⟩

@[simp] theorem emb_apply (X : P.lin.Sub ι) : P.emb X = P.incl X := rfl
@[simp] theorem rk_incl (X : P.lin.Sub ι) : rk (P.incl X) = rk X := rfl
@[simp] theorem rk_toLin (X : L.Sub ι) (h : P X) : rk (P.toLin X h) = rk X := rfl
@[simp] theorem excess_incl (X Y : P.lin.Sub ι) : exc (P.incl X) (P.incl Y) = exc X Y := rfl
@[simp] theorem dist_incl (X Y : P.lin.Sub ι) : dist (P.incl X) (P.incl Y) = dist X Y := rfl

theorem complete_lin [Complete L] (h : P.Closed) : Complete P.lin :=
  ⟨fun {ι} _ => (P.emb.isometry (ι := ι)).isUniformInducing.completeSpace (P.range_incl (ι := ι) ▸ h ι).isComplete⟩

end Class
end GaussianFoundations
end
end

-- Ultralimits/SiteAction.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Equiv
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S T A B : Set Site}

theorem Site.exists_move_off (hS : S.Countable) (hA : A.Countable) (hB : B.Countable) (d : Disjoint S B) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ Disjoint B (g '' A) := by
  obtain ⟨g, fix, h⟩ := exists_copy (T := A \ S) hS (hA.mono fun _ h => h.1) hB Set.disjoint_sdiff_right
  refine ⟨g, fix, (d.symm.union_right h).mono_right ?_⟩
  rintro _ ⟨s, m, rfl⟩
  by_cases e : s ∈ S
  exacts [.inl ((fix s e).symm ▸ e), .inr ⟨s, ⟨m, e⟩, rfl⟩]

theorem Site.exists_move_apart (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hB : B.Countable) (d : Disjoint S T) :
    ∃ g h : Perm Site, (∀ s ∈ S, g s = s) ∧ (∀ s ∈ T, h s = s) ∧ Disjoint (g '' A) (h '' B) :=
  let ⟨g, e, d⟩ := exists_move_off hS hA hT d
  let ⟨h, e'⟩ := exists_move_off hT hB (hA.image g) d
  ⟨g, h, e, e'⟩

abbrev Tensor.ofRepresentatives [Sited K] (R : ∀ {ι : Type} [Finite ι], Set Site → K.Sub ι → Prop)
    (ex : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ S, S.Countable ∧ R S X)
    (image : ∀ {ι : Type} [Finite ι] {S} {X : K.Sub ι} (g : Perm Site), R S X → R (g '' S) (perm g X))
    (mul : ∀ {ι κ : Type} [Finite ι] [Finite κ] {S T} {X : K.Sub ι} {Y : K.Sub κ},
      S.Countable → T.Countable → Disjoint S T → R S X → R T Y → rk (X.tens Y) = rk X * rk Y) : Tensor K where
  rk_tens := by
    rintro ι κ _ _ S X Y ⟨T, s, c, e⟩ ⟨T', s', c', e'⟩
    obtain ⟨A, a, x⟩ := ex X; obtain ⟨B, b, y⟩ := ex Y
    obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart c c' a b (disjoint_compl_right.mono s s')
    exact mul (a.image g) (b.image h) d (e g f ▸ image g x) (e' h f' ▸ image h y)

structure SiteAction (L : Lin) where
  act : Perm Site → Hom L L
  one {ι : Type} [Finite ι] (X : L.Sub ι) : act 1 X = X
  mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : act (g * h) X = act g (act h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → act g X = X

namespace SiteAction
variable (a : SiteAction L)

def Supports (S : Set Site) (X : L.Sub ι) : Prop := ∀ g : Perm Site, (∀ s ∈ S, g s = s) → a.act g X = X

theorem Supports.image {a : SiteAction L} {X : L.Sub ι} (h : a.Supports S X) (g : Perm Site) : a.Supports (g '' S) (a.act g X) := fun k f => by
  simpa [← a.mul, ← mul_assoc] using congrArg (fun X => a.act g X) (h (g⁻¹ * k * g) fun s m => by simp [f _ ⟨s, m, rfl⟩])

section
variable [Ranked K] (φ : Hom L K) (s : φ.Surjective) (h : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), rk (φ (a.act g X)) = rk (φ X))
include s h

theorem exists_emb (g) : ∃ ψ : Emb K K, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ (φ X) = φ (a.act g X) := by
  obtain ⟨ψ, e⟩ := φ.exists_hom s (φ.comp (a.act g)) fun X Y l => by
    have := h g (X ⊔ Y)
    simp only [Hom.map_sup, sup_eq_right.2 l] at this
    rw [← excess_eq_zero₂, exc]; simp [this, h]
  exact ⟨⟨ψ, fun X => by obtain ⟨X, rfl⟩ := s X; simp [e, h]⟩, e⟩

abbrev sited : Sited K :=
  have e g {ι : Type} [Finite ι] (X : L.Sub ι) := (a.exists_emb φ s h g).choose_spec X
  { perm g := (a.exists_emb φ s h g).choose
    perm_one X := by obtain ⟨X, rfl⟩ := s X; rw [e, a.one]
    perm_mul g k X := by obtain ⟨X, rfl⟩ := s X; rw [e, e, e, a.mul]
    exists_fixed X := by
      obtain ⟨X, rfl⟩ := s X
      exact (a.exists_fixed X).imp fun _ m => ⟨m.1, fun g f => by rw [e, m.2 g f]⟩ }

theorem sited_perm (g) (X : L.Sub ι) : (a.sited φ s h).perm g (φ X) = φ (a.act g X) := (a.exists_emb φ s h g).choose_spec X

end

abbrev tensor [Sited K] (φ : Hom L K) (s : φ.Surjective) (e : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), perm g (φ X) = φ (a.act g X))
    (mul : ∀ {ι κ : Type} [Finite ι] [Finite κ] {S T} {X : L.Sub ι} {Y : L.Sub κ}, S.Countable → T.Countable → Disjoint S T →
      a.Supports S X → a.Supports T Y → rk (φ (X.tens Y)) = rk (φ X) * rk (φ Y)) : Tensor K :=
  .ofRepresentatives (fun S Y => ∃ X, a.Supports S X ∧ φ X = Y)
    (fun Y => let ⟨X, q⟩ := s Y; (a.exists_fixed X).imp fun _ m => ⟨m.1, X, m.2, q⟩)
    (by rintro ι _ S _ g ⟨X, m, rfl⟩; exact ⟨_, m.image g, (e ..).symm⟩)
    (by rintro ι κ _ _ S T _ _ c c' d ⟨X, m, rfl⟩ ⟨Y, m', rfl⟩; simpa [tens] using mul c c' d m m')

end SiteAction

namespace Class

abbrev stableClassSited [Sited L] (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : Sited P.lin where
  perm g := ⟨⟨⟨fun X => P.toLin _ (h g (P.incl_mem X)), by simp [← P.incl_eq_iff], by simp [← P.incl_eq_iff],
    fun l => P.incl_le_iff.1 <| by simpa using (perm g).mono (P.incl.mono l)⟩,
    fun _ _ => P.incl_eq_iff.1 (by simp), fun _ _ => P.incl_eq_iff.1 (by simp)⟩, by simp⟩
  perm_one := by simp
  perm_mul := by simp [perm_mul]
  exists_fixed X := (Sited.exists_fixed (P.incl X)).imp fun _ m => ⟨m.1, fun g f => P.incl_eq_iff.1 (m.2 g f)⟩

theorem incl_perm [Sited L] (P : Class L) (h) (g) (X : P.lin.Sub ι) : P.incl ((P.stableClassSited @h).perm g X) = perm g (P.incl X) := rfl

theorem on_incl [Sited L] (P : Class L) (h) {X : P.lin.Sub ι} : letI := P.stableClassSited @h; On S (P.incl X) ↔ On S X := by
  simp only [On, ← P.incl_eq_iff]; rfl

abbrev linTensor [Tensor L] (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : Tensor P.lin where
  toSited := P.stableClassSited h
  rk_tens x y := by
    rw [← P.rk_incl, Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right]
    exact Tensor.rk_tens ((P.on_incl h).2 x) ((P.on_incl h).2 y)

end Class
end GaussianFoundations
end
end

-- Ultralimits/Henkin.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

structure Null (L : Lin) where
  le : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι → Prop
  of_le {ι : Type} [Finite ι] {X Y : L.Sub ι} : X ≤ Y → le X Y
  trans {ι : Type} [Finite ι] {X Y Z : L.Sub ι} : le X Y → le Y Z → le X Z
  le_inf {ι : Type} [Finite ι] {X Y Z : L.Sub ι} : le X Y → le X Z → le X (Y ⊓ Z)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} : le X Y → le (X.map f) (Y.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub κ} : le X Y → le (X.comap f) (Y.comap f)

theorem Null.inf (N : Null L) {X X' Y Y' : L.Sub ι} (h : N.le X Y) (h' : N.le X' Y') : N.le (X ⊓ X') (Y ⊓ Y') :=
  N.le_inf (N.trans (N.of_le inf_le_left) h) (N.trans (N.of_le inf_le_right) h')

theorem Null.sup (N : Null L) {X X' Y Y' : L.Sub ι} (h : N.le X Y) (h' : N.le X' Y') : N.le (X ⊔ X') (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact N.map _ (N.inf (N.comap _ h) (N.comap _ h'))

theorem Mat.exists_finite {V : Type} (t : Mat V ι) : ∃ (n : ℕ) (e : Fin n → V) (g : Mat (Fin n) ι), e.Injective ∧
    ∀ (M : Type) [AddCommGroup M] (x : V → M), t.app x = g.app fun j => x (e j) := by
  obtain ⟨n, e, inj, he⟩ := (Set.finite_iUnion fun i => (t.row i).support.finite_toSet).fin_param
  refine ⟨n, e, t.comp (.extend e), inj, fun M _ x => funext fun i => ?_⟩
  rw [comp_app, extend_app]
  refine Finsupp.sum_congr fun v h => ?_
  obtain ⟨j, rfl⟩ := he.ge (Set.mem_iUnion.2 ⟨i, h⟩)
  simp [inj.extend_apply]

namespace Henkin
open Classical

structure Node (L : Lin) : Type where
  level : ℕ
  n : ℕ
  m : ℕ
  arg : Fin n → Node L
  idx : Fin n → ℕ
  X : L.Sub (Fin n ⊕ Fin m)

abbrev Var (L : Lin) := Node L × ℕ
abbrev Term (L : Lin) := Var L →₀ ℤ

def var (p : Var L) : Term L := .single p 1

def val (ω : Var L → L.M) : (ι → Term L) →+ (ι → L.M) := (Finsupp.linearCombination ℤ ω).toAddMonoidHom.compLeft ι

@[simp] theorem val_var (ω : Var L → L.M) (e : ι → Var L) : val ω (fun i => var (e i)) = fun i => ω (e i) := by
  ext; simp [val, var]

theorem val_app (ω : Var L → L.M) (f : Mat ι κ) (t) : val ω (f.app t) = f.app (val ω t) :=
  funext fun k => (f.app_natural (Finsupp.linearCombination ℤ ω).toAddMonoidHom t k).symm

@[simp] theorem val_elim (ω : Var L → L.M) (t : ι → Term L) (u : κ → Term L) : val ω (Sum.elim t u) = Sum.elim (val ω t) (val ω u) := by
  ext (_ | _) <;> rfl

def Node.args (v : Node L) : Fin v.n → Term L := fun i => var (v.arg i, v.idx i)
def Node.own (v : Node L) : Fin v.m → Term L := fun j => var (v, j)

@[simp] theorem val_args (ω : Var L → L.M) (v : Node L) : val ω v.args = fun i => ω (v.arg i, v.idx i) := val_var ..
@[simp] theorem val_own_eq (ω : Var L → L.M) (v : Node L) : val ω v.own = fun j : Fin v.m => ω (v, j) := val_var ..

def Sat (S : Finset (Node L)) (ω : Var L → L.M) : Prop := ∀ v ∈ S, val ω (Sum.elim v.args v.own) ∈ v.X

theorem Sat.mono {S T : Finset (Node L)} {ω} (h : Sat T ω) (s : S ⊆ T) : Sat S ω := fun v m => h v (s m)

theorem exists_type (S : Finset (Node L)) (t : ι → Term L) : ∃ X : L.Sub ι, ∀ x, x ∈ X ↔ ∃ ω, Sat S ω ∧ val ω t = x := by
  induction S using Finset.induction generalizing ι with
  | empty =>
    obtain ⟨n, e, g, inj, h⟩ := (Mat.mk t).exists_finite
    refine ⟨map g ⊤, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, -, rfl⟩; exact ⟨Function.extend e y 0, by simp [Sat], (h _ _).trans (by simp [inj.extend_apply])⟩
    · rintro ⟨ω, -, rfl⟩; exact ⟨_, trivial, (h _ _).symm⟩
  | insert v S _ ih =>
    obtain ⟨X, h⟩ := ih (Sum.elim (Sum.elim v.args v.own) t)
    refine ⟨(X ⊓ v.X.comap .fst).map .snd, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, ⟨m, m'⟩, rfl⟩; obtain ⟨ω, s, rfl⟩ := (h y).1 m
      exact ⟨ω, (Finset.forall_mem_insert ..).2 ⟨by simpa using m', s⟩, by simp⟩
    · rintro ⟨ω, s, rfl⟩
      exact ⟨_, ⟨(h _).2 ⟨ω, s.mono (by simp), rfl⟩, by simpa using s v (by simp)⟩, by simp⟩

variable (N : Null L)

def Holds (S : Finset (Node L)) (t : ι → Term L) (Y : L.Sub ι) : Prop := ∃ X, N.le X Y ∧ ∀ ω, Sat S ω → val ω t ∈ X

def Closed (S : Finset (Node L)) : Prop :=
  ∀ v ∈ S, (∀ i, (v.arg i).level < v.level) ∧ Holds N {w ∈ S | w.level < v.level} v.args (v.X.map .fst)

def Proves (t : ι → Term L) (Y : L.Sub ι) : Prop := ∃ S, Closed N S ∧ Holds N S t Y

variable {N} {S T : Finset (Node L)} {t u : ι → Term L} {X Y : L.Sub ι}

theorem Holds.mono (h : Holds N S t Y) (s : S ⊆ T) : Holds N T t Y := h.imp fun _ h => ⟨h.1, fun ω m => h.2 ω (m.mono s)⟩

theorem Closed.union (h : Closed N S) (h' : Closed N T) : Closed N (S ∪ T) := fun v m =>
  (Finset.mem_union.1 m).elim (fun m => (h v m).imp_right (·.mono (by gcongr; simp))) fun m => (h' v m).imp_right (·.mono (by gcongr; simp))

theorem Holds.of_insert {v r : Node L} {Y} (hv : v ∉ S) (hr : r ≠ v) (fresh : ∀ w ∈ insert v S, ∀ i, w.arg i ≠ v)
    (h : Holds N S v.args (v.X.map .fst)) (h' : Holds N (insert v S) r.own Y) : Holds N S r.own Y := by
  obtain ⟨Z, hZ, h⟩ := h
  obtain ⟨W, hW, h'⟩ := h'
  obtain ⟨P, hP⟩ := exists_type S (Sum.elim v.args r.own)
  have : P ≤ Z.comap .fst := fun x m => by obtain ⟨ω, s, rfl⟩ := (hP x).1 m; simpa using h ω s
  refine ⟨P.map .snd, N.trans (N.map _ (N.le_inf (N.of_le le_rfl) (N.trans (N.of_le this) (N.comap _ hZ)))) (N.trans (N.of_le ?_) hW),
    fun ω s => ⟨_, (hP _).2 ⟨ω, s, rfl⟩, by simp⟩⟩
  rintro _ ⟨x, ⟨m, y, hy, e⟩, rfl⟩
  obtain ⟨ω, s, rfl⟩ := (hP x).1 m
  suffices s' : Sat (insert v S) fun p => if h : p.1 = v ∧ p.2 < v.m then y (.inr ⟨_, h.2⟩) else ω p by simpa [hr] using h' _ s'
  intro w m
  obtain rfl | m' := Finset.mem_insert.1 m
  · convert mem_group.1 hy using 1; ext (i | j)
    · simpa [fresh _ m] using (congrFun e i).symm
    · simp
  · simpa [fresh w m, ne_of_mem_of_not_mem m' hv] using s w m'

theorem Closed.conservative (h : Closed N S) {r : Node L} (hr : IsEmpty (Fin r.n)) {Y} (h' : Holds N (insert r S) r.own Y) :
    Holds N {r} r.own Y := by
  induction S using Finset.induction_on_max_value Node.level with
  | empty => exact h'
  | insert v S hv top ih =>
    refine ih (fun w m => (h w (by simp [m])).imp_right (·.mono (by have := top w m; intro; simp; grind))) ?_
    obtain rfl | e := eq_or_ne r v
    · simpa using h'
    refine .of_insert (v := v) (by simp [hv, e.symm]) e (fun w m i => ?_) ((h v (by simp)).2.mono (by intro; simp; grind))
      (by rwa [Finset.insert_comm])
    rw [Finset.insert_comm] at m
    obtain rfl | m := Finset.mem_insert.1 m
    · exact hr.elim i
    · have := (h w m).1 i; grind

theorem Proves.of_mem (h : ∀ ω, val ω t ∈ Y) : Proves N t Y := ⟨∅, by simp [Closed], Y, N.of_le le_rfl, fun ω _ => h ω⟩

theorem Proves.mono (h : Proves N t X) (l : N.le X Y) : Proves N t Y := let ⟨S, c, Z, l', h⟩ := h; ⟨S, c, Z, N.trans l' l, h⟩

theorem Proves.inf : Proves N t X → Proves N t Y → Proves N t (X ⊓ Y) := fun ⟨_, c, _, l, h⟩ ⟨_, c', _, l', h'⟩ =>
  ⟨_, c.union c', _, N.inf l l', fun ω s => ⟨h ω (s.mono (by simp)), h' ω (s.mono (by simp))⟩⟩

theorem proves_comap {f : Mat ι κ} {Y : L.Sub κ} : Proves N t (Y.comap f) ↔ Proves N (f.app t) Y :=
  ⟨fun ⟨S, c, Z, l, h⟩ => ⟨S, c, _, N.trans (N.map f l) (N.of_le (map_le_iff.2 le_rfl)), fun ω s => ⟨_, h ω s, (val_app ..).symm⟩⟩,
    fun ⟨S, c, Z, l, h⟩ => ⟨S, c, _, N.comap f l, by simpa [val_app] using h⟩⟩

variable (N) in
def proved (X : L.Sub ι) : AddSubgroup (ι → Term L) :=
  { carrier := {t | Proves N t X}
    zero_mem' := .of_mem (by simp)
    neg_mem' := fun ⟨S, c, Z, l, h⟩ => ⟨S, c, Z, l, by simpa using h⟩, add_mem' := fun ⟨_, c, _, l, h⟩ ⟨_, c', _, l', h'⟩ => ⟨_, c.union c', _, sup_idem X ▸ N.sup l l',
      fun ω s => mem_sup.2 ⟨_, h ω (s.mono (by simp)), _, h' ω (s.mono (by simp)), by simp⟩⟩ }

theorem proves_bot : Proves N t ⊥ ↔ ∀ i, Proves N (fun _ : Unit => t i) ⊥ := by
  have (s : Finset ι) (X : ι → L.Sub ι) : Proves N t (s.inf X) ↔ ∀ i ∈ s, Proves N t (X i) :=
    ⟨fun h i m => h.mono (N.of_le (Finset.inf_le m)), Finset.inf_induction (.of_mem (by simp)) fun _ h _ => h.inf⟩
  rw [show (⊥ : L.Sub ι) = pow ι ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]]
  simp [pow, inter, this, proves_comap]

theorem Proves.witness {f : Mat κ ι} {X : L.Sub κ} (h : Proves N t (X.map f)) : ∃ s, Proves N s X ∧ Proves N (f.app s - t) ⊥ := by
  obtain ⟨S, c, Z, l, h⟩ := h
  obtain ⟨n, e, g, -, hg⟩ := (Mat.mk t).exists_finite
  replace hg (ω) : val ω t = _ := hg L.M ω
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨k, hS, he⟩ := ((S.eventually_all.2 fun w _ => Filter.eventually_gt_atTop w.level).and
    (Filter.eventually_all.2 fun i => Filter.eventually_gt_atTop (e i).1.level)).exists
  let p : Mat (Fin n ⊕ Fin m) κ := .pull fun k => .inr (ε k)
  let R := X.comap p ⊓ ker (f.comp p - g.comp .fst)
  let v : Node L := ⟨k, n, m, fun i => (e i).1, fun i => (e i).2, R⟩
  have le : (X.map f).comap g ≤ R.map .fst := fun x ⟨y, hy, q⟩ =>
    mem_map.2 ⟨Sum.elim x fun j => y (ε.symm j), by simpa [R, p, q] using hy, by simp⟩
  have c' : Closed N (insert v S) := (Finset.forall_mem_insert ..).2
    ⟨⟨he, Z.comap g, N.trans (N.comap g l) (N.of_le le), fun ω s => by
      rw [val_args]; exact (congrArg (· ∈ Z) (hg ω)).mp (h ω (s.mono fun w m => by simp [m, hS w m, v]))⟩,
    fun w m => (c w m).imp_right (·.mono (by gcongr; simp))⟩
  have key ω (s : Sat (insert v S) ω) : Sum.elim (fun i => ω (e i)) (fun j : Fin m => ω (v, j)) ∈ R := by
    have := s v (by simp); rwa [val_elim, val_args, val_own_eq] at this
  exact ⟨fun k => var (v, ε k), ⟨_, c', _, N.of_le le_rfl, fun ω s => by simpa [p] using (mem_inf.1 (key ω s)).1⟩,
    _, c', _, N.of_le le_rfl, fun ω s => by simpa [p, val_app, hg] using (mem_inf.1 (key ω s)).2⟩

variable (N) in
theorem exists_generic (X : L.Sub ι) : ∃ t, Proves N t X ∧ ∀ Y, Proves N t Y → N.le X Y := by
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  let R : L.Sub (Fin 0 ⊕ Fin m) := X.comap (.pull fun k => .inr (ε k))
  let r : Node L := ⟨0, 0, m, Fin.elim0, Fin.elim0, R⟩
  have sat ω : Sat {r} ω ↔ (fun i => ω (r, ε i)) ∈ X := by
    simp only [Sat, Finset.mem_singleton, forall_eq, val_elim, val_own_eq]
    exact (mem_comap (X := X) (ι := Fin 0 ⊕ Fin m)).trans (by rw [Mat.pull_app]; rfl)
  have c : Closed N {r} := fun v m => by
    rw [Finset.mem_singleton.1 m]
    exact ⟨fun i => i.elim0, _, N.of_le le_rfl, fun ω _ => ⟨0, zero_mem _, funext fun i => i.elim0⟩⟩
  refine ⟨fun i => var (r, ε i), ⟨_, c, X, N.of_le le_rfl, by simp [sat]⟩, fun Y h => ?_⟩
  obtain ⟨S, c, h⟩ := (proves_comap (N := N) (t := fun j : Fin m => var (r, j)) (f := .pull ε) (Y := Y)).2 (by simpa using h)
  obtain ⟨Z, l, h⟩ : Holds N {r} (fun j : Fin m => var (r, j)) (Y.comap (.pull ε)) :=
    c.conservative (r := r) Fin.isEmpty' (h.mono (Finset.subset_insert ..))
  refine N.trans (N.of_le fun x hx => ?_) (N.trans (N.map (.pull ε) l) (N.of_le (map_le_iff.2 le_rfl)))
  exact ⟨_, h (fun p => if h : p.2 < m then x (ε.symm ⟨_, h⟩) else 0) (by simpa [sat] using hx), by simp⟩

end Henkin

open Henkin in
theorem Null.exists_quotient (N : Null L) :
    ∃ (L' : Lin) (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y ↔ N.le X Y := by
  obtain ⟨M, _, π, onto, ker⟩ : ∃ (M : Type) (_ : AddCommGroup M) (π : Term L →+ M), Function.Surjective π ∧
      ∀ a, π a = 0 ↔ Proves N (fun _ : Unit => a) ⊥ :=
    ⟨_, _, QuotientAddGroup.mk' ((proved N ⊥).comap (Pi.constAddMonoidHom Unit _)), QuotientAddGroup.mk'_surjective _,
      QuotientAddGroup.eq_zero_iff⟩
  let F {ι : Type} [Finite ι] (X : L.Sub ι) := (proved N X).map (π.compLeft ι)
  have lift {ι : Type} (x : ι → M) : ∃ t, π.compLeft ι t = x := onto.comp_left x
  have app {ι κ : Type} (f : Mat ι κ) t : f.app (π.compLeft ι t) = π.compLeft κ (f.app t) := funext (f.app_natural π t)
  have eq {ι : Type} [Finite ι] (t u) : π.compLeft ι t = π.compLeft ι u ↔ Proves N (t - u) ⊥ := by
    rw [proves_bot]; simp [← ker, funext_iff, sub_eq_zero]
  have mem {ι : Type} [Finite ι] (X : L.Sub ι) t : π.compLeft ι t ∈ F X ↔ Proves N t X :=
    ⟨fun ⟨u, h, e⟩ => sub_add_cancel t u ▸ (proved N X).add_mem (((eq t u).1 e.symm).mono (N.of_le bot_le)) h, fun h => ⟨t, h, rfl⟩⟩
  clear_value F
  obtain ⟨L', φ, s, h⟩ := Lin.exists_image (L := L) F
    (fun X Y => by
      ext x; obtain ⟨t, rfl⟩ := lift x
      simp only [AddSubgroup.mem_inf, mem]
      exact ⟨fun h => ⟨h.mono (N.of_le inf_le_left), h.mono (N.of_le inf_le_right)⟩, fun h => h.1.inf h.2⟩)
    (fun f X => by
      refine le_antisymm (fun x h => ?_) ?_
      · obtain ⟨t, rfl⟩ := lift x
        obtain ⟨s, h, e⟩ := ((mem ..).1 h).witness
        exact ⟨_, (mem ..).2 h, by rwa [app, eq]⟩
      · rintro _ ⟨x, h, rfl⟩; obtain ⟨t, rfl⟩ := lift x
        rw [app, mem, ← proves_comap]; exact ((mem ..).1 h).mono (N.of_le (map_le_iff.1 le_rfl)))
    (fun f X => by ext x; obtain ⟨t, rfl⟩ := lift x; rw [AddSubgroup.mem_comap, app, mem, mem, proves_comap])
  refine ⟨L', φ, s, fun X Y => (h X Y).trans ⟨fun l => ?_, fun l x => ?_⟩⟩
  · obtain ⟨t, h, g⟩ := exists_generic N X
    exact g Y ((mem ..).1 (l ((mem ..).2 h)))
  · obtain ⟨t, rfl⟩ := lift x; rw [mem, mem]; exact (·.mono l)

namespace Null
variable (N : Null L) {X Y : L.Sub ι}

def Quot : Lin := N.exists_quotient.choose
def proj : Hom L N.Quot := N.exists_quotient.choose_spec.choose

theorem proj_surjective : N.proj.Surjective := N.exists_quotient.choose_spec.choose_spec.1
theorem proj_le_iff : N.proj X ≤ N.proj Y ↔ N.le X Y := N.exists_quotient.choose_spec.choose_spec.2 X Y
theorem proj_eq_iff : N.proj X = N.proj Y ↔ N.le X Y ∧ N.le Y X := by simp only [le_antisymm_iff, proj_le_iff]

end Null
end GaussianFoundations
end
end

-- Ultralimits/Quotient.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

structure Prerank (L : Lin) where
  rank : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ
  top : rank (⊤ : L.Sub Unit) = 1
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  mono {ι : Type} [Finite ι] {X Y : L.Sub ι} : X ≤ Y → rank X ≤ rank Y

namespace Prerank
variable (r : Prerank L) {X Y : L.Sub ι}

theorem rank_bot : r.rank (⊥ : L.Sub ι) = 0 := by simpa using r.exact (1 : Mat ι ι) ⊥

theorem rank_map {f : Mat ι κ} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) : r.rank Y = r.rank X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, rank_bot, e] using r.exact f X

theorem rank_comap (f : Mat κ ι) (X : L.Sub ι) : r.rank (X.comap f) = r.rank (ker f) + r.rank (X ⊓ map f ⊤) := by
  have h := r.exact f (⊤ ⊓ X.comap f)
  rwa [map_inf_comap, top_inf_eq, inf_eq_right.2 (comap_mono f bot_le), inf_comm, eq_comm] at h

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : r.rank (X.prod Y) = r.rank X + r.rank Y := by
  rw [← r.exact .fst, add_comm]; congr 1
  · congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x
    exact ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩
  · refine r.rank_map (f := .inr) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
    · exact ⟨fun k => x (.inr k), (mem_prod.1 h.1).2, by simp_all [funext_iff]⟩

theorem rank_sup_add_inf (X Y : L.Sub ι) : r.rank (X ⊔ Y) + r.rank (X ⊓ Y) = r.rank X + r.rank Y := by
  rw [← r.rank_prod X Y, ← r.exact (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
  refine (r.rank_map (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
  · rw [map_le_iff]; intro x h; simpa [funext_iff] using ⟨h.1, h.2⟩
  · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
    refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
    simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

theorem inf_null (h : r.rank X ≤ r.rank (X ⊓ Y)) (Z : L.Sub ι) : r.rank (X ⊓ Z) ≤ r.rank (X ⊓ Y ⊓ Z) := by
  have := r.rank_sup_add_inf (X ⊓ Y) (X ⊓ Z)
  rw [← inf_inf_distrib_left, ← inf_assoc] at this
  linarith [r.mono (sup_le inf_le_left inf_le_left : X ⊓ Y ⊔ X ⊓ Z ≤ X)]

def null : Null L where
  le X Y := r.rank X ≤ r.rank (X ⊓ Y)
  of_le h := by simp [h]
  trans {ι _ X Y Z} h h' := h.trans <| (r.mono (by order)).trans <| (r.inf_null h' X).trans (r.mono (by order))
  le_inf {ι _ X Y Z} h h' := h'.trans (inf_assoc X Y Z ▸ r.inf_null h Z)
  map f X Y h := by
    linarith [r.exact f X, r.exact f (X ⊓ Y), r.mono (inf_le_inf_right (ker f) (inf_le_left : X ⊓ Y ≤ X)),
      r.mono ((gc f).monotone_l.map_inf_le X Y)]
  comap f X Y h := by rw [← comap_inf, r.rank_comap f X, r.rank_comap f (X ⊓ Y)]; linarith [r.inf_null h (map f ⊤)]

def Quot : Lin := r.null.Quot
def proj : Hom L r.Quot := r.null.proj

theorem proj_surjective : r.proj.Surjective := r.null.proj_surjective
theorem proj_le_iff : r.proj X ≤ r.proj Y ↔ r.rank X ≤ r.rank (X ⊓ Y) := r.null.proj_le_iff

private theorem rank_choose (X : L.Sub ι) : r.rank (r.proj_surjective (r.proj X)).choose = r.rank X :=
  have h := (r.proj_surjective (r.proj X)).choose_spec
  ((r.proj_le_iff.1 h.le).trans (r.mono inf_le_right)).antisymm ((r.proj_le_iff.1 h.ge).trans (r.mono inf_le_right))

instance : Ranked r.Quot :=
  .of (fun X => r.rank (r.proj_surjective X).choose) (by rw [← r.proj.map_top, rank_choose, r.top])
    (fun f X => by
      obtain ⟨X, rfl⟩ := r.proj_surjective X
      rw [show r.proj X ⊓ ker f = r.proj (X ⊓ ker f) by simp, ← r.proj.map_map, rank_choose, rank_choose, rank_choose, r.exact])
    (by
      intro ι _ X Y h
      obtain ⟨X, rfl⟩ := r.proj_surjective X; obtain ⟨Y, rfl⟩ := r.proj_surjective Y
      dsimp only
      rw [← inf_eq_right.2 h.le, ← r.proj.map_inf, rank_choose, rank_choose, ← not_le, ← proj_le_iff]; exact h.not_ge)

@[simp] theorem rk_proj (X : L.Sub ι) : rk (r.proj X) = r.rank X := (dite_eq_left ‹Finite ι›).trans (r.rank_choose X)

theorem excess_proj₂ (X Y : L.Sub ι) : exc (r.proj X) (r.proj Y) = r.rank (X ⊔ Y) - r.rank Y := by
  rw [exc, ← r.proj.map_sup, rk_proj, rk_proj]

theorem dist_proj (X Y : L.Sub ι) : dist (r.proj X) (r.proj Y) = r.rank (X ⊔ Y) - r.rank (X ⊓ Y) := by
  rw [dist_eq_rk, ← r.proj.map_sup, ← r.proj.map_inf, rk_proj, rk_proj]

theorem exists_quotient :
    ∃ (L' : Lin) (_ : Ranked L') (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), rk (φ X) = r.rank X :=
  ⟨_, _, _, r.proj_surjective, r.rk_proj⟩

end Prerank
end GaussianFoundations
end
end

-- Ultralimits/Product.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {L : I → Lin}

private theorem app_eval {ι κ : Type} (f : Mat ι κ) (x : ι → ∀ i, (L i).M) (i : I) : (fun k => f.app x k i) = f.app fun k => x k i :=
  funext fun k => (f.app_natural (Pi.evalAddMonoidHom _ i) x k).symm

private theorem map_aux (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) (y : κ → ∀ i, (L i).M) :
    (∃ x : ι → ∀ i, (L i).M, (∀ i, (fun k => x k i) ∈ X i) ∧ f.app x = y) ↔ ∀ i, (fun k => y k i) ∈ (X i).map f := by
  refine ⟨by rintro ⟨x, h, rfl⟩ i; exact ⟨_, h i, (app_eval ..).symm⟩, fun h => ?_⟩
  choose x h e using h
  exact ⟨fun k i => x i k, h, funext₂ fun k i => congrFun ((app_eval f (fun k i => x i k) i).trans (e i)) k⟩

variable (L) in
def Lin.product : Lin where
  M := ∀ i, (L i).M
  IsSub {ι} A := ∃ X : ∀ i, (L i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ X i
  top := ⟨fun _ => ⊤, by simp⟩
  inf := fun ⟨X, h⟩ ⟨Y, h'⟩ => ⟨fun i => X i ⊓ Y i, by simp [h, h', forall_and]⟩
  map f _ := fun ⟨X, h⟩ => ⟨fun i => (X i).map f, fun x => by simp only [AddSubgroup.mem_map, h, map_aux]⟩
  comap f _ := fun ⟨X, h⟩ => ⟨fun i => (X i).comap f, by simp [h, app_eval]⟩

namespace Lin.Sub

def family {ι : Type} (X : ∀ i, (L i).Sub ι) : (Lin.product L).Sub ι where
  group :=
    { carrier := {x | ∀ i, (fun k => x k i) ∈ X i}
      zero_mem' i := zero_mem (X i), add_mem' h h' i := add_mem (h i) (h' i)
      neg_mem' h i := neg_mem (h i) }
  isSub := ⟨X, fun _ => .rfl⟩

theorem mem_family {X : ∀ i, (L i).Sub ι} {x} : x ∈ family X ↔ ∀ i, (fun k => x k i) ∈ X i := .rfl

theorem family_surjective (X : (Lin.product L).Sub ι) : ∃ Y, family Y = X := X.isSub.imp fun _ h => ext fun x => (h x).symm

@[simp] theorem family_le_iff {X Y : ∀ i, (L i).Sub ι} : family X ≤ family Y ↔ X ≤ Y := by
  classical
  refine ⟨fun h i x m => ?_, fun h x m i => h i (m i)⟩
  have := @h (fun k => Pi.single (M := fun i => (L i).M) i (x k)) (fun j => by
    obtain rfl | e := eq_or_ne j i
    exacts [by simpa using m, by simp [e]]) i
  simpa using this

@[simp] theorem family_inj {X Y : ∀ i, (L i).Sub ι} : family X = family Y ↔ X = Y := by simp only [le_antisymm_iff, family_le_iff]

theorem inf_family (X Y : ∀ i, (L i).Sub ι) : family X ⊓ family Y = family fun i => X i ⊓ Y i := ext fun _ => forall_and.symm
theorem map_family (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) : (family X).map f = family fun i => (X i).map f := ext (map_aux f X)
theorem comap_family (f : Mat κ ι) (X : ∀ i, (L i).Sub ι) : (family X).comap f = family fun i => (X i).comap f :=
  ext fun x => forall_congr' fun i => .of_eq (congrArg (· ∈ X i) (app_eval f x i))

private theorem choose_family (X : ∀ i, (L i).Sub ι) : (family_surjective (family X)).choose = X :=
  family_inj.1 (family_surjective _).choose_spec

def term (i : I) : Hom (.product L) (L i) := .mk' (fun X => (family_surjective X).choose i)
  (fun X Y => by
    obtain ⟨X, rfl⟩ := family_surjective X; obtain ⟨Y, rfl⟩ := family_surjective Y
    rw [inf_family, choose_family, choose_family, choose_family])
  (fun f X => by obtain ⟨X, rfl⟩ := family_surjective X; rw [map_family, choose_family, choose_family])
  fun f X => by obtain ⟨X, rfl⟩ := family_surjective X; rw [comap_family, choose_family, choose_family]

@[simp] theorem term_family (X : ∀ i, (L i).Sub ι) (i) : term i (family X) = X i := congrFun (choose_family X) i
@[simp] theorem family_term (X : (Lin.product L).Sub ι) : (family fun i => term i X) = X := (family_surjective X).choose_spec

end Lin.Sub

def Hom.toProduct {K : Lin} (φ : ∀ i, Hom K (L i)) : Hom K (.product L) :=
  .mk' (fun X => family fun i => φ i X) (by simp [inf_family]) (by simp [map_family]) (by simp [comap_family])

@[simp] theorem Hom.toProduct_apply {K : Lin} (φ : ∀ i, Hom K (L i)) (X : K.Sub ι) : toProduct φ X = family fun i => φ i X := rfl

structure Families (L : I → Lin) where
  Mem : ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → Prop
  top {ι : Type} [Finite ι] : Mem fun i => (⊤ : (L i).Sub ι)
  inf {ι : Type} [Finite ι] {X Y : ∀ i, (L i).Sub ι} : Mem X → Mem Y → Mem fun i => X i ⊓ Y i
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : ∀ i, (L i).Sub ι} : Mem X → Mem fun i => (X i).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : ∀ i, (L i).Sub κ} : Mem X → Mem fun i => (X i).comap f

instance : CoeFun (Families L) fun _ => ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → Prop := ⟨@Families.Mem _ _⟩

namespace Families
variable (P Q : Families L) {X Y : ∀ i, (L i).Sub ι}

instance : Top (Families L) := ⟨⟨fun _ => True, trivial, fun h _ => h, id, id⟩⟩
instance : Min (Families L) := ⟨fun P Q => ⟨fun X => P X ∧ Q X, ⟨P.top, Q.top⟩, fun h h' => ⟨P.inf h.1 h'.1, Q.inf h.2 h'.2⟩,
  And.imp P.map Q.map, And.imp P.comap Q.comap⟩⟩

@[simp] theorem top_apply : (⊤ : Families L) X := trivial
@[simp] theorem inf_apply : (P ⊓ Q) X ↔ P X ∧ Q X := .rfl

def toClass : Class (.product L) where
  Mem X := P fun i => term i X
  top := by simpa using fun {ι} [Finite ι] => P.top (ι := ι)
  inf h h' := by simpa using P.inf h h'
  map h := by simpa using P.map h
  comap h := by simpa using P.comap h

@[simp] theorem toClass_apply {X : (Lin.product L).Sub ι} : P.toClass X ↔ P fun i => term i X := .rfl

theorem bot : P fun i => (⊥ : (L i).Sub ι) := by simpa using P.toClass_apply.1 (P.toClass.bot (ι := ι))
@[simp] alias fgx130_1 := top
@[simp] alias fgx130_2 := bot
theorem prod {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : P fun i => (X i).prod (Y i) := P.inf (P.comap h) (P.comap h')
theorem sup (h : P X) (h' : P Y) : P fun i => X i ⊔ Y i := by simpa only [Lin.Sub.sup_eq_map] using P.map (P.prod h h')
theorem finsetInf {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) : P fun i => s.inf (X i) := by
  simpa using P.toClass.finsetInf (s := s) (X := fun a => family (X · a)) (by simpa using h)
theorem finsetSup {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) : P fun i => s.sup (X i) := by
  simpa using P.toClass.finsetSup (s := s) (X := fun a => family (X · a)) (by simpa using h)
theorem inter {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : P fun i => inter (X i) := P.finsetInf fun a _ => h a
theorem reindex {e : ι ≃ κ} (h : P X) : P fun i => (X i).reindex e := P.comap h
theorem pi {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : P fun i => pi (X i) := P.inter fun a => P.comap (h a)
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ i a, (L i).Sub (ι a)} (h : ∀ a, P (X · a)) : P fun i => sigma (X i) :=
  P.inter fun a => P.comap (h a)
theorem left (h : P X) : P fun i => (X i).left κ := P.inter fun _ => P.comap h
theorem right (h : P X) : P fun i => (X i).right κ := P.inter fun _ => P.comap h
theorem pow {Q : ∀ i, (L i).Sub Unit} (h : P Q) : P fun i => (Q i).pow κ := P.inter fun _ => P.comap h
theorem tens {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : P fun i => (X i).tens (Y i) := P.inf (P.left h) (P.right h')

end Families

end GaussianFoundations
end
end

-- Classes/LinearEmbeddings.lean
section
noncomputable section
namespace GaussianFoundations
variable {L L' : Lin} {ι : Type} [Finite ι] {X : L.Sub ι}

namespace Class
variable (P : Class L)

open Classical in
def retract : PHom P P.lin where
  toFun X := if h : P X then P.toLin X h else ⊥
  map_inf h h' := by simp only [h, h', P.inf h h', dite_true]; rfl
  map_map f _ h := by simp only [h, P.map h, dite_true]; rfl
  map_comap f _ h := by simp only [h, P.comap h, dite_true]; rfl

@[simp] theorem retract_apply (h : P X) : P.retract X = P.toLin X h := by simp only [retract, h, dite_true]

variable [Ranked L]

def retractEmb : PartialRankEmbedding P P.lin := ⟨P.retract, fun h => by simp [h]⟩

@[simp] theorem retractEmb_apply : P.retractEmb X = P.retract X := rfl

end Class

variable {P : Class L} [Ranked L] [Ranked L']

def PartialRankEmbedding.toEmb (φ : PartialRankEmbedding P L') : Emb P.lin L' := φ.compEmb P.emb fun _ _ => P.incl_mem

@[simp] theorem PartialRankEmbedding.toEmb_apply (φ : PartialRankEmbedding P L') (X : P.lin.Sub ι) : φ.toEmb X = φ (P.incl X) := rfl

end GaussianFoundations
end
end

-- Zeros/Statement.lean
section
noncomputable section
namespace GaussianFoundations.Statement
open Complex ComplexConjugate

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * exp (-ξ) + (exp (-s * ξ) - exp (-ξ)) / ξ) / (1 - exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

structure IsLFunction {n : ℕ} (U : ℕ → Matrix (Fin n) (Fin n) ℂ) (N r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => (1 - (p.1 : ℂ) ^ (-s) • U p.1).det⁻¹) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  completed : ∃ (a : ℝ → ℂ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ n) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) ∧
    ∀ s, Λ s = ε * conj (Λ (1 - conj s))

def HasLFunctions {G : Type*} [Group G] [TopologicalSpace G] (N : ℕ) (g : ℕ → G) : Prop :=
  ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ),
    ∃ F, IsLFunction (fun p => π (g p)) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F

end GaussianFoundations.Statement
end
end

