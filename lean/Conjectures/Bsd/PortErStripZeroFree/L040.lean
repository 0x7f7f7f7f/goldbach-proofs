import Conjectures.Bsd.PortErStripZeroFree.L022
import Conjectures.Bsd.PortErStripZeroFree.L029
import Conjectures.Bsd.PortErStripZeroFree.L032

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Places/Lattice/Axioms.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {X Y X' Y' U : L.Sheaf Unit} {F F' G : L.Sheaf ι}

theorem cut_supermodular (l : F ≤ G) (l' : F' ≤ G) (z : Lat L) : cut F G z + cut F' G z ≤ cut (F ⊔ F') G z + cut (F ⊓ F') G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F'.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have := sup_le l l'
  have : F ⊓ F' ≤ G := inf_le_left.trans l
  have a := len_sup_eq (X • F) (X • F ⊓ X • F') (Y • G)
  have b : len (X • F) (X • F' ⊔ Y • G) ≤ len (X • F) (X • F ⊓ X • F' ⊔ Y • G) := len_mono le_rfl (sup_le_sup_right inf_le_right _)
    ((sat.mono (Sheaf.smul_le_smul_right (I := X) ‹_› l)).trans (by simp [h.sat_smul, *]))
  rw [sup_inf_self] at a
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut_of_le, Sheaf.Apart.smul_sup, Sheaf.Apart.smul_inf, len_sup_eq]
  have := h.pos; field_simp; linarith

theorem IsLat.col_mul_inf (h : IsLat Y X) (k : IsLat U U) (z : Lat L) (a : Sheaf.Apart Y U := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X U := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    (lat (Y * U) (X * U) ⊓ z).col = (lat Y X ⊓ z).col := by
  rw [(h.mul k).col_inf, h.col_inf, rk_mul b, mul_comm Y, mul_comm X, Sheaf.mul_def, Sheaf.mul_def, cut_smul z a.symm b.symm]
  have := k.pos; field_simp

theorem len_mul_le (s : sat Y = sat X) (s' : sat Y' = sat X') (a : Sheaf.Apart Y Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
    (c : Sheaf.Apart X X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) : len (Y * Y') (X * X') ≤ rk (sat X') * len Y X + rk (sat X) * len Y' X' := by
  rw [← s', ← len_mul_left a b s.le, ← len_mul_right b c s'.le]
  apply len_triangle <;> simp [sat_mul, *]

theorem IsLat.sat_swap (h : IsLat Y X) (k : IsLat Y' X') (b : Sheaf.Apart X Y' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (c : Sheaf.Apart Y X' := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    sat (X * Y') = sat (Y * X') := by rw [sat_mul b, sat_mul c, h.sat_eq, k.sat_eq]

instance : AddCommMonoid (Lat L) :=
  have c (x y : Lat L) : x + y = y + x := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_add h k, lat_add k h, mul_comm Y, mul_comm X]
  have z (x : Lat L) : x + 0 = x := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    exact (lat_add h .top).trans (by simp)
  { add_comm := c, add_zero := z, zero_add := fun x => (c ..).trans (z x), nsmul := nsmulRec, add_assoc := fun x y z => by
      obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
      subst latPresentationEq
      try simp only [Places.apart_prod] at latFactorsAway
      casesm* _ ∧ _
      obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
      subst latPresentationEq
      try simp only [Places.apart_prod] at latFactorsAway
      casesm* _ ∧ _
      obtain ⟨B, A, latPresentationEq, l, latFactorsAway⟩ := Lat.exists_rep z ((Y.prod X).prod (Y'.prod X'))
      subst latPresentationEq
      try simp only [Places.apart_prod] at latFactorsAway
      casesm* _ ∧ _
      rw [lat_add h k, lat_add k l, lat_add (h.mul k) l, lat_add h (k.mul l), mul_assoc, mul_assoc] }

namespace Lat
variable (q x y z x' y' : Lat L)

protected theorem inf_comm : x ⊓ y = y ⊓ x := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [lat_inf h k, lat_inf k h]; simp only [mul_comm, sup_comm]

theorem col_sub : (x - y).col = x.col - (x ⊓ y).col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [h.col_sub k, lat_inf h k, (h.min k).col, h.col, len, sup_comm]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [height_mul, rk_mul, h.sat_eq]
  have := h.pos; have := k.pos; field_simp; ring

theorem supermodular : (q ⊓ x).col + (q ⊓ y).col ≤ (q ⊓ (x ⊓ y)).col + (q ⊓ (x ⊔ y)).col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp only [Lat.inf_comm q]
  rw [← h.col_mul_inf k.hi q, ← k.col_mul_inf h.hi q, mul_comm Y', mul_comm X', lat_inf h k, lat_sup h k, (h.mul k.hi).col_inf, (h.hi.mul k).col_inf,
    (h.min k).col_inf, (h.max k).col_inf, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (cut_supermodular (h.mul k.hi).le (h.hi.mul k).le q) (by simp)

theorem col_sub_inf : ((q - x) ⊓ y).col = (q ⊓ (x + y)).col - (q ⊓ x).col ∧ ((q - x) ⊓ y).col ≤ (q ⊓ y).col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep q (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep x (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [lat_sub h k, (h.diff k).col_inf, cut_inf]
  constructor
  · rw [h.col_inf, h.col_inf, ← sub_div, k.cut_add ‹_› ‹_› ‹_› ‹_›, rk_mul (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), k.sat_eq, mul_comm Y, mul_comm X, div_div, mul_comm (rk _)]; rfl
  · rw [← h.col_mul_inf k.lo y, (h.mul k.lo).col_inf]
    exact div_le_div_of_nonneg_right (cut_anti y (h.lo.mul k).le _) (by simp)

theorem col_add_sub_add : (x + y - (x' + y')).col ≤ (x - x').col + (y - y').col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, h', latFactorsAway⟩ := Lat.exists_rep x' (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B, A, latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y ((Y.prod X).prod (Y'.prod X'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B', A', latPresentationEq, k', latFactorsAway⟩ := Lat.exists_rep y' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have t := len_mul_le (h.sat_swap h') (k.sat_swap k')
  rw [lat_add h k, lat_add h' k', (h.mul k).col_sub (h'.mul k'), h.col_sub h', k.col_sub k', mul_mul_mul_comm X, mul_mul_mul_comm Y]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [rk_mul, h.sat_eq, k.sat_eq] at t ⊢
  have := h.pos; have := k.pos; have := h'.pos; have := k'.pos; field_simp; linarith

theorem col_sub_sub_sub : (x - y - (x' - y')).col ≤ (x + y' - (x' + y)).col := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, h', latFactorsAway⟩ := Lat.exists_rep x' (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B, A, latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y ((Y.prod X).prod (Y'.prod X'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B', A', latPresentationEq, k', latFactorsAway⟩ := Lat.exists_rep y' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [lat_add h k', lat_add h' k, (h.mul k').col_sub (h'.mul k), lat_sub h k, lat_sub h' k', (h.diff k).col_sub (h'.diff k')]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [rk_mul, k.sat_eq, k'.sat_eq, Sheaf.Apart.mul_inf, Sheaf.Apart.inf_mul]
  refine div_le_div_of_nonneg_right ((len_inf_right ?_ _).trans_eq (by congr 1 <;> ac_rfl)) (by simp [mul_nonneg]) |>.trans_eq (congrArg _ (by ring))
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [sat_mul, h.sat_eq, h'.sat_eq, k.sat_eq, k'.sat_eq, le_rfl]

theorem col_sup_sub : |((x - z) ⊔ (y - z)).col - (x ⊔ y - z).col| ≤ (z - z).col := by
  suffices ∀ z' : Lat L, |((x - z) ⊔ (y - z')).col - (x ⊔ y - z).col| ≤ max (z - z').col (z' - z).col by simpa using this z
  intro z'
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, h', latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B, A, latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep z ((Y.prod X).prod (Y'.prod X'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨B', A', latPresentationEq, k', latFactorsAway⟩ := Lat.exists_rep z' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have t {P R : L.Sheaf Unit} (s : sat P = sat R) (a : Sheaf.Apart (X * Y') P) (b : Sheaf.Apart (X * Y') R) (C) :
      height (C ⊓ X * Y' * R) - height (C ⊓ X * Y' * P) ≤ rk (sat (X * Y')) * len P R := by
    have e : sat (X * Y' * P) = sat (X * Y' * R) := by rw [sat_mul a, sat_mul b, s]
    rw [← len_mul_right a b s.le, inf_comm C, inf_comm C]
    linarith [len_inf_right e.le C, len_swap (X * Y' * P ⊓ C) (X * Y' * R ⊓ C), len_nonneg (F := X * Y' * R ⊓ C) (G := X * Y' * P ⊓ C) (by simp [e])]
  have a := t (k.sat_swap k') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (Y * A * (X' * B'))
  have b := t (k.sat_swap k').symm (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (Y * A * (X' * B'))
  have e := len_mul_left (I := X * X' * B) (I' := (Y * X' ⊓ X * Y') * A ⊓ X * X' * B) (J := B') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) ((h.max h').diff k).sat_eq.ge
  rw [len_of_ge ((h.max h').diff k).le, len_of_ge (((h.max h').diff k).mul k'.lo).le] at e
  replace a := t (k.sat_swap k') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (Y * A * (X' * B') ⊓ X * B * (X' * B'))
  replace b := t (k.sat_swap k').symm (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (Y * A * (X' * B') ⊓ X * B * (X' * B'))
  have u : ((Y * X' ⊓ X * Y') * A ⊓ X * X' * B) * B' = Y * A * (X' * B') ⊓ X * B * (X' * B') ⊓ X * Y' * (A * B') := by
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.inf_mul]; ac_rfl
  have v : (Y * A ⊓ X * B) * (X' * B') ⊓ X * B * (Y' * A' ⊓ X' * B') = Y * A * (X' * B') ⊓ X * B * (X' * B') ⊓ X * Y' * (B * A') := by
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.inf_mul, Sheaf.Apart.mul_inf]; ac_rfl
  rw [u, mul_assoc (X * X'), mul_mul_mul_comm X X'] at e
  rw [k.col_sub k', k'.col_sub k, lat_sub h k, lat_sub h' k', lat_sup h h', lat_sub (h.max h') k, lat_sup (h.diff k) (h'.diff k'),
    ((h.diff k).max (h'.diff k')).col, ((h.max h').diff k).col, v, mul_comm A', mul_comm B', abs_sub_le_iff]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [rk_mul, k.sat_eq, k'.sat_eq, h'.sat_eq] at a b e ⊢
  have := h.pos; have := k.pos; have := h'.pos; have := k'.pos
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩ <;> field_simp <;> linarith

end Lat

instance : Lattices (Lat L) where
  col := Lat.col
  inf_comm := Lat.inf_comm
  sup_comm x y := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_sup h k, lat_sup k h]; simp only [mul_comm, inf_comm]
  inf_assoc x y z := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨B, A, latPresentationEq, l, latFactorsAway⟩ := Lat.exists_rep z ((Y.prod X).prod (Y'.prod X'))
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_inf h k, lat_inf k l, lat_inf (h.min k) l, lat_inf h (k.min l)]
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.sup_mul, Sheaf.Apart.mul_sup, mul_assoc, sup_assoc]
  sup_assoc x y z := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨B, A, latPresentationEq, l, latFactorsAway⟩ := Lat.exists_rep z ((Y.prod X).prod (Y'.prod X'))
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_sup h k, lat_sup k l, lat_sup (h.max k) l, lat_sup h (k.max l)]
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.inf_mul, Sheaf.Apart.mul_inf, mul_assoc, inf_assoc]
  col_nonneg x := by simpa [cut_bot] using cut_nonneg x ⊥ (⊤ : L.Sheaf Unit)
  col_add x y := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_add h k, (h.mul k).col, h.col, k.col]
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [height_mul, rk_mul, h.sat_eq, k.sat_eq]
    have := h.pos; have := k.pos; field_simp; ring
  col_sup x y := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [lat_sup h k, lat_inf h k, (h.min k).col, (h.max k).col, h.col, k.col, eq_sub_of_add_eq (height_sup_add_inf ..)]
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [height_mul, rk_mul, h.sat_eq, k.sat_eq]
    have := h.pos; have := k.pos; field_simp; ring
  col_sub := Lat.col_sub
  supermodular := Lat.supermodular
  col_sub_inf q x y := (Lat.col_sub_inf q x y).1
  col_sub_inf_le q x y := (Lat.col_sub_inf q x y).2
  col_inf_sup_le q x y := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (⊤ : L.Sheaf Unit)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep y (Y.prod X)
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    rw [q.inf_comm, q.inf_comm, lat_sup h k, lat_add h k, (h.max k).col_inf, (h.mul k).col_inf]
    exact div_le_div_of_nonneg_right (cut_anti q (le_inf (h.lo.mul k).le (h.mul k.lo).le) _) (by simp)
  col_add_sub_add := Lat.col_add_sub_add
  col_sub_sub_sub := Lat.col_sub_sub_sub
  col_sup_sub := Lat.col_sup_sub

@[simp] theorem col_eq (x : Lat L) : col x = x.col := rfl

theorem IsLat.col_sub_le (h : IsLat Y X) (k : IsLat Y' X') (l : Y ≤ Y') (l' : X' ≤ X) (z : Lat L) : (lat Y' X' - z).col ≤ (lat Y X - z).col := by
  obtain ⟨B, A, latPresentationEq, m, latFactorsAway⟩ := Lat.exists_rep z ((Y.prod X).prod (Y'.prod X'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [h.col_sub m, k.col_sub m, (h.upper (l.trans k.le) l').sat_eq]
  exact div_le_div_of_nonneg_right (len_mono (Sheaf.Apart.mul_le_mul_left (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) l') (Sheaf.Apart.mul_le_mul_left (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) l)
    (h.sat_swap m).le) (by simp [mul_nonneg])

end GaussianFoundations.Places
end
end

-- Places/Orders/SmithSheafOrder.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F F' G G' : L.Sheaf ι} {ψ ψ' : Lat L → ℝ}
  {σ σ' : Spot (Lim (Lat L)) → ℝ → ℝ} {a : ℝ}

def Dens (ψ : Lat L → ℝ) (σ : Spot (Lim (Lat L)) → ℝ → ℝ) : Prop :=
  ∃ Ψ, Density True Ψ σ ∧ ∀ z, Tendsto (fun n => ψ (z.seq n)) (hyperfilter ℕ) (𝓝 (Ψ z))

namespace Dens

theorem one : Dens (Lat.col (L := L)) fun _ _ => 1 := ⟨_, .one, Lim.tendsto⟩
theorem lat (x : Lat L) : Dens (fun z => (x ⊓ z).col) (tails (rand (Lim.of x))) := ⟨_, density _, fun z => (Lim.of x ⊓ z).tendsto⟩
theorem congr (h : Dens ψ σ) (e : ∀ z, ψ' z = ψ z) (e' : ∀ v a, σ' v a = σ v a) : Dens ψ' σ' := funext e ▸ funext₂ e' ▸ h
theorem mul (r : ℝ) : Dens ψ σ → Dens (fun z => r * ψ z) fun v a => r * σ v a := fun ⟨_, h, t⟩ => ⟨_, h.mul r, fun z => (t z).const_mul r⟩

theorem add : Dens ψ σ → Dens ψ' σ' → Dens (fun z => ψ z + ψ' z) fun v a => σ v a + σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ => ⟨_, h.add k, fun z => (t z).add (s z)⟩

theorem sub : Dens ψ σ → Dens ψ' σ' → Dens (fun z => ψ z - ψ' z) fun v a => σ v a - σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ => ⟨_, h.sub k, fun z => (t z).sub (s z)⟩

theorem le : Dens ψ σ → Dens ψ' σ' → (∀ x y, ψ (x + y) - ψ x ≤ ψ' (x + y) - ψ' x) → ∀ v, 0 ≤ a → σ v a ≤ σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ l => h.le k fun _ _ => le_of_tendsto_of_tendsto' ((t _).sub (t _)) ((s _).sub (s _)) fun _ => l ..

theorem unique (h : Dens ψ σ) (k : Dens ψ' σ') (e : ∀ z, ψ z = ψ' z) (v) (p : 0 ≤ a) : σ v a = σ' v a :=
  (h.le k (by simp [e]) v p).antisymm (k.le h (by simp [e]) v p)

theorem ae_integral_le : Dens ψ σ → Dens ψ' σ' → (∀ z, ψ z ≤ ψ' (z + z)) → (∀ᵐ v, IntegrableOn (σ v) (Ioi 0)) →
    (∀ᵐ v, IntegrableOn (σ' v) (Ioi 0)) → ∀ᵐ v, ∫ a in Ioi 0, σ v a ≤ ∫ a in Ioi 0, σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ l => h.ae_integral_le k fun _ => le_of_tendsto_of_tendsto' (t _) (s _) fun _ => l _

end Dens

theorem integral_of_lintegral {α : Type*} [MeasureSpace α] {σ : α → ℝ → ℝ} (m : Measurable fun x : α × ℝ => σ x.1 x.2) (n : ∀ v a, 0 ≤ σ v a)
    (h : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (σ v a) ≠ ∞) : (∀ᵐ v, IntegrableOn (σ v) (Ioi 0)) ∧ Integrable (fun v => ∫ a in Ioi 0, σ v a) ∧
      ∫ v, ∫ a in Ioi 0, σ v a = (∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (σ v a)).toReal := by
  have k : Measurable fun v => ∫⁻ a in Ioi 0, .ofReal (σ v a) := m.ennreal_ofReal.lintegral_prod_right'
  have s v : AEStronglyMeasurable (σ v) (volume.restrict (Ioi 0)) := (m.comp measurable_prodMk_left).aestronglyMeasurable
  simp only [integral_eq_lintegral_of_nonneg_ae (.of_forall (n _)) (s _)]
  exact ⟨(ae_lt_top k h).mono fun v h => ⟨s v, (hasFiniteIntegral_iff_ofReal (.of_forall (n v))).2 h⟩,
    integrable_toReal_of_lintegral_ne_top k.aemeasurable h, integral_toReal k.aemeasurable (ae_lt_top k h)⟩

theorem integral_tails (x : Lat L) : (∀ᵐ v, IntegrableOn (tails (rand (Lim.of x)) v) (Ioi 0)) ∧
    Integrable (fun v => ∫ a in Ioi 0, tails (rand (Lim.of x)) v a) ∧ ∫ v, ∫ a in Ioi 0, tails (rand (Lim.of x)) v a ≤ x.col :=
  have l := lintegral_tails_le (Lim.of x)
  (integral_of_lintegral (random (p := True) _).measurable_tails (fun _ _ => measureReal_nonneg) (ne_top_of_le_ne_top (by simp) l)).imp_right
    (.imp_right (·.trans_le (ENNReal.toReal_le_of_le_ofReal (col_nonneg x) l)))

def tor (F : L.Sheaf ι) : Lat L := (exists_lat (le_sheaf_sat F) (by simp)).choose

theorem cut_tor (F : L.Sheaf ι) (z) : cut F (sheaf (sat F)) z = rk (sat F) * (tor F ⊓ z).col :=
  ((exists_lat (le_sheaf_sat F) (by simp)).choose_spec.2 z).trans (congrArg (· * _) (by simp))

scoped instance orders : Orders L where
  Place := Spot (Lim (Lat L))
  semifinite := (idealSpectrum _).semifinite
  exists_continuous := (idealSpectrum _).exists_continuous
  law F v := (sheafCorank F).toNNReal • .dirac ∞ + (rk (sat F)).toNNReal • rand (Lim.of (tor F)) v
  law_univ F v := by simp [← ENNReal.coe_add, ← Real.toNNReal_add]; simp [sheafCorank]

theorem law_eq (F : L.Sheaf ι) (v) : law F v = (sheafCorank F).toNNReal • .dirac ∞ + (rk (sat F)).toNNReal • rand (Lim.of (tor F)) v := rfl

theorem tail_eq (F : L.Sheaf ι) (v a) : tail F v a = sheafCorank F + rk (sat F) * tails (rand (Lim.of (tor F))) v a := by
  rw [tail, law_eq, measureReal_add_apply]; simp [tails]

theorem tail_max (F : L.Sheaf ι) (v a) : tail F v (max a 0) = tail F v a := by simp [tail]
theorem cut_top (F : L.Sheaf ι) (z) : cut F ⊤ z = sheafCorank F * z.col + cut F (sheaf (sat F)) z := by simpa [sheafCorank] using cut_sat z (le_top (a := F))
theorem dens_tors (F : L.Sheaf ι) : Dens (cut F (sheaf (sat F))) fun v a => tail F v a - sheafCorank F := ((Dens.lat _).mul _).congr (cut_tor F) (by simp [tail_eq])
theorem dens_tail (F : L.Sheaf ι) : Dens (cut F ⊤) (tail F) := ((Dens.one.mul _).add (dens_tors F)).congr (cut_top F) (by simp)

theorem cut_add_mono (l : F' ≤ F) (k : G ≤ G') (x y : Lat L) : cut F G (x + y) - cut F G x ≤ cut F' G' (x + y) - cut F' G' x := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x ((F.prod F').prod (G.prod G'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut_add]
  exact div_le_div_of_nonneg_right ((cut_anti y (Sheaf.smul_le_smul_right ‹_› l) _).trans (cut_mono y _ (Sheaf.smul_le_smul_right ‹_› k))) h.pos.le

theorem cut_le_add (F G : L.Sheaf ι) (x y : Lat L) : cut F G x ≤ cut F G (x + y) := by
  simpa [cut_sup] using cut_add_mono (le_refl F) (le_sup_left (a := F) (b := G)) x y

theorem cut_add_triangle (F G H : L.Sheaf ι) (x y : Lat L) : cut F H (x + y) - cut F H x ≤ cut F G y + (cut G H (x + y) - cut G H x) := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep x (H.prod (F.prod G))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have t := cut_triangle y (X • F) (X • G) (Y • H)
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut_add, cut_smul] at t ⊢
  have := h.pos; field_simp; linarith

theorem ae_integrable (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0) :=
  (integral_tails (tor F)).1.mono fun v h => by simp only [tail_eq, add_sub_cancel_left]; exact h.const_mul _

theorem integrable (F : L.Sheaf ι) : Integrable (locLen F) :=
  ((integral_tails (tor F)).2.1.const_mul (rk (sat F))).congr (.of_forall fun v => by simp [locLen, tail_eq, integral_const_mul])

theorem locLen_sub (l : F ≤ G) (s : sat G ≤ sat F) {x : Lat L} {r : ℝ} (e : ∀ z, cut F G z = r * (x ⊓ z).col) :
    ∀ᵐ v : L.Place, locLen F v - locLen G v = r * ∫ a in Ioi 0, tails (rand (Lim.of x)) v a := by
  have d := (((Dens.lat x).mul r).congr e fun _ _ => rfl).add (dens_tors G)
  have i := (integral_tails x).1.mp ((ae_integrable G).mono fun _ h k => IntegrableOn.add (k.const_mul r) h)
  rw [s.antisymm (sat.mono l)] at d
  filter_upwards [d.ae_integral_le (dens_tors F) (fun z => cut_add_cut_le z z l (le_sheaf (isBundle_sat F) s) (by simp)) i (ae_integrable F),
    (dens_tors F).ae_integral_le d (fun z => (cut_le_add _ _ z z).trans (cut_triangle ..)) (ae_integrable F) i, (integral_tails x).1,
    ae_integrable G] with v a b k h
  exact sub_eq_of_eq_add ((le_antisymm b a).trans ((integral_add (k.const_mul r) h).trans (congrArg (· + _) (integral_const_mul ..))))

theorem locLen_congr {F' G' : L.Sheaf κ} (l : F ≤ G) (s : sat G ≤ sat F) (l' : F' ≤ G') (s' : sat G' ≤ sat F') (e : ∀ z, cut F' G' z = cut F G z) :
    ∀ᵐ v : L.Place, locLen F v - locLen G v = locLen F' v - locLen G' v := by
  obtain ⟨x, -, h⟩ := exists_lat l s
  filter_upwards [locLen_sub l s h, locLen_sub l' s' fun z => (e z).trans (h z)] with v a b using a.trans b.symm

theorem tail_le (h : F ≤ G) (v a) : tail G v a ≤ tail F v a := by
  simpa [tail_max] using (dens_tail G).le (dens_tail F) (cut_add_mono h le_rfl) v (le_max_right a 0)

scoped instance smith : Smith L where
  law_move g F v := law_eq_of_tail rfl fun _ => (dens_tail _).unique (dens_tail F) (fun z => by simpa using cut_move z g F ⊤) v
  continuous_law F g c := by
    have i (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] : Integrable g μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [law_eq, integral_add_measure (i _) (i _), integral_smul_nnreal_measure]
    exact continuous_const.add (((random (Lim.of (tor F))).continuous_integral c).const_smul (rk (sat F)).toNNReal)
  measurable_tail F := (dens_tail F).elim fun _ h => h.1.measurable
  corank_le_tail F v a := by simp [tail_eq, tails, mul_nonneg]
  tail_sheaf X v a := by
    have e : sheaf (sat (sheaf X)) = sheaf X := by by_cases h : Bdl X <;> simp [h, sheaf_of_not_isBundle]
    simpa [tail_max, sub_eq_zero] using (dens_tors (sheaf X)).unique (Dens.one.mul 0) (by simp [e]) v (le_max_right a 0)
  tail_anti := tail_le
  tail_prod F G v a := by
    simpa [tail_max] using (dens_tail (F.prod G)).unique ((dens_tail F).add (dens_tail G)) (fun z => by simpa using cut_prod z F ⊤ G ⊤) v (le_max_right a 0)
  tail_le_of_injective f F G h v a := by
    have l : F.map f ≤ G := map_le_iff.2 (h.ge.trans inf_le_right)
    have e z : cut G ((sheaf (sat F)).map f) z = cut F (sheaf (sat F)) z := by rw [cut_map, ← cut_inf, inf_comm, h]
    simpa [tail_max] using (dens_tors F).le (dens_tors G)
      (by simp only [← e]; exact cut_add_mono le_rfl (le_sheaf (isBundle_sat G) (by simpa using sat.mono l))) v (le_max_right a 0)
  tail_le_of_surjective f F G l h v a := by
    simpa [tail_max] using (dens_tors G).le (dens_tors F) (fun x y => (cut_add_mono le_rfl h x y).trans
      (by simp only [sup_comm _ G, cut_sup, cut_map]; exact cut_add_mono (map_le_iff.1 l) le_rfl x y)) v (le_max_right a 0)
  tail_map_le f X Y b c v a := by
    have l := sheaf_mono (Bdl.sup b c) (le_sup_left (a := X))
    have e z : cut ((sheaf X).map f) ((sheaf Y).map f) z ≤ exc Y X * z.col := by
      rw [cut_map]
      refine ((cut_anti z (map_le_iff.1 le_rfl) _).trans (cut_mono z _ (sheaf_mono (Bdl.sup b c) le_sup_right))).trans_eq ?_
      rw [cut_sat z l, sat_sheaf b, sat_sheaf (Bdl.sup b c), inf_eq_right.2 l, cut_self, add_zero, exc, sup_comm]
    simpa [tail_max] using (dens_tail ((sheaf X).map f)).le ((dens_tail ((sheaf Y).map f)).add (Dens.one.mul (exc Y X))) (fun x y => by
      rw [show (x + y).col = x.col + y.col from col_add x y]
      linarith [e y, cut_add_triangle ((sheaf X).map f) ((sheaf Y).map f) ⊤ x y]) v (le_max_right a 0)
  lenTo_map_le f F G l v a := by
    obtain ⟨Ψ, d, t⟩ := ((dens_tail F).sub (dens_tail G)).sub ((dens_tail (F.map f)).sub (dens_tail (G.map f)))
    have := d.prim_nonneg (fun z => ge_of_tendsto' (t z) fun _ => sub_nonneg.2 (cut_map_le _ f l)) v a
    simp only [lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), sub_sub_sub_cancel_left]
    exact sub_nonneg.1 (this.trans_eq (integral_sub ((integrableOn_tail ..).sub (integrableOn_tail ..)) ((integrableOn_tail ..).sub (integrableOn_tail ..))))
  ae_integrableOn_tail := ae_integrable
  integrable_locLen := integrable
  hiddenLength_anti {_ _ F G} l s := by
    obtain ⟨x, e, h⟩ := exists_lat l s
    have := integral_congr_ae (locLen_sub l s h)
    rw [integral_sub (integrable F) (integrable G), integral_const_mul] at this
    unfold hid; linarith [this.trans_le (mul_le_mul_of_nonneg_left (integral_tails x).2.2 (rk_nonneg (sat G)))]
  locLen_exact f F G l s := by
    have e := s.antisymm (sat.mono l)
    filter_upwards [locLen_congr (le_sup_left : F ≤ F ⊔ G ⊓ ker f) (by simp [e]) (inf_le_inf_right (ker f) l) (by simp [e])
        fun z => by rw [cut_sup, ← cut_inf z F, ← inf_assoc, inf_eq_left.2 l],
      locLen_congr (sup_le l inf_le_left : F ⊔ G ⊓ ker f ≤ G) (by simp [e]) (Lin.Sub.map_mono f l) (by simp [e])
        fun z => by rw [cut_map, Lin.Sub.comap_map, ← cut_inf, sup_inf_assoc_of_le _ l, inf_comm]] with v a b using by linarith

end GaussianFoundations.Places.Proof
end
end

-- Places/Orders/Products.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} {I I' X Y Q : L.Sheaf Unit}

theorem real_add {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s) :
    (μ + ν).real s = μ.real s + ν.real s := measureReal_add_apply

def own (I : L.Sheaf Unit) : Lat L := lat I (sheaf (sat I))

theorem isLat_sheaf_sat (h : I ≠ ⊥) : IsLat I (sheaf (sat I)) := ⟨le_sheaf_sat I, by simp, (rk_nonneg _).lt_of_ne' (by simpa)⟩

theorem cut_top_eq_cork_mul_add (I : L.Sheaf Unit) (z) : cut I ⊤ z = sheafCorank I * z.col + rk (sat I) * (own I ⊓ z).col := by
  obtain rfl | h := eq_or_ne I ⊥
  · simp [cut_bot]
  · rw [cut_top, own, (isLat_sheaf_sat h).col_inf, sat_sheaf (isBundle_sat I), mul_div_cancel₀ _ (by simpa)]

theorem tail_of_dens {x : Lat L} {σ} (d : Density True (fun z => col (Lim.of x ⊓ z)) σ) (e : I ≠ ⊥ → own I = x) (v a) :
    tail I v a = sheafCorank I + rk (sat I) * σ v (max a 0) := by
  simpa [tail_max] using (dens_tail I).unique ((Dens.one.mul (sheafCorank I)).add (Dens.mul (ψ := fun z => (x ⊓ z).col) (rk (sat I)) ⟨_, d, fun z => (Lim.of x ⊓ z).tendsto⟩))
    (fun z => by rw [cut_top_eq_cork_mul_add]; by_cases h : I = ⊥ <;> simp [h, e]) v (le_max_right a 0)

theorem tail_eq_cork_add_rk_mul_tails (I : L.Sheaf Unit) (v a) : tail I v a = sheafCorank I + rk (sat I) * tails (rand (Lim.of (own I))) v a := by
  rw [tail_of_dens (density _) fun _ => rfl]; simp [tails]

theorem law_eq_smul_dirac_add_smul_rand (I : L.Sheaf Unit) (v) : law I v = (sheafCorank I).toNNReal • .dirac ∞ + (rk (sat I)).toNNReal • rand (Lim.of (own I)) v := by
  refine ext_of_real_Ioi (by simp [← ENNReal.coe_add, ← Real.toNNReal_add]; simp [sheafCorank]) fun a _ => (tail_eq_cork_add_rk_mul_tails I v a).trans ?_
  rw [measureReal_add_apply]; simp [tails]

theorem own_mul_inf_sub_formulas (h : Sheaf.Apart I I') (n : I ≠ ⊥) (n' : I' ≠ ⊥) : own (I * I') = own I + own I' ∧ own (I ⊓ I') = own I ⊔ own I' ∧
    own I - own I' = lat (I ⊓ I') (sheaf (sat I) ⊓ I') ∧ IsLat (I ⊓ I') (sheaf (sat I) ⊓ I') := by
  have a := apart_sat h
  have b := (apart_sat h.symm).symm
  have c := apart_sat b
  have e : I * sheaf (sat I') ⊓ sheaf (sat I) * I' = I ⊓ I' := by
    rw [mul_sheaf a, sheaf_mul b]; have := le_sheaf_sat I; have := le_sheaf_sat I'; order
  have d := (isLat_sheaf_sat n).diff (isLat_sheaf_sat n')
  simp only [own, lat_add (isLat_sheaf_sat n) (isLat_sheaf_sat n'), lat_sup (isLat_sheaf_sat n) (isLat_sheaf_sat n'), lat_sub (isLat_sheaf_sat n) (isLat_sheaf_sat n'), e] at d ⊢
  simpa [sat_mul h, sheaf_inf, sheaf_mul b, sheaf_mul c] using d

theorem law_mul (h : Sheaf.Apart I I') (v : L.Place) : law (I * I') v = law I v ∗ law I' v := by
  refine ext_of_real_Ioi (by simp) fun a p => (tail_of_dens (x := own I + own I') (Lim.of_add (own I) _ ▸ density_add ..)
    (fun n => (own_mul_inf_sub_formulas h (by rintro rfl; simp at n) (by rintro rfl; simp at n)).1) v a).trans ?_
  simp only [law_eq_smul_dirac_add_smul_rand, Measure.add_conv, Measure.conv_add, ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_smul_right]
  simp only [← ENNReal.smul_def]
  simp only [real_add, measureReal_nnreal_smul_apply, sheafCorank, rk_mul h]
  simp [rk_le_one, tails, Measure.dirac_conv, Measure.conv_dirac]; simp [Measure.real]; ring

theorem tail_inf (h : Sheaf.Apart I I') (v a) : tail (I ⊓ I') v a = 1 - (1 - tail I v a) * (1 - tail I' v a) := by
  rw [tail_of_dens (x := own I ⊔ own I') (Lim.of_sup (own I) _ ▸ density_sup ..)
    (fun n => (own_mul_inf_sub_formulas h (by rintro rfl; simp at n) (by rintro rfl; simp at n)).2.1), tail_eq_cork_add_rk_mul_tails I, tail_eq_cork_add_rk_mul_tails I']
  simp [sheafCorank, h.indep.rk_inf, tails]; ring

theorem isLat_mod (h : IsLat Y X) (I : L.Sheaf Unit) : IsLat (X * I ⊔ Y) X := h.upper le_sup_right (sup_le ((mul_le_inf ..).trans inf_le_left) h.le)

theorem cut_top_lat (h : IsLat Y X) (a : Sheaf.Apart Y I := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart X I := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    cut I ⊤ (lat Y X) = (lat (X * I ⊔ Y) X).col := by
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [h.cut, ← Sheaf.mul_def, Sheaf.mul_top, (isLat_mod h I).col, len_of_ge (isLat_mod h I).le]

theorem cut_sup_top (h : Sheaf.Apart I I') (z) : cut (I ⊔ I') ⊤ z = sheafCorank I' * cut I ⊤ z + rk (sat I') * cut I ⊤ (own I' ⊓ z) := by
  obtain rfl | n := eq_or_ne I' ⊥
  · simp
  have := apart_sat h
  have o := isLat_sheaf_sat n
  obtain ⟨Y, X, latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep z (I.prod (I'.prod (sheaf (sat I'))))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have m := isLat_mod k I
  convert cut_top_eq_cork_mul_add I' (lat (X * I ⊔ Y) X) using 1
  · simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [k.cut, m.cut, ← Sheaf.mul_def, Sheaf.mul_top, Sheaf.Apart.mul_sup]; congr 2; ac_rfl
  · rw [cut_top_lat k, own, lat_inf o k, lat_inf o m, cut_top_lat (o.min k)]
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.mul_sup]; congr 4; ac_rfl

theorem tail_sup (h : Sheaf.Apart I I') (v a) : tail (I ⊔ I') v a = tail I v a * tail I' v a := by
  have d : Dens (fun z => (own I ⊓ own I' ⊓ z).col) _ :=
    ⟨_, density_inf (Lim.of (own I)) (Lim.of (own I')), fun z => (Lim.of (own I) ⊓ Lim.of (own I') ⊓ z).tendsto⟩
  rw [← tail_max, (dens_tail (I ⊔ I')).unique (((dens_tail I).mul (sheafCorank I')).add ((((Dens.lat (own I')).mul (sheafCorank I)).add (d.mul (rk (sat I)))).mul (rk (sat I'))))
    (fun z => by rw [cut_sup_top h, cut_top_eq_cork_mul_add I (_ ⊓ _), Lattices.inf_assoc]) v (le_max_right a 0)]
  simp [tail_eq_cork_add_rk_mul_tails, tails]; ring

theorem height_sup (h : Sheaf.Apart I I') :
    height (I ⊔ I') = sheafCorank I' * height I + sheafCorank I * height I' + rk (sat I) * rk (sat I') * (own I ⊓ own I').col := by
  obtain rfl | n := eq_or_ne I ⊥; simp
  obtain rfl | n' := eq_or_ne I' ⊥; simp
  have c := apart_sat (apart_sat h.symm).symm
  have e := col_sup (own I) (own I')
  have m := height_mul c
  have p : rk (sat I) ≠ 0 := by simpa
  have q : rk (sat I') ≠ 0 := by simpa
  have k := isLat_sheaf_sat (I := I ⊓ I') fun e => mul_ne_zero p q (by rw [← h.indep.rk_inf, ← Hom.map_inf, e]; simp)
  rw [← (own_mul_inf_sub_formulas h n n').2.1] at e
  rw [sheaf_mul c] at m
  generalize own I ⊓ own I' = x at e
  simp only [col_eq, own, k.col, (isLat_sheaf_sat n).col, (isLat_sheaf_sat n').col] at e
  simp [sheaf_inf, m, h.indep.rk_inf] at e
  field_simp at e; rw [sheafCorank_unit, sheafCorank_unit]; linarith [height_sup_add_inf I I']

theorem hiddenPart_sup (h : Sheaf.Apart I I') : hid (I ⊔ I') = sheafCorank I' * hid I + sheafCorank I * hid I' := by
  have l := lintegral_tails_mul (Lim.of (own I)) (Lim.of (own I'))
  obtain ⟨a, b, c⟩ := integral_of_lintegral (α := L.Place) (σ := fun v a => tails (rand (Lim.of (own I))) v a * tails (rand (Lim.of (own I'))) v a)
    (density_inf (p := True) (Lim.of (own I)) (Lim.of (own I'))).measurable
    (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg) (l.trans_ne (by simp))
  replace c := c.trans ((congrArg _ l).trans (ENNReal.toReal_ofReal (col_nonneg _)))
  have e : ∫ v, locLen (I ⊔ I') v = ∫ v, (sheafCorank I' * locLen I v + sheafCorank I * locLen I' v +
      rk (sat I) * rk (sat I') * ∫ a in Ioi 0, tails (rand (Lim.of (own I))) v a * tails (rand (Lim.of (own I'))) v a) := integral_congr_ae <| by
    filter_upwards [a, ae_integrable I, ae_integrable I'] with v a i j
    simp only [locLen, ← integral_const_mul]
    rw [← integral_add (i.const_mul _) (j.const_mul _), ← integral_add ((i.const_mul _).fun_add (j.const_mul _)) (a.const_mul _)]
    congr; ext x; rw [tail_sup h, ← pow_unit I', sheafCorank_sup_pow h.symm, pow_unit, tail_eq_cork_add_rk_mul_tails, tail_eq_cork_add_rk_mul_tails]; ring
  rw [integral_add (((integrable I).const_mul _).fun_add ((integrable I').const_mul _)) (b.const_mul _),
    integral_add ((integrable I).const_mul _) ((integrable I').const_mul _)] at e
  simp only [integral_const_mul, c, integral_locLen, ← Lim.of_inf, Lim.col_of, col_eq] at e
  linarith [height_sup h]

theorem ae_rand_finite (x : Lat L) : ∀ᵐ v : L.Place, ∀ᵐ e ∂rand (Lim.of x) v, e < ∞ := by
  have l := lintegral_tails_le (Lim.of x)
  simp only [tails, lintegral_real_Ioi] at l
  exact (ae_lt_top ((random (p := True) _).lintegral measurable_id' measurable_snd) (ne_top_of_le_ne_top (by simp) l)).mono
    fun _ h => ae_lt_top measurable_id' h.ne

theorem tail_inf_comap (f : Mat ι Unit) {Y : L.Sub ι} (b : Bdl Y) (h : Sheaf.Apart I (sheaf Y)) {x : ℝ} (q : 0 ≤ x) : ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v x = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | .ofReal x < e.2 - e.1} := by
  have e z : cut (sheaf Y ⊓ I.comap f) ⊤ z = (Nat.card ι - rk Y) * z.col + cut I ((sheaf Y).map f) z := by
    rw [cut_top, cut_map, ← cut_inf z (I.comap f), inf_comm (I.comap f), cut_sat z (inf_le_left (a := sheaf Y)),
      inf_eq_right.2 (sheaf_mono b ((le_sheaf_iff b).1 inf_le_left)), sat_sheaf b, sheafCorank]; ring
  replace h := apart_map f h
  generalize (sheaf Y).map f = I' at e h
  have e' z : cut I I' z = sheafCorank I * rk (sat I') * z.col + rk (sat I) * rk (sat I') * ((own I - own I') ⊓ z).col := by
    obtain rfl | n := eq_or_ne I ⊥; simp [cut_bot]
    obtain rfl | n' := eq_or_ne I' ⊥; rw [← cut_inf]; simp
    obtain ⟨-, -, a, k⟩ := own_mul_inf_sub_formulas h n n'
    have p : 0 < rk (sat I) * rk (sat I') := by simpa [h.indep.rk_inf] using k.pos
    rw [a, k.col_inf, ← cut_inf, cut_sat z inf_le_right, Hom.map_inf, sheaf_inf (isBundle_sat _) (isBundle_sat _), inf_left_comm, inf_eq_left.2 (le_sheaf_sat I')]
    simp [h.indep.rk_inf, mul_div_cancel₀ _ p.ne', sheafCorank, sub_mul]
  obtain ⟨Ψ, d, t⟩ := dens_tail (sheaf Y ⊓ I.comap f)
  filter_upwards [d.weaken.ae_unique ((Density.one.mul (Nat.card ι - rk Y)).add ((Density.one.mul (sheafCorank I * rk (sat I'))).add
    ((density_sub (Lim.of (own I)) (Lim.of (own I'))).mul (rk (sat I) * rk (sat I'))))) (fun z => tendsto_nhds_unique
      ((t z).congr fun _ => by rw [e, e']; rfl) ((z.tendsto.const_mul _).add ((z.tendsto.const_mul _).add ((Lim.tendsto _).const_mul _)))) q,
    ae_rand_finite (own I')] with v k z
  have m : MeasurableSet {e : ℝ≥0∞ × ℝ≥0∞ | .ofReal x < e.2 - e.1} := measurableSet_lt measurable_const (by fun_prop)
  have z : rand (Lim.of (own I')) v {e | e < ∞} = 1 := (mem_ae_iff_prob_eq_one measurableSet_Iio).1 z
  have u (μ : Measure ℝ≥0∞) [SFinite μ] : ((Measure.dirac ∞).prod μ).real {e | .ofReal x < e.2 - e.1} = 0 := by
    simp [Measure.dirac_prod, map_measureReal_apply measurable_prodMk_left m]
  have w : ((rand (Lim.of (own I')) v).prod (.dirac ∞)).real {e | .ofReal x < e.2 - e.1} = 1 := by
    rw [Measure.prod_dirac, map_measureReal_apply measurable_prodMk_right m, Measure.real, ENNReal.toReal_eq_one_iff, ← z]
    apply congrArg; ext e; obtain rfl | l := eq_top_or_lt_top e; simp; simp [l, l.ne]
  rw [k, tails, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← Measure.prod_swap,
    map_measureReal_apply measurable_swap (measurableSet_Ioi.preimage (by fun_prop))]
  simp only [law_eq_smul_dirac_add_smul_rand, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right]
  simp [real_add, u, w, preimage]; ring

section
variable {Ψ : L.Sheaf (ι ⊕ κ)} (h : IsConstantBasePacking Ψ Q) (b : Sheaf.Apart F Ψ)
include h b

theorem tail_pack (v a) : tail (pack Ψ F) v a = rk (sat Q) * tail F v a := by
  simpa [tail_max] using (dens_tail (pack Ψ F)).unique ((dens_tail F).mul (rk (sat Q))) (fun z => by rw [← h.cut b (by simp), h.pack_top]) v (le_max_right a 0)

omit b in
theorem card_pack : (Nat.card κ : ℝ) = rk (sat Q) * Nat.card ι := by simpa [h.pack_top] using (h.height_rk (F := ⊤) (by simp)).2

theorem law_pack (v : L.Place) : law (pack Ψ F) v = (rk (sat Q)).toNNReal • law F v :=
  ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 (by simp [card_pack h])) fun a _ => by simpa [tail] using tail_pack h b v a

theorem sheafCorank_pack_and_hid_pack : sheafCorank (pack Ψ F) = rk (sat Q) * sheafCorank F ∧ hid (pack Ψ F) = rk (sat Q) * hid F := by
  simp only [hid, locLen, sheafCorank, h.height_rk b, tail_pack h b, card_pack h, ← mul_sub, integral_const_mul, and_self]

end

theorem tail_empty [IsEmpty ι] (F : L.Sheaf ι) (v a) : tail F v a = 0 := le_antisymm ((tail_le_card ..).trans (by simp)) (by simp)
theorem law_empty [IsEmpty ι] (F : L.Sheaf ι) (v : L.Place) : law F v = 0 := Measure.measure_univ_eq_zero.1 (by rw [law_univ]; simp)

theorem pow_laws (h : Sheaf.Apart I F) : (∀ v : L.Place, law (I • F) v = law I v ∗ law F v) ∧ Pure F (I.pow ι) ∧
    (∀ v a, tail (F ⊔ I.pow ι) v a = tail F v a * tail I v a) ∧ hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I := by
  cases isEmpty_or_nonempty ι
  · obtain rfl : F = ⊤ := top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem F
    simp [law_empty, Pure, tail_empty]
  obtain ⟨Φ, Q, p, -, r, k⟩ := exists_packer ι Unit (I.prod F)
  obtain ⟨a, b⟩ := prod_apart.1 k
  have q : 0 < rk (sat Q) := r ▸ inv_pos.2 (mod_cast Nat.card_pos)
  have c := apart_pack a h
  have d : Sheaf.Apart (I.pow ι) Φ := (ApartFrom Φ).pow a
  have e : pack Φ (I.pow ι) = I := by simpa [p.pack_top, pow_unit] using p.smul (F := ⊤) (by simp) a (by simp)
  refine ⟨fun v => MulAction.injective₀ (Real.toNNReal_pos.2 q).ne' ?_, fun v x => mul_left_cancel₀ q.ne' ?_,
    fun v x => mul_left_cancel₀ q.ne' ?_, mul_left_cancel₀ q.ne' ?_⟩
  · dsimp only
    rw [← law_pack p (a.smul_left b), p.smul b a h, ← Sheaf.mul_def, law_mul c, law_pack p b]; exact Measure.conv_smul_right ..
  · simp only [mul_add, ← tail_pack p b, ← tail_pack p d, ← tail_pack p (b.sup_left d), ← tail_pack p (b.inf_left d), p.sup b d, p.pack_inf, e,
      tail_sup c.symm, tail_inf c.symm]; ring
  · rw [← tail_pack p (b.sup_left d), p.sup b d, e, tail_sup c.symm, tail_pack p b, mul_assoc]
  · rw [← (sheafCorank_pack_and_hid_pack p (b.sup_left d)).2, p.sup b d, e, hiddenPart_sup c.symm]; simp only [sheafCorank_pack_and_hid_pack p b]; ring

theorem product_laws (h : Sheaf.Apart G F) (v : L.Place) :
    law (Sheaves.product G F) v = law G v ∗ law F v ∧ ∀ a, tail (G.left ι ⊔ F.right κ) v a = tail G v a * tail F v a := by
  cases isEmpty_or_nonempty ι; simp [law_empty, tail_empty]
  cases isEmpty_or_nonempty κ; simp [law_empty, tail_empty]
  obtain ⟨Φ, Q, p, p', r, k⟩ := exists_packer ι κ (F.prod G)
  obtain ⟨a, b⟩ := prod_apart.1 k
  have q : 0 < rk (sat Q) := r ▸ inv_pos.2 (mod_cast Nat.card_pos)
  obtain ⟨l, -, t, -⟩ := pow_laws (apart_pack b h).symm
  refine ⟨MulAction.injective₀ (Real.toNNReal_pos.2 q).ne' ?_, fun x => mul_left_cancel₀ q.ne' ?_⟩
  · dsimp only
    rw [← law_pack p' (apart_along (b.product_left a)), p.product p' a b h, l, Measure.conv_comm, law_pack p a]; exact Measure.conv_smul_right ..
  · have c := apart_along (κ := κ) (b.product_left (G := (⊤ : L.Sheaf ι)) (by simp))
    have d := apart_along (κ := κ) (Sheaf.Apart.product_left (F := (⊤ : L.Sheaf κ)) (by simp) a)
    rw [← product_top, ← top_product, ← tail_pack p' (c.sup_left d), p'.sup c d, p.product p' (by simp) b (by simp), p.product p' a (by simp) (by simp),
      p.pack_top, Sheaf.top_smul, Sheaf.smul_top, t, tail_pack p a]; ring

end GaussianFoundations.Places.Proof
end
end

-- Places/Orders/Norm.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L]

def Null (f : ℕ → ℝ) : Prop := ∃ η, Tendsto η (hyperfilter ℕ) (𝓝 0) ∧ ∀ n, f n ≤ η n

namespace Null
variable {f g : ℕ → ℝ} {a : ℝ}

theorem zero : Null fun _ => 0 := ⟨_, tendsto_const_nhds, fun _ => le_rfl⟩
theorem of_tendsto (h : Tendsto f (hyperfilter ℕ) (𝓝 a)) (l : a ≤ 0) : Null f := ⟨_, tendsto_sub_nhds_zero_iff.2 h, fun _ => by linarith⟩
theorem mono (h : Null f) (l : ∀ n, g n ≤ f n) : Null g := h.imp fun _ h => ⟨h.1, fun n => (l n).trans (h.2 n)⟩
theorem add : Null f → Null g → Null fun n => f n + g n := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, add_zero (0 : ℝ) ▸ s.add t, fun n => add_le_add (h n) (k n)⟩

theorem mul (p : 0 ≤ a) : Null f → Null fun n => a * f n :=
  fun ⟨η, s, h⟩ => ⟨fun n => a * η n, by simpa using s.const_mul a, fun n => mul_le_mul_of_nonneg_left (h n) p⟩

theorem le (t : Tendsto f (hyperfilter ℕ) (𝓝 a)) : Null f → a ≤ 0 := fun ⟨_, s, h⟩ => le_of_tendsto_of_tendsto' t s h

end Null

section
variable {F F' G G' A H P Q U U' X Y : L.Sheaf Unit} (z w : Lat L) {S : Set Site}

def rest (F G : L.Sheaf Unit) (z : Lat L) : ℝ := len G F - cut F G z

theorem rest_inf : rest (F ⊓ G) G z = rest F G z := by rw [rest, cut_inf, inf_comm, len_self_inf, rest]

theorem rest_eq (h : IsLat Y X) (s : sat G ≤ sat F) (a : Sheaf.Apart Y F := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart Y G := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
    (c : Sheaf.Apart X F := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (d : Sheaf.Apart X G := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    sat (Y • G) ≤ sat (X • F) ∧ rest F G (lat Y X) = len (Y • G) (X • F) / rk (sat X) := by
  have e := len_sup_eq (X • G) (Y • G) (X • F)
  rw [sup_eq_left.2 (Sheaf.smul_le_smul_left d h.le), len_smul_right d c s, sup_comm] at e
  refine ⟨by rw [sat_smul b, sat_smul c, h.sat_eq]; gcongr, ?_⟩
  rw [rest, h.cut a b c d]; have := h.pos; field_simp; linarith

theorem rest_nonneg (s : sat G ≤ sat F) : 0 ≤ rest F G z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (F.prod G)
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  exact (rest_eq h s).2 ▸ div_nonneg (len_nonneg (rest_eq h s).1) h.pos.le

theorem rest_mono (s : sat G' ≤ sat F') (l : F' ≤ F) (k : G ≤ G') : rest F G z ≤ rest F' G' z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z ((F.prod G).prod (F'.prod G'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [(rest_eq h s).2, (rest_eq h ((sat.mono k).trans (s.trans (sat.mono l)))).2]
  exact div_le_div_of_nonneg_right (len_mono (Sheaf.smul_le_smul_right ‹_› k) (Sheaf.smul_le_smul_right ‹_› l) (rest_eq h s).1) h.pos.le

theorem rest_sup_inf (s : sat G ≤ sat F) (t : sat G' ≤ sat F') :
    rest (F ⊔ F') (G ⊔ G') z ≤ rest F G z + rest F' G' z ∧ rest (F ⊓ F') (G ⊓ G') z ≤ rest F G z + rest F' G' z := by
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z ((F.prod G).prod (F'.prod G'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  rw [(rest_eq h s).2, (rest_eq h t).2, (rest_eq (F := F ⊔ F') (G := G ⊔ G') h (by simp only [Hom.map_sup]; gcongr)).2,
    (rest_eq (F := F ⊓ F') (G := G ⊓ G') h (by simp only [Hom.map_inf]; gcongr)).2]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.smul_sup, Sheaf.Apart.smul_inf, ← add_div, div_le_div_iff_of_pos_right h.pos]
  exact ⟨len_sup_sup (rest_eq h s).1 (rest_eq h t).1, len_inf_inf (rest_eq h s).1 (rest_eq h t).1⟩

theorem rest_le (s : sat G ≤ sat F) : rest F G w ≤ rest F G z + rk (sat G) * (z - w).col := by
  obtain ⟨x, -, e⟩ := exists_lat (inf_le_right : F ⊓ G ≤ G) (by simpa)
  have t := mul_le_mul_of_nonneg_left (col_triangle x z w) (rk_nonneg (sat G))
  rw [col_sub x, col_sub x] at t
  simp only [cut_inf, col_eq] at e t
  simp only [rest, e]; linarith

theorem rest_mul (s : sat G ≤ sat F) (t : sat G' ≤ sat F') (a : Sheaf.Apart (F.prod G) (F'.prod G')) :
    rest (F * F') (G * G') (z + w) ≤ rk (sat G') * rest F G z + rk (sat G) * rest F' G' w := by
  simp only [apart_prod, prod_apart] at a
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z ((F.prod G).prod (F'.prod G'))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  obtain ⟨Y', X', latPresentationEq, k, latFactorsAway⟩ := Lat.exists_rep w (((F.prod G).prod (F'.prod G')).prod (Y.prod X))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have e : sat (F ⊓ G) = sat G := by simpa
  have e' : sat (F' ⊓ G') = sat G' := by simpa
  have u : sat (G * G') ≤ sat ((F ⊓ G) * (F' ⊓ G')) := by simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [sat_mul, e, e', le_rfl]
  have l := len_mul_le (Y := Y * G) (X := X * (F ⊓ G)) (Y' := Y' * G') (X' := X' * (F' ⊓ G'))
    (by simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [sat_mul, e, h.sat_eq]) (by simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [sat_mul, e', k.sat_eq])
  refine (rest_mono _ u ((Sheaf.Apart.mul_le_mul_left (I' := F) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) inf_le_left).trans
    (Sheaf.Apart.mul_le_mul_right (J' := F') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) inf_le_left)) le_rfl).trans ?_
  rw [← rest_inf (F := F), ← rest_inf (F := F'), lat_add h k, (rest_eq h e.ge).2, (rest_eq k e'.ge).2, (rest_eq (h.mul k) u).2]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [← Sheaf.mul_def, rk_mul, e, e'] at l ⊢
  rw [mul_mul_mul_comm Y, mul_mul_mul_comm X]; have := h.pos; have := k.pos; field_simp; linarith

def fill (P U : L.Sheaf Unit) (w : Lat L) : ℝ := w.col - cut P U w / rk (sat U)

theorem fill_mono (h : P ≤ Q) (U) : fill P U w ≤ fill Q U w := sub_le_sub_left (div_le_div_of_nonneg_right (cut_anti w h U) (by simp)) _
theorem fill_bot (h : 0 < rk (sat U)) : fill ⊥ U w = 0 := by rw [fill, cut_bot, mul_div_cancel_left₀ _ h.ne', sub_self]
theorem fill_le (P U : L.Sheaf Unit) : fill P U w ≤ w.col := sub_le_self _ (div_nonneg (cut_nonneg ..) (by simp))

theorem cut_height (h : IsLat Y X) (l : P ≤ U) (a : Sheaf.Apart Y P := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (b : Sheaf.Apart Y U := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))
    (c : Sheaf.Apart X P := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (d : Sheaf.Apart X U := by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) :
    cut P U (lat Y X) = (height (X * P ⊔ Y * U) - height (X * U)) / rk (sat X) := by
  rw [h.cut a b c d, len_of_ge (sup_le (Sheaf.smul_le_smul_right d l) (Sheaf.smul_le_smul_left d h.le))]; rfl

theorem exists_piece (p : 0 < rk (sat U)) (q : 0 < rk (sat U')) (a : A ≤ U) (b : P ≤ U) (c : Q ≤ U') (d : H ≤ A * U')
    (o : Sheaf.Apart (U.prod (A.prod P)) (U'.prod Q)) :
    ∃ y : Lat L, y.col = fill (A ⊔ P) U w - fill A U w ∧ fill H (U * U') w + fill Q U' y ≤ fill (H ⊔ P * Q) (U * U') w := by
  simp only [apart_prod, prod_apart] at o
  obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep w ((U.prod (A.prod P)).prod (H.prod (U'.prod Q)))
  subst latPresentationEq
  try simp only [Places.apart_prod] at latFactorsAway
  casesm* _ ∧ _
  have u := h.mul (⟨le_rfl, rfl, p⟩ : IsLat U U)
  have l : X * A ⊔ Y * U ≤ X * (A ⊔ P) ⊔ Y * U := sup_le_sup_right (Sheaf.Apart.mul_le_mul_right (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) le_sup_left) _
  have l' : X * (A ⊔ P) ⊔ Y * U ≤ X * U := sup_le (Sheaf.Apart.mul_le_mul_right ‹_› (sup_le a b)) u.le
  have k := (u.upper le_sup_right (l.trans l')).lower l l'
  have r := (congrArg rk (u.upper le_sup_right l').sat_eq).trans (rk_mul ‹_›)
  have d' : H ≤ U * U' := d.trans (Sheaf.Apart.mul_le_mul_left ‹_› a)
  have e : P * Q ≤ U * U' := (Sheaf.Apart.mul_le_mul_left ‹_› b).trans (Sheaf.Apart.mul_le_mul_right ‹_› c)
  have m : len (X * (P * Q)) ((X * A ⊔ Y * U) * U') ≤ len (X * (P * Q)) (X * H ⊔ Y * (U * U')) := by
    simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [Sheaf.Apart.sup_mul, mul_assoc]
    exact len_mono le_rfl (sup_le_sup_right (Sheaf.Apart.mul_le_mul_right (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) d) _)
      ((sat.mono (Sheaf.Apart.mul_le_mul_right (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) e)).trans ((h.sat_smul (G := U * U') (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done))).ge.trans (sat.mono le_sup_right)))
  have f : (X * (A ⊔ P) ⊔ Y * U) * Q ⊔ (X * A ⊔ Y * U) * U' = X * (P * Q) ⊔ (X * A ⊔ Y * U) * U' := by
    rw [Sheaf.Apart.mul_sup ‹_› ‹_›, sup_comm (X * A), sup_assoc, Sheaf.Apart.sup_mul (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), sup_assoc,
      sup_eq_right.2 (Sheaf.Apart.mul_le_mul_right (I := X * A ⊔ Y * U) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) c), mul_assoc]
  have := h.pos
  refine ⟨lat (X * A ⊔ Y * U) (X * (A ⊔ P) ⊔ Y * U), ?_, ?_⟩ <;> simp only [fill]
  · rw [k.col, r, cut_height h a, cut_height h (sup_le a b)]; field_simp; ring
  · rw [k.col, cut_height k c, cut_height h d', cut_height h (sup_le d' e), f, height_mul (I := X * (A ⊔ P) ⊔ Y * U) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), r,
      Sheaf.Apart.mul_sup (J := H) ‹_› (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), sup_comm (X * H) (X * _), sup_assoc, rk_mul (I := U) ‹_›]
    rw [len, len, height_mul (I := X * A ⊔ Y * U) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)), k.sat_eq, r] at m
    field_simp; linarith

end

variable {P P' G G' U U' : ℕ → L.Sheaf Unit} {I : L.Sheaf Unit} {S : Set Site} {v : Spot (Lim (Lat L))} {b b' : ℝ≥0∞} {τ τ' : ℝ} {K K' : Lim (Lat L)}

structure Kills (K : Lim (Lat L)) (P G U : ℕ → L.Sheaf Unit) : Prop where
  le (n) : P n ≤ U n
  sat_le (n) : sat (P n) ≤ sat (G n)
  null : Null fun n => rest (G n) (P n) (K.seq n) / rk (sat (U n))

theorem Kills.mono (h : Kills K P G U) (l : Below K K') : Kills K' P G U := ⟨h.le, h.sat_le, (h.null.add (.of_tendsto (K - K').tendsto l)).mono fun n => by
  refine (div_le_div_of_nonneg_right (rest_le (K.seq n) _ (h.sat_le n)) (rk_nonneg (sat (U n)))).trans ?_
  rw [add_div, add_le_add_iff_left, mul_comm]
  exact div_le_of_le_mul₀ (by simp) (col_nonneg _) (mul_le_mul_of_nonneg_left (rk_mono (sat.mono (h.le n))) (col_nonneg ((K - K').seq n)))⟩

def KillsAt (v : Spot (Lim (Lat L))) (b : ℝ≥0∞) (P G U : ℕ → L.Sheaf Unit) : Prop := b ≠ ∞ → ∃ K, ord K v ≤ b ∧ Kills K.rep P G U

theorem ord_zero (v : Spot (Lim (Lat L))) : ord 0 v = 0 := congrFun (Measure.eq_of_ae_eq (g := fun _ => 0)
  ((col_rep_eq_zero (J := 0)).1 (le_of_eq (by simpa using IdealMonoid₂.col_rep_add (0 : IdealMonoid₂ (Lim (Lat L))) 0))) (continuous_ord _) continuous_const) v

namespace KillsAt

theorem self (h : ∀ n, P n ≤ U n) : KillsAt v 0 P U U := fun _ => ⟨0, (ord_zero v).le, h, fun n => sat.mono (h n),
  Null.zero.mono fun n => by rw [← rest_inf, inf_eq_right.2 (h n)]; simp [rest]⟩

theorem mono (h : KillsAt v b P G U) (l : b ≤ b') (p : ∀ n, P' n ≤ P n) (g : ∀ n, G n ≤ G' n) : KillsAt v b' P' G' U := fun f =>
  (h (ne_top_of_le_ne_top f l)).imp fun _ ⟨o, h⟩ => ⟨o.trans l, fun n => (p n).trans (h.le n), fun n => (sat.mono (p n)).trans ((h.sat_le n).trans (sat.mono (g n))),
    h.null.mono fun n => div_le_div_of_nonneg_right (rest_mono _ (h.sat_le n) (g n) (p n)) (by simp)⟩

theorem sup_inf (h : KillsAt v b P G U) (k : KillsAt v b' P' G' U) :
    KillsAt v (max b b') (fun n => P n ⊔ P' n) (fun n => G n ⊔ G' n) U ∧ KillsAt v (max b b') (fun n => P n ⊓ P' n) (fun n => G n ⊓ G' n) U := by
  refine forall_and.1 fun f => ?_
  obtain ⟨⟨J, a, h⟩, K, c, k⟩ := h (ne_top_of_le_ne_top f le_sup_left), k (ne_top_of_le_ne_top f le_sup_right)
  replace h := h.mono (le_sup_left : J ≤ J ⊔ K)
  replace k := k.mono (le_sup_right : K ≤ J ⊔ K)
  have o := (ord_sup J K v).trans_le (max_le_max a c)
  have r n := rest_sup_inf ((J ⊔ K).rep.seq n) (h.sat_le n) (k.sat_le n)
  refine ⟨⟨_, o, fun n => sup_le (h.le n) (k.le n), fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩,
    _, o, fun n => inf_le_left.trans (h.le n), fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩ <;> simp only [Hom.map_sup, Hom.map_inf, ← add_div]
  exacts [sup_le_sup (h.sat_le n) (k.sat_le n), div_le_div_of_nonneg_right (r n).1 (by simp), inf_le_inf (h.sat_le n) (k.sat_le n),
    div_le_div_of_nonneg_right (r n).2 (by simp)]

theorem mul (h : KillsAt v b P G U) (k : KillsAt v b' P' G' U') (a : ∀ n, Sheaf.Apart (((G n).prod (P n)).prod (U n)) (((G' n).prod (P' n)).prod (U' n))) :
    KillsAt v (b + b') (fun n => P n * P' n) (fun n => G n * G' n) fun n => U n * U' n := fun f => by
  obtain ⟨⟨J, x, h⟩, K, y, k⟩ := (ENNReal.add_ne_top.1 f).imp h k
  refine ⟨J + K, (ord_add ..).trans_le (add_le_add x y), .mono ⟨fun n => ?_, fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩ (IdealMonoid₂.rep_add J K).2⟩ <;>
    specialize a n <;> have c := (apart_prod.1 (prod_apart.1 a).1).1 <;> simp only [apart_prod, prod_apart] at a <;> casesm* _ ∧ _
  · exact (Sheaf.Apart.mul_le_mul_left ‹_› (h.le n)).trans (Sheaf.Apart.mul_le_mul_right ‹_› (k.le n))
  · rw [sat_mul ‹_›, sat_mul ‹_›]; exact inf_le_inf (h.sat_le n) (k.sat_le n)
  refine (div_le_div_of_nonneg_right (rest_mul (J.rep.seq n) (K.rep.seq n) (h.sat_le n) (k.sat_le n) c) (rk_nonneg (sat (U n * U' n)))).trans ?_
  rw [rk_mul ‹_›, add_div, mul_div_mul_comm (rk (sat (P n))), mul_comm (rk (sat (U n))), mul_div_mul_comm]
  exact add_le_add
    (mul_le_of_le_one_left (div_nonneg (rest_nonneg _ (h.sat_le n)) (by simp)) (div_le_one_of_le₀ (rk_mono (sat.mono (k.le n))) (by simp)))
    (mul_le_of_le_one_left (div_nonneg (rest_nonneg _ (k.sat_le n)) (by simp)) (div_le_one_of_le₀ (rk_mono (sat.mono (h.le n))) (by simp)))

end KillsAt
end GaussianFoundations.Places.Proof
end
end

-- Places/Orders/GridRule.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {P P' U U' : ℕ → L.Sheaf Unit} {I : L.Sheaf Unit} {S : Set Site} {v : Spot (Lim (Lat L))} {τ : ℝ}

structure Fills (S : Set Site) (P U : ℕ → L.Sheaf Unit) (τ : ℝ) : Prop where
  le (n) : P n ≤ U n
  lies (n) : Lies S (P n)
  null (w : Lim (Lat L)) : Null fun n => τ * (w.seq n).col - fill (P n) (U n) (w.seq n)

def Ambient (S : Set Site) (U : ℕ → L.Sheaf Unit) : Prop := ∀ n, Lies S (U n) ∧ 0 < rk (sat (U n))

theorem Fills.bot (u : Ambient S U) : Fills S (fun _ => ⊥) U 0 := ⟨by simp, by simp, fun _ => Null.zero.mono fun n => by simp [fill_bot _ (u n).2]⟩

theorem Fills.mono (h : Fills S P U τ) {T τ'} (s : S ⊆ T) (l : τ' ≤ τ) : Fills T P U τ' :=
  ⟨h.le, fun n => Lies.mono (h.lies n) s, fun w => (h.null w).mono fun n => sub_le_sub_right (mul_le_mul_of_nonneg_right l (col_nonneg (w.seq n))) _⟩

theorem Ambient.prod {α : Type*} {S : α → Set Site} {U : α → ℕ → L.Sheaf Unit} (h : ∀ a, Ambient (S a) (U a)) (d : Pairwise fun a b => Disjoint (S a) (S b))
    (s : Finset α) : Ambient (⋃ a ∈ s, S a) fun n => ∏ a ∈ s, U a n := fun n =>
  ⟨Lies.prod fun a k => Lies.mono (h a n).1 (Set.subset_iUnion₂ (s := fun a _ => S a) a k),
    rk_finsetProd (I := (U · n)) (s := s) (fun a _ b _ k => Lies.apart (h a n).1 (h b n).1 (d k)) ▸ prod_pos fun a _ => (h a n).2⟩

theorem Fills.mul (h : Fills S P U τ) {T} (u : Ambient S U) (u' : Ambient T U') (d : Disjoint T S) :
    Fills (S ∪ T) (fun n => P n * U' n) (fun n => U n * U' n) τ := by
  have a n := Lies.apart (u' n).1 (u n).1 d
  refine ⟨fun n => (a n).symm.mul_le_mul_left (h.le n), fun n => Lies.mul (Lies.inl (h.lies n)) (Lies.inr (u' n).1), fun w => (h.null w).mono fun n => ?_⟩
  rw [mul_comm (P n), mul_comm (U n), fill, rk_mul (a n), Sheaf.mul_def, Sheaf.mul_def, cut_smul _ (Lies.apart (u' n).1 (h.lies n) d) (a n),
    mul_div_mul_left _ _ (u' n).2.ne', fill]

theorem Fills.sum {α : Type*} [LinearOrder α] [Fintype α] {P Q : α → ℕ → L.Sheaf Unit} {p τ : α → ℝ} {T} (u : Ambient S U) (u' : Ambient T U')
    (d : Disjoint S T) (h : ∀ i, ∀ s : Finset α, (∀ j ∈ s, j ≤ i) → Fills S (P i) U (∑ j ∈ s, p j)) (k : ∀ i, Fills T (Q i) U' (τ i))
    (m : Antitone τ) (z : ∀ i, 0 ≤ τ i) : Fills (S ∪ T) (fun n => univ.sup fun i => P i n * Q i n) (fun n => U n * U' n) (∑ i, τ i * p i) := by
  have h' i := h i ∅ (by simp)
  have l (s : Finset α) n : Lies S (s.sup (P · n)) := (Lies S).finsetSup fun i _ => (h' i).lies n
  have e (s : Finset α) n : (s.sup fun i => P i n * Q i n) ≤ s.sup (P · n) * U' n := Finset.sup_le fun i m =>
    ((Lies.apart (l s n) ((k i).lies n) d).mul_le_mul_left (le_sup (f := (P · n)) m)).trans ((Lies.apart (l s n) (u' n).1 d).mul_le_mul_right ((k i).le n))
  have b (s : Finset α) n : s.sup (P · n) ≤ U n := Finset.sup_le fun i _ => (h' i).le n
  refine ⟨fun n => (e _ n).trans ((Lies.apart (u n).1 (u' n).1 d).mul_le_mul_left (b _ n)),
    fun n => (Lies _).finsetSup fun i _ => Lies.mul (Lies.inl ((h' i).lies n)) (Lies.inr ((k i).lies n)), fun w => ?_⟩
  suffices ∀ (s : Finset α) θ, (∀ i ∈ s, θ ≤ τ i) → Null fun n => (∑ i ∈ s, τ i * p i - θ * ∑ i ∈ s, p i) * (w.seq n).col +
    θ * fill (s.sup (P · n)) (U n) (w.seq n) - fill (s.sup fun i => P i n * Q i n) (U n * U' n) (w.seq n) by simpa using this univ 0 fun i _ => z i
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact fun _ _ => Null.zero.mono fun n => by simp [fill_bot _ (u n).2, fill_bot _ (rk_mul (Lies.apart (u n).1 (u' n).1 d) ▸ mul_pos (u n).2 (u' n).2)]
  | insert i s o ih =>
    intro θ t
    choose y x r using fun n => exists_piece (w.seq n) (u n).2 (u' n).2 (b s n) ((h' i).le n) ((k i).le n) (e s n)
      (Lies.apart ((Lies S).prod (u n).1 ((Lies S).prod (l s n) ((h' i).lies n))) ((Lies T).prod (u' n).1 ((k i).lies n)) d)
    have c : Null fun n => τ i * (y n).col - fill (Q i n) (U' n) (y n) := (k i).null (w.ofLe y fun n =>
      (x n).trans_le ((sub_le_self _ ((fill_bot _ (u n).2).ge.trans (fill_mono _ bot_le _))).trans (fill_le ..)))
    refine (((ih (τ i) fun j h => m (o j h).le).add c).add (((h i (insert i s) (by simpa using fun j h => (o j h).le)).null w).mul
      (sub_nonneg.2 (t i (by simp))))).mono fun n => ?_
    simp only [sum_insert fun h => (o i h).false, sup_insert, sup_comm _ (s.sup _), x]
    linarith [r n, mul_le_mul_of_nonneg_left (fill_mono (w.seq n) (le_sup_right : P i n ≤ s.sup (P · n) ⊔ _) (U n)) (sub_nonneg.2 (t i (by simp)))]

open Classical in
theorem exists_grid {α : Type*} [LinearOrder α] [Fintype α] {m} {S : Fin m → Set Site} {U : Fin m → ℕ → L.Sheaf Unit} {P : Fin m → α → ℕ → L.Sheaf Unit}
    {p : Fin m → α → ℝ} (u : ∀ k, Ambient (S k) (U k)) (d : Pairwise fun a b => Disjoint (S a) (S b)) (z : ∀ k i, 0 ≤ p k i)
    (h : ∀ k i, ∀ s : Finset α, (∀ j ∈ s, j ≤ i) → Fills (S k) (P k i) (U k) (∑ j ∈ s, p k j)) {T : Set (Fin m → α)} (t : IsLowerSet T) :
    ∃ Y, Fills (⋃ k, S k) Y (fun n => ∏ k, U k n) (∑ b with b ∈ T, ∏ k, p k (b k)) ∧ ∀ n, Y n ≤ Finset.sup {b | b ∈ T} fun b => ∏ k, P k (b k) n := by
  induction m with
  | zero =>
    obtain rfl | n := T.eq_empty_or_nonempty
    · exact ⟨fun _ => ⊥, by simpa using Fills.bot (Ambient.prod u d univ), by simp⟩
    obtain rfl := n.eq_univ
    exact ⟨fun _ => ⊤, ⟨by simp [one_def], by simp, fun _ => by simpa [fill, one_def] using Null.zero⟩, by simp [one_def]⟩
  | succ m ih =>
    have d' := d.comp_of_injective (Fin.succ_injective m)
    have e : Disjoint (S 0) (⋃ k : Fin m, S k.succ) := Set.disjoint_iUnion_right.2 fun k => d (Fin.succ_ne_zero k).symm
    choose Y k l using fun i => ih (fun k => u k.succ) d' (fun k => z k.succ) (fun k => h k.succ) (T := {b | Fin.cons i b ∈ T})
      fun _ _ l => t (Fin.cons_le_cons.2 ⟨le_rfl, l⟩)
    have f := Fills.sum (u 0) (by simpa using Ambient.prod (fun k : Fin m => u k.succ) d' univ) e (h 0) k
      (fun i j l => sum_le_sum_of_subset_of_nonneg (fun b => by simpa using t (Fin.cons_le_cons.2 ⟨l, le_refl b⟩)) fun _ _ _ => prod_nonneg fun _ _ => z ..)
      fun _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => z ..
    refine ⟨fun n => univ.sup fun i => P 0 i n * Y i n, ?_, fun n => Finset.sup_le fun i _ => ?_⟩
    · simp only [Fin.prod_univ_succ]
      refine f.mono (Set.union_subset (Set.subset_iUnion S 0) (Set.iUnion_subset fun _ => Set.subset_iUnion S _)) (le_of_eq ?_)
      simp only [sum_filter, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, sum_mul]
      simp [Fin.consEquiv, mul_comm]
    have a (b : Fin m → α) : Sheaf.Apart (P 0 i n) (∏ k, P k.succ (b k) n) :=
      .prod_right fun k _ => Lies.apart ((h _ _ ∅ (by simp)).lies n) ((h _ _ ∅ (by simp)).lies n) (d (Fin.succ_ne_zero k).symm)
    refine (Sheaf.smul_le_smul_right (.symm ((ApartFrom _).finsetSup fun b _ => (a b).symm)) (l i n)).trans ?_
    rw [smul_finsetSup fun b _ => a b]
    exact Finset.sup_le fun b m => le_sup_of_le (b := Fin.cons i b) (by simpa using m) (by simp [Fin.prod_univ_succ])

theorem tail_le_of_fills {a} (u : Ambient S U) (h : Fills S P U τ) (o : ∀ n, Sheaf.Apart (U n) I)
    (k : KillsAt v (.ofReal a) P (fun n => U n * I) U) : tail I v a ≤ 1 - τ := by
  obtain ⟨K, l, k⟩ := k (by simp)
  have e n (z w : Lat L) : cut I ⊤ (z + w) - cut I ⊤ z ≤ rest (U n * I) (P n) z / rk (sat (U n)) + cut (P n) (U n) w / rk (sat (U n)) := by
    obtain ⟨Y, X, latPresentationEq, h, latFactorsAway⟩ := Lat.exists_rep z (I.prod ((P n).prod (U n)))
    subst latPresentationEq
    try simp only [Places.apart_prod] at latFactorsAway
    casesm* _ ∧ _
    have s := rest_eq h (k.sat_le n)
    have t := cut_triangle w (X • (U n * I)) (Y • P n) (Y • U n)
    have r := rest_nonneg w s.1
    have c z : cut (U n * I) (U n) z = rk (sat (U n)) * cut I ⊤ z := by simpa using cut_smul z (o n) (G := ⊤) (by simp)
    have e := h.cut_add (F := U n * I) (G := U n) (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) ‹_› (by ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) ‹_› w
    rw [c, c, eq_div_iff h.pos.ne'] at e
    rw [cut_smul (U := Y) w ‹_› ‹_›, h.sat_eq] at t
    rw [rest] at r; rw [s.2]; have := h.pos; have := (u n).2; field_simp; linarith
  let x := Lim.of (own I)
  have b (w : Lim (Lat L)) := Null.le ((w.tendsto.const_mul (sheafCorank I - 1 + τ)).add (((x - K.rep) ⊓ w).tendsto.const_mul (rk (sat I)))) <|
    (k.null.add (h.null w)).mono fun n => by
      have := e n (K.rep.seq n) (w.seq n)
      rw [show col (((x - K.rep) ⊓ w).seq n) = _ from col_sub_inf (own I) _ _]
      have r := col_add (K.rep.seq n) (w.seq n)
      simp only [cut_top_eq_cork_mul_add, fill, col_eq] at this r ⊢; rw [r] at this; linarith
  rw [tail_eq_cork_add_rk_mul_tails]
  obtain z | p := (rk_nonneg (sat I)).eq_or_lt
  · obtain ⟨N, p, -⟩ := exists_thin v (α := Empty) nofun (s := nofun) nofun nofun (ε := nofun) nofun ∅
    have := b N.rep
    rw [← z] at this ⊢; nlinarith
  by_contra! c
  obtain ⟨t, q, c⟩ := exists_between ((div_lt_iff₀' p).2 (sub_lt_iff_lt_add'.2 c))
  rw [div_lt_iff₀' p] at q
  have z w (h : t * col w ≤ col ((x - K.rep) ⊓ w)) : col w ≤ 0 := by nlinarith [b w]
  have p : 0 < t := not_le.1 fun l => by
    obtain ⟨N, p, -⟩ := exists_thin v (α := Empty) nofun (s := nofun) nofun nofun (ε := nofun) nofun ∅
    exact p.not_ge (z _ ((mul_nonpos_of_nonpos_of_nonneg l p.le).trans (col_nonneg _)))
  refine c.not_ge (tails_le_of_ord x v p ((ord_mono (below_iff.2 ?_) v).trans l))
  obtain ⟨D, e⟩ := IdealMonoid₂.le_iff.1 (le_sup_right : K ≤ level x t ⊔ K)
  have d := IdealMonoid₂.col_rep_add K D
  rw [← e, IdealMonoid₂.col_congr (IdealMonoid₂.rep_sup ..), col_sup] at d
  refine sub_nonpos.1 (le_trans (by linarith) (z D.rep ?_))
  rw [col_sub_inf, ← IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add K D), ← e, IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_sup ..), eq_sub_of_add_eq' d.symm]
  linarith [supermodular x (level x t).rep K.rep, level_max x p ((level x t).rep ⊓ K.rep)]

theorem exists_part (I : L.Sheaf Unit) (v) (b : ℝ≥0∞) {c : ℝ} (l : c ∈ Set.Ioo 0 1) : ∃ z : Lim (Lat L), ∀ S (Y X : ℕ → L.Sheaf Unit), Lies S I →
    (∀ n, lat (Y n) (X n) = z.seq n ∧ IsLat (Y n) (X n) ∧ Lies S (Y n) ∧ Lies S (X n) ∧ Sheaf.Apart (Y n) I ∧ Sheaf.Apart (X n) I) →
      ∃ P, Fills S P Y (c * (law I v).real (Set.Iic b)) ∧ KillsAt v b P (fun n => Y n * I) Y := by
  let x := Lim.of (own I)
  let t := 1 - c * (1 - tails (rand x) v b.toReal)
  refine ⟨(level x t).rep, fun S Y X i h => ?_⟩
  choose e h y y' a a' using h
  obtain rfl | f := eq_or_ne b ∞
  · exact ⟨Y, .mono (τ := 1) ⟨by simp, y, fun _ => by simpa [fill] using Null.zero⟩ le_rfl (by simp [l.2.le]), nofun⟩
  rw [← Set.compl_Ioi, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Ioi, ← ENNReal.ofReal_toReal f, ← tail, tail_eq_cork_add_rk_mul_tails,
    show c * (1 - (sheafCorank I + _)) = rk (sat I) * (1 - t) by simp only [t, x, sheafCorank_unit]; ring]
  obtain z | z := (MeasureTheory.measureReal_le_one : tails (rand x) v b.toReal ≤ 1).eq_or_lt
  · exact ⟨_, (Fills.bot fun n => ⟨y n, (h n).lo.pos⟩).mono le_rfl (by simp [t, tails, z]),
      fun _ => ⟨0, by simp [ord_zero], by simp, by simp, Null.zero.mono fun n => div_nonpos_of_nonpos_of_nonneg (by simp [rest, cut_nonneg]) (by simp)⟩⟩
  change tails (rand x) v b.toReal < 1 at z
  have q : tails (rand x) v b.toReal < t := by simp only [t]; nlinarith [l.2]
  have s n : sat (X n * I) = sat (Y n * I) := ((h n).sat_smul (a n) (a' n)).symm
  refine ⟨fun n => X n * I ⊓ Y n, ⟨by simp, fun n => (Lies S).inf (Lies.mul (y' n) i) (y n), fun w => ?_⟩, fun _ =>
    ⟨_, ord_level_le x v (by simp only [t]; nlinarith [l.1]) q, by simp, fun n => (sat.mono inf_le_left).trans (s n).le, ?_⟩⟩
  · refine ((Null.of_tendsto (((x - (level x t).rep) ⊓ w).tendsto.sub (w.tendsto.const_mul t))
      (sub_nonpos.2 (norm_sub_level x (MeasureTheory.measureReal_nonneg.trans_lt q) w))).mul (rk_nonneg (sat I))).mono fun n => ?_
    have := (h n).cut_add (G := ⊤) (a n) (by simp) (a' n) (by simp) (w.seq n)
    simp only [← Sheaf.mul_def, Sheaf.mul_top, e, cut_top_eq_cork_mul_add] at this
    rw [fill, cut_inf, (h n).sat_eq, ← this, show col (((x - (level x t).rep) ⊓ w).seq n) = _ from col_sub_inf (own I) _ _,
      show ∀ y z : Lat L, (y + z).col = y.col + z.col from col_add]
    simp only [col_eq, sheafCorank_unit]; linarith
  refine ((Null.of_tendsto (Lim.tendsto _) (level x t).below).mul (rk_nonneg (sat I))).mono fun n => ?_
  refine (div_le_div_of_nonneg_right (rest_mono _ (s n).le le_rfl inf_le_left) (rk_nonneg (sat (Y n)))).trans (le_of_eq ?_)
  suffices ∀ z, rest (Y n * I) (X n * I) z / rk (sat (Y n)) = rk (sat I) * (lat (Y n) (X n) - z).col by rw [this, e]; rfl
  intro z
  rw [rest, len_mul_left (a' n) (a n) (h n).sat_eq.ge, mul_comm (Y n), mul_comm (X n), Sheaf.mul_def, Sheaf.mul_def, cut_smul z (a n).symm (a' n).symm,
    Lat.col_sub, (h n).col_inf, (h n).col, len_of_ge (h n).le, (h n).sat_eq]; ring

end GaussianFoundations.Places.Proof
end
end

-- Places/Orders/WordsAndQuantiles.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {F G : L.Sheaf ι} {I A B : ℕ → L.Sheaf Unit} {X Y O P R : L.Sheaf Unit} {m : ℕ}

def wordSum (I : ℕ → L.Sheaf Unit) : ℕ → (ℕ → L.Sheaf Unit) → L.Sheaf Unit
  | 0, A => A 0
  | m + 1, A => wordSum I m A ⊔ wordSum I m (fun k => A (k + 1)) * I m

def wordMin : ∀ m, (ℕ → ℝ≥0∞) → (Fin m → ℝ≥0∞) → ℝ≥0∞
  | 0, J, _ => J 0
  | m + 1, J, e => min (wordMin m J (Fin.init e)) (wordMin m (fun k => J (k + 1)) (Fin.init e) + e (.last m))

theorem wordMin_min (J K : ℕ → ℝ≥0∞) (b e) : wordMin m (fun k => min (J k) (K k + b)) e = min (wordMin m J e) (wordMin m K e + b) := by
  induction m generalizing J K with
  | zero => rfl
  | succ m ih => simp only [wordMin, ih, min_add]; ac_rfl

theorem wordMin_const (b e) : wordMin m (fun _ => b) e = b := by induction m <;> simp [wordMin, *]

theorem wordMin_single (k e) : wordMin m (fun j => if j = k then 0 else ∞) e = wordOrder k e := by
  induction m generalizing k with
  | zero => cases k <;> simp [wordMin, wordOrder_eq_top]
  | succ m ih => cases k <;> simp [wordMin, wordOrder_succ, ih]

theorem measurable_wordMin {α : Type*} [MeasurableSpace α] {J : α → ℕ → ℝ≥0∞} {e : α → Fin m → ℝ≥0∞} (h : ∀ k, Measurable (J · k))
    (k : ∀ i, Measurable (e · i)) : Measurable fun a => wordMin m (J a) (e a) := by
  induction m generalizing J with
  | zero => exact h 0
  | succ m ih => exact (ih h fun _ => k _).min ((ih (fun _ => h _) fun _ => k _).add (k _))

theorem apart_wordSum (h : ∀ i < m, Sheaf.Apart (I i) F) (k : ∀ j, Sheaf.Apart (A j) F) : Sheaf.Apart (wordSum I m A) F := by
  induction m generalizing A with
  | zero => exact k 0
  | succ m ih => rw [Nat.forall_lt_succ_right] at h; exact (ih h.1 k).sup_left ((ih h.1 fun _ => k _).mul_left h.2)

theorem wordSum_sup (s : Separate I m) (a : ∀ i < m, ∀ k, Sheaf.Apart (A k) (I i)) (b : ∀ i < m, ∀ k, Sheaf.Apart (B k) (I i)) :
    wordSum I m (fun k => A k ⊔ B k) = wordSum I m A ⊔ wordSum I m B := by
  induction m generalizing A B with
  | zero => rfl
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at a b
    rw [wordSum, ih s.init a.1 b.1, ih s.init (fun i h _ => a.1 i h _) fun i h _ => b.1 i h _,
      (apart_wordSum s.last fun _ => a.2 _).sup_mul (apart_wordSum s.last fun _ => b.2 _), sup_sup_sup_comm]; rfl

theorem wordSum_mul (h : ∀ i < m, Sheaf.Apart (I i) X) (k : ∀ j, Sheaf.Apart (A j) X) : wordSum I m (fun j => A j * X) = wordSum I m A * X := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at h
    rw [wordSum, ih h.1 k, ih h.1 fun _ => k _, wordSum, (apart_wordSum h.1 k).sup_mul ((apart_wordSum h.1 fun _ => k _).mul_left h.2), mul_right_comm]

theorem wordSum_le (h : ∀ k, A k ≤ O) : A 0 ≤ wordSum I m A ∧ wordSum I m A ≤ O := by
  induction m generalizing A with
  | zero => exact ⟨le_rfl, h 0⟩
  | succ m ih => exact ⟨le_sup_of_le_left (ih h).1, sup_le (ih h).2 ((mul_le_inf ..).trans (inf_le_left.trans (ih fun _ => h _).2))⟩

theorem wordSum_const : wordSum I m (fun _ => O) = O := ge_antisymm_iff.2 (wordSum_le fun _ => le_rfl)
theorem isLat_wordSum (h : ∀ k, IsLat (A k) O) : IsLat (wordSum I m A) O := (wordSum_le fun k => (h k).le).elim (h 0).upper

theorem wordSum_single (k) : wordSum I m (fun j => if j = k then ⊤ else ⊥) = words I m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [wordSum]
  | succ m ih => cases k <;> simp [wordSum, words_succ, ih]

def Tends (x : ℕ → Lat L) (J : IdealMonoid₂ (Lim (Lat L))) : Prop := ∃ z : Lim (Lat L), z.seq = x ∧ ∃ h : Below z z, .mk h = J

theorem mk_eq_mk {Λ : Type} [Lattices Λ] {x y : Λ} (h : Below x y) (k : Below y x) : IdealMonoid₂.mk (h.trans k) = .mk (k.trans h) :=
  Quotient.sound (s := (idealCon Λ).toSetoid) (And.intro h k)

theorem mk_eq_inf {Λ : Type} [Lattices Λ] {x y z : Lim Λ} (h : Below x x) (k : Below y y) (a : ∀ n q, col (z.seq n - q) ≤ col (x.seq n - q))
    (b : ∀ n q, col (z.seq n - q) ≤ col (y.seq n - q)) (c : ∀ n q, col (x.seq n ⊓ q) + col (y.seq n ⊓ q) ≤ col (z.seq n ⊓ q) + col q) :
    ∃ e : Below z z, IdealMonoid₂.mk e = .mk h ⊓ .mk k := by
  have a : Below z x := (le_of_tendsto_of_tendsto' (z - x).tendsto (x - x).tendsto fun n => a n _).trans h
  have b : Below z y := (le_of_tendsto_of_tendsto' (z - y).tendsto (y - y).tendsto fun n => b n _).trans k
  have c (q : Lim Λ) := le_of_tendsto_of_tendsto' ((x ⊓ q).tendsto.add (y ⊓ q).tendsto) ((z ⊓ q).tendsto.add q.tendsto) fun n => c n _
  have u : Below (x ⊓ y) z := below_iff.2 (by have := c (x ⊓ y); simp only [col_comm _ (x ⊓ y)] at this; linarith [(h.inf_left y).col_inf, (k.inf_right x).col_inf])
  exact ⟨(a.inf b).trans u, (mk_eq_mk (a.inf b) u).trans (IdealMonoid₂.mk_inf h k)⟩

theorem Tends.sup {O : ℕ → L.Sheaf Unit} {J K} (a : ∀ n, IsLat (A n) (O n)) (b : ∀ n, IsLat (B n) (O n)) :
    Tends (fun n => lat (A n) (O n)) J → Tends (fun n => lat (B n) (O n)) K → Tends (fun n => lat (A n ⊔ B n) (O n)) (J ⊓ K) := by
  rintro ⟨x, e, h, rfl⟩ ⟨y, e', k, rfl⟩
  have c n := (a n).sup (b n)
  obtain ⟨z, f⟩ : ∃ z : Lim (Lat L), z.seq = fun n => lat (A n ⊔ B n) (O n) := by
    refine ⟨x.ofLe (fun n => lat (A n ⊔ B n) (O n)) fun n => ?_, rfl⟩
    simp only [e, col_eq, (c n).col, (a n).col]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (height_anti le_sup_left ((c n).sat_eq.trans (a n).sat_eq.symm).le) _) (a n).pos.le
  refine ⟨z, f, mk_eq_inf h k (fun n q => ?_) (fun n q => ?_) fun n q => ?_⟩ <;> simp only [e, e', f]
  · exact (a n).col_sub_le (c n) le_sup_left le_rfl q
  · exact (b n).col_sub_le (c n) le_sup_right le_rfl q
  · refine le_trans ?_ (add_le_add_right (col_inf_le_right (lat (A n ⊓ B n) (O n)) q) _)
    simp only [col_eq, (a n).col_inf, (b n).col_inf, (c n).col_inf, ((a n).inf (b n)).col_inf, ← add_div]
    exact div_le_div_of_nonneg_right (cut_supermodular (a n).le (b n).le _) (rk_nonneg _)

theorem Tends.add {x y z : ℕ → Lat L} {J K} (e : ∀ n, x n + y n = z n) : Tends x J → Tends y K → Tends z (J + K) := by
  rintro ⟨x, rfl, h, rfl⟩ ⟨y, rfl, k, rfl⟩; exact ⟨x + y, funext e, h.add k, rfl⟩

theorem Tends.zero (h : ∀ n, IsLat (A n) (A n)) : Tends (fun n => lat (A n) (A n)) 0 :=
  let z : Lim (Lat L) := ⟨fun n => lat (A n) (A n), 0, by simp [(h _).col]⟩
  have b x : Below z x := below_iff.2 (col_nonneg _)
  ⟨z, rfl, b z, Quotient.sound (And.intro (b 0) (.zero z))⟩

theorem random_law (X : L.Sheaf Unit) : Random (Λ := Lim (Lat L)) True (law X) :=
  .of_continuous (μ := fun v : L.Place => ⟨law X v, inferInstance⟩) (ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => continuous_law X g.continuous) <|
    (random (p := True) (Lim.of (tor X))).steps.imp fun _ h => ⟨h.1, fun v u z => ae_add_measure_iff.2
      ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (h.2 v u z) _⟩⟩

theorem col_sup_mul (p : IsLat P O) (r : IsLat R O) (a : Sheaf.Apart P X) (b : Sheaf.Apart R X) :
    (lat (P ⊔ R * X) O).col = (lat (P ⊔ R) O).col + cut X ⊤ (lat P (P ⊔ R)) := by
  have k := p.lower le_sup_left (p.sup r).le
  have l (P : L.Sheaf Unit) : P * X ≤ P := (mul_le_inf ..).trans inf_le_left
  rw [cut_top_lat k, (isLat_mod k X).col, (p.sup r).col, (p.upper le_sup_left (sup_le p.le ((l R).trans r.le))).col, (p.sup r).sat_eq, a.sup_mul b,
    sup_right_comm, sup_eq_right.2 (l P)]; ring

theorem col_mul_sup_mul (p : IsLat P O) (r : IsLat R O) (h : IsLat Y X) (a : Sheaf.Apart (O.prod (P.prod R)) (Y.prod X)) :
    (lat (P * X ⊔ R * Y) (O * X)).col = (lat (P ⊔ R) O).col + (lat P (P ⊔ R) ⊓ lat Y X).col := by
  simp only [apart_prod, prod_apart] at a; casesm* _ ∧ _
  have k := p.lower le_sup_left (p.sup r).le
  rw [lat_inf k h, (k.min h).col, (p.sup r).col, ((p.mul h.hi).sup (r.mul h)).col, Sheaf.Apart.sup_mul (J := Y) ‹_› ‹_›, ← sup_assoc,
    sup_eq_left.2 (p.lo.mul h).le]
  simp (disch := ((repeat' with_reducible (first | assumption | (apply Sheaf.Apart.symm; assumption) | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right)); done)) only [height_mul, rk_mul, (p.sup r).sat_eq]
  have := p.pos; have := h.pos; field_simp; ring

theorem lintegral_wordMin (μ : ℕ → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)] (J : ℕ → ℝ≥0∞) :
    ∫⁻ b, ∫⁻ e, wordMin m (fun k => min (J k) (J (k + 1) + b)) e ∂Measure.pi (fun i : Fin m => μ i) ∂μ m =
      ∫⁻ e, wordMin (m + 1) J e ∂Measure.pi fun i : Fin (m + 1) => μ i := by
  have k := (measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) => μ i) (.last m)).symm
  have w : Measurable (wordMin (m + 1) J) := measurable_wordMin (by fun_prop) (by fun_prop)
  rw [← k.lintegral_comp w, lintegral_prod _ (by exact (w.comp k.measurable).aemeasurable)]
  simp [wordMin, wordMin_min, Fin.snocEquiv]

theorem lintegral_law (X : L.Sheaf Unit) {g : Spot (Lim (Lat L)) → ℝ≥0∞ → ℝ≥0∞} (m : Measurable (g · ∞)) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b)
    (h : .ofReal a = ∫⁻ v, g v ∞) (k : .ofReal b = ∫⁻ v, ∫⁻ e, g v e ∂rand (Lim.of (own X)) v) :
    .ofReal (sheafCorank X * a + rk (sat X) * b) = ∫⁻ v : Spot (Lim (Lat L)), ∫⁻ e, g v e ∂law X v := by
  rw [ENNReal.ofReal_add (mul_nonneg (by simp) p) (mul_nonneg (by simp) q), ENNReal.ofReal_mul' p, ENNReal.ofReal_mul' q, h, k,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left (m.const_mul _)]
  exact lintegral_congr fun v => by rw [law_eq_smul_dirac_add_smul_rand]; simp; rfl

theorem col_wordSum (s : Separate I m) {O : ℕ → L.Sheaf Unit} {A : ℕ → ℕ → L.Sheaf Unit} {J : ℕ → IdealMonoid₂ (Lim (Lat L))} (l : ∀ n k, IsLat (A n k) (O n))
    (a : ∀ i < m, ∀ n k, Sheaf.Apart (A n k) (I i)) (t : ∀ k, Tends (fun n => lat (A n k) (O n)) (J k)) {c : ℝ}
    (h : Tendsto (fun n => (lat (wordSum I m (A n)) (O n)).col) (hyperfilter ℕ) (𝓝 c)) :
    .ofReal c = ∫⁻ v : Spot (Lim (Lat L)), ∫⁻ e, wordMin m (fun k => ord (J k) v) e ∂Measure.pi fun i : Fin m => law (I i) v := by
  induction m generalizing O A J c with
  | zero =>
    obtain ⟨z, e, b, k⟩ := t 0
    simp [wordMin, tendsto_nhds_unique h (e ▸ z.tendsto), ofReal_col b, k]
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at a
    have p n := isLat_wordSum (I := I) (m := m) (l n)
    have r n := isLat_wordSum (I := I) (m := m) fun k => l n (k + 1)
    let P n := wordSum I m (A n)
    let R n := wordSum I m fun k => A n (k + 1)
    obtain ⟨z, e, -⟩ := t 0
    have b n : col (lat (P n ⊔ R n) (O n)) + col (lat (P n) (P n ⊔ R n)) ≤ col (z.seq n) := by
      have u := (p n).sup (r n)
      simp only [e, col_eq, P, R, u.col, ((p n).lower le_sup_left u.le).col, (l n 0).col, u.sat_eq, ← add_div, sub_add_sub_cancel']
      gcongr; simp; exact height_anti (wordSum_le fun k => (l n k).le).1 ((p n).sat_eq.trans (l n 0).sat_eq.symm).le
    let N := z.ofLe _ fun n => (le_add_of_nonneg_right (col_nonneg _)).trans (b n)
    let M := z.ofLe _ fun n => (le_add_of_nonneg_left (col_nonneg _)).trans (b n)
    let g (v : Spot (Lim (Lat L))) b := ∫⁻ e, wordMin m (fun k => min (ord (J k) v) (ord (J (k + 1)) v + b)) e ∂Measure.pi fun i : Fin m => law (I i) v
    have mg : Measurable fun x : Spot (Lim (Lat L)) × ℝ≥0∞ => g x.1 x.2 :=
      let κ : ProbabilityTheory.Kernel (Spot (Lim (Lat L)) × ℝ≥0∞) _ := ⟨_, (measurable_of_weak (ProbabilityMeasure.continuous_pi.comp
        (continuous_pi fun i : Fin m => (random_law (I i)).continuous trivial))).comp measurable_fst⟩
      have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun _ => Subtype.prop _⟩
      Measurable.lintegral_kernel_prod_right (κ := κ) (measurable_wordMin (by (have mathRule0 := @GaussianFoundations.Places.measurable_ord; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Places.measurable_ord; fun_prop)))
    have lim {X} (u : ∀ n, Sheaf.Apart (P n) X) (w : ∀ n, Sheaf.Apart (R n) X) : Tendsto (fun n => (lat (P n ⊔ R n * X) (O n)).col) (hyperfilter ℕ) _ :=
      (N.tendsto.add ((M.tendsto.const_mul (sheafCorank X)).add ((Lim.of (own X) ⊓ M).tendsto.const_mul (rk (sat X))))).congr fun n => by
        rw [col_sup_mul (p n) (r n) (u n) (w n), cut_top_eq_cork_mul_add]; rfl
    have top : .ofReal (col N + col M) = ∫⁻ v, g v ∞ := by
      simpa [g] using ih s.init l a.1 t (c := col N + col M) (by simpa using lim (X := ⊥) (by simp) (by simp))
    have fin := ((Affine.const (col N)).add (.right M)).eq_lintegral (fun _ => add_nonneg (col_nonneg _) (col_nonneg _)) mg
      (fun v _ _ h => lintegral_mono fun e => by simp only [wordMin_min]; gcongr) (fun K => by
        choose Y X e k d using fun n => (K.rep.seq n).exists_off fun j => (O n).prod ((A n j).prod (I j))
        simp only [apart_prod] at d
        simp only [forall_and, apart_comm (F := Y _), apart_comm (F := X _), forall_const] at d
        obtain ⟨⟨oy, ay, iy⟩, ox, ax, ix⟩ := d
        have u n j := (l n j).mul (k n).hi (ax n j) (ox n) (ox n)
        have w n j := (l n j).mul (k n) (ay n j) (oy n) (ox n)
        simpa [g] using ih s.init (J := fun j => (J j + 0) ⊓ (J (j + 1) + K)) (fun n j => (u n j).sup (w n (j + 1)))
          (fun i h n j => ((a.1 i h n _).mul_left (ix n i).symm).sup_left ((a.1 i h n _).mul_left (iy n i).symm))
          (fun j => .sup (u · j) (w · _) ((t j).add (fun n => lat_add (l n j) (k n).hi (ax ..) (ox n) (ax ..) (ox n)) (.zero fun n => (k n).hi))
            ((t _).add (fun n => lat_add (l n _) (k n) (ay ..) (oy n) (ax ..) (ox n)) ⟨_, (funext e).symm, _, K.mk_rep⟩))
          ((N.tendsto.add (M ⊓ K.rep).tendsto).congr fun n => by
            rw [wordSum_sup s.init (fun i h _ => (a.1 i h n _).mul_left (ix n i).symm) fun i h _ => (a.1 i h n _).mul_left (iy n i).symm,
              wordSum_mul (fun i _ => ix n i) (ax n), wordSum_mul (fun i _ => iy n i) fun _ => ay n _,
              col_mul_sup_mul (p n) (r n) (k n) (by simp [apart_prod, prod_apart, apart_wordSum, oy, ay, iy, ox, ax, ix]), e]; rfl)) (Lim.of (own (I m)))
    have e : c = sheafCorank (I m) * (col N + col M) + rk (sat (I m)) * (col N + col (M ⊓ Lim.of (own (I m)))) := by
      rw [tendsto_nhds_unique h (lim (fun n => apart_wordSum s.last (a.2 n)) fun n => apart_wordSum s.last fun _ => a.2 n _), sheafCorank_unit, col_comm]; ring
    rw [e, lintegral_law (I m) (g := g) (Measurable.of_uncurry_right (f := g) mg) (add_nonneg (col_nonneg _) (col_nonneg _))
      (add_nonneg (col_nonneg _) (col_nonneg _)) top fin]
    exact lintegral_congr fun v => lintegral_wordMin (fun i => law (I i) v) fun k => ord (J k) v

theorem law_words (s : Separate I m) (k) (v : L.Place) : law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k) := by
  obtain ⟨Ψ, d, t⟩ := dens_tail (words I m k)
  refine ext_of_real_Ioi (by simp [Measure.map_apply (measurable_wordOrder k)]) fun _ => d.unique ((Random.pi (fun i : Fin m => random_law (I i))
    (continuous_wordOrder k) fun u e h => Finset.inf_induction (p := (· ∈ grid u)) (by simp) (fun _ a _ b => min_rec' (· ∈ grid u) a b)
      fun _ _ => sum_mem fun i _ => h i).density (fun z => ge_of_tendsto' (t z) fun _ => cut_nonneg ..) fun z b => ?_) (fun _ => rfl) v
  choose Y X e l a using fun n => (z.seq n).exists_off I
  simp only [lintegral_map (f := (min · _)) (measurable_id.min measurable_const) (measurable_wordOrder k)]
  have c n j : (if j = k then ⊤ else ⊥) * X n ⊔ Y n = if j = k then X n else Y n := by split <;> simp [(l n).le]
  have u j (F : L.Sheaf Unit) : Sheaf.Apart (if j = k then ⊤ else ⊥ : L.Sheaf Unit) F := by split <;> simp
  rw [col_wordSum s (O := X) (A := fun n j => (if j = k then ⊤ else ⊥) * X n ⊔ Y n) (J := fun j => if j = k then 0 else .mk b)
    (fun n j => by rw [c]; split; exacts [(l n).hi, l n]) (fun i _ n j => ((u ..).mul_left (a n i).2).sup_left (a n i).1)
    (fun j => by simp only [c]; split; exacts [.zero fun n => (l n).hi, ⟨z, (funext e).symm, b, rfl⟩]) ((t z).congr fun n => ?_)]
  · refine lintegral_congr_ae ((col_rep_eq_zero (J := 0)).1 (le_of_eq (by simpa using IdealMonoid₂.col_rep_add (0 : IdealMonoid₂ (Lim (Lat L))) 0)) |>.mono fun v h => lintegral_congr fun e => ?_)
    convert wordMin_min (fun j => if j = k then 0 else ∞) (fun _ => 0) (ord (.mk b) v) e using 2 with j
    · ext j; split <;> simp [h]
    · rw [wordMin_single]
    · simp [wordMin_const]
  · rw [wordSum_sup s (fun i _ j => (u ..).mul_left (a n i).2) fun i _ _ => (a n i).1, wordSum_mul (fun i _ => (a n i).2.symm) (u · _), wordSum_single,
      wordSum_const, ← e, cut_top_lat (l n) (apart_words (fun i _ => (a n i).1.symm) k).symm (apart_words (fun i _ => (a n i).2.symm) k).symm, mul_comm]

theorem sup_inf_laws (a : Sheaf.Apart X F) (b : Sheaf.Apart X G) (l : F ≤ G) :
    (∀ v x, tail (F ⊔ G ⊓ X.pow ι) v x = tail G v x + (tail F v x - tail G v x) * tail X v x) ∧
      hid (F ⊔ G ⊓ X.pow ι) = sheafCorank X * hid F + rk (sat X) * hid G + (rk (sat G) - rk (sat F)) * hid X := by
  obtain ⟨⟨-, -, s, h⟩, -, p, t, k⟩ := pow_laws a, pow_laws b
  have e : G ⊓ (F ⊔ X.pow ι) = F ⊔ G ⊓ X.pow ι := by rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm]
  have e' : G ⊔ (F ⊔ X.pow ι) = G ⊔ X.pow ι := by order
  have q : Pure G (F ⊔ X.pow ι) := pure_iff.2 fun v x => by
    have := lenTo_sup_sub_le (inf_le_right : G ⊓ X.pow ι ≤ _) F v x
    simp only [sup_comm _ F] at this
    rw [e, e']; linarith [pure_iff.1 p v x]
  have r := hiddenDegree_sup_add_inf q
  simp only [Pure, e, e', s, t, h, k] at q r
  exact ⟨fun v x => by linarith [q v x], by simp [sheafCorank] at r ⊢; linarith⟩

theorem tail_sorted (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) : tail (sorted I m k) v a = 1 - binTail (1 - s) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    rw [Nat.forall_lt_succ_right] at hs
    rw [sorted_succ, ← pow_unit (I m), (sup_inf_laws (apart_sorted h.last _).symm (apart_sorted h.last _).symm (sorted_antitone I m k.le_succ)).1,
      ih h.init hs.1, ih h.init hs.1, hs.2, binTail_succ]; ring

theorem hiddenLength_sorted_le (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    rk (sat (sorted I m k)) = binTail r m k ∧ hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    rw [Nat.forall_lt_succ_right] at hr hd
    have ih := ih h.init hr.1 hd.1
    have a := apart_sorted h.last
    have l := sorted_antitone I m k.le_succ
    rw [sorted_succ, ← pow_unit (I m), (sup_inf_laws (a _).symm (a _).symm l).2, Hom.map_sup, Hom.map_inf, Lax.map_pow,
      rk_sup_inf_pow (a _).indep (a _).indep (sat.mono l), (ih _).1, (ih _).1]
    refine ⟨by rw [hr.2, binTail_succ]; ring, ?_⟩
    have x := mul_le_mul_of_nonneg_left (ih (k + 1)).2 (sheafCorank_nonneg (I m))
    have y := mul_le_mul_of_nonneg_left (ih k).2 (rk_nonneg (sat (I m)))
    simp only [sheafCorank_unit, hr.2, hd.2] at x y ⊢
    cases m <;> simp [binTail_succ] at x y ⊢ <;>
      linarith [mul_le_mul_of_nonneg_right (rk_le_one _) (hd.2 ▸ hiddenDegree_nonneg _) |> ((ih k).1 ▸ · : _ → binTail r _ k * d ≤ 1 * d)]

theorem hid_sup_eq_of_sat_eq (l : F ≤ G) (s : sat F = sat G) (h : hid F = hid G) (H : L.Sheaf ι) : hid (F ⊔ H) = hid (G ⊔ H) := by
  have a : sat G ≤ sat ((F ⊔ H) ⊓ G) := by simp [s]
  have e : F ⊔ H ⊔ G = G ⊔ H := by order
  have := integral_congr_ae (locLen_congr inf_le_right a (sup_le_sup_right l H) (by simp [s]) fun z => by rw [cut_inf, ← e, cut_sup])
  simp only [integral_sub, integrable, integral_locLen] at this
  linarith [e ▸ height_sup_add_inf (F ⊔ H) G, hiddenLength_anti inf_le_right a, hiddenLength_anti (le_inf le_sup_left l : F ≤ (F ⊔ H) ⊓ G) (by simp [s])]

theorem hiddenLength_words (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    have a := apart_words h.last k
    have e := (sup_inf_laws (F := ⊥) (by simp) (apart_sorted h.last k).symm bot_le).2
    simp [pow_unit] at e
    rw [words_succ, sorted_succ, hid_sup_eq_of_sat_eq (words_le_sorted ..) (sat_words h.init _) (ih h.init _), sup_comm, sup_comm (sorted ..)]
    refine hid_sup_eq_of_sat_eq ((mul_le_inf ..).trans (inf_le_inf_right _ (words_le_sorted ..))) (by simp [sat_mul a, sat_words h.init]) ?_ _
    rw [e, Sheaf.mul_def, smul_def, hiddenDegree_reindex, product_of_law a fun v => (product_laws a v).1, ih h.init, sat_words h.init, sat_sorted]

end GaussianFoundations.Places.Proof
end
end

-- Integers/BoxFunction/Integral.lean
section
namespace GaussianFoundations.Integers.Box
open Filter Topology MeasureTheory Metric Set Graphs Boxes
variable {Z Z' : Flow} {ℓ ℓ' : ℝ → ℝ → ℝ → ℝ} {ψ φ' φ : Z' → ℝ} (f : Z.Hom Z')

theorem isProfile_comp (p : IsProfile φ) : IsProfile (φ ∘ f) :=
  ⟨fun _ => p.nonneg _, f.measurePreserving.integrable_comp_of_integrable p.integrable,
    .of_support_subset_isCompact (f.isProperMap.isCompact_preimage p.compact) fun _ h => subset_tsupport φ h⟩

theorem integral_comp {α β : Type} [MeasureSpace α] [MeasureSpace β] {f : α → β} (m : MeasurePreserving f) {φ : β → ℝ} (i : Integrable φ) :
    ∫ x, (φ ∘ f) x = ∫ x, φ x := by
  rw [← m.map_eq] at i ⊢; exact (integral_map m.aemeasurable i.1).symm

theorem boxIntegral_comp (F : IsForm ℓ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    boxIntegral ℓ (ψ ∘ f) (φ' ∘ f) (φ ∘ f) = boxIntegral ℓ ψ φ' φ := by
  simpa [boxIntegral, integrand] using integral_comp (f.measurePreserving.prod f.measurePreserving) (F.integrable h p' p)

theorem le_of_boxIntegral (F : IsForm ℓ) (F' : IsForm ℓ')
    (e : ∀ ψ φ' φ : Z → ℝ, IsProfile ψ → IsProfile φ' → IsProfile φ → boxIntegral ℓ' ψ φ' φ = boxIntegral ℓ ψ φ' φ)
    {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) : ℓ m a b ≤ ℓ' m a b := by
  by_contra! l
  have c {ℓ} (F : IsForm ℓ) : Continuous fun σ => ℓ m (Z.exp σ⁻¹ * a) b := F.comp (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop))
  obtain ⟨r, pos, lt⟩ := Metric.isOpen_iff.1 (isOpen_lt (c F') (c F)) 1 (by simpa)
  let φ (r x : ℝ) := (ball (1 : Z) r).indicator fun _ => x
  have p r {x} (h : 0 ≤ x) : IsProfile (φ r x) := .const measurableSet_ball isBounded_ball h
  let I ℓ := integrand ℓ (φ r m) (φ (r / 2) a) (φ (r / 2) b)
  let U := sides Z ⁻¹' ball 1 (r / 2) ×ˢ ball 1 (r / 2)
  have inside : ∀ x ∈ U, I ℓ' x < I ℓ x := fun (σ, θ) ⟨(i : θ ∈ _), (j : σ * θ ∈ _)⟩ => by
    have k : σ ∈ ball 1 r := by rw [mem_ball, ← dist_mul_right _ _ θ, one_mul]; linarith [dist_triangle_right (σ * θ) θ 1, mem_ball.1 i, mem_ball.1 j]
    simpa [I, integrand, φ, i, j, k, Z.exp_pos] using lt k
  have le : I ℓ' ≤ I ℓ := fun (σ, θ) => by
    by_cases i : θ ∈ ball 1 (r / 2) ∧ σ * θ ∈ ball 1 (r / 2)
    · exact (inside _ i).le
    have n := mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le ((p (r / 2) ha).nonneg θ)
    refine mul_le_mul_of_nonneg_left (le_trans ((F'.le ((p _ hm).nonneg _) n ((p _ hb).nonneg _)).trans ?_)
      (F.nonneg ((p _ hm).nonneg _) n ((p _ hb).nonneg _))) (Z.exp_pos σ).le
    obtain i | i := not_and_or.1 i <;> simp [φ, indicator_of_notMem i]
  have ae := (integral_eq_iff_of_ae_le (F'.integrable (p _ hm) (p _ ha) (p _ hb)) (F.integrable (p _ hm) (p _ ha) (p _ hb)) (.of_forall le)).1
    (e _ _ _ (p _ hm) (p _ ha) (p _ hb))
  obtain ⟨x, eq, i⟩ := (Measure.dense_of_ae ae).exists_mem_open (U := U) ((isOpen_ball.prod isOpen_ball).preimage (sides Z).continuous)
    ⟨1, by simpa [U, sides]⟩
  exact (inside x i).ne eq

end GaussianFoundations.Integers.Box
end

