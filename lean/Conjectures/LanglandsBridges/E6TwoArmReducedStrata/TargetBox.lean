import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

def freeIndices (a b s : ℕ) : Fin 3 → Finset ℕ :=
  ![Finset.Ico (cut a b s) (2*a), Finset.Ico s (2*b), Finset.range s]

def Free (a b s : ℕ) := Sigma fun j : Fin 3 => ↥(freeIndices a b s j)

instance (a b s : ℕ) : Fintype (Free a b s) := by
  unfold Free
  infer_instance

variable {k : Type} [Field k]

def extend (a b s : ℕ) (y : Free a b s → k) : Par k :=
  fun p => if h : p.2 ∈ freeIndices a b s p.1 then y ⟨p.1, ⟨p.2, h⟩⟩ else 0

def restrict (a b s : ℕ) (y : Par k) : Free a b s → k :=
  fun p => y (p.1, p.2.val)

def box (a b s : ℕ) : Set (Free a b s → k) :=
  {y | extend a b s y ∈ target a b s}

variable {a b s : ℕ}

theorem card_free (ha : b ≤ a) (hl : lo b ≤ s) (hu : s ≤ 2*b) :
    Nat.card (Free a b s) = 2*a+2*b-cut a b s := by
  have hc : cut a b s ≤ 2*a := by
    unfold lo at hl
    unfold cut
    split_ifs at hl ⊢ <;> omega
  unfold Free
  rw [Nat.card_sigma, Fin.sum_univ_three]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  change (Finset.Ico (cut a b s) (2*a)).card + (Finset.Ico s (2*b)).card +
    (Finset.range s).card = _
  rw [Nat.card_Ico, Nat.card_Ico, Finset.card_range]
  omega

private lemma extend_support (y : Free a b s → k) {j : Fin 3} {i : ℕ}
    (h : extend a b s y (j,i) ≠ 0) : i ∈ freeIndices a b s j := by
  by_contra hi
  exact h (dite_eq_right hi)

theorem box_large (y : Free a b s → k) (hy : ∀ i, y i ≠ 0) :
    y ∈ box a b s := by
  refine ⟨fun i h => Finset.mem_Ico.mp (extend_support y h),
    fun i h => Finset.mem_Ico.mp (extend_support y h), ?_,
    fun i h => Finset.mem_range.mp (extend_support y h)⟩
  intro hs
  have h : s ∈ freeIndices a b s 1 := Finset.mem_Ico.mpr ⟨le_rfl, hs⟩
  simp only [extend, h, ↓reduceDIte]
  exact hy _

theorem regular_extend (a b s : ℕ) (S : Set (Free a b s → k)) :
    regular S (extend a b s) := by
  intro p
  by_cases h : p.2 ∈ freeIndices a b s p.1
  · refine ⟨MvPolynomial.X ⟨p.1, ⟨p.2, h⟩⟩, 1, fun x _ => ?_⟩
    simp [extend, h]
    exact (MvPolynomial.eval_X (f := x) _).symm
  · refine ⟨0, 1, fun x _ => ?_⟩
    simp [extend, h]

theorem regular_restrict (a b s : ℕ) (S : Set (Par k)) :
    regular S (restrict a b s) := by
  intro p
  refine ⟨MvPolynomial.X (p.1, p.2.val), 1, fun x _ => ?_⟩
  simp [restrict]

private lemma target_support {y : Par k} (hy : y ∈ target a b s)
    (j : Fin 3) (i : ℕ) (h : y (j,i) ≠ 0) : i ∈ freeIndices a b s j := by
  fin_cases j
  · exact Finset.mem_Ico.mpr (hy.1 i h)
  · exact Finset.mem_Ico.mpr (hy.2.1 i h)
  · exact Finset.mem_range.mpr (hy.2.2.2 i h)

theorem extend_restrict {y : Par k} (hy : y ∈ target a b s) :
    extend a b s (restrict a b s y) = y := by
  funext p
  unfold extend restrict
  split_ifs with hp
  · rfl
  · exact (not_ne_iff.mp (fun h => hp (target_support hy p.1 p.2 h))).symm

theorem restrict_extend (y : Free a b s → k) :
    restrict a b s (extend a b s y) = y := by
  funext p
  exact dite_eq_left p.2.property

end ETS
