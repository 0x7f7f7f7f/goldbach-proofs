import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

theorem mem_xs (p : D) : p ∈ xs ↔ ∃ i, p = xR i := by
  rw [show xs = List.ofFn xR from rfl, List.mem_ofFn]
  exact exists_congr fun _ ↦ eq_comm

theorem mem_ws (p : D) : p ∈ ws ↔ ∃ i, p = wR i := by
  rw [show ws = List.ofFn wR from rfl, List.mem_ofFn]
  exact exists_congr fun _ ↦ eq_comm

theorem mem_zs (p : D) : p ∈ zs ↔ ∃ i, p = zR i := by
  rw [show zs = List.ofFn zR from rfl, List.mem_ofFn]
  exact exists_congr fun _ ↦ eq_comm

theorem mem_roots (p : D) :
    p ∈ roots ↔ (∃ i, p = xR i) ∨ (∃ i, p = wR i) ∨ (∃ i, p = zR i) ∨ p ∈ core := by
  simp only [roots, List.mem_append, mem_xs, mem_ws, mem_zs, or_assoc]

theorem xR_injective : Function.Injective xR := by
  have h : ∀ i j : Fin 8, xR i = xR j → i = j := by decide +kernel
  exact fun _ _ ↦ h _ _

theorem wR_injective : Function.Injective wR := by
  have h : ∀ i j : Fin 8, wR i = wR j → i = j := by decide +kernel
  exact fun _ _ ↦ h _ _

theorem zR_injective : Function.Injective zR := by
  have h : ∀ i j : Fin 8, zR i = zR j → i = j := by decide +kernel
  exact fun _ _ ↦ h _ _

theorem short_xR (a b : ℕ) (i : Fin 8) : short a b (xR i) = a := by
  have h : ∀ j : Fin 8, xR j 3 = 1 ∧ xR j 5 = 0 := by decide +kernel
  simp [short, (h i).1, (h i).2]

theorem short_zR (a b : ℕ) (i : Fin 8) : short a b (zR i) = b := by
  have h : ∀ j : Fin 8, zR j 3 = 0 ∧ zR j 5 = 1 := by decide +kernel
  simp [short, (h i).1, (h i).2]

theorem short_wR (a b : ℕ) (i : Fin 8) : short a b (wR i) = a+b := by
  have h : ∀ j : Fin 8, wR j 3 = 1 ∧ wR j 5 = 1 := by decide +kernel
  simp [short, (h i).1, (h i).2]

theorem xR_ne_wR (i j : Fin 8) : xR i ≠ wR j := by
  intro h
  have := congrArg (short 0 1) h
  simp [short_xR, short_wR] at this

theorem xR_ne_zR (i j : Fin 8) : xR i ≠ zR j := by
  intro h
  have := congrArg (short 0 1) h
  simp [short_xR, short_zR] at this

theorem wR_ne_zR (i j : Fin 8) : wR i ≠ zR j := by
  intro h
  have := congrArg (short 1 0) h
  simp [short_wR, short_zR] at this

theorem short_core (a b : ℕ) {p : D} (hp : p ∈ core) : short a b p = 0 := by
  have h : ∀ q ∈ core, q 3 = 0 ∧ q 5 = 0 := by decide +kernel
  simp [short, (h p hp).1, (h p hp).2]

theorem short_le_full (a b : ℕ) (τ : Fin 6 → ℕ) (p : D) :
    short a b p ≤ full a b τ p :=
  Nat.le_add_right _ _

variable {k : Type} [Field k] {a b : ℕ} {f : Coord k}

theorem coeff_jet (len : D → ℕ) (f : Coord k) (p : D) (j : ℕ) :
    (jet len f p).coeff j = if j < len p then f (p,j) else 0 :=
  coeff_pack _ _ _

theorem supp.coeff {len : D → ℕ} (hf : supp len f) (p : D) (j : ℕ) :
    (jet len f p).coeff j = f (p,j) := by
  rw [coeff_jet]
  split
  · rfl
  · rename_i hj
    exact (not_ne_iff.mp (fun h ↦ hj (hf p j h).2.2)).symm

theorem supp.div {len : D → ℕ} (hf : supp len f) (p : D) : X ∣ jet len f p := by
  rw [X_dvd_iff, hf.coeff]
  exact not_ne_iff.mp fun h ↦ Nat.lt_irrefl 0 (hf p 0 h).2.1

theorem supp.valid (hf : supp (short a b) f) :
    valid a (coX (short a b) f) ∧ valid (a+b) (coW (short a b) f) ∧
      valid b (coZ (short a b) f) := by
  have h (v : Fin 8 → D) (n : ℕ) (hv : ∀ i, short a b (v i) = n) :
      ETS.valid n (fun i ↦ jet (short a b) f (v i)) := by
    constructor
    · intro i
      rw [← hv i]
      exact small_pack _ _
    · intro i
      rw [pow_one]
      exact hf.div _
  exact ⟨h xR a (short_xR a b), h wR (a+b) (short_wR a b), h zR b (short_zR a b)⟩

end ETS
