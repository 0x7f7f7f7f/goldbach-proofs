import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Indices
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Regular

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k I : Type} [Field k] {a b : ℕ} {x w r : Vec k} {f : Coord k}

def encode (x w r : Vec k) (ij : J) : k :=
  if h : ∃ i, ij.1 = xR i then (x h.choose).coeff ij.2
  else if h : ∃ i, ij.1 = wR i then (w h.choose).coeff ij.2
  else if h : ∃ i, ij.1 = zR i then (r h.choose).coeff ij.2
  else 0

theorem encode_regular {S : Set (I → k)} {A B C : (I → k) → Vec k}
    (hA : vreg S A) (hB : vreg S B) (hC : vreg S C) :
    regular S (fun i => encode (A i) (B i) (C i)) := by
  intro ij
  by_cases hx : ∃ i, ij.1 = xR i
  · simp only [encode, hx, ↓reduceDIte]
    exact hA hx.choose ij.2
  by_cases hw : ∃ i, ij.1 = wR i
  · simp only [encode, hx, hw, ↓reduceDIte]
    exact hB hw.choose ij.2
  by_cases hr : ∃ i, ij.1 = zR i
  · simp only [encode, hx, hw, hr, ↓reduceDIte]
    exact hC hr.choose ij.2
  · simp only [encode, hx, hw, hr, ↓reduceDIte]
    exact reg.const S 0

private theorem encode_bounds (hx : valid a x) (i : Fin 8) (j : ℕ)
    (hj : (x i).coeff j ≠ 0) : 0 < j ∧ j < a := by
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (fun he =>
      hj (X_pow_dvd_iff.mp (hx.2 i) j (by omega)))
  · exact lt_of_not_ge fun h => hj (hx.1 i j h)

theorem encode_xR (x w r : Vec k) (i : Fin 8) (j : ℕ) :
    encode x w r (xR i, j) = (x i).coeff j := by
  have h : ∃ n, xR i = xR n := ⟨i, rfl⟩
  simp only [encode, h, ↓reduceDIte, ← xR_injective h.choose_spec]

theorem encode_wR (x w r : Vec k) (i : Fin 8) (j : ℕ) :
    encode x w r (wR i, j) = (w i).coeff j := by
  have hx : ¬∃ n, wR i = xR n := fun ⟨n, he⟩ => xR_ne_wR n i he.symm
  have h : ∃ n, wR i = wR n := ⟨i, rfl⟩
  simp only [encode, hx, h, ↓reduceDIte, ← wR_injective h.choose_spec]

theorem encode_zR (x w r : Vec k) (i : Fin 8) (j : ℕ) :
    encode x w r (zR i, j) = (r i).coeff j := by
  have hx : ¬∃ n, zR i = xR n := fun ⟨n, he⟩ => xR_ne_zR n i he.symm
  have hw : ¬∃ n, zR i = wR n := fun ⟨n, he⟩ => wR_ne_zR n i he.symm
  have h : ∃ n, zR i = zR n := ⟨i, rfl⟩
  simp only [encode, hx, hw, h, ↓reduceDIte, ← zR_injective h.choose_spec]

theorem encode_supp (hx : valid a x) (hw : valid (a+b) w) (hr : valid b r) :
    supp (short a b) (encode x w r) := by
  intro p j hj
  by_cases hp : ∃ i, p = xR i
  · obtain ⟨i, rfl⟩ := hp
    rw [encode_xR] at hj
    rw [short_xR]
    exact ⟨(mem_roots _).mpr (.inl ⟨i, rfl⟩), encode_bounds hx i j hj⟩
  by_cases hq : ∃ i, p = wR i
  · obtain ⟨i, rfl⟩ := hq
    rw [encode_wR] at hj
    rw [short_wR]
    exact ⟨(mem_roots _).mpr (.inr (.inl ⟨i, rfl⟩)), encode_bounds hw i j hj⟩
  by_cases hu : ∃ i, p = zR i
  · obtain ⟨i, rfl⟩ := hu
    rw [encode_zR] at hj
    rw [short_zR]
    exact ⟨(mem_roots _).mpr (.inr (.inr (.inl ⟨i, rfl⟩))), encode_bounds hr i j hj⟩
  · exact (hj (by simp only [encode, hp, hq, hu, ↓reduceDIte])).elim

theorem encode_read (hx : valid a x) (hw : valid (a+b) w) (hr : valid b r) :
    coX (short a b) (encode x w r) = x ∧ coW (short a b) (encode x w r) = w ∧
    coZ (short a b) (encode x w r) = r := by
  have hs := encode_supp hx hw hr
  refine ⟨?_, ?_, ?_⟩
  · funext i
    ext j
    rw [coX, hs.coeff, encode_xR]
  · funext i
    ext j
    rw [coW, hs.coeff, encode_wR]
  · funext i
    ext j
    rw [coZ, hs.coeff, encode_zR]

theorem encode_inv (hf : supp (short a b) f) :
    encode (coX (short a b) f) (coW (short a b) f) (coZ (short a b) f) = f := by
  funext ij
  rcases ij with ⟨p, j⟩
  by_cases hp : ∃ i, p = xR i
  · obtain ⟨i, rfl⟩ := hp
    rw [encode_xR, coX, hf.coeff]
  by_cases hq : ∃ i, p = wR i
  · obtain ⟨i, rfl⟩ := hq
    rw [encode_wR, coW, hf.coeff]
  by_cases hu : ∃ i, p = zR i
  · obtain ⟨i, rfl⟩ := hu
    rw [encode_zR, coZ, hf.coeff]
  · simp only [encode, hp, hq, hu, ↓reduceDIte]
    by_contra he
    obtain ⟨hp', _, hj⟩ := hf p j (Ne.symm he)
    have hc := (((mem_roots p).mp hp').resolve_left hp).resolve_left hq
    rw [short_core a b (hc.resolve_left hu)] at hj
    exact (Nat.not_lt_zero _ hj).elim

end ETS
