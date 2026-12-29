import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Coordinates
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Valuations

noncomputable section
namespace RankOne
open QME

def block : Fin 4 → Fin 8 → D :=
  ![![![-2,-1,-2,-1,-2,-1],![-1,-1,-1,-1,-1,-1],![-1,0,-1,-1,-1,-1],![0,0,-1,-1,0,0],![0,0,0,0,-1,-1],![1,0,0,0,0,0],![1,1,0,0,0,0],![2,1,1,0,1,0]],
   ![![-2,-1,-1,-1,-1,0],![-1,-1,0,0,-1,0],![-1,0,0,0,-1,0],![0,0,0,0,0,1],![0,0,1,0,0,0],![1,0,1,0,1,1],![1,1,1,0,1,1],![2,1,2,1,1,1]],
   ![![-2,-1,-1,0,-1,-1],![-1,-1,-1,0,0,0],![-1,0,-1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![1,0,1,1,1,0],![1,1,1,1,1,0],![2,1,1,1,2,1]],
   ![![-2,-1,-1,0,-1,0],![-1,-1,0,0,0,0],![-1,0,0,0,0,0],![0,0,0,0,1,1],![0,0,1,1,0,0],![1,0,1,1,1,1],![1,1,1,1,1,1],![2,1,2,1,2,1]]]

def turn : Fin 4 → Fin 16 → D :=
  ![![a 0,a 9,flip (a 9),a 10,a 3,a 4,flip (a 4),a 13,θ,-θ,rb,rc,rd,-rb,-rc,-rd],
   ![a 0,a 9,a 10,flip (a 9),a 4,a 3,flip (a 4),a 13,θ,-θ,rc,rb,rd,-rc,-rb,-rd],
   ![a 0,flip (a 9),a 10,a 9,flip (a 4),a 3,a 4,a 13,θ,-θ,rd,rb,rc,-rd,-rb,-rc],
   ![a 0,a 9,flip (a 9),a 10,a 3,a 4,flip (a 4),a 13,θ,-θ,rb,rc,rd,-rb,-rc,-rd]]

lemma block_root (i : Fin 4) (j : Fin 8) : root (block i j) := by
  revert i j
  decide +kernel

lemma turn_root (i : Fin 4) (j : Fin 16) : root (turn i j) := by
  revert i j
  decide +kernel

variable {K : Type} [Field K]

def raw (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) : M K :=
  u0 • E (block i 0) + u1 • E (block i 1) + u2 • E (block i 2) +
  u3 • E (block i 3) + u4 • E (block i 4) + u5 • E (block i 5) +
  u6 • E (block i 6) + u7 • E (block i 7)

def vec (i : Fin 4) (r : K) (q : Quad K) : M K :=
  raw i q.y.1 q.y.2 q.s.1 (q.s.2+q.v.1) q.s.2 (r*q.s.1+q.v.2) q.x.1 q.x.2

lemma turn_shift {s t u : D} (hs : root s) (ht : root t) (h : s + t = u) (hu : root u)
    (z : K) : T s z (E t) = E t + z • E u := by
  have hn : t ≠ -s := by
    intro h'
    rw [h',add_neg_cancel] at h
    exact not_root_zero (h.symm ▸ hu)
  rw [T_apply,cf_E _ _ ((root_neg_iff _).mpr hs),ite_eq_right (Ne.symm hn),
    mul_zero,zero_smul,add_zero,br_EE _ _ hs ht,ite_eq_right hn,h]

lemma turn_stay {s t : D} (hs : root s) (ht : root t) (h : 0 ≤ b s t)
    (z : K) : T s z (E t) = E t := by
  have hn : t ≠ -s := by
    intro h'
    rw [h',b_neg_right,show b s s = 2 from hs] at h
    omega
  have hnr : ¬root (s+t) := fun hx => by
    have := (root_add_iff hs ht).mp hx
    omega
  rw [T_apply,cf_E _ _ ((root_neg_iff _).mpr hs),ite_eq_right (Ne.symm hn),
    mul_zero,zero_smul,add_zero,br_EE _ _ hs ht,ite_eq_right hn,E_nonroot _ hnr,smul_zero,add_zero]

lemma raw0 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 0) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u1*z) u3 u4 u5 (u6 + u5*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 0) (block i 0) ∧
      turn i 0 + block i 1 = block i 2 ∧
      0 ≤ b (turn i 0) (block i 2) ∧
      0 ≤ b (turn i 0) (block i 3) ∧
      0 ≤ b (turn i 0) (block i 4) ∧
      turn i 0 + block i 5 = block i 6 ∧
      0 ≤ b (turn i 0) (block i 6) ∧
      0 ≤ b (turn i 0) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 0) (block_root i 0) h0 z,
    turn_shift (turn_root i 0) (block_root i 1) h1 (block_root i 2) z,
    turn_stay (turn_root i 0) (block_root i 2) h2 z,
    turn_stay (turn_root i 0) (block_root i 3) h3 z,
    turn_stay (turn_root i 0) (block_root i 4) h4 z,
    turn_shift (turn_root i 0) (block_root i 5) h5 (block_root i 6) z,
    turn_stay (turn_root i 0) (block_root i 6) h6 z,
    turn_stay (turn_root i 0) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw1 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 1) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u0*z) u5 u6 (u7 + u3*z) := by
  have h : ∀ i : Fin 4,
      turn i 1 + block i 0 = block i 4 ∧
      0 ≤ b (turn i 1) (block i 1) ∧
      0 ≤ b (turn i 1) (block i 2) ∧
      turn i 1 + block i 3 = block i 7 ∧
      0 ≤ b (turn i 1) (block i 4) ∧
      0 ≤ b (turn i 1) (block i 5) ∧
      0 ≤ b (turn i 1) (block i 6) ∧
      0 ≤ b (turn i 1) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 1) (block_root i 0) h0 (block_root i 4) z,
    turn_stay (turn_root i 1) (block_root i 1) h1 z,
    turn_stay (turn_root i 1) (block_root i 2) h2 z,
    turn_shift (turn_root i 1) (block_root i 3) h3 (block_root i 7) z,
    turn_stay (turn_root i 1) (block_root i 4) h4 z,
    turn_stay (turn_root i 1) (block_root i 5) h5 z,
    turn_stay (turn_root i 1) (block_root i 6) h6 z,
    turn_stay (turn_root i 1) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw2 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 2) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u0*z) u4 u5 u6 (u7 + u4*z) := by
  have h : ∀ i : Fin 4,
      turn i 2 + block i 0 = block i 3 ∧
      0 ≤ b (turn i 2) (block i 1) ∧
      0 ≤ b (turn i 2) (block i 2) ∧
      0 ≤ b (turn i 2) (block i 3) ∧
      turn i 2 + block i 4 = block i 7 ∧
      0 ≤ b (turn i 2) (block i 5) ∧
      0 ≤ b (turn i 2) (block i 6) ∧
      0 ≤ b (turn i 2) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 2) (block_root i 0) h0 (block_root i 3) z,
    turn_stay (turn_root i 2) (block_root i 1) h1 z,
    turn_stay (turn_root i 2) (block_root i 2) h2 z,
    turn_stay (turn_root i 2) (block_root i 3) h3 z,
    turn_shift (turn_root i 2) (block_root i 4) h4 (block_root i 7) z,
    turn_stay (turn_root i 2) (block_root i 5) h5 z,
    turn_stay (turn_root i 2) (block_root i 6) h6 z,
    turn_stay (turn_root i 2) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw3 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 3) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 (u5 + u1*z) (u6 + u2*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 3) (block i 0) ∧
      turn i 3 + block i 1 = block i 5 ∧
      turn i 3 + block i 2 = block i 6 ∧
      0 ≤ b (turn i 3) (block i 3) ∧
      0 ≤ b (turn i 3) (block i 4) ∧
      0 ≤ b (turn i 3) (block i 5) ∧
      0 ≤ b (turn i 3) (block i 6) ∧
      0 ≤ b (turn i 3) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 3) (block_root i 0) h0 z,
    turn_shift (turn_root i 3) (block_root i 1) h1 (block_root i 5) z,
    turn_shift (turn_root i 3) (block_root i 2) h2 (block_root i 6) z,
    turn_stay (turn_root i 3) (block_root i 3) h3 z,
    turn_stay (turn_root i 3) (block_root i 4) h4 z,
    turn_stay (turn_root i 3) (block_root i 5) h5 z,
    turn_stay (turn_root i 3) (block_root i 6) h6 z,
    turn_stay (turn_root i 3) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw4 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 4) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u0*z) u3 u4 u5 u6 (u7 + u5*z) := by
  have h : ∀ i : Fin 4,
      turn i 4 + block i 0 = block i 2 ∧
      0 ≤ b (turn i 4) (block i 1) ∧
      0 ≤ b (turn i 4) (block i 2) ∧
      0 ≤ b (turn i 4) (block i 3) ∧
      0 ≤ b (turn i 4) (block i 4) ∧
      turn i 4 + block i 5 = block i 7 ∧
      0 ≤ b (turn i 4) (block i 6) ∧
      0 ≤ b (turn i 4) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 4) (block_root i 0) h0 (block_root i 2) z,
    turn_stay (turn_root i 4) (block_root i 1) h1 z,
    turn_stay (turn_root i 4) (block_root i 2) h2 z,
    turn_stay (turn_root i 4) (block_root i 3) h3 z,
    turn_stay (turn_root i 4) (block_root i 4) h4 z,
    turn_shift (turn_root i 4) (block_root i 5) h5 (block_root i 7) z,
    turn_stay (turn_root i 4) (block_root i 6) h6 z,
    turn_stay (turn_root i 4) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw5 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 5) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u1*z) u5 (u6 + u3*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 5) (block i 0) ∧
      turn i 5 + block i 1 = block i 4 ∧
      0 ≤ b (turn i 5) (block i 2) ∧
      turn i 5 + block i 3 = block i 6 ∧
      0 ≤ b (turn i 5) (block i 4) ∧
      0 ≤ b (turn i 5) (block i 5) ∧
      0 ≤ b (turn i 5) (block i 6) ∧
      0 ≤ b (turn i 5) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 5) (block_root i 0) h0 z,
    turn_shift (turn_root i 5) (block_root i 1) h1 (block_root i 4) z,
    turn_stay (turn_root i 5) (block_root i 2) h2 z,
    turn_shift (turn_root i 5) (block_root i 3) h3 (block_root i 6) z,
    turn_stay (turn_root i 5) (block_root i 4) h4 z,
    turn_stay (turn_root i 5) (block_root i 5) h5 z,
    turn_stay (turn_root i 5) (block_root i 6) h6 z,
    turn_stay (turn_root i 5) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw6 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 6) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u1*z) u4 u5 (u6 + u4*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 6) (block i 0) ∧
      turn i 6 + block i 1 = block i 3 ∧
      0 ≤ b (turn i 6) (block i 2) ∧
      0 ≤ b (turn i 6) (block i 3) ∧
      turn i 6 + block i 4 = block i 6 ∧
      0 ≤ b (turn i 6) (block i 5) ∧
      0 ≤ b (turn i 6) (block i 6) ∧
      0 ≤ b (turn i 6) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 6) (block_root i 0) h0 z,
    turn_shift (turn_root i 6) (block_root i 1) h1 (block_root i 3) z,
    turn_stay (turn_root i 6) (block_root i 2) h2 z,
    turn_stay (turn_root i 6) (block_root i 3) h3 z,
    turn_shift (turn_root i 6) (block_root i 4) h4 (block_root i 6) z,
    turn_stay (turn_root i 6) (block_root i 5) h5 z,
    turn_stay (turn_root i 6) (block_root i 6) h6 z,
    turn_stay (turn_root i 6) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw7 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 7) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 (u5 + u0*z) u6 (u7 + u2*z) := by
  have h : ∀ i : Fin 4,
      turn i 7 + block i 0 = block i 5 ∧
      0 ≤ b (turn i 7) (block i 1) ∧
      turn i 7 + block i 2 = block i 7 ∧
      0 ≤ b (turn i 7) (block i 3) ∧
      0 ≤ b (turn i 7) (block i 4) ∧
      0 ≤ b (turn i 7) (block i 5) ∧
      0 ≤ b (turn i 7) (block i 6) ∧
      0 ≤ b (turn i 7) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 7) (block_root i 0) h0 (block_root i 5) z,
    turn_stay (turn_root i 7) (block_root i 1) h1 z,
    turn_shift (turn_root i 7) (block_root i 2) h2 (block_root i 7) z,
    turn_stay (turn_root i 7) (block_root i 3) h3 z,
    turn_stay (turn_root i 7) (block_root i 4) h4 z,
    turn_stay (turn_root i 7) (block_root i 5) h5 z,
    turn_stay (turn_root i 7) (block_root i 6) h6 z,
    turn_stay (turn_root i 7) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw8 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 8) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 u5 (u6 + u0*z) (u7 + u1*z) := by
  have h : ∀ i : Fin 4,
      turn i 8 + block i 0 = block i 6 ∧
      turn i 8 + block i 1 = block i 7 ∧
      0 ≤ b (turn i 8) (block i 2) ∧
      0 ≤ b (turn i 8) (block i 3) ∧
      0 ≤ b (turn i 8) (block i 4) ∧
      0 ≤ b (turn i 8) (block i 5) ∧
      0 ≤ b (turn i 8) (block i 6) ∧
      0 ≤ b (turn i 8) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 8) (block_root i 0) h0 (block_root i 6) z,
    turn_shift (turn_root i 8) (block_root i 1) h1 (block_root i 7) z,
    turn_stay (turn_root i 8) (block_root i 2) h2 z,
    turn_stay (turn_root i 8) (block_root i 3) h3 z,
    turn_stay (turn_root i 8) (block_root i 4) h4 z,
    turn_stay (turn_root i 8) (block_root i 5) h5 z,
    turn_stay (turn_root i 8) (block_root i 6) h6 z,
    turn_stay (turn_root i 8) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw9 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 9) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0 + u6*z) (u1 + u7*z) u2 u3 u4 u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 9) (block i 0) ∧
      0 ≤ b (turn i 9) (block i 1) ∧
      0 ≤ b (turn i 9) (block i 2) ∧
      0 ≤ b (turn i 9) (block i 3) ∧
      0 ≤ b (turn i 9) (block i 4) ∧
      0 ≤ b (turn i 9) (block i 5) ∧
      turn i 9 + block i 6 = block i 0 ∧
      turn i 9 + block i 7 = block i 1 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 9) (block_root i 0) h0 z,
    turn_stay (turn_root i 9) (block_root i 1) h1 z,
    turn_stay (turn_root i 9) (block_root i 2) h2 z,
    turn_stay (turn_root i 9) (block_root i 3) h3 z,
    turn_stay (turn_root i 9) (block_root i 4) h4 z,
    turn_stay (turn_root i 9) (block_root i 5) h5 z,
    turn_shift (turn_root i 9) (block_root i 6) h6 (block_root i 0) z,
    turn_shift (turn_root i 9) (block_root i 7) h7 (block_root i 1) z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw10 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 10) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1 + u0*z) u2 u3 u4 u5 u6 (u7 + u6*z) := by
  have h : ∀ i : Fin 4,
      turn i 10 + block i 0 = block i 1 ∧
      0 ≤ b (turn i 10) (block i 1) ∧
      0 ≤ b (turn i 10) (block i 2) ∧
      0 ≤ b (turn i 10) (block i 3) ∧
      0 ≤ b (turn i 10) (block i 4) ∧
      0 ≤ b (turn i 10) (block i 5) ∧
      turn i 10 + block i 6 = block i 7 ∧
      0 ≤ b (turn i 10) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 10) (block_root i 0) h0 (block_root i 1) z,
    turn_stay (turn_root i 10) (block_root i 1) h1 z,
    turn_stay (turn_root i 10) (block_root i 2) h2 z,
    turn_stay (turn_root i 10) (block_root i 3) h3 z,
    turn_stay (turn_root i 10) (block_root i 4) h4 z,
    turn_stay (turn_root i 10) (block_root i 5) h5 z,
    turn_shift (turn_root i 10) (block_root i 6) h6 (block_root i 7) z,
    turn_stay (turn_root i 10) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw11 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 11) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u2*z) (u5 + u3*z) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 11) (block i 0) ∧
      0 ≤ b (turn i 11) (block i 1) ∧
      turn i 11 + block i 2 = block i 4 ∧
      turn i 11 + block i 3 = block i 5 ∧
      0 ≤ b (turn i 11) (block i 4) ∧
      0 ≤ b (turn i 11) (block i 5) ∧
      0 ≤ b (turn i 11) (block i 6) ∧
      0 ≤ b (turn i 11) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 11) (block_root i 0) h0 z,
    turn_stay (turn_root i 11) (block_root i 1) h1 z,
    turn_shift (turn_root i 11) (block_root i 2) h2 (block_root i 4) z,
    turn_shift (turn_root i 11) (block_root i 3) h3 (block_root i 5) z,
    turn_stay (turn_root i 11) (block_root i 4) h4 z,
    turn_stay (turn_root i 11) (block_root i 5) h5 z,
    turn_stay (turn_root i 11) (block_root i 6) h6 z,
    turn_stay (turn_root i 11) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw12 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 12) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u2*z) u4 (u5 + u4*z) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 12) (block i 0) ∧
      0 ≤ b (turn i 12) (block i 1) ∧
      turn i 12 + block i 2 = block i 3 ∧
      0 ≤ b (turn i 12) (block i 3) ∧
      turn i 12 + block i 4 = block i 5 ∧
      0 ≤ b (turn i 12) (block i 5) ∧
      0 ≤ b (turn i 12) (block i 6) ∧
      0 ≤ b (turn i 12) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 12) (block_root i 0) h0 z,
    turn_stay (turn_root i 12) (block_root i 1) h1 z,
    turn_shift (turn_root i 12) (block_root i 2) h2 (block_root i 3) z,
    turn_stay (turn_root i 12) (block_root i 3) h3 z,
    turn_shift (turn_root i 12) (block_root i 4) h4 (block_root i 5) z,
    turn_stay (turn_root i 12) (block_root i 5) h5 z,
    turn_stay (turn_root i 12) (block_root i 6) h6 z,
    turn_stay (turn_root i 12) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw13 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 13) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0 + u1*z) u1 u2 u3 u4 u5 (u6 + u7*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 13) (block i 0) ∧
      turn i 13 + block i 1 = block i 0 ∧
      0 ≤ b (turn i 13) (block i 2) ∧
      0 ≤ b (turn i 13) (block i 3) ∧
      0 ≤ b (turn i 13) (block i 4) ∧
      0 ≤ b (turn i 13) (block i 5) ∧
      0 ≤ b (turn i 13) (block i 6) ∧
      turn i 13 + block i 7 = block i 6 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 13) (block_root i 0) h0 z,
    turn_shift (turn_root i 13) (block_root i 1) h1 (block_root i 0) z,
    turn_stay (turn_root i 13) (block_root i 2) h2 z,
    turn_stay (turn_root i 13) (block_root i 3) h3 z,
    turn_stay (turn_root i 13) (block_root i 4) h4 z,
    turn_stay (turn_root i 13) (block_root i 5) h5 z,
    turn_stay (turn_root i 13) (block_root i 6) h6 z,
    turn_shift (turn_root i 13) (block_root i 7) h7 (block_root i 6) z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw14 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 14) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u4*z) (u3 + u5*z) u4 u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 14) (block i 0) ∧
      0 ≤ b (turn i 14) (block i 1) ∧
      0 ≤ b (turn i 14) (block i 2) ∧
      0 ≤ b (turn i 14) (block i 3) ∧
      turn i 14 + block i 4 = block i 2 ∧
      turn i 14 + block i 5 = block i 3 ∧
      0 ≤ b (turn i 14) (block i 6) ∧
      0 ≤ b (turn i 14) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 14) (block_root i 0) h0 z,
    turn_stay (turn_root i 14) (block_root i 1) h1 z,
    turn_stay (turn_root i 14) (block_root i 2) h2 z,
    turn_stay (turn_root i 14) (block_root i 3) h3 z,
    turn_shift (turn_root i 14) (block_root i 4) h4 (block_root i 2) z,
    turn_shift (turn_root i 14) (block_root i 5) h5 (block_root i 3) z,
    turn_stay (turn_root i 14) (block_root i 6) h6 z,
    turn_stay (turn_root i 14) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw15 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 15) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u3*z) u3 (u4 + u5*z) u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 15) (block i 0) ∧
      0 ≤ b (turn i 15) (block i 1) ∧
      0 ≤ b (turn i 15) (block i 2) ∧
      turn i 15 + block i 3 = block i 2 ∧
      0 ≤ b (turn i 15) (block i 4) ∧
      turn i 15 + block i 5 = block i 4 ∧
      0 ≤ b (turn i 15) (block i 6) ∧
      0 ≤ b (turn i 15) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 15) (block_root i 0) h0 z,
    turn_stay (turn_root i 15) (block_root i 1) h1 z,
    turn_stay (turn_root i 15) (block_root i 2) h2 z,
    turn_shift (turn_root i 15) (block_root i 3) h3 (block_root i 2) z,
    turn_stay (turn_root i 15) (block_root i 4) h4 z,
    turn_shift (turn_root i 15) (block_root i 5) h5 (block_root i 4) z,
    turn_stay (turn_root i 15) (block_root i 6) h6 z,
    turn_stay (turn_root i 15) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma e_in_vec [CharP K 2] (r : K) (i : Fin 4) (j : Fin 8) :
    ∃ q : Quad K, E (block i j) = vec i r q := by
  fin_cases j
  · exact ⟨⟨0,(1,0),0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,(0,1),0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,0,(1,0),(0,r)⟩,by simp [vec,raw,CharTwo.add_self_eq_zero]⟩
  · exact ⟨⟨0,0,0,(1,0)⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,0,(0,1),(1,0)⟩,by simp [vec,raw,CharTwo.add_self_eq_zero]⟩
  · exact ⟨⟨0,0,0,(0,1)⟩,by simp [vec,raw]⟩
  · exact ⟨⟨(1,0),0,0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨(0,1),0,0,0⟩,by simp [vec,raw]⟩

lemma e_join {r s t : D} (hr : root r) (hs : root s) (ht : root t) (h : r+s=t) :
    br (E r : M K) (E s) = E t := by
  have hn : s ≠ -r := fun hx => root_ne_zero ht (by rw [← h,hx,add_neg_cancel])
  rw [br_EE _ _ hr hs,ite_eq_right hn,h]

lemma blocks_generate (P : D → Prop)
    (hb : ∀ i j, P (block i j))
    (hadd : ∀ {r s t : D}, root r → root s → root t → r+s=t → P r → P s → P t)
    (r : D) (hr : root r) : P r := by
  have he : ∀ i, P (e i) := by
    intro i
    fin_cases i
    · change P (e 0)
      rw [show e (0 : Fin 6) = block 0 5 by decide +kernel]
      exact hb _ _
    · exact hadd (block_root 0 2) (block_root 3 6) (root_e 1) (by decide +kernel)
        (hb _ _) (hb _ _)
    · change P (e 2)
      rw [show e (2 : Fin 6) = block 1 4 by decide +kernel]
      exact hb _ _
    · change P (e 3)
      rw [show e (3 : Fin 6) = block 2 3 by decide +kernel]
      exact hb _ _
    · change P (e 4)
      rw [show e (4 : Fin 6) = block 2 4 by decide +kernel]
      exact hb _ _
    · change P (e 5)
      rw [show e (5 : Fin 6) = block 1 3 by decide +kernel]
      exact hb _ _
  by_cases h : ∃ i, r = e i
  · obtain ⟨i,hi⟩ := h
    exact hi.symm ▸ he i
  push Not at h
  by_cases h' : ∃ i, root (r - e i)
  · obtain ⟨i,hi⟩ := h'
    exact hadd hi (root_e i) hr (sub_add_cancel _ _)
      (blocks_generate P hb hadd _ hi) (he i)
  push Not at h'
  rw [root_minimal hr h' h]
  exact hadd (block_root 0 0) (block_root 3 1) ((root_neg_iff _).mpr root_theta)
    (by decide +kernel) (hb _ _) (hb _ _)
termination_by (11 + ht r).toNat
decreasing_by
  have hx := ht_le ((root_neg_iff _).mpr hi)
  rw [ht_neg,ht_sub,ht_e] at hx
  rw [ht_sub,ht_e]
  omega

lemma agree [CharP K 2] {f g : M K →ₗ[K] M K} (hf : Preserves f) (hg : Preserves g)
    (r : K) (h : ∀ i q, f (vec i r q) = g (vec i r q)) : f = g := by
  have he : ∀ s, root s → f (E s) = g (E s) := by
    apply blocks_generate
    · intro i j
      obtain ⟨q,hq⟩ := e_in_vec r i j
      rw [hq,h]
    · intro a b d ha hb hd he h1 h2
      rw [← e_join ha hb hd he,hf,hg,h1,h2]
  have hh (i) : f (H (e i)) = g (H (e i)) := by
    have hr := (root_neg_iff _).mpr (root_e i)
    have hb : br (E (e i) : M K) (E (-e i)) = H (e i) := by
      rw [br_EE _ _ (root_e _) hr,ite_eq_left rfl]
    rw [← hb,hf,hg,he _ (root_e _),he _ hr]
  apply LinearMap.ext
  intro x
  rw [expandM x,map_add,map_add,map_sum,map_sum,map_sum,map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hh i]
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he _ i.2]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma upper_exp (r x y z : K) (X : M K) :
    act (upper r x y z) X =
    T (a 0) x (T (flip (a 9)) (r*x) (T (a 9) (r*x) (T (a 10) (r*x)
    (T (a 3) y (T (flip (a 4)) y (T (a 4) y (T (a 13) (r*y) (T θ z X)))))))) := by
  simp only [upper,act_cons,act_nil,folded,
    ite_eq_left (show flip (a 0) = a 0 by decide +kernel),
    ite_eq_right (show flip (a 9) ≠ a 9 by decide +kernel),
    ite_eq_left (show flip (a 10) = a 10 by decide +kernel),
    ite_eq_left (show flip (a 3) = a 3 by decide +kernel),
    ite_eq_right (show flip (a 4) ≠ a 4 by decide +kernel),
    ite_eq_left (show flip (a 13) = a 13 by decide +kernel),
    ite_eq_left (show flip θ = θ by decide +kernel)]

lemma lin_exp (z : K) (X : M K) :
    act (lin z) X = T rb z (T rd z (T rc z X)) := by
  simp only [lin,act_cons,act_nil,folded,rd,
    ite_eq_left (show flip rb = rb by decide +kernel),
    ite_eq_right (show flip rc ≠ rc by decide +kernel)]

lemma low_exp (z : K) (X : M K) :
    act (low z) X = T (-rb) z (T (-rd) z (T (-rc) z X)) := by
  simp only [low,act_cons,act_nil,folded,rd,
    ite_eq_left (show flip (-rb) = -rb by decide +kernel),
    ite_eq_right (show flip (-rc) ≠ -rc by decide +kernel)]
  rw [pFlipNeg]

lemma sw_exp (X : M K) :
    act (sw K) X = T θ 1 (T (-θ) 1 (T θ 1 X)) := by
  simp only [sw,act_cons,act_nil,folded,
    ite_eq_left (show flip θ = θ by decide +kernel),
    ite_eq_left (show flip (-θ) = -θ by decide +kernel)]

variable [CharP K 2]

set_option maxHeartbeats 2000000 in
lemma raw_upper (i : Fin 4) (r x y z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (upper r x y z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2+y*u0+x*u1) (u3+r*x*u0+y*u1)
      (u4+r*x*u0+y*u1) (u5+r*y*u0+r*x*u1)
      (u6+z*u0+(y^2+r*x^2)*u1+y*(u3+u4)+x*(u5+r*u2))
      (u7+r*(y^2+r*x^2)*u0+z*u1+r*x*(u3+u4)+y*(u5+r*u2)) := by
  rw [upper_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show a 0 = turn 0 0 by rfl,
        show flip (a 9) = turn 0 2 by rfl,
        show a 9 = turn 0 1 by rfl,
        show a 10 = turn 0 3 by rfl,
        show a 3 = turn 0 4 by rfl,
        show flip (a 4) = turn 0 6 by rfl,
        show a 4 = turn 0 5 by rfl,
        show a 13 = turn 0 7 by rfl,
        show θ = turn 0 8 by rfl]
    rw [raw8,raw7,raw5,raw6,raw4,raw3,raw1,raw2,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 1 0 by rfl,
        show flip (a 9) = turn 1 3 by rfl,
        show a 9 = turn 1 1 by rfl,
        show a 10 = turn 1 2 by rfl,
        show a 3 = turn 1 5 by rfl,
        show flip (a 4) = turn 1 6 by rfl,
        show a 4 = turn 1 4 by rfl,
        show a 13 = turn 1 7 by rfl,
        show θ = turn 1 8 by rfl]
    rw [raw8,raw7,raw4,raw6,raw5,raw2,raw1,raw3,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 2 0 by rfl,
        show flip (a 9) = turn 2 1 by rfl,
        show a 9 = turn 2 3 by rfl,
        show a 10 = turn 2 2 by rfl,
        show a 3 = turn 2 5 by rfl,
        show flip (a 4) = turn 2 4 by rfl,
        show a 4 = turn 2 6 by rfl,
        show a 13 = turn 2 7 by rfl,
        show θ = turn 2 8 by rfl]
    rw [raw8,raw7,raw6,raw4,raw5,raw2,raw3,raw1,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 3 0 by rfl,
        show flip (a 9) = turn 3 2 by rfl,
        show a 9 = turn 3 1 by rfl,
        show a 10 = turn 3 3 by rfl,
        show a 3 = turn 3 4 by rfl,
        show flip (a 4) = turn 3 6 by rfl,
        show a 4 = turn 3 5 by rfl,
        show a 13 = turn 3 7 by rfl,
        show θ = turn 3 8 by rfl]
    rw [raw8,raw7,raw5,raw6,raw4,raw3,raw1,raw2,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
set_option maxHeartbeats 2000000 in
lemma raw_lin (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (lin z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1+z*u0) u2 (u3+z*u2) (u4+z*u2)
      (u5+z*(u3+u4)+z^2*u2) u6 (u7+z*u6) := by
  rw [lin_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show rb = turn 0 10 by rfl,
        show rd = turn 0 12 by rfl,
        show rc = turn 0 11 by rfl]
    rw [raw11,raw12,raw10]
    congr 1 <;> ring
  · rw [show rb = turn 1 11 by rfl,
        show rd = turn 1 12 by rfl,
        show rc = turn 1 10 by rfl]
    rw [raw10,raw12,raw11]
    congr 1 <;> ring
  · rw [show rb = turn 2 11 by rfl,
        show rd = turn 2 10 by rfl,
        show rc = turn 2 12 by rfl]
    rw [raw12,raw10,raw11]
    congr 1 <;> ring
  · rw [show rb = turn 3 10 by rfl,
        show rd = turn 3 12 by rfl,
        show rc = turn 3 11 by rfl]
    rw [raw11,raw12,raw10]
    congr 1 <;> ring

omit [CharP K 2] in
set_option maxHeartbeats 2000000 in
lemma raw_low (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (low z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0+z*u1) u1 (u2+z*(u3+u4)+z^2*u5) (u3+z*u5) (u4+z*u5)
      u5 (u6+z*u7) u7 := by
  rw [low_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show -rb = turn 0 13 by rfl,
        show -rd = turn 0 15 by rfl,
        show -rc = turn 0 14 by rfl]
    rw [raw14,raw15,raw13]
    congr 1 <;> ring
  · rw [show -rb = turn 1 14 by rfl,
        show -rd = turn 1 15 by rfl,
        show -rc = turn 1 13 by rfl]
    rw [raw13,raw15,raw14]
    congr 1 <;> ring
  · rw [show -rb = turn 2 14 by rfl,
        show -rd = turn 2 13 by rfl,
        show -rc = turn 2 15 by rfl]
    rw [raw15,raw13,raw14]
    congr 1 <;> ring
  · rw [show -rb = turn 3 13 by rfl,
        show -rd = turn 3 15 by rfl,
        show -rc = turn 3 14 by rfl]
    rw [raw14,raw15,raw13]
    congr 1 <;> ring

lemma raw_sw (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (sw K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u6 u7 u2 u3 u4 u5 u0 u1 := by
  have hh : ∀ i : Fin 4, θ = turn i 8 ∧ -θ = turn i 9 := by decide +kernel
  rw [sw_exp,(hh i).2,(hh i).1,raw8,raw9,raw8]
  have h3 : (3 : K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3]

lemma raw_rev (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (rev K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u1 u0 u5 u4 u3 u2 u7 u6 := by
  rw [rev,act_append,act_append,raw_lin,raw_low,raw_lin]
  have h3 : (3 : K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  have h4 : (4 : K) = 0 := by linear_combination 2 * CharTwo.two_eq_zero (R := K)
  have h6 : (6 : K) = 0 := by linear_combination 3 * CharTwo.two_eq_zero (R := K)
  have h9 : (9 : K) = 1 := by linear_combination 4 * CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3,h4,h6,h9]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

omit [Field K] in
lemma valid_append {u v : W K} (hu : valid u) (hv : valid v) : valid (u ++ v) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hu p) (hv p)

lemma valid_upper (r x y z : K) : valid (upper r x y z) := by
  simp only [valid,upper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

lemma valid_sw : valid (sw K) := by
  simp [valid,sw,root_theta,root_neg_iff]

omit [Field K] in
lemma valid_lin (x : K) : valid (lin x) := by
  simp only [valid,lin,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

omit [Field K] in
lemma valid_low (x : K) : valid (low x) := by
  simp only [valid,low,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

lemma valid_rev : valid (rev K) :=
  valid_append (valid_append (valid_lin _) (valid_low _)) (valid_lin _)

lemma valid_cell (r : K) (p : Cell K) : valid (cell r p) := by
  simp only [cell]
  split
  · exact valid_append (valid_append valid_sw (valid_upper _ _ _ _)) valid_sw
  · exact valid_upper _ _ _ _

lemma valid_g (r : K) (w : List (Cell K)) : valid (w.flatMap (cell r)) := by
  intro p hp
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hp
  exact valid_cell r q p hq

lemma proj_append (r : K) (v w : List (Cell K)) :
    proj r (v ++ w) = proj r v * proj r w := by simp [proj]

lemma g_append (r : K) (v w : List (Cell K)) (X : M K) :
    G r (v ++ w) X = G r v (G r w X) := by simp only [G,List.flatMap_append,act_append]

variable [CharP K 2] {r : K}

omit [CharP K 2] in
lemma det_image (r : K) (p : Cell K) : (image r p).det = 1 := by
  simp only [image]
  split <;> simp [Matrix.det_fin_two]

omit [CharP K 2] in
lemma det_proj (r : K) (w : List (Cell K)) : (proj r w).det = 1 := by
  induction w with
  | nil => simp [proj]
  | cons p w ih =>
    change (image r p * proj r w).det = 1
    rw [Matrix.det_mul,det_image,ih,one_mul]

def enc (r x y z : K) := z^2 + r*(y^2+r*x^2)^2

lemma upper_vec (s : Split r) (x y z : K) (i : Fin 4) (q : Quad K) :
    act (upper r x y z) (vec i r q) = vec i r (s.upperLift (enc r x y z) q) := by
  have ha := s.unique (enc r x y z) z (y^2+r*x^2) rfl
  have hb := s.unique (y^2+r*x^2) y x rfl
  rw [vec, raw_upper,vec]
  simp only [Split.upperLift,Split.m,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
    Prod.snd_add,ha.1,ha.2,hb.1,hb.2]
  congr 1
  all_goals first | ring1 |
    linear_combination (y*q.s.2+r*x*q.s.1)*(CharTwo.two_eq_zero (R := K)) |
    linear_combination (r*x*q.s.2+r*y*q.s.1)*(CharTwo.two_eq_zero (R := K))

lemma sw_vec (r : K) (i : Fin 4) (q : Quad K) :
    act (sw K) (vec i r q) = vec i r (swapLift q) := by rw [vec, raw_sw]; rfl

lemma cell_vec (s : Split r) (p : Cell K) (A : Mat K) (ha : A.det = 1)
    (i : Fin 4) (q : Quad K) :
    act (cell r p) (vec i r (s.lift A q)) = vec i r (s.lift (image r p * A) q) := by
  rcases p with ⟨b,x,y,z⟩
  cases b
  · rw [show cell r (false,x,y,z) = upper r x y z from rfl,
      show image r (false,x,y,z) = up (enc r x y z) from rfl,upper_vec s,s.lift_up _ ha]
  · rw [show cell r (true,x,y,z) = sw K ++ upper r x y z ++ sw K from rfl,
      show image r (true,x,y,z) = down (enc r x y z) from rfl,act_append,act_append,sw_vec,upper_vec s,sw_vec,down_eq,mul_assoc,mul_assoc,
      s.lift_ref _ (by rw [Matrix.det_mul,Matrix.det_mul,det_up,det_ref,ha,one_mul,one_mul]),
      s.lift_up _ (by rw [Matrix.det_mul,det_ref,ha,one_mul]), s.lift_ref _ ha]

lemma g_vec (s : Split r) (w : List (Cell K)) (i : Fin 4) (q : Quad K) :
    G r w (vec i r q) = vec i r (s.lift (proj r w) q) := by
  induction w with
  | nil =>
    change vec i r q = vec i r (s.lift 1 q)
    rw [s.lift_one]
  | cons p w ih =>
    change act (cell r p ++ w.flatMap (cell r)) _ = vec i r (s.lift (image r p * proj r w) q)
    rw [act_append]
    exact (congrArg (act (cell r p)) ih).trans (cell_vec s p _ (det_proj r w) i q)

lemma g_preserves (r : K) (w : List (Cell K)) : Preserves (G r w) :=
  act_preserves _ (valid_g r w)

theorem g_equal (s : Split r) (v w : List (Cell K)) (h : proj r v = proj r w) :
    G r v = G r w := by
  apply agree (g_preserves _ _) (g_preserves _ _) r
  intro i q
  rw [g_vec s,g_vec s,h]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma raw_tor (p : K) (m : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p m (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*p^(shift m (block i 0))) (u1*p^(shift m (block i 1)))
        (u2*p^(shift m (block i 2))) (u3*p^(shift m (block i 3)))
        (u4*p^(shift m (block i 4))) (u5*p^(shift m (block i 5)))
        (u6*p^(shift m (block i 6))) (u7*p^(shift m (block i 7))) := by
  simp only [raw,map_add,map_smul,tor_E,smul_smul]

lemma block_coords (i : Fin 4) :
    block i 0 0 = -2 ∧ block i 0 1 = -1 ∧ block i 1 0 = -1 ∧ block i 1 1 = -1 ∧
    block i 2 0 = -1 ∧ block i 2 1 = 0 ∧ block i 3 0 = 0 ∧ block i 3 1 = 0 ∧
    block i 4 0 = 0 ∧ block i 4 1 = 0 ∧ block i 5 0 = 1 ∧ block i 5 1 = 0 ∧
    block i 6 0 = 1 ∧ block i 6 1 = 1 ∧ block i 7 0 = 2 ∧ block i 7 1 = 1 := by
  revert i
  decide +kernel

lemma raw_even (p : K) (n : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p (2*n) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*(p^n)⁻¹) (u1*(p^n)⁻¹) u2 u3 u4 u5 (u6*p^n) (u7*p^n) := by
  obtain ⟨_,a,_,b,_,c,_,d,_,e,_,f,_,g,_,h⟩ := block_coords i
  rw [raw_tor]
  simp [shift,a,b,c,d,e,f,g,h]

lemma raw_odd {p : K} (hp : p ≠ 0) (n : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p (2*n+1) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*((p^n)⁻¹*p⁻¹)) (u1*(p^n)⁻¹) (u2*p⁻¹)
        u3 u4 (u5*p) (u6*p^n) (u7*(p^n*p)) := by
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w⟩ := block_coords i
  rw [raw_tor]
  simp only [shift,show (2*n+1)/2 = n by omega,show (2*n+1) % 2 = 1 by omega,
    a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w]
  norm_num [zpow_add₀ hp]

variable [CharP K 2] {r : K}

namespace Split
variable (s : Split r)

omit [CharP K 2] in
include s in
lemma nz : r ≠ 0 := by
  intro h
  exact one_ne_zero (s.sep 0 1 (by simp [h])).2

lemma lift_diag (p : K) (q : Quad K) :
    s.lift (diag p) q =
      ⟨s.m p q.x, s.m p⁻¹ q.y, q.s + s.m (p⁻¹ * s.h p ^ 2) q.v, q.v⟩ := by
  simp [lift,diag,twist,s.zero.2,s.m_zero]

lemma even_diag (n : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^(2*n))) q) = tor r (2*n) (vec i r q) := by
  rw [s.lift_diag,vec,vec,raw_even,show r^(2*n) = (r^n)^2 by rw [← pow_mul,Nat.mul_comm],
    ← inv_pow]
  simp only [m,LinearMap.coe_mk,AddHom.coe_mk,(s.sq _).1,(s.sq _).2,mul_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,add_zero,s.zero.1,s.zero.2,
    Prod.fst_add,Prod.snd_add]
  congr 1 <;> ring

lemma odd_diag (n : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^(2*n+1))) q) =
      tor r (2*n+1) (act (rev K) (vec i r q)) := by
  have hp := s.nz
  let u := r^n
  let p := r^(2*n+1)
  have he : p = u^2*r := by
    rw [show p = _ from pow_succ r (2*n),← pow_mul,Nat.mul_comm]
  have hz := s.unique p 0 u (by rw [he]; ring)
  have hm := s.unique p⁻¹ 0 (u⁻¹*r⁻¹) (by rw [he]; dsimp [u]; field_simp;ring)
  have ht : p⁻¹ * u^2 = r⁻¹ := by rw [he]; dsimp [u]; field_simp
  have hj := s.unique r⁻¹ 0 r⁻¹ (by field_simp;ring)
  rw [s.lift_diag,hz.2,ht,vec,vec,raw_rev,raw_odd hp]
  dsimp only [p,u] at hz hm
  simp only [m,LinearMap.coe_mk,AddHom.coe_mk,hz.1,hz.2,hm.1,hm.2,hj.1,hj.2,
    zero_mul,zero_add,add_zero,Prod.fst_add,Prod.snd_add]
  congr 1 <;> field_simp
  all_goals first | linear_combination q.v.1 * (CharTwo.two_eq_zero (R := K)) |
    linear_combination q.v.2 * (CharTwo.two_eq_zero (R := K))

lemma diag_vec (m : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^m)) q) =
      tor r m (act (if m % 2=0 then [] else rev K) (vec i r q)) := by
  by_cases h : m % 2=0
  · rw [ite_eq_left h,act_nil]
    simpa only [show 2*(m/2) = m by omega] using s.even_diag (m/2) i q
  · rw [ite_eq_right h]
    simpa only [show 2*(m/2)+1 = m by omega] using s.odd_diag (m/2) i q
end Split

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

def shear (α : K) : Pair K →ₗ[K] Pair K where
  toFun p := (p.1,p.2+α*p.1)
  map_add' := by
    intro x y
    ext <;> simp only [Prod.fst_add,Prod.snd_add]
    ring
  map_smul' := by
    intro c x
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
    ring

def skew (α : K) (q : Quad K) : Quad K :=
  ⟨shear α q.x,shear α q.y,shear α q.s,shear α q.v⟩

variable [CharP K 2] {r : K}
lemma shear_twice (α : K) (p : Pair K) : shear α (shear α p) = p := by
  simp [shear,add_assoc,CharTwo.add_self_eq_zero]

lemma skew_twice (α : K) (q : Quad K) : skew α (skew α q) = q := by
  simp [skew,shear_twice]

lemma lin_vec (α r : K) (i : Fin 4) (q : Quad K) :
    act (lin α) (vec i r q) = vec i (r+α^2) (skew α q) := by
  rw [vec,raw_lin,vec]
  simp only [skew,shear,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  all_goals first | ring1 | linear_combination α*q.s.2*(CharTwo.two_eq_zero (R := K))

lemma lin_vec_rev (α r : K) (i : Fin 4) (q : Quad K) :
    act (lin α) (vec i (r+α^2) q) = vec i r (skew α q) := by
  rw [lin_vec,add_assoc,CharTwo.add_self_eq_zero,add_zero]

namespace Split
variable (s : Split r)

def adjust (α : K) : Split (r+α^2) where
  z x := s.z x + α*s.h x
  h := s.h
  expand x := by
    linear_combination s.expand x -
      (α*s.z x*s.h x + α^2*s.h x^2) * (CharTwo.two_eq_zero (R := K))
  sep x y h := by
    have hx : (x+α*y)^2 + r*y^2 = 0 := by
      linear_combination h + x*α*y*(CharTwo.two_eq_zero (R := K))
    obtain ⟨hx',hy⟩ := s.sep _ _ hx
    exact ⟨by simpa only [hy,mul_zero,add_zero] using hx',hy⟩

lemma m_adjust (α x : K) (p : Pair K) :
    (s.adjust α).m x (shear α p) = shear α (s.m x p) := by
  ext <;> simp only [m,adjust,shear,LinearMap.coe_mk,AddHom.coe_mk]
  · linear_combination α*s.h x*p.1*(CharTwo.two_eq_zero (R := K))
  · linear_combination α^2*s.h x*p.1*(CharTwo.two_eq_zero (R := K))

lemma lift_adjust (α : K) (A : Mat K) (q : Quad K) :
    (s.adjust α).lift A (skew α q) = skew α (s.lift A q) := by
  simp only [lift,skew,s.m_adjust,map_add]
  rfl

end Split

theorem g_conj (s : Split r) (α : K) (v w : List (Cell K))
    (h : proj r v = proj (r+α^2) w) (X : M K) :
    G r v (act (lin α) X) = act (lin α) (G (r+α^2) w X) := by
  have hf := (g_preserves r v).comp (act_preserves (lin α) (valid_lin α))
  have hg := (act_preserves (lin α) (valid_lin α)).comp (g_preserves (r+α^2) w)
  suffices (G r v).comp (act (lin α)) = (act (lin α)).comp (G (r+α^2) w) from
    LinearMap.congr_fun this X
  apply agree hf hg (r+α^2)
  intro i q
  rw [LinearMap.comp_apply,LinearMap.comp_apply,lin_vec_rev,g_vec s,
    g_vec (s.adjust α),lin_vec_rev,h]
  have hh := s.lift_adjust α (proj (r+α^2) w) (skew α q)
  rw [skew_twice] at hh
  rw [hh,skew_twice]

theorem g_diag (s : Split r) (α : K) (m : ℕ) (w : List (Cell K))
    (h : proj r w = diag ((r+α^2)^m)) (X : M K) :
    G r w X = act (lin α) (tor (r+α^2) m (act (if m % 2=0 then [] else rev K) (act (lin α) X))) := by
  have hl := act_preserves (lin α) (valid_lin α)
  have hv : valid (if m % 2=0 then [] else rev K) := by
    split
    · simp [valid]
    · exact valid_rev
  have ht := tor_preserves (s.adjust α).nz m
  have hg := hl.comp (ht.comp ((act_preserves _ hv).comp hl))
  suffices G r w = (act (lin α)).comp ((tor (r+α^2) m).comp
    ((act (if m % 2=0 then [] else rev K)).comp (act (lin α)))) by
    rw [this,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  apply agree (g_preserves _ _) hg r
  intro i q
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,lin_vec,
    ← (s.adjust α).diag_vec, s.lift_adjust,lin_vec_rev,skew_twice,g_vec s,h]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma valid_sr : valid (sr K) := by simp [valid,sr,root_e,root_neg_iff]

lemma sr_exp (X : M K) :
    act (sr K) X = T (e 1) 1 (T (-e 1) 1 (T (e 1) 1 X)) := by
  simp only [sr,act_cons,act_nil,folded,
    ite_eq_left (show flip (e 1) = e 1 by decide +kernel),
    ite_eq_left (show flip (-e 1) = -e 1 by decide +kernel)]

lemma raw_sr_middle (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (-e 1) 1 (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1+u2) u2 u3 u4 (u5+u6) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (-e 1) (block i 0) ∧
      0 ≤ b (-e 1) (block i 1) ∧
      -e 1 + block i 2 = block i 1 ∧
      0 ≤ b (-e 1) (block i 3) ∧
      0 ≤ b (-e 1) (block i 4) ∧
      0 ≤ b (-e 1) (block i 5) ∧
      -e 1 + block i 6 = block i 5 ∧
      0 ≤ b (-e 1) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  have hr := (root_neg_iff _).mpr (root_e 1)
  simp only [raw,map_add,map_smul,
    turn_stay (K := K) hr (block_root i 0) h0 1,turn_stay (K := K) hr (block_root i 1) h1 1,
    turn_shift (K := K) hr (block_root i 2) h2 (block_root i 1) 1,
    turn_stay (K := K) hr (block_root i 3) h3 1,turn_stay (K := K) hr (block_root i 4) h4 1,
    turn_stay (K := K) hr (block_root i 5) h5 1,
    turn_shift (K := K) hr (block_root i 6) h6 (block_root i 5) 1,
    turn_stay (K := K) hr (block_root i 7) h7 1,add_smul,smul_add,one_smul]
  abel

lemma lin_root (α : K) : act (lin α) (E (-θ)) = E (-θ) := by
  have ht := (root_neg_iff _).mpr root_theta
  rw [lin_exp,
    turn_stay (s := rc) (by decide +kernel) ht (by decide +kernel),
    turn_stay (s := rd) (by decide +kernel) ht (by decide +kernel),
    turn_stay (s := rb) (by decide +kernel) ht (by decide +kernel)]

variable [CharP K 2]

lemma raw_sr (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (sr K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u2 u1 u3 u4 u6 u5 u7 := by
  have he : ∀ i : Fin 4, e 1 = turn i 0 := by decide +kernel
  rw [sr_exp,show T (e 1) (1:K) = T (turn i 0) 1 by rw [he i],raw0,raw_sr_middle,raw0]
  have h3 : (3:K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3]

lemma sr_root (K : Type) [Field K] [CharP K 2] :
    act (sr K) (E (-θ)) = E (-(a 13)) := by
  have he := root_e 1
  have hn := (root_neg_iff _).mpr he
  have ht := (root_neg_iff _).mpr root_theta
  have ha : root (-(a 13)) := by decide +kernel
  rw [sr_exp,turn_shift he ht (by decide +kernel) ha,map_add,one_smul,
    turn_stay hn ht (by decide +kernel),turn_shift hn ha (by decide +kernel) ht,
    one_smul,add_comm (E (-(a 13)) : M K),← add_assoc,double0,zero_add,
    turn_stay he ha (by decide +kernel)]

lemma sr_tor {p : K} (hp : p ≠ 0) (X : M K) :
    tor p 1 X = act (sr K) (tor p 2 (act (sr K) X)) := by
  have hs := act_preserves (sr K) valid_sr
  have he : tor p 1 = (act (sr K)).comp ((tor p 2).comp (act (sr K))) := by
    apply agree (tor_preserves hp _) (hs.comp ((tor_preserves hp _).comp hs)) p
    intro i q
    rw [LinearMap.comp_apply,LinearMap.comp_apply,vec,raw_sr,raw_even p 1,raw_sr,
      raw_odd hp 0]
    simp
  rw [he,LinearMap.comp_apply,LinearMap.comp_apply]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma lev_lin (α : k) : lev (lin (c k α)) := by
  have hc : c k α ∈ Set.range (c k) := ⟨α,rfl⟩
  simp only [lev,lin,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,hc]
  decide +kernel

lemma Split.adjust_pole [CharP k 2] {r : F k} (s : Split r) {α : F k} (hα : pole k 0 α)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v)) (v : F k) :
    pole k 0 v ↔ pole k 0 ((s.adjust α).z v) ∧ pole k 0 ((s.adjust α).h v) := by
  rw [hs]
  change _ ↔ pole k 0 (s.z v + α*s.h v) ∧ pole k 0 (s.h v)
  constructor
  · exact fun h => ⟨pole0_add h.1 (pole0_mul hα h.2),h.2⟩
  · intro h
    have hx := pole0_add h.1 (pole0_mul hα h.2)
    rw [add_assoc, CharTwo.add_self_eq_zero,add_zero] at hx
    exact ⟨hx,h.2⟩

variable {K : Type} [Field K]

lemma coeff_other {s r : D} (hs : root s) (hr : root r) (hne : s ≠ r)
    (z : K) (X : M K) :
    cf s (T r z X) = cf s X + z * cf (s-r) X := by
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_E _ _ hs,ite_eq_right hne,
    cf_br_E _ _ hs hr,ite_eq_right hne,smul_eq_mul,smul_zero,add_zero,add_zero]

lemma coeff_still (s r : D) (h : root s ∧ root r ∧ s ≠ r ∧ ¬root (s-r))
    (z : K) (X : M K) : cf s (T r z X) = cf s X := by
  rw [coeff_other h.1 h.2.1 h.2.2.1,cf_nonroot _ h.2.2.2,mul_zero,add_zero]

lemma coeff_plus (s r t : D) (h : root s ∧ root r ∧ s ≠ r ∧ s-r=t)
    (z : K) (X : M K) : cf s (T r z X) = cf s X + z * cf t X := by
  rw [coeff_other h.1 h.2.1 h.2.2.1, h.2.2.2]

lemma lev_psi [CharP K 2] (α : K) (X : M K) (hx : Mirror X X) :
    ψ (α^2) (act (lin α) X) = ψ 0 X := by
  have h34 : cf (block 0 4) X = cf (block 0 3) X := by
    rw [show block 0 4 = flip (block 0 3) by decide +kernel,hx.2.2.2.2.2.2]
  have h12 : cf (block 2 2) X = cf (block 1 2) X := by
    rw [show block 2 2 = flip (block 1 2) by decide +kernel,hx.2.2.2.2.2.2]
  rw [lin_exp,ψ,ψ,
    coeff_still (e 0) rb (by decide +kernel),
    coeff_plus (e 0) rd (block 0 4) (by decide +kernel),
    coeff_plus (e 0) rc (block 0 3) (by decide +kernel),
    coeff_plus (block 0 4) rc (-ρ) (by decide +kernel),
    coeff_plus (e 2) rb (block 1 2) (by decide +kernel),
    coeff_still (e 2) rd (by decide +kernel),
    coeff_still (e 2) rc (by decide +kernel),
    coeff_still (block 1 2) rd (by decide +kernel),
    coeff_still (block 1 2) rc (by decide +kernel),
    coeff_still (e 3) rb (by decide +kernel),
    coeff_still (e 3) rd (by decide +kernel),
    coeff_plus (e 3) rc (block 2 2) (by decide +kernel),
    coeff_still (-ρ) rb (by decide +kernel),
    coeff_still (-ρ) rd (by decide +kernel),
    coeff_still (-ρ) rc (by decide +kernel),
    h34,h12]
  linear_combination
    (α*cf (block 0 3) X + α*cf (block 1 2) X + α^2*cf (-ρ) X)*(CharTwo.two_eq_zero (R := K))

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

def lineVec (i : Fin 4) (x y : K) : M K :=
  x • E (block i 0) + y • E (block i 1)

lemma lineVec_br (x y u v : K) : br (lineVec 0 x y) (lineVec 3 u v) =
    (x*v+y*u) • E (-θ) := by
  have h00 : br (E (block 0 0) : M K) (E (block 3 0)) = 0 := by
    rw [br_EE _ _ (block_root _ _) (block_root _ _),
      ite_eq_right (by decide +kernel),E_nonroot _ (by decide +kernel)]
  have h11 : br (E (block 0 1) : M K) (E (block 3 1)) = 0 := by
    rw [br_EE _ _ (block_root _ _) (block_root _ _),
      ite_eq_right (by decide +kernel),E_nonroot _ (by decide +kernel)]
  have h01 := e_join (K := K) (block_root 0 0) (block_root 3 1)
    ((root_neg_iff _).mpr root_theta) (by decide +kernel)
  have h10 := e_join (K := K) (block_root 0 1) (block_root 3 0)
    ((root_neg_iff _).mpr root_theta) (by decide +kernel)
  simp only [lineVec,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h00,h01,h10,h11,
    smul_zero,add_zero,zero_add,smul_smul,add_smul]
  module

lemma vec_line (r x y : K) (i : Fin 4) :
    vec i r ⟨0,(x,y),0,0⟩ = lineVec i x y := by
  simp [vec,raw,lineVec]

variable [CharP K 2] {r : K}

lemma g_lineVec (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0)
    (i : Fin 4) (x y : K) :
    G r w (lineVec i x y) =
      lineVec i (s.z (proj r w 1 1)*x + s.h (proj r w 1 1)*y)
        (r*s.h (proj r w 1 1)*x + s.z (proj r w 1 1)*y) := by
  rw [← vec_line r,g_vec s,← vec_line r]
  congr 1
  simp [Split.lift,h,s.zero.2,s.m_zero]
  rfl

theorem g_line (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0) :
    G r w (E (-θ)) = (proj r w 1 1) • E (-θ) := by
  have ht : br (lineVec 0 (1:K) 0) (lineVec 3 0 1) = E (-θ) := by
    rw [lineVec_br,one_mul,zero_mul,add_zero,one_smul]
  rw [← ht,g_preserves,g_lineVec s w h,g_lineVec s w h,lineVec_br,ht]
  congr 1
  exact (show _ = (s.z (proj r w 1 1))^2 + r*(s.h (proj r w 1 1))^2 by ring).trans
    (s.expand _).symm

theorem g_line_exists (s : Split r) (w : List (Cell K)) (h : proj r w 0 1 = 0) :
    ∃ d : K, G r w (E (-θ)) = d • E (-θ) := ⟨_,g_line s w h⟩

end RankOne
end
