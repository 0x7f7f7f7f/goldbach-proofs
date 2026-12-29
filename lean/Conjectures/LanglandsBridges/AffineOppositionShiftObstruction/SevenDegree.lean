import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Graded
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenDefs
import Mathlib.Tactic.NormNum

noncomputable section
namespace Shift.Seven

def wh : Fin 7 → ℤ := ![0,1,2,3,-1,-2,-3]
def rh : Fin 14 → ℤ := ![0,0,-1,-1,-2,-3,-4,-5,1,1,2,3,4,5]

variable {k : Type} [Field k]
abbrev K (k : Type) [Field k] := LaurentSeries k
def VGr (d : ℤ) (v : Fin 7 → K k) (b : Fin 7 → k) :=
  ∀ i, Gr 6 (d + wh i) (v i) (b i)

variable {d e : ℤ} {v v' : Fin 7 → K k} {b b' : Fin 7 → k}

theorem baseGr (k : Type) [Field k] (j : Fin 7) :
    VGr (-wh j) (base j : Fin 7 → K k) (base j) := by
  intro i
  by_cases h : i = j
  · subst i
    simpa [base] using Gr.one (k:=k) (show (0 : ℤ) < 6 by decide)
  · simp only [base,h,ite_false]
    exact Gr.zero 6 _

set_option maxHeartbeats 1800000 in
theorem opGr {y : Fin 14 → K k} {a : Fin 14 → k}
    (hy : ∀ i, Gr 6 (e - rh i) (y i) (a i)) (hv : VGr d v b) :
    VGr (e+d) (op y v) (op a b) := by
  intro i
  fin_cases i <;> simp [op]
  all_goals
    repeat' first
      | apply Gr.add
      | apply Gr.mulEq (hy _) (hv _) (by decide); norm_num [rh,wh] <;> omega

theorem QGr (hv : VGr d v b) : Gr 6 (d+d) (Q v) (Q b) := by
  rw [Q,Q,sq,sq]
  repeat' first
    | apply Gr.add
    | apply Gr.mulEq (hv _) (hv _) (by decide); norm_num [wh] <;> omega

def pol {F : Type} [Field F] (v w : Fin 7 → F) := v 1 * w 4 + v 4 * w 1 +
  (v 2 * w 5 + v 5 * w 2) + (v 3 * w 6 + v 6 * w 3)

theorem polGr (hv : VGr d v b) (hw : VGr e v' b') : Gr 6 (d+e) (pol v v') (pol b b') := by
  rw [pol,pol]
  repeat' first
    | apply Gr.add
    | apply Gr.mulEq (hv _) (hw _) (by decide); norm_num [wh] <;> omega

theorem pol_eq {F : Type} [Field F] [CharP F 2] (v w : Fin 7 → F) :
    pol v w = Q (v + w) - Q v - Q w := by
  simp only [pol,Q,Pi.add_apply]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem pol_map [CharP (K k) 2] {m : Map7 (K k)} (hm : ∀ v, Q (m v) = Q v) :
    pol (m (base 1)) (m (base 4)) = 1 := by
  rw [pol_eq, ← map_add,hm,hm,hm,← pol_eq]
  simp [pol, base]

theorem singleSupport (hv : VGr d v b) (hq : Q b = 0)
    (h₁ : b 1 = 0) (h₂ : b 2 = 0)  :
    b 0 = 0 ∧ b 3 * b 6 = 0 := by
  have h : b 0 = 0 := by
    by_contra hb
    obtain ⟨m,hm⟩ := (hv 0).supp hb
    have h₃ : b 3 = 0 := by
      by_contra h'
      obtain ⟨n, hn⟩ := (hv 3).supp h'
      norm_num [wh] at hm hn
      omega
    simp [Q,h₁,h₂,h₃,hb] at hq
  exact ⟨h,by simpa [Q,h,h₁,h₂] using hq⟩

theorem kernel {a : Fin 14 → k} {e : ℤ} (he : e % 6 = 1 ∨ e % 6 = 5)
    (ha : ∀ i, a i ≠ 0 ↔ ∃ n : ℤ, n * 6 = e - rh i)
    (hv : VGr d v b) (hq : Q b = 0) (ho : op a b = 0) : b = 0 := by
  have hzero (i : Fin 14) (h : ∀ n : ℤ, n * 6 ≠ e - rh i) : a i = 0 := by
    by_contra hn
    obtain ⟨n,hn⟩ := (ha i).mp hn
    exact h n hn
  have finish (h₁ : b 1 = 0) (h₂ : b 2 = 0) (h₄ : b 4 = 0) (h₅ : b 5 = 0)
      (h₃ : b 3 = 0 ↔ b 6 = 0) : b = 0 := by
    obtain ⟨h₀,hm⟩ := singleSupport hv hq h₁ h₂
    have h₆ := (mul_eq_zero.mp hm).elim h₃.mp id
    have h' := h₃.mpr h₆
    funext i
    fin_cases i <;> assumption
  rcases he with he | he
  · have hvect : a = ![0,0,0,0,0,0,0,a 7,a 8,a 9,0,0,0,0] := by
      funext i
      fin_cases i <;> first | rfl | (apply hzero; intro n; norm_num [rh]; omega)
    have h₇ : a 7 ≠ 0 := (ha _).mpr ⟨e/6 + 1,by norm_num [rh]; omega⟩
    have h₈ : a 8 ≠ 0 := (ha _).mpr ⟨e/6,by norm_num [rh]; omega⟩
    have h₉ : a 9 ≠ 0 := (ha _).mpr ⟨e/6,by norm_num [rh]; omega⟩
    rw [hvect] at ho
    have H (i) := congrFun ho i
    apply finish
    · simpa [op,h₈] using H 0
    · simpa [op,h₉] using H 1
    · simpa [op,h₉] using H 5
    · simpa [op,h₇] using H 3
    · constructor <;> intro h
      · simpa [op,h,h₇] using H 2
      · simpa [op,h,h₈] using H 2
  · have hvect : a = ![0,0,a 2,a 3,0,0,0,0,0,0,0,0,0,a 13] := by
      funext i
      fin_cases i <;> first | rfl | (apply hzero; intro n; norm_num [rh]; omega)
    have h₂ : a 2 ≠ 0 := (ha _).mpr ⟨e/6 + 1,by norm_num [rh]; omega⟩
    have h₃ : a 3 ≠ 0 := (ha _).mpr ⟨e/6 + 1,by norm_num [rh]; omega⟩
    have h₁₃ : a 13 ≠ 0 := (ha _).mpr ⟨e/6,by norm_num [rh]; omega⟩
    rw [hvect] at ho
    have H (i) := congrFun ho i
    apply finish
    · simpa [op,h₃] using H 2
    · simpa [op,h₂] using H 3
    · simpa [op,h₂] using H 0
    · simpa [op,h₃] using H 4
    · constructor <;> intro h
      · simpa [op,h,h₂] using H 5
      · simpa [op,h,h₁₃] using H 5

end Shift.Seven
