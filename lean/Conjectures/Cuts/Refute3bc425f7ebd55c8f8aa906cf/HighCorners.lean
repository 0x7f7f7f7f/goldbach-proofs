import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Obstruct

-- SPDX-License-Identifier: Apache-2.0
/- The signed sum for the highest corners vanishes separately. -/
namespace TilingPlane
open scoped Classical
noncomputable section

def Rect.corner (A : Rect) (j : Bool × Bool) :=
  pt (if j.1 then A.l else A.r) (if j.2 then A.b else A.t)

def signTurn (j : Bool × Bool) : ℤ := if j.1 = j.2 then 1 else -1

def chosen (w : V →+ ℝ) (L : ℝ) (f : V → ℤ) (z : V) (x y : ℝ) :=
  if w (pt x y) = L then f (z - pt x y) else 0

def headTurn (w : V →+ ℝ) (L : ℝ) (A : Rect) (f : V → ℤ) (z : V) :=
  (chosen w L f z A.l A.b - chosen w L f z A.l A.t) -
  (chosen w L f z A.r A.b - chosen w L f z A.r A.t)

def under (w : V →+ ℝ) (L : ℝ) (A : Rect) :=
  ∀ j, w (A.corner j) ≤ L

def below (w : V →+ ℝ) (L : ℝ) (A : Rect) :=
  ∀ j, w (A.corner j) < L

lemma below.weak {w : V →+ ℝ} {L : ℝ} {A : Rect} (h : below w L A) : under w L A :=
  fun j => (h j).le

lemma below.erase {w : V →+ ℝ} {L : ℝ} {A : Rect} (h : below w L A) (f : V → ℤ) (z : V) :
    headTurn w L A f z = 0 := by
  have a : w (pt A.l A.b) ≠ L := (h (true,true)).ne
  have b : w (pt A.l A.t) ≠ L := (h (true,false)).ne
  have c : w (pt A.r A.b) ≠ L := (h (false,true)).ne
  have d : w (pt A.r A.t) ≠ L := (h (false,false)).ne
  simp [headTurn,chosen,a,b,c,d]

lemma turn_corners (A : Rect) (f : V → ℤ) (z : V) :
    (∑ j, signTurn j * f (z - A.corner j)) = turn A f z := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Rect.corner,signTurn,turn,
    Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,neg_one_mul,one_mul]
  abel

lemma turn_selected (A : Rect) (w : V →+ ℝ) (L : ℝ) (f : V → ℤ) (z : V) :
    (∑ j, if w (A.corner j) = L then signTurn j * f (z - A.corner j) else 0) =
      headTurn w L A f z := by
  have splitNeg (p : Prop) (k : ℤ) :
      (if p then -k else 0) = -(if p then k else 0) := by by_cases hp : p <;> simp [hp]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Rect.corner,signTurn,headTurn,chosen,
    Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,neg_one_mul,one_mul,splitNeg]
  abel

theorem high_balance {I : Type} [Fintype I] {R : I → Rect} {T : Set V}
    (ht : localSet T) (he : exactCover T R) (hg : fullGrid T)
    {w : V →+ ℝ} (hk : periods T ≤ w.ker) {L : ℝ} (hb : ∀ i, under w L (R i)) (z : V) :
    ∑ i, headTurn w L (R i) (center T) z = 0 := by
  let u (j : I × Bool × Bool) := (R j.1).corner j.2
  let c (j : I × Bool × Bool) := signTurn j.2
  have e (x : V) : spread u c (center T) x = 0 := by
    rw [spread,Fintype.sum_prod_type]
    simp only [u,c,turn_corners]
    exact corner_balance ht he x
  have p : ∀ v ∈ periods T, ∀ x, center T (x+v) = center T x :=
    fun v hv => Period.center_eq (a := v) hv
  have a := peak_mod u c (hg.sparse ht) p e w hk L (fun j => hb j.1 j.2) z
  rw [Fintype.sum_prod_type] at a
  simpa only [u,c,turn_selected] using a

end
end TilingPlane
