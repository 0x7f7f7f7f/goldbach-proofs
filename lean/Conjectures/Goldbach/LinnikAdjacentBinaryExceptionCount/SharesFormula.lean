import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesGrid
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesThree

/-! Linear decision trees for signed scores. A regional certificate only has
to test the signs at the listed generators. Equalities on a wall do not
affect the integral. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology

variable {P : Type} {k d : ℕ}

abbrev Form (k : ℕ) := Fin k → ℤ

inductive Expr (k : ℕ) where
  | atom (a : Form k)
  | add (a b : Expr k)
  | branch (f : Form k) (yes no : Expr k)

namespace Expr

instance : Add (Expr k) where add := Expr.add

noncomputable def linear (a : Form k) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (a i:ℝ) * x i
  map_add' := by intros; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro t x
    simp [mul_left_comm,Finset.mul_sum]

def Fresh (x : Fin k → ℝ) := ∀ a : Form k, (∃ y, linear a y ≠ 0) → linear a x ≠ 0

theorem ae_fresh (d : ℕ) : ∀ᵐ z : Fin d → ℝ, Fresh (complete z) := by
  unfold Fresh
  rw [ae_all_iff]
  intro a
  by_cases he : ∃ y, linear a y ≠ 0
  swap
  · exact Eventually.of_forall fun _ h => (he h).elim
  obtain ⟨y,hy⟩ := he
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hy (by simp [linear,h])
  have hx : linear a (Pi.single i 1) ≠ 0 := by
    simpa [linear,Pi.single_apply] using hi
  let z : Fin d → ℝ := fun j => (Pi.single i 1 : Fin (d+1) → ℝ) j.castSucc
  have hz : complete z = Pi.single i 1 := by
    funext j
    induction j using Fin.lastCases with
    | cast j => simp [z,complete]
    | last =>
      have hs : ∑ j, (Pi.single i 1 : Fin (d+1) → ℝ) j = 1 := by simp
      rw [Fin.sum_univ_castSucc] at hs
      rw [complete,Fin.snoc_last]
      exact sub_eq_iff_eq_add'.mpr hs.symm
  have hf : ∀ᵐ z, linear a (complete z) ≠ 0 := by
    refine ae_no_wall (fun w => linear a (complete w)) ?_ (w := z) ?_
    · intro t x y z
      have h : complete (t • (x-y)+z) = t • (complete x - complete y) + complete z := by
        funext i
        induction i using Fin.lastCases with
        | cast i => simp [complete]
        | last =>
          simp [complete,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
          ring
      rw [h,map_add,map_smul,map_sub,smul_eq_mul]
    · rwa [hz]
  exact hf.mono fun _ h _ => h

noncomputable def eval (x : Fin k → ℝ) : Expr k → ℝ
  | .atom a => linear a x
  | .add a b => a.eval x + b.eval x
  | .branch f yes no => if 0 < linear f x then yes.eval x else no.eval x

def run (s : Form k → P → ℤ) (l : List P) : Expr k → Option (Form k)
  | .atom a => some a
  | .add a b => do
    let u ← a.run s l
    let v ← b.run s l
    return u + v
  | .branch f yes no =>
    if l.all (fun p => decide (s f p ≤ 0)) then no.run s l
    else if l.all (fun p => decide (0 ≤ s f p)) then yes.run s l else none

theorem linear_add (u v : Form k) : linear (u+v) = linear u + linear v := by
  ext x
  simp [linear,add_mul,Finset.sum_add_distrib]

theorem linear_neg (u : Form k) : linear (-u) = -linear u := by
  ext x
  simp [linear]

theorem run_exact {s : Form k → P → ℤ} {v : P → Fin k → ℝ}
    (hs : ∀ f p, (s f p ≤ 0 ↔ linear f (v p) ≤ 0) ∧ (0 ≤ s f p ↔ 0 ≤ linear f (v p)))
    {x : Fin k → ℝ} (hx : Fresh x) {l : List P}
    {u : Fin k → P} (hu : ∀ i, u i ∈ l)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (he : x = ∑ i, w i • v (u i))
    {e : Expr k} {a : Form k} (ht : e.run s l = some a) : e.eval x = linear a x := by
  induction e generalizing a with
  | atom c =>
    simp [run] at ht
    rw [ht,eval]
  | add b c ih ih' =>
    cases hb : b.run s l with
    | none => simp [run,hb] at ht
    | some q =>
      cases hc : c.run s l with
      | none => simp [run,hb,hc] at ht
      | some r =>
        simp [run,hb,hc] at ht
        rw [eval,ih hb,ih' hc,← ht,linear_add,LinearMap.add_apply]
  | branch f yes no ih ih' =>
    rw [run] at ht
    rw [eval]
    split at ht
    · next h =>
      have hn : linear f x ≤ 0 := by
        rw [he,map_sum]
        refine sum_nonpos fun i _ => ?_
        rw [map_smul,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hw _) ((hs _ _).1.mp
          (of_decide_eq_true (List.all_eq_true.mp h _ (hu i))))
      simpa only [not_lt.mpr hn,↓reduceIte] using ih' ht
    · next h =>
      split at ht
      · next hh =>
        have hn : 0 ≤ linear f x := by
          rw [he,map_sum]
          refine sum_nonneg fun i _ => ?_
          rw [map_smul,smul_eq_mul]
          exact mul_nonneg (hw _) ((hs _ _).2.mp
            (of_decide_eq_true (List.all_eq_true.mp hh _ (hu i))))
        have hp : 0 < linear f x := by
          refine lt_of_le_of_ne hn (Ne.symm (hx _ ?_))
          simp only [List.all_eq_true,decide_eq_true_eq] at h
          push Not at h
          obtain ⟨p,_,hp⟩ := h
          exact ⟨v p,(lt_of_not_ge (mt (hs f p).1.mpr hp.not_ge)).ne'⟩
        simpa only [hp,↓reduceIte] using ih ht
      · contradiction

def accept (s : Form k → P → ℤ) (e : Expr k) (l : List P) (a : Form k) : Bool :=
  match e.run s l with
  | none => false
  | some b => decide (b = a)

theorem accept_iff {s : Form k → P → ℤ} {e : Expr k} {l : List P} {a : Form k} :
    accept s e l a = true ↔ e.run s l = some a := by
  cases he : e.run s l <;> simp [accept,he]

def cost (G : Grid k P) (s : Form k → P → ℤ) (a : Form k) (t : List P) :=
  G.fee (fun p => (s a p).natAbs) t

theorem sheet_bound [DecidableEq P] {G : Grid k P} {s : Form k → P → ℤ}
    (hs : ∀ f p, linear f (G.vertex p) = (s f p:ℝ) / G.den p)
    {b : Sheet P (Form k) (Form k)} {h : List (Form k)} {e : Expr k}
    (hb : b.valid s Neg.neg (accept s e) (fun _ => G.good) k h = true) :
    RatioBound (fun x => (Fresh x ∧ ∑ i, x i = 1) ∧ ∀ i ∈ h, 0 ≤ linear i x)
      (fun x => |e.eval x / 800| / ∏ j, x j) (scale^2) (b.price (cost G s) k) := by
  have ha (f p) : (s f p ≤ 0 ↔ linear f (G.vertex p) ≤ 0) ∧
      (0 ≤ s f p ↔ 0 ≤ linear f (G.vertex p)) := by
    have hp : (0:ℝ) < G.den p := by exact_mod_cast G.hpos p
    rw [hs,div_le_iff₀ hp,le_div_iff₀ hp]
    simp
  refine Sheet.cover (v := G.vertex) (fun i p hi =>
      lt_of_not_ge (mt (ha i p).1.mpr hi.not_ge)) (fun i p => (ha i p).1.mp)
    (fun i p hi => le_antisymm ((ha i p).1.mp hi.le) ((ha i p).2.mp hi.ge))
    (fun i x => by rw [linear_neg,LinearMap.neg_apply]) ?_ hb
  intro l a t hl hlt ht
  refine G.ratio_bound ht (fun _ hz => hz.2) ?_
  intro z hz u hu w hw he
  have hm (i) : u i ∈ l := hlt _ (by rw [← hu]; simp)
  have hr := run_exact ha hz.1 hm hw he (accept_iff.mp hl)
  rw [hr, he, map_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  rw [map_smul,smul_eq_mul,hs,abs_div,abs_mul,abs_of_nonneg (hw i),abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ G.den (u i)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 800)]
  simp only [Nat.cast_natAbs,Int.cast_abs]
  exact le_of_eq (by ring)

end Expr
end AdjacentPair.Shares.Cone
