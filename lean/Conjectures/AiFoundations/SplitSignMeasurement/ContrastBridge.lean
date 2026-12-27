import Conjectures.AiFoundations.SplitSignMeasurement.ContrastSplitting

/-!
若待拆边是唯一连接两侧的边，其余边允许在一侧平移整数。
此时旧图每个编号只有一类，新图可用一个整数列出全部类。
-/
noncomputable section
namespace ContrastBridge

open ContrastExchange ContrastHeights ContrastFrames ContrastTensor
open scoped Classical

variable {V C : Type} {m : ℕ} {a b : Fin m → V} {u v w : V}

structure Free (a b : Fin m → V) (u v : V) (d : V → ℤ) : Prop where
  same (i : Fin m) : d (b i) = d (a i)
  left : d u = 0
  right : d v = 1
  bit (j : V) : d j = 0 ∨ d j = 1

theorem cut_exists (old : Connected (put u a) (put v b)) (dis : ¬Connected a b) :
    ∃ d, Free a b u v d := by
  unfold Connected at dis
  push Not at dis
  obtain ⟨g,h,x,y,ne⟩ := dis
  have diff : g v ≠ g u := by
    intro e
    refine ne (old g ?_ x y)
    intro i
    cases i using Fin.cases with
    | zero => simpa [put] using e
    | succ j => simpa [put] using h j
  refine ⟨fun i => if g i = g v then 1 else 0,?_,?_,?_,?_⟩
  · intro i
    rw [h i]
  · exact ite_eq_right (Ne.symm diff)
  · exact ite_eq_left rfl
  · intro j
    split <;> simp

theorem new_connected (old : Connected (put u a) (put v b)) (w : V) :
    Connected (put w (put w a)) (put v (put u b)) := by
  intro g h
  apply old g
  intro i
  cases i using Fin.cases with
  | zero =>
    have e : g v = g w := by simpa [put] using h 0
    have f : g u = g w := by simpa [put] using h (Fin.succ 0)
    simpa [put] using e.trans f.symm
  | succ j => simpa [put] using h j.succ.succ

def move (g d : V → ℤ) (s : ℤ) : V → ℤ := fun i => g i+s*d i

variable {d : V → ℤ} {z : C → Row m}

theorem slide (cut : Free a b u v d) (g : V → ℤ) (s : ℤ) (x : Row m) :
    res a b x (move g d s) = res a b x g := by
  ext i
  simp only [res,move,cut.same i]
  ring

theorem old_frame (cut : Free a b u v d) (R : Frame a b z) :
    Frame (put u a) (put v b) (fun c => put 0 (z c)) := by
  constructor
  · intro x
    obtain ⟨c,g,h⟩ := R.cover (fun i => x i.succ)
    let s := g u-g v-x 0
    refine ⟨c,move g d s,?_⟩
    ext i
    cases i using Fin.cases with
    | zero => simp [put,res,move,s,cut.left,cut.right]; ring
    | succ j =>
      have e := congrFun (h.trans (slide cut g s _).symm) j
      simpa [put,res] using e
  · intro c e g h hg
    refine R.unique c e g h ?_
    ext i
    simpa [put,res] using congrFun hg i.succ

theorem new_frame (old : Connected (put u a) (put v b)) (cut : Free a b u v d)
    (R : Frame a b z) (w : V) :
    Frame (put w (put w a)) (put v (put u b))
      (fun c : C × ℤ => put c.2 (put c.2 (z c.1))) := by
  constructor
  · intro x
    obtain ⟨c,g,h⟩ := R.cover (fun i => x i.succ.succ)
    let s := x (Fin.succ 0)-x 0-(g v-g u)
    let f := move g d s
    let t := x (Fin.succ 0) + (f u-f w)
    refine ⟨(c,t),f,?_⟩
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [res,put,Fin.cons_zero,t,f,move,s,cut.left,cut.right]
      ring
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [put,res,t]
      | succ i =>
        have e := congrFun (h.trans (slide cut g s _).symm) i
        simpa [put,res,f] using e
  · rintro ⟨c,i⟩ ⟨e,j⟩ g h eq
    have r : res a b (z c) g = res a b (z e) h := by
      ext k
      simpa [put,res] using congrFun eq k.succ.succ
    have hce := R.unique c e g h r
    subst e
    have x := congrFun eq 0
    have y := congrFun eq (Fin.succ 0)
    simp [put,res] at x y
    have he : ∀ k, (g-h) (put v b k) = (g-h) (put u a k) := by
      intro k
      cases k using Fin.cases with
      | zero => simp [put]; omega
      | succ l =>
        have t := congrFun r l
        simp [res] at t
        simp [put]
        omega
    have ew := old _ he u w
    simp only [Pi.sub_apply] at ew
    exact Prod.ext rfl (show i = j by omega)

theorem bridge_cost (cut : Free a b u v d) (g : V → ℤ) (y : Row m) (w : V) :
    ∃ l : ℤ, ∀ t : ℤ, ∃ h : V → ℤ,
      loss (put w (put w a)) (put v (put u b)) (put t (put t y)) h =
      loss a b y g + gap l l t := by
  have fix (s : ℤ) : loss a b y (move g d s) = loss a b y g := by
    unfold loss
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [move,cut.same i]
    ring_nf
  rcases cut.bit w with hw|hw
  · refine ⟨g u-g w, fun t => ⟨move g d (t-(g v-g w)),?_⟩⟩
    rw [extended, extended, fix]
    simp only [move,cut.left,cut.right,hw,mul_zero,mul_one,gap,abs_eq_max_neg]
    omega
  · refine ⟨g v-g w, fun t => ⟨move g d (g u-g w-t),?_⟩⟩
    rw [extended, extended, fix]
    simp only [move,cut.left,cut.right,hw,mul_zero,mul_one,gap,abs_eq_max_neg]
    omega

end ContrastBridge
