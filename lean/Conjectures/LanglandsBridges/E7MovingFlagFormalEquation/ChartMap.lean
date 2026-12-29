import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs

noncomputable section
open scoped Classical
namespace EMF

private theorem cm_cons {A B : Type} {n : ℕ} (g : A → B) (x : A) (v : Fin n → A) :
    g ∘ Matrix.vecCons x v = Matrix.vecCons (g x) (g ∘ v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem cm_nil {A B : Type} (g : A → B) :
    g ∘ (![] : Fin 0 → A) = (![] : Fin 0 → B) := by
  funext i
  exact Fin.elim0 i

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem map_gl (x : T → A) : f ∘ gl x = gl (f ∘ x) := by
  simp only [gl, cm_cons, cm_nil, Function.comp_apply, map_neg, map_sub, map_mul, map_add]

theorem map_lineX (s : A) : f ∘ lineX s = lineX (f s) := by
  simp only [lineX, cm_cons, cm_nil, map_zero, map_neg, map_pow]

theorem map_lineN (s : A) : f ∘ lineN s = lineN (f s) := by
  simp only [lineN, cm_cons, cm_nil, map_zero, map_one, map_neg, map_pow]

theorem map_sliceX (w : J → A) : f ∘ sliceX w = sliceX (f ∘ w) := by
  simp only [sliceX, cm_cons, cm_nil, Function.comp_apply, map_zero, map_neg, map_add, map_sub]

theorem map_sliceY (w : J → A) : f ∘ sliceY w = sliceY (f ∘ w) := by
  simp only [sliceY, cm_cons, cm_nil, Function.comp_apply, map_zero]

theorem map_qpol (x y : T → A) : f ∘ qpol x y = qpol (f ∘ x) (f ∘ y) := by
  simp only [qpol, cm_cons, cm_nil, Function.comp_apply, map_neg, map_sub, map_mul, map_add]

theorem map_G (x : T → A) (q : H → A) :
    f ∘ Conic.G x q = Conic.G (f ∘ x) (f ∘ q) := by
  simp only [Conic.G, cm_cons, cm_nil, Function.comp_apply, map_neg, map_sub, map_add]

theorem map_qf (x : T → A) : f ∘ qf x = qf (f ∘ x) := by
  simp only [qf, cm_cons, cm_nil, Function.comp_apply, map_neg, map_sub, map_mul, map_add]

private theorem cm_pair (x y : T → A) : f (pair x y) = pair (f ∘ x) (f ∘ y) := by
  simp only [pair, map_sum, map_mul, Function.comp_apply]

theorem map_chartL (x y : T → A) : f (chartL x y) = chartL (f ∘ x) (f ∘ y) := by
  have hg (i : T) : f (gl x i) = gl (f ∘ x) i := congrFun (map_gl f x) i
  simp only [chartL, map_sum, map_mul, hg, Function.comp_apply]

theorem map_chartQ (l : L → A) (x y : T → A) :
    f (chartQ l x y) = chartQ (f ∘ l) (f ∘ x) (f ∘ y) := by
  have hq (v : T → A) (i : H) : f (qf v i) = qf (f ∘ v) i := congrFun (map_qf f v) i
  have hp (i : H) : f (qpol x (lb l) i) = qpol (f ∘ x) (lb (f ∘ l)) i :=
    congrFun (map_qpol f x (lb l)) i
  have hl : f ∘ lb l = lb (f ∘ l) := rfl
  simp only [chartQ, map_sum, map_mul, map_add, map_sub, cm_pair, hq, hp, hl, Function.comp_apply]

theorem map_chart (l : L → A) (x y : T → A) :
    f (chart l x y) = chart (f ∘ l) (f ∘ x) (f ∘ y) := by
  rw [chart, chart, map_add, map_chartL, map_chartQ]

theorem sliceX_scale (w : J → A) (z : A) :
    sliceX (fun i => z * w i) = fun i => z * sliceX w i := by
  change sliceX _ = (fun x : A => z * x) ∘ sliceX w
  simp only [sliceX, cm_cons, cm_nil, mul_zero, mul_neg, mul_add, mul_sub]

theorem sliceY_scale (w : J → A) (z : A) :
    sliceY (fun i => z * w i) = fun i => z * sliceY w i := by
  change sliceY _ = (fun x : A => z * x) ∘ sliceY w
  simp only [sliceY, cm_cons, cm_nil, mul_zero]

private theorem cm_pair_scale (x y : T → A) (z : A) :
    pair x (fun i => z * y i) = z * pair x y := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

private theorem cm_qf_scale (y : T → A) (z : A) :
    qf (fun i => z * y i) = fun i => z ^ 2 * qf y i := by
  have hm (u v : A) : z * u * (z * v) = z ^ 2 * (u * v) := by ring
  change qf _ = (fun x : A => z ^ 2 * x) ∘ qf y
  simp only [qf, cm_cons, cm_nil, mul_add, mul_sub, neg_mul, mul_neg, hm]

theorem chartQ_scale (l : L → A) (x y : T → A) (z : A) :
    chartQ l x (fun i => z * y i) = z ^ 2 * chartQ l x y := by
  simp only [chartQ, cm_pair_scale, cm_qf_scale]
  rw [mul_add (z ^ 2), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

end EMF
