import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal
import Mathlib.MeasureTheory.Function.Floor

section FileOrbitSlant

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory Matrix

def slant (j : ℝ) (x : Space) : Space := (x.1 - j • x.2,x.2)
def sloped (j : ℝ) (f : Signal) : Signal := fun x => f (slant j x)

lemma area_slant (j : ℝ) (x : Space) : area (slant j x) = area x := by
  simp only [slant,area,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma slant_cancel (j : ℝ) (x : Space) : slant (-j) (slant j x) = x := by
  simp [slant]

lemma slant_move (A : Node) (j : ℝ) (x : Space) :
    slant j (act A x) = act A (slant j x) := by
  simp [slant,act]
  constructor <;> ring

def slantEquiv (j : ℝ) : Space ≃ᵐ Space where
  toFun := slant j
  invFun := slant (-j)
  left_inv := slant_cancel j
  right_inv := by intro x; simpa using slant_cancel (-j) x
  measurable_toFun := by change Measurable (slant j); unfold slant;fun_prop
  measurable_invFun := by change Measurable (slant (-j));unfold slant;fun_prop

lemma slant_preserving (j : ℝ) : MeasurePreserving (slant j) (volume : Measure Space) volume := by
  have h : MeasurePreserving (fun x : Space => (x.1,x.2 - j • x.1)) (volume : Measure Space) volume :=
    MeasurePreserving.skew_product (g := fun x y : Col => y - j • x)
      (MeasurePreserving.id volume) (by fun_prop) (by
        filter_upwards with x
        simp only [sub_eq_add_neg]
        exact (measurePreserving_add_right (volume : Measure Col) (-(j • x))).map_eq)
  have hs : MeasurePreserving Prod.swap (volume : Measure Space) volume :=
    Measure.measurePreserving_swap
  exact hs.comp (h.comp hs)

lemma form_sloped (w : ℕ → ℝ) (j : ℝ) (f g : Signal) :
    form w (sloped j f) (sloped j g) = form w f g := by
  rw [form, form, ← (slant_preserving j).integral_comp' (f := slantEquiv j) (density w f g)]
  simp only [density,probe,sloped,slant_move,slantEquiv,MeasurableEquiv.coe_mk]
  rfl

lemma Seed.sloped {f : Signal} (h : Seed f) (j : ℝ) : Seed (Projective.sloped j f) := by
  obtain ⟨B,hb,hb'⟩ := h.box
  have h₀ : 0 ≤ |j| *B := mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨h.meas.comp (slantEquiv j).measurable,B+|j| *B,by linarith,?_⟩
  intro x hx
  obtain ⟨ha,hr,hm⟩ := hb' (slant j x) hx
  rw [area_slant] at ha
  refine ⟨ha,?_,hm.trans (by linarith)⟩
  intro i
  obtain ⟨h₁,h₂⟩ := hr i
  simp only [slant,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂
  refine ⟨?_,by linarith⟩
  have h₃ := abs_sub_abs_le_abs_sub (x.1 i) (j*x.2 i)
  rw [abs_mul] at h₃
  linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg j)]

lemma sloped_fold (q : ℕ) (j : ℝ) (f : Signal) :
    sloped j (fold q f) = fold q (sloped j f) := by
  funext x
  simp only [sloped,fold,foldTerm,slant_move]

lemma sloped_pull (A : Node) (j : ℝ) (f : Signal) :
    sloped j (pull A f) = pull A (sloped j f) := by
  funext x
  simp only [sloped,pull,slant_move]

def reverseFrame : Frame :=
  Matrix.SpecialLinearGroup.mk !![-1,0;0,-1] (by norm_num [det_fin_two])

lemma act_reverse (x : Space) : act (embed reverseFrame) x = -x := by
  ext i <;> fin_cases i <;>
    simp [reverseFrame,Matrix.mulVec,dotProduct, Fin.sum_univ_two]

def turned (f : Signal) : Signal := fun x => f (-x)

lemma turned_eq (f : Signal) : turned f = pull (embed reverseFrame) f := by
  funext x
  rw [pull,act_reverse];rfl

lemma Seed.turned {f : Signal} (h : Seed f) : Seed (Projective.turned f) := by
  rw [turned_eq]
  exact h.pull _

lemma fold_turned (q : ℕ) (f : Signal) : fold q (turned f) = fold q f := by
  rw [turned_eq,fold_left f (show lower q reverseFrame by simp [lower,reverseFrame])]

def cone (j u v : ℝ) : Prop :=
  0 < u ∧ (if j = 1 then 0 ≤ (u-j*v)*v else (u-j*v)*v < 0)

def retainSide (j : ℝ) (f : Signal) : Signal :=
  fun x => if cone j (x.1 1 + j*x.2 1) (x.2 1) then f x else 0

def pane (j : ℝ) (f : Signal) : Signal := sloped j (retainSide j (f+turned f))

lemma side_apply (j : ℝ) (f : Signal) (x : Space) :
    retainSide j f x = if 0 < x.1 1+j*x.2 1 ∧
      (if j = 1 then 0 ≤ x.1 1*x.2 1 else x.1 1*x.2 1 < 0) then f x else 0 := by
  simp [retainSide,cone]

lemma Seed.retainSide {f : Signal} (h : Seed f) (j : ℝ) : Seed (Projective.retainSide j f) := by
  obtain ⟨B,hB,ht⟩ := h.box
  refine ⟨?_, B,hB,?_⟩
  · simp_rw [funext (side_apply j f)]
    apply Measurable.ite _ h.meas measurable_const
    have hs : MeasurableSet {x : Space | 0 < x.1 1+j*x.2 1} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine hs.inter (s₂ := {x : Space | if j = 1 then 0 ≤ x.1 1*x.2 1 else x.1 1*x.2 1 < 0}) ?_
    by_cases e : j = 1
    · simp only [e,ite_true];exact measurableSet_le measurable_const (by fun_prop)
    simp only [e,ite_false];exact measurableSet_lt (by fun_prop) measurable_const
  intro x
  unfold Projective.retainSide
  split
  · exact ht x
  exact fun he => (he rfl).elim

lemma Seed.pane {f : Signal} (h : Seed f) (j : ℝ) : Seed (Projective.pane j f) :=
  ((h.add h.turned).retainSide j).sloped j

lemma pane_apply (j : ℝ) (f : Signal) (x : Space) :
    pane j f x = if cone j (x.1 1) (x.2 1) then f (slant j x) + f (-(slant j x)) else 0 := by
  simp only [pane,sloped,retainSide,Pi.add_apply,turned,slant,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,sub_add_cancel]

lemma side_pair (j : ℝ) (f : Signal) (x : Space) :
    (retainSide j f + turned (retainSide j (turned f))) x =
      if x.1 1+j*x.2 1 ≠ 0 ∧
        (if j = 1 then 0 ≤ x.1 1*x.2 1 else x.1 1*x.2 1 < 0) then f x else 0 := by
  simp only [Pi.add_apply,turned,side_apply,Prod.fst_neg,Prod.snd_neg,
    Pi.neg_apply,mul_neg,← neg_add, neg_neg,neg_pos]
  rcases lt_trichotomy (x.1 1+j*x.2 1) 0 with h|h|h
  · simp [h.ne,h,h.not_gt]
  · simp [h]
  simp [h.ne',h,h.not_gt]


lemma side_split {f : Signal} (h : Seed f) :
    f = (retainSide 1 f + turned (retainSide 1 (turned f))) +
      (retainSide (-1) f + turned (retainSide (-1) (turned f))) := by
  funext x
  rw [Pi.add_apply,side_pair,side_pair]
  by_cases hf : f x = 0
  · simp [hf]
  obtain ⟨_,_,ht⟩ := h.box
  have ha := (ht x hf).1
  have hn (hx : x.1 1 = 0) (hy : x.2 1 = 0) : False := by
    norm_num [area,hx,hy] at ha
  by_cases hs : 0 ≤ x.1 1*x.2 1
  · have he : x.1 1 + x.2 1 ≠ 0 := by
      intro he
      have h₁ : x.1 1 = 0 := by
        rw [show x.2 1 = -x.1 1 by linarith] at hs
        nlinarith [sq_nonneg (x.1 1)]
      exact hn h₁ (by linarith)
    norm_num [he,hs,hs.not_gt]
  have he : x.1 1 + -(x.2 1) ≠ 0 := by
    intro he
    rw [show x.2 1 = x.1 1 by linarith] at hs
    exact hs (mul_self_nonneg _)
  norm_num [hs,he,lt_of_not_ge hs]

lemma fold_unpane {f : Signal} (h : Seed f) (q : ℕ) (j : ℝ) :
    fold q (sloped (-j) (pane j f)) =
      fold q (retainSide j f + turned (retainSide j (turned f))) := by
  have he : sloped (-j) (pane j f) = retainSide j f + retainSide j (turned f) := by
    funext x
    have hc : slant j (slant (-j) x) = x := by simpa using slant_cancel (-j) x
    simp only [pane,sloped,hc,retainSide,Pi.add_apply]
    split <;> simp
  rw [he,fold_add _ (h.retainSide _) (h.turned.retainSide _),
    fold_add _ (h.retainSide _) (h.turned.retainSide _).turned,fold_turned]

theorem fold_panes {f : Signal} (h : Seed f) (q : ℕ) :
    fold q f = fold q (sloped (-1) (pane 1 f)) + fold q (sloped 1 (pane (-1) f)) := by
  have he := fold_unpane h q (-1)
  rw [neg_neg] at he
  rw [fold_unpane h,he,← fold_add _
    ((h.retainSide _).add (h.turned.retainSide _).turned)
    ((h.retainSide _).add (h.turned.retainSide _).turned),← side_split h]

lemma cone_scale {s : ℝ} (hs : 0 < s) (j u v : ℝ) :
    cone j (u/s) (v/s) ↔ cone j u v := by
  rw [cone,cone,div_pos_iff_of_pos_right hs,← mul_div_assoc j,← sub_div,div_mul_div_comm]
  split
  · rw [le_div_iff₀ (by positivity),zero_mul]
  rw [div_lt_iff₀ (by positivity),zero_mul]

lemma cone_abs {j u v : ℝ} (hj : |j| = 1) (h : cone j u v) :
    |u-j*v| + |v| = u := by
  have hn : 0 ≤ (u-j*v)*(j*v) := by
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hj : |j| = |(1:ℝ)|) with hj|hj
    · subst j;simpa using h.2
    subst j
    have ht := h.2
    norm_num at ht ⊢
    linarith
  have he : |u-j*v| * |v| = (u-j*v)*(j*v) := by
    have hm := abs_of_nonneg hn
    rwa [abs_mul,abs_mul j,hj,one_mul] at hm
  have he' : (|u-j*v| + |v|)^2 = u^2 := by
    rw [add_sq,mul_assoc (2:ℝ),he,sq_abs,sq_abs]
    have hk : j^2 = 1 := by rw [← sq_abs,hj,one_pow]
    linear_combination -(v^2)*hk
  exact (sq_eq_sq₀ (by positivity) h.1.le).mp he'

end
end AdjacentPair.Projective

end FileOrbitSlant

section FileOrbitCone

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {F : Spread} {s r L B W u μ θ j H U V z R : ℝ}

def portX (θ j H U V z : ℝ) := θ * (z*(U-j*V) + j*H/U)
def portY (θ H U V z : ℝ) := θ * (z*V - H/U)
def portZ (θ j U V v : ℝ) := -(U-j*V)/(θ*v)

def chart (F : Spread) (B W θ j u μ H U V z : ℝ) :=
  let v := portX θ j H U V z
  spreadLobe F B W u μ (portZ θ j U V v) H v (portY θ H U V z)

lemma port_det (hU : U ≠ 0) (θ j H V z : ℝ) :
    portX θ j H U V z * V - portY θ H U V z * (U-j*V) = θ*H := by
  unfold portX portY
  field_simp
  ring

lemma port_sum (θ j H U V z : ℝ) :
    portX θ j H U V z + j*portY θ H U V z = θ*z*U := by
  unfold portX portY
  ring

lemma swing_col (hL : L ≠ 0) (x : Space) :
    (act (swing L) x).1 0 = -x.1 1/L ∧
    (act (swing L) x).1 1 = L*x.1 0 ∧
    (act (swing L) x).2 1 = L*x.2 0 := by
  simp [swing_matrix hL,Matrix.mulVec,dotProduct, Fin.sum_univ_two,div_eq_mul_inv,mul_comm]

lemma port_inner (hr : 0 < r) (hs : 0 < s) {x : Space} (hx : 0 < x.1 1)
    (L j : ℝ) :
    portX (L/(r*s)) j (area x) (x.1 1/r) (x.2 1/r) (r^2*horiz x) =
      L * (slant j x).1 0 / s ∧
    portY (L/(r*s)) (area x) (x.1 1/r) (x.2 1/r) (r^2*horiz x) =
      L * (slant j x).2 0 / s := by
  simp only [portX,portY,horiz,area,slant,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> field_simp <;> ring


lemma chart_eq (hr : 0 < r) (hs : 0 < s) (hL : L ≠ 0) {x : Space}
    (hx : 0 < x.1 1) (hH : area x ∈ Set.Icc 1 3) (F : Spread) (B W j u μ : ℝ) :
    pull (swing L) (beam F s B W u μ 0) (slant j x) =
      chart F B W (L/(r*s)) j u μ (area x) (x.1 1/r) (x.2 1/r) (r^2*horiz x) := by
  obtain ⟨h₀,h₁,h₂⟩ := swing_col hL (slant j x)
  obtain ⟨he,he'⟩ := port_inner hr hs hx L j
  unfold horiz at he he'
  simp only [pull,beam,area_act,area_slant,ite_eq_left hH,horiz,h₀,h₁,h₂,sub_zero,chart,
    he,he']
  congr 1
  unfold portZ
  simp only [slant,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hz : x.1 0 - j*x.2 0 = 0
  · simp [hz]
  field_simp

lemma swing_neg (hL : L ≠ 0) (x : Space) :
    act (swing (-L)) x = act (swing L) (-x) := by
  ext i <;> fin_cases i <;>
    simp [swing_matrix hL,swing_matrix (neg_ne_zero.mpr hL), Matrix.mulVec,dotProduct,
      Fin.sum_univ_two]


def duet (F : Spread) (B W θ j u μ H U V z : ℝ) :=
  chart F B W θ j u μ H U V z + chart F B W (-θ) j u μ H U V z

lemma pane_chart (hr : 0 < r) (hs : 0 < s) (hL : L ≠ 0) (x : Space)
    (F : Spread) (B W j u μ : ℝ) :
    pane j (pull (swing L) (beam F s B W u μ 0)) x =
      if cone j (x.1 1/r) (x.2 1/r) ∧ area x ∈ Set.Icc 1 3 then
        duet F B W (L/(r*s)) j u μ (area x) (x.1 1/r) (x.2 1/r) (r^2*horiz x)
      else 0 := by
  rw [pane_apply,cone_scale hr]
  by_cases hc : cone j (x.1 1) (x.2 1)
  · simp only [hc,ite_true,true_and]
    have he : pull (swing L) (beam F s B W u μ 0) (-(slant j x)) =
        pull (swing (-L)) (beam F s B W u μ 0) (slant j x) := by rw [pull,pull,swing_neg hL]
    rw [he]
    by_cases hH : area x ∈ Set.Icc 1 3
    · rw [chart_eq hr hs hL hc.1 hH,chart_eq hr hs (neg_ne_zero.mpr hL) hc.1 hH,
        neg_div,ite_eq_left hH,duet]
    simp only [pull,beam,area_act,area_slant,hH,ite_false,add_zero]
  simp [hc]

structure FrameSize (R θ : ℝ) : Prop where
  base : 1 ≤ R
  lower : 1 ≤ R * |θ|
  upper : |θ| ≤ R

lemma FrameSize.pos (h : FrameSize R θ) : 0 < R := zero_lt_one.trans_le h.base

lemma FrameSize.ne (h : FrameSize R θ) : θ ≠ 0 := by
  intro e
  have := h.lower
  norm_num [e] at this

lemma FrameSize.neg (h : FrameSize R θ) : FrameSize R (-θ) :=
  ⟨h.base,by rw [abs_neg];exact h.lower,by rw [abs_neg];exact h.upper⟩

lemma port_lower {v w : ℝ} (hj : |j| = 1) (hc : cone j U V)
    (hH : H ∈ Set.Icc 1 3) (hv : v ∈ Set.Icc 1 2) (hw : w ∈ Set.Icc (1/16) 200)
    (he : v*V - w*(U-j*V) = θ*H) : |θ| ≤ 200*U := by
  have hm := le_mul_of_one_le_right (abs_nonneg θ) hH.1
  rw [← abs_of_pos (by linarith [hH.1] : 0 < H),← abs_mul,← he] at hm
  have hb := hm.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by linarith [hv.1] : 0 < v),
    abs_of_pos (by linarith [hw.1] : 0 < w)] at hb
  calc
    |θ| ≤ 200*|V| + 200*|U-j*V| := hb.trans (by
      gcongr;linarith [hv.2];exact hw.2)
    _ = 200*U := by linarith [cone_abs hj hc]

lemma port_upper {v w : ℝ} (hj : |j| = 1) (hc : cone j U V)
    (hH : H ∈ Set.Icc 1 3) (hv : v ∈ Set.Icc 1 2) (hw : w ∈ Set.Icc (1/16) 200)
    (he : v*V - w*(U-j*V) = θ*H) (ht : θ ≠ 0) (hw' : 1 ≤ W)
    (hδ : |portZ θ j U V v| ≤ 4*W) : U ≤ 1700*W*|θ| := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hw₀ : 0 < w := by linarith [hw.1]
  have hθ : 0 < |θ| := abs_pos.mpr ht
  have hW : 0 < W := by linarith
  rw [portZ,abs_div,abs_neg,abs_mul,abs_of_pos hv₀,div_le_iff₀ (by positivity)] at hδ
  have ht' : |U-j*V| ≤ 8*W*|θ| := hδ.trans (by
    calc
      _ ≤ 4*W*(|θ| *2) := by gcongr;exact hv.2
      _ = _ := by ring)
  have hb := abs_add_le (θ*H) (w*(U-j*V))
  rw [show θ*H + w*(U-j*V) = v*V by linarith, abs_mul,abs_mul,abs_mul,
    abs_of_pos hv₀,abs_of_pos hw₀,abs_of_pos (by linarith [hH.1] : 0 < H)] at hb
  have hz := (le_mul_of_one_le_left (abs_nonneg V) hv.1).trans hb
  have hz' : |V| ≤ |θ| *3 + 200*(8*W*|θ|) := hz.trans (by
    gcongr;exact hH.2;exact hw.2)
  linarith [cone_abs hj hc,mul_le_mul_of_nonneg_right hw' hθ.le]

def chartRadius (W R : ℝ) := 50000*W*R^2

lemma radius_le (hw : 1 ≤ W) (hr : 1 ≤ R) :
    1 ≤ chartRadius W R ∧ 200*R ≤ chartRadius W R ∧
    1700*W*R ≤ chartRadius W R ∧ 40400*R^2 ≤ chartRadius W R := by
  unfold chartRadius
  have hr' : 0 < R := by linarith
  have hw' : 0 < W := by linarith
  have h₁ : R ≤ R^2 := by nlinarith
  have h₂ := le_mul_of_one_le_left (sq_nonneg R) hw
  have h₃ := mul_le_mul_of_nonneg_left h₁ hw'.le
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma port_width (ht : FrameSize R θ) (hj : |j| = 1) (hc : cone j U V)
    (hH : H ∈ Set.Icc 1 3) (hv : portX θ j H U V z ∈ Set.Icc 1 2)
    (hw : portY θ H U V z ∈ Set.Icc (1/16) 200) :
    1 ≤ 200*R*U ∧ |z| ≤ 40400*R^2 := by
  have h₀ := port_lower hj hc hH hv hw (port_det hc.1.ne' θ j H V z)
  have hR := ht.pos
  have hU := hc.1
  have hu : 1 ≤ 200*R*U := by linarith [ht.lower,mul_le_mul_of_nonneg_left h₀ hR.le]
  have hz := abs_add_le (portX θ j H U V z) (j*portY θ H U V z)
  rw [port_sum,abs_mul,abs_mul,abs_mul,hj,abs_of_pos hU,
    abs_of_pos (by linarith [hv.1] : 0 < portX θ j H U V z),
    abs_of_pos (by linarith [hw.1] : 0 < portY θ H U V z)] at hz
  refine ⟨hu,?_⟩
  calc
    |z| ≤ |z| * ((R * |θ|) * (200*R*U)) :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ht.lower hu)
    _ = (|θ| * |z| * U) * (200*R^2) := by ring
    _ ≤ 202 * (200*R^2) := by gcongr; linarith [hv.2,hw.2]
    _ = _ := by ring

def chartBox (A j H U V : ℝ) :=
  cone j U V ∧ H ∈ Set.Icc 1 3 ∧ 1 ≤ A*U ∧ U ≤ A ∧ |V| ≤ A

lemma CompactSpread.chart_box (h : CompactSpread F) (ht : FrameSize R θ)
    (hj : |j| = 1) (hc : cone j U V) (hH : H ∈ Set.Icc 1 3)
    (hb : 0 < B) (hw : 1 ≤ W) (hm : 1 ≤ μ)
    (hn : chart F B W θ j u μ H U V z ≠ 0) :
    chartBox (chartRadius W R) j H U V ∧ |z| ≤ chartRadius W R := by
  unfold chart at hn
  obtain ⟨hv,hw'⟩ := h.lobe hn
  have hδ := CompactSpread.distance hb (zero_lt_one.trans_le hw) hm hn
  obtain ⟨hu,hz⟩ := port_width ht hj hc hH hv hw'
  have hu' := port_upper hj hc hH hv hw' (port_det hc.1.ne' θ j H V z) ht.ne hw hδ
  obtain ⟨_,h₁,h₂,h₃⟩ := radius_le hw ht.base
  have hW : 0 < W := by linarith
  have hU := hu'.trans ((mul_le_mul_of_nonneg_left ht.upper (by positivity : 0 ≤ 1700*W)).trans h₂)
  refine ⟨⟨hc,hH,hu.trans (mul_le_mul_of_nonneg_right h₁ hc.1.le),hU,?_⟩,hz.trans h₃⟩
  linarith [cone_abs hj hc,abs_nonneg (U-j*V)]

lemma CompactSpread.duet_box (h : CompactSpread F) (ht : FrameSize R θ)
    (hj : |j| = 1) (hc : cone j U V) (hH : H ∈ Set.Icc 1 3)
    (hb : 0 < B) (hw : 1 ≤ W) (hm : 1 ≤ μ)
    (hn : duet F B W θ j u μ H U V z ≠ 0) :
    chartBox (chartRadius W R) j H U V ∧ |z| ≤ chartRadius W R := by
  unfold duet at hn
  by_cases hz : chart F B W θ j u μ H U V z = 0
  · rw [hz,zero_add] at hn
    exact h.chart_box ht.neg hj hc hH hb hw hm hn
  exact h.chart_box ht hj hc hH hb hw hm hz


def safeChart (F : Spread) (B W A θ j u μ H U V z : ℝ) :=
  let d := A * safeInv (A*U)
  let v := θ * (z*(U-j*V) + j*H*d)
  let w := θ * (z*V - H*d)
  let t := -(U-j*V) * (A * safeInv (A*θ)) * safeInv v
  spreadLobe F B W u μ t H v w

def safeDuet (F : Spread) (B W A θ j u μ H U V z : ℝ) :=
  safeChart F B W A θ j u μ H U V z + safeChart F B W A (-θ) j u μ H U V z

lemma CompactSpread.chart_safe {A : ℝ} (h : CompactSpread F) (ht : FrameSize R θ)
    (ha : R ≤ A) (hc : chartBox A j H U V) (u μ z : ℝ) :
    safeChart F B W A θ j u μ H U V z = chart F B W θ j u μ H U V z := by
  have hA : 0 < A := ht.pos.trans_le ha
  have hU := hc.1.1
  have hθ : 1 ≤ A * |θ| := ht.lower.trans (by gcongr)
  have h₁ : A * safeInv (A*U) = U⁻¹ := by
    rw [safeInv_eq (by rw [abs_of_pos (by positivity)]; linarith [hc.2.2.1])]
    field_simp
  have h₂ : A * safeInv (A*θ) = θ⁻¹ := by
    rw [safeInv_eq (by rw [abs_mul,abs_of_pos hA];linarith)]
    have := ht.ne
    field_simp
  simp only [safeChart,chart,h₁,h₂,← div_eq_mul_inv (j*H) U,← div_eq_mul_inv H U,
    ← portX.eq_def,← portY.eq_def]
  by_cases hv : 1/4 ≤ |portX θ j H U V z|
  · rw [safeInv_eq hv,portZ,div_mul_eq_div_div,div_eq_mul_inv,div_eq_mul_inv]
  have hn (t : ℝ) : spreadLobe F B W u μ t H (portX θ j H U V z) (portY θ H U V z) = 0 := by
    by_contra hz
    linarith [(h.lobe hz).1.1,le_abs_self (portX θ j H U V z)]
  rw [hn,hn]

lemma CompactSpread.duet_safe {A : ℝ} (h : CompactSpread F) (ht : FrameSize R θ)
    (ha : R ≤ A) (hc : chartBox A j H U V) (u μ z : ℝ) :
    safeDuet F B W A θ j u μ H U V z = duet F B W θ j u μ H U V z := by
  rw [safeDuet,duet,h.chart_safe ht ha hc,h.chart_safe ht.neg ha hc]

end
end AdjacentPair.Projective

end FileOrbitCone

section FileOrbitSheet

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {k : ℕ} {A B W a j Y D x : ℝ} {F : Spread}

structure Sheet where
  field : Spread
  length : ℝ
  cutoff : ℝ
  width : ℝ
  slope : ℝ
  factor : ℝ

def Sheet.face (p : Sheet) (u μ η H U V z : ℝ) :=
  safeChart p.field p.length p.cutoff p.width (p.factor*η) p.slope u μ H U V z

def Sheet.surface (p : Sheet) (u μ η H U V z : ℝ) :=
  safeDuet p.field p.length p.cutoff p.width (p.factor*η) p.slope u μ H U V z

def Sheet.other (p : Sheet) := {p with factor := -p.factor}

lemma Sheet.both (p : Sheet) (u μ η H U V z : ℝ) :
    p.surface u μ η H U V z = p.face u μ η H U V z + p.other.face u μ η H U V z := by
  simp [surface,face,safeDuet,other]

abbrev Fabric := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

def FabricJet (k : ℕ) (G : Fabric) (a D : ℝ) :=
  ∀ {x : ℝ} {u μ η H U V z : ℝ → ℝ}, Jet k u x a → Jet k μ x a → Jet k η x a →
    Jet k H x a → Jet k U x a → Jet k V x a → Jet k z x a →
    Jet k (fun t => G (u t) (μ t) (η t) (H t) (U t) (V t) (z t)) x D

structure SheetSize (p : Sheet) (a : ℝ) : Prop where
  large : 1 ≤ a
  width : |p.width| ≤ a
  slope : |p.slope| ≤ a
  factor : |p.factor| ≤ a

lemma SheetSize.other {p : Sheet} (h : SheetSize p a) : SheetSize p.other a :=
  ⟨h.large,h.width,h.slope,by simpa [Sheet.other] using h.factor⟩

lemma Jet.neg_real {f : ℝ → ℝ} (h : Jet k f x a) :
    Jet k (fun t => -(f t)) x a := by
  simpa using h.const_mul (show ‖(-1:ℝ)‖ ≤ 1 by simp)

def SheetInput (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {a D : ℝ} {p : Sheet}, SheetSize p a →
    LobeJet k p.field p.length p.cutoff (C a) D →
    FabricJet k p.face a D


lemma fee_four {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a+b+c+d ∧ b ≤ a+b+c+d ∧ c ≤ a+b+c+d ∧ d ≤ a+b+c+d :=
  ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sheet_input (k : ℕ) : ∃ C, Fee C ∧ (∀ a, 1 ≤ a → a ≤ C a) ∧ SheetInput k C := by
  obtain ⟨L,hL,hL'⟩ := jet_safeInv k
  have h₁ := fee_id.mul fee_id
  have h₂ := fee_id.mul (fee_chain k (fee_const hL) h₁)
  have h₃ := fee_id.add h₁
  have h₄ := fee_mul k h₁ ((fee_mul k fee_id h₃).add (fee_mul k h₁ h₂))
  have h₅ := fee_mul k h₁ ((fee_product k).add (fee_mul k fee_id h₂))
  have h₆ := fee_id.mul (fee_chain k (fee_const hL) (fee_id.mul h₁))
  have h₇ := fee_mul k (fee_mul k h₃ h₆) (fee_chain k (fee_const hL) h₄)
  refine ⟨_,((fee_id.add h₄).add h₅).add h₇,?_,?_⟩
  · intro a ha
    exact (fee_four ha (h₄.one ha) (h₅.one ha) (h₇.one ha)).1
  intro a D p h hF x u μ η H U V z hu hμ hη hH hU hV hz
  have ha := h.large
  have hw : ‖p.width‖ ≤ a := h.width
  have hj : ‖p.slope‖ ≤ a := h.slope
  have ht := hη.const_mul (show ‖p.factor‖ ≤ a from h.factor)
  have hd := ((hL' _).comp (hU.const_mul hw) (h₁.one ha)).const_mul hw
  have hb := hU.sub (hV.const_mul hj)
  have hv := ht.mul ((hz.mul hb).add ((hH.const_mul hj).mul hd))
  have hw' := ht.mul ((hz.mul hV).sub (hH.mul hd))
  have h₈ := ((hL' _).comp (ht.const_mul hw) ((fee_id.mul h₁).one ha)).const_mul hw
  have hδ := (hb.neg_real.mul h₈).mul ((hL' _).comp hv (h₄.one ha))
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := fee_four ha (h₄.one ha) (h₅.one ha) (h₇.one ha)
  exact hF (hu.raise ha₀) (hμ.raise ha₀) (hδ.raise ha₃) (hH.raise ha₀)
    (hv.raise ha₁) (hw'.raise ha₂)


def Woven (k : ℕ) (a : ℝ) (F : Spread) :=
  ∃ T τ ν w₁ w₂ ψ p t b, RowBox T τ ν ∧ Cut k a w₁ ∧ Cut k a w₂ ∧
    (∀ z, Jet k ψ z a) ∧ |p| ≤ a ∧ |t| ≤ a ∧ |b| ≤ a ∧ F = spread T τ ν w₁ w₂ ψ p t b

lemma Woven.compact (h : Woven k a F) : CompactSpread F := by
  obtain ⟨_,_,_,_,_,_,p,t,b,hh,h₁,h₂,hψ,_,_,_,rfl⟩ := h
  exact compact_spread hh h₁ h₂ (hψ 0).smooth.continuous p t b

lemma Cut.raise {w : ℝ → ℂ} (h : Cut k a w) (ha : a ≤ A) : Cut k A w :=
  ⟨fun y => (h.jet y).raise ha,h.off⟩

lemma Woven.spread {C : ℝ → ℝ} (h : Woven k a F) (hC : SpreadFee k C)
    (hA : 1 ≤ A) (ha : a ≤ A) : SpreadJet k F A (C A) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,h₁,h₂,hψ,hp,ht,hb,rfl⟩ := h
  exact hC hh (h₁.raise ha) (h₂.raise ha) (fun z => (hψ z).raise ha) hA
    (hp.trans ha) (ht.trans ha) (hb.trans ha)

def SheetFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {p : Sheet} {a : ℝ}, 16 ≤ a → SheetSize p a → Woven k a p.field →
    1/8 ≤ p.length → 1 ≤ p.cutoff → FabricJet k p.surface a (C a)

theorem sheet_fee (k : ℕ) : ∃ C, Fee C ∧ SheetFee k C := by
  obtain ⟨P,hP,hP'⟩ := spread_fee k
  obtain ⟨Q,hQ,hQ'⟩ := lobe_fee k hP
  obtain ⟨T,hT,ht,ht'⟩ := sheet_input k
  have h := hQ.compose hT
  refine ⟨_,h.add h,?_⟩
  intro p a ha hp hw hb hc x u μ η H U V z hu hμ hη hH hU hV hz
  have h₁ := ht _ hp.large
  have h₂ : LobeJet k p.field p.length p.cutoff (T a) (Q (T a)) := hQ' hb hc (ha.trans h₁) (hw.spread hP' (hT.one hp.large) h₁)
  simp_rw [Sheet.both]
  exact (ht' hp h₂ hu hμ hη hH hU hV hz).add
    (ht' hp.other h₂ hu hμ hη hH hU hV hz)


variable {p : Sheet} {u μ η H U V z R : ℝ}

structure Sheet.Valid (p : Sheet) (u μ η : ℝ) : Prop where
  compact : CompactSpread p.field
  length : 0 < p.length
  cutoff : 1 ≤ p.cutoff
  ratio : 1 ≤ μ
  slope : |p.slope| = 1
  size : ∃ R, FrameSize R (p.factor*η) ∧ chartRadius p.cutoff R ≤ p.width

lemma Sheet.Valid.wide (h : p.Valid u μ η) : 1 ≤ p.width := by
  obtain ⟨_,ht,hh⟩ := h.size
  exact (radius_le h.cutoff ht.base).1.trans hh

lemma chartBox.raise (hc : chartBox A j H U V) (he : A ≤ a) :
    chartBox a j H U V :=
  ⟨hc.1,hc.2.1,hc.2.2.1.trans (mul_le_mul_of_nonneg_right he hc.1.1.le),
    hc.2.2.2.1.trans he,hc.2.2.2.2.trans he⟩

lemma Sheet.Valid.box (h : p.Valid u μ η) (hc : cone p.slope U V) (hH : H ∈ Set.Icc 1 3)
    (hn : duet p.field p.length p.cutoff (p.factor*η) p.slope u μ H U V z ≠ 0) :
    chartBox p.width p.slope H U V ∧ |z| ≤ p.width := by
  obtain ⟨_,ht,hh⟩ := h.size
  obtain ⟨hb,hz⟩ := h.compact.duet_box ht h.slope hc hH h.length h.cutoff h.ratio hn
  exact ⟨hb.raise hh,hz.trans hh⟩

lemma Sheet.Valid.surface_eq (h : p.Valid u μ η)
    (hc : chartBox p.width p.slope H U V) (z : ℝ) :
    p.surface u μ η H U V z = duet p.field p.length p.cutoff (p.factor*η) p.slope u μ H U V z := by
  obtain ⟨_,ht,hh⟩ := h.size
  exact h.compact.duet_safe ht (by linarith [(radius_le h.cutoff ht.base).2.1,ht.base])
    hc u μ z

lemma Sheet.Valid.off (h : p.Valid u μ η) (hc : chartBox p.width p.slope H U V)
    (z : ℝ) (hz : p.width < |z|) : p.surface u μ η H U V z = 0 := by
  rw [h.surface_eq hc]
  by_contra hn
  exact hz.not_ge (h.box hc.1 hc.2.1 hn).2

def Room3 (R x y z : ℝ) := |x| ≤ R ∧ |y| ≤ R ∧ |z| ≤ R

lemma Room3.raise (h : Room3 R u μ η) (hh : R ≤ a) :
    Room3 a u μ η := ⟨h.1.trans hh,h.2.1.trans hh,h.2.2.trans hh⟩

lemma chartBox.room (h : chartBox A j H U V) (ha : 3 ≤ R) (ha' : A ≤ R) :
    Room3 R H U V := by
  refine ⟨?_,?_,h.2.2.2.2.trans ha'⟩
  · rw [abs_of_pos (zero_lt_one.trans_le h.2.1.1)]
    exact h.2.1.2.trans ha
  rw [abs_of_pos h.1.1]
  exact h.2.2.2.1.trans ha'

lemma FabricJet.line {G : Fabric} (h : FabricJet k G a D) (ha : 1 ≤ a)
    (hu : Room3 a u μ η) (hv : Room3 a H U V) (hz : |z| ≤ a) :
    Jet k (G u μ η H U V) z D :=
  h (jet_const _ _ hu.1) (jet_const _ _ hu.2.1) (jet_const _ _ hu.2.2)
    (jet_const _ _ hv.1) (jet_const _ _ hv.2.1) (jet_const _ _ hv.2.2) (jet_id _ hz ha)

lemma Sheet.Valid.line (h : p.Valid u μ η) (hc : chartBox p.width p.slope H U V)
    (hf : FabricJet k p.surface a D) (ha : 1 ≤ a) (hx : p.width ≤ a)
    (hu : Room3 a u μ η) (hv : Room3 a H U V) (z : ℝ) :
    Jet k (p.surface u μ η H U V) z D := by
  have he := hf.line ha hu hv (show |(0:ℝ)| ≤ a by rw [abs_zero];linarith)
  rcases le_or_gt |z| a with hz|hz
  · exact hf.line ha hu hv hz
  refine (jet_const k z (a := (0:ℂ)) (by rw [norm_zero];exact he.cost)).congr he.smooth ?_
  filter_upwards [(isOpen_lt (continuous_const (y := p.width)) continuous_abs).mem_nhds
    (show z ∈ {t : ℝ | p.width < |t|} from hx.trans_lt hz)] with t ht using (h.off hc t ht).symm

lemma FabricJet.first {G : Fabric} (h : FabricJet k G a D) (ha : 1 ≤ a) (hr : R ≤ a)
    (hv : Room3 a H U V) (hz : |z| ≤ a) :
    TripleJet k R D (fun x y t => G x y t H U V z) := by
  intro x y t hx hy ht
  have hx' := hx.trans hr
  have hy' := hy.trans hr
  have ht' := ht.trans hr
  have hf {b : ℝ} {f g d : ℝ → ℝ} (h₁ : Jet k f b a) (h₂ : Jet k g b a)
      (h₃ : Jet k d b a) :=
    h h₁ h₂ h₃ (jet_const _ _ hv.1) (jet_const _ _ hv.2.1)
      (jet_const _ _ hv.2.2) (jet_const _ _ hz)
  exact ⟨hf (jet_id _ hx' ha) (jet_const _ _ hy') (jet_const _ _ ht'),
    hf (jet_const _ _ hx') (jet_id _ hy' ha) (jet_const _ _ ht'),
    hf (jet_const _ _ hx') (jet_const _ _ hy') (jet_id _ ht' ha)⟩

lemma FabricJet.last {G : Fabric} (h : FabricJet k G a D) (ha : 1 ≤ a) (hr : R ≤ a)
    (hu : Room3 a u μ η) (hz : |z| ≤ a) :
    TripleJet k R D (fun x y t => G u μ η x y t z) := by
  intro x y t hx hy ht
  have hx' := hx.trans hr
  have hy' := hy.trans hr
  have ht' := ht.trans hr
  have hf {b : ℝ} {f g d : ℝ → ℝ} (h₁ : Jet k f b a) (h₂ : Jet k g b a)
      (h₃ : Jet k d b a) :=
    h (jet_const _ _ hu.1) (jet_const _ _ hu.2.1) (jet_const _ _ hu.2.2)
      h₁ h₂ h₃ (jet_const _ _ hz)
  exact ⟨hf (jet_id _ hx' ha) (jet_const _ _ hy') (jet_const _ _ ht'),
    hf (jet_const _ _ hx') (jet_id _ hy' ha) (jet_const _ _ ht'),
    hf (jet_const _ _ hx') (jet_const _ _ hy') (jet_id _ ht' ha)⟩


variable {g : Rule} {ε : ℝ} {G : Fabric}

abbrev SixKey := TripleKey × TripleKey

def Rule.sixes (g : Rule) := g.triples ×ˢ g.triples

def Rule.sample6 (g : Rule) (G : Fabric) (i : SixKey) (z : ℝ) :=
  G (g.loc i.1.1) (g.loc i.1.2.1) (g.loc i.1.2.2)
    (g.loc i.2.1) (g.loc i.2.2.1) (g.loc i.2.2.2) z

def Rule.series (g : Rule) (G : Fabric) (u μ η H U V z : ℝ) :=
  ∑ i ∈ g.sixes, g.weight3 i.1 u μ η * (g.weight3 i.2 H U V * g.sample6 G i z)

def tripleError (A ε : ℝ) := A^2*(A^2*ε+ε)+ε

def sixError (A ε : ℝ) := A^3*(A^3*tripleError A ε) + tripleError A ε

lemma Accurate.card6 (h : Accurate g R A ε k D) : (g.sixes.card:ℝ) ≤ A^6 := by
  have hA := h.large
  rw [Rule.sixes,card_product,Nat.cast_mul,show A^6 = A^3 * A^3 by ring]
  exact mul_le_mul h.card3 h.card3 (by positivity) (by positivity)

lemma Accurate.loc3 (h : Accurate g R A ε k D) {i : TripleKey}
    (hi : i ∈ g.triples) :
    Room3 (R+1) (g.loc i.1) (g.loc i.2.1) (g.loc i.2.2) := by
  simp only [Rule.triples,mem_product] at hi
  exact ⟨h.loc _ hi.1,h.loc _ hi.2.1,h.loc _ hi.2.2⟩

lemma Accurate.sample6 (h : Accurate g R A ε k D)
    (hf : FabricJet k G a D) (hr : R+1 ≤ a)
    {i : SixKey} (hi : i ∈ g.sixes) (hz : |z| ≤ a) :
    ‖g.sample6 G i z‖ ≤ D :=
  (hf.line (by linarith [h.wide]) ((h.loc3 (mem_product.mp hi).1).raise hr)
    ((h.loc3 (mem_product.mp hi).2).raise hr) hz).value

theorem Accurate.approx6 (h : Accurate g R A ε k D)
    (hf : FabricJet k G a D) (hr : R+1 ≤ a)
    (hu : Room3 R u μ η) (hv : Room3 R H U V) (hz : |z| ≤ a) :
    ‖g.series G u μ η H U V z - G u μ η H U V z‖ ≤ sixError A ε := by
  have ha : 1 ≤ a := by linarith [h.wide]
  have h₀ := h.approx3 (hf.first ha hr (hv.raise (by linarith)) hz) hu.1 hu.2.1 hu.2.2
  rw [← dist_eq_norm] at h₀ ⊢
  apply (dist_triangle _ _ _).trans (add_le_add _ h₀)
  rw [dist_eq_norm]
  have he := h.pos
  have hA := h.large
  simp only [Rule.series,Rule.sixes,sum_product,← mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (A^3*tripleError A ε) ?_).trans
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.card3 (by unfold tripleError;positivity)
  intro i hi
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (h.bound3 hi _ _ _) (h.approx3 (hf.last ha hr ((h.loc3 hi).raise hr) hz)
    hv.1 hv.2.1 hv.2.2) (norm_nonneg _) (by positivity)

end
end AdjacentPair.Projective

end FileOrbitSheet

section FileOrbitGrating

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

variable {q : ℕ} {N : ℕ} {A L K W D : ℝ} {f : ℝ → ℂ}

def grating (K : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  ∑' j : ℤ, f (K*(y+j))

def harp (q : ℕ) (A K : ℝ) (f : ℝ → ℂ) (y : ℝ) (i : ℤ) :=
  (q:ℂ)⁻¹ * wave (i*y) * Trunc.eval A (q/K) (i/q) f

lemma grid_point [NeZero q] (hA : 0 ≤ A) (hK : 0 < K)
    (ho : ∀ x, A < |x| → f x = 0) (a : ℤ) :
    grating K f (a/(q:ℝ)) =
      ∑ n ∈ band (A*(q/K)), if (q:ℤ) ∣ n-a then f (n/(q/K)) else 0 := by
  have hq₀ := NeZero.pos q
  have hq : (0:ℝ) < q := by positivity
  let g := fun n : ℤ => if (q:ℤ) ∣ n-a then f (n/(q/K)) else 0
  have hg (n : ℤ) (hn : n ∉ band (A*(q/K))) : g n = 0 := by
    have h : A < |(n:ℝ)/(q/K)| := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)/K),lt_div_iff₀ (by positivity)]
      exact lt_of_not_ge fun hh => hn ((mem_band (by positivity)).mpr hh)
    simp [g,ho _ h]
  change _ = ∑ n ∈ band (A*(q/K)), g n
  rw [← show (∑' n : ℤ, g n) = _ from tsum_eq_sum hg]
  have hh : Function.Injective (fun j : ℤ => a+q*j) := by
    intro j j' hj
    have hn : (q:ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hn (add_left_cancel hj)
  rw [← hh.tsum_eq]
  · apply tsum_congr
    intro j
    rw [show K * ((a:ℝ)/q + j) = ((a+(q:ℤ)*j:ℤ):ℝ)/(q/K) by push_cast;field_simp]
    simp [g]
  intro n hn
  by_cases hd : (q:ℤ) ∣ n-a
  · obtain ⟨z,hz⟩ := hd
    exact ⟨z,by dsimp;linarith⟩
  exact (hn (by simp [g,hd])).elim


lemma grid_fourier [NeZero q] (hA : 0 ≤ A) (hK : 0 < K)
    (ho : ∀ x, A < |x| → f x = 0) (a : ℤ) :
    grating K f (a/(q:ℝ)) = ∑ i ∈ Long.centered q, harp q A K f (a/q) i := by
  have hq₀ := NeZero.pos q
  rw [grid_point hA hK ho]
  simp only [harp,Trunc.eval,mul_sum]
  rw [sum_comm (s := Long.centered q)]
  apply sum_congr rfl
  intro n hn
  have he : (∑ i ∈ Long.centered q, (q:ℂ)⁻¹ * wave (i*(a/(q:ℝ))) *
      (f (n/(q/K)) * wave (-(n:ℝ)*(i/(q:ℝ))))) =
      (q:ℂ)⁻¹ * f (n/(q/K)) * (∑ i ∈ Long.centered q, wave (((a-n:ℤ):ℝ)*i/q)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_sub,show ((a:ℝ)-n)*i/q = i*(a/(q:ℝ)) + -(n:ℝ)*(i/(q:ℝ)) by ring,wave_add]
    ring
  rw [he,Long.sum_wave]
  simp only [show ((q:ℤ) ∣ n-a) ↔ ((q:ℤ) ∣ a-n) by rw [← dvd_neg,neg_sub]]
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq₀.ne'
  split
  · field_simp
  simp

lemma grating_shift [NeZero q] (hA : 1 ≤ A) (hK : 0 < K) (hq : K ≤ q)
    (ho : ∀ x, A < |x| → f x = 0) (y : ℝ) :
    ∃ t : ℝ, |t| ≤ 1/q ∧
      grating K f y = ∑ i ∈ Long.centered q, harp q (A+1) K (fun x => f (x+K*t)) (y-t) i := by
  have hq' : 0 < (q:ℝ) := hK.trans_le hq
  obtain ⟨a,ha⟩ := nearest_int (y*q)
  let t := y - a/(q:ℝ)
  have ht : |t| ≤ 1/q := by
    unfold t
    rw [sub_div' hq'.ne',abs_div,abs_of_pos hq']
    gcongr; linarith
  refine ⟨t,ht,?_⟩
  have h₀ : |K*t| ≤ 1 := by
    rw [abs_mul,abs_of_pos hK]
    exact (mul_le_mul_of_nonneg_left ht hK.le).trans (by field_simp;exact hq)
  have ho' (x : ℝ) (hx : A+1 < |x|) : f (x+K*t) = 0 :=
    ho _ (by linarith [abs_sub_abs_le_abs_sub x (-(K*t)),abs_neg (K*t),
      show |x - -(K*t)| = |x+K*t| by rw [sub_neg_eq_add]])
  rw [show y-t = a/(q:ℝ) by dsimp [t];ring,
    ← grid_fourier (show 0 ≤ A+1 by linarith) hK (f := fun x => f (x+K*t)) ho']
  apply tsum_congr
  intro j
  dsimp [t]
  congr 1
  ring

lemma Jet.translate (h : ∀ y, Jet N f y D) (t x : ℝ) :
    Jet N (fun z => f (z+t)) x D := by
  have hf := (h 0).smooth
  refine ⟨by fun_prop,fun j hj => ?_⟩
  rw [iteratedDeriv_comp_add_const]
  exact (h _).bound j hj

lemma Jet.uniform_diff (h : ∀ y, Jet N f y D) (hn : 1 ≤ N) (x y : ℝ) :
    ‖f y - f x‖ ≤ D * |y-x| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => ((h x).lower hn).smooth.differentiable (by norm_num) x)
    (fun x _ => by simpa only [iteratedDeriv_one] using (h x).bound 1 hn)
    (convex_univ (𝕜 := ℝ)) (Set.mem_univ x) (Set.mem_univ y)

def wavePrice := Classical.choose (jet_wave 1)

lemma wavePrice_large : 1 ≤ wavePrice := (Classical.choose_spec (jet_wave 1)).1

lemma wave_lip (x y : ℝ) : ‖wave x - wave y‖ ≤ wavePrice * |x-y| :=
  Jet.uniform_diff (Classical.choose_spec (jet_wave 1)).2 le_rfl _ _


def harpTail (N q : ℕ) (A K W D : ℝ) :=
  (2 * (A*(q/K)+N) + 1) * D * (W⁻¹)^N

lemma harp_decay {i : ℤ} (hK : 0 < K) (hw : 0 < W) (hA : 0 ≤ A)
    (hf : ∀ x, Jet N f x D) (ho : ∀ x, A < |x| → f x = 0)
    (hi : i ∈ Long.centered q) (hi' : i ∉ band (K*W)) (y : ℝ) :
    ‖harp q A K f y i‖ ≤ (q:ℝ)⁻¹ * harpTail N q A K W D := by
  have hi₁ : K*W < |(i:ℝ)| := lt_of_not_ge fun hh => hi' ((mem_band (by positivity)).mpr hh)
  have hi₂ : 2*|(i:ℝ)| ≤ q := by exact_mod_cast centered_size hi
  have hi₀ : 0 < |(i:ℝ)| := lt_trans (by positivity) hi₁
  have hq : (0:ℝ) < q := by linarith
  have ht : 0 < |(i:ℝ)/q| := by rw [abs_div];positivity
  have ht' : |(i:ℝ)/q| ≤ 1/2 := by rw [abs_div,abs_of_pos hq,div_le_iff₀ hq];linarith
  have he : 1/((q/K)*|(i:ℝ)/q|) ≤ W⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hw,abs_div,abs_of_pos hq]
    field_simp
    linarith
  have hD := (hf 0).cost
  rw [harp,norm_mul,norm_mul,wave_norm,mul_one,norm_inv,Complex.norm_natCast,harpTail]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Trunc.decay (by positivity : 0 < (q:ℝ)/K) hA (hf 0).smooth
    (fun x => (hf x).bound N le_rfl)
    (fun x hx => ho x (lt_of_not_ge fun h' => hx (abs_le.mp h'))) ht ht').trans
  gcongr

def harpNear (q : ℕ) (A K W D : ℝ) :=
  (2 * (A*(q/K)) + 1) * ((q:ℝ)⁻¹ * (D * ((K + wavePrice * (K*W))/q)))

lemma harp_diff {t : ℝ} {i : ℤ} (hK : 0 < K) (hw : 0 < W) (hA : 0 ≤ A)
    (hf : ∀ x, Jet N f x D) (hn : 1 ≤ N) (ht : |t| ≤ 1/q)
    (hi : i ∈ band (K*W)) (y : ℝ) :
    ‖harp q A K (fun x => f (x+K*t)) (y-t) i - harp q A K f y i‖ ≤
      harpNear q A K W D := by
  have hi' := (mem_band (by positivity)).mp hi
  have hD := (hf 0).cost
  have hP := zero_lt_one.trans_le wavePrice_large
  have h₁ : ‖wave (i*(y-t)) - wave (i*y)‖ ≤ wavePrice * ((K*W) * (1/q)) := by
    apply (wave_lip _ _).trans
    rw [mul_sub,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    gcongr
  have h₂ (x : ℝ) : ‖f (x+K*t) - f x‖ ≤ D * (K*(1/q)) := by
    apply (Jet.uniform_diff hf hn _ _).trans
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hK]
    gcongr
  simp only [harp,Trunc.eval,mul_sum,← sum_sub_distrib]
  rw [harpNear]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _
    _ ((q:ℝ)⁻¹ * (D * ((K + wavePrice * (K*W))/q))) ?_).trans ?_)
  · intro n hn'
    let x := (n:ℝ)/(q/K)
    have hx : ‖wave (i*(y-t))*f (x+K*t) - wave (i*y)*f x‖ ≤
        D * ((K + wavePrice * (K*W))/q) := by
      rw [show wave (i*(y-t))*f (x+K*t) - wave (i*y)*f x =
        wave (i*(y-t))*(f (x+K*t)-f x) + (wave (i*(y-t))-wave (i*y))*f x by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,wave_norm,one_mul,norm_mul]
      exact (add_le_add (h₂ x) (mul_le_mul h₁ (hf x).value (norm_nonneg _) (by positivity))).trans
        (le_of_eq (by ring))
    rw [mul_assoc,mul_assoc ((q:ℂ)⁻¹),← mul_sub,← mul_assoc,← mul_assoc (wave (i*y)),
      ← sub_mul,norm_mul,norm_mul,wave_norm,mul_one,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_band (by positivity)) (by positivity)

def gratingLoss (N q : ℕ) (A K W D : ℝ) :=
  harpTail N q (A+1) K W D + (2*(K*W)+1) * harpNear q (A+1) K W D

theorem grating_approx [NeZero q] (hA : 1 ≤ A) (hK : 0 < K) (hw : 1 ≤ W)
    (hq : 2*(K*W) < q) (hn : 1 ≤ N) (hf : ∀ x, Jet N f x D)
    (ho : ∀ x, A < |x| → f x = 0) (y : ℝ) :
    ‖grating K f y - ∑ i ∈ band (K*W), harp q (A+1) K f y i‖ ≤ gratingLoss N q A K W D := by
  have hkw := le_mul_of_one_le_right hK.le hw
  have hq' : K ≤ q := by linarith
  have hw' : 0 < W := by linarith
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hD := (hf 0).cost
  have hP := zero_lt_one.trans_le wavePrice_large
  have ha : 0 ≤ A+1 := by linarith
  obtain ⟨t,ht,he⟩ := grating_shift hA hK hq' ho y
  have h₀ : |K*t| ≤ 1 := by
    rw [abs_mul,abs_of_pos hK]
    exact (mul_le_mul_of_nonneg_left ht hK.le).trans (by field_simp;exact hq')
  have ho' (x : ℝ) (hx : A+1 < |x|) : f (x+K*t) = 0 :=
    ho _ (by linarith [abs_sub_abs_le_abs_sub x (-(K*t)),abs_neg (K*t),
      show |x - -(K*t)| = |x+K*t| by rw [sub_neg_eq_add]])
  let b := band (K*W)
  have hb : b ⊆ Long.centered q := band_sub_centered (by positivity) hq
  let g := harp q (A+1) K (fun x => f (x+K*t)) (y-t)
  have htail (i) (hi : i ∈ Long.centered q \ b) :
      ‖g i‖ ≤ (q:ℝ)⁻¹ * harpTail N q (A+1) K W D :=
    harp_decay hK hw' ha (Jet.translate hf _) ho' (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 _

  rw [he,← sum_sdiff hb,add_sub_assoc,gratingLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ _ htail).trans
    rw [nsmul_eq_mul]
    have hc : ((Long.centered q \ b).card:ℝ) ≤ q := by
      exact_mod_cast (card_le_card sdiff_subset).trans_eq (centered_card q)
    have hx : 0 ≤ harpTail N q (A+1) K W D := by unfold harpTail; positivity
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (q:ℝ)⁻¹ * harpTail N q (A+1) K W D)).trans_eq (by field_simp)
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun i hi => harp_diff hK hw' ha hf hn ht hi y)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_band (by positivity)) (by unfold harpNear;positivity)

end
end AdjacentPair.Projective

end FileOrbitGrating

section FileOrbitWeave

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

variable {g : Rule} {k : ℕ} {G : Fabric} {A R ε D a u μ η H U V z : ℝ}

abbrev ThreadKey := SampleKey × SixKey

def Rule.thread (g : Rule) := g.S ×ˢ g.sixes

def Rule.sample7 (g : Rule) (G : Fabric) (i : ThreadKey) :=
  g.sample6 G i.2 (g.loc i.1)

def Rule.series7 (g : Rule) (G : Fabric) (u μ η H U V z : ℝ) :=
  ∑ i ∈ g.S, g.weight i z * g.series G u μ η H U V (g.loc i)

def sevenError (A ε : ℝ) := A^2*sixError A ε + ε

lemma Accurate.card7 (h : Accurate g R A ε k D) : (g.thread.card:ℝ) ≤ A^7 := by
  have hA := h.large
  rw [Rule.thread,card_product,Nat.cast_mul,show A^7 = A * A^6 by ring]
  exact mul_le_mul h.card h.card6 (by positivity) (by positivity)

lemma Accurate.sample7 (h : Accurate g R A ε k D)
    (hf : FabricJet k G a D) (hr : R+1 ≤ a)
    {i : ThreadKey} (hi : i ∈ g.thread) :
    ‖g.sample7 G i‖ ≤ D :=
  h.sample6 hf hr (mem_product.mp hi).2 ((h.loc _ (mem_product.mp hi).1).trans hr)

theorem Accurate.approx7 (h : Accurate g R A ε k D)
    (hf : FabricJet k G a D) (hr : R+1 ≤ a)
    (hu : Room3 R u μ η) (hv : Room3 R H U V) (hz : |z| ≤ R) :
    ‖g.series7 G u μ η H U V z - G u μ η H U V z‖ ≤ sevenError A ε := by
  have ha : 1 ≤ a := by linarith [h.wide]
  have hA := h.large
  have he := h.pos
  exact h.step (G u μ η H U V)
    (fun _ ht => hf.line ha (hu.raise (by linarith)) (hv.raise (by linarith)) (ht.trans hr))
    hz (t := fun i => g.series G u μ η H U V (g.loc i))
      (show 0 ≤ sixError A ε by unfold sixError tripleError;positivity)
    (fun _ hi => h.approx6 hf hr hu hv ((h.loc _ hi).trans hr))

lemma series7_sum (g : Rule) (G : Fabric) (u μ η H U V z : ℝ) :
    g.series7 G u μ η H U V z =
      ∑ i ∈ g.thread, g.weight i.1 z * (g.sample7 G i *
        (g.weight3 i.2.1 u μ η * g.weight3 i.2.2 H U V)) := by
  simp only [Rule.series7, Rule.series, Rule.thread, sum_product, mul_sum, Rule.sample7]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

structure Loom where
  rule : Rule
  grid : ℕ
  radius : ℝ
  width : ℝ
  cutoff : ℝ
  slope : ℝ

def Loom.size (l : Loom) := l.radius^2

def Loom.frequencies (l : Loom) := band (l.size * l.cutoff)

def Loom.coeff (l : Loom) (b : SampleKey) (i : ℤ) :=
  (l.size:ℂ) * (l.grid:ℂ)⁻¹ *
    Trunc.eval (l.width+1) (l.grid/l.size) (i/l.grid) (l.rule.weight b)


variable {l : Loom} {p : Sheet} {i : ℤ}

structure Loom.Fine (l : Loom) (R A ε : ℝ) (k : ℕ) (D : ℝ) : Prop where
  accurate : Accurate l.rule R A ε k D
  radius : 0 < l.radius
  width : 1 ≤ l.width
  range : l.width+1 ≤ R
  high : 3 ≤ R
  cutoff : 1 ≤ l.cutoff
  grid : 2 * (l.size * l.cutoff) < l.grid
  order : 1 ≤ k
  cost : 1 ≤ D

structure Loom.Fits (l : Loom) (p : Sheet) (u μ η : ℝ) : Prop where
  valid : p.Valid u μ η
  width : p.width = l.width
  slope : p.slope = l.slope

lemma Loom.Fine.pos (h : l.Fine R A ε k D) : 0 < l.size := pow_pos h.radius _

lemma Loom.Fine.gap (h : l.Fine R A ε k D) : l.size ≤ l.grid := by
  have := h.pos
  linarith [h.grid,le_mul_of_one_le_right h.pos.le h.cutoff]

lemma Loom.Fine.grid_pos (h : l.Fine R A ε k D) : (0:ℝ) < l.grid :=
  h.pos.trans_le h.gap

lemma Loom.Fine.count (h : l.Fine R A ε k D) :
    ((band ((l.width+1)*(l.grid/l.size))).card : ℝ) ≤
      (2*l.width+3)*(l.grid/l.size) := by
  have hq := h.grid_pos
  have hw := h.width
  have hK := h.pos
  have hm := (one_le_div hK).mpr h.gap
  exact (card_band (by positivity)).trans (by linarith)

lemma Loom.Fine.coeff_bound (h : l.Fine R A ε k D) {b : SampleKey} (hb : b ∈ l.rule.S)
    (i : ℤ) : ‖l.coeff b i‖ ≤ (2*l.width+3)*A := by
  have hq := h.grid_pos
  have hk := h.pos
  have hA := h.accurate.large
  rw [Loom.coeff,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    norm_inv,Complex.norm_natCast,Trunc.eval]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ l.size * (l.grid:ℝ)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ A (fun n _ => by
    rw [norm_mul,wave_norm,mul_one]
    exact h.accurate.bound b hb _)) (by positivity : 0 ≤ l.size * (l.grid:ℝ)⁻¹)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.count (by linarith : 0 ≤ A))
    (by positivity : 0 ≤ l.size * (l.grid:ℝ)⁻¹)).trans
  exact le_of_eq (by field_simp)


def Loom.pattern (l : Loom) (G : Fabric) (u μ η H U V y : ℝ) :=
  (l.size:ℂ)⁻¹ * ∑ b ∈ l.rule.thread, l.rule.sample7 G b *
    (l.rule.weight3 b.2.1 u μ η * ∑ i ∈ l.frequencies,
      wave (i*y) * (l.coeff b.1 i * l.rule.weight3 b.2.2 H U V))

lemma Loom.pattern_eq (l : Loom) (hk : 0 < l.size) (G : Fabric) (u μ η H U V y : ℝ) :
    l.pattern G u μ η H U V y =
      ∑ i ∈ l.frequencies, harp l.grid (l.width+1) l.size
        (l.rule.series7 G u μ η H U V) y i := by
  have h₀ : (l.size:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [pattern,harp,Trunc.eval,coeff,series7_sum,mul_sum,sum_mul]
  rw [sum_comm (s := l.rule.thread)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := l.rule.thread)]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro b _
  field_simp

lemma Loom.Fine.harp_error (h : l.Fine R A ε k D)
    (hf : FabricJet k G (R+1) D) (hu : Room3 R u μ η) (hv : Room3 R H U V)
    (y : ℝ) (i : ℤ) :
    ‖harp l.grid (l.width+1) l.size (l.rule.series7 G u μ η H U V) y i -
       harp l.grid (l.width+1) l.size (G u μ η H U V) y i‖ ≤
      (2*l.width+3) * sevenError A ε / l.size := by
  have hq := h.grid_pos
  have hk := h.pos
  have hA := h.accurate.large
  have he := h.accurate.pos
  have hw := h.width
  simp only [harp,Trunc.eval,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,wave_norm,
    mul_one,← sum_sub_distrib,← sub_mul]
  have h₁ (n : ℤ) (hn : n ∈ band ((l.width+1)*(l.grid/l.size))) :
      |(n:ℝ)/(l.grid/l.size)| ≤ R := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (l.grid:ℝ)/l.size),div_le_iff₀ (by positivity)]
    exact ((mem_band (by positivity)).mp hn).trans
      (mul_le_mul_of_nonneg_right h.range (by positivity))
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (l.grid:ℝ)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (sevenError A ε)
    (fun n hn => by
      rw [norm_mul,wave_norm,mul_one]
      exact h.accurate.approx7 hf le_rfl hu hv (h₁ n hn))) (by positivity :
        0 ≤ (l.grid:ℝ)⁻¹)).trans
  rw [nsmul_eq_mul]
  have he₀ : 0 ≤ sevenError A ε := by unfold sevenError sixError tripleError; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.count he₀)
    (by positivity : 0 ≤ (l.grid:ℝ)⁻¹)).trans
  exact le_of_eq (by field_simp)


def Loom.loss (l : Loom) (k : ℕ) (A ε D : ℝ) :=
  gratingLoss k l.grid l.width l.size l.cutoff D +
    (2*(l.size*l.cutoff)+1) * ((2*l.width+3)*sevenError A ε / l.size)

lemma Loom.Fine.approx (h : l.Fine R A ε k D) (hp : l.Fits p u μ η)
    (hf : FabricJet k p.surface (R+1) D) (hu : Room3 R u μ η)
    (hc : chartBox l.width l.slope H U V) (y : ℝ) :
    ‖grating l.size (p.surface u μ η H U V) y -
        l.pattern p.surface u μ η H U V y‖ ≤ l.loss k A ε D := by
  have hq := h.grid_pos
  have hk := h.pos
  have hA := h.accurate.large
  have he := h.accurate.pos
  have hw := h.width
  have hw' := h.cutoff
  have hi := h.range
  have hv := hc.room h.high (by linarith)
  have hc' : chartBox p.width p.slope H U V := by rwa [hp.width,hp.slope]
  have hf' := hp.valid.line hc' hf (by linarith)
    (by rw [hp.width];linarith) (hu.raise (by linarith)) (hv.raise (by linarith))
  have ho := hp.valid.off hc'
  rw [hp.width] at ho
  have : NeZero l.grid := ⟨by exact_mod_cast hq.ne'⟩
  have hh := grating_approx h.width hk h.cutoff h.grid h.order hf' ho y
  rw [Loom.pattern_eq _ hk,← dist_eq_norm]
  rw [← dist_eq_norm] at hh
  apply (dist_triangle _ _ _).trans (add_le_add hh _)
  rw [dist_comm,dist_eq_norm,Loom.frequencies,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun i _ => h.harp_error hf hu hv y i)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_band (by positivity))
    (by unfold sevenError sixError tripleError;positivity)


lemma Loom.Fine.loss_nn (h : l.Fine R A ε k D) : 0 ≤ l.loss k A ε D := by
  have hq := h.grid_pos
  have hk := h.pos
  have hA := h.accurate.large
  have he := h.accurate.pos
  have hw := h.width
  have hw' := h.cutoff
  have hD := h.cost
  have hP := wavePrice_large
  unfold Loom.loss gratingLoss harpTail harpNear sevenError sixError tripleError
  positivity

def Loom.present (l : Loom) (x : Space) :=
  chartBox l.width l.slope (area x) (x.1 1/l.radius) (x.2 1/l.radius)

lemma Loom.present_move (l : Loom) (x : Space) (t : ℝ) :
    l.present (act (move t) x) ↔ l.present x := by
  rw [present,present,area_act,(move_bottom _ _).1,(move_bottom _ _).2]

lemma Loom.Fine.single {s L : ℝ} (h : l.Fine R A ε k D) (hp : l.Fits p u μ η)
    (hs : 0 < s) (hL : L ≠ 0) (ht : L/(l.radius*s) = p.factor*η) (x : Space) (t : ℝ) :
    pane l.slope (pull (swing L) (beam p.field s p.length p.cutoff u μ 0)) (act (move t) x) =
      if l.present x then p.surface u μ η (area x) (x.1 1/l.radius) (x.2 1/l.radius)
        (l.size*(horiz x+t)) else 0 := by
  rw [← hp.slope,pane_chart h.radius hs hL,area_act,(move_bottom _ _).1,(move_bottom _ _).2,ht]
  by_cases hc : l.present x
  · have hx : chartBox p.width p.slope (area x) (x.1 1/l.radius) (x.2 1/l.radius) := by
      rw [hp.width,hp.slope];exact hc
    have he : 0 < x.1 1 := (div_pos_iff_of_pos_right h.radius).mp hx.1.1
    rw [ite_eq_left (And.intro hx.1 hx.2.1),ite_eq_left hc,horiz_move he,hp.valid.surface_eq hx]
    rfl
  rw [ite_eq_right hc]
  split
  next hh =>
    by_contra hz
    have he := (hp.valid.box hh.1 hh.2 hz).1
    rw [hp.width,hp.slope] at he
    exact hc he
  rfl


lemma act_move_neg (t : ℝ) (x : Space) : act (move t) (-x) = -act (move t) x := by
  simp [act,Prod.map,add_comm]

lemma pane_move (t j : ℝ) (f : Signal) :
    pane j (pull (move t) f) = pull (move t) (pane j f) := by
  funext x
  rw [pane_apply,pull.eq_def (move t) (pane j f),pane_apply,slant_move,
    (move_bottom _ _).1,(move_bottom _ _).2,pull,pull,act_move_neg]

lemma pane_sum {α : Type*} (s : Finset α) (j : ℝ) (f : α → Signal) :
    pane j (∑ i ∈ s, f i) = ∑ i ∈ s, pane j (f i) := by
  funext x
  simp only [pane_apply,Finset.sum_apply]
  split <;> simp only [sum_const_zero,sum_add_distrib]

lemma Loom.Fine.one_period {s L : ℝ} (h : l.Fine R A ε k D) (hp : l.Fits p u μ η)
    (hs : 0 < s) (hL : L ≠ 0) (ht : L/(l.radius*s) = p.factor*η) (x : Space) (d : ℝ) :
    period (pane l.slope (pull (move d)
      (pull (swing L) (beam p.field s p.length p.cutoff u μ 0)))) x =
      if l.present x then grating l.size
        (p.surface u μ η (area x) (x.1 1/l.radius) (x.2 1/l.radius)) (horiz x+d)
      else 0 := by
  simp only [pane_move,period,periodAt,pull,mul_one,← act_mul,← move_add,
    h.single hp hs hL ht,← add_assoc]
  split
  · rfl
  simp only [tsum_zero]

lemma Loom.Fine.group_period {s : ℝ} {D' q m : ℕ} (h : l.Fine R A ε k D)
    (hp : l.Fits p u μ η) (hs : 0 < s)
    (hL : lengthAt D' (q*m) ≠ 0) (ht : lengthAt D' (q*m)/(l.radius*s) = p.factor*η)
    (x : Space) (a b : ℤ) :
    period (pane l.slope (swungGroup q m a b D'
      (beam p.field s p.length p.cutoff u μ 0))) x =
      if l.present x then ∑ d ∈ dualResidues q m a b, grating l.size
        (p.surface u μ η (area x) (x.1 1/l.radius) (x.2 1/l.radius))
        (horiz x+d/((q*m:ℕ):ℝ))
      else 0 := by
  have hb := hp.valid.compact.beam_seed hs hp.valid.length
    (zero_lt_one.trans_le hp.valid.cutoff) hp.valid.ratio u 0
  rw [swungGroup,shiftedGroup,pane_sum,period_finset _ (fun _ _ => ((hb.pull _).pull _).pane _)]
  simp only [h.one_period hp hs hL ht]
  split
  · rfl
  exact sum_const_zero

lemma Loom.pattern_sum (l : Loom) (G : Fabric) (u μ η H U V y : ℝ)
    (q m : ℕ) (a c : ℤ) :
    (∑ d ∈ dualResidues q m a c, l.pattern G u μ η H U V (y+d/((q*m:ℕ):ℝ))) =
      (l.size:ℂ)⁻¹ * ∑ b ∈ l.rule.thread, l.rule.sample7 G b *
        ∑ i ∈ l.frequencies, wave (i*y) *
          ((l.rule.weight3 b.2.1 u μ η * dualSum q m a c i) *
            (l.coeff b.1 i * l.rule.weight3 b.2.2 H U V)) := by
  simp only [pattern,dualSum,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro d _
  rw [mul_add,← mul_div_assoc,wave_add]
  ring
end
end AdjacentPair.Projective

end FileOrbitWeave

section FileOrbitBroad

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {r B A : ℝ} {q : ℕ}

def Positive (w : ℕ → ℝ) := ∀ f : Signal, Seed f → 0 ≤ form w f f

lemma Positive.total {α : Type*} (s : Finset α) {w : α → ℕ → ℝ}
    (h : ∀ i ∈ s, Positive (w i)) : Positive (∑ i ∈ s, w i) := by
  intro f hf
  rw [form_sum s w hf hf]
  exact sum_nonneg fun i hi => h i hi f hf

lemma Positive.sum_bound {α : Type*} {w : ℕ → ℝ} (h : Positive w)
    {v : α → Signal} {s : Finset α} (hv : ∀ i ∈ s, Seed (v i)) :
    form w (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤
      s.card * ∑ i ∈ s, form w (v i) (v i) := by
  rw [form_seed_sum w _ _ hv (seed_sum _ hv)]
  have ht (i j : α) (hi : i ∈ s) (hj : j ∈ s) :
      form w (v i) (v j) ≤ (form w (v i) (v i) + form w (v j) (v j)) / 2 := by
    have hu := h _ (hv i hi)
    have hu' := h _ (hv j hj)
    nlinarith [form_cauchy (hv i hi) (hv j hj) w h,
      sq_nonneg (form w (v i) (v i) - form w (v j) (v j))]
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s,
    (form w (v i) (v i) + form w (v j) (v j))/2) ?_ ?_
  · apply sum_le_sum
    intro i hi
    rw [form_right_sum _ (hv _ hi) hv]
    exact sum_le_sum fun j hj => ht i j hi hj
  simp only [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

structure Broad (f : Signal) (r B : ℝ) : Prop where
  radius : 0 < r
  width : 1 ≤ B
  narrow : Narrow f
  window : ∀ x, f x ≠ 0 → 1 ≤ area x ∧ area x ≤ B ∧
    r/B ≤ x.1 1 ∧ x.1 1 ≤ r*B ∧ |x.2 1| ≤ r*B

lemma SupportAt.broad {M : ℝ} (h : SupportAt f r B M) (hn : Narrow f) : Broad f r B := by
  refine ⟨h.scale,h.width,hn,?_⟩
  intro x hx
  obtain ⟨ha,hb,hl,hu,hd,-⟩ := h.bound x hx
  exact ⟨ha,hb,hl,hu,hd⟩

lemma Packet.broad {U : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ}
    (h : Packet U F r B w) : Broad (packet U F) r B := by
  refine ⟨h.radius,h.width,packet_narrow _ _,?_⟩
  intro x hx
  rw [packet,Finset.sum_apply] at hx
  obtain ⟨i,hi,ht⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact (((h.support i hi).tuned i).trimmed.broad (trim_narrow _)).window x ht

def sectionOf (r B : ℝ) (x : Space) := ⌊4096 * B^2 * height r x⌋₊
def piece (r B : ℝ) (f : Signal) (i : ℕ) :=
  {x | sectionOf r B x = i}.indicator f
def pieces (B : ℝ) := Icc 4096 ⌊4096 * B^3⌋₊

lemma piece_seed (hf : Seed f) (r B : ℝ) (i : ℕ) : Seed (piece r B f i) := by
  have hv : Measurable (sectionOf r B) := by unfold sectionOf height area; apply Measurable.nat_floor; fun_prop
  obtain ⟨C,hc,ht⟩ := hf.box
  refine ⟨hf.meas.indicator (measurableSet_eq_fun hv measurable_const), C,hc,?_⟩
  intro x hx
  by_cases h : sectionOf r B x = i
  · simp only [piece,Set.indicator,Set.mem_ofPred_eq,h,ite_true] at hx ⊢
    exact ht x hx
  simp [piece,h] at hx


lemma Broad.localize (h : Broad f r B) {x : Space} (hx : f x ≠ 0) :
    1 / B^2 ≤ height r x ∧ height r x ≤ B ∧ -B^2 ≤ tilt x ∧ tilt x ≤ B^2 := by
  obtain ⟨ha,hb,hl,hu,hd⟩ := h.window x hx
  have hr := h.radius
  have hB := zero_lt_one.trans_le h.width
  have hv := (h.narrow x hx).pos
  have ht := Real.one_le_sqrt.mpr ha
  have hs : Real.sqrt (area x) ≤ B := Real.sqrt_le_iff.mpr
    ⟨hB.le,hb.trans (by nlinarith [h.width])⟩
  have hi : |tilt x| ≤ B^2 := by
    rw [tilt,abs_div,abs_of_pos hv]
    apply (show |x.2 1| / x.1 1 ≤ r*B / (r/B) by gcongr).trans
    exact le_of_eq (by field_simp)
  refine ⟨?_,?_,abs_le.mp hi⟩
  · rw [height,le_div_iff₀ (by positivity)]
    apply le_trans _ hl
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hr.le)
      (by positivity : 0 ≤ 1/B^2)).trans
    exact le_of_eq (by field_simp)
  rw [height,div_le_iff₀ (by positivity)]
  exact hu.trans (by rw [← mul_assoc,mul_comm B];exact le_mul_of_one_le_right (by positivity) ht)

lemma Broad.located (h : Broad f r B) {x : Space} (hx : f x ≠ 0) :
    sectionOf r B x ∈ pieces B := by
  obtain ⟨hl,hu,-⟩ := h.localize hx
  have hb := h.width
  have hh : (4096:ℝ) ≤ 4096*B^2 * height r x :=
    le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [pieces,mem_Icc,sectionOf]
  refine ⟨Nat.le_floor (by norm_num; exact hh),Nat.floor_mono ?_⟩
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4096 * B^2)).trans
  exact le_of_eq (by ring)

lemma Broad.sum (h : Broad f r B) : (∑ i ∈ pieces B, piece r B f i) = f := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : f x = 0
  · simp [piece,Set.indicator,hx]
  rw [sum_eq_single_of_mem _ (h.located hx)]
  · simp [piece,Set.indicator]
  intro i _ hi
  simp [piece,Set.indicator,Ne.symm hi]

lemma Broad.slice (h : Broad f r B) {i : ℕ} (hi : i ∈ pieces B) :
    Slice (piece r B f i) (r*i/(4096*B^2)) (-B^2) (2*B^2) ∧
    (r*i/(4096*B^2))^2 * (2*B^2) ≤ 2*B^4*r^2 := by
  have hb := h.width
  have hr := h.radius
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hi₁' : (4096:ℝ) ≤ i := by exact_mod_cast hi₁
  have hip : 0 < (i:ℝ) := by linarith
  constructor
  · refine ⟨by positivity,by positivity,?_⟩
    intro x hx
    have he : sectionOf r B x = i := by
      by_contra hh
      simp [piece,Set.indicator,hh] at hx
    have hx' : f x ≠ 0 := by simpa [piece,Set.indicator,he] using hx
    obtain ⟨hl,hu,ht⟩ := h.localize hx'
    refine ⟨h.narrow _ hx',?_,?_⟩
    · have he' : height (r*i/(4096*B^2)) x = 4096*B^2*height r x / i := by
        unfold height
        have hi' := (h.window x hx').1
        field_simp
      rw [he']
      obtain ⟨hl',hu'⟩ := (Nat.floor_eq_iff (by
        have : 0 ≤ height r x := le_trans (by positivity) hl
        positivity)).mp he
      exact ⟨(one_le_div hip).mpr hl',(div_le_iff₀ hip).mpr (by linarith)⟩
    · unfold angular
      rw [Set.mem_Icc,div_le_iff₀ (by positivity)]
      exact ⟨div_nonneg (by linarith [ht.1]) (by positivity), by linarith [ht.2]⟩
  have hi' : (i:ℝ) ≤ 4096*B^3 :=
    (Nat.cast_le.mpr hi₂).trans (Nat.floor_le (by positivity))
  have hle : r*i/(4096*B^2) ≤ r*B := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hi' hr.le).trans (le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
    (by positivity : 0 ≤ 2 * B^2)).trans
  exact le_of_eq (by ring)

lemma raw_piece (hf : Seed f) (r B : ℝ) (i : ℕ) : raw (piece r B f i) ≤ raw f := by
  apply integral_mono (piece_seed hf r B i).squared.integrable hf.squared.integrable
  intro x
  change ‖piece r B f i x‖ ^ 2 ≤ ‖f x‖^2
  by_cases hi : sectionOf r B x = i <;> simp [piece,Set.indicator,hi]

def broadCost (B : ℝ) := (4096 * B^3 + 1)^2

lemma Broad.bound (h : Broad f r B) (hf : Seed f) {w : ℕ → ℝ} (hw : Positive w)
    {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ g : Signal, ∀ hg : Seed g, ∀ A : ℝ, banded hg A → A ≤ 2*B^4*r^2 →
      form w g g ≤ C * raw g) : form w f f ≤ broadCost B * C * raw f := by
  have hb := h.width
  have hi (i : ℕ) (_ : i ∈ pieces B) := piece_seed hf r B i
  have hh := hw.sum_bound hi
  rw [h.sum] at hh
  have hn : ((pieces B).card:ℝ) ≤ 4096 * B^3 + 1 := by
    have hl : pieces B ⊆ range (⌊4096 * B^3⌋₊ + 1) :=
      fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
    apply (Nat.cast_le.mpr (card_le_card hl)).trans
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  apply hh.trans
  have hf' := raw_nn f
  have he (i) (hi' : i ∈ pieces B) :
      form w (piece r B f i) (piece r B f i) ≤ C * raw f := by
    obtain ⟨hs,hA⟩ := h.slice hi'
    exact (hu _ (hi i hi') _ (hs.banded _) hA).trans
      (mul_le_mul_of_nonneg_left (raw_piece hf r B i) hc)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : 0 ≤ ((pieces B).card:ℝ))).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq,← mul_assoc,broadCost]
  gcongr

variable {X D : ℕ} {ε R : ℝ} {J : Finset ℕ}

theorem Uniform.broad_folded (u : Uniform X ε) (h : Broad f r B)
    (hf : Seed f) (hd : D ≠ 0) (ha : 2*B^4*r^2 ≤ X) (hr : 1 ≤ R) (hr' : R ≤ X)
    (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R ∧ D.Coprime s) :
    (∑ s ∈ J, form (component 1 (D*s)) f f) ≤
      broadCost B * ((X:ℝ)^ε * bandSize (2*B^4*r^2) D R) * raw f := by
  rw [← form_sum _ (fun s => component 1 (D*s)) hf hf]
  have hw : Positive (∑ s ∈ J, component 1 (D*s)) :=
    Positive.total _ (fun i _ _ hg => form_layer_nn hg one_ne_zero (D*i))
  refine h.bound hf hw (by unfold bandSize; positivity) ?_
  intro g hg A hw' hA
  rw [form_sum _ _ hg hg]
  apply (u.folded hg hw' hd (hA.trans ha) hr hr' hj).trans
  have hn := raw_nn g
  unfold bandSize
  gcongr

theorem Uniform.broad_full (u : Uniform X ε) (h : Broad f r B)
    (hf : Seed f) (hd : D ≠ 0) (ha : 2*B^4*r^2 ≤ X) :
    form (tag D) f f ≤ broadCost B * ((X:ℝ)^ε * (1+(2*B^4*r^2)/D)) * raw f := by
  refine h.bound hf (fun _ hg => form_class_nn hg hd) (by positivity) ?_
  intro g hg A hw' hA
  apply (u.full hg hw' hd (hA.trans ha)).trans
  have hn := raw_nn g
  gcongr


end
end AdjacentPair.Projective

end FileOrbitBroad
