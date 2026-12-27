import Conjectures.TriangleLogSaving.Rv03.Freeze
import Conjectures.TriangleLogSaving.Rv03.Panel

/-! Average the deterministic comparison using the common independent coordinates. -/

noncomputable section
namespace TriangleRv03
open MeasureTheory Function

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z}
  {A B C D P : ℝ} {merge : X → X → X} {k : Z → ℝ}

lemma Mean.dom {Y G : X → ℝ} (h : Mean μ Y C) (hm : Measurable G) (ha : 0 ≤ A)
    (hb : ∀ᵐ x ∂μ, |G x| ≤ A * Y x) :
    Integrable G μ ∧ |∫ x, G x ∂μ| ≤ A * C := by
  have hh : ∀ᵐ x ∂μ, ‖G x‖ ≤ A * Y x := by simpa only [Real.norm_eq_abs] using hb
  have hg : Integrable G μ := (h.int.const_mul A).mono' hm.aestronglyMeasurable hh
  refine ⟨hg,?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm G).trans
  apply (integral_mono_ae hg.norm (h.int.const_mul A) hh).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le ha

def score (u : X → ℂ) (v : X → ℝ) (x : X) := ‖u x‖^2 - v x

structure Room (μ : Measure X) (ν : Measure Z) (merge : X → X → X)
    (k : Z → ℝ) (C B : ℝ) : Prop where
  vol : ν.real Set.univ ≤ 100
  map : MeasurePreserving (uncurry merge) (μ.prod μ) μ
  avg : Mean ν k C
  nn : ∀ z, 0 ≤ k z
  size : 1 ≤ B

structure Read (μ : Measure X) (ν : Measure Z) (merge : X → X → X)
    (k : Z → ℝ) (B : ℝ) (F : X → Z → ℂ) (u : X → ℂ) (v : X → ℝ) : Prop where
  cond : Conditional μ ν merge (fun x z => rho (F x z)) k
  nz : ∀ x, ∀ᵐ z ∂ν, F x z ≠ 0
  bound : ∀ x, ‖u x‖ + |v x| ≤ B * ∫ z, |lg (F x z)| ∂ν
  meas : Measurable (score u v)

variable [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
  {a b c d : X → Z → ℂ} {u v w r : X → ℂ} {i j l m : X → ℝ}

lemma Read.ae (h : Read μ ν merge k B a u i) (g : Room μ ν merge k C B) :
    ∀ᵐ x ∂μ, Reading ν B (a x) (u x) (i x) := by
  filter_upwards [(h.cond.plain g.map g.avg g.nn).int.prod_right_ae] with x hx
  exact ⟨h.nz x,hx,h.bound x⟩

lemma Read.single (h : Read μ ν merge k B a u i) (g : Room μ ν merge k C B) :
    Integrable (score u i) μ ∧ |∫ x, score u i x ∂μ| ≤ 101 * B^2 * C := by
  apply (h.cond.plain g.map g.avg g.nn).along.dom h.meas (by positivity)
  filter_upwards [h.ae g] with x hx
  exact hx.single g.vol g.size

lemma read_four (g : Room μ ν merge k C B) (hp : 0 < P) (hd : 0 ≤ D)
    (ha : Read μ ν merge k B a u i) (hb : Read μ ν merge k B b v j)
    (hc : Read μ ν merge k B c w l) (he : Read μ ν merge k B d r m)
    (ht : Fixed μ ν merge (fun x => ticket P (a x) (b x) (c x)) D)
    (hs : ∀ x z, a x z + d x z = b x z + c x z)
    (h₁ : ∀ x, ‖v x-u x‖ ≤ B * ∫ z, |lg (b x z)-lg (a x z)| ∂ν)
    (h₂ : ∀ x, ‖w x-u x‖ ≤ B * ∫ z, |lg (c x z)-lg (a x z)| ∂ν)
    (h₃ : ∀ x, ‖rect (u x) (v x) (w x) (r x)‖ + |rect (i x) (j x) (l x) (m x)| ≤
      B * ∫ z, gap (a x) (b x) (c x) (d x) z ∂ν) :
    |rect (∫ x, score u i x ∂μ) (∫ x, score v j x ∂μ)
      (∫ x, score w l x ∂μ) (∫ x, score r m x ∂μ)| ≤
      2401 * B^2 * P ^ (-(9/8):ℝ) * (101*D*(4*C)) := by
  let R := fun x => density (a x) (b x) (c x) (d x)
  let T := fun x => ticket P (a x) (b x) (c x)
  let q := fun z => k z + k z + k z + k z
  have hz : Conditional μ ν merge R q :=
    ((ha.cond.add hb.cond).add hc.cond).add he.cond
  have hq : Mean ν q (4*C) := (((g.avg.add g.avg).add g.avg).add g.avg).enlarge
    (by linarith)
  have hqn (z : Z) : 0 ≤ q z := by
    have hz := g.nn z
    unfold q
    positivity
  have hi := hz.weighted ht g.map hd hq hqn
  have hfull := hz.weighted (ht.toll_bound hd g.vol) g.map (by positivity) hq hqn
  have hd' : Mean μ (fun x => debit ν P (a x) (b x) (c x) (d x)) (101*D*(4*C)) :=
    hfull.along
  let G := fun x => rect (score u i x) (score v j x) (score w l x) (score r m x)
  have hm : Measurable G := (ha.meas.add he.meas).sub (hb.meas.add hc.meas)
  have hG : ∀ᵐ x ∂μ, |G x| ≤ 2401 * B^2 * P ^ (-(9/8):ℝ) *
      debit ν P (a x) (b x) (c x) (d x) := by
    filter_upwards [ha.ae g,hb.ae g,hc.ae g,he.ae g,hi.int.prod_right_ae,
      (ht.sum hd g.vol).int.prod_right_ae] with x hxa hxb hxc hxd hxi hxt
    have panel : Panel ν P B (a x) (b x) (c x) (d x)
        (u x) (v x) (w x) (r x) (i x) (j x) (l x) (m x) :=
      ⟨hp,g.size,g.vol,hs x,hxa,hxb,hxc,hxd,hxt,hxi,h₁ x,h₂ x,h₃ x⟩
    exact panel.off
  have hw := (hd'.dom hm (by positivity) hG).2
  have hia := (ha.single g).1
  have hib := (hb.single g).1
  have hic := (hc.single g).1
  have hid := (he.single g).1
  unfold G rect at hw
  have hiad : Integrable (fun x => score u i x + score r m x) μ := hia.add hid
  have hibc : Integrable (fun x => score v j x + score w l x) μ := hib.add hic
  rw [integral_sub hiad hibc,
      integral_add hia hid,integral_add hib hic] at hw
  exact hw

end TriangleRv03
