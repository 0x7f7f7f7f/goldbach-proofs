import Conjectures.SampleCompression.QuadraticBound.FirstWindow

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Permanent

open Finset Real SampleCompression.Potential SampleCompression.FirstWindow
open SampleCompression.Cross SampleCompression.Teaching.TraceEntropy
open scoped Classical

variable {U W I A T Z E Y : Type} [Fintype A] [Fintype I] [LinearOrder I]

structure Run (I A T E : Type) [Fintype A] where
  path : Path I A
  leaf : A → T
  table : E

structure Budget (I : Type) [Fintype I] where
  a : ℝ
  b : ℝ
  N : ℝ
  η : ℝ
  e : ℝ
  δ : ℝ
  κ : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  N_nonneg : 0 ≤ N
  fits : b * ((Fintype.card I : ℝ) * (36 * δ + 18 * η) + 34 * e) +
    2 * log (1 + N) + 102 * κ ≤ a

variable [DecidableEq Z] [DecidableEq T]

structure Stopped (B : Budget I) (p₀ : Law A) (ref : I → A → ℝ)
    (z : A → Z) (read : E → A → Y) (k : I) (x : Run I A T E) : Prop where
  support : positive x.path.final
  parents : push x.path.final.prob z = push p₀.prob z
  reached : ∀ a, x.path.time a ≤ k
  live : ∀ a, x.path.why a = .live → x.path.time a = k
  fixed : ∀ a, x.path.final.prob a = (x.path.after (x.path.time a)).prob a
  initial : ∀ i a, i ≤ x.path.time a →
    (x.path.before i).prob a ≤ 2 * ref i a ∧ ref i a ≤ 2 * (x.path.before i).prob a
  saturation : ∀ a, x.path.why a = .saturated → B.b ≤ info x.path.final z x.leaf a
  exceptions : onSet x.path.final (exceptional x.path) ≤ B.e
  leaves : SmallLeaves x.path.final z x.leaf B.b B.N
  stop : B.a ≤ cond x.path.final z x.leaf
  decodes : determines (fun a => (z a, read x.table a)) (fun a => (z a, x.leaf a))

structure Estimates (B : Budget I) (p₀ : Law A) (x : Run I A T E) : Prop where
  startMarks : ∀ i, onSet (x.path.before i) (flagged x.path i) ≤ B.η
  endMarks : ∀ i, onSet (x.path.after i) (flagged x.path i) ≤ B.η
  forward : second x.path.final p₀ ≤ exp B.κ
  reverse : second p₀ x.path.final ≤ exp B.κ

variable {B : Budget I} {p₀ : Law A} {ref : I → A → ℝ}
variable {z : A → Z} {read : E → A → Y} {k : I} {x y : Run I A T E}

theorem Stopped.valid (h : Stopped B p₀ ref z read k x) (est : Estimates B p₀ x) :
    Valid x.path k ref (capped x.path.final z x.leaf B.b) B.b B.η B.e := by
  refine ⟨h.reached, h.live, h.fixed, h.initial, capped_range _ _ _ B.b_nonneg,
    ?_, est.startMarks, est.endMarks, h.exceptions⟩
  exact fun a ha => min_eq_left (h.saturation a ha)

variable [Fintype T] [Fintype Z] [DecidableEq Y]

def score (z : A → Z) (read : E → A → Y) (x y : Run I A T E) : ℝ :=
  cond y.path.final z (read x.table)

theorem cross_entropy (hp : positive p₀) (hx : Stopped B p₀ ref z read k x)
    (hy : Stopped B p₀ ref z read k y) (ex : Estimates B p₀ x) (ey : Estimates B p₀ y)
    (future : Future x.path y.path B.δ) :
    B.a / 17 ≤ score z read x y + score z read y x := by
  have pay := payment (hx.valid ex) (hy.valid ey) future B.b_nonneg
  have cl := clipping _ hx.support _ _ B.N_nonneg hx.leaves
  have cr := clipping _ hy.support _ _ B.N_nonneg hy.leaves
  have kl₁ := kl_bridge _ _ _ hx.support hy.support hp ex.forward ey.reverse
  have kl₂ := kl_bridge _ _ _ hy.support hx.support hp ey.forward ex.reverse
  have lr := crossed _ _ hy.support hx.support z x.leaf (read x.table) B.b
    (hy.parents.trans hx.parents.symm) hx.decodes
  have rl := crossed _ _ hx.support hy.support z y.leaf (read y.table) B.b
    (hx.parents.trans hy.parents.symm) hy.decodes
  unfold score
  linarith only [pay, cl, cr, kl₁, kl₂, lr, rl, hx.stop, hy.stop, B.fits]

section Signals

open SampleCompression.Signal

variable [Fintype W]

structure Family (W I A T E : Type) [Fintype W] [Fintype A] where
  law : Law W
  mark : W → Option I
  run : W → Run I A T E

variable (B p₀) (F : Family W I A T E)

def stable (x y : W) : Prop :=
  ∀ k, F.mark x = some k → F.mark y = some k →
    Future (F.run x).path (F.run y).path B.δ

def fiber : Fiber I W where
  path := F.law.prob
  nonneg := F.law.nonneg
  normalized := F.law.total
  mark := F.mark
  bad x y := decide (¬ (Estimates B p₀ (F.run x) ∧ Estimates B p₀ (F.run y) ∧
    stable B F x y))

def posteriorLaw (k : I) (hp : 0 < (fiber B p₀ F).p k) : Law W where
  prob := (fiber B p₀ F).posterior k
  nonneg := (fiber B p₀ F).posterior_nonneg k
  total := (fiber B p₀ F).posterior_sum k hp

def meanLaw (k : I) (hp : 0 < (fiber B p₀ F).p k) : Law A :=
  blend (posteriorLaw B p₀ F k hp) (fun x => (F.run x).path.final)

omit [DecidableEq T] [Fintype T] in
theorem in_support (k : I) (x : W) (hx : 0 < (fiber B p₀ F).posterior k x) :
    0 < F.law.prob x ∧ F.mark x = some k := by
  have h : 0 < (fiber B p₀ F).block k x := by
    by_contra! h
    exact (not_le_of_gt hx) (div_nonpos_of_nonpos_of_nonneg h ((fiber B p₀ F).p_nonneg k))
  simp only [Fiber.block, fiber] at h
  by_cases e : F.mark x = some k
  · exact ⟨by simpa [e] using h, e⟩
  · simp [e] at h

variable {B p₀ F} [Fintype Y]

theorem choose_list (h₀ : positive p₀) (hs : ∀ x, 0 < F.law.prob x → F.mark x = some k →
    Stopped B p₀ ref z read k (F.run x)) (hp : 0 < (fiber B p₀ F).p k)
    (accepted : ¬ 1 / 2 < (fiber B p₀ F).conditionalBad k) :
    ∃ x, 0 < F.law.prob x ∧ F.mark x = some k ∧
      B.a / 68 ≤ cond (meanLaw B p₀ F k hp) z (read (F.run x).table) := by
  let d := fiber B p₀ F
  let w := posteriorLaw B p₀ F k hp
  let r := meanLaw B p₀ F k hp
  let M := fun x => cond r z (read (F.run x).table)
  let support := univ.filter (fun x => 0 < w.prob x)
  have hne : support.Nonempty := by
    obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero (w.total.trans_ne one_ne_zero)
    exact ⟨x, mem_filter.mpr ⟨hx, (w.nonneg x).lt_of_ne h.symm⟩⟩
  obtain ⟨x, hx, hmax⟩ := exists_max_image support M hne
  have hx' := in_support B p₀ F k x (mem_filter.mp hx).2
  refine ⟨x, hx'.1, hx'.2, ?_⟩
  let f := fun u v => score z read (F.run u) (F.run v)
  have cmp : ∀ u v, 0 < d.posterior k u → 0 < d.posterior k v →
      d.bad u v = false → B.a / 17 ≤ f u v + f v u := by
    intro u v hu hv hn
    obtain ⟨pu, mu⟩ := in_support B p₀ F k u hu
    obtain ⟨pv, mv⟩ := in_support B p₀ F k v hv
    have hgood : Estimates B p₀ (F.run u) ∧ Estimates B p₀ (F.run v) ∧ stable B F u v := by
      simpa [d, fiber] using hn
    exact cross_entropy h₀ (hs u pu mu) (hs v pv mv) hgood.1 hgood.2.1 (hgood.2.2 k mu mv)
  have ub : ∀ u, 0 < d.posterior k u → (∑ v, d.posterior k v * f u v) ≤ M x := by
    intro u hu
    exact (concavity w (fun v => (F.run v).path.final) z (read (F.run u).table)).trans
      (hmax u (mem_filter.mpr ⟨mem_univ _, hu⟩))
  have bound := d.quarter_bound k hp accepted f
    (div_nonneg B.a_nonneg (by norm_num)) (fun _ _ => cond_nonneg _ _ _) cmp ub
  exact (show B.a / 68 ≤ B.a / 17 / 4 by linarith).trans bound

variable [Fintype U]

def Selection (B : Budget I) (p₀ : Law A) (z : A → Z) (read : E → A → Y)
    (μ : Law U) (G : U → Family W I A T E) (ρ : ℝ) : Prop :=
  ∃ reject : U → I → Bool,
    (∑ u, μ.prob u * ∑ k, if reject u k then (fiber B p₀ (G u)).p k else 0) ≤ ρ ∧
    ∀ u, 0 < μ.prob u → ∀ k, reject u k = false →
      ∀ hp : 0 < (fiber B p₀ (G u)).p k,
      ∃ x, 0 < (G u).law.prob x ∧ (G u).mark x = some k ∧
        B.a / 68 ≤ cond (meanLaw B p₀ (G u) k hp) z (read ((G u).run x).table)

theorem permanent (μ : Law U) (G : U → Family W I A T E) (r : U → I → A → ℝ)
    (h₀ : positive p₀)
    (stops : ∀ u, 0 < μ.prob u → ∀ k x, 0 < (G u).law.prob x → (G u).mark x = some k →
      Stopped B p₀ (r u) z read k ((G u).run x))
    {ε : ℝ} (bad : originalFailure μ.prob (fun u => fiber B p₀ (G u)) ≤ ε) :
    Selection B p₀ z read μ G (2 * √((Fintype.card I : ℝ) * ε)) := by
  let D := fun u => fiber B p₀ (G u)
  refine ⟨fun u k => decide (1 / 2 < (D u).conditionalBad k), ?_, ?_⟩
  · simp only [decide_eq_true_eq]
    exact (paired_over_half μ.prob D μ.nonneg μ.total).trans
      (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg _))) (by norm_num))
  · intro u hu k good hp
    exact choose_list h₀ (stops u hu k) hp (of_decide_eq_false good)

end Signals

end SampleCompression.Permanent
end
