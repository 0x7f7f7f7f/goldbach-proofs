import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.ShearEnergy
-- SPDX-License-Identifier: Apache-2.0

section
/-! Marginals and invariance of the integrated activation. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Integrated
open Transport Finset
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β I J Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z] {q : ℕ} {n V h δ : ℝ}
  (R : Session X α β q n V) (hh : 0 < h)
  {g : Bip I J Y Z δ} (D : Diagram g X)

lemma invariant (z : J×Z) (o p : I×Y → Obs α) (e : Equiv.Perm α)
    (h : ∀ y, 0 < g.f y z → o y = (p y).comap e) :
    (action R hh (D.incident z)).C o = (action R hh (D.incident z)).C p := by
  funext U
  change whole .. = whole ..
  unfold whole
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact congrFun (D.pay_incident_inv (threshold hh t) R.arena z (fun y => (o y).fst)
    (fun y => (p y).fst) (e.prodCongr (Equiv.refl _)) (fun y hy => by rw [h y hy];rfl)) U

variable [Nonempty I]

lemma total_budget (hd : δ ≤ 1) : (action R hh D.S).budget ≤ 4*h^2 := by
  rw [budget]
  have hx := rate_mul_sum_le (I := I) (f := fun y => codim (D.S y)) hh.le
    (b := 2) (fun i => (D.sum_S_le i).trans (by linarith))
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*h)).trans_eq (by ring)

include hh in
lemma sum_bound {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ → ℝ) {M : ℝ}
    (hi : ∀ a b, IntervalIntegrable (f a b) volume (-h) h)
    (hb : ∀ t, ∑ a, ∑ b, |f a b t| ≤ M) :
    ∑ a, ∑ b, |∫ t in -h..h, f a b t| ≤ 2*h*M := by
  have hn := neg_le_self hh.le
  have hg (a) : IntervalIntegrable (fun t => ∑ b, |f a b t|) volume (-h) h := by
    rw [show (fun t => ∑ b, |f a b t|) = ∑ b, (fun t => |f a b t|) by funext t; simp]
    exact IntervalIntegrable.sum _ (fun b _ => (hi a b).abs)
  have hu : IntervalIntegrable (fun t => ∑ a, ∑ b, |f a b t|) volume (-h) h := by
    rw [show (fun t => ∑ a, ∑ b, |f a b t|) = ∑ a, (fun t => ∑ b, |f a b t|) by funext t; simp]
    exact IntervalIntegrable.sum _ (fun a _ => hg a)
  have he := intervalIntegral.integral_mono hn hu (intervalIntegrable_const (c := M)) hb
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,
    intervalIntegral.integral_finsetSum (fun a _ => hg a)] at he
  apply le_trans _ he
  apply sum_le_sum
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun b _ => (hi a b).abs)]
  exact sum_le_sum fun b _ => intervalIntegral.abs_integral_le_integral_abs hn

variable {g₂ : Bip I (Fin 2) Y Z δ} (D₂ : Diagram g₂ X)
  {κ : Type*} [LinearOrder κ]

lemma spread (hd : δ ∈ Set.Icc (0:ℝ) 1) (o : I×Y → Obs α) (k : I×Y ↪ κ) :
    ∑ y, ∑ z, |marginal k ((action R hh (D₂.incident (0,z))).C o) y -
      g₂.f y (0,z) * marginal k ((action R hh D₂.S).C o) y| ≤ 80*h^2*δ := by
  let m (y : I×Y) (z : Z) (t : ℝ) :=
    marginal k (levelAct R hh (D₂.incident (0,z)) o t) y -
      g₂.f y (0,z) * marginal k (levelAct R hh D₂.S o t) y
  have a y z := marginal_int R hh (D₂.incident (0,z)) o k y
  have b y z := (marginal_int R hh D₂.S o k y).const_mul (g₂.f y (0,z))
  have eq (y z) : marginal k ((action R hh (D₂.incident (0,z))).C o) y -
      g₂.f y (0,z) * marginal k ((action R hh D₂.S).C o) y =
        ∫ t in -h..h, m y z t := by
    unfold m
    rw [intervalIntegral.integral_sub (a y z) (b y z),intervalIntegral.integral_const_mul,
      marginal_eq,marginal_eq]
  simp_rw [eq]
  apply (sum_bound hh m (M := 40*h*δ) (fun y z => (a y z).sub (b y z)) ?_).trans_eq
  · ring
  intro t
  exact D₂.distribution_first (threshold hh t) R.arena (fun y => (o y).fst) k hd

end Integrated

end
end HeckeResearch.Readings
end

section
/-! The full integrated activation is a constant minus half the energy, up to rank errors. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Integrated
open Transport Finset
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β I J Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z] {q : ℕ} {n V h δ : ℝ}
  (R : Session X α β q n V) (hh : 0 < h)
  {g : Bip I J Y Z δ} (D : Diagram g X)

variable [Nonempty I] (o : I×Y → Obs α)

lemma trace_estimate :
    |(R.source D hh o).d ⊤| ≤ h*δ := by
  rw [Ensemble.d]
  apply (abs_expect_le ..).trans
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  rw [Score.deg_top]
  have he : deficit (fun y => D.S (i,y)) ≤ δ := by
    rw [deficit,D.inf_S i,size_bot]
    linarith only [D.sum_S_le i]
  exact (R.trace hh.le (fun y => D.S (i,y)) (fun y => (o (i,y)).fst)).trans
    (mul_le_mul_of_nonneg_left he hh.le)

lemma identity_at (hd : 0 ≤ δ) (t : ℝ) (ht : |t| ≤ h) :
    let E := R.source D hh o
    |E.gain E.mean t + levelAct R hh D.S o t univ - min h (h-t)| ≤ h*δ := by
  let E := R.source D hh o
  have eq : levelAct R hh D.S o t univ = E.price t := by
    rw [levelAct,pay_univ,Session.source_price]
    have e : (threshold hh t).t = t := by
      rw [threshold]
      simp only [min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]
    rw [e]
    rfl
  have ee : E.price (-h) = h - E.d ⊤ := by
    rw [E.price_eq,show E.mean.level (-h) = ⊤ from E.top,Ensemble.bid,R.topZ]
    ring
  change |E.gain E.mean t + _ - _| ≤ _
  rw [eq,E.gain_eq,R.topZ,ee,mul_one,sub_add_cancel]
  split
  next ha =>
    rw [min_eq_left (by linarith),sub_right_comm,sub_self,zero_sub,abs_neg]
    exact trace_estimate R hh D o
  next ha =>
    rw [min_eq_right (by linarith),sub_self,abs_zero]
    positivity

def reference (h : ℝ) := ∫ t in -h..h, min h (h-t)

lemma total_energy (hd : 0 ≤ δ) :
    |(R.source D hh o).energy / 2 + (action R hh D.S).C o univ - reference h| ≤
      2*h^2*δ := by
  let E := R.source D hh o
  have hn := neg_le_self hh.le
  have hi := (E.layer E.mean_l2).1.intervalIntegrable (a := -h) (b := h)
  have hx : IntervalIntegrable (fun t => min h (h-t)) volume (-h) h :=
    (by fun_prop : Continuous (fun t => min h (h-t))).intervalIntegrable ..
  have he : E.energy / 2 = ∫ t in -h..h, E.gain E.mean t := by
    rw [Ensemble.energy,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      intervalIntegral.integral_of_le hn,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => E.support ht)]
  change |E.energy / 2 + whole R hh D.S o univ - reference h| ≤ _
  rw [he,whole,reference,← intervalIntegral.integral_add hi (integrable R hh D.S o univ),
    ← intervalIntegral.integral_sub (hi.add (integrable R hh D.S o univ)) hx]
  rw [← Real.norm_eq_abs]
  have hz : 2*h^2*δ = h*δ * |h - -h| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)]
    ring
  rw [hz]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  rw [Set.uIoc_of_le hn] at ht
  exact identity_at R hh D o hd t (abs_le.mpr ⟨ht.1.le,ht.2⟩)

end Integrated

end
end HeckeResearch.Readings
end

section
/-! Uniform endpoint bounds for integrated activations, allowing a subset of exceptional sources. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Drift
open Transport Transport.Cube Finset

variable {P B : Type} [Fintype P] (A : Activation P B)

omit [Fintype P] in
lemma add_set (o : P → B) (U V : Finset P) :
    A.C o (V ∪ U) ≤ A.C o V + ∑ x ∈ U, A.cap x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx h =>
    rw [Finset.union_insert,Finset.sum_insert hx]
    have hi := A.cap_bound o (V ∪ U) x
    rw [increment_eq] at hi
    linarith only [hi,h]

lemma range (o : P → B) : 0 ≤ A.C o univ ∧ A.C o univ ≤ A.budget := by
  have he := (A.sub o).empty
  constructor
  · exact he.ge.trans ((A.sub o).mono (empty_subset _))
  simpa only [Activation.budget,empty_union,he,zero_add] using add_set A o univ ∅

lemma cost_subset (o p : P → B) (U : Finset P) (hp : ∀ y ∉ U, o y = p y) :
    A.C p univ - A.C o univ ≤ ∑ y ∈ U, A.cap y := by
  have he := A.congr Uᶜ (o := p) (o' := o) fun y hy => (hp y (mem_compl.mp hy)).symm
  have h := add_set A p U Uᶜ
  rw [Finset.union_comm,show U ∪ Uᶜ = univ by ext; simp,he] at h
  linarith only [h,(A.sub o).mono (subset_univ Uᶜ)]

variable {ρ : Type} [MeasurableSpace ρ] [Finite ρ] [MeasurableSingletonClass ρ]
  [Nonempty ρ] {ι : Type} [Fintype ι] (W : ι → P → ℝ)
  (s : Schedule ℝ Unit P B ρ ℤ)
  (hs : Measurable s.stamp) (x : P → ℝ)

include hs in
lemma close {u e : ℝ}
    (hc : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit P ρ),
      |A.C (s.label p (x + theta W t)) univ - u| ≤ e) :
    |bar W (s.smooth A) x - u| ≤ A.budget*s.grid.deficit + e := by
  apply ((s.smooth_nice A hs).regular W).endpoint
  intro t
  exact s.endpoint A hs _ _ _ (hc t)

include hs in
lemma above {u : ℝ}
    (hc : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit P ρ),
      A.C (s.label p (x + theta W t)) univ ≤ u) :
    bar W (s.smooth A) x ≤ u + A.budget*s.grid.deficit := by
  have he : |bar W (s.smooth A) x - u/2| ≤ A.budget*s.grid.deficit + u/2 := by
    apply close A W s hs x
    intro t p
    have hp := hc t p
    have hb := (range A (s.label p (x + theta W t))).1
    rw [abs_le]
    constructor <;> linarith only [hp,hb]
  linarith only [(abs_le.mp he).2]

include hs in
lemma below {u : ℝ}
    (hc : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit P ρ),
      u ≤ A.C (s.label p (x + theta W t)) univ) :
    u - A.budget*s.grid.deficit ≤ bar W (s.smooth A) x := by
  have he : |bar W (s.smooth A) x - (u+A.budget)/2| ≤
      A.budget*s.grid.deficit + (A.budget-u)/2 := by
    apply close A W s hs x
    intro t p
    have hp := hc t p
    have hb := (range A (s.label p (x + theta W t))).2
    rw [abs_le]
    constructor <;> linarith only [hp,hb]
  linarith only [(abs_le.mp he).1]

end Drift

end
end HeckeResearch.Readings
end

section
/-! Averaged motion along exact local periods with one real coordinate per source. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Drift
open Transport Transport.Cube Finset
variable {I Y Z ρ ι α : Type} [Fintype I] [Nonempty I] [Fintype Y] [Fintype Z]
  [Finite ρ] [AddCommGroup ρ] [Fintype ι] {δ vel : ℝ}
  {g : Bip I (Fin 2) Y Z δ} {s : Schedule ℝ Unit (I×Y) (Obs α) ρ ℤ}

structure Flight (g : Bip I (Fin 2) Y Z δ) (s : Schedule ℝ Unit (I×Y) (Obs α) ρ ℤ)
    (ι : Type) (vel : ℝ) where
  W : ι → I×Y → ℝ
  ω : Z → I×Y → ℝ
  nn : 0 ≤ vel
  bound : ∀ z y, ‖ω z y‖ ≤ vel
  period : ∀ z, ∃ (a : ι) (c : ℝ) (shift : ρ) (e : Equiv.Perm α), ω z = (c : ℝ) • W a ∧
    ∀ y, 0 < g.f y (0,z) → ∀ row j, s.token y (row + shift) (s.stamp (j + W a y)) =
      (s.token y row (s.stamp j)).comap e

variable (F : Flight g s ι vel)

def Flight.weighted (y : I×Y) := ∑ z, g.f y (0,z) • F.ω z y

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {β : Type} {q : ℕ} {n V h : ℝ} (R : Session X α β q n V) (hh : 0 < h)
  (D : Diagram g X)
variable [MeasurableSpace ρ] [MeasurableSingletonClass ρ]

omit [Nonempty I] [Fintype ι] in
lemma span (z : Z) :
    F.ω z ∈ Submodule.span ℝ (F.W '' {a | Function.Periodic
      (s.smooth (Integrated.action R hh (D.incident (0,z)))) (F.W a)}) := by
  obtain ⟨a,c,b,e,hw,he⟩ := F.period z
  rw [hw]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,?_,rfl⟩)
  apply s.period _ _ (fun _ => b)
  intro row J
  exact Integrated.invariant R hh D _ _ _ e (fun y hy => he y hy _ _)

lemma motion (hs : Measurable s.stamp) (hd : δ ∈ Set.Icc (0:ℝ) 1) :
    let A := Integrated.action R hh D.S
    |bar F.W (s.smooth A) F.weighted - bar F.W (s.smooth A) 0| ≤
      80*h^2*δ * (s.grid.lip * vel) := by
  let A := Integrated.action R hh D.S
  let L := fun z => Integrated.action R hh (D.incident (0,z))
  exact (s.smooth_nice A hs).motion (fun z => s.smooth_nice (L z) hs) F.W
    (s.direction A hs L (fun y z => g.f y (0,z)) F.weighted F.ω _ _ (fun _ => rfl)
      F.nn F.bound (Integrated.spread R hh D hd)) (span F R hh D)

end Drift

end
end HeckeResearch.Readings
end

section
/-! The change of energy is controlled by discrepancies, rounding and the mass of exceptions. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Drift
open Transport Transport.Cube Finset
variable {I Y Z ρ ι α : Type} [Fintype I] [Nonempty I] [Fintype Y] [Fintype Z]
  [Finite ρ] [AddCommGroup ρ] [Fintype ι] {δ vel : ℝ}
  {g : Bip I (Fin 2) Y Z δ} {s : Schedule ℝ Unit (I×Y) (Obs α) ρ ℤ}
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {β : Type} {q : ℕ} {n V h : ℝ} (R : Session X α β q n V) (hh : 0 < h)
  (D : Diagram g X)

def Small (g : Bip I (Fin 2) Y Z δ) (η : ℝ) (U : Finset (I×Y)) :=
  ∀ i, ∑ y, (if (i,y) ∈ U then g.μ (i,y) else 0) ≤ η

lemma cap {U : Finset (I×Y)} {η : ℝ} (he : Small g η U) (hd : δ ≤ 1) :
    ∑ y ∈ U, (Integrated.action R hh D.S).cap y ≤ 4*h^2*η := by
  let f (y : I×Y) := if y ∈ U then codim (D.S y) else 0
  have hb (i : I) : ∑ y, f (i,y) ≤ η*2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (he i) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold f
    split
    · exact (D.S_le (i,y)).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hd]) (g.μ_pos _).le)
    simp
  have hsum := rate_mul_sum_le (f := f) hh.le hb
  simp only [f,Finset.sum_ite_mem,Finset.univ_inter] at hsum
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*h)).trans_eq
    (by ring : 2*h*(h*(η*2)) = 4*h^2*η))
  simp [Integrated.action,mul_sum]

variable (F : Flight g s ι vel)
def allowance (h δ η deficit lip vel : ℝ) :=
  8*h^2*δ + 8*h^2*η + 16*h^2*deficit + 160*h^2*δ*(lip*vel)

lemma travel {a b η : ℝ} {U : Finset (I×Y)}
    (hs : Measurable s.stamp) (hd : δ ∈ Set.Icc (0:ℝ) 1) (he : Small g η U)
    (ha : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit (I×Y) ρ),
      a ≤ (R.source D hh (s.label p (0 + theta F.W t))).energy)
    (hb : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit (I×Y) ρ),
      ∃ o, (∀ y ∉ U, s.label p (F.weighted + theta F.W t) y = o y) ∧
        (R.source D hh o).energy ≤ b) :
    a - b ≤ allowance h δ η s.grid.deficit s.grid.lip vel := by
  let : MeasurableSpace ρ := ⊤
  let A := Integrated.action R hh D.S
  let u := Integrated.reference h + 2*h^2*δ - a/2
  let v := Integrated.reference h - 2*h^2*δ - b/2 - 4*h^2*η
  have h₀ : bar F.W (s.smooth A) 0 ≤ u + A.budget*s.grid.deficit := by
    apply above A F.W s hs
    intro t p
    have ht := ha t p
    have hu := (abs_le.mp (Integrated.total_energy R hh D (s.label p (0 + theta F.W t)) hd.1)).2
    dsimp only [u,A]
    linarith only [ht,hu]
  have h₁ : v - A.budget*s.grid.deficit ≤ bar F.W (s.smooth A) F.weighted := by
    apply below A F.W s hs
    intro t p
    obtain ⟨o,ho,ht⟩ := hb t p
    have hu := (abs_le.mp (Integrated.total_energy R hh D o hd.1)).1
    have hx := (cost_subset A _ o U ho).trans (cap R hh D he hd.2)
    dsimp only [v,A] at *
    linarith only [ht,hu,hx]
  have hm := (abs_le.mp (motion F R hh D hs hd)).2
  have hdg : 0 ≤ s.grid.deficit := by unfold Grid.deficit; positivity
  have hbd := mul_le_mul_of_nonneg_right (Integrated.total_budget R hh D hd.2) hdg
  unfold allowance
  dsimp only [u,v,A] at h₀ h₁
  linarith only [h₀,h₁,hm,hbd]

end Drift

end
end HeckeResearch.Readings
end

section
/-! Comparing the start and finish using two diagrams with compatible sources. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Drift
open Transport Transport.Cube Finset
variable {Y Z Z' ρ ι α : Type} [Fintype Y] [Fintype Z] [Fintype Z']
  [Finite ρ] [AddCommGroup ρ] [Fintype ι]
  {q r T B F T' b : ℕ} {d δ n V h ε η vel : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {s : Schedule ℝ Unit (Fin (r+1) × Y) (Obs α) ρ ℤ} {W : Flight g' s ι vel}

def initial (r T B F : ℕ) (n V d ε h : ℝ) :=
  Trial.lower r T B F n -
    (Trial.fac r ^ 2 * prefixError V (5*d) h + 2*(Trial.fac r * pairError V d h ε)) -
      4*h^2*d

def final (r T b : ℕ) (n V d ε h : ℝ) :=
  (1 + 5*d) * (Trial.lastBound r T b n + 9*tail V h) + 75*h^2*(5*d)
    + 24*h^2*d + 32*h*√ε + 4*h^2*d

structure Passage (q T B F T' b : ℕ) (V ε η : ℝ)
    (g : Bip (Fin (r+1)) (Fin r) Y Z d) (W : Flight g' s ι vel) : Prop where
  stamp : Measurable s.stamp
  start : ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit (Fin (r+1) × Y) ρ),
    Nonempty (Trial.Start q T B F V ε g (s.label p (0 + theta W.W t)))
  finish : ∃ U, Small g' η U ∧
    ∀ (t : ι → UnitAddCircle) (p : Schedule.Phase Unit (Fin (r+1) × Y) ρ),
      ∃ o u j, (∀ y ∉ U, s.label p (W.weighted + theta W.W t) y = o y) ∧
        Shear (g := g) V ε j o u ∧ Nonempty (Trial.Finish q T' b u)

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {β : Type} (R : Session X α β q n V) (hr : Robust R) (D : Diagram g X)
  (D' : Diagram g' X) (hle : D.S ≤ D'.S)
  (P : Passage q T B F T' b V ε η g W)

include hr hle P in
lemma compare (hh : 0 < h) (hd : d ∈ Set.Ico (0:ℝ) (1/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε) :
    initial r T B F n V d ε h - final r T' b n V d ε h ≤
      allowance h δ η s.grid.deficit s.grid.lip vel := by
  obtain ⟨U,hU,hu⟩ := P.finish
  refine travel R hh D' W P.stamp hδ hU ?_ ?_
  · intro t p
    obtain ⟨C⟩ := P.start t p
    have hc := C.lower_energy R D hr he hh hd.1 hd.2
    have hb := (abs_le.mp (R.compatible D hh D' hle (s.label p (0 + theta W.W t)))).2
    unfold initial
    linarith only [hc,hb]
  intro t p
  obtain ⟨o,u,j,ho,hu,⟨C⟩⟩ := hu t p
  refine ⟨o,ho,?_⟩
  have hc := C.upper_energy R D hh j
  have hf := final_cost R hr D ⟨hd.1,hd.2.le.trans (by norm_num)⟩ j o u hu hh
  have hb := (abs_le.mp (R.compatible D hh D' hle o)).1
  unfold final
  linarith only [hc,hf,hb]

end Drift

end
end HeckeResearch.Readings
end

section
/-! A finite arithmetic obstruction. The plateau construction follows RangeIsolation. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open H Rank Transport Transport.Cube

namespace Drift

private lemma inexpensive {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] :
    ∃ C, Rank.Cheap T C := by
  obtain ⟨p, hp, nu, -, one, -⟩ := Seam.exists_null_plateau (1/2)
  refine ⟨max 1 (max p.mu p.nu), le_max_left .., p.toProfile, hp, one,
    le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..), ?_⟩
  intro r w hr hw
  have nn : 0 ≤ r • p := smul_nonneg hr hp
  have e := Seam.energy_eq_zero.mpr (Seam.smul_mem_nulls r nu)
  exact ⟨T.rational_kernel_seam nn w, T.null_H1 nn e hw le_rfl⟩

def Limit (C : ℝ) : Prop :=
  ∀ {Y Z Z' ρ ι α : Type} [Fintype Y] [Fintype Z] [Fintype Z']
    [Finite ρ] [AddCommGroup ρ] [Fintype ι] [Finite α] [Nonempty α]
    {q r T B F T' b N : ℕ} {d δ n V h ε η vel : ℝ}
    {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
    {s : Schedule ℝ Unit (Fin (r+1) × Y) (BSD.Obs α) ρ ℤ} {W : Flight g' s ι vel},
    Passage q T B F T' b V ε η g W →
    0 < h → d ∈ Set.Ico (0:ℝ) (1/2) → δ ∈ Set.Icc (0:ℝ) 1 → 0 ≤ ε →
    0 < n → 1 ≤ Real.log q * n → q.Prime → Nat.card α = q ^ N → (N:ℝ) / n ≤ V →
    ∀ (t : ProfileData C g) (t' : ProfileData C g') (m : ℕ),
    t'.H = m * t.H → t.P = t'.P →
    initial r T B F n V d ε h - final r T' b n V d ε h ≤
      allowance h δ η s.grid.deficit s.grid.lip vel

theorem limit : ∃ C : ℝ, 1 ≤ C ∧ Limit C := by
  obtain ⟨A, _, _, _, T, _, _, _⟩ := tape_reference default (fun _ : Unit ↦ Pencil.line)
    (fun _ ↦ Pencil.line_isGeom.fit) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  obtain ⟨C, cheap⟩ := inexpensive T
  refine ⟨C,cheap.1,?_⟩
  intro Y Z Z' ρ ι α _ _ _ _ _ _ _ _ q r T₀ B F T' b N d δ n V h ε η vel g g' s W
    P hh hd hδ hε hn hsize hq hc hv t t' m hw hsrc
  obtain ⟨_, D, D', hle⟩ := Rank.both T cheap t t' m hw hsrc
  obtain ⟨deck⟩ := H.Good.deck A
  have : FinAlphabet α := FinAlphabet.of α
  have he : Nat.card (α × Unit) = q ^ N := by simp [Nat.card_prod,hc]
  have hv' : Real.log (Nat.card (α × Unit)) / (Real.log q * n) ≤ V := by
    have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
    rw [he,Nat.cast_pow,Real.log_pow,mul_comm _ (Real.log q),
      mul_div_mul_left _ _ hlog.ne']
    exact hv
  obtain ⟨R,hr⟩ := robust_session deck D.size_top hn hsize hq.two_le
    (Obs.Radix.of_prime_pow hq.isPrimePow he) hv'
  exact compare R hr D D' hle P hh hd hδ hε

end Drift

end
end HeckeResearch.Readings
end
