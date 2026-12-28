import Conjectures.TriangleLogSaving.Rv01.CBad

noncomputable section
namespace TriangleRv01
open Low

theorem coarse (sv : SieveGoal) (su : SupportGoal) : CoarseGoal := by
  refine (((stock 10000000000000000).and Support.screens).and
    (EventuallyFor.and sv su)).imp ?_
  rintro c hc ⟨⟨⟨d,hs,hm⟩,hw⟩,hv,hr,_⟩ j hj q hq a t ht
  obtain ⟨B,hB⟩ := hw j ((Nat.lt_succ_self _).trans hj.2)
  let e : Setup c := ⟨hc,center c j,q,hq,a,t,ht⟩
  let u : Setup c := ⟨hc,center c j,q,hq,0,t,ht⟩
  exact averaging (e:=e) (u:=u) hB hr hj hs hv le_rfl hm rfl rfl

end TriangleRv01
end

noncomputable section
namespace TriangleRv01
open Finset MeasureTheory
open PrimeRows (X μ)
open Many (Tune)

namespace Case
variable (c : Case)

structure Solved : Prop where
  boundary : c.Boundary
  coarse : c.Coarse
  estimate : ∃ r : Rule, c.valid r ∧ c.ResponseControl r

def byWindow (j q : ℕ) (d : Tune) := c.read j (c.raw q d)
def jump (j : ℕ) (d : Tune) := c.byWindow j c.p d - c.byWindow j (c.p-1) d
def quote (r : Rule) (j : ℕ) (d : Tune) :=
  ∑ i ∈ range r.n, r.coeff i * c.respGap j d (r.atNode i)

variable {c} {j : ℕ} {r : Rule} {t : ℝ}
namespace Solved
variable (h : c.Solved)
include h

lemma price (hj : c.inside j) (hd : c.ResponseControl r) (d : Tune) :
    |c.jump j d - c.quote r j d| ≤ 3 * (c.H^500)⁻¹ := by
  have hk := (Nat.lt_succ_self _).trans hj.2
  have hl := (h.boundary j hk _ (Or.inl rfl) d).2.2 hj
  have hr := (h.boundary j hk _ (Or.inr rfl) d).2.2 hj
  have he := hd j hj d
  simp only [Rule.residual,smul_eq_mul] at he
  unfold jump byWindow quote
  unfold respGap at he ⊢
  exact abs_le.mpr (by
    rw [abs_le] at hl hr he
    constructor <;> linarith only [hl,hr,he])

lemma gap (hj : c.inside j) (d : Tune) (ht : t ∈ Set.Icc (0:ℝ) (3/5)) :
    |c.respGap j d t - c.respGap j 0 t| ≤ 2*c.b.w 2399700 := by
  have hl := h.coarse _ hj _ (Or.inl rfl) d _ ht
  have hr := h.coarse _ hj _ (Or.inr rfl) d _ ht
  unfold respGap
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add hl hr)

lemma quote_diff (hj : c.inside j) (hv : c.valid r) (d : Tune) :
    |c.quote r j d - c.quote r j 0| ≤ 2*c.b.w 2399730 / c.p := by
  unfold quote
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range r.n, |r.coeff i| * (2*c.b.w 2399700) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (h.gap hj d (hv.1 _ hi)) (abs_nonneg _)
    _ ≤ c.b.w 30 / c.p * (2*c.b.w 2399700) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hv.2 (mul_nonneg zero_le_two (c.b.nn _))
    _ = _ := by
      rw [show c.b.w 2399730 = c.b.w 30 * c.b.w 2399700 from (c.b.prod 30 2399700).symm]
      ring

lemma inner (hj : c.inside j) (d : Tune) :
    |c.jump j d - c.jump j 0| ≤ 2*c.b.w 2399730 / c.p + 6*(c.H^500)⁻¹ := by
  obtain ⟨r,hv,hd⟩ := h.estimate
  have hl := h.price hj hd d
  have hr := h.price hj hd 0
  have ht := h.quote_diff hj hv d
  rw [abs_le] at hl hr ht ⊢
  constructor <;> linarith only [hl,hr,ht]

lemma edge (hj : j < c.K) (d : Tune) :
    |c.jump j d - c.jump j 0| ≤ 4*c.H^100 := by
  have hh := fun q hq d => (h.boundary j hj q hq d).2.1
  unfold jump byWindow
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (hh _ (.inl rfl) d) (hh _ (.inr rfl) d)))
    ((abs_sub _ _).trans (add_le_add (hh _ (.inl rfl) 0) (hh _ (.inr rfl) 0)))).trans_eq
    (by ring))

end Solved
end Case

theorem solved (hs : SupportGoal) (hc : CoarseGoal) (hd : CharGoal)
    (hk : KernelGoal) (ht : TraceGoal) : EventuallyFor Case.Solved := by
  refine ((EventuallyFor.and hs hc).and ((EventuallyFor.and hd hk).and ht)).imp ?_
  rintro c _ ⟨⟨⟨hr,hb⟩,ha⟩,⟨⟨r,hv,hc'⟩,hm⟩,hw⟩
  exact ⟨hb,ha,r,hv,hw hr r hv (hm hr r hv hc')⟩

end TriangleRv01
