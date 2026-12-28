import Conjectures.TriangleLogSaving.Rv01.CWingBound

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc Complex
open scoped Classical ComplexConjugate
variable {c : Case} {d : Room c} {e : Setup c} {x : Point c} {r : ℕ}

def seed (e : Setup c) (x : Point c) (r : ℕ) (i : Index c) :=
  e.eta r * e.component x 0 r i

lemma seed_eq (hr : 0 < r) (i : Index c) :
    e.seed x r i = if i ∈ held c r then
      e.eta r * (e.main.full x).term 0 i else 0 := by
  rw [seed,e.component_eq]
  simp [slide]

lemma freq_part (c : Case) (hr : 0 < r) (i : Index c) :
    freq c.H (r*Many.part i) = freq c.H r-Real.log (Many.part i)/c.H := by
  rw [freq,loc,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
    (Nat.cast_ne_zero.mpr (Many.part_pos i).ne'),freq,loc,add_div,sub_add_eq_sub_sub]

lemma plus_sum (p : Ray) (hr : 0 < r) (k : Bool) :
    e.simple x p.1 r I k =
      ∑ i, e.seed x r i *
        beam (node 0 p) I k (freq c.H r - Real.log (Many.part i)/c.H) := by
  simp only [seed_eq hr,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun i hi => ?_
  rw [e.simple_plus x p hr hi,freq_part _ hr,beam,mul_assoc]

lemma minus_sum (p : Ray) (hr : 0 < r) (k : Bool) :
    e.simple x p.1 r (-I) k =
      ∑ i, conj (e.seed x r i) *
        beam (-node 0 p) (-I) k (freq c.H r - Real.log (Many.part i)/c.H) := by
  simp only [seed_eq hr,apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun i hi => ?_
  rw [e.simple_minus x p hr hi,freq_part _ hr,beam,mul_assoc]

variable (h : e.Fit d x)
include h

lemma Fit.simple_bd (p : Ray) (hp : Site c.K e.center p.1) (hr : 0 < r)
    (hk : r ≤ c.K) {s : ℂ} (hs : s=I ∨ s= -I) (k : Bool) :
    ‖e.simple x p.1 r s k‖ ≤ d.b.w 18 := by
  have he : Prefix Many.part (e.seed x r) (d.b.w 12) :=
    (h.component_prefix 0 r).twist (e.eta_norm _)
  have ht : |(node 0 p).re| ≤ 4 := by
    simpa [node,Osc.slide,mul_comm I] using hp.thin
  have hn : ‖node 0 p‖ ≤ 30*c.H := by
    simpa [node,Osc.slide,Case.H] using hp.width
  rcases hs with rfl|rfl
  · rw [plus_sum p hr]
    refine d.beam_bound (abs_le.mp ht).2 hn norm_I k hr hk he ?_
    intro i hi
    by_contra hh
    exact hi (by rw [seed_eq hr,ite_eq_right hh])
  rw [minus_sum p hr]
  refine d.beam_bound (z:= -node 0 p) (by rw [neg_re];linarith [(abs_le.mp ht).1])
    (by rw [norm_neg];exact hn) (by rw [norm_neg,norm_I]) k hr hk he.bar ?_
  intro i hi
  by_contra hh
  exact hi (by rw [seed_eq hr,ite_eq_right hh,map_zero])

lemma Fit.wing_bd {z : ℂ} (hp : Site c.K e.center z) (hr : 0 < r)
    {s : ℂ} (hs : s=I ∨ s= -I) (k : Bool) :
    ‖e.wing x z r s k‖ ≤ d.b.w 1000 := by
  by_cases hk : r ≤ c.K
  · have he := h.simple_bd (z,0,0,0) hp hr hk hs k
    refine (norm_le_norm_sub_add _ (e.simple x z r s k)).trans ?_
    exact d.b.add_le ((e.wing_error x d hp hr hs k).trans
      ((c.b.small (by decide : (-5000000000000:ℤ) ≤ 0)).trans d.b.w0.ge))
      he (by decide) (by decide)
  have he : held c r = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact hk ((Nat.le_mul_of_pos_right _ (Many.part_pos i)).trans (held_mem.mp hi).2)
  rw [wing,he,sum_empty,norm_zero]
  exact d.b.nn _

end TriangleRv01.Low.Setup
