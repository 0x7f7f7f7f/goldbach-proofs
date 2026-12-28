import Conjectures.TriangleLogSaving.Rv01.CJoint

noncomputable section
namespace TriangleRv01.Low.Setup
open Osc Complex Filter Topology
open PrimeRows (X)
variable {c : Case} (e : Setup c) (x : Point c) (y : X c.K) {D : Set ℂ} {z : ℂ}

lemma order_positive (h : Inner c.K z) (ha : c.wave e.q e.twist e.α (e.freeze x y) z = 0) :
    0 < analyticOrderNatAt (c.wave e.q e.twist e.α (e.freeze x y)) z := by
  have hn : analyticOrderAt (c.wave e.q e.twist e.α (e.freeze x y)) z ≠ ⊤ := by
    intro he
    apply Support.isolated e.legal h.zone e.q e.twist (c.scaleAt e.α) (e.freeze x y)
    apply Eventually.frequently
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact h.and (analyticOrderAt_eq_top.mp he)
  refine Nat.pos_of_ne_zero fun hm => ?_
  have he := Nat.cast_analyticOrderNatAt hn
  rw [hm,Nat.cast_zero] at he
  exact (analyticOrderAt_ne_zero.mpr ⟨e.field_an x y h.zone,ha⟩) he.symm

lemma field_finite (hc : IsCompact D) (hz : ∀ z ∈ D, Zone c.K z) :
    {z | z ∈ D ∧ c.wave e.q e.twist e.α (e.freeze x y) z = 0}.Finite := by
  by_contra he
  obtain ⟨z,hz',ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact he hc (fun _ hw => hw.1)
  exact Support.isolated e.legal (hz _ hz') e.q e.twist (c.scaleAt e.α) (e.freeze x y)
    ((accPt_iff_frequently_nhdsNE.mp ha).mono (fun w hw => ⟨hz w hw.1,hw.2⟩))

lemma zeros_eq (d : Room c) (D : Set ℂ) : zeros D (e.lit x y) = zeros D (e.subject x y) := by
  ext1 z
  simp only [zeros,Set.mem_setOf_eq,lit,mul_eq_zero,
    ofReal_ne_zero.mpr (zero_lt_one.trans_le d.gain_ge).ne',false_or]

lemma order_eq (d : Room c) (hz : Zone c.K (chart c.H e.center z)) :
    analyticOrderNatAt (e.lit x y) z =
      analyticOrderNatAt (c.wave e.q e.twist e.α (e.freeze x y)) (chart c.H e.center z) :=
  (analyticOrderNatAt_fun_const_mul (e.subj_an x y hz)
    (ofReal_ne_zero.mpr (zero_lt_one.trans_le d.gain_ge).ne')).trans
      (chart_ord d.H_pos (c.wave e.q e.twist e.α (e.freeze x y)) z)

lemma tabulate (d : Room c) {j : ℝ} (hj : Cell c.K e.center j) :
    Table (tile j 4) (e.lit x) where
  finite y := by
    rw [e.zeros_eq x y d]
    have hfin := e.field_finite x y ((tile_comp j 4).image (chart_ct c.H e.center))
      (by rintro _ ⟨z,hz',rfl⟩;exact (hj.close _ hz').inner.zone)
    exact (hfin.image (unwind c.H e.center)).subset fun z hs =>
      ⟨chart c.H e.center z, ⟨⟨z,hs.1,rfl⟩,hs.2⟩,unwind_chart d.H_pos z⟩
  order y z hZ := by
    rw [e.zeros_eq x y d] at hZ
    have h := (hj.close z hZ.1).inner
    rw [e.order_eq x y d h.zone]
    exact e.order_positive x y h hZ.2

end TriangleRv01.Low.Setup
