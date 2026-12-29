import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Chain

/-
SPDX-License-Identifier: Apache-2.0

The limiting function agrees off each cylinder with its prescribed
background. At the center its value belongs to all the height bands,
so continuity follows from the shrinking bound. It provides a point
missing every layer of the supposed cover.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter PiNat
namespace Chain

variable {d : Detector} (c : Chain d)

theorem assemble (t : ℝ) : ∃ f : K → ℝ, f d.p = t ∧
    ∀ i, Same d.p (c.box i).m (c.box i).u.eval f := by
  classical
  have one (q : K) :
      ∃ a : ℝ, (q = d.p → a = t) ∧
        ∀ i, q ∉ cylinder d.p (c.box i).m → (c.box i).u.eval q = a := by
    by_cases h : q = d.p
    · subst q
      exact ⟨t,fun _ => rfl,fun i hn => (hn (self_mem_cylinder _ _)).elim⟩
    obtain ⟨j,jq⟩ := c.outside h
    refine ⟨(c.box j).u.eval q,fun e => (h e).elim,fun i iq => ?_⟩
    rcases le_total i j with ij | ji
    · exact (c.antitone ij).same q iq
    · exact ((c.antitone ji).same q jq).symm
  choose f hf e using one
  exact ⟨f,hf d.p rfl,fun i q => e q i⟩

theorem on_band {f : K → ℝ} (inb : ∀ i, f d.p ∈ (c.box i).band)
    (off : ∀ i, Same d.p (c.box i).m (c.box i).u.eval f)
    (i : ℕ) {q : K} (hq : q ∈ cylinder d.p (c.box i).m) :
    f q ∈ (c.box i).band := by
  by_cases eq : q = d.p
  · exact eq.symm ▸ inb i
  obtain ⟨j,hj⟩ := c.outside eq
  rw [←off j q hj]
  rcases le_total i j with ij | ji
  · exact (c.antitone ij).bounds q hq hj
  · exact (hj (cylinder_anti d.p (c.antitone ji).length hq)).elim

theorem limit_cont {f : K → ℝ} (inb : ∀ i, f d.p ∈ (c.box i).band)
    (off : ∀ i, Same d.p (c.box i).m (c.box i).u.eval f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases eq : q = d.p
  · subst q
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨i,hi⟩ := c.small_width ep
    filter_upwards [(isOpen_cylinder (fun _ => Bool) d.p (c.box i).m).mem_nhds
      (self_mem_cylinder _ _)] with q hq
    obtain ⟨qa,qb⟩ := c.on_band inb off i hq
    obtain ⟨pa,pb⟩ := inb i
    refine lt_of_le_of_lt ?_ hi
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by unfold Box.width; linarith, sub_le_sub qb pa⟩
  obtain ⟨i,hi⟩ := c.outside eq
  apply ((c.box i).u.property.1.continuousAt (x := q)).congr
  filter_upwards [(cyl_clopen d.p (c.box i).m).1.isOpen_compl.mem_nhds hi] with r hr
  exact off i r hr

theorem in_space {z : ℝ} (zok : ∀ i, z ∈ (c.box i).base)
    {f : K → ℝ} (inb : ∀ i, f d.p ∈ (c.box i).band)
    (off : ∀ i, Same d.p (c.box i).m (c.box i).u.eval f) :
    admissible (z,f) := by
  refine ⟨c.limit_cont inb off,?_⟩
  intro q n g gr
  change f q ≠ cut n g
  by_cases eq : q = d.p
  · subst q
    intro h
    exact (c.next n).clear z (zok (n+1)) g gr (h ▸ inb (n+1))
  obtain ⟨i,hi⟩ := c.outside eq
  obtain ⟨r,eqr⟩ := (c.box i).u.property.2 q
  have h : f q = (r : ℝ) := (off i q hi).symm.trans eqr
  rw [h]
  exact ((cut_irr n g).ne_rat r).symm

include c in
theorem impossible : False := by
  obtain ⟨z,hz⟩ := c.base_ex
  obtain ⟨t,ht⟩ := c.band_ex
  obtain ⟨f,fp,off⟩ := c.assemble t
  have inb : ∀ i, f d.p ∈ (c.box i).band := by rw [fp]; exact ht
  let y : Y := ⟨(z,f),c.in_space hz inb off⟩
  obtain ⟨n,hn⟩ := d.cover y
  exact (c.next n).away y ⟨hz (n+1),off (n+1)⟩ hn

end Chain

theorem not_mu : ¬Mu Y := by
  intro h
  obtain ⟨d⟩ := get_detector h
  obtain ⟨c⟩ := chain_ex d
  exact c.impossible

end SplitGraph
