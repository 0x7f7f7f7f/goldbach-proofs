import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Relaxation

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10.UPLink

variable {ι : Type} {U : Ultrafilter ι} {W V : Coh} [W.Core]
  {u : UPBundle U (fun _ => W.G)} {g : u.D.Map V.G} [g.PP] [g.LengthPreserving]

variable {l : UPLink u g} {A : ι → W.C.Ob} {B : V.C.Ob}

/-- A finite perturbation of the source score has the expected supremum
    whenever the perturbation converges along every represented cut. -/
theorem score_limit [V.G.Complete]
    (h : DegRelax U l.Cut (fun i => W.D (A i)) (V.D B))
    (e : ∀ᶠ i in U, W.η.ob (A i) = l.src i)
    {f : ι → W.G.Cut → ℝ} {F : V.G.Cut → ℝ}
    (cont : ∀ {X Y}, l.Cut X Y → Tendsto (fun i => f i (X i)) U (𝓝 (F Y)))
    (hd : ∀ᶠ i in U, ((W.D (A i)).plus (f i)).Good)
    (hD : ((V.D B).plus F).Good) (t : ℝ) :
    Tendsto (fun i => ((W.D (A i)).plus (f i)).H t) U (𝓝 (((V.D B).plus F).H t)) := by
  let d i := (W.D (A i)).plus (f i)
  let D := (V.D B).plus F
  let X i := (d i).hi t
  have r : ∀ᶠ i in U, (W.D (A i)).Reg (X i) := hd.mono fun _ hi => hi.hi_reg t
  have host : ∀ᶠ i in U, X i ≤ (l.src i).full :=
    (r.and e).mono fun i z => by rw [← z.2]; exact (show W.Reg (A i) _ from z.1).le
  let Y := l.cut X
  have xy : l.Cut X Y := ⟨host, rfl⟩
  obtain ⟨Z, z⟩ := h.upper (x := D.hi t) (hD.hi_reg t)
  have low : Tendsto (fun i => (d i).score t (Z i)) U (𝓝 (D.H t)) := by
    rw [← (hD.hi_opt t).2]
    exact (z.lim.add (cont z.rep)).sub (z.rep.conv.const_mul t)
  have le : ∀ᶠ i in U, (d i).score t (Z i) - f i (X i) + t * len (X i) ≤
      (W.D (A i)).deg (X i) := by
    filter_upwards [hd, z.ev] with i hi hz
    have q : (d i).score t (Z i) ≤ (d i).score t (X i) :=
      (hi.score_le_H t hz).trans_eq (hi.hi_opt t).2.symm
    change _ ≤ (W.D (A i)).deg (X i) + f i (X i) - t * len (X i) at q
    linarith only [q]
  obtain ⟨v,hv,lim⟩ := h.finite_limit r
    ((low.sub (cont xy)).add (xy.conv.const_mul t)) le
  obtain ⟨hy,vy⟩ := h.lower xy r lim
  have upper : (V.D B).deg Y + F Y - t * len Y ≤ D.H t := hD.score_le_H t hy
  have eq : v + F Y - t * len Y = D.H t := by linarith only [hv, vy, upper]
  rw [← show v + F Y - t * len Y = ((V.D B).plus F).H t from eq]
  exact ((lim.add (cont xy)).sub (xy.conv.const_mul t)).congr'
    (hd.mono fun i hi => (hi.hi_opt t).2)

variable [V.Metric]

theorem full_limit
    (a : Adm U (fun _ => W) A) (e : ∀ᶠ i in U, W.η.ob (A i) = l.src i)
    (b : V.Bundle B) (f : V.η.ob B = l.tgt)
    (h : DegRelax U l.Cut (fun i => W.D (A i)) (V.D B)) :
    Tendsto (fun i => (W.D (A i)).deg (l.src i).full) U (𝓝 ((V.D B).deg l.tgt.full)) := by
  have ap : ∀ᶠ i in U, W.Reg (A i) (l.src i).full :=
    (a.bundle.and e).mono fun i z => by rw [← z.2]; exact z.1.reg_full
  have bp : V.Reg B l.tgt.full := by rw [← f]; exact b.reg_full
  obtain ⟨σ, hs⟩ := a.ui.ultralimit
  have lim : Tendsto (fun i => (W.D (A i)).deg (l.src i).full) U (𝓝 σ.moment) := by
    apply (SLaw.slMoment hs).congr'
    filter_upwards [a.bundle,e] with i bi ei
    rw [← ei, bi.slope_moment, Coh.D_deg, W.deg_full]
  have dl := (h.lower l.full_rep ap lim).2
  obtain ⟨X,hx⟩ := h.upper bp
  have le : (V.D B).deg l.tgt.full ≤ σ.moment := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t,ht⟩ := a.ui.tails hε
    have v := (hx.lim.sub (hx.rep.conv.const_mul (-t))).sub
      (lim.sub (l.full_rep.conv.const_mul (-t)))
    have le : (V.D B).deg l.tgt.full - -t * len l.tgt.full -
        (σ.moment - -t * len l.tgt.full) ≤ ε := by
      apply le_of_tendsto v
      filter_upwards [ht, a.bundle, hx.ev, e] with i z bi xi ei
      have ub := z.2
      rw [Coh.slope, bi.fullOn.put] at ub
      rw [← ei]
      exact (sub_le_sub (bi.good.score_le_H (-t) xi) le_rfl).trans ub
    linarith
  exact (le_antisymm dl le) ▸ lim

theorem tilt_limit
    (a : Adm U (fun _ => W) A) (e : ∀ᶠ i in U, W.η.ob (A i) = l.src i)
    (b : V.Bundle B) (f : V.η.ob B = l.tgt)
    (h : DegRelax U l.Cut (fun i => W.D (A i)) (V.D B))
    {n : ℕ} {xs : ∀ i, Fin n → (l.src i).Flag} {x : Fin n → l.tgt.Flag}
    (steps : ∀ j, ∃ p : Levels, p.Supports (x j) ∧ (∀ i, p.Supports (xs i j)) ∧
      ∀ t, l.Cut (fun i => (xs i j).atCut t) ((x j).atCut t)) :
    Tendsto (fun i => ((W.D (A i)).tilt (xs i)).slope) U (𝓝 (((V.D B).tilt x).slope)) := by
  have hs : ∀ᶠ i in U, ((W.D (A i)).tilt (xs i)).FullOn (l.src i).full :=
    (a.bundle.and e).mono fun i hi => (hi.1.fullOn' hi.2).tilt (xs i)
  have ht := (b.fullOn' f).tilt x
  let φ (i) (X : W.G.Cut) := ∑ j, pair (xs i j) (indic ((l.src i).full.bound X))
  let ψ (Y : V.G.Cut) := ∑ j, pair (x j) (indic (l.tgt.full.bound Y))
  have cont : ∀ {X Y}, l.Cut X Y → Tendsto (fun i => φ i (X i)) U (𝓝 (ψ Y)) := by
    intro X Y hX
    refine tendsto_finsetSum _ fun j _ => ?_
    obtain ⟨p,hp,hi,hc⟩ := steps j
    exact pair_limit hp hi hc hX
  apply SLaw.tendsto_of_call
  · rw [ht.mass]
    exact l.full_rep.conv.congr' (hs.mono fun i hi => hi.mass.symm)
  · rw [ht.moment]
    exact ((full_limit a e b f h).add (cont l.full_rep)).congr'
      (hs.mono fun i hi => hi.moment.symm)
  · intro t
    rw [ht.call]
    exact (score_limit h e cont (hs.mono fun _ hi => hi.toGood) ht.toGood t).congr'
      (hs.mono fun i hi => (hi.call t).symm)

end Conjectures.Bsd.RadcomC09C10.UPLink

namespace Conjectures.Bsd.RadcomC09C10.Ultra

variable {ι : Type} {U : Ultrafilter ι} {W V : Coh} [W.Core]
  {u : UPBundle U (fun _ => W.G)} {g : u.D.Map V.G} [g.PP] [g.LengthPreserving]

variable [g.Total] [g.Sym] [g.IsEquiv]
  (P : (ι → W.C.Ob) → UPLink u g → V.C.Ob → Prop)
  (typed : ∀ {A l B}, P A l B → Adm U (fun _ => W) A ∧
    (∀ᶠ i in U, W.η.ob (A i) = l.src i) ∧ V.Bundle B ∧ V.η.ob B = l.tgt)
  (onto : ∀ {B}, V.Bundle B → ∃ A l, P A l B)
  (relax : ∀ {A l B}, P A l B → DegRelax U l.Cut (fun i => W.D (A i)) (V.D B))
  (tensor : ∀ {A l B C m D}, P A l B → P C m D →
    P (fun i => A i * C i) (l.tensorLink m) (B * D))

include onto relax in
theorem metric [V.G.Complete] [FreeUl U] : V.Metric where
  complete := inferInstance
  closed b := by
    obtain ⟨a,l,h⟩ := onto b
    exact (relax h).closed_of_graph (l.closed_graph _)
  bdd b := by
    obtain ⟨a,l,h⟩ := onto b
    exact (relax h).bounded

include typed onto relax tensor in
theorem tiltCompat [V.Strict] [V.Metric] : V.TiltCompat := by
  apply Coh.TiltCompat.of_simple
  intro B D b d n
  obtain ⟨A,l,ha⟩ := onto b
  obtain ⟨C,m,hc⟩ := onto d
  obtain ⟨a,e,_,f⟩ := typed ha
  obtain ⟨c,k,_,q⟩ := typed hc
  rw [f,q]
  intro x y hx hy
  choose p xs px pi pc using fun j => l.lift_steps (hx j)
  choose r ys ry ri rc using fun j => m.lift_steps (hy j)
  have sx := UPLink.tilt_limit a e b f (relax ha) (x := x) (xs := fun i j => xs j i)
    (fun j => ⟨p j,px j,pi j,pc j⟩)
  have sy := UPLink.tilt_limit c k d q (relax hc) (x := y) (xs := fun i j => ys j i)
    (fun j => ⟨r j,ry j,ri j,rc j⟩)
  have ht := tensor ha hc
  obtain ⟨ac,ek,bd,fq⟩ := typed ht
  have xy := UPLink.tilt_limit ac ek bd fq (relax ht)
    (x := fun j => l.tgt.tensorFlag m.tgt (x j) (y j))
    (xs := fun i j => (l.src i).tensorFlag (m.src i) (xs j i) (ys j i))
    (fun j => UPLink.tensor_steps (px j) (pi j) (pc j) (ry j) (ri j) (rc j))
  refine tendsto_nhds_unique (xy.congr' ?_) (sx.mul sy)
  filter_upwards [a.bundle,c.bundle,e,k] with i ai ci ei ki
  exact Coh.TiltCompat.mul' ai ci ei ki _ _

include typed onto relax tensor in
theorem core [V.Strict] [V.G.Complete] [V.G.FreeShape] [FreeUl U] : Nonempty V.Core := by
  have : V.Metric := metric P onto relax
  have : V.TiltCompat := tiltCompat P typed onto relax tensor
  exact ⟨{ free := inferInstance }⟩

end Conjectures.Bsd.RadcomC09C10.Ultra
end
