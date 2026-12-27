import Conjectures.Bsd.W28P709RoomTask.RoomLift.Transport

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM, degree convergence, arrows and the room theorem for coherent powers. -/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
namespace Conjectures.Bsd.RadcomC09C10.Ultra
variable {ι : Type} {U : Ultrafilter ι}
    {W V : Coh} [W.Core] [V.Core]
    {u : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V u}

namespace BLink
variable (a : L.BLink)

lemma full_pass : a.g.Cut (fun i => (W.η.ob (a.src i)).full) (V.η.ob a.tgt).full := by
  have e := (L.passLaw.typed a.pass).2.1
  apply UPLink.Cut.mkRep (e.mono fun i hi => by rw [hi])
  rw [u.data.cut_congr (e.mono fun i hi => congrArg Ob.full hi), u.data.cut_full a.g.fits,
    (L.passLaw.typed a.pass).2.2.2]
  exact a.g.toLink.cut_full

lemma tendsto_rank : Tendsto (fun i => W.r (a.src i)) U (𝓝 (V.r a.tgt)) :=
  a.full_pass.conv

private theorem exists_degree :
    ∃ d : ℝ, Tendsto (fun i => W.d (a.src i)) U (𝓝 d) := by
  have b := (L.passLaw.typed a.pass).1
  obtain ⟨C,hC⟩ := (L.passLaw.relax a.pass).bdd
  obtain ⟨t,ht⟩ := b.ui.2 1 zero_lt_one
  let M := -t * V.r a.tgt - 1
  have hm : ∀ᶠ i in U, M < -t * W.r (a.src i) :=
    (a.tendsto_rank.const_mul (-t)).eventually (eventually_gt_nhds (sub_one_lt _))
  have h : ∀ᶠ i in U, W.d (a.src i) ∈ Set.Icc (M-1) C := by
    filter_upwards [b.bundle,ht,hC,hm] with i hi e f q
    have up := f hi.reg_full
    rw [Coh.D_deg,W.deg_full] at up
    have low := e.2
    rw [hi.slope_put] at low
    have pos := hi.good.H_nonneg (-t)
    exact ⟨by linarith,up⟩
  obtain ⟨d,_,lim⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (s := Set.Icc (M-1) C) (U.map fun i => W.d (a.src i)) h
  exact ⟨d,lim⟩

/-- Only the put tail is needed to rule out a jump at the full cut. -/
theorem degree_limit :
    Tendsto (fun i => W.d (a.src i)) U (𝓝 (V.d a.tgt)) := by
  obtain ⟨d,hd⟩ := a.exists_degree
  have b := (L.passLaw.typed a.pass).1
  have c := (L.passLaw.typed a.pass).2.2.1
  have h := L.passLaw.relax a.pass
  have k : Tendsto (fun i => (W.D (a.src i)).deg (W.η.ob (a.src i)).full) U (𝓝 d) := by
    simpa only [Coh.D_deg,W.deg_full] using hd
  have dlo := (h.lower a.full_pass (b.bundle.mono fun _ hi => hi.reg_full) k).2
  rw [Coh.D_deg,V.deg_full] at dlo
  obtain ⟨x,hx⟩ := h.upper c.reg_full
  have dx : Tendsto (fun i => W.deg (a.src i) (x i)) U (𝓝 (V.d a.tgt)) := by
    simpa only [Coh.D_deg,V.deg_full] using hx.lim
  have lx : Tendsto (fun i => len (x i)) U (𝓝 (V.r a.tgt)) := hx.rep.conv
  have dhi : V.d a.tgt ≤ d := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨t,ht⟩ := b.ui.2 ε he
    have v := (dx.sub (lx.const_mul (-t))).sub (hd.sub (a.tendsto_rank.const_mul (-t)))
    have le : V.d a.tgt - -t * V.r a.tgt - (d - -t * V.r a.tgt) ≤ ε := by
      apply le_of_tendsto v
      filter_upwards [ht,b.bundle,hx.ev] with i e bi xi
      have ub := e.2
      rw [bi.slope_put] at ub
      exact le_trans (sub_le_sub (bi.good.score_le_H (-t) xi) le_rfl) ub
    linarith
  rwa [← le_antisymm dlo dhi]
end BLink
end Conjectures.Bsd.RadcomC09C10.Ultra

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
namespace Conjectures.Bsd.RadcomC09C10
variable {ι : Type} {U : Ultrafilter ι}
    {W V : Coh} [W.Core] [V.Core] {u : UPBundle U (fun _ => W.G)}
    {L : Ultra U (fun _ => W) V u}

namespace UPBundle
open Conjectures.Bsd.DiagFirst (fits_congr)
open Sheet.Arr
variable (u)

/-- Pair the identity with an arrow before or after taking the ultraproduct. -/
private theorem pair_id {f : ι → W.G.Arr} (hf : UP.FitsArr U (C := fun _ => W.G) f) :
    u.data.arr (fun i => (f i).src.id.pair (f i)) =
      (u.data.arr f).src.id.pair (u.data.arr f) := by
  let X := fun i => (f i).src
  let Y := fun i => (f i).tgt
  let a := fun i => (X i).id.pair (f i)
  let p := fun i => (X i).fst (Y i)
  let q := fun i => (X i).snd (Y i)
  have fit := u.fits_plus hf.src hf.tgt
  have fa : UP.FitsArr U (C := fun _ => W.G) a := ⟨hf.src,fit⟩
  have fp : UP.FitsArr U (C := fun _ => W.G) p := ⟨fit,hf.src⟩
  have fq : UP.FitsArr U (C := fun _ => W.G) q := ⟨fit,hf.tgt⟩
  have t : (u.data.arr a).tgt = HasPlus.plus (u.data.ob X) (u.data.ob Y) :=
    (u.data.tgt_arr a).trans (u.ob_plus hf.src hf.tgt)
  have h1 : Arr.comp ((u.data.ob X).fst (u.data.ob Y)) (u.data.arr a) =
      (u.data.ob X).id := by
    rw [← u.data.arr_fst hf.src hf.tgt, ← u.data.arr_comp fp fa, ← u.data.arr_id hf.src]
    exact u.data.arr_congr (.of_forall fun i => Arr.fst_comp_pair (X i).id (f i))
  have h2 : Arr.comp ((u.data.ob X).snd (u.data.ob Y)) (u.data.arr a) =
      u.data.arr f := by
    rw [← u.data.arr_snd hf.src hf.tgt, ← u.data.arr_comp fq fa]
    exact u.data.arr_congr (.of_forall fun i => Arr.snd_comp_pair rfl rfl rfl)
  rw [u.data.src_arr]
  exact (Arr.pair_eta t).symm.trans (by rw [h1,h2])

theorem cut_graph {f : ι → W.G.Arr} (hf : UP.FitsArr U (C := fun _ => W.G) f) :
    u.data.cut (fun i => (f i).graph) = (u.data.arr f).graph := by
  have h : UP.FitsArr U (C := fun _ => W.G) (fun i => (f i).src.id.pair (f i)) :=
    ⟨hf.src,u.fits_plus hf.src hf.tgt⟩
  unfold Arr.graph Arr.im
  rw [u.data.cut_map h (.full h.src),u.data.cut_full h.src,← u.data.src_arr,u.pair_id hf]

end UPBundle

namespace UPLink
variable (l m : UPLink u L.g)

theorem add_link :
    ∃ n : UPLink u L.g, l.IsPlus m n ∧ n.toLink = HasPlus.plus l.toLink m.toLink := by
  let z := HasPlus.plus l.toLink m.toLink
  let P := fun i => Ob.plus (l.src i) (m.src i)
  have on : Sheet.Arr.On z.iso (L.g.ob (u.data.ob P)) (Ob.plus l.tgt m.tgt) := by
    erw [u.ob_plus l.fits m.fits]
    exact z.iso_on
  let n : UPLink u L.g := ⟨P,_,u.fits_plus l.fits m.fits,L.g.dom_all _,z.iso,on,z.isIso⟩
  refine ⟨n,⟨rfl,rfl,?_⟩,?_⟩
  · rw [u.data.arr_fst l.fits m.fits, u.data.arr_snd l.fits m.fits]
    rfl
  · apply Sheet.Map.Link.ext
    · exact u.ob_plus l.fits m.fits
    · rfl

end UPLink

namespace Ultra.BLink

variable (a b : L.BLink)

theorem lift_arrows {f : ι → W.C.Arr}
    (h : ∀ᶠ i in U, Sheet.Arr.On (f i) (a.src i) (b.src i)) :
    a.Arr b f (a.arr b f) := by
  have atp := L.passLaw.typed a.pass
  have btp := L.passLaw.typed b.pass
  let y := fun i => W.η.arr (f i)
  let z := a.g.arr b.g y
  have e : a.g.Arr b.g y z := by
    refine ⟨?_,rfl⟩
    filter_upwards [h,atp.2.1,btp.2.1] with i hi ai bi
    rw [← ai,← bi]
    exact W.η.arr_on hi
  obtain ⟨n,add,lk⟩ := UPLink.add_link (L := L) a.g b.g
  have ce : n.Cut (fun i => (y i).graph) z.graph := by
    apply UPLink.Cut.mkRep
    · filter_upwards [e.host] with i hi
      rw [add.1]
      exact hi.graph_le_full
    rw [lk,u.cut_graph e.fitted,Sheet.Map.Link.cut_graph _ _ e.typed,e.rep]
  have ps := L.passLaw.pass_plus n a.pass b.pass add
  have ev : ∀ᶠ i in U, W.Reg (Ob.plus (a.src i) (b.src i)) (y i).graph := by
    filter_upwards [h,atp.1.bundle,btp.1.bundle] with i hi ai bi
    exact W.reg_graph hi ai bi
  have lim : Tendsto (fun i => W.deg (Ob.plus (a.src i) (b.src i)) (y i).graph)
      U (𝓝 (V.d a.tgt)) := by
    apply a.degree_limit.congr'
    filter_upwards [h,btp.1.bundle] with i hi bi
    exact (W.deg_graph hi bi).symm
  obtain ⟨reg,bound⟩ := (L.passLaw.relax ps).lower ce ev lim
  have rat : V.Rational a.tgt b.tgt z := by
    refine ⟨atp.2.2.1,btp.2.2.1,?_,reg⟩
    rw [atp.2.2.2,btp.2.2.2,← e.rep]
    exact a.g.toLink.arr_on b.g.toLink _
  have int := rat.pole_le_iff.mp (sub_nonpos.mpr bound)
  refine ⟨h,V.lift_on ..,?_⟩
  change a.g.Arr b.g y (V.η.arr (V.lift a.tgt b.tgt z))
  rw [int.eta_lift]
  exact e

end Ultra.BLink
end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.RadcomC09C10.Ultra.BLink
variable {ι : Type} {U : Ultrafilter ι}
    {W V : Coh} [W.Core] [V.Core] {u : UPBundle U (fun _ => W.G)}
    {L : Ultra U (fun _ => W) V u}

theorem lift_isos (a b : L.BLink)
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, Sheet.Arr.On f (a.src i) (b.src i) ∧ f.Iso) :
    ∃ f : V.C.Arr, Sheet.Arr.On f a.tgt b.tgt ∧ f.Iso := by
  obtain ⟨f,hf⟩ := h.choice
  have t := a.lift_arrows b (f := f) (hf.mono fun _ e => e.1)
  let g := a.arr b f
  have eq : V.d a.tgt = V.d b.tgt :=
    tendsto_nhds_unique (a.degree_limit.congr' (hf.mono fun _ e => W.d_iso e.1 e.2)) b.degree_limit
  have mono : (V.η.arr g).Mono := by
    apply Sheet.Arr.mono_iff_len.mpr
    rw [V.η.src_arr,t.on.src]
    apply tendsto_nhds_unique t.eta.conv
    apply a.tendsto_rank.congr'
    filter_upwards [hf] with i hi
    rw [(W.η.iso_arrT hi.2).mono.len_eq,W.η.src_arr,hi.1.src]
    rfl
  have epi : (V.η.arr g).Epi := by
    apply Sheet.Arr.epi_iff_len.mpr
    rw [V.η.tgt_arr,t.on.tgt]
    apply tendsto_nhds_unique t.eta.conv
    apply b.tendsto_rank.congr'
    filter_upwards [hf] with i hi
    rw [(W.η.iso_arrT hi.2).epi.len_eq,W.η.tgt_arr,hi.1.tgt]
    rfl
  have ba := (L.passLaw.typed a.pass).2.2.1
  exact ⟨g,t.on,V.iso_of_mono t.on ((ba.mono_iff t.on.src).mp mono) epi eq.ge⟩
end Conjectures.Bsd.RadcomC09C10.Ultra.BLink

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
namespace Conjectures.Bsd.RadcomC09C10.Ultra
open Cardinal hiding mk



variable {k : Cardinal.{1}} {W V : Coh} [W.Core] [V.Core]

section weight

/-!
Coding ≤ κ using small-index families; need the family only on
an ultrafilter-large set. Replace all entries with codes in one fixed
type (`k.out`).
-/

variable {ι : Type} {U : Ultrafilter ι}

private lemma small_covered {T : Type 1} (hk : SaturationCard k)
    (s : Type 1) (hs : #s ≤ k) (R : ((ι → s) → T → Prop)) :
    ∃ t : Set T, #t ≤ k ∧ (∀ x ∈ t, ∃ a, R a x) ∧ ∀ a, (∃ x, R a x) → ∃ x ∈ t, R a x := by
  obtain ⟨j,⟨e⟩⟩ := Small.equiv_small.{0} (α := ι)
  let I := {a : j → s // ∃ x, R (a ∘ e) x}
  choose f hf using fun i : I => i.property
  refine ⟨Set.range f, mk_range_le.trans ?_, ?_, ?_⟩
  · refine (mk_subtype_le _).trans ?_
    rw [mk_arrow, Cardinal.lift_uzero]
    exact (power_le_power_right hs).trans (hk.pow j)
  · rintro _ ⟨i,rfl⟩
    exact ⟨_, hf i⟩
  · intro a h
    have g : (a ∘ e.symm) ∘ e = a := by ext; simp
    let i : I := ⟨a ∘ e.symm, by rw [g]; exact h⟩
    exact ⟨f i,⟨i,rfl⟩, g ▸ hf i⟩

private lemma decoder {T : Type 1} (s : Set T) (h : #s ≤ k) [Nonempty T] :
    ∃ d : k.out → T, s ⊆ Set.range d := by
  classical
  obtain ⟨e⟩ : #s ≤ #(k.out) := (mk_out k).symm ▸ h
  refine ⟨Function.extend e Subtype.val (fun _ => Classical.ofNonempty), fun t ht => ?_⟩
  exact ⟨e ⟨t,ht⟩, e.injective.extend_apply ..⟩


variable {up : UPBundle U (fun _ => W.G)} (L : Ultra U (fun _ => W) V up)

lemma surj_from_pass {A : V.C.Ob} (h : V.Bundle A) : ∃ a : L.BLink, a.tgt = A := by
  obtain ⟨X,l,p⟩ := L.passLaw.exists_src h
  exact ⟨⟨X,A,l,p⟩,rfl⟩

include L
lemma weight_from_pass (hk : SaturationCard k) (h : Weight W k) : Weight V k where
  bundle := by
    obtain ⟨s,size,_,cov⟩ := h.bundle
    let R (x : ι → s) (A : V.C.Ob) : Prop :=
      ∃ a : L.BLink, a.tgt = A ∧ ∀ᶠ i in U,
        ∃ f : W.C.Arr, Arr.On f (a.src i) (x i).val ∧ f.Iso
    obtain ⟨t,ts,tt,tc⟩ := small_covered hk s size R
    refine ⟨t,ts,?_,?_⟩
    · intro A hA
      obtain ⟨_,a,rfl,_⟩ := tt _ hA
      exact (L.passLaw.typed a.pass).2.2.1
    · intro A hA
      obtain ⟨a,rfl⟩ := L.surj_from_pass hA
      obtain ⟨x,hx⟩ : ∃ x : ι → s, ∀ᶠ i in U, ∃ f : W.C.Arr,
          Arr.On f (a.src i) (x i).val ∧ f.Iso := by
        refine Filter.Eventually.choice (l := U)
          (r := fun i x => ∃ f : W.C.Arr, Arr.On f (a.src i) (x : s).val ∧ f.Iso) ?_
        filter_upwards [(L.passLaw.typed a.pass).1.bundle] with i hi
        obtain ⟨B,sB,f⟩ := cov _ hi
        exact ⟨⟨B,sB⟩, f⟩
      obtain ⟨B,tB,b,rfl,hb⟩ := tc x ⟨_, a,rfl,hx⟩
      refine ⟨_,tB,a.lift_isos b ?_⟩
      filter_upwards [hx,hb] with i
      rintro ⟨f,o,hf⟩ ⟨g,p,hg⟩
      exact ⟨Arr.comp g.inv f, ⟨o.src, by simp [p.src]⟩,
        hg.inv.comp hf (by simp [o.tgt,p.tgt])⟩
  cut A hA := by
    obtain ⟨a,rfl⟩ := L.surj_from_pass hA
    obtain ⟨d,hd⟩ : ∃ d : ι → k.out → W.G.Cut,
        ∀ᶠ i in U, Set.Iic (a.g.src i).full ⊆ Set.range (d i) := by
      refine Filter.Eventually.choice (l := U)
        (r := fun i di => Set.Iic (a.g.src i).full ⊆ Set.range di) ?_
      filter_upwards [(L.passLaw.typed a.pass).1.bundle, (L.passLaw.typed a.pass).2.1] with i hi he
      rw [← he]
      exact decoder _ (h.cut _ hi)
    obtain ⟨t,ts,_,tc⟩ := small_covered hk k.out (mk_out k).le
      (fun c X => a.g.cut (fun i => d i (c i)) = X)
    rw [(L.passLaw.typed a.pass).2.2.2]
    suffices Set.Iic a.g.tgt.full ⊆ t from (mk_subtype_mono this).trans ts
    intro X x
    obtain ⟨Y,y,p⟩ := a.g.cut_all x
    obtain ⟨c,hc⟩ := (hd.mono fun i h => h (y i)).choice
    have p' : a.g.cut (fun i => d i (c i)) = X := by
      rw [← p.eq, UPLink.cut, UPLink.cut]
      exact congrArg a.g.toLink.cut (up.data.cut_congr (hc.mono fun _ h => by rw [h]))
    obtain ⟨Z,tZ,eZ⟩ := tc c ⟨X,p'⟩
    rwa [← p', eZ]


end weight
end Conjectures.Bsd.RadcomC09C10.Ultra

namespace Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra
theorem Diag.rawReturns [UPTheory] {ι : Type} {U : Ultrafilter ι}
    {W V : Conjectures.Bsd.SeedC03.Coh} [W.Core] [Conjectures.Bsd.RadcomC06Faithful.Monster W] [V.Core] {up : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V up} (δ : Const L) :
    Conjectures.Bsd.RadcomC06Faithful.Returns δ.toStrong := by
  obtain ⟨k,h⟩ := Conjectures.Bsd.RadcomC06Faithful.Monster.some (W := W)
  exact h.returns _ δ.strongSpect (L.weight_from_pass h.toSaturationCard h.weight)
end Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra
namespace Conjectures.Bsd.SeedC03.Coh.Pan
open Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
section
variable [UPTheory] {W : Coh} [W.Core] {U : Ultrafilter ℕ}
variable {V D : Coh} [V.Core] [D.Core] [D.Dense] [D.Trimmed]
variable {up : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V up} {δ : Const L}
variable (r : Return δ.toStrong D)
variable {T P : W.G.Ob} {x y : ℕ → W.G.Cut} {X Y : W.G.Cut}

private def rel (T : W.G.Ob) (x : ℕ → W.G.Cut) (X : W.G.Cut) : Prop :=
  ∃ X', X' ≤ (r.up.g.ob T).full ∧
    (δ.l T).Cut x (r.via.g.cut X') ∧ r.back.g.cut X' = X

private lemma rel_const (h : X ≤ T.full) :
    rel r T (fun _ => X) (r.roundtrip.g.cut X) :=
  ⟨r.up.g.cut X, r.up.g.cut_le_fullT h,
    by rw [r.out.g_cut]; exact δ.law.cut h,
    r.roundtrip_eq.g_cut X⟩

private lemma rel_inf :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊓ y i) (X ⊓ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊓ b, inf_le_of_left_le ha, ?_, r.back.g.cut_infT ha hb⟩
  rw [r.via.g.cut_infT ha hb]
  exact hx.inf hy

private lemma rel_sup :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊔ y i) (X ⊔ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊔ b, sup_le ha hb, ?_, r.back.g.cut_sup ..⟩
  rw [r.via.g.cut_sup]
  exact hx.sup hy

private lemma rel_mul :
    rel r T x X → rel r P y Y → rel r (T * P) (fun i => x i * y i) (X * Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a * b, ?_, ?_, r.back.g.cut_mul ..⟩
  · rw [r.up.g.ob_mulT]; exact Cut.mul_le_full ha hb
  rw [r.via.g.cut_mul]
  exact UPLink.Cut.mul (u := up) (F := L.g) (δ.law.mul T P) hx hy

private lemma rel_map {f} (hf : Arr.On f T P) :
    rel r T x X → rel r P (fun i => f.map (x i)) ((r.roundtrip.g.arr f).map X) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).map a, ?_, ?_, ?_⟩
  · have t := (r.up.g.arr f).map_le_full a
    simpa only [Sheet.Map.tgt_arr, hf.tgt] using t
  · have ty : a ≤ (r.up.g.arr f).src.full := by simpa only [Sheet.Map.src_arr, hf.src] using ha
    rw [r.via.g.cut_mapT ty, r.out.g_arr]
    exact (δ.law.arr hf).map hx
  · have ty : a ≤ (r.up.g.arr f).src.full := by simpa only [Sheet.Map.src_arr, hf.src] using ha
    rw [r.back.g.cut_mapT ty, r.roundtrip_eq.g_arr]

private lemma rel_comap {f} (hf : Arr.On f T P) :
    rel r P y Y → rel r T (fun i => f.comap (y i)) ((r.roundtrip.g.arr f).comap Y) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).comap a, ?_, ?_, ?_⟩
  · have t := (r.up.g.arr f).comap_le_full a
    simpa only [Sheet.Map.src_arr, hf.src] using t
  · have ty : a ≤ (r.up.g.arr f).tgt.full := by simpa only [Sheet.Map.tgt_arr, hf.tgt] using ha
    rw [r.via.g.cut_comapT ty, r.out.g_arr]
    exact (δ.law.arr hf).comap hx
  · have ty : a ≤ (r.up.g.arr f).tgt.full := by simpa only [Sheet.Map.tgt_arr, hf.tgt] using ha
    rw [r.back.g.cut_comapT ty, r.roundtrip_eq.g_arr]

private lemma rel_mono :
    rel r T x X → rel r T y Y → (∀ᶠ i in U, x i ≤ y i) → X ≤ Y := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩ h
  apply r.back.g.cut_mono
  exact (r.via.g.cut_le_cutT ha hb).mp (hx.mono hy h)

private lemma rel_le :
    rel r T x X → X ≤ (r.roundtrip.g.ob T).full := by
  rintro ⟨a, ha, _, rfl⟩
  rw [← r.roundtrip_eq.g_ob]
  exact r.back.g.cut_le_fullT ha

private lemma rel_len :
    rel r T x X → Tendsto (fun i => Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (x i)) U (𝓝 (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X)) := by
  rintro ⟨a, ha, hx, rfl⟩
  rw [r.back.len_cut ha, ← r.via.len_cut ha]
  exact hx.conv

private lemma rel_cheap {A}
    (ha : W.Neutral A) (hc : W.Cheap A U x) (hx : ∀ᶠ i in U, x i ≤ (W.η.ob A).full) :
    ∃ X, rel r (W.η.ob A) x X ∧ W.Clear (r.roundtrip.c.ob A) X := by
  -- Upstairs (`V`) representative is clear by relaxation.
  let t := δ.l (W.η.ob A)
  have self {u : ℕ → W.G.Cut} (hu : ∀ᶠ i in U, u i ≤ (W.η.ob A).full) :
      t.Cut u (t.cut u) := ⟨by unfold t; rw [δ.law.src]; exact hu, rfl⟩
  have cl : V.Clear (δ.c.ob A) (t.cut x) := by
    obtain ⟨y, hy, hxy, hd⟩ := hc.approx ha
    have cy : t.Cut y (t.cut y) := self (.of_forall fun i => (hy i).le)
    have e := tendsto_nhds_unique ((self hx).distance cy) hxy
    obtain ⟨reg, nn⟩ := (L.passLaw.relax (δ.passes ha.bundle)).lower cy (.of_forall hy) hd
    rw [dist_eq_zero.mp e]
    exact reg.clear_of_nonneg (δ.neutral ha) nn
  -- Through trim (`D`), then back.
  rw [← r.out.c_ob] at cl
  obtain ⟨B, hB, e⟩ := r.via.liftReg r.trim cl.reg
  have cb : D.Clear (r.up.c.ob A) B :=
    ⟨hB, r.up.neutral ha, by rw [← r.via.deg hB, e, cl.eq]⟩
  refine ⟨_, ⟨B, ?_, ?_, rfl⟩, ?_⟩
  · rw [← r.up.eta_ob]
    exact hB.le
  · rw [e]
    exact self hx
  · rw [← r.roundtrip_eq.c_ob]
    exact r.back.clear cb

private lemma rel_spect {A B} {n : ℕ} {d : ℕ → W.G.Cut} {k k' : ℕ → Fin n → W.G.Cut} {s}
    {E} {K K' : Fin n → W.G.Cut} {S}
    (ha : W.Bundle A) (hb : W.Bundle B)
    (hd : rel r (W.η.ob A * W.η.ob B) d E)
    (hk : ∀ j, rel r (W.η.ob A) (fun i => k i j) (K j))
    (hk' : ∀ j, rel r (W.η.ob A) (fun i => k' i j) (K' j))
    (hs : Tendsto s U (𝓝 S))
    (h : ∀ᶠ i in U, SpectBound (W.η.ob A) (W.η.ob B) (d i) (k i) (k' i) (s i)) :
    SpectBound (r.roundtrip.g.ob (W.η.ob A)) (r.roundtrip.g.ob (W.η.ob B)) E K K' S := by
  obtain ⟨a, hda, cda, rfl⟩ := hd
  choose b hb₁ cb eb using hk
  choose b' hb₂ cb' eb' using hk'
  have lift := r.spect (r.up.bundle ha) (r.up.bundle hb)
  rw [r.up.eta_ob, r.up.eta_ob] at lift
  rw [← r.roundtrip_eq.g_ob, ← r.roundtrip_eq.g_ob,
    ← funext eb, ← funext eb']
  apply lift (K := b) (K' := b')
  rw [r.up.g.ob_mulT] at hda
  apply SpectBound.reflect r.via.g hda hb₁ hb₂
  rw [r.out.g_ob, r.out.g_ob]
  rw [← δ.law.tgt, ← δ.law.tgt]
  refine @UPLink.spect_limit ℕ _ _ U (fun _ => W.G) _ _ _ _ _ _ up V.G
    L.g L.pp _ _ _ L.sym (by infer_instance) L.lp L.isEquiv.toEmbeds.toCutSurj L.isEquiv.toEssSurj
    n d k k' _ _ _ _ _ _ (δ.law.mul (W.η.ob A) (W.η.ob B)) cda cb cb' s S hs ?_
  rw [δ.law.src, δ.law.src]
  exact h

private def fromReturn : Pan W U where
  ret := r.roundtrip
  Rep := rel r
  const := rel_const r
  inf := rel_inf r
  sup := rel_sup r
  mul := rel_mul r
  map := rel_map r
  comap := rel_comap r
  mono := rel_mono r
  le := rel_le r
  len := rel_len r
  cheap := rel_cheap r
  spect := rel_spect r

end


theorem of_raw_const [UPTheory]
    (power : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle U (fun _ => W.G))
        (L : Ultra U (fun _ => W) V up), Nonempty (Const L)) : Theory where
  exists_pan W _ _ U _ _ h := by
    have : FreeUl U := ⟨Conjectures.Bsd.C08Opt.FreeUl.exists_tendsto (U := U)⟩
    obtain ⟨V,_,up,L,⟨δ⟩⟩ := power U W
    obtain ⟨_,_,_,_,r,hr⟩ := δ.rawReturns h
    exact ⟨fromReturn r,hr⟩

end Conjectures.Bsd.SeedC03.Coh.Pan

namespace Conjectures.Bsd.RadcomC09C10.Ultra
variable {ι : Type} {U : Ultrafilter ι} {W V : Coh} [W.Core] [V.Core]
  [UPTheory] {up : UPBundle U (fun _ => W.G)} (L : Ultra U (fun _ => W) V up) {X : ι → W.C.Ob}

lemma one_rank_from_pass (n : ∀ i, W.Neutral (X i)) (w : ∀ i, W.r (X i) = 1) :
    ∃ (Y : V.C.Ob) (y : UPLink up L.g),
      L.Pass X y Y ∧ V.Neutral Y ∧ V.r Y = 1 := by
  have fit : UP.Fits U (C := fun _ => W.G) (fun i => W.η.ob (X i)) :=
    ⟨1,.of_forall fun i => (w i).le⟩
  obtain ⟨y,e⟩ := UPLink.of_object (u := up) L.g fit
  have a : Adm U (fun _ => W) X := by
    refine ⟨.of_forall fun i => (n i).bundle, ⟨1,.of_forall fun i => ?_⟩, ?_⟩
    · simp [(n i).slope_eq,w i,SLaw.mass_scale _ zero_le_one]
    intro ε he
    refine ⟨0,.of_forall fun i => ?_⟩
    simp [(n i).slope_eq,w i,SLaw.call_scale _ zero_le_one,SLaw.put_scale _ zero_le_one, he.le]
  obtain ⟨Y,p⟩ := L.passLaw.exists_pass a y (.of_forall fun i => by rw [e])
  have t := L.passLaw.typed p
  have d : V.d Y = 0 := tendsto_nhds_unique (BLink.degree_limit (L := L) ⟨X,Y,y,p⟩)
    (tendsto_const_nhds.congr fun i => (n i).eq.symm)
  refine ⟨Y,y,p,⟨t.2.2.1, by rw [d, zero_mul], ?_⟩, ?_⟩
  · intro Z hZ
    obtain ⟨x,hx⟩ := (L.passLaw.relax p).upper hZ
    rw [zero_mul]
    exact le_of_tendsto hx.lim (hx.ev.mono fun i hi => (n i).le hi)
  · unfold Coh.r
    rw [t.2.2.2]
    change y.toLink.tgt.rk = _
    rw [y.toLink.rk_tgt]
    change (up.data.ob y.src).rk = _
    rw [e]
    exact tendsto_nhds_unique (up.rk fit)
      (tendsto_const_nhds.congr fun i => (w i).symm)

lemma absorbs_from_pass (δ : Const L)
    {A : W.C.Ob} (a : W.Neutral A) (aw : W.r A = 1)
    {Y : V.C.Ob} {y : UPLink up L.g} (p : L.Pass X y Y)
    (yn : V.Neutral Y) (yw : V.r Y = 1)
    {s : ι → ℝ} (hs : Tendsto s U (𝓝 1))
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, Arr.On f (A * X i) (X i) ∧ len (W.η.arr f) = s i) :
    ∃ g : V.C.Arr, Arr.On g (δ.c.ob A * Y) Y ∧ g.Iso := by
  obtain ⟨f,hf⟩ := h.choice
  obtain ⟨z,mul⟩ := UPLink.make_mul (F := L.g) (δ.l (W.η.ob A)) y
  let b : L.BLink := ⟨X,Y,y,p⟩
  let c : L.BLink := ⟨fun i => A * X i,δ.c.ob A * Y,z,
    L.passLaw.pass_mul z (δ.passes a.bundle) p mul⟩
  have t := c.lift_arrows b (f := f) (hf.mono fun _ u => u.1)
  let g := c.arr b f
  have l : len (V.η.arr g) = 1 :=
    tendsto_nhds_unique t.eta.conv (hs.congr' (hf.mono fun _ e => e.2.symm))
  have o : Arr.On g (δ.c.ob A * Y) Y := t.on
  have ge : (V.η.arr g).Iso := by
    constructor
    · apply Arr.mono_iff_len.mpr
      rw [l,V.η.src_arr,o.src]
      change 1 = V.r _
      rw [V.r_mul, δ.toStrong.r, aw, yw, mul_one]
    · apply Arr.epi_iff_len.mpr
      rw [l,V.η.tgt_arr,o.tgt]
      exact yw.symm
  have bn := (δ.toStrong.neutral a).mul yn
  exact ⟨g,o,V.iso_of_mono o ((bn.bundle.mono_iff o.src).mp ge.mono) ge.epi
    (by rw [yn.eq,bn.eq])⟩
end Conjectures.Bsd.RadcomC09C10.Ultra

namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks

open Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

/-- A single power over the naturals suffices for the simultaneous absorber.
    All approximants have rank one, so their slopes are uniformly integrable. -/
theorem absorption_of_raw_const
    (powers : ∀ [UPTheory] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle (Ultrafilter.of (atTop : Filter ℕ)) (fun _ => W.G))
        (L : Ultra (Ultrafilter.of (atTop : Filter ℕ)) (fun _ => W) V up), Nonempty (Const L)) : Absorption := by
  intro up W _ _ G R _ A ha wa
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hr : Tendsto (fun j : ℕ => 1 - ((j:ℝ)+1)⁻¹) U (𝓝 1) := by
    have hn : Tendsto (fun j : ℕ => (j:ℝ)) U atTop :=
      tendsto_natCast_atTop_atTop.mono_left hu
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_atTop_add_const_right _ 1 hn).inv_tendsto_atTop)
  obtain ⟨X,n,w,e⟩ := FiniteApproximation.approx R A ha wa
  obtain ⟨V,_,u,L,⟨δ⟩⟩ := powers W
  obtain ⟨Y,y,p,ny,wy⟩ := L.one_rank_from_pass n w
  have pin := Coh.near_forall W fun i => Coh.near_c_ob W (A i)
  obtain ⟨D,_,_,_,r,fix⟩ := δ.rawReturns pin
  exact return_absorber r fix ha Y ny wy fun i =>
    L.absorbs_from_pass δ (ha i) (wa i) p ny wy hr ((e i).filter_mono hu)

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SeedC04 (EvalTheory)

/-- Only the constant coherent power over the naturals is used.
    No general saturation or torsion limit service is required here. -/
theorem roomTask_of_raw_const
    (power : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle U (fun _ => W.G))
        (L : Ultra U (fun _ => W) V up), Nonempty (Const L)) :
    SpineP677.RoomTask := by
  have absorb : Masks.Absorption := by
    apply Masks.absorption_of_raw_const
    intro _ W _ _
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
    exact power U W
  intro ev u
  exact @roomTask_of_pan_absorption_leaf (by intro _ _; exact Coh.Pan.of_raw_const power)
    absorb SpineP677.C10.Room.leafService ev u

/-- The comparison, its diagonal and the needed bundle laws are built from
    the raw coherent realization on the canonical sheet. -/
theorem roomTask_of_raw_power
    (power : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core),
        Nonempty (Ultra U (fun _ => W) V (UPBundle.source U W.G))) :
    SpineP677.RoomTask := by
  apply roomTask_of_raw_const
  intro _ U _ W _ _
  obtain ⟨V,v,⟨L⟩⟩ := power U W
  have : Coh.Strong.BuildTheory := build_strong
  exact ⟨V,v,_,L,L.diagonal_of_source⟩

theorem roomTask_of_limit [LimitTheory.{0}] : SpineP677.RoomTask := by
  apply roomTask_of_raw_power
  intro _ U _ W _ _
  obtain ⟨V,v,⟨L⟩⟩ := LimitTheory.exists_limit U (fun _ => W) (UPBundle.source U W.G)
  exact ⟨V,v,⟨L.toUltra⟩⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
