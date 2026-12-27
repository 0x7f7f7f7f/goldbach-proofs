import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_07_Interfaces
import Conjectures.Bsd.W28P709RoomTask.RoomLift.C09SpineEnergy
import Conjectures.Bsd.ClosureC04SlotTheory
import Conjectures.Bsd.ClosureC07KernelTheory
import Conjectures.Bsd.ClosureC07LocalTheory
import Conjectures.Bsd.ClosureC07PrslotTheory
import Conjectures.Bsd.ClosureStCheapService
import Conjectures.Bsd.ClosureStCosetService.CosetApprox

import Conjectures.Bsd.W28P709RoomTask.Optimizer.ClosureC08OptimizerTheory

/- SPDX-License-Identifier: Apache-2.0
   From openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   Union probe using the optimizer proofs for local length and reduction. -/

/- Neighborhood patch lemma from ClosureStUpgradeService. -/
noncomputable section
namespace Conjectures.Bsd.UpgradeApprox
open Filter Set Topology MeasureTheory
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomMegaC04C06
open ClosureStCosetService.CosetTopo ClosureStCosetService.KernelBase
open ClosureStCosetService.Sigma ClosureStCosetService.CosetApprox
open RadcomProviders2.PhaseRF
open Profile
open scoped ENNReal

section
variable {G : QGroup}
variable {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
  {charge : Box → Profile G → EReal} {cost : Profile G → EReal}

/-- A box-band with a sector and a smaller compact target inside it. -/
structure Patch (G : QGroup) where
  I : Band
  F : Set G
  U : Set G
  compact : IsCompact F
  isOpen : IsOpen U
  sub : F ⊆ U
  nonempty : (interior F).Nonempty

namespace Patch

variable (p : Patch G)

/-- Band × inner phase (interior). -/
def core : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' interior p.F

lemma isOpen_core : IsOpen p.core :=
  p.I.isOpen_strip.inter (isOpen_interior.preimage Z.continuous_g)

/-- Band × phase. -/
def area : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' p.U

/-- Can take separators on any band translate. -/
def Works (charge : Box → Profile G → EReal) (C : ℝ) : Prop :=
  ∀ B : Box, B.ell = p.I.ell →
    ∃ P : Profile G, P.Lsc ∧ B.sector p.F ≤ P ∧ P ≤ B.sector p.U ∧
      charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)


end Patch

theorem small_patch (hs : SeedC04.SeedC08.Separates charge) {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z)
    {ok : ℝ → Prop} (he : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ok ℓ) :
    ∃ (p : Patch G), z ∈ p.core ∧ p.area ⊆ O ∧ ok p.I.ell ∧
      ∃ C : ℝ, 0 < C ∧ p.Works charge C := by
  obtain ⟨ε, hε, hO⟩ := Metric.mem_nhds_iff.mp hz
  let U := Metric.ball z.g ε
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨F, hF, hzF, hFU⟩ := exists_compact_subset hU (Metric.mem_ball_self hε)
  have hs' : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      0 < ℓ ∧ ℓ ≤ 0.54 ∧ ℓ < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (show (0 : ℝ) < 0.54 by norm_num)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with _ h h' h''
    exact ⟨h, h', h''⟩
  obtain ⟨ℓ, ⟨hl, hl', hl''⟩, hok, C, hC, hc⟩ := (hs'.and (he.and (hs hF hU hFU))).exists
  let I := Band.ofEll (z.t - ℓ/2) ℓ hl hl'
  have hi : I.ell = ℓ := by simp [Band.ell, Band.ofEll, I]
  refine ⟨⟨I, F, U, hF, hU, hFU, ⟨_, hzF⟩⟩, ⟨?_, hzF⟩, ?_, hi.symm ▸ hok, C, hC,
    fun B h => hc B (h.trans hi)⟩
  · change z.t - ℓ/2 < z.t ∧ z.t < z.t - ℓ/2 + ℓ
    constructor <;> linarith
  · rintro x ⟨hx, hx'⟩
    apply hO
    rw [Metric.mem_ball, show dist x z = max (dist x.t z.t) (dist x.g z.g) from rfl, max_lt_iff, Real.dist_eq, abs_lt]
    change z.t - ℓ/2 < x.t ∧ x.t < z.t - ℓ/2 + ℓ at hx
    exact ⟨by constructor <;> linarith, hx'⟩

end
end Conjectures.Bsd.UpgradeApprox
end

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomC08Spine
open RadcomMegaC04C06 (SlotTheory UpgradeService)
open RadcomMegaC07C08 (phaseKernel)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory)
open ClosureStCosetService.CosetTopo ClosureStCosetService.KernelBase
open ClosureStCosetService.SlotAux
open ClosureStCosetService.LocalAux (weakRF_isCross weakRF_epi_cross)
open Filter Set Topology MeasureTheory
open scoped ENNReal

open Sheet Arr

namespace SeedC03.Sheet.LocLen
variable {C : Sheet} (ℓ : C.LocLen)

lemma gap_to_inf {U : C.Cut} (hu : ℓ.Local U) (V V' : C.Cut) :
    ℓ.gap U (V ⊓ V') ≤ ℓ.gap U V + ℓ.gap U V' := by
  simpa only [inf_idem] using ℓ.gap_inf_le hu hu V V'

theorem ker_gap_of_sub_zero [C.Ab] {f g : C.Arr} (hp : f.Par g)
    (h : ℓ.arr (f - g) = 0) {U : C.Cut} (hu : ℓ.Local U)
    (hs : ℓ.Local f.src.full) (hl : U ≤ f.src.full) :
    ℓ.gap U f.ker = ℓ.gap U g.ker := by
  have hz : ℓ.gap U (f - g).ker ≤ 0 := by
    apply (ℓ.gap_mono_left hs hl _).trans
    change ℓ.gap f.src.full ((f - g).comap ⊥) ≤ 0
    rw [← ℓ.gap_map (f - g) hs le_rfl, ℓ.gap_bot]
    exact h.le
  have hf : g.ker ⊓ (f-g).ker ≤ f.ker := by
    intro x hx
    have hz' := (Arr.mem_ker.mp hx.2).2
    rw [Arr.sub_apply hp, (Arr.mem_ker.mp hx.1).2, sub_zero] at hz'
    exact Arr.mem_ker.mpr ⟨hx.2.1, hz'⟩
  have hg : f.ker ⊓ (f-g).ker ≤ g.ker := by
    intro x hx
    have hz' := (Arr.mem_ker.mp hx.2).2
    rw [Arr.sub_apply hp, (Arr.mem_ker.mp hx.1).2, zero_sub, neg_eq_zero] at hz'
    exact Arr.mem_ker.mpr ⟨by rw [← hp.1]; exact hx.1.1, hz'⟩
  exact le_antisymm
    ((ℓ.gap_anti_right hu hf).trans ((ℓ.gap_to_inf hu ..).trans (add_le_of_nonpos_right hz)))
    ((ℓ.gap_anti_right hu hg).trans ((ℓ.gap_to_inf hu ..).trans (add_le_of_nonpos_right hz)))

end SeedC03.Sheet.LocLen

namespace SeedC07.PhaseRF

/-- Validity of combined crossing/suffix from M at D to B at d
with exponent n (band shift from destination back to source). -/
structure Fit (p : Nat.Primes) (M : Box) (D : ℝ) (B : Box) (d : ℝ) (n : ℤ) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ D
  cross : Box.Cross p d M B
  translate : B.translate (n * logPrime p) ≤ M

namespace Fit

open Filter

variable {p : Nat.Primes} {M B : Box} {D d : ℝ} {n : ℤ}

lemma eventually (p : Nat.Primes) (I : Band) (hD : 0 ≤ D) (n : ℤ) (B : Box)
    (h : B.band.translate (n * logPrime p) ≤ I) :
    ∀ᶠ t in atTop, Fit p (I.box t) D B D n := by
  let c := logPrime p * min B.nuLo (B.band.translate (n * logPrime p)).nuLo
  have hc : 0 < c := mul_pos (SeedC04.logPrime_pos _) (lt_min B.nuLo_pos Band.nuLo_pos)
  filter_upwards [eventually_ge_atTop B.h, eventually_ge_atTop (D / c + B.h)]
    with t ht ht'
  have : B.translate (n * logPrime p) ≤ I.box t := ⟨h, ht.trans (le_max_left ..)⟩
  refine ⟨hD, le_rfl, ⟨n, this, fun _ => ?_⟩, this⟩
  exact (div_le_iff₀' hc).mp (le_sub_iff_add_le.mpr (ht'.trans (le_max_left ..)))

lemma weaker (h : Fit p M D B d n) {A : Box} (le : A ≤ B) {b}
    (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D A b n :=
  ⟨hb, hd.trans h.le, box_cross_mono (box_cross_right h.cross le) hd,
    (box_translate_le_translate le _).trans h.translate⟩

lemma thinner {I : Band} {a} (h : Fit p M D (I.box a) d n)
    {a'} (ha : a' ≤ a) {b} (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D (I.box a') b n :=
  h.weaker (A := I.box a') ⟨le_rfl, max_le_max ha le_rfl⟩ hb hd

end Fit

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
  (p : S) (w : ℝ)

abbrev LT (d : ℝ) := (W.place (some p.val)).red d (F.fam.T w)

abbrev LS (d : ℝ) (B : Box) := (W.place (some p.val)).red d (F.fam.S B w)

abbrev eva (d : ℝ) (B : Box) := (W.place (some p.val)).redArr d (F.fam.eval B w)

abbrev dropT (D d : ℝ) := (W.place (some p.val)).down D d (F.fam.T w)

/-- Specialized tape kernel. -/
abbrev specKer (d : ℝ) (P : Profile G) := (W.place (some p.val)).spec d (F.fam.T w) (F.ker w P)

/-- Combined crossing and shortening duration. -/
def ray (M : Box) (D : ℝ) (B : Box) (d : ℝ) :=
  Arr.comp (F.fam.cross p d M B w) ((W.place (some p.val)).down D d (F.fam.S M w))

lemma src_ray (M D B d) : (F.ray p w M D B d).src = F.LS p w D M := by
  rw [ray, src_comp, ClosureStCosetService.LocalAux.down_src (W.place (some p.val))]

lemma tgt_ray (M D B d) : (F.ray p w M D B d).tgt = F.LS p w d B := by
  rw [ray, tgt_comp, (F.fam.cross_on ..).2]

lemma dropT_on {D d} (hd : 0 ≤ d) (hD : d ≤ D) :
    Arr.On (F.dropT p w D d) (F.LT p w D) (F.LT p w d) :=
  ClosureStCosetService.LocalAux.down_on (W.place (some p.val)) hd hD _

variable {F}

lemma Valid.eva_on (h : F.Valid) (d B) :
    Arr.On (F.eva p w d B) (F.LT p w d) (F.LS p w d B) :=
  ClosureStCosetService.LocalAux.redArr_on (W.place (some p.val)) (h := d) (h.rf.valid.eval B w)

variable {p} {M B : Box} {D d : ℝ} {n : ℤ}

lemma Valid.ray_eva (h : F.Valid) (q : Fit p.val M D B d n) :
    Arr.comp (F.ray p w M D B d) (F.eva p w D M) =
      Arr.comp (F.eva p w d B) (F.dropT p w D d) := by
  unfold ray eva dropT
  rw [comp_assoc, ClosureStCosetService.LocalAux.down_redArr (W.place (some p.val)) q.nonneg q.le (h.rf.valid.eval ..),
    ← comp_assoc, (weakRF_isCross h.rf p.property q.nonneg q.cross).eval]

variable (F) [EvalTheory] (ω : (W.place p.val).Ev)

lemma localLT (hd : 0 ≤ d) : ω.len.Local (F.LT p w d).full :=
  ω.local_full ((W.place (some p.val)).local_red hd _)

lemma localLS (hd : 0 ≤ d) (B : Box) : ω.len.Local (F.LS p w d B).full :=
  ω.local_full ((W.place (some p.val)).local_red hd _)

/-- Mask translated to destination (destination z ↦ source z * a^n). -/
def back (a : Z G) (n : ℤ) (U : Set (Z G)) : Set (Z G) :=
  (· * a^n) ⁻¹' U

omit [EvalTheory] in
lemma measurableSet_back (a : Z G) (n : ℤ) {U : Set (Z G)} (h : MeasurableSet U) :
    MeasurableSet (back a n U) :=
  h.preimage (by fun_prop)

omit [EvalTheory] in
@[simp] lemma back_zero (a : Z G) (U : Set (Z G)) : back a 0 U = U := by
  simp [back]

variable {F} {R : Rotation (W.evalBase S) G} [LocalTheory] {U : Set (Z G)}

namespace Seeded

variable (h : F.Seeded R)

include h

variable [KernelTheory]

/-- Leak of a masked slot cut to a ray kernel is leak of its ray
image to the destination piece. -/
lemma gap_ray (q : Fit p.val M D B d n) (hU : MeasurableSet U)
    {X : W.C.Cut} (hX : X ≤ (F.LS p w D M).full) :
    ω.len.gap X ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B d)) =
      ω.len.gap ((F.ray p w M D B d).map X)
        (RadcomProviders2.PhaseRF.locSlotKer F p d B w (B.profile.piece (back (R.α (Sigma.mk p ω)) n U))) := by

  let c := F.fam.cross p d M B w
  let k := (W.place (some p.val)).down D d (F.fam.S M w)
  let u := F.loc p d M w U
  let v := F.loc p D M w U
  let t := F.loc p d B w (back (R.α (Sigma.mk p ω)) n U)
  have H := (KernelTheory.law h.toValid).loc p.property q.nonneg
  have l := LocalTheory.law h.toValid p.property q.nonneg
  have L := LocalTheory.law h.toValid p.property (q.nonneg.trans q.le)
  have hc : c.On (F.LS p w d M) (F.LS p w d B) := F.fam.cross_on ..
  have hk : k.On (F.LS p w D M) (F.LS p w d M) :=
    ClosureStCosetService.LocalAux.down_on (W.place (some p.val)) q.nonneg q.le _
  have hu : u.On (F.LS p w d M) (F.LS p w d M) := (l.masks M w).on _
  have hv : v.On (F.LS p w D M) (F.LS p w D M) := (L.masks M w).on _
  have ht : t.On (F.LS p w d B) (F.LS p w d B) := (l.masks B w).on _
  have hp : (t.comp c).Par (c.comp u) :=
    ⟨hc.1.trans hu.1.symm, ht.2.trans hc.2.symm⟩
  have hz : ω.len.arr (t.comp c - c.comp u) = 0 := by
    have v' := h.transport.loc_cross p.property q.nonneg ω q.cross q.translate w
      (measurableSet_back (R.α (Sigma.mk p ω)) n hU)
    simpa [t, c, u, back, ← Set.preimage_comp, Function.comp_def] using v'
  have hx := (F.localLS w ω (q.nonneg.trans q.le) M).of_le hX
  have h1 : k.map X ≤ (F.LS p w d M).full := by
    rw [← hk.2]
    exact k.map_le_full _
  have h2 := F.localLS w ω q.nonneg M
  have h3 : k.map X ≤ (t.comp c).src.full := by rwa [src_comp, hc.1]
  have eq := ω.len.ker_gap_of_sub_zero hp hz (h2.of_le h1) (by rwa [src_comp, hc.1]) h3
  rw [H.piece _ _ _ (measurableSet_back _ _ hU), H.box, Arr.comap_bot]
  change ω.len.gap X (v.comap (c.comp k).ker) = ω.len.gap ((c.comp k).map X) t.ker
  have e : u.comp k = k.comp v := L.down q.nonneg q.le M w hU
  rw [← ker_comp (f := v) (g := c.comp k) (hv.2.trans hk.1.symm), comp_assoc, ← e,
      ← comp_assoc, ker_comp (f := k) (g := c.comp u) (hk.2.trans hu.1.symm),
      ← ω.len.gap_map k hx (by rwa [hk.1]), ← eq, ker_comp (hc.2.trans ht.1.symm),
      map_comp, ω.len.gap_map c (h2.of_le h1) (by rwa [hc.1])]

lemma gap_ray_eva (q : Fit p.val M D B d n) (hU : MeasurableSet U) (X : W.C.Cut) :
    ω.len.gap ((F.eva p w D M).map X)
        ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B d)) =
      ω.len.gap ((F.eva p w d B).map ((F.dropT p w D d).map X))
        (RadcomProviders2.PhaseRF.locSlotKer F p d B w (B.profile.piece (back (R.α (Sigma.mk p ω)) n U))) := by
  have hx := (F.eva p w D M).map_le_full X
  rw [(h.toValid.eva_on ..).2] at hx
  rw [h.gap_ray w ω q hU hx, ← map_comp, h.toValid.ray_eva w q, map_comp]

/-- Feeding a tape condition into a masked ray.
The evaluated slot image lies (modulo nulls) in the masked kernel. -/
lemma feed (q : Fit p.val M D B D n) (hU : MeasurableSet U)
    {P : Profile G} (hP : B.profile.piece (back (R.α (Sigma.mk p ω)) n U) ≤ P)
    {X : W.C.Cut} (hX : X ≤ F.specKer p w D P) :
    ω.len.gap ((F.eva p w D M).map X)
      ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B D)) = 0 := by
  rw [h.gap_ray_eva w ω q hU, show F.dropT p w D D = (F.LT p w D).id from
      ClosureStCosetService.LocalAux.killed_reduce_eq _
        (ClosureStCosetService.LocalAux.killed_red _ q.nonneg _), Ob.map_id]
  have k := (KernelTheory.law h.toValid).loc p.property q.nonneg
  exact ω.len.gap_of_le (((F.eva p w D B).map_mono
    (inf_le_left.trans hX)).trans ((k.eval ..).trans (k.anti B w hP)))

end Seeded

omit [LocalTheory]
namespace Valid

variable (h : F.Valid)

include h

omit [EvalTheory] in
lemma eva_le (d B X) :
    (F.eva p w d B).map X ≤ (F.LS p w d B).full := by
  simpa only [(h.eva_on ..).2] using (F.eva p w d B).map_le_full X

lemma local_eva (hd : 0 ≤ d) (B X) :
    ω.len.Local ((F.eva p w d B).map X) :=
  (F.localLS w ω hd B).of_le (h.eva_le ..)

variable [KernelTheory]

omit [EvalTheory] in
lemma specKer_le (hd : 0 ≤ d) (P : Profile G) :
    F.specKer p w d P ≤ (F.LT p w d).full :=
  (W.extended p.val).spec_le hd ((KernelTheory.law h).host_ker ..)

lemma local_specKer (hd : 0 ≤ d) (P : Profile G) :
    ω.len.Local (F.specKer p w d P) :=
  (F.localLT w ω hd).of_le (h.specKer_le w hd P)

end Valid

omit [EvalTheory] in
lemma piece_back_rt (B : Box) (x : Z G) (n : ℤ) (hU : MeasurableSet U) :
    (B.profile.piece (back x n U)).rt (x^n) =
      (B.translate ((x^n).t)).profile.piece U := by
  classical
  have bt : (B.translate ((x^n).t)).profile = (B.profile (G := G)).rt (x^n) := by
    apply Profile.ext
    intro y
    rw [Profile.rt_apply, Box.profile_apply, Box.profile_apply, Box.h_translate]
    simp only [Set.indicator, Box.band_translate, band_mem_strip_translate]
  rw [bt]
  apply Profile.ext
  intro z
  simp only [Profile.rt_apply, Profile.piece_apply _ hU,
    Profile.piece_apply _ (measurableSet_back x n hU), Set.indicator]
  simp only [back, Set.mem_preimage, inv_mul_cancel_right]

end SeedC07.PhaseRF

open Sheet SeedC03.HeckeWeil.AR
namespace SeedC07.PhaseRF
variable [EvalTheory]
variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (p : S) (ω : (W.place p.val).Ev) (w : ℝ)
namespace Valid

variable {F p} (h : F.Valid)
include h
omit h in
private lemma len_red {d} (hd : 0 ≤ d) {A} (hA : W.Bundle A) :
    ω.len ((W.place p.val).red d A).full = d * W.r A := by
  rw [← ClosureC07PrslotTheoryAux.spec_full (W.place p.val) hd hA,
    ω.len_spec hd ((W.extended p.val).dom ⟨hA, le_rfl⟩)]
  rfl

lemma len_LS {d} (hd : 0 ≤ d) (B) :
    ω.len (F.LS p w d B).full = d * (F.fam.ρ * B.mass) := by
  rw [LS, len_red ω hd (h.rf.bundle_S ..), h.rf.rank_S]

lemma len_locSlotKer [KernelTheory] {d} (hd : 0 ≤ d) (B P) :
    ω.len (RadcomProviders2.PhaseRF.locSlotKer F p.val d B w P) = d * len (F.slotKer B w P) :=
  ω.len_spec hd ((W.extended _).dom ((KernelTheory.law h).host_slotKer ..))

end Valid
end SeedC07.PhaseRF
end Conjectures.Bsd
end

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/Stain.lean, over the merged
   beam and local slot lemmas above. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomC08Spine
open RadcomMegaC04C06 (SlotTheory Colengths crossKer)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory locSlotKer)
open Filter Set Topology MeasureTheory
open Sheet Arr

namespace RankLowerIndependentRational.Collision

variable {C : Sheet} (ℓ : C.LocLen) {A : C.Ob} {M X Y : C.Cut}

/-- Common colength. -/
def common (A : C.Ob) (M X : C.Cut) : ℝ := ℓ.gap A.full (M ⊔ X)

lemma common_eq (ha : ℓ.Local A.full) (hm : M ≤ A.full) (hx : X ≤ A.full) :
    common ℓ A M X = ℓ.gap A.full X - ℓ.gap M X := by
  rw [common, ℓ.gap_of_ge (sup_le hm hx), ℓ.gap_of_ge hx,
    ℓ.gap_eq_sup (ha.of_le hm) (ha.of_le hx)]
  abel

lemma common_anti (ha : ℓ.Local A.full) (M) : Antitone (common ℓ A M) :=
  fun _ _ h => ℓ.gap_anti_right ha (sup_le_sup le_rfl h)

lemma gap_submod (hm : ℓ.Local M) (X Y : C.Cut) :
    ℓ.gap M (X ⊓ Y) + ℓ.gap M (X ⊔ Y) ≤ ℓ.gap M X + ℓ.gap M Y := by
  simpa only [inf_idem, sup_idem] using ℓ.gap_sort hm hm X Y

lemma common_supermod (ha : ℓ.Local A.full) (hm : M ≤ A.full)
    (hx : X ≤ A.full) (hy : Y ≤ A.full) :
    common ℓ A M X + common ℓ A M Y ≤
      common ℓ A M (X ⊔ Y) + common ℓ A M (X ⊓ Y) := by
  rw [common_eq ℓ ha hm hx, common_eq ℓ ha hm hy,
    common_eq ℓ ha hm (sup_le hx hy), common_eq ℓ ha hm (inf_le_left.trans hx),
    ℓ.gap_of_ge hx, ℓ.gap_of_ge hy, ℓ.gap_of_ge (sup_le hx hy),
    ℓ.gap_of_ge (inf_le_left.trans hx)]
  linarith only [ℓ.val (ha.of_le hx) (ha.of_le hy), gap_submod ℓ (ha.of_le hm) X Y]

lemma le_common (ha : ℓ.Local A.full) (hm : ℓ.Local M) (hx : ℓ.Local X)
    {Z} (m : ℓ.gap M Z ≤ 0) (x : ℓ.gap X Z ≤ 0) :
    ℓ.gap A.full Z ≤ common ℓ A M X := by
  have h := (ℓ.gap_sup_le hm hx Z Z).trans (add_nonpos m x)
  rw [sup_idem] at h
  exact (ℓ.gap_triangle ha (hm.sup hx) Z).trans (add_le_of_nonpos_right h)

/-- Image and kernel of a projector span its object. -/
theorem proj_sup {p : C.Arr} (hp : ClosureC07KernelAux.IsProj p A) :
    p.im ⊔ p.ker = A.full := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [← hp.on.tgt]
    exact p.map_le_full _
  · rw [← hp.on.src]
    exact p.comap_le_full _
  · rw [← ClosureC07KernelAux.isProj_im_rest hp]
    intro x hx
    have e : p x + (ClosureC07KernelAux.rest p) x = x := by
      rw [ClosureC07KernelAux.isProj_rest_apply hp.on, Ob.id_apply hx, add_sub_cancel]
    exact e ▸ Cut.add_mem_sup (p.apply_mem_im x) ((ClosureC07KernelAux.rest p).apply_mem_im x)

lemma proj_colengths (ha : ℓ.Local A.full) {p : C.Arr} (hp : ClosureC07KernelAux.IsProj p A) :
    Colengths A (common ℓ A p.ker) (ℓ.gap p.im) := by
  have i : ℓ.Local p.im := ha.of_le (by rw [← hp.on.tgt]; exact p.map_le_full _)
  have k : p.ker ≤ A.full := by rw [← hp.on.src]; exact p.comap_le_full _
  refine ⟨?_, fun h _ => common_anti ℓ ha _ h, fun h _ => ℓ.gap_anti_right i h, ?_, ?_⟩
  · intro a _
    rw [common, ← proj_sup hp, sup_comm]
    exact ℓ.gap_sup_left_le (ha.of_le k) i a
  · exact fun hx hy => common_supermod ℓ ha k hx hy
  · intro a b _ _
    rw [add_comm]
    exact gap_submod ℓ i ..

lemma gap_im (ha : ℓ.Local A.full) {p : C.Arr} (hp : p.src = A) (X) :
    ℓ.gap p.im X = ℓ.gap A.full (p.comap X) := by
  subst A
  exact ℓ.gap_map p ha le_rfl X

lemma tight (ha : ℓ.Local A.full) {p : C.Arr} (hp : ClosureC07KernelAux.IsProj p A)
    (hx : X ≤ A.full) (g : ℓ.gap X (p.comap X) ≤ 0) :
    common ℓ A p.ker X = ℓ.gap p.im X := by
  refine ((proj_colengths ℓ ha hp).le hx).antisymm ?_
  rw [gap_im ℓ ha hp.on.src]
  exact le_common ℓ ha (ha.of_le (by rw [← hp.on.src]; exact p.comap_le_full _)) (ha.of_le hx)
    (ℓ.gap_of_le (p.comap_mono bot_le)).le g

/-- Projector property of a Boolean mask family. -/
theorem masks_proj {α : Type*} [MeasurableSpace α] {f : Set α → C.Arr}
    (h : RadcomProviders1.Masks A f) {m : Set α} (hm : MeasurableSet m) :
    ClosureC07KernelAux.IsProj (f m) A :=
  ⟨h.on m, by rw [← h.inter hm hm, Set.inter_self]⟩

end RankLowerIndependentRational.Collision

namespace RankLowerIndependentRational.Collision
open SeedC07.PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (p : S) (ω : (W.place p.val).Ev) (w : ℝ)

/-- Defect on a new piece, measured on the destination slot. -/
def stain (D : ℝ) (X : W.C.Cut) (B : Box) (P : Profile G) : ℝ :=
  common ω.len (F.LS p w D B) ((F.eva p w D B).map X) (locSlotKer F p.val D B w P)

variable [KernelTheory] {F p} {R : Rotation (W.evalBase S) G}
  {D : ℝ} {B : Box} {P : Profile G}

variable (h : F.Prefull R)
include h

lemma stain_mono (hD : 0 ≤ D) (X B) :
    Monotone (stain F p ω w D X B) :=
  fun _ _ le => common_anti ω.len (F.localLS w ω hD B) _
    (((KernelTheory.law h.toValid).loc p.property hD).anti B w le)

lemma stain_zero (hD : 0 ≤ D) (X B) : stain F p ω w D X B 0 = 0 := by
  rw [stain, common, ((KernelTheory.law h.toValid).loc p.property hD).zero]
  exact ω.len.gap_of_le le_sup_right

lemma stain_supermod (hD : 0 ≤ D) (X B P Q) :
    stain F p ω w D X B P + stain F p ω w D X B Q ≤
      stain F p ω w D X B (P ⊔ Q) + stain F p ω w D X B (P ⊓ Q) := by
  have k := (KernelTheory.law h.toValid).loc p.property hD
  unfold stain
  rw [k.sup, k.inf, add_comm (common ω.len _ _ (_ ⊓ _))]
  exact common_supermod ω.len (F.localLS w ω hD B) (h.toValid.eva_le ..) (k.le ..) (k.le ..)

lemma gap_locSlotKer (hD : 0 ≤ D) (hP : P ≤ B.profile) :
    ω.len.gap (F.LS p w D B).full (locSlotKer F p.val D B w P) =
      D * (F.fam.ρ * P.mass) := by
  rw [ω.len.gap_of_ge (((KernelTheory.law h.toValid).loc p.property hD).le ..),
    h.toValid.len_LS ω w hD, h.toValid.len_locSlotKer ω w hD,
    (KernelTheory.law h.toValid).len_slotKer,
    inf_eq_left.mpr hP, show F.intensity = _ from h.haar, Intensity.m_haar]
  ring

lemma stain_eq (hD : 0 ≤ D) (X) (hP : P ≤ B.profile) :
    stain F p ω w D X B P =
      D * (F.fam.ρ * P.mass) -
        ω.len.gap ((F.eva p w D B).map X) (locSlotKer F p.val D B w P) := by
  rw [stain, common_eq ω.len (F.localLS w ω hD B) (h.toValid.eva_le ..)
    (((KernelTheory.law h.toValid).loc p.property hD).le ..), gap_locSlotKer ω w h hD hP]

end RankLowerIndependentRational.Collision
end Conjectures.Bsd
end

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/Stain.lean (ray part) and
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/Three.lean. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomC08Spine
open RadcomMegaC04C06 (SlotTheory Colengths crossKer BandWeighted)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory locSlotKer)
open Filter Set Topology MeasureTheory
open Sheet Arr

namespace RankLowerIndependentRational.Collision
open SeedC07.PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {p : S} (ω : (W.place p.val).Ev) (w : ℝ)
  {M B : Box} {D d : ℝ} {n : ℤ}

omit [EvalTheory] in
lemma epi_ray (h : F.Valid) (q : Fit p.val M D B d n) :
    (F.ray p w M D B d).Epi := by
  apply (ClosureStCosetService.LocalAux.weakRF_epi_cross h.rf p.property q.nonneg
    q.cross w).comp (ClosureStCosetService.LocalAux.epi_down (W.place (some p.val)) ..)
  rw [(ClosureStCosetService.LocalAux.down_on (W.place (some p.val)) q.nonneg q.le _).2, (F.fam.cross_on ..).1]

omit [EvalTheory] in
lemma crossKer_le (M D B d) :
    crossKer F.fam p.val w M D B d ≤ (F.LS p w D M).full := by
  rw [← F.src_ray p w M D B d]
  exact (F.ray p w M D B d).comap_le_full _

variable [KernelTheory] {R : Rotation (W.evalBase S) G} {P : Profile G}
variable (h : F.Prefull R)
include h

lemma stain_box (hD : 0 ≤ D) (X) {A : Box} (ha : A ≤ B) (hP : P ≤ A.profile) :
    stain F p ω w D X B P = stain F p ω w D X A P := by
  have hr := ((KernelTheory.law h.toValid).loc p.property hD).res ha w P
  rw [inf_eq_left.mpr hP] at hr
  have t := ClosureStCosetService.LocalAux.redArr_on (W.place (some p.val)) (h := D) (h.rf.valid.res B A w)
  rw [stain_eq ω w h hD X (hP.trans (Box.profile_mono ha)), stain_eq ω w h hD X hP,
    ← hr, ← ω.len.gap_map _ (h.toValid.local_eva w ω hD B X)
      (by rw [t.1]; exact h.toValid.eva_le ..),
    ← Arr.map_comp]
  unfold eva
  rw [← ClosureStCosetService.LocalAux.redArr_comp, h.rf.res_eval ha]
  rw [(h.rf.valid.eval ..).2, (h.rf.valid.res ..).1]

variable [LocalTheory] {U : Set (Z G)}

lemma mask_full_gap (q : Fit p.val M D B d n) (hU : MeasurableSet U) :
    ω.len.gap (F.LS p w D M).full
      ((F.loc p D M w U).comap (crossKer F.fam p.val w M D B d)) =
    d * (F.fam.ρ * (B.profile.piece (back (R.α (Sigma.mk p ω)) n U)).mass) := by
  rw [h.toSeeded.gap_ray w ω q hU le_rfl,
    Arr.map_full (F.src_ray ..), (epi_ray w h.toValid q).im, tgt_ray]
  exact gap_locSlotKer ω w h q.nonneg (Profile.piece_le _)

lemma mask_tight (q : Fit p.val M D B d n) (hU : MeasurableSet U) {c}
    (hc : d * (F.fam.ρ * (B.profile.piece (back (R.α (Sigma.mk p ω)) n U)).mass) = c) :
    common ω.len (F.LS p w D M) (F.loc p D M w U).ker (crossKer F.fam p.val w M D B d) = c ∧
    ω.len.gap (F.loc p D M w U).im (crossKer F.fam p.val w M D B d) = c := by
  have hD := q.nonneg.trans q.le
  have hl := F.localLS w ω hD M
  have hk := crossKer_le (F := F) (p := p) w M D B d
  have hp := masks_proj ((LocalTheory.law h.toValid p.property hD).masks M w) hU
  have hup := (gap_im ω.len hl hp.on.src _).trans ((mask_full_gap ω w h q hU).trans hc)
  refine ⟨(tight ω.len hl hp hk ?_).trans hup, hup⟩
  rw [h.toSeeded.gap_ray w ω q hU hk,
    show crossKer F.fam p.val w M D B d = (F.ray p w M D B d).ker from rfl,
    Arr.map_ker, LocLen.gap_bot_left]

lemma stain_ray (q : Fit p.val M D B D n) (hU : MeasurableSet U)
    {X} (hX : X ≤ (F.LT p w D).full) :
    stain F p ω w D X B (B.profile.piece (back (R.α (Sigma.mk p ω)) n U)) =
    common ω.len (F.LS p w D M) ((F.eva p w D M).map X)
      ((F.loc p D M w U).comap (crossKer F.fam p.val w M D B D)) := by
  rw [stain_eq ω w h q.nonneg X (Profile.piece_le _),
    common_eq ω.len (F.localLS w ω q.nonneg M) (h.toValid.eva_le ..)
      (((F.loc p D M w U).comap_le_full _).trans_eq (congrArg Ob.full
        (((LocalTheory.law h.toValid p.property q.nonneg).masks M w).on U).src)),
    mask_full_gap ω w h q hU, h.toSeeded.gap_ray_eva w ω q hU X,
    show F.dropT p w D D = (F.LT p w D).id from
      ClosureStCosetService.LocalAux.killed_reduce_eq _
        (ClosureStCosetService.LocalAux.killed_red _ q.nonneg _), Ob.map_id, inf_eq_left.mpr hX]

/-- Joint collision colength in a masked common slot
is paid for by the stain on the new (third) piece. -/
lemma common_le_stain {A C : Box} {i j : ℤ}
    (fa : Fit p.val M D A D i) (fb : Fit p.val M D B D j) (fc : Fit p.val M D C D n)
    (hU : MeasurableSet U)
    (ha : A.profile.piece (back (R.α (Sigma.mk p ω)) i U) ≤ P)
    (hb : B.profile.piece (back (R.α (Sigma.mk p ω)) j U) ≤ P) :
    common ω.len (F.LS p w D M) (F.loc p D M w U).ker
        (crossKer F.fam p.val w M D C D ⊔
          (crossKer F.fam p.val w M D A D ⊓ crossKer F.fam p.val w M D B D)) ≤
      stain F p ω w D (F.specKer p w D P) C (C.profile.piece (back (R.α (Sigma.mk p ω)) n U)) := by
  have hp := masks_proj ((LocalTheory.law h.toValid p.property fa.nonneg).masks M w) hU
  have hl := F.localLS w ω fa.nonneg M
  have hey := h.toValid.local_eva w ω fa.nonneg M (F.specKer p w D P)
  have hk (B) := crossKer_le (F := F) (p := p) w M D B D
  apply le_trans ((proj_colengths ω.len hl hp).le
    (sup_le (hk C) (inf_le_left.trans (hk A))))
  rw [gap_im ω.len hl hp.on.src,
    stain_ray ω w h fc hU (h.toValid.specKer_le w fa.nonneg P)]
  refine le_common ω.len hl hey (hl.of_le
    (((F.loc p D M w U).comap_le_full _).trans_eq (congrArg Ob.full hp.on.src))) ?_
    (ω.len.gap_of_le (Arr.comap_mono _ le_sup_left)).le
  apply (ω.len.gap_anti_right hey (Arr.comap_mono _ le_sup_right)).trans
  rw [Arr.comap_inf]
  apply (ω.len.gap_to_inf hey ..).trans
  rw [h.toSeeded.feed w ω fa hU ha le_rfl, h.toSeeded.feed w ω fb hU hb le_rfl, zero_add]

end RankLowerIndependentRational.Collision
end Conjectures.Bsd
end

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/Three.lean. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomMegaC04C06 (SlotTheory Colengths crossKer BandWeighted)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory locSlotKer)
open Set MeasureTheory

namespace RankLowerIndependentRational.Collision
open SeedC07.PhaseRF

variable {G : QGroup}

lemma translate_le_translate {I J : Band} (h : I ≤ J) (s : ℝ) :
    I.translate s ≤ J.translate s := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Band.lo_translate, Band.lo_translate]
    linarith
  · rw [Band.hi_translate, Band.hi_translate]
    linarith

lemma t_inv (y : Z G) : y⁻¹.t = -y.t := by
  have e := Z.t_mul y⁻¹ y
  rw [inv_mul_cancel, Z.t_one] at e
  linarith

lemma strip_ae (I : Band) :
    I.strip =ᵐ[kappa G] (Z.t ⁻¹' I.oc) := by
  exact (kappa_time G).quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ioc

variable {U : Set (Z G)}

lemma on_strip (I : Band) {f : Z G → ℝ} (hf : Continuous f) :
    IntegrableOn f I.strip (kappa G) :=
  (hf.continuousOn.integrableOn_compact I.isBounded_strip.isCompact_closure).mono_set
    subset_closure

lemma strip_sum {I : Band} {ι : Type} [Fintype ι] {J : ι → Band} (part : I.Subdivision J)
    (hU : MeasurableSet U) {f : Z G → ℝ} (hf : Continuous f) :
    ∑ i, ∫ z in U ∩ (J i).strip, f z ∂kappa G =
      ∫ z in U ∩ I.strip, f z ∂kappa G := by
  have hae : (⋃ i, (J i).strip) =ᵐ[kappa G] I.strip := by
    refine (Filter.EventuallyEqSet.iUnion fun i => strip_ae (J i)).trans ?_
    rw [← preimage_iUnion, part.union_oc]
    exact (strip_ae I).symm
  rw [← integral_iUnion_fintype (fun _ => hU.inter (Band.measurableSet_strip _)) _ _,
    ← inter_iUnion]
  · exact setIntegral_congr_set (Filter.EventuallyEqSet.inter (.refl _ _) hae)
  · exact fun _ _ h => (part.disj h).disjoint_strip.mono inter_subset_right inter_subset_right
  · exact fun _ => (on_strip _ hf).mono_set inter_subset_right

lemma mask_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (I : Band) (hU : MeasurableSet U) :
    BandWeighted I (fun J => ρ * (kappa G).real (U ∩ J.strip))
      (fun J => ρ * ∫ z in U ∩ J.strip, z.R ∂kappa G) where
  nonneg _ := mul_nonneg hρ measureReal_nonneg
  lo {J} _ := by
    rw [mul_assoc, ← smul_eq_mul ((kappa G).real _), ← setIntegral_const]
    apply mul_le_mul_of_nonneg_left _ hρ
    exact setIntegral_mono_on ((on_strip J continuous_const).mono_set inter_subset_right)
      ((on_strip J Z.continuous_R).mono_set inter_subset_right)
      (hU.inter J.measurableSet_strip) fun z hz => (J.nuLo_lt_R hz.2).le
  hi {J} _ := by
    rw [mul_assoc, ← smul_eq_mul ((kappa G).real _), ← setIntegral_const]
    apply mul_le_mul_of_nonneg_left _ hρ
    exact setIntegral_mono_on ((on_strip J Z.continuous_R).mono_set inter_subset_right)
      ((on_strip J continuous_const).mono_set inter_subset_right)
      (hU.inter J.measurableSet_strip) fun z hz => (J.R_lt_nuHi hz.2).le
  add _ _ _ _ part := by
    rw [← Finset.mul_sum]
    simpa using congrArg (ρ * ·) (strip_sum part hU (continuous_const (y := (1 : ℝ))))
  addν _ _ _ _ part := by rw [← Finset.mul_sum, strip_sum part hU Z.continuous_R]

lemma piece_mass (hU : MeasurableSet U) (x : Z G) (I : Band) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (((I.translate (j * x.t)).box t).profile.piece (back x (-j) U)).mass =
      (kappa G).real (U ∩ I.strip) * t := by
  have tp (n : ℕ) : (x ^ n).t = n * x.t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Z.t_mul, ih, Nat.cast_succ, add_mul, one_mul]
  rw [← Profile.mass_rt _ (x ^ (- (j : ℤ))), piece_back_rt _ _ _ hU,
    zpow_neg, zpow_natCast, t_inv, tp]
  have e : ((I.translate (j * x.t)).box t).translate (-(j * x.t)) = I.box t :=
    Box.ext (by simp [Band.translate_translate]) rfl
  rw [e, Profile.mass_piece _ hU, show (I.box t).profile.toFun = _
      from funext (Box.profile_apply (I.box t)),
    Band.band_box, setIntegral_indicator I.measurableSet_strip,
    setIntegral_const, smul_eq_mul, I.h_box_of_nonneg ht]

lemma piece_le (hU : MeasurableSet U) (x : Z G) (n : ℤ) (I : Band)
    {t : ℝ} (ht : 0 ≤ t) {P : Profile G}
    (hp : ∀ z ∈ U, t ≤ P (z * (x ^ n)⁻¹)) :
    (I.box t).profile.piece (back x n U) ≤ P.piece (back x n U) := by
  intro z
  rw [Profile.piece_apply _ (measurableSet_back _ _ hU),
    Profile.piece_apply _ (measurableSet_back _ _ hU)]
  by_cases hz : z ∈ back x n U
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    refine ((I.box t).profile_le z).trans ?_
    rw [I.h_box_of_nonneg ht]
    simpa using hp (z * x^n) hz
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

lemma beam_exists (p : Nat.Primes) (I : Band) {D : ℝ} (hD : 0 ≤ D) (H : ℝ) :
    ∃ M, ∀ j : ℕ, j ≤ 2 →
      Fit p M D ((I.translate (j * logPrime p)).box H) D (-j) := by
  let P (j : ℕ) (t : ℝ) :=
    Fit p (I.box t) D ((I.translate (j * logPrime p)).box H) D (-j)
  have hp j : ∀ᶠ t in Filter.atTop, P j t :=
    Fit.eventually p I hD (-j) _ (by simp [Band.translate_translate])
  obtain ⟨t, a, b, c⟩ := ((hp 0).and ((hp 1).and (hp 2))).exists
  refine ⟨I.box t, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

section Three

variable [EvalTheory] [KernelTheory] [LocalTheory] [SlotTheory]
variable {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {p : S} (ω : (W.place p.val).Ev) (w : ℝ)

include h

/-- Three-cell lower bound. H is any thickness allowance for all
three pieces combined. -/
theorem three {D H} (hD : 0 ≤ D) (I : Band)
    (dur : H * (logPrime p.val * (I.translate (logPrime p.val)).nuHi) ≤ D)
    (hU : MeasurableSet U)
    {A : Box} (high : A.band = I.translate (2 * logPrime p.val))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ch : c ≤ A.h)
    (total : a + b + c ≤ H)
    {P Q : Profile G}
    (ga : ∀ z ∈ U, a ≤ P z)
    (gb : ∀ z ∈ U, b ≤ P (z * R.α (Sigma.mk p ω)))
    (gc : ∀ z ∈ U, c ≤ Q (z * R.α (Sigma.mk p ω) ^ 2)) :
    logPrime p.val * (F.fam.ρ * ∫ z in U ∩ I.strip, z.R ∂kappa G) *
        (a + p.val.val * b) * c ≤
      stain F p ω w D (F.specKer p w D P) A (Q.piece (back (R.α (Sigma.mk p ω)) (-2) U)) := by
  let J := I.translate (logPrime p.val)
  obtain ⟨M, fit⟩ := beam_exists p.val I hD H
  have f0 : Fit p M D (I.box H) D 0 := by simpa using fit 0 (by decide)
  have f1 : Fit p M D (J.box H) D (-1) := by simpa [J] using fit 1 (by decide)
  have f2 : Fit p M D (A.band.box H) D (-2) := by simpa [high] using fit 2 (by decide)
  have jk : A.band = J.translate (logPrime p.val) := by
    simp [high, J, Band.translate_translate, two_mul]
  have cols := proj_colengths ω.len (F.localLS w ω hD M)
    (masks_proj ((LocalTheory.law h.toValid p.property hD).masks M w) hU)
  apply le_trans (SlotTheory.threeCollision h.rf p.property w
    (I := I) (J := J) rfl jk ha hb hc total dur f0.cross f1.cross f2.cross
    (mask_weighted h.ρ_pos.le I hU) cols ?_)
  · let C := A.band.box c
    have ca : C ≤ A := ⟨le_rfl, (A.band.h_box_of_nonneg hc).trans_le ch⟩
    apply le_trans (common_le_stain ω w h
      (f0.thinner (a' := a) (by linarith only [total, hb, hc]) hD le_rfl)
      (f1.thinner (a' := b) (by linarith only [total, ha, hc]) hD le_rfl)
      (f2.thinner (a' := c) (by linarith only [total, ha, hb]) hD le_rfl)
      hU (P := P)
      ((piece_le hU _ 0 _ ha (by simpa using ga)).trans P.piece_le)
      ((piece_le hU _ (-1) _ hb (by simpa using gb)).trans P.piece_le))
    rw [← stain_box ω w h hD _ ca C.profile.piece_le]
    exact stain_mono ω w h hD _ A
      (piece_le hU _ (-2) _ hc (by simpa [zpow_ofNat] using gc))
  · intro j hj I' he t ht d hd
    have q := (fit j hj).weaker (A := (I'.translate (j * logPrime p.val)).box t)
      ⟨translate_le_translate he _, max_le_max ht.2 le_rfl⟩ hd.1 hd.2
    apply mask_tight ω w h q hU
    have e := piece_mass hU (R.α (Sigma.mk p ω)) I' j ht.1
    rw [show (R.α (Sigma.mk p ω)).t = logPrime p.val from rfl] at e
    rw [e]
    ring

end Three

end RankLowerIndependentRational.Collision
end Conjectures.Bsd
end

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

/-- Match both coarse ramps and all three scaling fields at the arithmetic universe. -/
theorem energy : SpineP677.Phase.EnergyStatement.{1} := by
  intro t a G B R h c ramp full trace law scaling
  have ramps : RampLaw t a := ⟨ramp.scalar, ramp.elliptic⟩
  exact Energy.numeric ramps full trace law ⟨scaling.lower, scaling.rt, scaling.scale⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
