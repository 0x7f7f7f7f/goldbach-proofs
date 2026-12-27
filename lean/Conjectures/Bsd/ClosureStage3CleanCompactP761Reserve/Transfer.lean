import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Energy
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_07_Interfaces
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra
import Conjectures.Bsd.ClosureC07LocalTheory.CohLoc
import Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C07PhaseV

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Port of the merged `Conjectures.Bsd.ClosureMixEnergyService` (openai/math
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2) onto `MegaC14C15`. -/

/-!
# Energy port, part 2: saturation, slopes, semistability of products, lower bounds and `energyOfTwo`
-/

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.Sheet
theorem kerKill {C : Sheet} (f : C.Arr) : f.map f.ker = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2
theorem fullQuot {C : Sheet} [C.Ab] (X : C.Ob) : (X.quot X.full).full = ⊥ := by
  have h : (X.proj X.full).Epi := Coker.proj_epi _ _ _
  have he : (X.proj X.full).src.full = (X.proj X.full).ker := by
    unfold Ob.proj
    rw [Coker.proj_src,Coker.proj_ker,inf_idem]
  unfold Ob.quot
  rw [←h,Arr.im,he,kerKill]
theorem satFull (W : Coh) (X : W.C.Ob) : W.sat X (W.η.ob X).full = X.full := by
  have hF : W.η.cut X.full = (W.η.ob X).full :=
    Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)
  have witness : ∃ U, W.Saturated X U ∧ W.η.cut U = (W.η.ob X).full := by
    refine ⟨X.full, ⟨le_rfl, (W.bundle_iff _).mpr ?_⟩,hF⟩
    intro V hV _
    rw [fullQuot] at hV
    exact bot_unique hV
  suffices ∀ U, W.Saturated X U ∧ W.η.cut U = (W.η.ob X).full → U = X.full from
    this _ (Classical.epsilon_spec witness)
  rintro U ⟨hs,h⟩
  let p := X.proj U
  have hker : p.ker = U := by
    unfold p Ob.proj
    rw [Coker.proj_ker,inf_eq_left.mpr hs.le]
  have hsrc : p.src = X := Coker.proj_src _ _ _
  have hcut : W.η.cut p.im = ⊥ := by
    have hpp (V : W.C.Cut) (hv : V ≤ p.src.full) :
        W.η.cut (p.map V) = (W.η.arr p).map (W.η.cut V) :=
      Sheet.Map.PP.map (F:=W.η) p V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hv
    rw [Arr.im,hpp _ le_rfl,hsrc,hF,←h,←hker,←hpp p.ker (fun _ hx => hx.1),kerKill]
    exact Sheet.Map.PP.bot (F:=W.η)
  have him : p.im = ⊥ := (W.bundle_iff _).mp hs.bundle (by
    change p.im ≤ p.tgt.full
    exact (show p.Epi from Coker.proj_epi _ _ _).le) hcut
  refine le_antisymm hs.le ?_
  rw [←hker,←hsrc]
  intro x hx
  exact ⟨hx,show p.run x ∈ (⊥ : W.C.Cut) by rw [←him]; exact ⟨x,hx,rfl⟩⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.Sheet
theorem satBot [W.Strict] {X : W.C.Ob} (hx : W.Bundle X) : W.sat X ⊥ = ⊥ := by
  have w : ∃ U, W.Saturated X U ∧ W.η.cut U = ⊥ := by
    refine ⟨⊥, ⟨bot_le,?_⟩,Sheet.Map.PP.bot (F:=W.η)⟩
    rw [Ob.quot,StrictZero.proj_bot]
    exact hx
  have ht := Classical.epsilon_spec w
  exact (W.bundle_iff X).mp hx ht.1.le ht.2
theorem botReg {X : W.C.Ob} (hx : W.Bundle X) : W.Reg X ⊥ :=
  ⟨⟨hx,bot_le⟩,⊥,bot_le,Sheet.Map.PP.bot (F:=W.η)⟩
theorem fullReg {X : W.C.Ob} (hx : W.Bundle X) : W.Reg X (W.η.ob X).full :=
  ⟨⟨hx,le_rfl⟩,X.full,le_rfl,Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped NNReal
variable {A : W.C.Ob} {t : ℝ}
theorem semiH [W.Strict] (hs : W.Semi A t) (x : ℝ) :
    (W.D A).H x = max (t-x) 0 * W.r A := by
  let L := (W.D A).score x '' {U | (W.D A).Reg U}
  have he : max (t-x) 0 * W.r A ∈ L := by
    rcases le_total t x with h|h
    · refine ⟨⊥,botReg hs.bundle,?_⟩
      change W.charge (W.sat A ⊥) - x * len (⊥ : W.G.Cut) = _
      rw [satBot hs.bundle,W.charge.zero, Sheet.Cut.len_bot, max_eq_right (sub_nonpos.mpr h)]
      ring
    · refine ⟨(W.η.ob A).full,fullReg hs.bundle,?_⟩
      change W.charge (W.sat A (W.η.ob A).full) - x * W.r A = _
      rw [satFull,max_eq_left (sub_nonneg.mpr h)]
      change W.d A - _ = _
      rw [hs.eq,sub_mul]
  have hL : ∀ y ∈ L, y ≤ max (t-x) 0 * W.r A := by
    rintro _ ⟨U,(hu : W.Reg A U),rfl⟩
    change W.deg A U - x * len U ≤ _
    calc
      _ ≤ (t-x)*len U := by rw [sub_mul]; exact sub_le_sub (hs.le hu) le_rfl
      _ ≤ max (t-x) 0 * len U := mul_le_mul_of_nonneg_right (le_max_left _ _) U.len_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (len_mono hu.le) (le_max_right _ _)
  exact le_antisymm (csSup_le ⟨_,he⟩ hL) (le_csSup ⟨_,fun y hy => hL y hy⟩ he)
theorem semiCall [W.Strict] (hs : W.Semi A t) :
    (W.slope A).call = (W.D A).H := by
  refine Classical.epsilon_spec (p:=fun s : SLaw => s.call = (W.D A).H) ?_
  refine ⟨(W.r A).toNNReal • SLaw.dirac t, ?_⟩
  funext x
  rw [semiH hs, SLaw.call,SLaw.μ_smul,integral_smul_nnreal_measure,SLaw.dirac]
  simp [NNReal.smul_def, max_eq_left (show 0 ≤ W.r A from (W.η.ob A).rk_nonneg), mul_comm]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped NNReal
variable {A B : W.C.Ob} {t s : ℝ}
theorem bounded [W.Strict] (hs : W.Semi A t) : ∀ᵐ x ∂(W.slope A).μ, x ≤ t := by
  have h : (W.slope A).call t = 0 := by rw [semiCall hs,semiH hs]; simp
  have hi : Integrable (fun x : ℝ => max (x-t) 0) (W.slope A).μ :=
    ((W.slope A).integrable.sub (integrable_const t)).sup (integrable_const 0)
  have e := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right (x-t) 0) hi).mp h
  filter_upwards [e] with x hx
  exact sub_nonpos.mp ((le_max_left (x-t) 0).trans (le_of_eq hx))
theorem joint [W.Strict] [W.TensorCompat] (hs : W.Semi A s) (ht : W.Semi B t) :
    (W.slope (A*B)).call (s+t) = 0 := by
  rw [W.slope_mul hs.bundle ht.bundle,SLaw.call,SLaw.μ_mul,Measure.conv]
  rw [integral_map (by fun_prop) (by fun_prop)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (W.slope B).μ)).ae (bounded hs), (Measure.quasiMeasurePreserving_snd (μ := (W.slope A).μ)).ae (bounded ht)] with z hz hw
  exact max_eq_right (sub_nonpos.mpr (add_le_add hz hw))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.Sheet
variable {A : W.C.Ob} {U V : W.C.Cut}
theorem mapCutMono {C D : Sheet} (F : C.Map D) [F.PP] :
    Monotone F.cut := by
  intro U V h
  rw [←sup_eq_right]
  unfold Map.cut
  rw [←Map.PP.sup (F:=F),sup_eq_right.mpr h]
theorem maximal {f : W.C.Arr} (hf : W.Bundle f.tgt) (hV : V ≤ f.src.full)
    (h : W.η.cut V ≤ W.η.cut f.ker) : V ≤ f.ker := by
  have h0 : W.η.cut (f.map V) = ⊥ := by
    rw [show W.η.cut (f.map V) = (W.η.arr f).map (W.η.cut V) from
      Map.PP.map (F:=W.η) _ _ (Map.Total.all _) (Map.Total.all _) hV]
    rw [sendKer] at h
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ (W.η.arr f).ker from h hx).2
  have hv0 : f.map V = ⊥ := (W.bundle_iff _).mp hf (by
    rintro _ ⟨x,_,rfl⟩; exact W.C.tgt_rule f.good x) h0
  intro x hx
  exact ⟨hV hx,show f.run x ∈ (⊥ : W.C.Cut) by rw [←hv0];exact ⟨x,hx,rfl⟩⟩
theorem maxSat (hs : W.Saturated A U) (hv : V ≤ A.full) (h : W.η.cut V ≤ W.η.cut U) :
    V ≤ U := by
  have he : (A.proj U).ker = U := by unfold Ob.proj; rw [Coker.proj_ker,inf_eq_left.mpr hs.le]
  rw [←he] at h ⊢
  exact maximal (f:=A.proj U) hs.bundle (by unfold Ob.proj;rw [Coker.proj_src];exact hv) h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.Sheet
variable {A : W.C.Ob} {U V : W.C.Cut}
theorem vertical {f : W.C.Arr} (h : V ≤ f.tgt.full) (hz : W.η.cut V = ⊥) :
    W.η.cut (f.comap V) = W.η.cut f.ker := by
  rw [sendKer, show W.η.cut (f.comap V) = (W.η.arr f).comap (W.η.cut V) from
    Map.PP.comap (F:=W.η) f V (Map.Total.all _) (Map.Total.all _) h, hz]
  rfl
theorem saturatedOfMax (hu : U ≤ A.full)
    (hm : ∀ V, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  refine ⟨hu,(W.bundle_iff _).mpr ?_⟩
  intro V hv hz
  let f := A.proj U
  have hf : f.Epi := Coker.proj_epi _ _ _
  have he : f.ker = U := by unfold f Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have e := vertical (f:=f) hv hz
  rw [he] at e
  have h := hm (f.comap V) (by
    rw [←show f.src = A from Coker.proj_src _ _ _]
    exact fun _ hx => hx.1) e.le
  rw [←he] at h
  apply bot_unique
  intro y hy
  have hry : y ∈ f.im := hf.symm ▸ (show y ∈ f.tgt.full from hv hy)
  obtain ⟨x,hx,rfl⟩ := hry
  exact (show x ∈ f.ker from h ⟨hx,hy⟩).2
theorem satData {X : W.G.Cut} (hr : W.Reg A X) :
    W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X := by
  refine Classical.epsilon_spec (p:=fun V => W.Saturated A V ∧ W.η.cut V = X) ?_
  obtain ⟨U,hu,rfl⟩ := hr.lift
  let f := A.proj U
  have he : f.ker = U := by unfold f Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have hs : f.src = A := Coker.proj_src _ _ _
  obtain ⟨Z,hz,h0,hq⟩ := W.exists_torsion f.tgt
  have h := vertical (f:=f) hz h0
  rw [he] at h
  refine ⟨f.comap Z,saturatedOfMax ?_ ?_,h⟩
  · rw [←hs]; exact fun _ hx => hx.1
  intro V hv hh
  rw [h,←he] at hh
  have hsub : V ≤ (Arr.comp (f.tgt.proj Z) f).ker := maximal (f:=Arr.comp (f.tgt.proj Z) f) hq (show V ≤ f.src.full by rw [hs];exact hv) (by
    have H : f.ker ≤ (Arr.comp (f.tgt.proj Z) f).ker := by
      intro x hx
      refine ⟨hx.1,?_⟩
      change (f.tgt.proj Z).run (f.run x) = 0
      rw [show f.run x = 0 from hx.2,map_zero]
    exact hh.trans (mapCutMono W.η H))
  have ho : (f.tgt.proj Z).ker = Z := by unfold Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hz]
  intro x hx
  refine ⟨(show x ∈ (Arr.comp (f.tgt.proj Z) f).ker from hsub hx).1,?_⟩
  rw [←ho]
  refine ⟨?_,(show x ∈ (Arr.comp (f.tgt.proj Z) f).ker from hsub hx).2⟩
  unfold Ob.proj
  rw [Coker.proj_src]
  exact W.C.tgt_rule f.good x
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem imVal {C : Sheet} (q : C.Charge) {f : C.Arr} (hf : f.Mono) :
    q f.im = q f.src.full := by
  have h := q.map f (le_refl _)
  rw [hf,inf_bot_eq,q.zero,add_zero] at h
  exact h
theorem imRank {f : W.C.Arr} (hf : f.Mono) : len (W.η.cut f.im) = W.r f.src := by
  rw [sendImage]
  have hm : (W.η.arr f).Mono := by
    unfold Arr.Mono
    rw [←sendKer,hf]
    exact Map.PP.bot (F:=W.η)
  have h := imVal (Length.charge W.G) hm
  rw [W.η.src_arr] at h
  exact h
theorem imSat {f g : W.C.Arr} (h : ShortExact f g) (hq : W.Bundle g.tgt) :
    W.Saturated f.tgt f.im := by
  apply saturatedOfMax
  · rintro _ ⟨x,_,rfl⟩
    exact W.C.tgt_rule f.good x
  intro V hv e
  rw [h.mid] at hv
  rw [h.eq] at e ⊢
  exact maximal hq hv e
theorem semi_test (hs : W.Semi A t) {f g : W.C.Arr}
    (h : ShortExact f g) (he : f.tgt = A) (hq : W.Bundle g.tgt) :
    W.d f.src ≤ t * W.r f.src := by
  subst A
  have hu := imSat h hq
  have hr : W.Reg f.tgt (W.η.cut f.im) :=
    ⟨⟨hs.bundle,by
      have hh := mapCutMono W.η hu.le
      rw [show W.η.cut f.tgt.full = (W.η.ob f.tgt).full from Map.PP.full (F:=W.η) _ (Map.Total.all _)] at hh
      exact hh⟩,f.im,hu.le,rfl⟩
  obtain ⟨hv,he⟩ := satData hr
  have heq := le_antisymm (maxSat hu hv.le he.le) (maxSat hv hu.le he.ge)
  have hh := hs.le hr
  rw [Coh.deg,heq,imVal W.charge h.mono,imRank h.mono] at hh
  exact hh
theorem short_mul {f g : W.C.Arr} (h : ShortExact f g) (hb : W.Bundle B) :
    ShortExact (f*B.id) (g*B.id) := by
  refine ⟨hb.flat h.toExact,?_, RightExact.epi _ h.epi⟩
  let z := f.src.zero f.src
  have he : z.im = ⊥ := by
    apply bot_unique; rintro _ ⟨x,_,rfl⟩; rfl
  have heq := hb.flat (f:=z) (g:=f) ⟨rfl,he.trans (Eq.symm h.mono)⟩
  unfold Arr.Mono
  rw [←heq.eq,Arr.im,Tensor.src_mul,Rectangle.full_mul,
    Rectangle.map_mul (le_refl _) (le_refl _)]
  change z.im * B.id.im = _
  rw [he,Rectangle.bot_mul]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem monoBundle {f : W.C.Arr} (hb : W.Bundle f.tgt) (hf : f.Mono) :
    W.Bundle f.src := by
  rw [W.bundle_iff]
  intro U h hu
  have h0 := maximal (f:=f) hb h (hu.le.trans bot_le)
  exact bot_unique (h0.trans (le_of_eq hf))
theorem descend [W.Strict] (ha : W.Bundle A) (ea : W.d A = t * W.r A)
    (hb : W.Semi B s) (hp : 0 < W.r B) (hh : W.Semi (A*B) (t+s)) :
    W.Semi A t := by
  refine ⟨ha,ea,?_⟩
  intro U hu
  obtain ⟨hv,he⟩ := satData hu
  let V := W.sat A U
  let f := A.incl V
  let g := A.proj V
  have ht : f.tgt = A := Reg.incl_tgt _ _ _
  have hi : f.im = V := by unfold f Ob.incl;rw [Reg.incl_im, inf_eq_left.mpr hv.le]
  have sk : g.ker = V := by unfold g Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hv.le]
  have h : ShortExact f g := ⟨⟨ht.trans (Eq.symm (Coker.proj_src _ _ _)),hi.trans sk.symm⟩,
    Reg.incl_mono _ _ _, Coker.proj_epi _ _ _⟩
  have h0 : W.Bundle f.src := monoBundle (by rw [ht];exact ha) h.mono
  have he' := semi_test hh (short_mul h hb.bundle) (by rw [Tensor.tgt_mul,ht];rfl)
    (by rw [Tensor.tgt_mul]; exact hv.bundle.mul hb.bundle)
  rw [Tensor.src_mul, W.d_mul h0, prodRank,show B.id.src = B from rfl,hb.eq] at he'
  have hz := imVal W.charge h.mono
  have hr := imRank (W:=W) h.mono
  rw [hi] at hz hr
  rw [he] at hr
  change W.charge V ≤ t * len U
  rw [hz,hr]
  change W.d f.src ≤ _
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [he']
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

open MeasureTheory
theorem lowerMass [W.Strict] (ha : W.Semi A t) :
    W.r A ≤ (W.slope A).mass := by
  have e : (W.slope A).call (t-1) = W.r A := by
    rw [semiCall ha,semiH ha,sub_sub_cancel,max_eq_left zero_le_one,one_mul]
  rw [←e,SLaw.call]
  have hi : Integrable (fun x : ℝ => max (x-(t-1)) 0) (W.slope A).μ :=
    ((W.slope A).integrable.sub (integrable_const _)).sup (integrable_const 0)
  have h := integral_mono_ae hi (integrable_const (1:ℝ)) (by
    filter_upwards [bounded ha] with x hx
    exact max_le (by linarith) zero_le_one)
  simpa [SLaw.mass,integral_const] using h
theorem massTimes (S T : SLaw) : (S*T).mass = S.mass * T.mass := by
  simp [SLaw.mass,Measure.conv,measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1+p.2)) MeasurableSet.univ]
  rw [←Set.univ_prod_univ,Measure.prod_prod, ENNReal.toReal_mul]
theorem sameBad {C : W.C.Ob} (ha : (W.slope A).call ≠ (W.D A).H)
    (hc : (W.slope C).call ≠ (W.D C).H) : W.slope A = W.slope C := by
  have h (X : W.C.Ob) (hh : (W.slope X).call ≠ (W.D X).H) : 
      (fun s : SLaw => s.call = (W.D X).H) = fun _ => False := by
    funext s
    exact propext ⟨fun hs => hh (Classical.epsilon_spec (p:=fun z : SLaw => z.call = (W.D X).H) ⟨s,hs⟩),False.elim⟩
  unfold Coh.slope Deg.slope
  rw [h A ha,h C hc]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem productCut {C D : Sheet} [D.Length] (F : C.Map D) [F.Total] [F.PP] (f : C.Arr)
    {V : C.Cut} (hv : V ≤ f.src.full) :
    len (F.cut (f.map V)) + len (F.cut (V ⊓ f.ker)) = len (F.cut V) := by
  have ha : F.cut V ≤ (F.arr f).src.full := by
    have hh := mapCutMono F hv
    rw [show F.cut f.src.full = (F.ob f.src).full from Map.PP.full (F:=F) _ (Map.Total.all _)] at hh
    rw [F.src_arr]; exact hh
  have h := (Length.charge D).map (F.arr f) ha
  have hm : F.cut (f.map V) = (F.arr f).map (F.cut V) :=
    Map.PP.map (F:=F) _ _ (Map.Total.all _) (Map.Total.all _) hv
  have hi : F.cut (V ⊓ f.ker) = F.cut V ⊓ F.cut f.ker :=
    Map.PP.inf (F:=F) _ _ (Map.Total.all _) hv (fun _ hx => hx.1)
  rw [hm,hi,sendKer]
  exact h
theorem posCharge {V : W.C.Cut} (hv : V ≤ A.full) (h : W.η.cut V = ⊥) :
    0 ≤ W.charge V := by
  let f := A.incl V
  have hm : f.Mono := Reg.incl_mono _ _ _
  have hi : f.im = V := by unfold f Ob.incl;rw [Reg.incl_im, inf_eq_left.mpr hv]
  have hr := imRank (W:=W) hm
  have hd := imVal W.charge hm
  rw [hi,h,Cut.len_bot] at hr
  rw [←hi,hd]
  by_cases he : f.src.full = ⊥
  · rw [he,W.charge.zero]
  exact (W.tor_pos (A:=f.src) hr.symm he).le
theorem allCuts (hs : W.Semi A t) {U : W.C.Cut} (hu : U ≤ A.full) :
    W.charge U ≤ t * len (W.η.cut U) := by
  have hr : W.Reg A (W.η.cut U) :=
    ⟨⟨hs.bundle,by
      have hh := mapCutMono W.η hu
      rw [show W.η.cut A.full = (W.η.ob A).full from Map.PP.full (F:=W.η) _ (Map.Total.all _)] at hh
      exact hh⟩,U,hu,rfl⟩
  let V := W.sat A (W.η.cut U)
  obtain ⟨hv,he⟩ := satData hr
  have huv : U ≤ V := maxSat hv hu he.ge
  let p := A.proj U
  have hk : p.ker = U := by unfold p Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have hl : V ≤ p.src.full := by rw [show p.src = A from Coker.proj_src _ _ _];exact hv.le
  have hp : W.η.cut (p.map V) = ⊥ := by
    have eq : W.η.cut V = W.η.cut p.ker := he.trans (congrArg _ hk.symm)
    rw [show W.η.cut (p.map V) = (W.η.arr p).map (W.η.cut V) from
      Map.PP.map (F:=W.η) _ _ (Map.Total.all _) (Map.Total.all _) hl,eq,sendKer,kerKill]
  have hn := posCharge (A:=p.tgt) (V:=p.map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule p.good x) hp
  have eq := W.charge.map p hl
  rw [hk,inf_eq_right.mpr huv] at eq
  refine le_trans ?_ (hs.le hr)
  change W.charge U ≤ W.charge V
  rw [←eq]
  exact le_add_of_nonneg_left hn
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem sepPlus {C : Sheet} (X : C.Ob) : (X.snd X).ker ⊓ (X.fst X).ker = ⊥ := by
  apply bot_unique
  rintro z ⟨⟨hz,hz2⟩,_,hz1⟩
  change C.fst X X z = 0 at hz1
  change C.snd X X z = 0 at hz2
  change z = 0
  simpa [hz1,hz2,C.pr_self (C.plus X X) hz] using (C.pair_fst_snd X X z).symm
theorem doubleSemi (hs : W.Semi A t) : W.Semi (HasPlus.plus A A) t := by
  refine ⟨?_,?_,?_⟩
  · rw [W.bundle_iff]
    intro V hv e
    have h1 : V ≤ (A.snd A).ker := maximal (f:=A.snd A) hs.bundle hv (e.le.trans bot_le)
    have h2 : V ≤ (A.fst A).ker := maximal (f:=A.fst A) hs.bundle hv (e.le.trans bot_le)
    exact bot_unique ((le_inf h1 h2).trans (sepPlus A).le)
  · have hp : W.r (HasPlus.plus A A) = W.r A + W.r A := radd (W:=W) (plusSEQ A A)
    have hd : W.d (HasPlus.plus A A) = W.d A + W.d A := plusAdd W.charge A A
    rw [hp,hd,hs.eq,mul_add]
  intro X hx
  obtain ⟨hu,he⟩ := satData hx
  let U := W.sat (HasPlus.plus A A) X
  let V := U ⊓ (A.snd A).ker
  have hv : V ≤ (A.fst A).src.full := inf_le_left.trans hu.le
  have hh : V ⊓ (A.fst A).ker = ⊥ :=
    bot_unique ((inf_le_inf_right _ (inf_le_right (a:=U) (b:=(A.snd A).ker))).trans (sepPlus A).le)
  have h₁ := W.charge.map (A.snd A) hu.le
  have h₂ := W.charge.map (A.fst A) hv
  have l₁ := productCut W.η (A.snd A) hu.le
  have l₂ := productCut W.η (A.fst A) hv
  rw [hh,W.charge.zero,add_zero] at h₂
  rw [hh,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,add_zero] at l₂
  have s₁ := allCuts hs (U:=(A.snd A).map U) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.snd_rule A A) x)
  have s₂ := allCuts hs (U:=(A.fst A).map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.fst_rule A A) x)
  rw [h₂,l₂] at s₂
  rw [Coh.deg,←h₁,←show len (W.η.cut U) = len X from congrArg _ he,←l₁,mul_add]
  exact add_le_add s₁ s₂
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

open MeasureTheory
theorem upperProd [W.TensorCompat] (ha : W.Bundle A) (hb : W.Bundle B)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ s) (sb : ∀ᵐ x ∂(W.slope B).μ, x ≤ t) :
    ∀ᵐ x ∂(W.slope (A*B)).μ, x ≤ s+t := by
  rw [W.slope_mul ha hb,SLaw.μ_mul,Measure.conv]
  apply (ae_map_iff (by fun_prop) (measurableSet_Iic)).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (W.slope B).μ)).ae sa,
    (Measure.quasiMeasurePreserving_snd (μ := (W.slope A).μ)).ae sb] with z hz hw
  exact add_le_add hz hw
theorem ofUpper [W.Metric] (ha : W.Bundle A) (ea : W.d A = t*W.r A)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ t)
    (h : (W.slope A).call = (W.D A).H) : W.Semi A t := by
  have hz : (W.D A).H t = 0 := by
    rw [←h,SLaw.call]
    apply integral_eq_zero_of_ae
    filter_upwards [sa] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  obtain ⟨C,hC⟩ := Coh.Metric.bdd (W:=W) ha
  have hd : BddAbove ((W.D A).score t '' {U | (W.D A).Reg U}) := by
    refine ⟨C + |t| * W.r A, ?_⟩
    rintro _ ⟨V,(hv : W.Reg A V),rfl⟩
    change W.deg A V - t * len V ≤ _
    rw [sub_eq_add_neg,←neg_mul]
    exact add_le_add (hC hv) ((mul_le_mul_of_nonneg_right (neg_le_abs t) V.len_nonneg).trans
      (mul_le_mul_of_nonneg_left (len_mono hv.le) (abs_nonneg _)))
  refine ⟨ha,ea,?_⟩
  intro U hu
  apply sub_nonpos.mp
  rw [←hz]
  exact le_csSup hd ⟨U,hu,rfl⟩
theorem viaDouble [W.Strict] [W.TensorCompat] [W.Metric]
    (ha : W.Bundle A) (ea : W.d A = t*W.r A) (hb : W.Semi B s) (hr : W.r B = 1)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ t) (pm : 0 < (W.slope A).mass) :
    W.Semi A t := by
  let C := HasPlus.plus B B
  have hc := doubleSemi hb
  have rc : W.r C = 2 := by
    have hh : W.r C = W.r B + W.r B := radd (W:=W) (plusSEQ B B)
    rw [hh,hr];norm_num
  by_cases h : (W.slope A).call = (W.D A).H
  · exact ofUpper ha ea sa h
  have e : (W.slope (A*C)).call = (W.D (A*C)).H := by
    by_contra hh
    have he := congrArg SLaw.mass (sameBad h hh)
    rw [W.slope_mul ha hc.bundle,massTimes] at he
    have hl : 2 ≤ (W.slope C).mass := rc ▸ (lowerMass hc)
    nlinarith only [he,pm,hl]
  refine descend ha ea hc (by change 0 < W.r C;rw [rc];norm_num) ?_
  apply ofUpper (ha.mul hc.bundle) _ (upperProd ha hc.bundle sa (bounded hc)) e
  rw [W.d_mul ha,prodRank,ea,hc.eq];ring
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem flatZero (ha : W.Bundle A) (ea : W.d A = t * W.r A)
    (hz : W.r A = 0) : W.Semi A t := by
  have h0 : A.full = ⊥ := by
    by_contra h
    have he := W.tor_pos (A:=A) hz h
    rw [ea,hz,mul_zero] at he
    exact (lt_irrefl _) he
  refine ⟨ha,ea,?_⟩
  intro U hu
  obtain ⟨hv,he⟩ := satData hu
  have hs := bot_unique (hv.le.trans h0.le)
  rw [hs,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η)] at he
  rw [Coh.deg,hs,W.charge.zero,←he,Cut.len_bot,mul_zero]
theorem tensorLine [W.Strict] [W.TensorCompat] [W.Metric]
    (ha : W.Semi A t) (hb : W.Semi B s) (hr : W.r B = 1) :
    W.Semi (A*B) (t+s) := by
  have h := ha.bundle.mul hb.bundle
  have d : W.d (A*B) = (t+s)*W.r (A*B) := by
    rw [W.d_mul ha.bundle,prodRank,ha.eq,hb.eq];ring
  rcases (show 0 ≤ W.r A from (W.η.ob A).rk_nonneg).eq_or_lt with hz|hp
  · exact flatZero h d (by rw [prodRank,←hz,zero_mul])
  refine viaDouble h d hb hr (upperProd ha.bundle hb.bundle (bounded ha) (bounded hb)) ?_
  rw [W.slope_mul ha.bundle hb.bundle, massTimes]
  exact mul_pos (hp.trans_le (lowerMass ha)) (lt_of_lt_of_le (by rw [hr];norm_num) (lowerMass hb))
end ExactFrame
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

variable {c : Frame a}
theorem splitSemi [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hb : b.OK u) (hk : c.OK v) (hs : b.slots = ∅) (he : c.mark = ∅) :
    W.Semi (M.obj (b ⊔ c) (u+v)) (frameEnergy (b ⊔ c) (u+v)) := by
  have h := tensorLine (hm.neutral hb hs).semi (ha.semi hk he) (ha.rank hk he)
  rw [Mix.Laws.obj_add hc hb hk,(block hc hb hk hs he).2]
  simpa only [zero_add] using h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

def Lower (W : Coh) (A : W.C.Ob) (t : ℝ) : Prop :=
  ∀ U : W.C.Cut, U ≤ A.full →
    W.charge U - t * len (W.η.cut U) ≤ W.d A - t * W.r A

theorem semiLower (h : W.Semi A t) : Lower W A t := by
  intro U hu
  rw [h.eq,sub_self]
  exact sub_nonpos.mpr (allCuts h hu)

theorem lowerDegree (h : Lower W A t) : t * W.r A ≤ W.d A := by
  have e := h ⊥ bot_le
  rw [W.charge.zero, show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,
    mul_zero,sub_zero] at e
  exact sub_nonneg.mp e

theorem semiLowerIff (ha : W.Bundle A) : W.Semi A t ↔ Lower W A t ∧ W.d A = t * W.r A := by
  refine ⟨fun h => ⟨semiLower h,h.eq⟩,?_⟩
  rintro ⟨h,he⟩
  refine ⟨ha,he,?_⟩
  intro U hu
  obtain ⟨hv,eq⟩ := satData hu
  have p := h _ hv.le
  rw [eq,he,sub_self] at p
  exact sub_nonpos.mp p

theorem epiLower {g : W.C.Arr} (hg : g.Epi) (h : Lower W g.src t) :
    Lower W g.tgt t := by
  intro U hu
  let V := g.comap U
  have hv : V ≤ g.src.full := fun _ hx => hx.1
  have hk : g.ker ≤ V := by
    intro x hx
    exact ⟨hx.1,show g.run x ∈ U from (show (⊥ : W.C.Cut) ≤ U from bot_le) hx.2⟩
  have he : g.map V = U := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩;exact (show x ∈ g.comap U from hx).2
    · intro y hy
      have h1 : y ∈ g.im := hg.symm ▸ (show y ∈ g.tgt.full from hu hy)
      obtain ⟨x,hx,rfl⟩ := h1
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  have l1 := productCut W.η g hv
  have v1 := W.charge.map g hv
  rw [he,inf_eq_right.mpr hk] at l1 v1
  have l2 := productCut W.η g (le_refl _)
  have v2 := W.charge.map g (le_refl _)
  have hkg : g.ker ≤ g.src.full := fun _ hx => hx.1
  have full (Y : W.C.Ob) : W.η.cut Y.full = (W.η.ob Y).full :=
    Map.PP.full (F:=W.η) _ (Map.Total.all _)
  rw [←Arr.im,hg,inf_eq_right.mpr hkg,full,full] at l2
  rw [←Arr.im,hg,inf_eq_right.mpr hkg] at v2
  have p := h _ hv
  change W.r g.tgt + len (W.η.cut g.ker) = W.r g.src at l2
  change W.d g.tgt + W.charge g.ker = W.d g.src at v2
  rw [←l1,←v1,←l2,←v2] at p
  linarith
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Conjectures.Bsd.SeedC03.Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem doubleLower (h : Lower W A t) : Lower W (HasPlus.plus A A) t := by
  intro U hu
  have hp : W.r (HasPlus.plus A A) = W.r A + W.r A := radd (W:=W) (plusSEQ A A)
  have hd : W.d (HasPlus.plus A A) = W.d A + W.d A := plusAdd W.charge A A
  let V := U ⊓ (A.snd A).ker
  have hv : V ≤ (A.fst A).src.full := inf_le_left.trans hu
  have hh : V ⊓ (A.fst A).ker = ⊥ :=
    bot_unique ((inf_le_inf_right _ (inf_le_right (a:=U) (b:=(A.snd A).ker))).trans (sepPlus A).le)
  have h₁ := W.charge.map (A.snd A) hu
  have h₂ := W.charge.map (A.fst A) hv
  have l₁ := productCut W.η (A.snd A) hu
  have l₂ := productCut W.η (A.fst A) hv
  rw [hh,W.charge.zero,add_zero] at h₂
  rw [hh,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,add_zero] at l₂
  have s₁ := h ((A.snd A).map U) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.snd_rule A A) x)
  have s₂ := h ((A.fst A).map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.fst_rule A A) x)
  rw [h₂,l₂] at s₂

  rw [←h₁,←l₁,hp,hd,mul_add,mul_add]
  linarith
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

variable {d : HMat ℕ} {t : ℝ}
theorem widthNeg (hd : d.Width S) : (-d).Width S := by
  constructor
  · constructor
    · intro i j ne
      exact hd.allowed.mat.color (i:=i) (j:=j) (fun he => ne (by simp [he]))
    · intro i j
      rw [HMat.mat_neg,QMat.neg_apply]
      exact neg_mem (hd.allowed.mat.mem i j)
  · constructor
    · intro i j ne
      exact hd.on.1 (i:=i) (j:=j) (fun he => ne (by simp [he]))
    · intro i j ne
      exact hd.on.2 (i:=i) (j:=j) (fun he => ne (by simp [he]))
theorem lowerStep [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hu : b.OK (u-d)) (hd : d.On b.axes) (hs : d.Step)
    (h : Lower W (M.obj b u) t) : Lower W (M.obj b (u+d)) t := by
  obtain ⟨s,z,hp⟩ := penExact M hu hd hs
  have em : ((M.pen b).row (u-d) d s z).src = Sheet.HasPlus.plus (M.obj b u) (M.obj b u) := by
    rw [←hp.mid]
    change Sheet.HasPlus.plus ((M.pen b).map (u-d) (u-d+d) s).tgt
      ((M.pen b).map (u-d) (u-d+d) z).tgt = _
    rw [Pen.tgt_map,Pen.tgt_map,sub_add_cancel]
  have et : ((M.pen b).row (u-d) d s z).tgt = M.obj b (u+d) := by
    have h0 : ((M.pen b).row (u-d) d s z).tgt = M.obj b (u-d+d+d) := ((M.pen b).map_on (u-d+d) (u-d+d+d) z).tgt
    rw [sub_add_cancel] at h0
    exact h0
  rw [←et]
  apply epiLower hp.epi
  rw [em]
  exact doubleLower h
theorem lowerWalk [T.Laws] [W.Strict] (ps : PenStepsE) (M : Mix T W a) [M.Laws]
    (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) (hq : 0 < q)
    (pad : b.OK (u - q • HMat.diagId b.axes))
    (base : Lower W (M.obj b u) t) : Lower W (M.obj b v) t := by
  apply ps.walk hu.width hv h hq (P:=fun x => Lower W (M.obj b x) t) base
  intro x d hx hd hs hdb hle _ ih
  apply lowerStep M _ hd hs ih
  apply upperOK pad _ (sub_le_sub hle hdb)
  rw [sub_eq_add_neg]
  exact widthSum hx (widthNeg ⟨(stepData T hs).1,hd⟩)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {d : HMat ℕ} {t : ℝ}
def Approximable (b : Frame a) (v : HMat ℕ) : Prop :=
  ∀ t : ℝ, t < frameEnergy b v → ∃ L R : Frame a, ∃ Q Z : HMat ℕ, ∃ q : ℚ,
    L ⊔ R = b ∧ L.Apart R ∧ L.OK Q ∧ R.OK Z ∧ L.slots = ∅ ∧ R.mark = ∅ ∧
    b.OK (Q+Z) ∧ Q+Z ≤ v ∧ 0 < q ∧ b.OK (Q+Z-q • HMat.diagId b.axes) ∧
    t ≤ frameEnergy b (Q+Z)
def MixedMid (b : Frame a) : Prop :=
  ∀ u d : HMat ℕ, b.OK u → d.On b.axes → d.Step →
    2 * ((u+d).restr b.mark).det * frameEnergy b (u+d) =
      (u.restr b.mark).det * frameEnergy b u +
        ((u+d+d).restr b.mark).det * frameEnergy b (u+d+d)
theorem lowerMono {A : W.C.Ob} {s : ℝ} (h : Lower W A s) (ht : t ≤ s) :
    Lower W A t := by
  intro U hu
  have hn : len (W.η.cut U) ≤ W.r A := by
    have hl := mapCutMono W.η hu
    rw [show W.η.cut A.full = (W.η.ob A).full from Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)] at hl
    exact Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_mono hl
  linarith only [h U hu,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hn)]
theorem lowerLimit {A : W.C.Ob} (h : ∀ s, s < t → Lower W A s) :
    Lower W A t := by
  intro U hu
  have e : ∀ᶠ s in nhdsWithin t (Set.Iio t), W.charge U - s * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (W.η.cut U)
      ≤ W.d A - s * W.r A :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun _ hs => h _ hs U hu)
  exact le_of_tendsto_of_tendsto (b:=nhdsWithin t (Set.Iio t))
    (f:=fun s : ℝ => W.charge U - s * len (W.η.cut U)) (g:=fun s : ℝ => W.d A - s * W.r A)
    (Continuous.tendsto (by fun_prop) t |>.mono_left nhdsWithin_le_nhds)
    (Continuous.tendsto (by fun_prop) t |>.mono_left nhdsWithin_le_nhds) e
theorem lowerGeneral (ps : PenStepsE) [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : MarkerEnergyD M) (ha : AuxEnergyD M) (hu : b.OK u) (hu' : Approximable b u) :
    Lower W (M.obj b u) (frameEnergy b u) := by
  apply lowerLimit
  intro s hs
  obtain ⟨L,R,Q,Z,k,eq,hc,hb,hz,hl,hr,hok,hq,hk,hpad,he⟩ := hu' s hs
  have h := splitSemi hm ha hc hb hz hl hr
  rw [eq] at h
  exact lowerWalk ps M hok hu.width hq hk hpad (lowerMono (semiLower h) he)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem fromMatrices (ps : PenStepsE) [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (approx : ∀ v, b.OK v → Approximable b v) (mid : MixedMid b) (hv : b.OK v) :
    W.Semi (M.obj b v) (frameEnergy b v) := by
  have low := fun z hz => lowerGeneral ps hm ha (u:=z) hz (approx z hz)
  refine (semiLowerIff (Mix.Laws.bundle hv)).mpr ⟨low v hv,?_⟩
  obtain ⟨L,R,Q,Z,k,eq,hc,hb,hz,hl,hr,hok,hq,hk,hpad,_⟩ :=
    approx v hv _ (sub_lt_self _ zero_lt_one)
  have h0 := splitSemi hm ha hc hb hz hl hr
  rw [eq] at h0
  apply ps.walk hok.width hv.width hq hk
    (P:=fun z => W.d (M.obj b z) = frameEnergy b z * W.r (M.obj b z)) h0.eq
  intro z d hw hd hs hdq hx hy ih
  have hz0 : b.OK z := upperOK hok hw hx
  have hdw : d.Width b.axes := ⟨(stepData T hs).1,hd⟩
  have h₁ : b.OK (z-d) := upperOK hpad
    (by rw [sub_eq_add_neg];exact widthSum hw (widthNeg hdw)) (sub_le_sub hx hdq)
  have h₂ : b.OK (z+d) := upperOK hz0 (widthSum hw hdw) (le_add_of_nonneg_right (stepData T hs).2)
  have r₁ := lowerDegree (low _ h₁)
  have r₂ := lowerDegree (low _ h₂)
  have m := (midpoint M h₁ hd hs).2
  have n := mid (z-d) d h₁ hd hs
  rw [sub_add_cancel] at m n
  rw [←generalRank ps hm ha hz0,←generalRank ps hm ha h₁,←generalRank ps hm ha h₂] at n
  linarith only [n,m,ih,r₁,r₂]
theorem energyOfTwo (ps : PenStepsE)
    (approx : ∀ {a : ℕ} (b : Frame a) (v : HMat ℕ), b.OK v → Approximable b v)
    (mid : ∀ {a : ℕ} (b : Frame a), MixedMid b) : Mix.EnergyService := by
  constructor
  intro T W a _ _ _ _ M _ hm0 ha0
  have hm := MarkerEnergyD.of hm0
  have ha := AuxEnergyD.of ha0
  exact EnergyD.to ⟨fun {_ _} h => generalRank ps hm ha h,fun {b _} h => fromMatrices ps hm ha (approx b) (mid b) h⟩
end ExactFrame
end

end Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort

end

/- SPDX-License-Identifier: Apache-2.0
   Port of the merged `Conjectures.Bsd.ClosureMixEnergyService` (openai/math
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2) onto `MegaC14C15`. -/

/-!
# Energy port, part 3: determinants, Schur lines, `mixedMid`, approximation, `energyService`
-/

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι] [Finite κ]
omit [Finite ι] [Finite κ] in
theorem actMul (X : QMat ι κ) (Y : QMat κ ι) :
    (X*Y : QMat ι ι).colMap = X.colMap.comp Y.colMap :=
  LinearMap.ext fun _ => QMat.mul_assoc _ _ _
theorem actId : (1 : QMat ι ι).colMap = LinearMap.id :=
  LinearMap.ext fun _ => QMat.one_mul _
theorem gdetMul (A B : QMat ι ι) : (A*B).gdet = A.gdet * B.gdet := by
  unfold QMat.gdet
  rw [actMul,LinearMap.det_comp,abs_mul,Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (Real.sqrt_nonneg _)]
theorem rotate (X : QMat ι κ) (Y : QMat κ ι) :
    (1 + X*Y : QMat ι ι).gdet = (1 + Y*X : QMat κ κ).gdet := by
  let b := Module.finBasis ℝ (QMat ι Unit)
  let c := Module.finBasis ℝ (QMat κ Unit)
  have e₁ : (1 + X*Y : QMat ι ι).colMap = LinearMap.id + X.colMap.comp Y.colMap := by
    rw [←actMul,←actId];exact map_add QMat.mulLinear _ _
  have e₂ : (1 + Y*X : QMat κ κ).colMap = LinearMap.id + Y.colMap.comp X.colMap := by
    rw [←actMul,←actId];exact map_add QMat.mulLinear _ _
  unfold QMat.gdet
  rw [e₁,e₂,←LinearMap.det_toMatrix b,←LinearMap.det_toMatrix c,map_add,map_add,
    LinearMap.toMatrix_id,LinearMap.toMatrix_id,LinearMap.toMatrix_comp _ c,
    LinearMap.toMatrix_comp c b c,Matrix.det_one_add_mul_comm]
theorem singletonDim : Module.finrank ℝ (QMat Unit Unit) = 4 := by
  let F : QMat Unit Unit →ₗ[ℝ] ℍ :=
    ⟨⟨fun A => A () (),fun _ _ => rfl⟩,fun _ _=> rfl⟩
  have h : Function.Bijective F := by
    constructor
    · intro A B e
      exact QMat.ext fun | (),() => e
    · intro x
      refine ⟨QMat.single () () x,?_⟩
      change QMat.single () () x () () = _
      simp [QMat.single_apply]
  exact (LinearEquiv.ofBijective F h).finrank_eq.trans Quaternion.finrank_eq_four
theorem gdetUnit (t : ℝ) : (t • (1 : QMat Unit Unit)).gdet = |t| := by
  have h : (t • (1 : QMat Unit Unit)).colMap = t • LinearMap.id := by
    rw [←actId];exact map_smul QMat.mulLinear _ _
  unfold QMat.gdet
  rw [h,LinearMap.det_smul,singletonDim,LinearMap.det_id,mul_one,show t^4=(t^2)^2 by ring]
  simp [Real.sqrt_sq_eq_abs]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem detRankOne (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (z : ℝ) :
    (A + z • (u.adj * u)).gdet = A.gdet * |1+z*t| := by
  have h : A + z • (u.adj * u) = A * (1 + (z • (X * u.adj)) * u) := by
    rw [QMat.mul_add, QMat.mul_one, ← QMat.mul_assoc A, QMat.mul_smul, ← QMat.mul_assoc,
        e, QMat.one_mul, QMat.smul_mul]
  rw [h,gdetMul,rotate,QMat.mul_smul,← QMat.mul_assoc,s,smul_smul,
    show (1 : QMat Unit Unit) + (z*t) • (1:QMat Unit Unit) = (1+z*t) • (1:QMat Unit Unit) by
      rw [add_smul,one_smul],gdetUnit]
theorem coefficient_nonneg (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (hp : ∀ z : ℝ, 0 ≤ z → 0 < (A + z • (u.adj * u)).gdet) : 0 ≤ t := by
  by_contra! ht
  have h := hp (-t⁻¹) (neg_nonneg.mpr (inv_nonpos.mpr ht.le))
  rw [detRankOne e s, neg_mul,inv_mul_cancel₀ ht.ne,add_neg_cancel,abs_zero,mul_zero] at h
  exact lt_irrefl _ h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι : Type} [Finite ι] {A : QMat ι ι}

theorem unitOfRegular (h : ∀ x : QMat ι Unit, A*x=0 → x=0) : IsUnit A := by
  classical
  let f : QMat ι ι →ₗ[ℝ] QMat ι ι := QMat.mulLinear A
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro B e
    change A * B = 0 at e
    apply QMat.ext
    intro i j
    let _ := Fintype.ofFinite ι
    have hx := h (B * QMat.single j () 1) (by rw [←QMat.mul_assoc,e,QMat.zero_mul])
    have w := congrArg (fun v : QMat ι Unit => v i ()) hx
    simpa [QMat.mul_apply_fintype, QMat.single_apply] using w
  obtain ⟨X,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) 1
  change A * X = 1 at hx
  have h' : X*A = 1 := by
    apply inj
    change A*(X*A)=A*1
    rw [←QMat.mul_assoc,hx,QMat.one_mul,QMat.mul_one]
  exact ⟨⟨A,X,hx,h'⟩,rfl⟩

theorem unitDetPos (hu : IsUnit A) : 0 < A.gdet := by
  have e : (1 : QMat ι ι).gdet = 1 := by simp [QMat.gdet,actId]
  rw [←Ring.mul_inverse_cancel A hu,gdetMul] at e
  exact lt_of_le_of_ne (QMat.gdet_nonneg _) (fun h => by rw [←h,zero_mul] at e;exact zero_ne_one e)

theorem scalarHerm (a : QMat Unit Unit) (ha : a.adj = a) : a = a.tr • (1:QMat Unit Unit) := by
  have e := QMat.self_add_adj_unit a
  rw [ha, ←two_smul ℝ, mul_smul] at e
  exact (smul_right_injective (QMat Unit Unit) (two_ne_zero : (2:ℝ) ≠ 0)) e
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι : Type}

theorem extendInj {s : Finset ℕ} {x : QMat s Unit} (hn : x ≠ 0) :
    (QMat.select (Subtype.val : s → ℕ)).adj * x ≠ 0 := by
  intro e
  apply hn
  apply QMat.ext
  intro i j
  have w := congrArg (fun v : QMat ℕ Unit => v i.val j) e
  simpa [QMat.mul_apply_fintype,QMat.select_apply,←Subtype.ext_iff,apply_ite (star : ℍ → ℍ),ite_mul] using w

theorem markedPD {v : HMat ℕ} {S s : Finset ℕ} (hv : v.PosDefOn S) (hs : s ⊆ S) :
    (v.restr s).PosDef := by
  have hp : (QMat.select (Subtype.val : s → ℕ)).Cols s := by
    intro i j h
    by_cases e : i.val = j
    · exact e ▸ i.property
    exact (h (by simp [QMat.select_apply,e])).elim
  intro x hn
  have h := hv ((hp.adj.mul x).mono hs) (extendInj hn)
  simp only [HMat.quad,HMat.restr,HMat.mat_select,QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc] at h ⊢
  exact h

theorem pdUnit [Finite ι] {A : HMat ι} (hp : A.PosDef) : IsUnit A.mat := by
  apply unitOfRegular
  intro x e
  by_contra hn
  have ht := hp hn
  simp only [HMat.quad,QMat.mul_assoc,e,QMat.mul_zero,QMat.tr_zero,lt_self_iff_false] at ht

theorem sqRowNonneg (u : QMat Unit ι) : 0 ≤ u.sq := by
  apply HMat.nonneg_iff.mpr
  intro x
  have eq : u.sq.quad x = ((u*x).adj * (u*x)).tr := by
    simp [HMat.quad,QMat.sq,QMat.mul_assoc]
  rw [eq]
  generalize u*x = y
  simp [QMat.tr_fintype,QMat.mul_apply_fintype]
  nlinarith [sq_nonneg (y () ()).re,sq_nonneg (y () ()).imI,sq_nonneg (y () ()).imJ,sq_nonneg (y () ()).imK]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem scaledSolve (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (B : QMat ι κ) (w : QMat Unit κ) (z : ℝ) (Y : QMat ι ι)
    (hy : Y * (A + z • (u.adj * u)) = 1) :
    (1+z*t) • (Y * (B + z • (u.adj * w))) =
      (1+z*t) • (X * B) + z • ((X * u.adj) * (w - u * (X * B))) := by
  let L := A + z • (u.adj * u)
  have h₁ : L * (X * B) = B + z • (u.adj * (u * (X * B))) := by
    dsimp [L]
    rw [QMat.add_mul,
      ← QMat.mul_assoc A,e,QMat.one_mul,QMat.smul_mul,QMat.mul_assoc u.adj]
  have h₂ : L * (X * u.adj) = (1+z*t) • u.adj := by
    dsimp [L]
    rw [QMat.add_mul,← QMat.mul_assoc A,e,QMat.one_mul,QMat.smul_mul,QMat.mul_assoc u.adj,
       ← QMat.mul_assoc u,s,QMat.mul_smul,QMat.mul_one,add_smul,one_smul,smul_smul]
  let R := (1+z*t) • (X * B) + z • ((X * u.adj) * (w - u * (X * B)))
  have h₃ : L * R = (1+z*t) • (B + z • (u.adj * w)) := by
    unfold R
    rw [QMat.mul_add,QMat.mul_smul,QMat.mul_smul,h₁,← QMat.mul_assoc L,h₂,
        QMat.smul_mul,QMat.mul_sub]
    module
  rw [← QMat.mul_smul,← h₃,← QMat.mul_assoc,show Y * L = 1 from hy,QMat.one_mul]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem scaledSchur (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (hx : X.adj = X) (B : QMat ι κ) (C : QMat κ κ) (w : QMat Unit κ) (z : ℝ)
    (Y : QMat ι ι) (hy : Y * (A + z • (u.adj * u)) = 1) :
    (1+z*t) • ((C + z • (w.adj*w)) -
      (B+z • (u.adj*w)).adj * (Y * (B+z • (u.adj*w)))) =
      (1+z*t) • (C - B.adj * (X*B)) +
      z • ((w-u*(X*B)).adj * (w-u*(X*B))) := by
  let R := w-u*(X*B)
  have h₁ : (w.adj*u) * (X*u.adj*R) = t • (w.adj*R) := by
    rw [QMat.mul_assoc w.adj, ← QMat.mul_assoc u, ← QMat.mul_assoc u,s,QMat.smul_mul,
      QMat.one_mul,QMat.mul_smul]
  have h₂ : (u*(X*B)).adj = B.adj * (X*u.adj) := by
    rw [QMat.adj_mul,QMat.adj_mul,hx,QMat.mul_assoc]
  rw [smul_sub,←QMat.mul_smul (B+z • (u.adj*w)).adj,scaledSolve e s B w z Y hy,QMat.adj_add,QMat.adj_smul,
      QMat.adj_mul,QMat.adj_adj,QMat.add_mul,QMat.smul_mul,QMat.mul_add,QMat.mul_add]
  simp only [QMat.mul_smul]
  rw [h₁,QMat.adj_sub,h₂,QMat.sub_mul]
  dsimp only [R]
  simp only [QMat.mul_sub,QMat.mul_assoc]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

omit [Finite ι] in
theorem pdStep {M : HMat ι} (h : M.PosDef) (v : QMat Unit ι) {z : ℝ} (hz : 0 ≤ z) :
    (M + z • v.sq).PosDef := by
  intro x hx
  rw [HMat.add_quad,HMat.smul_quad]
  exact add_pos_of_pos_of_nonneg (h hx) (mul_nonneg hz (HMat.quad_nonneg (sqRowNonneg v) _))

theorem schurLine {M : HMat ι} (h : M.PosDef) (B : QMat ι κ) (C : HMat κ)
    (v : QMat Unit ι) (w : QMat Unit κ) {z : ℝ} (hz : 0 ≤ z) :
    (M + z • v.sq).det • (hmatSchur (M + z • v.sq) (B + z • (v.adj*w)) (C + z • w.sq)).mat =
     M.det • ((hmatSchur M B C).mat + z • (w - v*((hmatInv M).mat*B)).sq.mat) +
       (M.det * (z * (v * (hmatInv M).mat * v.adj).tr)) • (hmatSchur M B C).mat := by
  let X := (hmatInv M).mat
  let Y := (hmatInv (M+z • v.sq)).mat
  let a := (v*X*v.adj).tr
  have hx : X.adj = X := EnergyPort.hmat_mat_adj _
  have s : v*X*v.adj = a • (1:QMat Unit Unit) :=
    scalarHerm _ (by rw [QMat.adj_mul,QMat.adj_mul,hx,QMat.adj_adj,←QMat.mul_assoc])
  have e : M.mat * X = 1 := Ring.mul_inverse_cancel _ (pdUnit h)
  have hy : Y * (M.mat + z • (v.adj*v)) = 1 :=
    Ring.inverse_mul_cancel _ (pdUnit (pdStep h v hz))
  have hn : 0 ≤ a := coefficient_nonneg e s (fun k hk => unitDetPos (pdUnit (pdStep h v hk)))
  have eq : (M+z • v.sq).det = M.det * (1+z*a) := by
    unfold HMat.det
    rw [HMat.mat_add,HMat.mat_smul,HMat.mat_sq,detRankOne e s,abs_of_nonneg (by positivity)]
  rw [eq,mul_smul]
  simp only [hmatSchur,HMat.mat_sub,HMat.mat_add,HMat.mat_smul,HMat.mat_sq,HMat.mat_pull]
  rw [QMat.mul_assoc (B+z • (v.adj*w)).adj,scaledSchur e s hx B C.mat w z Y hy]
  simp only [QMat.mul_assoc B.adj,a,X]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame

theorem lineElim {s : Finset ℕ} {C : HMat ℕ} (hp : C.PosDefOn s) (w : QMat Unit ℕ) :
    ∃ D : QMat ℕ ℕ, ∀ z : ℝ, 0 ≤ z →
      ((C + z • w.sq).restr s).det • (hmatElimOn (C + z • w.sq) s).mat =
        (C.restr s).det • (hmatElimOn C s).mat + z • D := by
  let P := QMat.select (Subtype.val : s → ℕ)
  let v := w*P.adj
  let M := C.restr s
  let B := P*C.mat
  let X := (hmatInv M).mat
  have h : M.PosDef := markedPD hp (Finset.Subset.refl _)
  let R := (w-v*(X*B)).sq.mat
  let E := (hmatSchur M B C).mat
  refine ⟨M.det • R + (M.det * (v * X * v.adj).tr) • E,?_⟩
  intro z hz
  have eq : (C + z • w.sq).restr s = M + z • v.sq := by
    apply HMat.ext
    simp only [HMat.restr,HMat.mat_select,HMat.mat_add,HMat.mat_smul,HMat.mat_sq,
      QMat.mul_add,QMat.add_mul,QMat.smul_mul,QMat.mul_smul,QMat.adj_mul,QMat.adj_adj,
      QMat.mul_assoc,M,v,P]
  have eb : P * (C + z • w.sq).mat = B + z • (v.adj*w) := by
    simp only [HMat.mat_add,HMat.mat_smul,HMat.mat_sq,QMat.mul_add,QMat.mul_smul,
      QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc,B,v]
  unfold hmatElimOn
  rw [eq,eb,schurLine h B C v w hz]
  dsimp only [R,X,E,M,B,P]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ}
theorem weightedLine (b : Frame a) {C : HMat ℕ} (hp : C.PosDefOn b.mark) (w : QMat Unit ℕ) :
    ∃ k : ℝ, ∀ z : ℝ, 0 ≤ z →
      ((C + z • w.sq).restr b.mark).det * frameEnergy b (C + z • w.sq) =
        (C.restr b.mark).det * frameEnergy b C + z * k := by
  obtain ⟨D,h⟩ := lineElim hp w
  refine ⟨(D*(frameGram b).mat).tr,?_⟩
  intro z hz
  have e := congrArg (fun V : QMat ℕ ℕ => (V*(frameGram b).mat).tr) (h z hz)
  simpa only [QMat.add_mul,QMat.smul_mul,QMat.tr_add,QMat.tr_smul,frameEnergy,hmatInner] using e

theorem mixedMid (b : Frame a) : MixedMid b := by
  intro u d hu _ hd
  obtain ⟨c,w,q,_,hq,rfl⟩ := hd
  obtain ⟨k,h⟩ := weightedLine b hu.pd w
  have h₁ := h (q:ℝ) (by positivity)
  have h₂ := h ((q:ℝ)+q) (by positivity)
  rw [add_smul,←add_assoc] at h₂
  simp only [PenRoute.qcast]
  linarith only [h₁,h₂]

theorem serviceOfApprox (ps : PenStepsE)
    (approx : ∀ {a : ℕ} (b : Frame a) (v : HMat ℕ), b.OK v → Approximable b v) :
    Mix.EnergyService := energyOfTwo ps approx mixedMid
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC04
open scoped Quaternion
namespace ExactFrame

theorem retractField (S : Conjectures.Bsd.SeedEcTower.QField) :
    ∃ f : ℍ →+ ℍ, (∀ x, f x ∈ S) ∧ (∀ x ∈ S, f x = x) ∧
      (∀ x ∈ S, ∀ y, f (x*y) = x * f y) := by
  let K := S.toSubfield
  let i := LinearMap.toSpanSingleton (↥K) ℍ (1 : ℍ)
  have ieq (a : ↥K) : i a = (a:ℍ) := by
    change (a:ℍ) * 1 = _
    exact mul_one _
  have hi : Function.Injective i := fun x y e => Subtype.ext (by rwa [ieq,ieq] at e)
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  let g := i.comp p
  refine ⟨g.toAddMonoidHom,?_,?_,?_⟩
  · intro x
    change i (p x) ∈ S
    rw [ieq];exact (p x).property
  · intro x hx
    let a : ↥K := ⟨x,hx⟩
    change i (p x) = x
    have he : i a = x := ieq _
    have : p x = a := by rw [←he];exact LinearMap.congr_fun hp a
    rw [this,he]
  · intro x hx y
    exact map_smul g (⟨x,hx⟩ : ↥K) y
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame

theorem inverseGraded {ι : Type} [Finite ι] {c : ι → Color} {A X : QMat ι ι}
    (ha : A.Graded Color.coeff c c) (h₁ : A*X=1) (h₂ : X*A=1) :
    X.Graded Color.coeff c c := by
  classical
  let _ := Fintype.ofFinite ι
  choose f mem fix prod using fun i : Color => retractField (Color.coeff i)
  let g (i j : ι) : ℍ →+ ℍ := if c i = c j then f (c i) else 0
  let Y : QMat ι ι := QMat.ofMatrix (Matrix.of fun i j => g i j (X i j))
  have e : A * Y = 1 := by
    apply QMat.ext
    intro i j
    have he : (A*Y) i j = g i j ((A*X) i j) := by
      rw [QMat.mul_apply_fintype,QMat.mul_apply_fintype,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change A i k * g k j (X k j) = g i j (A i k * X k j)
      by_cases h : A i k = 0
      · simp [h]
      simp only [g,←ha.color h]
      split
      · exact (prod _ _ (ha.mem i k) _).symm
      · simp
    rw [he,h₁,QMat.one_apply]
    split
    · rename_i heq
      subst j
      simpa only [g,ite_eq_left rfl] using fix (c i) _ (one_mem _)
    · exact map_zero _
  have eq : Y=X := by
    calc
      Y = (X*A)*Y := by rw [h₂,QMat.one_mul]
      _ = X := by rw [QMat.mul_assoc,e,QMat.mul_one]
  rw [←eq]
  constructor
  · intro i j hn
    by_contra hne
    exact hn (by simp [Y,QMat.ofMatrix_apply,g,hne])
  · intro i j
    change g i j (X i j) ∈ _
    unfold g
    split
    · exact mem _ _
    · exact zero_mem _
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {ι κ γ : Type} {c : ι → Color} {d : κ → Color} {e : γ → Color}
    {A : QMat ι κ} {B : QMat κ γ}
theorem gradeAdj (h : A.Graded Color.coeff c d) : A.adj.Graded Color.coeff d c := by
  constructor
  · intro i j hij
    exact (h.color (i:=j) (j:=i) (fun eq => hij (by simp [eq]))).symm
  · intro i j
    rw [QMat.adj_apply]
    by_cases h' : A j i = 0
    · rw [h',star_zero];exact zero_mem _
    rw [← h.color h']
    exact star_mem (h.mem _ _)
theorem gradeProd (ha : A.Graded Color.coeff c d) (hb : B.Graded Color.coeff d e) :
    (A*B : QMat ι γ).Graded Color.coeff c e := by
  obtain ⟨s,h⟩ := B.exists_rows
  constructor
  · intro i j he
    by_contra hn
    apply he
    rw [QMat.mul_apply_of_rows A h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ht : A i k = 0
    · rw [ht,zero_mul]
    rw [hb.eq_zero (fun h' => hn ((ha.color ht).trans h')),mul_zero]
  · intro i j
    rw [QMat.mul_apply_of_rows A h]
    refine sum_mem fun k _ => ?_
    by_cases ht : A i k = 0
    · rw [ht,zero_mul];exact zero_mem _
    exact mul_mem (ha.mem _ _) (by rw [ha.color ht];exact hb.mem _ _)
theorem gradeSel (S : Finset ℕ) :
    (QMat.select (Subtype.val : S → ℕ)).Graded Color.coeff (fun i => color i.val) color := by
  constructor
  · intro i j he
    have h : i.val = j := by by_contra hn;exact he (by simp [QMat.select_apply,hn])
    rw [h]
  · intro i j
    rw [QMat.select_apply]
    split
    · exact one_mem _
    · exact zero_mem _
theorem lossAllowed {V : HMat ℕ} {S : Finset ℕ} (h : V.Allowed) (hp : V.PosDefOn S) :
    ((hmatInv (V.restr S)).pull (QMat.select (Subtype.val : S → ℕ)*V.mat)).Allowed := by
  have d := gradeProd (gradeSel S) h.mat
  have g := gradeProd d (gradeAdj (gradeSel S))
  have p := pdUnit (markedPD hp (Finset.Subset.refl _))
  have gi := inverseGraded g (Ring.mul_inverse_cancel _ p) (Ring.inverse_mul_cancel _ p)
  exact gradeProd (gradeProd (gradeAdj d) gi) d
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

noncomputable abbrev proj (S : Finset ℕ) := QMat.select (Subtype.val : S → ℕ)
noncomputable abbrev lossPart (V : HMat ℕ) (S : Finset ℕ) :=
  (hmatInv (V.restr S)).pull (proj S * V.mat)

theorem invPSD {ι : Type} [Finite ι] {A : HMat ι} (hp : A.PosDef) : 0 ≤ hmatInv A := by
  apply HMat.nonneg_iff.mpr
  intro x
  have h := HMat.quad_nonneg hp.nonneg ((hmatInv A).mat*x)
  have e : A.mat * (hmatInv A).mat = 1 := Ring.mul_inverse_cancel _ (pdUnit hp)
  rw [HMat.quad,QMat.adj_mul,EnergyPort.hmat_mat_adj,QMat.mul_assoc _ A.mat,←QMat.mul_assoc A.mat,
    e,QMat.one_mul] at h
  exact h
theorem lossPSD (hp : V.PosDefOn S) : 0 ≤ lossPart V S := by
  apply HMat.nonneg_iff.mpr
  intro x
  have h := HMat.quad_nonneg (invPSD (markedPD hp (Finset.Subset.refl _))) ((proj S*V.mat)*x)
  simpa only [HMat.quad,lossPart,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc] using h

theorem projectLoss (hp : V.PosDefOn S) :
    proj S * (lossPart V S).mat = proj S * V.mat := by
  have e : (proj S * V.mat * (proj S).adj) * (hmatInv (V.restr S)).mat = 1 :=
    Ring.mul_inverse_cancel _ (pdUnit (markedPD hp (Finset.Subset.refl _)))
  rw [lossPart,HMat.mat_pull,QMat.adj_mul,EnergyPort.hmat_mat_adj,←QMat.mul_assoc,
      ←QMat.mul_assoc (proj S),←QMat.mul_assoc (proj S) V.mat,e,QMat.one_mul]

theorem projRow {ι : Type} (A : QMat ℕ ι) (i : S) (j : ι) :
    (proj S*A) i j = A i.val j := by
  have hc : (proj S).Cols S := by
    intro k l h
    by_cases e : k.val = l
    · exact e ▸ k.property
    exact (h (by simp [proj,QMat.select_apply,e])).elim
  rw [QMat.mul_apply_of_cols hc]
  simp [proj,QMat.select_apply,ite_mul,i.property]

theorem lossRow (hp : V.PosDefOn S) {i : ℕ} (hi : i ∈ S) (j : ℕ) : lossPart V S i j = V i j := by
  have e := congrArg (fun M : QMat S ℕ => M ⟨i,hi⟩ j) (projectLoss hp)
  simpa only [projRow] using e
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem scaleWidth (h : V.Width S) (r : ℚ) : (r • V).Width S := by
  constructor
  · constructor
    · intro i j ne
      apply h.allowed.mat.color (i:=i) (j:=j)
      intro e
      exact ne (by rw [HMat.mat_rat_smul,QMat.rat_smul_apply,e,smul_zero])
    · intro i j
      rw [HMat.mat_rat_smul,QMat.rat_smul_apply,Rat.smul_def,Rat.cast_def]
      exact mul_mem (div_mem (intCast_mem _ _) (natCast_mem _ _)) (h.allowed.mat.mem _ _)
  · rw [PenRoute.qcast]
    unfold HMat.On
    rw [HMat.mat_smul]
    refine ⟨h.on.1.smul _,?_⟩
    intro i j ne
    apply h.on.2 (i:=i) (j:=j)
    intro e
    exact ne (by rw [QMat.smul_apply,e,smul_zero])

theorem lossWidth (h : b.OK V) : (lossPart V b.mark).Width b.axes := by
  refine ⟨lossAllowed h.allowed h.pd,?_⟩
  unfold HMat.On lossPart
  rw [HMat.mat_pull]
  have e := h.on.2.mul (proj b.mark)
  exact ⟨(e.adj.mul _).mul _,e.mul _⟩
theorem residualWidth (h : b.OK V) : (hmatElimOn V b.mark).Width b.aux := by
  have e : (V - lossPart V b.mark).Width b.axes := by
    rw [sub_eq_add_neg]
    exact widthSum h.width (widthNeg (lossWidth h))
  have r : (V - lossPart V b.mark).mat.Rows b.aux := by
    intro i j ne
    rcases Finset.mem_union.mp (e.on.1 ne) with hi|hi
    · exact (ne (by rw [HMat.mat_sub,QMat.sub_apply,lossRow h.pd hi,sub_self])).elim
    · exact hi
  refine ⟨e.allowed, r,?_⟩
  have k := r.adj
  rw [EnergyPort.hmat_mat_adj] at k
  exact k
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem diagLeft {ι : Type} (S : Finset ℕ) (A : QMat ℕ ι) (i : ℕ) (j : ι) :
    ((HMat.diagId S).mat * A) i j = if i ∈ S then A i j else 0 := by
  rw [QMat.mul_apply_of_cols (PenRoute.onDiag S).2]
  by_cases hi : i ∈ S <;> simp [QMat.diagId_apply,ite_mul,hi]

theorem diagRight {ι : Type} (S : Finset ℕ) (A : QMat ι ℕ) (i : ι) (j : ℕ) :
    (A * (HMat.diagId S).mat) i j = if j ∈ S then A i j else 0 := by
  rw [QMat.mul_apply_of_rows A (PenRoute.onDiag S).1]
  simp only [HMat.mat_diagId,QMat.diagId_apply]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hj]
    · intro k _ hne
      simp [hne]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk => by simp [show k ≠ j from fun e => hj (e ▸ hk)]

theorem pullClip (S : Finset ℕ) (V : HMat ℕ) :
    V.pull (HMat.diagId S).mat = clip V S := by
  apply HMat.ext_apply
  intro i j
  rw [HMat.mat_pull,EnergyPort.hmat_mat_adj,diagRight,diagLeft,clipApply]
  split_ifs <;> simp_all
theorem pullNonneg {ι κ : Type} {A : HMat ι} (h : 0 ≤ A) (X : QMat ι κ) :
    0 ≤ A.pull X := by
  apply HMat.nonneg_iff.mpr
  intro y
  simpa only [HMat.quad,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc] using HMat.quad_nonneg h (X*y)
theorem diagCover (hv : b.Valid) (h : V.On b.axes) :
    ((HMat.diagId b.mark).mat + (HMat.diagId b.aux).mat)*V.mat = V.mat := by
  rw [QMat.add_mul]
  apply QMat.ext
  intro i j
  rw [QMat.add_apply,diagLeft,diagLeft]
  by_cases hi : i ∈ b.mark
  · simp [hi,Finset.disjoint_left.mp hv.disj hi]
  by_cases he : i ∈ b.aux
  · simp [he,hi]
  have z := h.1.eq_zero (show i ∉ b.axes from by simp [Frame.axes,hi,he]) j
  simp [z]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem pullSquare (hv : b.Valid) (h : L.On b.axes) (r : ℝ) :
    L.pull ((HMat.diagId b.mark).mat + (1+r) • (HMat.diagId b.aux).mat) +
      r • clip L b.mark = (1+r) • (L + r • clip L b.aux) := by
  let P := (HMat.diagId b.mark).mat
  let Q := (HMat.diagId b.aux).mat
  have d : (P+Q)*L.mat = L.mat := diagCover hv h
  have e := congrArg QMat.adj d
  have pp : P.adj = P := EnergyPort.hmat_mat_adj _
  have qq : Q.adj = Q := EnergyPort.hmat_mat_adj _
  rw [QMat.adj_mul,QMat.adj_add,pp,qq,EnergyPort.hmat_mat_adj] at e
  have hh : ((P+Q)*L.mat)*(P+Q)=L.mat := by rw [d,e]
  rw [←pullClip,←pullClip]
  apply HMat.ext
  simp only [HMat.mat_add,HMat.mat_smul,HMat.mat_pull,QMat.adj_add,QMat.adj_smul,EnergyPort.hmat_mat_adj]
  have id : (P+(1+r) • Q)*L.mat*(P+(1+r) • Q) + r • (P*L.mat*P) =
      (1+r) • ((P+Q)*L.mat*(P+Q) + r • (Q*L.mat*Q)) := by
    simp only [QMat.add_mul,QMat.mul_add,QMat.smul_mul,QMat.mul_smul]
    module
  rw [hh] at id
  exact id

theorem lossOrder (hv : b.Valid) (h : L.On b.axes) (hl : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    (r/(1+r)) • clip L b.mark ≤ L + r • clip L b.aux := by
  have e := le_add_of_nonneg_left (a:=r • clip L b.mark)
    (pullNonneg hl ((HMat.diagId b.mark).mat + (1+r) • (HMat.diagId b.aux).mat))
  rw [pullSquare hv h] at e
  intro x
  have t := HMat.quad_le e x
  rw [HMat.smul_quad,HMat.smul_quad] at t
  change ((r/(1+r)) • clip L b.mark).quad x ≤ _
  rw [HMat.smul_quad,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < (1+r))).mpr (by linarith only [t])
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem quadPull {ι κ : Type} (A : HMat ι) (M : QMat ι κ) (x : QCol κ) :
    (A.pull M).quad x = A.quad (M*x) := by
  simp only [HMat.quad,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc]
theorem quadInvBound {ι : Type} [Finite ι] (A : HMat ι) (hp : A.PosDef)
    (x : QCol ι) (r : ℝ) :
    0 ≤ r^2 * A.quad x - 2*r*(x.adj*x).tr + (hmatInv A).quad x := by
  let X := (hmatInv A).mat
  have e : A.mat * X = 1 := Ring.mul_inverse_cancel _ (pdUnit hp)
  have e' : X * A.mat = 1 := Ring.inverse_mul_cancel _ (pdUnit hp)
  have hx : X.adj = X := EnergyPort.hmat_mat_adj _
  have he : (x.adj*X)*(A.mat*x) = x.adj*x := by
    rw [QMat.mul_assoc,←QMat.mul_assoc X,e',QMat.one_mul]
  have h := HMat.quad_nonneg hp.nonneg (r • x - X*x)
  rw [HMat.quad,QMat.mul_assoc _ A.mat,QMat.adj_sub,QMat.adj_mul,QMat.adj_smul,hx,
      QMat.mul_sub A.mat,QMat.mul_smul,←QMat.mul_assoc A.mat,e,QMat.one_mul,
      QMat.sub_mul,QMat.mul_sub,QMat.mul_sub,QMat.smul_mul,QMat.smul_mul,
      QMat.mul_smul,QMat.mul_smul,he] at h
  simp only [QMat.tr_sub,QMat.tr_smul,←QMat.mul_assoc] at h
  unfold HMat.quad
  dsimp only [X] at h
  linarith only [h]
theorem projDiag (S : Finset ℕ) :
    (proj S).adj * proj S = (HMat.diagId S).mat := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_fintype,HMat.mat_diagId,QMat.diagId_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : S) (Finset.mem_univ _)]
    · simp [proj,QMat.select_apply,hi]
    · intro k _ h
      have hn : k.val ≠ i := fun he => h (Subtype.ext he)
      simp [proj,QMat.select_apply,hn]
  · rw [ite_eq_right (fun h => hi h.1)]
    exact Finset.sum_eq_zero fun k _ => by
      have hn : k.val ≠ i := fun he => hi (he ▸ k.property)
      simp [proj,QMat.select_apply,hn]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem diagActs {x : QCol ℕ} (h : x.Rows S) : (HMat.diagId S).mat * x = x := by
  apply QMat.ext
  intro i j
  rw [diagLeft]
  split
  · rfl
  · rename_i hn; exact (h.eq_zero hn j).symm

theorem restrictQuad {x : QCol ℕ} (h : x.Rows S) :
    (V.restr S).quad (proj S*x) = V.quad x := by
  have e : (proj S).adj * (proj S * x) = x := by
    rw [←QMat.mul_assoc,projDiag,diagActs h]
  have e' : V.restr S = V.pull (proj S).adj := by
    apply HMat.ext
    rw [HMat.mat_pull,QMat.adj_adj]
    rfl
  rw [e',quadPull,e]
theorem normProj {x : QCol ℕ} (h : x.Rows S) {T : Finset ℕ} (ht : S ⊆ T) :
    ((proj S*x).adj*(proj S*x)).tr = (HMat.diagId T).quad x := by
  rw [HMat.quad,QMat.adj_mul,QMat.mul_assoc,←QMat.mul_assoc (proj S).adj,projDiag,diagActs h,
    QMat.mul_assoc,diagActs (h.mono ht)]

theorem padOK (ps : PenStepsE) (h : b.OK V) :
    ∃ q : ℚ, 0 < q ∧ b.OK (V - q • HMat.diagId b.axes) := by
  let P := proj b.mark
  let A := V.restr b.mark
  have hd : ((hmatInv A).pull P).On b.axes := by
    rw [HMat.On,HMat.mat_pull]
    exact ⟨((picker b).adj.mul _).mul _,(picker b).mul _⟩
  obtain ⟨r,hr,e⟩ := ps.bound hd
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  let q : ℚ := 1/(2*r)
  refine ⟨q,by unfold q; positivity,h.valid,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact widthSum h.width (widthNeg (diagWidth _ _))
  intro x hx hn
  have a := HMat.quad_le e x
  rw [quadPull,PenRoute.qcast,HMat.smul_quad] at a
  have z := quadInvBound A (markedPD h.pd (Finset.Subset.refl _)) (proj b.mark*x) r
  unfold A at z
  rw [restrictQuad hx,normProj hx b.mark_sub] at z
  have lower : (HMat.diagId b.axes).quad x ≤ r * V.quad x := by
    apply le_of_mul_le_mul_left _ hr'
    dsimp only [A,P] at a
    linarith only [a,z]
  rw [HMat.sub_quad,PenRoute.qcast,HMat.smul_quad]
  have eq : (q:ℝ) = 1/(2*(r:ℝ)) := by unfold q;push_cast;rfl
  rw [eq,sub_pos,div_mul_eq_mul_div,one_mul]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*r)).mpr
  linarith only [lower,mul_pos hr' (h.pd hx hn)]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem reduceOrder {X Y Q Z : HMat ℕ} (e : Z = V-X) (h : Q ≤ X+Y) :
    Q + (Z-Y) ≤ V := by
  rw [e]
  exact le_trans (add_le_add_left h _) (le_of_eq (by abel))

theorem lowerSplit (h : b.OK V) {t : ℝ} (ht : t < frameEnergy b V) :
    ∃ Q Z : HMat ℕ, Q.Width b.mark ∧ Q.PosDefOn b.mark ∧ Z.Width b.aux ∧
      Q+Z ≤ V ∧ t ≤ hmatInner Z (frameGram b) := by
  let L := lossPart V b.mark
  let G := clip L b.aux
  let E := hmatElimOn V b.mark
  let c := hmatInner G (frameGram b)
  obtain ⟨r,hr,hs⟩ := exists_rat_btwn (show (0:ℝ) < (frameEnergy b V-t)/(|c|+1) from
    div_pos (sub_pos.mpr ht) (by positivity))
  have rpos : (0:ℚ)<r := by exact_mod_cast hr
  let δ : ℚ := r/(1+r)
  have dpos : (0:ℝ)<δ := by exact_mod_cast (show (0:ℚ)<δ by unfold δ;positivity)
  let Q := δ • clip V b.mark
  let Z := E-r • G
  refine ⟨Q,Z,scaleWidth (clipWidth h.allowed _) _,?_,?_,?_,?_⟩
  · intro x hx hn
    unfold Q
    rw [PenRoute.qcast,HMat.smul_quad]
    exact mul_pos dpos (clipPd h.pd hx hn)
  · unfold Z
    rw [sub_eq_add_neg]
    exact widthSum (residualWidth h)
      (widthNeg (scaleWidth (clipWidth (lossWidth h).allowed _) _))
  · have eq : clip L b.mark = clip V b.mark := by
      apply HMat.ext_apply
      intro i j
      rw [clipApply,clipApply]
      split
      · rename_i hm; exact lossRow h.pd hm.1 _
      · rfl
    have hq : Q ≤ L + r • G := by
      unfold Q G
      rw [←eq,PenRoute.qcast,PenRoute.qcast,show (δ:ℝ)=r/(1+(r:ℝ)) from by unfold δ;push_cast;rfl]
      exact lossOrder h.valid (lossWidth h).on (lossPSD h.pd) hr
    have ee : E = V - L := rfl
    exact reduceOrder ee hq
  · have le : (r:ℝ)*c < frameEnergy b V - t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) hr.le)
        ((lt_div_iff₀ (by positivity : (0:ℝ)< |c|+1)).mp hs)
    unfold Z hmatInner
    rw [PenRoute.qcast,HMat.mat_sub,HMat.mat_smul,QMat.sub_mul,QMat.smul_mul,QMat.tr_sub,QMat.tr_smul]
    change t ≤ frameEnergy b V - (r:ℝ)*c
    linarith only [le]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem approximate (ps : PenStepsE) (b : Frame a) (V : HMat ℕ) (h : b.OK V) :
    Approximable b V := by
  intro t ht
  obtain ⟨Q,Z,hQ,hP,hZ,hv,he⟩ := lowerSplit h ht
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := h.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := h.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨by rw [x,y];exact h.valid.disj⟩
  have oq : L.OK Q := ⟨hL,by rw [x]; exact hQ,hP⟩
  have oz : R.OK Z := by
    refine ⟨hR,by rw [y];exact hZ,?_⟩
    intro z hz hn
    exact (hn (QMat.ext fun i j => hz.eq_zero (Finset.notMem_empty i) j)).elim
  have ok : b.OK (Q+Z) := by
    refine ⟨h.valid,widthSum (widthMono hQ b.mark_sub) (widthMono hZ b.aux_sub),?_⟩
    intro z hz hn
    have e : Z.mat * z = 0 := off h.valid.disj.symm hZ.on.2 hz
    have ez : Z.quad z = 0 := by rw [HMat.quad,QMat.mul_assoc,e,QMat.mul_zero,QMat.tr_zero]
    rw [HMat.add_quad,ez,add_zero]
    exact hP hz hn
  obtain ⟨q,hq,hpad⟩ := padOK ps ok
  refine ⟨L,R,Q,Z,q,eq,apart,oq,oz,rfl,rfl,ok,hv,hq,hpad,?_⟩
  have hm := (block apart oq oz rfl rfl).2
  rw [eq] at hm
  rw [hm]
  exact he
theorem fullService (ps : PenStepsE) : Mix.EnergyService :=
  serviceOfApprox ps (fun b V h => approximate ps b V h)
end ExactFrame
end

end Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort

/-! ## Closure: `PenStepsE` and `Mix.EnergyService`

`bound_diag` and `smallWalk` are ported from the merged
`Conjectures.Bsd.ClosureVmarkWallpencilBridge.Domains` (`Pencil/Core.lean`). -/

namespace Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim

open Conjectures.Bsd.SeedEcTower

namespace EnergyPort

open HMat

variable {S : Finset ℕ} {u : HMat ℕ}

theorem boundDiag (hu : u.On S) :
    ∃ q : ℚ, 0 < q ∧ u ≤ q • diagId S := by
  letI : NormedAddCommGroup (HMat ℕ) :=
    Conjectures.Bsd.SeedEcTower.HMat.instNormedAddCommGroup
  obtain ⟨q, hq⟩ := exists_rat_gt ‖u‖
  refine ⟨q, by exact_mod_cast lt_of_le_of_lt (norm_nonneg _) hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hu.le_norm_smul_diagId.trans (smul_le_smul_of_nonneg_right hq.le (diagId_nonneg _))

theorem smallWalk {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
    (hab : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
    (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
      d ≤ q • diagId S → a ≤ u → u + d ≤ b → P u → P (u + d)) : P b := by
  suffices h : P (a + (b - a)) by rwa [add_sub_cancel] at h
  apply (hb.sub ha).step_induction (sub_nonneg.mpr hab) (P := fun x => P (a + x))
  · simpa using base
  intro B D hB hp hs hd hu ih
  obtain ⟨r, hr, he⟩ := boundDiag hd
  obtain ⟨n, hn⟩ := exists_nat_gt (r / q)
  have hnq : (0 : ℚ) < n := (div_pos hr hq).trans hn
  let E := (n : ℚ)⁻¹ • D
  have hE := hs.rat_smul (inv_pos.mpr hnq).le
  have hw := (hs.width hd).rat_smul (n : ℚ)⁻¹
  have heq : n • E = D := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ hnq.ne' D
  have hsmall : E ≤ q • diagId S := by
    apply (smul_le_smul_of_nonneg_left he (inv_pos.mpr hnq).le).trans
    rw [smul_smul]
    apply smul_le_smul_of_nonneg_right _ (diagId_nonneg _)
    rw [inv_mul_le_iff₀ hnq]
    exact ((div_lt_iff₀ hq).mp hn).le
  have go (k : ℕ) (hk : a + B + k • E ≤ b) : P (a + B + k • E) := by
    induction k with
    | zero => simpa using ih
    | succ k ik =>
      rw [succ_nsmul, ← add_assoc] at hk ⊢
      exact step _ _ ((ha.add hB).add (hw.nsmul k)) hw.on hE hsmall
        ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (nsmul_nonneg hE.nonneg _)))
        hk (ik ((le_add_of_nonneg_right hE.nonneg).trans hk))
  rw [← add_assoc, ← heq]
  apply go
  rw [heq, add_assoc]
  exact le_sub_iff_add_le'.mp hu

/-- The width-order small-step walk. -/
theorem penStepsE : PenStepsE where
  walk ha hb h _ hq _ base step := smallWalk ha hb h hq base step
  bound ha := boundDiag ha

end EnergyPort

/-- `Mix.EnergyService` for the `MegaC14C15` mixed systems, with no hypotheses. -/
theorem energyService : Conjectures.Bsd.MegaC14C15.Mix.EnergyService :=
  EnergyPort.ExactFrame.fullService EnergyPort.penStepsE

end Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim

end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/{Frame,Copies}, C13/BuildMix/SeedProof and Pencil/{Ren/Defs,Hom}.
   The marker indices are unused. Only injectivity and colour on one lane are needed. -/

noncomputable section

namespace Conjectures.Bsd.SpineP677.Seeding

open SeedC03 (Coh Sheet)
open SeedC03.Sheet
open SeedEcTower (Tower HMat color)
open TowerUnified (Pen)
open MegaC14C15 (Mix)
open MegaC14C15.Mix (Lane mu muSupp)
open RadcomMegaC07C08 (arr_comp_id_left arr_comp_id_right)

variable {T : Tower} {C : Sheet} {W : Coh} {a : ℕ}

def LaneCopies (A : Lane a → Pen T W.C) : Prop :=
  ∀ ⦃l m : Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (mu l j) = mu m j) →
    ∃ e, (A l).IsoOn (renamed (A m) (muSupp {l}) f) e (Pen.all (muSupp {l}))

theorem copies_of_lanes {A : Lane a → Pen T W.C} {M : Mix T W a}
    (h : LaneCopies A) (lanes : ∀ l, M.pen ⟨∅, {l}⟩ = A l) : Copies M := by
  intro l m e f hf
  rw [lanes, lanes]
  exact h e hf

theorem rename_eq [T.Laws] {s : Finset ℕ} (F : Pen T C)
    (t : Finset ℕ) {f g k : ℕ → ℕ}
    (hf : ∀ i ∈ s, color (f i) = color i)
    (hg : ∀ i ∈ s, color (g (f i)) = color (f i))
    (he : Set.EqOn (g ∘ f) k s) :
    (renamed (renamed F t g) s f).EqOn (renamed F s k) (Pen.all s) where
  obj {u} hu := by
    have h : u.On s := HMat.Width.on hu
    change F.obj ((u.ren f).ren g) = F.obj (u.ren k)
    rw [HMat.ren_ren, h.ren_congr he]
  map {u v x} hu hv hx := by
    have h : u.On s := HMat.Width.on hu
    have j : v.On s := HMat.Width.on hv
    change F.map ((u.ren f).ren g) ((v.ren f).ren g) (T.ren g (T.ren f x)) =
      F.map (u.ren k) (v.ren k) (T.ren k x)
    rw [HMat.ren_ren, h.ren_congr he, HMat.ren_ren, j.ren_congr he,
      T.ren_ren_on hx (j.sub h) hf hg, T.ren_congr hx (j.sub h) he]

theorem mem_lane {l : Lane a} {i : ℕ} (h : i ∈ muSupp {l}) :
    ∃ j, mu l j = i := by simpa [muSupp] using h

theorem lane_color (l : Lane a) (j : Fin 4) : color (mu l j) = .E := by
  have h : mu l j % 2 = 0 := by unfold mu; omega
  simp [color, h]

theorem supp_color {l : Lane a} (i : ℕ) (hi : i ∈ muSupp {l}) : color i = .E := by
  obtain ⟨j, rfl⟩ := mem_lane hi
  exact lane_color l j

def reindex (l : Lane a) : ℕ → ℕ := Function.extend (mu l) (mu (l.1, 0)) id

theorem reindex_mu (l : Lane a) (j : Fin 4) :
    reindex l (mu l j) = mu (l.1, 0) j := by
  have hinj : Function.Injective (mu l) := by
    intro i k he
    apply Fin.ext
    unfold mu at he
    omega
  exact hinj.extend_apply _ _ _

def raw (F : Fin a → Pen T W.C) (l : Lane a) :=
  renamed (F l.1) (muSupp {l}) (reindex l)

theorem raw_equal [T.Laws] (F : Fin a → Pen T W.C)
    {l m : Lane a} (e : l.1 = m.1) {f : ℕ → ℕ} (hf : ∀ j, f (mu l j) = mu m j) :
    (renamed (raw F m) (muSupp {l}) f).EqOn (raw F l) (Pen.all (muSupp {l})) := by
  unfold raw
  rw [e]
  apply rename_eq
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_lane hi
    rw [hf, lane_color, lane_color]
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_lane hi
    rw [hf, reindex_mu, lane_color, lane_color]
  intro i hi
  obtain ⟨j, rfl⟩ := mem_lane hi
  rw [Function.comp_apply, hf, reindex_mu, reindex_mu, e]

theorem iso_of_reverse_eq {F G : Pen T C} {D : Set (HMat ℕ)}
    (h : G.EqOn F D) : F.IsoOn G F.id D where
  on hu := ⟨rfl, (h.obj hu).symm⟩
  natural {u v x} hu hv hx := by
    rw [h.map hu hv hx]
    change Arr.comp (F.map u v x) (F.obj u).id = Arr.comp (F.obj v).id (F.map u v x)
    rw [← F.src_map u v x, ← F.tgt_map u v x, arr_comp_id_right, arr_comp_id_left]
  isIso {u} _ := by
    let X := F.obj u
    change X.id.Iso
    exact ⟨Cut.sg_injective (by ext z; exact ⟨fun ⟨hz, hzz⟩ => (C.pr_self X hz).symm.trans hzz,
        by rintro rfl; exact ⟨X.full.sg.zero_mem, map_zero _⟩⟩),
      Cut.sg_injective (by ext z; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ C.pr_mem X y,
        fun hz => ⟨z, hz, C.pr_self X hz⟩⟩)⟩

theorem raw_copies [T.Laws] (F : Fin a → Pen T W.C) :
    LaneCopies (raw F) :=
  fun {_ _} e {_} hf => ⟨_, iso_of_reverse_eq (raw_equal F e hf)⟩

end Conjectures.Bsd.SpineP677.Seeding

end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Pencil/Hom and C13/BuildMix/SeedProof.
   Transport exactness and the scalar action along the chosen tag isomorphisms. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Seeding

open SeedC03 (Coh Sheet KB)
open SeedC03.Sheet
open SeedEcTower (Tower HMat)
open TowerUnified (Pen)
open MegaC14C15 (Mix)
open MegaC14C15.Mix (Lane muSupp)
open ClosureC07LocalTheoryAux
open LowerMixFixP461RestorationFixed

variable {C : Sheet} {T : Tower} {W : Coh} {a : ℕ}

private theorem short_transport {f g f' g' i j k : C.Arr}
    (h : ShortExact f g) (hi : i.Iso) (hj : j.Iso) (hk : k.Iso)
    (_u : i.src = f.src) (u' : i.tgt = f'.src)
    (v : j.src = f.tgt) (v' : j.tgt = f'.tgt)
    (w : k.src = g.tgt) (mid : f'.tgt = g'.src)
    (left : Arr.comp f' i = Arr.comp j f)
    (right : Arr.comp g' j = Arr.comp k g) : ShortExact f' g' := by
  refine ⟨⟨mid, ?_⟩, ?_, ?_⟩
  · have hj' : j.tgt = g'.src := v'.trans mid
    have hjk : j.comap g'.ker = g.ker := by
      rw [← SheetAux.ker_comp hj', right, SheetAux.ker_comp w.symm,
        show k.ker = ⊥ from hk.1]
      rfl
    rw [← SheetAux.im_comp_epi hi.2 u', left, SheetAux.im_comp, h.eq, ← hjk]
    exact Arr.map_comap_of_le (by rw [hj.2, hj']; exact SheetAux.ker_le_full g')
  · apply SheetAux.mono_iff.mpr
    intro y hy eq
    obtain ⟨x, hx, rfl⟩ := SheetAux.epi_iff.mp hi.2 y (by rwa [u'])
    have hm := SheetAux.mono_comp hj.1 h.mono v.symm
    rw [← left] at hm
    have hx0 := SheetAux.mono_iff.mp hm x hx eq
    rw [hx0, map_zero]
  · apply SheetAux.epi_of_comp (f := j)
    rw [right]
    exact SheetAux.epi_comp hk.2 h.epi w.symm

section Tag

variable [C.Ab] [C.Tensor] [C.Tag]

private def leave (X : C.Ob) (r : ℝ) : C.Arr :=
  (SheetAux.arr_inv_exists (Tag.enter_iso X r)).choose

private theorem leave_spec (X : C.Ob) (r : ℝ) :
    (leave X r).On (X.enter r).tgt (X.enter r).src ∧ (leave X r).Iso ∧
    Arr.comp (leave X r) (X.enter r) = (X.enter r).src.id ∧
    Arr.comp (X.enter r) (leave X r) = (X.enter r).tgt.id :=
  (SheetAux.arr_inv_exists (Tag.enter_iso X r)).choose_spec

omit [C.Ab] in
private theorem enter_src (X : C.Ob) (r : ℝ) : (X.enter r).src = X :=
  (Tag.enter_on X r).src

private theorem leave_enter (X : C.Ob) (r : ℝ) :
    Arr.comp (leave X r) (X.enter r) = X.id :=
  (leave_spec X r).2.2.1.trans (congrArg Ob.id (enter_src X r))

private theorem leave_tgt (X : C.Ob) (r : ℝ) : (leave X r).tgt = X :=
  (leave_spec X r).1.tgt.trans (enter_src X r)

def tagged (F : Pen T C) (r : ℝ) : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := ((F.obj u).enter r).tgt
  map u v s := Arr.comp ((F.obj v).enter r) (Arr.comp (F.map u v s) (leave (F.obj u) r))
  map_on u _ _ := ⟨(leave_spec (F.obj u) r).1.src, rfl⟩

variable (F : Pen T C) (r : ℝ)

theorem tagged_obj (u : HMat ℕ) : (tagged F r).obj u = (F.obj u).tag r :=
  (Tag.enter_on _ _).tgt

private theorem tag_map (u v : HMat ℕ) (s : T.A) :
    (tagged F r).map u v s =
      Arr.comp ((F.obj v).enter r) (Arr.comp (F.map u v s) (leave (F.obj u) r)) := rfl

theorem tagged_nat (u v : HMat ℕ) (s : T.A) :
    Arr.comp ((tagged F r).map u v s) ((F.obj u).enter r) =
    Arr.comp ((F.obj v).enter r) (F.map u v s) := by
  rw [tag_map, SheetAux.comp_assoc, SheetAux.comp_assoc, leave_enter,
    SheetAux.comp_id (F.src_map u v s)]

theorem tagged_iso (D : Set (HMat ℕ)) :
    F.IsoOn (tagged F r) (fun u => (F.obj u).enter r) D where
  on _ := ⟨enter_src _ _, rfl⟩
  natural _ _ _ := tagged_nat ..
  isIso _ := Tag.enter_iso _ _

private theorem untag_nat (u v : HMat ℕ) (s : T.A) :
    Arr.comp (F.map u v s) (leave (F.obj u) r) =
    Arr.comp (leave (F.obj v) r) ((tagged F r).map u v s) := by
  rw [tag_map, ← SheetAux.comp_assoc, leave_enter,
    SheetAux.id_comp (show (Arr.comp (F.map u v s) (leave (F.obj u) r)).tgt = F.obj v
      from F.tgt_map ..)]

private theorem enter_double (X : C.Ob) :
    (HasPlus.plus (X.enter r) (X.enter r)).Iso := by
  let i := X.enter r
  let j := leave X r
  have h := leave_spec X r
  have hj : j.src = i.tgt := h.1.src
  have hi : j.tgt = i.src := h.1.tgt
  constructor
  · apply mono_of_left_inv (g := HasPlus.plus j j)
    rw [arr_plus_comp_plus hj.symm hj.symm, show Arr.comp j i = i.src.id from h.2.2.1,
      id_plus_id]
    rfl
  · apply epi_of_right_inv (g := HasPlus.plus j j)
    rw [arr_plus_comp_plus hi hi, show Arr.comp i j = i.tgt.id from h.2.2.2, id_plus_id]
    rfl

omit [C.Ab] in
private theorem enter_iso (X : C.Ob) (r : ℝ) : (X.enter r).Iso := Tag.enter_iso _ _

private theorem tagged_short {u d : HMat ℕ} {s t : T.A}
    (h : ShortExact (F.col u d s t) (F.row u d s t)) :
    ShortExact ((tagged F r).col u d s t) ((tagged F r).row u d s t) := by
  have hs := F.map_on u (u+d) s
  have ht := F.map_on u (u+d) t
  have hs' := (tagged F r).map_on u (u+d) s
  have ht' := (tagged F r).map_on u (u+d) t
  have js := F.map_on (u+d) (u+d+d) s
  have jt := F.map_on (u+d) (u+d+d) t
  have js' := (tagged F r).map_on (u+d) (u+d+d) s
  have jt' := (tagged F r).map_on (u+d) (u+d+d) t
  have mid : ((tagged F r).col u d s t).tgt = ((tagged F r).row u d s t).src := by
    unfold Pen.col Pen.row
    rw [tgt_pair, src_copair, SheetAux.src_neg, hs'.tgt, ht'.tgt, js'.src, jt'.src]
  refine short_transport h (enter_iso (F.obj u) r) (enter_double r (F.obj (u+d)))
    (enter_iso (F.obj (u+d+d)) r) ((enter_src ..).trans hs.src.symm)
    hs'.src.symm ?_ ?_ ((enter_src ..).trans jt.tgt.symm) mid ?_ ?_
  · unfold Pen.col
    rw [src_arr_plus, tgt_pair, hs.tgt, ht.tgt]
    exact congrArg₂ Ob.plus (enter_src ..) (enter_src ..)
  · unfold Pen.col
    rw [tgt_arr_plus, tgt_pair, hs'.tgt, ht'.tgt]
    rfl
  · unfold Pen.col
    rw [pair_comp (hs'.src.trans ht'.src.symm),
      arr_plus_pair (hs.src.trans ht.src.symm)
        ((enter_src ..).trans hs.tgt.symm) ((enter_src ..).trans ht.tgt.symm),
      tagged_nat, tagged_nat]
  · unfold Pen.row
    have he : Arr.comp (-(tagged F r).map (u+d) (u+d+d) t) ((F.obj (u+d)).enter r) =
        Arr.comp ((F.obj (u+d+d)).enter r) (-F.map (u+d) (u+d+d) t) := by
      rw [Arr.neg_comp, Arr.comp_neg, tagged_nat]
    rw [copair_arr_plus (show (-(tagged F r).map (u+d) (u+d+d) t).tgt =
        ((tagged F r).map (u+d) (u+d+d) s).tgt from jt'.tgt.trans js'.tgt.symm)
        (show ((F.obj (u+d)).enter r).tgt = (-(tagged F r).map (u+d) (u+d+d) t).src
          from jt'.src.symm) js'.src.symm,
      comp_copair (show (-F.map (u+d) (u+d+d) t).tgt = (F.map (u+d) (u+d+d) s).tgt
        from jt.tgt.trans js.tgt.symm), he, tagged_nat]

theorem tagged_ex (h : MegaC14C15.PenExt.Ex F) : MegaC14C15.PenExt.Ex (tagged F r) := by
  have exactAt {u d : HMat ℕ} {s t : T.A} (hu : u ∈ F.dom) (hd : d.On F.supp)
      (hs : d.Step) (hp : T.Pencil d s t) :
      ShortExact ((tagged F r).col u d s t) ((tagged F r).row u d s t) :=
    tagged_short F r ⟨(h.lexAt hu hd hs hp).exact, (h.lexAt hu hd hs hp).mono,
      h.epi hu hd hs hp⟩
  have act : (tagged F r).Act := {
    toWidths := h.toAct.toWidths
    map_one := by
      intro u hu
      rw [tag_map, h.map_one hu, SheetAux.id_comp (leave_tgt ..)]
      exact (leave_spec _ _).2.2.2
    map_add := by
      intro u v s t hu hv hs ht
      have par : (F.map u v t).Par (F.map u v s) :=
        ⟨(F.src_map ..).trans (F.src_map ..).symm, (F.tgt_map ..).trans (F.tgt_map ..).symm⟩
      rw [tag_map, tag_map, tag_map, h.map_add hu hv hs ht, SheetAux.sum_comp par]
      exact SheetAux.comp_add ⟨rfl, par.tgt⟩
    map_comp := by
      intro u v w s t hu hv hw hs ht
      rw [tag_map, tag_map, tag_map, SheetAux.comp_assoc, SheetAux.comp_assoc,
        ← SheetAux.comp_assoc (leave (F.obj v) r), leave_enter,
        SheetAux.id_comp (show (Arr.comp (F.map u v s) (leave (F.obj u) r)).tgt =
          F.obj v from F.tgt_map ..),
        ← SheetAux.comp_assoc (F.map v w t), h.map_comp hu hv hw hs ht] }
  exact ⟨{ h.toDomain, act with lexAt := fun hu hd hs hp =>
    ⟨(exactAt hu hd hs hp).mono, (exactAt hu hd hs hp).toExact⟩ },
    fun hu hd hs hp => (exactAt hu hd hs hp).epi⟩

theorem tagged_linear [C.Linear KB] (h : MegaC14C15.PenExt.Linear F) :
    MegaC14C15.PenExt.Linear (tagged F r) where
  map_sca {u} hu c := by
    have hnat := (Linear.scalar (C := C) c).natural ((F.obj u).enter r)
    rw [enter_src] at hnat
    rw [tag_map, h.map_sca hu, ← SheetAux.comp_assoc, Ob.sca, hnat,
      SheetAux.comp_assoc, (leave_spec _ _).2.2.2, SheetAux.comp_id ((Linear.scalar c).on _).src]
    rfl

end Tag

theorem tagged_copies [hs : W.Strict] {A : Lane a → Pen T W.C} (h : LaneCopies A)
    (t : Lane a → ℝ) : LaneCopies fun l => tagged (A l) (t l) := by
  intro l m e f hf
  obtain ⟨g, hg⟩ := h e hf
  let B := renamed (A m) (muSupp {l}) f
  let p (u : HMat ℕ) := leave ((A l).obj u) (t l)
  let q (u : HMat ℕ) := (B.obj u).enter (t m)
  have hp (u) : (p u).On ((tagged (A l) (t l)).obj u) ((A l).obj u) :=
    ⟨(leave_spec ..).1.src, leave_tgt ..⟩
  have hq (u) : (q u).On (B.obj u) ((tagged B (t m)).obj u) := ⟨enter_src .., rfl⟩
  change ∃ k, (tagged (A l) (t l)).IsoOn (tagged B (t m)) k (Pen.all (muSupp {l}))
  refine ⟨fun u => Arr.comp (q u) (Arr.comp (g u) (p u)), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro u _
    exact ⟨(hp u).src, (hq u).tgt⟩
  · intro u v x hu hv hx
    have h1 : Arr.comp ((tagged B (t m)).map u v x) (q u) = Arr.comp (q v) (B.map u v x) :=
      tagged_nat ..
    have h2 : Arr.comp (B.map u v x) (g u) = Arr.comp (g v) ((A l).map u v x) :=
      hg.natural hu hv hx
    have h3 : Arr.comp ((A l).map u v x) (p u) = Arr.comp (p v) ((tagged (A l) (t l)).map u v x) :=
      untag_nat ..
    rw [← SheetAux.comp_assoc, h1, SheetAux.comp_assoc, ← SheetAux.comp_assoc (B.map u v x),
      h2, SheetAux.comp_assoc, h3, SheetAux.comp_assoc, SheetAux.comp_assoc]
  · intro u hu
    have hgu : (g u).On ((A l).obj u) (B.obj u) := hg.on hu
    have j : (p u).Iso := (leave_spec ..).2.1
    have k : (q u).Iso := Tag.enter_iso ..
    have e1 := (hp u).tgt.trans hgu.src.symm
    have e2 : (Arr.comp (g u) (p u)).tgt = (q u).src := hgu.tgt.trans (hq u).src.symm
    exact ⟨mono_comp k.1 (mono_comp (hg.isIso hu).1 j.1 e1) e2,
      epi_comp k.2 (epi_comp (hg.isIso hu).2 j.2 e1) e2⟩

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Pencil/{Defs,Core,ProdDefs,Family/Defs}, C12/Spectrum, Mix/{Copies,Defs},
   C13/BuildMix/{Seed,SeedProof} and Join/Part21. Uses the family, joint and
   seed signatures and the lane injection proof from S3V_60_FamilyVerbatim.
   The product is built on the split grid and then extended.
   The unit pencil has to be exact and linear. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Seeding

open scoped Quaternion
open SeedC03 SeedC03.Sheet
open SeedEcTower (Tower)
open TowerUnified (Pen)
open MegaC14C15 (Mix Colors)
open PatchC09C13Faithful (qb)

/-- The C12 spectrum on the unified tower and its actual pencils. -/
structure Spectrum (T : Tower) (D : Coh) (a : ℕ) where
  Shows : Pen T D.C → (ℕ → Fin a → ℍ) → Prop

def Spectrum.matrix {a : ℕ} (s : Finset ℕ) (v : ℕ → Fin a → ℍ) :
    SeedEcTower.QMat ℕ (Fin a) :=
  SeedEcTower.QMat.of (fun i j => if i ∈ s then v i j else 0) ⟨s, Finset.univ, by
    intro i j hij
    refine ⟨?_, Finset.mem_univ j⟩
    by_contra hi
    exact hij (ite_eq_right hi)⟩

namespace Exterior
variable {T : Tower} {C : Sheet}

variable (F : Pen T C)

structure RawLex : Prop extends Pen.Grid F.supp F.dom, F.Act where
  exists_lex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • SeedEcTower.HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → MegaC14C15.PenExt.LexAt F u (q • SeedEcTower.HMat.diagId {i}) s t

/-- On-grid input sufficient to complete to Ex on upper closure. -/
structure RawEx : Prop extends Pen.Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • SeedEcTower.HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → MegaC14C15.PenExt.ExAt F u (q • SeedEcTower.HMat.diagId {i}) s t

structure Fills (G F : Pen T C) : Prop extends G.EqOn F F.dom, MegaC14C15.PenExt.Lex G where
  supp : G.supp = F.supp
  dom : G.dom = Pen.all F.supp
  ex : RawEx F → MegaC14C15.PenExt.Ex { G with dom := Pen.hull F.supp F.dom }

open scoped Classical in
/-- Completion to all widths. -/
def fill (F : Pen T C) : Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := Pen.all F.supp }

/-- Completion to upper closure. Preferred if starting with a `RawEx`. -/
def up (F : Pen T C) : Pen T C := { fill F with dom := Pen.hull F.supp F.dom }

def boxDom (D E : Set (SeedEcTower.HMat ℕ)) : Set (SeedEcTower.HMat ℕ) :=
  {w | ∃ u ∈ D, ∃ v ∈ E, w = u+v}

section
variable (H : Pen T C) (D E : Set (SeedEcTower.HMat ℕ)) (X Y : SeedEcTower.HMat ℕ → Pen T C)
structure Slices : Prop where
  mem {u v} : u ∈ D → v ∈ E → u+v ∈ H.dom
  obj_left {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (X v).obj u
  obj_right {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (Y u).obj v
  map_left {u u' v s} : u ∈ D → u' ∈ D → v ∈ E → s ∈ T.H (u'-u) →
    H.map (u+v) (u'+v) s = (X v).map u u' s
  map_right {u v v' s} : u ∈ D → v ∈ E → v' ∈ E → s ∈ T.H (v'-v) →
    H.map (u+v) (u+v') s = (Y u).map v v' s

end

section
variable (S U : Finset ℕ) (D E : Set (SeedEcTower.HMat ℕ)) (X Y : SeedEcTower.HMat ℕ → Pen T C)
def knit : Pen T C :=
  letI : Nonempty (Pen T C) := ⟨X 0⟩
  let h := Classical.epsilon fun K : Pen T C =>
    K.supp = S ∪ U ∧ K.dom = boxDom D E ∧ K.Act ∧ Slices K D E X Y
  { h with supp := S ∪ U, dom := boxDom D E }

end
variable [C.Tensor] (F G : Pen T C) (X : C.Ob)
def tensR : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := F.obj u * X
  map u v s := F.map u v s * X.id
  map_on u v s := ⟨by rw [Tensor.src_mul, Pen.src_map]; rfl, by rw [Tensor.tgt_mul, Pen.tgt_map]; rfl⟩

/-- Tensor F on the left, i.e. by X ⊗ -. -/
def tensL : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := X * F.obj u
  map u v s := X.id * F.map u v s
  map_on u v s := ⟨by rw [Tensor.src_mul, Pen.src_map]; rfl, by rw [Tensor.tgt_mul, Pen.tgt_map]; rfl⟩

def box (F G : Pen T C) : Pen T C :=
  knit F.supp G.supp F.dom G.dom (fun v => tensR F (G.obj v)) (fun u => tensL G (F.obj u))

def prod (F G : Pen T C) : Pen T C := up (box F G)

end Exterior

structure PenFamilyV {T : Tower} {W : Coh} [W.C.Linear KB] (F : Pen T W.C) : Prop
    extends Conjectures.Bsd.MegaC14C15.PenExt.Ex F, Conjectures.Bsd.MegaC14C15.PenExt.Linear F where
  bun : ∀ {u}, u ∈ F.dom → W.Bundle (F.obj u)
  dom : F.dom = Pen.all F.supp

/-- Exterior product on disjoint supports (`Pen.Joint`). -/
structure PenJointV {T : Tower} {C : Sheet} [C.Tensor] (H F G : Pen T C) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v} : u ∈ F.dom → v ∈ G.dom → u + v ∈ H.dom
  obj {u v} : u ∈ F.dom → v ∈ G.dom → H.obj (u + v) = F.obj u * G.obj v
  map {u u' v v' s t} : u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u' - u) → t ∈ T.H (v' - v) →
    H.map (u + v) (u' + v') (s * t) = F.map u u' s * G.map v v' t

/-- The unit pencil (`Pen.IsOne`). -/
structure PenIsOneV {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB] (F : Pen T C) : Prop
    extends Conjectures.Bsd.MegaC14C15.PenExt.Ex F, Conjectures.Bsd.MegaC14C15.PenExt.Linear F where
  supp : F.supp = ∅
  dom : F.dom = {0}
  obj : F.obj 0 = 1

/-! ## 2. Verbatim spectrum laws (`C12/Spectrum.lean`) -/

/-- `Spectrum.Laws` with the source `Family`, `Joint` and `IsOne`. -/
structure SpectrumLaws {a : ℕ} {T : Tower} {D : Coh} [D.C.Linear KB] (S : Spectrum T D a) :
    Prop where
  family {F v} : S.Shows F v → PenFamilyV F
  axis {F v} : S.Shows F v → ∀ i ∈ F.supp, SeedEcTower.color i = .E
  rank {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom → D.r (F.obj u) = 1
  neutral {F v} : S.Shows F v → D.Neutral (F.obj 0)
  semi {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom →
    D.Semi (F.obj u) (Conjectures.Bsd.PatchC09C13Faithful.Eul.hmatInner u (Spectrum.matrix F.supp v).cov)
  congr {F v w} : S.Shows F v → (∀ i ∈ F.supp, v i = w i) → S.Shows F w
  iso {F G v f} : S.Shows F v → F.Iso G f → PenFamilyV G → G.supp = F.supp → S.Shows G v
  prod {F G v} : S.Shows F v → S.Shows G v → Disjoint F.supp G.supp →
    S.Shows (Exterior.prod F G) v
  joint {F G H v} : S.Shows F v → S.Shows G v → PenJointV H F G → PenFamilyV H →
    S.Shows H v
  slice {F v s} : S.Shows F v → s ⊆ F.supp → S.Shows (F.slice s 0) v
  ren {F v s f} : S.Shows F v → (∀ i ∈ s, SeedEcTower.color i = .E) →
    (∀ i ∈ s, f i ∈ F.supp) → S.Shows (renamed F s f) (v ∘ f)
  of_one {F v} : PenIsOneV F → S.Shows F v
  exists_shows {s} : (∀ i ∈ s, SeedEcTower.color i = .E) → ∀ v, ∃ F, S.Shows F v ∧ F.supp = s

/-! ## 3. Seeds and services (`Mix/Defs.lean`, `Mix/Core.lean`, `C13/BuildMix/Seed.lean`) -/

/-- Seed on lanes, with the source domain `Pen.all`. -/
structure SeedV {T : Tower} {W : Coh} [hs : W.Strict] [W.C.Linear KB] {a : ℕ}
    (A : Mix.Lane a → Pen T W.C) : Prop where
  supp (l) : (A l).supp = Mix.muSupp {l}
  dom (l) : (A l).dom = Pen.all (Mix.muSupp {l})
  ex (l) : Conjectures.Bsd.MegaC14C15.PenExt.Ex (A l)
  linear (l) : Conjectures.Bsd.MegaC14C15.PenExt.Linear (A l)
  bundle (l) : (A l).All W.Bundle
  colors (l) : (A l).All (fun X => @Colors W.C _ hs.tag X (Nat.cast '' (Mix.muSupp {l} : Set ℕ)))

/-- Quaternionic row vectors assigned on all lanes. -/
def row (a : ℕ) : ℕ → Fin a → ℍ :=
  Function.extend (Function.uncurry (Mix.mu (a := a)))
    (fun p : Mix.Lane a × Fin 4 => Pi.single p.1.1 (qb p.2)) (fun _ => 0)

theorem mu_inj {a : ℕ} {l m : Mix.Lane a} {j k : Fin 4} :
    Mix.mu l j = Mix.mu m k → l = m ∧ j = k := by
  intro h
  unfold Mix.mu at h
  have hj := j.isLt
  have hk := k.isLt
  have e1 : a * l.2 + l.1.val = a * m.2 + m.1.val ∧ j.val = k.val := by omega
  have hl := l.1.isLt
  have hm := m.1.isLt
  have ha : 0 < a := by omega
  have d1 : (a * l.2 + l.1.val) / a = l.2 := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hl, add_zero]
  have m1 : (a * l.2 + l.1.val) % a = l.1.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have d2 : (a * m.2 + m.1.val) / a = m.2 := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hm, add_zero]
  have m2 : (a * m.2 + m.1.val) % a = m.1.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  rw [e1.1] at d1 m1
  refine ⟨Prod.ext (Fin.ext ?_) ?_, Fin.ext e1.2⟩
  · rw [← m1, m2]
  · rw [← d1, d2]

theorem row_mu {a : ℕ} (l : Mix.Lane a) (j : Fin 4) :
    row a (Mix.mu l j) = Pi.single l.1 (qb j) := by
  have h : Function.Injective (Function.uncurry (Mix.mu (a := a))) := by
    rintro ⟨l, i⟩ ⟨m, j⟩ e
    exact Prod.ext (mu_inj e).1 (mu_inj e).2
  exact h.extend_apply _ _ (l, j)

/-- Seeding service (`C13/BuildMix/Seed.lean`). -/
class SeedService : Prop where
  exists_seed {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.C.Linear KB] [W.Strict]
    (S : Spectrum T W a) (hS : SpectrumLaws S) :
    ∃ A, SeedV A ∧ LaneCopies A ∧ ∀ l : Mix.Lane a, S.Shows (A l) (row a)


section
variable {T : Tower} {W : Coh} {a : ℕ}

theorem tagged_shows [W.Strict] [W.C.Linear KB] {S : Spectrum T W a} (hS : SpectrumLaws S)
    {F v} (h : S.Shows F v) (t : ℝ) :
    S.Shows (tagged F t) v := by
  have fam := hS.family h
  refine hS.iso h (tagged_iso F t _) ?_ rfl
  refine ⟨tagged_ex F t fam.toEx, tagged_linear F t fam.toLinear, ?_, fam.dom⟩
  intro u hu
  rw [tagged_obj]
  exact (ClosureC07LocalTheoryAux.bundle_iso_iff (Tag.enter_on ..) (Tag.enter_iso ..)).mp
    (fam.bun hu)

theorem raw_shows [W.C.Linear KB] {S : Spectrum T W a} (hS : SpectrumLaws S)
    {F : Fin a → Pen T W.C} (hF : ∀ i, S.Shows (F i) (row a))
    (hs : ∀ i, (F i).supp = Mix.muSupp {(i,0)}) (l : Mix.Lane a) :
    S.Shows (raw F l) (row a) := by
  have hmem : ∀ i ∈ Mix.muSupp {l}, reindex l i ∈ (F l.1).supp := by
    intro i hi
    obtain ⟨j, rfl⟩ := mem_lane hi
    rw [hs, reindex_mu]
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_singleton_self _,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  apply hS.congr (hS.ren (hF l.1) supp_color hmem)
  intro i hi
  obtain ⟨j, rfl⟩ := mem_lane (l := l) hi
  rw [Function.comp_apply, reindex_mu, row_mu, row_mu]

theorem seedService : SeedService where
  exists_seed {T W a} _ _ _ S hS := by
    choose F hF hs using fun i : Fin a =>
      hS.exists_shows (s := Mix.muSupp {(i,0)}) supp_color (row a)
    let t : Mix.Lane a → ℝ := fun l => Mix.mu l 0
    let A := fun l => tagged (raw F l) (t l)
    have h (l) : S.Shows (A l) (row a) := tagged_shows hS (raw_shows hS hF hs l) _
    have fam l := hS.family (h l)
    refine ⟨A, {
      supp := fun _ => rfl
      dom := fun l => (fam l).dom
      ex := fun l => (fam l).toEx
      linear := fun l => (fam l).toLinear
      bundle := fun l {_} hu => (fam l).bun hu
      colors := ?_
    }, tagged_copies (raw_copies F) t, h⟩
    intro l u _
    dsimp only [A]
    rw [tagged_obj]
    exact Colors.tag _ ⟨Mix.mu l 0, Finset.mem_biUnion.mpr ⟨_, Finset.mem_singleton_self _,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, rfl⟩

end

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Cat/Conjugate and Mix/{Split,Comparison,TransferSplit,TransferProof}.
   The gauge is an explicit parameter of the literal action. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport

open SeedC03 (Coh Sheet)
open SeedC03.Sheet
open SeedEcTower (Tower HMat QMat)
open MegaC14C15 (Mix GaugeSpec LitMult CurveGood Zone hmatOnSet)
open MegaC14C15.Mix (Frame)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame
open LowerMixFixP461RestorationFixed
open ClosureC07LocalTheoryAux (killed_red)

section
variable {C : Sheet} {f g x y : C.Arr}

structure Conj (x y f g : C.Arr) : Prop where
  on : Arr.On f x.src y.src
  on' : Arr.On g x.tgt y.tgt
  leftIso : x.Iso
  rightIso : y.Iso
  eq : Arr.comp y f = Arr.comp g x

theorem Conj.im (h : Conj x y f g) : y.map f.im = g.im := by
  rw [← SheetAux.im_comp, h.eq, SheetAux.im_comp_epi h.leftIso.2 h.on'.1.symm]

theorem Conj.mono (h : Conj x y f g) (hf : f.Mono) : g.Mono := by
  have c := SheetAux.mono_comp h.rightIso.1 hf h.on.2
  rw [h.eq] at c
  apply SheetAux.mono_iff.mpr
  intro z hz e
  obtain ⟨u, hu, rfl⟩ := SheetAux.epi_iff.mp h.leftIso.2 z (by rwa [← h.on'.1])
  have ez := SheetAux.mono_iff.mp c u hu e
  rw [ez, map_zero]

end

variable {a : ℕ} {T : Tower} {W : Coh} {b : Frame a} {Q R d : HMat ℕ}

def Split (b : Frame a) (Q : HMat ℕ) : Prop :=
  clip Q b.mark + clip Q b.aux = Q

theorem clip_eq {s : Finset ℕ} (h : Q.On s) : clip Q s = Q := by
  apply HMat.ext_apply
  intro i j
  rw [clipApply]
  split
  · rfl
  · rename_i bad
    by_contra he
    exact bad ⟨h.1 (Ne.symm he), h.2 (Ne.symm he)⟩

theorem clip_disj {s t : Finset ℕ} (h : Q.On s) (e : Disjoint s t) :
    clip Q t = 0 := by
  apply HMat.ext_apply
  intro i j
  rw [clipApply]
  split
  · rename_i ht
    by_contra he
    exact (Finset.disjoint_left.mp e) (h.1 he) ht.1
  · rfl

theorem exists_split (hq : b.OK Q) :
    ∃ R, b.OK R ∧ Split b R ∧ clip R b.mark = clip Q b.mark ∧ (b.mark = ∅ → R = Q) := by
  by_cases e : b.mark = ∅
  · have ha : Q.On b.aux := by simpa [Frame.axes, e] using hq.on
    refine ⟨Q, hq, ?_, rfl, fun _ => rfl⟩
    rw [Split, clip_disj ha hq.valid.disj.symm, clip_eq ha, zero_add]
  · have hw := clipWidth hq.allowed b.mark
    refine ⟨_, ⟨hq.valid, widthMono hw b.mark_sub, clipPd hq.pd⟩, ?_, clip_eq hw.on,
      fun he => (e he).elim⟩
    rw [Split, clip_eq hw.on, clip_disj hw.on hq.valid.disj, add_zero]

theorem fits_of_equal (hf : b.Fits Q d) (hr : b.OK R)
    (eq : clip Q b.mark = clip R b.mark) : b.Fits R d := by
  refine ⟨hr, ⟨hr.valid, ?_, ?_⟩, hf.onMark⟩
  · rw [show R - d = R + (Q - d) + -Q by abel]
    exact widthSum (widthSum hr.width hf.sub.width) (widthNeg hf.ok.width)
  · intro x hx hn
    have k := sandwich (u := R-d) (v := Q-d) hx.adj (by
      intro i hi j hj
      have he := congrArg (fun A : HMat ℕ => A i j) eq
      simp only [clipApply, hi, hj, and_self, ite_true] at he
      rw [HMat.mat_sub, HMat.mat_sub, QMat.sub_apply, QMat.sub_apply, he])
    rw [QMat.adj_adj] at k
    rw [HMat.quad, k]
    exact hf.sub.pd hx hn

variable (M : Mix T W a) (gs : GaugeSpec T.E)

section
variable [MegaC14C15.Coh.Zonal W]

structure TransferAt (b : Frame a) (Q : HMat ℕ) : Prop where
  im_le {ι : Type} [Fintype ι] {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → LitMult.Adm gs d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, LitMult.Adm gs (e i) (t i)) →
    LitMult.ImgLE (hmatOnSet (b.mark : Set ℕ) Q) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im
  wall_mono {v r} (P : MegaC14C15.Ec.dyadic T.E) :
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.wallMult gs b Q v P r).Mono
  im_le_at {p h} {S : Zone (some p)} {ι : Type} [Fintype ι]
      {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    CurveGood T.E p → 0 ≤ h →
    Frame.Fits b Q d → LitMult.Adm gs d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, LitMult.Adm gs (e i) (t i)) →
    (∀ v ∈ S, LitMult.ImgLEAt gs v h (hmatOnSet (b.mark : Set ℕ) Q) d m e t) →
    MegaC14C15.Coh.part W S ((W.place (some p)).red h (M.obj b Q))
      (M.redMult (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (M.redMult (W.place (some p)) h b Q (e i) (t i)).im
  wall_red_mono {p h} {v r} (P : MegaC14C15.Ec.dyadic T.E) :
    CurveGood T.E p → 0 ≤ h →
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.redMult (W.place (some p)) h b Q (r • v.sq)
      (LitMult.wall T.E gs .E v P.val r)).Mono

theorem transfer_iff : Mix.Transfer M gs ↔ ∀ {b Q}, Frame.OK b Q → TransferAt M gs b Q := by
  constructor
  · intro h b Q _
    exact ⟨h.im_le, h.wall_mono, h.im_le_at, h.wall_red_mono⟩
  · intro h
    exact {
      im_le hf := (h hf.ok).im_le hf
      im_le_at hp hh hf := (h hf.ok).im_le_at hp hh hf
      wall_mono P hv hr hf := (h hf.ok).wall_mono P hv hr hf
      wall_red_mono P hp hh hv hr hf := (h hf.ok).wall_red_mono P hp hh hv hr hf }

end

section
variable [W.Here]

structure Comparison (b : Frame a) (Q R : HMat ℕ)
    {ι : Type} (m : ι → LitMult T.E) where
  src : b.OK Q
  tgt : b.OK R
  eqm : clip Q b.mark = clip R b.mark
  f : W.G.Arr
  g : HMat ℕ → W.G.Arr
  f_spec : MegaC14C15.Coh.SpecIso W W.place (M.obj b Q) (M.obj b R) f
  g_spec {d : HMat ℕ} : b.Fits Q d →
    MegaC14C15.Coh.SpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (g d)
  comm (i) {d : HMat ℕ} : b.Fits Q d → LitMult.Adm gs d (m i) →
    Arr.comp f (M.mult b Q d (m i)) = Arr.comp (M.mult b R d (m i)) (g d)

namespace Comparison
variable {M gs} {ι : Type} {m : ι → LitMult T.E} (c : Comparison M gs b Q R m)

include c in
theorem fits : b.Fits Q d ↔ b.Fits R d :=
  ⟨fun h => fits_of_equal h c.tgt c.eqm, fun h => fits_of_equal h c.src c.eqm.symm⟩

theorem conj (i) (hr : b.Fits R d) (hm : LitMult.Adm gs d (m i)) :
    Conj (c.g d) c.f (M.mult b Q d (m i)) (M.mult b R d (m i)) where
  on := by
    rw [(c.g_spec (c.fits.mpr hr)).on.1, c.f_spec.on.1]
    exact M.act_typed ..
  on' := by
    rw [(c.g_spec (c.fits.mpr hr)).on.2, c.f_spec.on.2]
    exact M.act_typed ..
  leftIso := (c.g_spec (c.fits.mpr hr)).iso
  rightIso := c.f_spec.iso
  eq := c.comm i (c.fits.mpr hr) hm

abbrev fred (p : Nat.Primes) (h : ℝ) :=
  MegaC14C15.Coh.Place.shadow (W.place (some p)) h (M.obj b Q) (M.obj b R) c.f

abbrev gred (p : Nat.Primes) (h : ℝ) (d : HMat ℕ) :=
  MegaC14C15.Coh.Place.shadow (W.place (some p)) h (M.obj b (Q-d)) (M.obj b (R-d)) (c.g d)

omit [W.Here] in
theorem shadow_on (v : W.Place) (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) :
    Arr.On (MegaC14C15.Coh.Place.shadow v h A B f) (v.red h A) (v.red h B) := by
  unfold MegaC14C15.Coh.Place.shadow
  split
  · rename_i hex
    exact hex.choose_spec.on'
  · exact ⟨rfl, rfl⟩

theorem fred_on (p : Nat.Primes) (h : ℝ) :
    Arr.On (c.fred p h) ((W.place (some p)).red h (M.obj b Q))
      ((W.place (some p)).red h (M.obj b R)) := shadow_on (W := W) ..

def RedComm : Prop :=
  ∀ (p : Nat.Primes) {h}, 0 ≤ h → ∀ i {d : HMat ℕ}, b.Fits Q d → LitMult.Adm gs d (m i) →
    Arr.comp (c.fred p h) (M.redMult (W.place (some p)) h b Q d (m i)) =
      Arr.comp (M.redMult (W.place (some p)) h b R d (m i)) (c.gred p h d)

theorem redConj (hc : c.RedComm) (p : Nat.Primes) {h} (hh : 0 ≤ h)
    (i) (hr : b.Fits R d) (hm : LitMult.Adm gs d (m i)) :
    Conj (c.gred p h d) (c.fred p h)
      (M.redMult (W.place (some p)) h b Q d (m i))
      (M.redMult (W.place (some p)) h b R d (m i)) := by
  have hq := c.fits.mpr hr
  have sg : Arr.On (c.gred p h d) ((W.place (some p)).red h (M.obj b (Q-d)))
      ((W.place (some p)).red h (M.obj b (R-d))) := shadow_on (W := W) ..
  refine ⟨?_, ?_, (c.g_spec hq).shadow_iso _ hh, c.f_spec.shadow_iso _ hh, hc p hh i hq hm⟩
  · rw [sg.1, (c.fred_on p h).1]
    exact shadow_on (W := W) ..
  · rw [sg.2, (c.fred_on p h).2]
    exact shadow_on (W := W) ..

end Comparison
end

section

variable {M gs} [MegaC14C15.Coh.Zonal W]

theorem Comparison.map_part {ι : Type} {m : ι → LitMult T.E}
    (c : Comparison M gs b Q R m) {p : Nat.Primes} {h : ℝ} (hh : 0 ≤ h)
    (S : Zone (some p)) (U : W.C.Cut) :
    (c.fred p h).map (MegaC14C15.Coh.part W S ((W.place (some p)).red h (M.obj b Q)) U) =
      MegaC14C15.Coh.part W S ((W.place (some p)).red h (M.obj b R)) ((c.fred p h).map U) := by
  have e := (MegaC14C15.Coh.Zonal.kit (W := W)).natural S
    ⟨h, killed_red _ hh (M.obj b Q)⟩ ⟨h, killed_red _ hh (M.obj b R)⟩ (c.fred_on p h)
  unfold MegaC14C15.Coh.part MegaC14C15.Coh.project
  rw [← SheetAux.map_comp, ← SheetAux.map_comp, e]

theorem TransferAt.transport (source : TransferAt M gs b Q)
    (wall : ∀ {v r} (P : MegaC14C15.Ec.dyadic T.E), Frame.Row b v → 0 ≤ r →
      LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (hc : ∀ {ι : Type} (m : ι → LitMult T.E), ∃ c : Comparison M gs b Q R m, c.RedComm) :
    TransferAt M gs b R where
  im_le {ι} _ _ m _ t hf hm he ht le := by
    obtain ⟨c, _⟩ := hc (fun i : Option ι => i.elim m t)
    erw [← (c.conj none hf hm).im]
    refine (SheetAux.map_mono _ (source.im_le (c.fits.mpr hf) hm
      (fun i => c.fits.mpr (he i)) ht ?_)).trans ?_
    · rw [show hmatOnSet (↑b.mark) Q = hmatOnSet (↑b.mark) R from c.eqm]
      exact le
    · rw [SheetAux.map_finset_sup]
      exact Finset.sup_mono_fun fun i _ => (c.conj (some i) (he i) (ht i)).im.le
  wall_mono {v r} P hv hr hf := by
    obtain ⟨c, _⟩ := hc (fun _ : Unit => LitMult.wall T.E gs .E v P.val r)
    exact (c.conj () hf (wall P hv hr)).mono (source.wall_mono P hv hr (c.fits.mpr hf))
  im_le_at {p h S ι} _ _ m _ t hp hh hf hm he ht le := by
    obtain ⟨c, rc⟩ := hc (fun i : Option ι => i.elim m t)
    erw [← (c.redConj rc p hh none hf hm).im, ← c.map_part hh]
    refine (SheetAux.map_mono _ (source.im_le_at hp hh (c.fits.mpr hf) hm
      (fun i => c.fits.mpr (he i)) ht ?_)).trans ?_
    · rw [show hmatOnSet (↑b.mark) Q = hmatOnSet (↑b.mark) R from c.eqm]
      exact le
    · rw [SheetAux.map_finset_sup]
      exact Finset.sup_mono_fun fun i _ => (c.redConj rc p hh (some i) (he i) (ht i)).im.le
  wall_red_mono {p h v r} P hp hh hv hr hf := by
    obtain ⟨c, rc⟩ := hc (fun _ : Unit => LitMult.wall T.E gs .E v P.val r)
    exact (c.redConj rc p hh () hf (wall P hv hr)).mono
      (source.wall_red_mono P hp hh hv hr (c.fits.mpr hf))

theorem transfer_of_split
    (wall : ∀ {b : Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Frame.Row b v → 0 ≤ r →
      LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (split : ∀ {b Q}, Frame.OK b Q → Split b Q → TransferAt M gs b Q)
    (compare : ∀ {b Q R}, Frame.OK b Q → Frame.OK b R →
      clip Q b.mark = clip R b.mark → (b.mark = ∅ → Q = R) →
      ∀ {ι : Type} (m : ι → LitMult T.E), ∃ c : Comparison M gs b Q R m, c.RedComm) :
    Mix.Transfer M gs := by
  rw [transfer_iff]
  intro b R hr
  obtain ⟨Q, hq, hs, he, hm⟩ := exists_split hr
  exact (split hq hs).transport (wall (b := b)) (compare hq hr he hm)

end

end Conjectures.Bsd.SpineP677.Transport
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Cat/Action/Defs, Pencil/Defs, Core, ProdDefs, Action/Defs.
   The star operation below is written out using ob and arr. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct

open SeedC03 SeedC03.Sheet RadcomMegaC07C08
open SeedEcTower (Tower)
open TowerUnified (Pen)
open scoped Classical

structure Action (R N : Sheet) [R.Ab] [N.Ab] [N.Tensor] where
  forget : R.Map N
  total : forget.Total
  [pp : forget.PP]
  reflects : forget.Reflects
  add : forget.StrictAdd
  sub : forget.StrictSub
  quot : forget.StrictQuot
  ob : R.Ob → N.Ob → R.Ob
  arr : R.Arr → N.Arr → R.Arr
  src' (f g) : (arr f g).src = ob f.src g.src
  tgt' (f g) : (arr f g).tgt = ob f.tgt g.tgt
  forget_ob' (X Y) : forget.ob (ob X Y) = forget.ob X * Y
  forget_arr' (f g) : forget.arr (arr f g) = forget.arr f * g
  assoc' (X Y Z) : ob (ob X Y) Z = ob X (Y * Z)
  unit' (X) : ob X 1 = X

variable {T : Tower} {C : Sheet}

structure RawEx (F : Pen T C) : Prop extends Pen.Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • SeedEcTower.HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → PenExt.ExAt F u (q • SeedEcTower.HMat.diagId {i}) s t

structure Fills (G F : Pen T C) : Prop extends G.EqOn F F.dom, PenExt.Lex G where
  supp : G.supp = F.supp
  dom : G.dom = Pen.all F.supp
  ex : RawEx F → PenExt.Ex (PenExt.restrictDom G (Pen.hull F.supp F.dom))

def fill (F : Pen T C) : Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := Pen.all F.supp }

def up (F : Pen T C) : Pen T C := PenExt.restrictDom (fill F) (Pen.hull F.supp F.dom)

theorem up_eqOn (F : Pen T C) : (up F).EqOn F F.dom := by
  unfold up fill
  split
  · rename_i h
    exact ⟨fun hu => h.choose_spec.obj hu, fun hu hv hs => h.choose_spec.map hu hv hs⟩
  · exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

section
variable (H : Pen T C) (S U : Finset ℕ) (D E : Set (SeedEcTower.HMat ℕ))
  (X Y : SeedEcTower.HMat ℕ → Pen T C)

structure Slices : Prop where
  mem {u v} : u ∈ D → v ∈ E → u+v ∈ H.dom
  obj_left {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (X v).obj u
  obj_right {u v} : u ∈ D → v ∈ E → H.obj (u+v) = (Y u).obj v
  map_left {u u' v s} : u ∈ D → u' ∈ D → v ∈ E → s ∈ T.H (u'-u) →
    H.map (u+v) (u'+v) s = (X v).map u u' s
  map_right {u v v' s} : u ∈ D → v ∈ E → v' ∈ E → s ∈ T.H (v'-v) →
    H.map (u+v) (u+v') s = (Y u).map v v' s

def knit : Pen T C :=
  letI : Nonempty (Pen T C) := ⟨X 0⟩
  let h := Classical.epsilon fun K : Pen T C =>
    K.supp = S ∪ U ∧ K.dom = PenExt.boxDom D E ∧ K.Act ∧ Slices K D E X Y
  { h with supp := S ∪ U, dom := PenExt.boxDom D E }

theorem knit_spec (h : ∃ K : Pen T C,
    K.supp = S ∪ U ∧ K.dom = PenExt.boxDom D E ∧ K.Act ∧ Slices K D E X Y) :
    (knit S U D E X Y).Act ∧ Slices (knit S U D E X Y) D E X Y := by
  let _ : Nonempty (Pen T C) := ⟨X 0⟩
  let p := fun K : Pen T C =>
    K.supp = S ∪ U ∧ K.dom = PenExt.boxDom D E ∧ K.Act ∧ Slices K D E X Y
  have hp : p (Classical.epsilon p) := Classical.epsilon_spec h
  have e : knit S U D E X Y = Classical.epsilon p := by
    change { Classical.epsilon p with supp := S ∪ U, dom := PenExt.boxDom D E } = _
    exact (show ∀ K : Pen T C, p K →
      { K with supp := S ∪ U, dom := PenExt.boxDom D E } = K from
        fun K hK => by rw [← hK.1, ← hK.2.1]) _ hp
  rw [e]
  exact hp.2.2
end

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]

structure JointAct (H F : Pen T R) (G : Pen T N) (a : Action R N) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v} : u ∈ F.dom → v ∈ G.dom → u + v ∈ H.dom
  obj {u v} : u ∈ F.dom → v ∈ G.dom → H.obj (u + v) = a.ob (F.obj u) (G.obj v)
  map {u u' v v' s t} : u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u' - u) → t ∈ T.H (v' - v) →
    H.map (u + v) (u' + v') (s * t) = a.arr (F.map u u' s) (G.map v v' t)

structure ProductAct (H F : Pen T R) (G : Pen T N) (a : Action R N) : Prop
    extends JointAct H F G a where
  dom : H.dom = Pen.hull (F.supp ∪ G.supp) (PenExt.boxDom F.dom G.dom)

section
variable (F : Pen T R) (G : Pen T N) (a : Action R N)
def actR (Y : N.Ob) : Pen T R where
  supp := F.supp
  dom := F.dom
  obj u := a.ob (F.obj u) Y
  map u v s := a.arr (F.map u v s) Y.id
  map_on u v s := ⟨by rw [a.src', Pen.src_map]; rfl, by rw [a.tgt', Pen.tgt_map]; rfl⟩

def actL (X : R.Ob) : Pen T R where
  supp := G.supp
  dom := G.dom
  obj v := a.ob X (G.obj v)
  map u v s := a.arr X.id (G.map u v s)
  map_on u v s := ⟨by rw [a.src', Pen.src_map]; rfl, by rw [a.tgt', Pen.tgt_map]; rfl⟩

def boxAct : Pen T R :=
  knit F.supp G.supp F.dom G.dom (fun v => actR F a (G.obj v)) (fun u => actL G a (F.obj u))

def prodAct : Pen T R := up (boxAct F G a)

theorem boxAct_supp : (boxAct F G a).supp = F.supp ∪ G.supp := rfl
theorem boxAct_dom : (boxAct F G a).dom = PenExt.boxDom F.dom G.dom := rfl
theorem prodAct_supp : (prodAct F G a).supp = F.supp ∪ G.supp := rfl
theorem prodAct_dom :
    (prodAct F G a).dom = Pen.hull (F.supp ∪ G.supp) (PenExt.boxDom F.dom G.dom) := rfl

end
variable {H F : Pen T R} {G : Pen T N} {a : Action R N} [C.Tensor]

theorem JointAct.push (h : JointAct H F G a) (P : R.Map C) (Q : N.Map C)
    (ob : ∀ X Y, P.ob (a.ob X Y) = P.ob X * Q.ob Y)
    (arr : ∀ f g, P.arr (a.arr f g) = P.arr f * Q.arr g) :
    PenExt.Joint (H.push P) (F.push P) (G.push Q) where
  supp := h.supp
  disjoint := h.disjoint
  mem := fun hu hv => h.mem hu hv
  obj hu hv := (congrArg P.ob (h.obj hu hv)).trans (ob _ _)
  map hu hu' hv hv' hs ht :=
    (congrArg P.arr (h.map hu hu' hv hv' hs ht)).trans (arr _ _)

theorem ProductAct.push (h : ProductAct H F G a) (P : R.Map C) (Q : N.Map C)
    (ob : ∀ X Y, P.ob (a.ob X Y) = P.ob X * Q.ob Y)
    (arr : ∀ f g, P.arr (a.arr f g) = P.arr f * Q.arr g) :
    PenExt.Product (H.push P) (F.push P) (G.push Q) :=
  ⟨h.toJointAct.push P Q ob arr, h.dom⟩

end Conjectures.Bsd.S3V5C07ProdAct
end
end
