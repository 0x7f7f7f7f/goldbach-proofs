import Conjectures.Bsd.S1P751XtrLiveScores.M02HxOps

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Original Depth-1 DP Spectral-Sum Graph (G_poly) in pure HXSysGlobal + EngineHxLaws,
   eliminating Writes O and IDC completely. Works over every AddCommGroup. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps
open scoped Classical

/-! ## 1. Quantitative `Ports` modularity and single-step spectral decomposition -/

namespace DpCore

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

section SpectralStep
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}

/-- Quantitative `Ports` splitting error of `Z` by `(A, A')`. -/
def portsLeak (Z A A' : V.Sub) : G.R :=
  subLeak Z ((Z ⊓ A) ⊔ (Z ⊓ A'))

/-- Quantitative complementarity error of `(A, A')`. -/
def compErr (A A' : V.Sub) : G.R :=
  (A ⊓ A').dim + (V.dim - (A ⊔ A').dim)

theorem portsLeak_nonneg (Z A A' : V.Sub) : 0 ≤ portsLeak Z A A' :=
  subLeak_nonneg _ _

theorem compErr_nonneg (A A' : V.Sub) : 0 ≤ compErr A A' := by
  exact add_nonneg (sub_dim_nonneg _) (sub_nonneg.mpr (sub_dim_le _))

theorem portsLeak_top (A A' : V.Sub) : portsLeak (⊤ : V.Sub) A A' = V.dim - (A ⊔ A').dim := by
  unfold portsLeak subLeak
  rw [top_inf_eq, top_inf_eq, top_inf_eq]
  rfl

/-- `Ports` is quantitatively closed under intersection `A ⊓ B` in any `HXSysGlobal`. -/
theorem portsLeak_inf_le (A B D D' : V.Sub) :
    portsLeak (A ⊓ B) D D' ≤ portsLeak A D D' + portsLeak B D D' + (D ⊓ D').dim := by
  let PA := (A ⊓ D) ⊔ (A ⊓ D')
  let PB := (B ⊓ D) ⊔ (B ⊓ D')
  let W := ((A ⊓ B) ⊓ D) ⊔ ((A ⊓ B) ⊓ D')
  have h1 : subLeak (A ⊓ B) (PA ⊓ PB) ≤ portsLeak A D D' + portsLeak B D D' :=
    subLeak_inf_le A B PA PB
  -- Bound `subLeak (PA ⊓ PB) W ≤ (D ⊓ D').dim` via `subLeak_le` on the 4-fold product!
  let Q4 := (V.prod V).prod (V.prod V)
  let sA1 : Hom Q4 V := (WireMap.fst V V).hom.comp (WireMap.fst (V.prod V) (V.prod V)).hom
  let sA2 : Hom Q4 V := (WireMap.snd V V).hom.comp (WireMap.fst (V.prod V) (V.prod V)).hom
  let sB1 : Hom Q4 V := (WireMap.fst V V).hom.comp (WireMap.snd (V.prod V) (V.prod V)).hom
  let sB2 : Hom Q4 V := (WireMap.snd V V).hom.comp (WireMap.snd (V.prod V) (V.prod V)).hom
  let f : Hom Q4 V := sA1 + sA2
  let g : Hom Q4 V := sA1 + (-sB1)
  let eqMap : Hom Q4 V := (sA1 + sA2) + (-(sB1 + sB2))
  let R : Q4.Sub :=
    sA1.preimage (A ⊓ D) ⊓ sA2.preimage (A ⊓ D') ⊓
    sB1.preimage (B ⊓ D) ⊓ sB2.preimage (B ⊓ D') ⊓ ker eqMap
  have happly_add {X Y : C.Obj} (h1 h2 : Hom X Y) {s : Obs G} (x : X.El s) :
      (h1 + h2) x = h1 x + h2 x := by
    change (WireMap.plus Y).hom (pairEl (h1 x) (h2 x)) = h1 x + h2 x
    obtain ⟨p, hp, hpe⟩ := view_exists (h1 x)
    obtain ⟨q, hq, hqe⟩ := view_exists (h2 x)
    rw [← hpe, ← hqe]
    change Y.view (C.act (Knobs.add Y.wire) (C.pairPin p q)) _ = Y.view (p + q) _
    exact view_eq_iff.mpr (by rw [Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin, sub_self]; exact (C.repr s Y.den).zero_mem)
  have happly_neg {X Y : C.Obj} (h1 : Hom X Y) {s : Obs G} (x : X.El s) :
      (-h1) x = -(h1 x) := by
    change (WireMap.opp Y).hom (h1 x) = -(h1 x)
    obtain ⟨p, hp, hpe⟩ := view_exists (h1 x)
    rw [← hpe]
    change Y.view (C.act (-Knobs.id Y.wire) p) _ = Y.view (-p) _
    exact view_eq_iff.mpr (by rw [C.act_neg_map, C.act_id, sub_self]; exact (C.repr s Y.den).zero_mem)
  have h2 : subLeak (PA ⊓ PB) W ≤ (D ⊓ D').dim := by
    rw [← subLeak_bot (D ⊓ D')]
    apply subLeak_le R f g
    · -- cover: PA ⊓ PB ≤ f.image R
      apply sub_le_iff_top.mpr
      intro x hx
      obtain ⟨hpa, hpb⟩ := Sub.mem_inf.mp hx
      obtain ⟨a1, ha1, a2, ha2, hsumA⟩ := sub_mem_sup.mp hpa
      obtain ⟨b1, hb1, b2, hb2, hsumB⟩ := sub_mem_sup.mp hpb
      let z : Q4.El ⊤ := pairEl (pairEl a1 a2) (pairEl b1 b2)
      have hz1 : sA1 z = a1 := by
        change (WireMap.fst V V).hom ((WireMap.fst (V.prod V) (V.prod V)).hom z) = a1
        rw [WireMap.fst_apply, WireMap.fst_apply, fst_pair, fst_pair]
      have hz2 : sA2 z = a2 := by
        change (WireMap.snd V V).hom ((WireMap.fst (V.prod V) (V.prod V)).hom z) = a2
        rw [WireMap.fst_apply, WireMap.snd_apply, fst_pair, snd_pair]
      have hz3 : sB1 z = b1 := by
        change (WireMap.fst V V).hom ((WireMap.snd (V.prod V) (V.prod V)).hom z) = b1
        rw [WireMap.snd_apply, WireMap.fst_apply, snd_pair, fst_pair]
      have hz4 : sB2 z = b2 := by
        change (WireMap.snd V V).hom ((WireMap.snd (V.prod V) (V.prod V)).hom z) = b2
        rw [WireMap.snd_apply, WireMap.snd_apply, snd_pair, snd_pair]
      refine (Hom.mem_image f R x).mpr ⟨z, ?_, ?_⟩
      · refine Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact (Hom.mem_preimage sA1 _ z).mpr (hz1.symm ▸ ha1)
        · exact (Hom.mem_preimage sA2 _ z).mpr (hz2.symm ▸ ha2)
        · exact (Hom.mem_preimage sB1 _ z).mpr (hz3.symm ▸ hb1)
        · exact (Hom.mem_preimage sB2 _ z).mpr (hz4.symm ▸ hb2)
        · rw [HomOps.mem_ker, happly_add, happly_neg, happly_add, happly_add, hz1, hz2, hz3, hz4, hsumA, hsumB]
          exact add_neg_cancel x
      · rw [happly_add, hz1, hz2, hsumA]
    · -- maps: g.image R ≤ D ⊓ D'
      apply (image_le_iff g).mpr
      apply sub_le_iff_top.mpr
      intro z hz
      obtain ⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, heq⟩ :=
        let h1 := Sub.mem_inf.mp hz
        let h2 := Sub.mem_inf.mp h1.1
        let h3 := Sub.mem_inf.mp h2.1
        let h4 := Sub.mem_inf.mp h3.1
        (⟨⟨⟨⟨h4.1, h4.2⟩, h3.2⟩, h2.2⟩, h1.2⟩ :
          ((((sA1.preimage (A ⊓ D)).contains z ∧ (sA2.preimage (A ⊓ D')).contains z) ∧
            (sB1.preimage (B ⊓ D)).contains z) ∧ (sB2.preimage (B ⊓ D')).contains z) ∧ (ker eqMap).contains z)
      have hA1 := (Sub.mem_inf.mp ((Hom.mem_preimage sA1 _ z).mp ha1)).2
      have hA2 := (Sub.mem_inf.mp ((Hom.mem_preimage sA2 _ z).mp ha2)).2
      have hB1 := (Sub.mem_inf.mp ((Hom.mem_preimage sB1 _ z).mp hb1)).2
      have hB2 := (Sub.mem_inf.mp ((Hom.mem_preimage sB2 _ z).mp hb2)).2
      have hke := (HomOps.mem_ker eqMap).mp heq
      rw [happly_add, happly_neg, happly_add, happly_add] at hke
      have hsum_eq : sA1 z + sA2 z = sB1 z + sB2 z := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hke)
      have hdiff_eq : sA1 z - sB1 z = sB2 z - sA2 z := by
        have h1 : sA1 z - sB1 z - (sB2 z - sA2 z) = (sA1 z + sA2 z) - (sB1 z + sB2 z) := by abel
        exact eq_of_sub_eq_zero (h1.trans (sub_eq_zero.mpr hsum_eq))
      have hsub_mem {U : V.Sub} {u v : V.El ⊤} (hu : U.contains u) (hv : U.contains v) :
          U.contains (u - v) := by
        obtain ⟨pu, hpu, rfl⟩ := hu
        obtain ⟨pv, hpv, rfl⟩ := hv
        exact ⟨pu - pv, (C.repr ⊤ U.zone).sub_mem hpu hpv, rfl⟩
      refine (Hom.mem_preimage g (D ⊓ D') z).mpr ?_
      rw [happly_add, happly_neg, ← sub_eq_add_neg]
      exact Sub.mem_inf.mpr ⟨hsub_mem hA1 hB1, hdiff_eq ▸ hsub_mem hB2 hA2⟩
    · -- wins: z ∈ R, g z = 0 → f z ∈ W
      intro z hz hg0
      have h0 : g z = 0 := sub_mem_bot.mp hg0
      rw [happly_add, happly_neg, ← sub_eq_add_neg, sub_eq_zero] at h0
      have h1 := Sub.mem_inf.mp hz
      have h2 := Sub.mem_inf.mp h1.1
      have h3 := Sub.mem_inf.mp h2.1
      have h4 := Sub.mem_inf.mp h3.1
      have ha1 := Sub.mem_inf.mp ((Hom.mem_preimage sA1 _ z).mp h4.1)
      have ha2 := Sub.mem_inf.mp ((Hom.mem_preimage sA2 _ z).mp h4.2)
      have hb1 := Sub.mem_inf.mp ((Hom.mem_preimage sB1 _ z).mp h3.2)
      have hb2 := Sub.mem_inf.mp ((Hom.mem_preimage sB2 _ z).mp h2.2)
      have hke := (HomOps.mem_ker eqMap).mp h1.2
      rw [happly_add, happly_neg, happly_add, happly_add] at hke
      have hsum_eq : sA1 z + sA2 z = sB1 z + sB2 z := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hke)
      have h2eq : sA2 z = sB2 z := by
        rw [h0] at hsum_eq
        exact add_left_cancel hsum_eq
      rw [happly_add]
      refine sub_mem_sup.mpr ⟨sA1 z, Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨ha1.1, h0 ▸ hb1.1⟩, ha1.2⟩,
        sA2 z, Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨ha2.1, h2eq ▸ hb2.1⟩, ha2.2⟩, rfl⟩
  exact (subLeak_triangle (A ⊓ B) (PA ⊓ PB) W).trans (by linarith [h1, h2])

/-- Modular lattice step: for `A_hi ≤ A_lo`, `Z ⊓ A_lo` splits into `(Z ⊓ A_hi) ⊔ (Z ⊓ (A_lo ⊓ A'_lo))`
    with leak at most `portsLeak Z A_hi A'_lo`. -/
theorem spectral_step_leak (Z A_lo A_hi A'_lo : V.Sub) (hle : A_hi ≤ A_lo) :
    subLeak (Z ⊓ A_lo) ((Z ⊓ A_hi) ⊔ (Z ⊓ (A_lo ⊓ A'_lo))) ≤ portsLeak Z A_hi A'_lo := by
  -- Modular identity in `V.Sub`: since `Z ⊓ A_hi ≤ A_lo`,
  -- `((Z ⊓ A_hi) ⊔ (Z ⊓ A'_lo)) ⊓ A_lo = (Z ⊓ A_hi) ⊔ (Z ⊓ (A_lo ⊓ A'_lo))`.
  have hmod : ((Z ⊓ A_hi) ⊔ (Z ⊓ A'_lo)) ⊓ A_lo = (Z ⊓ A_hi) ⊔ (Z ⊓ (A_lo ⊓ A'_lo)) := by
    apply le_antisymm
    · apply sub_le_iff_top.mpr
      intro x hx
      obtain ⟨hsup, hlo⟩ := Sub.mem_inf.mp hx
      obtain ⟨u, hu, v, hv, rfl⟩ := sub_mem_sup.mp hsup
      have hu_lo : A_lo.contains u := hle (Sub.mem_inf.mp hu).2
      have hv_lo : A_lo.contains v := by
        obtain ⟨pu, hpu, rfl⟩ := hu_lo
        obtain ⟨px, hpx, hxe⟩ := hlo
        -- u + v = x with u ∈ A_lo and x ∈ A_lo implies v = x - u ∈ A_lo
        obtain ⟨pv, hpv, rfl⟩ := view_exists v
        have hdiff : pu + pv - px ∈ C.repr ⊤ V.den := view_eq_iff.mp hxe
        have hpv_eq : pv = (px - pu) + (pu + pv - px) := by abel
        exact ⟨pv, hpv_eq ▸ (C.repr ⊤ A_lo.zone).add_mem
          ((C.repr ⊤ A_lo.zone).sub_mem hpx hpu) (A_lo.lo ⊤ hdiff), rfl⟩
      have hv' := Sub.mem_inf.mp hv
      exact sub_mem_sup.mpr ⟨u, hu, v, Sub.mem_inf.mpr ⟨hv'.1, Sub.mem_inf.mpr ⟨hv_lo, hv'.2⟩⟩, rfl⟩
    · exact sup_le (le_inf le_sup_left (inf_le_right.trans hle))
        (le_inf (inf_le_inf_left Z inf_le_right |>.trans le_sup_right) (inf_le_right.trans inf_le_left))
  unfold portsLeak
  rw [← hmod]
  simpa only [subLeak_self, add_zero] using subLeak_inf_le Z A_lo ((Z ⊓ A_hi) ⊔ (Z ⊓ A'_lo)) A_lo

/-- Single-slice dimension upper bound: `dim(A_lo ⊓ A'_lo) ≤ dim(A_lo) - dim(A_hi) + compErr A_hi A'_lo`. -/
theorem spectral_slice_dim_le (A_lo A_hi A'_lo : V.Sub) (hle : A_hi ≤ A_lo) :
    (A_lo ⊓ A'_lo).dim ≤ A_lo.dim - A_hi.dim + compErr A_hi A'_lo := by
  have h1 := sub_dim_inf_add_sup A_lo A'_lo
  have h2 := sub_dim_inf_add_sup A_hi A'_lo
  have h3 : (A_hi ⊔ A'_lo).dim ≤ (A_lo ⊔ A'_lo).dim := sub_dim_mono (sup_le_sup_right hle A'_lo)
  have h4 : (A_hi ⊔ A'_lo).dim ≤ V.dim := sub_dim_le _
  unfold compErr
  linarith

/-- Near-directness bound for any `Z : V.Sub` given a kernel bound on `E`. -/
theorem spectral_Z_sum_dim_le [EngineHxLaws C] {I : Obj.{0}} (sm : G.Small I)
    {E : I → V.Sub} (hE : LegalFam (fun i => (E i).zone)) (Z : V.Sub)
    {kerErr : G.R}
    (hker : (subPi sm (HXSysGlobal.Obj.legal_const V) E hE ⊓ ker (codiagHom sm V)).dim ≤ kerErr) :
    hsum (I := I) (fun i => (Z ⊓ E i).dim) ≤ Z.dim + kerErr := by
  have hZE : LegalFam (fun i => (Z ⊓ E i).zone) := by
    intro Q r
    have he := hE Q r
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun _ => Z.zone) (fun q => (E (ieval r q)).zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all Z.zone Q) he
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  have hr := dim_inf_ker_add_image (codiagHom sm V) (subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => Z ⊓ E i) hZE)
  rw [subPi_dim] at hr
  have him_le : ((codiagHom sm V).image (subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => Z ⊓ E i) hZE)).dim ≤ Z.dim := by
    exact sub_dim_mono (subJoin_le sm (fun _ => inf_le_left))
  have hpi_le : subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => Z ⊓ E i) hZE ≤
      subPi sm (HXSysGlobal.Obj.legal_const V) E hE := by
    apply Sub.cut5_zone_le.mp; apply subzone_top; intro x hx
    have hW : LegalFam (fun _ : I => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
    exact (C.repr_pi (s := ⊤) sm sm hW hE x).mpr fun i =>
      (Sub.cut5_zone_le.mpr inf_le_right) ⊤ (((C.repr_pi (s := ⊤) sm sm hW hZE x).mp hx) i)
  have hker_le : (subPi sm (HXSysGlobal.Obj.legal_const V) (fun i => Z ⊓ E i) hZE ⊓ ker (codiagHom sm V)).dim ≤ kerErr :=
    (sub_dim_mono (inf_le_inf_right _ hpi_le)).trans hker
  linarith

end SpectralStep

/-! ## 2. Step-by-step DP-Graph (`G_poly`) specification and exact algebraic consequences -/

section DpGraph
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]

/-- Input cut sequence on a single object `V`: `N` pairs of integer-indexed cut families
    `(A k, A' k)` bounded in `[-R, R]`. -/
structure CutSeq (V : C.Obj) (N : Hy ℕ) (R : Hy ℤ) where
  nnR : 0 ≤ R
  modN : G.Mod (hnatToReal N)
  modR : G.Mod (hintToReal R)
  A : HFin N → Hy ℤ → V.Sub
  A' : HFin N → Hy ℤ → V.Sub
  anti : ∀ k, Antitone (A k)
  anti' : ∀ k, Antitone (A' k)
  low : ∀ k t, t ≤ -R → A k t = ⊤
  high : ∀ k t, R < t → A k t = ⊥
  low' : ∀ k t, t ≤ -R → A' k t = ⊤
  high' : ∀ k t, R < t → A' k t = ⊥
  legalA : ∀ (P : Probe) (uk : P → HFin N) (ut : P → fixed ℤ),
    IsInternal (A := P.obj) uk → IsInternal (A := P.obj) ut →
    C.zoneSpace.plot (I := P) (fun p => Law.code (A (uk p) (ut p)).zone)
  legalA' : ∀ (P : Probe) (uk : P → HFin N) (ut : P → fixed ℤ),
    IsInternal (A := P.obj) uk → IsInternal (A := P.obj) ut →
    C.zoneSpace.plot (I := P) (fun p => Law.code (A' (uk p) (ut p)).zone)

namespace CutSeq
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ}

def M (_S : CutSeq V N R) : Hy ℤ := hnatToInt N * R

theorem nnM (S : CutSeq V N R) : 0 ≤ S.M := by
  unfold M
  obtain ⟨j, fN, fR, hN, hR⟩ := hy_pair_germ N R
  have hR0 : ∀ᶠ s in base j, 0 ≤ fR s := by
    have h := S.nnR
    rw [← hR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h
    exact (hyPred₂_iff (· ≤ ·)).mp h
  rw [← hN, ← hR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  change germ j (fun _ => (0 : ℤ)) ≤ hyMap₂ (fun a b : ℤ => a * b) (hyMap (fun n : ℕ => (n : ℤ)) _) _
  rw [hyMap_germ, hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hR0.mono fun s hs => Int.mul_nonneg (Int.natCast_nonneg _) hs)

theorem modM (S : CutSeq V N R) : G.Mod (hintToReal S.M) := by
  unfold M
  have hmul : hintToReal (hnatToInt N * R) = hnatToReal N * hintToReal R := by
    obtain ⟨j, fn, fr, rfl, rfl⟩ := hy_pair_germ N R
    simp only [hnatToInt, hintToReal, hnatToReal, hyMap_germ]
    change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (fun a b : ℤ => a * b) _ _) = hyMap₂ (fun a b : ℝ => a * b) _ _
    rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [hmul]
  exact mod_mul S.modN S.modR

/-- Swapped cut sequence `(A', A)`. -/
def swap (S : CutSeq V N R) : CutSeq V N R where
  nnR := S.nnR
  modN := S.modN
  modR := S.modR
  A := S.A'
  A' := S.A
  anti := S.anti'
  anti' := S.anti
  low := S.low'
  high := S.high'
  low' := S.low
  high' := S.high
  legalA := S.legalA'
  legalA' := S.legalA

/-- Spectral eigenspace `E(k, v) := A(k, v) ⊓ A'(k, -v)` at step `k` and value `v ∈ ZSeg (-R) R`. -/
def E (S : CutSeq V N R) (k : HFin N) (v : ZSeg (-R) R) : V.Sub :=
  S.A k (ZSeg.val v) ⊓ S.A' k (-ZSeg.val v)

theorem E_swap_eq (S : CutSeq V N R) (k : HFin N) (v v' : ZSeg (-R) R) (h : ZSeg.val v' = -ZSeg.val v) :
    S.swap.E k v' = S.E k v := by
  unfold E swap
  dsimp only
  rw [h, neg_neg, inf_comm]

theorem smV (S : CutSeq V N R) : G.Small (ZSeg (-R) R) :=
  zseg_small (by rw [int_neg]; exact mod_neg S.modR) S.modR

theorem smM (S : CutSeq V N R) : G.Small (ZSeg (-S.M) S.M) :=
  zseg_small (by rw [int_neg]; exact mod_neg S.modM) S.modM

theorem smN (S : CutSeq V N R) : G.Small (HFin N) :=
  ⟨(finite_fin N).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact S.modN⟩

theorem smN1 (S : CutSeq V N R) : G.Small (HFin (N + 1)) :=
  ⟨(finite_fin (N + 1)).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add S.modN (mod_one G)⟩

/-- Helper: `ZSeg.val` is internal as a map `ZSeg a b → fixed ℤ`. -/
theorem zsegVal_internal {a b : Hy ℤ} :
    IsInternal (A := ZSeg a b) (B := fixed ℤ) (fun i => ZSeg.val i) := by
  obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ a b
  have hlen : zsegLen a b = germ j (fun s => (fb s - fa s + 1).toNat) := by
    rw [← ha, ← hb, zsegLen, hyMap₂_germ]
  let f_arr : Arr (ZSeg a b) (fixed ℤ) :=
    pack (arrTok (fin_token hlen) (fixedTok ℤ j))
      (fun s (x : Fin ((fb s - fa s + 1).toNat)) => fa s + (x.val : ℤ))
  have hf_pay : payload f_arr =
      pay j (fun s (x : Fin ((fb s - fa s + 1).toNat)) => fa s + (x.val : ℤ)) := payPack _ _
  refine ⟨f_arr, funext fun i => ?_⟩
  obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
  have hv := valPay (reindexNat hlen r) hx.symm
  have hev := fixedPay (evalPay (fixedTok ℤ r.stage) (payAt hf_pay r) hx.symm)
  unfold ZSeg.val
  rw [hv, hev, hnatToInt, hyMap_germ, reindexGerm ha.symm r]
  change hyMap₂ (fun x y : ℤ => x + y) _ _ = _
  rw [hyMap₂_germ]

/-- Legality of `S.E k` as a family over `ZSeg (-R) R`. -/
theorem legal_E (S : CutSeq V N R) (k : HFin N) : LegalFam (fun v : ZSeg (-R) R => (S.E k v).zone) := by
  intro P u
  have hv : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => ZSeg.val (ieval u p)) :=
    internalComp zsegVal_internal ⟨u, rfl⟩
  have hnv : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => -ZSeg.val (ieval u p)) := by
    obtain ⟨w, hw⟩ := hv
    obtain ⟨j, ws, hws⟩ := exists_pay ((tok_payload w).trans
      (arrTok (obj_single_tok P.obj).choose_spec.choose_spec (fixedTok ℤ (obj_single_tok P.obj).choose)))
    have hP := atStage (obj_single_tok P.obj).choose_spec.choose_spec j
    let f_neg : Arr P.obj (fixed ℤ) := pack (arrTok hP (fixedTok ℤ j.stage)) (fun s a => -(ws s a))
    have hf_pay : payload f_neg = pay j.stage (fun s a => -(ws s a)) := payPack _ _
    refine ⟨f_neg, funext fun p => ?_⟩
    obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans hP)
    have e1 := fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hf_pay q) hps.symm)
    have e2 := fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hws.symm q) hps.symm)
    have hwp : ZSeg.val (ieval u p) = ieval w p := congrFun hw p
    rw [e1, hwp, e2]
    change hyMap (fun z : ℤ => -z) _ = _
    rw [hyMap_germ]
  have h1 := S.legalA P (fun _ => k) (fun p => ZSeg.val (ieval u p)) (internalConst P.obj k) hv
  have h2 := S.legalA' P (fun _ => k) (fun p => -ZSeg.val (ieval u p)) (internalConst P.obj k) hnv
  have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
    (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) h1 h2
  have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp
    ((κ.allArr _ _).legal_all _ P)
  exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc
    ((κ.allArr _ _).legal_all _ P)

/-- Total complementarity error at step `k` summed over `v ∈ ZSeg (-R) R`. -/
def stepCompErr (S : CutSeq V N R) (k : HFin N) : G.R :=
  hsum (I := ZSeg (-R) R) (fun v => compErr (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v)))

/-- Total `Ports` error of `Z` at step `k` summed over `v ∈ ZSeg (-R) R`. -/
def stepPortsErr (S : CutSeq V N R) (Z : V.Sub) (k : HFin N) : G.R :=
  hsum (I := ZSeg (-R) R) (fun v => portsLeak Z (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v)))

theorem legal_A_val_add_one (S : CutSeq V N R) :
    LegalFam (fun p : ProdObj (HFin N) (ZSeg (-R) R) => (S.A (left p) (ZSeg.val (right p) + 1)).zone) := by
  intro P u
  have hk : IsInternal (A := P.obj) (fun p => left (ieval u p)) := internalComp in_left ⟨u, rfl⟩
  have hv : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => ZSeg.val (right (ieval u p)) + 1) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
      (internalComp zsegVal_internal (internalComp in_right ⟨u, rfl⟩))
      (internalConst P.obj (B := fixed ℤ) 1)
  exact S.legalA P _ _ hk hv

theorem legal_A'_neg_val (S : CutSeq V N R) :
    LegalFam (fun p : ProdObj (HFin N) (ZSeg (-R) R) => (S.A' (left p) (-ZSeg.val (right p))).zone) := by
  intro P u
  have hk : IsInternal (A := P.obj) (fun p => left (ieval u p)) := internalComp in_left ⟨u, rfl⟩
  have hv0 := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
    (internalConst P.obj (B := fixed ℤ) 0)
    (internalComp zsegVal_internal (internalComp in_right ⟨u, rfl⟩))
  have hv : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => -ZSeg.val (right (ieval u p))) := by
    have heq : (fun p : P => hyMap₂ (fun a b : ℤ => a - b) (0 : Hy ℤ) (ZSeg.val (right (ieval u p)))) =
        fun p => -ZSeg.val (right (ieval u p)) := by
      funext p
      obtain ⟨j, f, hf⟩ := hy_single_germ (ZSeg.val (right (ieval u p)))
      rw [← hf, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm, hyMap₂_germ]
      change _ = hyMap (fun z : ℤ => -z) _
      rw [hyMap_germ]
      simp only [zero_sub]
    rwa [heq] at hv0
  exact S.legalA' P _ _ hk hv

theorem compErr_pair_approx (S : CutSeq V N R) :
    ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R))
      (fun p => compErr (S.A (left p) (ZSeg.val (right p) + 1)) (S.A' (left p) (-ZSeg.val (right p)))) u := by
  have hfn : HFinite (HFin N) := ⟨S.smN.1⟩
  have hfv : HFinite (ZSeg (-R) R) := ⟨S.smV.1⟩
  have smP : G.Small (ProdObj (HFin N) (ZSeg (-R) R)) :=
    ⟨(@finite_prod (HFin N) (ZSeg (-R) R) hfn hfv).out,
      by change G.Mod (hnatToReal (hcard _)); rw [card_prod, real_mul_nat]; exact mod_mul S.smN.2 S.smV.2⟩
  have h1 := approx_dim_of_legal (small_testable smP) (legalFam_inf_sub S.legal_A_val_add_one S.legal_A'_neg_val)
  have h2 := approx_sub (approx_const _ V.dim)
    (approx_dim_of_legal (small_testable smP) (legalFam_sup_sub S.legal_A_val_add_one S.legal_A'_neg_val))
  exact approx_add h1 h2

theorem compErr_V_approx (S : CutSeq V N R) (k : HFin N) :
    ∃ u, Approx (I := ZSeg (-R) R)
      (fun v => compErr (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v))) u := by
  obtain ⟨u, hu⟩ := approx_comp S.compErr_pair_approx (zip_internal (internalConst (ZSeg (-R) R) k) (internalId _))
  exact ⟨u, fun v => by simpa only [left_zip, right_zip] using hu v⟩

theorem stepCompErr_approx (S : CutSeq V N R) : ∃ u, Approx (I := HFin N) S.stepCompErr u := by
  obtain ⟨u, hu⟩ := approx_hsum S.smV S.compErr_pair_approx
  exact ⟨u, fun k => by simpa only [CutSeq.stepCompErr, left_zip, right_zip] using hu k⟩

theorem stepCompErr_nonneg (S : CutSeq V N R) (k : HFin N) : 0 ≤ S.stepCompErr k := by
  unfold stepCompErr; rw [← hsum_zero S.smV]
  exact hsum_le S.smV (approx_const _ 0) (S.compErr_V_approx k) fun _ => compErr_nonneg _ _

theorem portsLeak_pair_approx (S : CutSeq V N R) (Z : V.Sub) :
    ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R))
      (fun p => portsLeak Z (S.A (left p) (ZSeg.val (right p) + 1)) (S.A' (left p) (-ZSeg.val (right p)))) u := by
  have hfn : HFinite (HFin N) := ⟨S.smN.1⟩
  have hfv : HFinite (ZSeg (-R) R) := ⟨S.smV.1⟩
  have smP : G.Small (ProdObj (HFin N) (ZSeg (-R) R)) :=
    ⟨(@finite_prod (HFin N) (ZSeg (-R) R) hfn hfv).out,
      by change G.Mod (hnatToReal (hcard _)); rw [card_prod, real_mul_nat]; exact mod_mul S.smN.2 S.smV.2⟩
  have hZ := legalFam_const_sub (I := ProdObj (HFin N) (ZSeg (-R) R)) Z
  have hR := legalFam_sup_sub (legalFam_inf_sub hZ S.legal_A_val_add_one) (legalFam_inf_sub hZ S.legal_A'_neg_val)
  exact approx_subLeak_of_legal (small_testable smP) hZ hR

theorem portsLeak_V_approx (S : CutSeq V N R) (Z : V.Sub) (k : HFin N) :
    ∃ u, Approx (I := ZSeg (-R) R)
      (fun v => portsLeak Z (S.A k (ZSeg.val v + 1)) (S.A' k (-ZSeg.val v))) u := by
  obtain ⟨u, hu⟩ := approx_comp (S.portsLeak_pair_approx Z) (zip_internal (internalConst (ZSeg (-R) R) k) (internalId _))
  exact ⟨u, fun v => by simpa only [left_zip, right_zip] using hu v⟩

theorem stepPortsErr_approx (S : CutSeq V N R) (Z : V.Sub) : ∃ u, Approx (I := HFin N) (S.stepPortsErr Z) u := by
  obtain ⟨u, hu⟩ := approx_hsum S.smV (S.portsLeak_pair_approx Z)
  exact ⟨u, fun k => by simpa only [CutSeq.stepPortsErr, left_zip, right_zip] using hu k⟩

theorem stepPortsErr_nonneg (S : CutSeq V N R) (Z : V.Sub) (k : HFin N) : 0 ≤ S.stepPortsErr Z k := by
  unfold stepPortsErr; rw [← hsum_zero S.smV]
  exact hsum_le S.smV (approx_const _ 0) (S.portsLeak_V_approx Z k) fun _ => portsLeak_nonneg _ _ _

theorem stepPortsErr_top_le_compErr (S : CutSeq V N R) (k : HFin N) :
    S.stepPortsErr ⊤ k ≤ S.stepCompErr k := by
  unfold stepPortsErr stepCompErr
  refine hsum_le S.smV (S.portsLeak_V_approx ⊤ k) (S.compErr_V_approx k) fun v => ?_
  rw [portsLeak_top]; unfold compErr
  linarith [sub_dim_nonneg (S.A k (ZSeg.val v + 1) ⊓ S.A' k (-ZSeg.val v))]

theorem one_le_cardM (S : CutSeq V N R) : (1 : G.R) ≤ res G (hnatToReal (hcard (ZSeg (-S.M) S.M))) := by
  have hle : -S.M ≤ S.M := by
    have h := S.nnM
    obtain ⟨j, fM, hM⟩ := hy_single_germ S.M
    rw [← hM, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h
    have h0 := (hyPred₂_iff (· ≤ ·)).mp h
    rw [← hM]; change hyMap (fun a : ℤ => -a) _ ≤ _; rw [hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (h0.mono fun _ hs => by omega)
  rw [zseg_card_eq hle, int_neg, ← res_one]
  refine res_mono (mod_one G) (mod_add (mod_sub S.modM (mod_neg S.modM)) (mod_one G)) ?_
  have hnn : (0 : Hy ℝ) ≤ hintToReal S.M := by
    have h1 := S.nnM
    obtain ⟨j, fM, hM⟩ := hy_single_germ S.M
    rw [← hM, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h1
    rw [← hM, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm, hintToReal, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
  linarith

theorem exists_M_of_abs_le (S : CutSeq V N R) {z : Hy ℤ} (h : |z| ≤ S.M) :
    ∃ m : ZSeg (-S.M) S.M, ZSeg.val m = z := by
  have hhi : z ≤ S.M := le_sup_left.trans h
  have hneg : -z ≤ S.M := le_sup_right.trans h
  obtain ⟨j, fM, fz, hM, hz⟩ := hy_pair_germ S.M z
  have hhi' : ∀ᶠ s in base j, fz s ≤ fM s := by
    rw [← hM, ← hz] at hhi
    exact (hyPred₂_iff (· ≤ ·)).mp hhi
  have hlo' : ∀ᶠ s in base j, -fM s ≤ fz s := by
    rw [← hM, ← hz] at hneg
    change hyMap (fun a : ℤ => -a) _ ≤ _ at hneg
    rw [hyMap_germ] at hneg
    exact ((hyPred₂_iff (· ≤ ·)).mp hneg).mono fun _ hs => by omega
  have hlen : zsegLen (-S.M) S.M = germ j (fun s => max (fM s - (-fM s) + 1).toNat 1) := by
    rw [← hM, zsegLen]; change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr ((hlo'.and hhi').mono fun s ⟨h1, h2⟩ =>
      (Nat.max_eq_left (Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (by omega)]; omega))).symm)
  have hltM (s : Sample) (hc : -fM s ≤ fz s ∧ fz s ≤ fM s) :
      (fz s + fM s).toNat < (fM s - (-fM s) + 1).toNat :=
    Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
  let m : ZSeg (-S.M) S.M := pack (fin_token hlen) fun s =>
    if hc : -fM s ≤ fz s ∧ fz s ≤ fM s then
      ⟨(fz s + fM s).toNat, Nat.lt_of_lt_of_le (hltM s hc) (Nat.le_max_left _ _)⟩
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  have hm_pay : payload m = pay j (fun s =>
      if hc : -fM s ≤ fz s ∧ fz s ≤ fM s then
        (⟨(fz s + fM s).toNat, Nat.lt_of_lt_of_le (hltM s hc) (Nat.le_max_left _ _)⟩ : Fin (max (fM s - (-fM s) + 1).toNat 1))
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩) := payPack _ _
  refine ⟨m, ?_⟩
  have hv := valPay hlen hm_pay
  unfold ZSeg.val; rw [hv, hnatToInt, hyMap_germ, ← hM, ← hz]
  change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun a : ℤ => -a) _) _ = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr ((hlo'.and hhi').mono fun s ⟨h1, h2⟩ => by
    dsimp only; rw [dite_eq_left ⟨h1, h2⟩]; dsimp only
    rw [Int.toNat_of_nonneg (by omega)]; omega)

theorem exists_pred_V (S : CutSeq V N R) (w : ZSeg (-R) R) (hgt : -R < ZSeg.val w) :
    ∃ w1 : ZSeg (-R) R, ZSeg.val w1 = ZSeg.val w - 1 := by
  have hleR : -R ≤ R := by
    have h := S.nnR
    obtain ⟨j, fR, hR⟩ := hy_single_germ R
    rw [← hR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h
    have h0 := (hyPred₂_iff (· ≤ ·)).mp h
    rw [← hR]; change hyMap (fun a : ℤ => -a) _ ≤ _; rw [hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (h0.mono fun _ hs => by omega)
  have hhi0 : ZSeg.val w ≤ R := zseg_hi hleR w
  generalize hz_eq : ZSeg.val w = z at hgt hhi0
  clear hz_eq w
  obtain ⟨j, fR, fz, hR, hz⟩ := hy_pair_germ R z
  have hgt' : ∀ᶠ s in base j, -fR s < fz s := by
    rw [← hR, ← hz] at hgt
    change hyMap (fun a : ℤ => -a) _ < _ at hgt; rw [hyMap_germ] at hgt
    exact (hyPred₂_iff (· < ·)).mp hgt
  have hhi' : ∀ᶠ s in base j, fz s ≤ fR s := by
    rw [← hR, ← hz] at hhi0
    exact (hyPred₂_iff (· ≤ ·)).mp hhi0
  have hlen : zsegLen (-R) R = germ j (fun s => max (fR s - (-fR s) + 1).toNat 1) := by
    rw [← hR, zsegLen]; change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr ((hgt'.and hhi').mono fun s ⟨h1, h2⟩ =>
      (Nat.max_eq_left (Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (by omega)]; omega))).symm)
  have hltR (s : Sample) (hc : -fR s ≤ fz s - 1 ∧ fz s - 1 ≤ fR s) :
      (fz s - 1 + fR s).toNat < (fR s - (-fR s) + 1).toNat :=
    Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
  let w1 : ZSeg (-R) R := pack (fin_token hlen) fun s =>
    if hc : -fR s ≤ fz s - 1 ∧ fz s - 1 ≤ fR s then
      ⟨(fz s - 1 + fR s).toNat, Nat.lt_of_lt_of_le (hltR s hc) (Nat.le_max_left _ _)⟩
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  have hw1_pay : payload w1 = pay j (fun s =>
      if hc : -fR s ≤ fz s - 1 ∧ fz s - 1 ≤ fR s then
        (⟨(fz s - 1 + fR s).toNat, Nat.lt_of_lt_of_le (hltR s hc) (Nat.le_max_left _ _)⟩ : Fin (max (fR s - (-fR s) + 1).toNat 1))
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩) := payPack _ _
  refine ⟨w1, ?_⟩
  have hv := valPay hlen hw1_pay
  unfold ZSeg.val; rw [hv, hnatToInt, hyMap_germ, ← hR, ← hz, show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun a : ℤ => -a) _) _ = hyMap₂ (fun a b : ℤ => a - b) _ _
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
  exact germ_eq.mpr ((hgt'.and hhi').mono fun s ⟨h1, h2⟩ => by
    dsimp only; rw [dite_eq_left ⟨by omega, by omega⟩]; dsimp only
    rw [Int.toNat_of_nonneg (by omega)]; omega)

end CutSeq
end DpGraph
end DpCore

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
