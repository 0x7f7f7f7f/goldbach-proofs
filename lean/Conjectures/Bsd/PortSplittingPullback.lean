import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.ArrMetricLabel
import Conjectures.Bsd.PortSplittingPullback.Rank

-- OpenAI math 25d68c071b48, RADCOM C08/Split/Subgroup, Apache-2.0.
-- We recover the two coupled factors directly from the splitting.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.RadcomMegaC07C08
open MeasureTheory Set PullbackTensor
open scoped Classical ENNReal

variable {R α β γ : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem evMapPb (L : Label R α) {f : α → β} (hf : Measurable f)
    {t : Set β} (ht : MeasurableSet t) : (L.map f).event t = L.event (f ⁻¹' t) := by
  simp [Label.map,hf,Label.mapMeasurable,Label.ofEvent,ht]

private theorem mm (L : Label R α) {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) := by
  apply Label.ext
  intro s hs
  rw [evMapPb _ hg hs,evMapPb _ hf (hg hs),evMapPb _ (hg.comp hf) hs,preimage_comp]

private theorem lm (L : Label R α) {f : α → β} (hf : Measurable f) :
    (L.map f).law = L.law.map f := by
  unfold Label.map
  rw [dif_pos hf]
  rfl

private theorem mc (L : Label R α) {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    (eq : ∀ᵐ x ∂L.law, f x = g x) : L.map f = L.map g := by
  have sub {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event s * L.event t = L.event s ↔ L.law (s \ t) = 0 := by
    rw [L.law_apply (hs.diff ht),Set.diff_eq,L.event_inter hs ht.compl,
      L.event_compl ht,mul_sub,mul_one,ENNReal.ofReal_eq_zero,rr,dist_le_zero,sub_eq_zero,eq_comm]
  apply Label.ext
  intro t ht
  rw [evMapPb _ hf ht,evMapPb _ hg ht]
  have h : (f ⁻¹' t) =ᵐ[L.law] (g ⁻¹' t) := eq.mono fun x hx => by simp [hx]
  rw [ae_eq_set,← sub (hf ht) (hg ht),← sub (hg ht) (hf ht)] at h
  rw [← h.1,← L.event_inter (hf ht) (hg ht),inter_comm,L.event_inter (hg ht) (hf ht),h.2]

private theorem mi (L : Label R α) : L.map id = L := by
  apply Label.ext
  intro s hs
  rw [evMapPb _ measurable_id hs,preimage_id]

private theorem pairlaw {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] {X : C.Ob} {K : Type} [MeasurableSpace K] [Nonempty K]
    (U : Label X.End K) (P : Label (X * X).End (K × K))
    (h1 : P.map Prod.fst = U.tensorRight X) (h2 : P.map Prod.snd = U.tensorLeft X) :
    U.law.prod U.law = P.law := by
  letI : IsFiniteMeasure U.law := ⟨by
    rw [U.law_apply MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.prod_eq
  intro s t hs ht
  rw [P.law_apply (hs.prod ht), U.law_apply hs, U.law_apply ht]
  have h : s ×ˢ t = (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) := rfl
  rw [h,P.event_inter (measurable_fst hs) (measurable_snd ht), ← evMapPb P measurable_fst hs,
    ← evMapPb P measurable_snd ht,h1,h2,er,el,rrlr,ENNReal.ofReal_mul (rr_nonneg _)]

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.PortSplittingPullback : (by
  classical
  exact ∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete], ∀ (G K : Type) [Group G] [Group K] [MeasurableSpace G] [MeasurableSpace K] [MeasurableMul₂ G] [MeasurableMul₂ K] [MeasurableInv G] [MeasurableInv K] [StandardBorelSpace G] [StandardBorelSpace K] (f : G →* K), MeasurableEmbedding f → ∀ (X : C.Ob), 0 < X.rk → ∀ L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G, (∃ U : Conjectures.Bsd.RadcomMegaC07C08.Label X.End K, (L.map f).Splits U) → ∃ V : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G, L.Splits V) := by
  classical
  rintro C _ _ _ _ _ _ G K _ _ _ _ _ _ _ _ _ _ f hf X hX L ⟨U,J,h1,h2,h3⟩
  change J.map Prod.fst = U.tensorRight X at h1
  change J.map Prod.snd = L.map f at h2
  let pair : K × K → K × K := fun z => (z.1,z.1 * z.2)
  have mp : Measurable pair := measurable_fst.prodMk (measurable_fst.mul measurable_snd)
  let P := J.map pair
  have p1 : P.map Prod.fst = U.tensorRight X := (mm J measurable_fst mp).trans h1
  have p2 : P.map Prod.snd = U.tensorLeft X := (mm J measurable_snd mp).trans h3
  let r : K × K → K := fun z => z.1⁻¹ * z.2
  have mr : Measurable r := measurable_fst.inv.mul measurable_snd
  have pr : P.map r = L.map f := by
    unfold P
    rw [mm J mr mp,show r ∘ pair = Prod.snd from funext (fun z => inv_mul_cancel_left z.1 z.2)]
    exact h2
  letI : IsFiniteMeasure U.law := ⟨by
    rw [U.law_apply MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩
  have prod := pairlaw U P p1 p2
  have ran : ∀ᵐ z ∂U.law.prod U.law, ∃ y, f y = r z := by
    rw [prod, ← ae_map_iff mr.aemeasurable hf.measurableSet_range, ← lm P mr, pr,
      lm L hf.measurable, ae_map_iff hf.measurable.aemeasurable hf.measurableSet_range]
    exact Filter.Eventually.of_forall (fun x => Set.mem_range_self x)
  haveI : (ae U.law).NeBot := ae_neBot.mpr (Measure.measure_univ_ne_zero.mp (by
    rw [U.law_apply MeasurableSet.univ,U.event_univ,rrend,Ob.Hom.arr_one,Ob.len_id]
    exact (ENNReal.ofReal_pos.mpr hX).ne'))
  obtain ⟨a,ha⟩ := (Measure.ae_ae_of_ae_prod ran).exists
  obtain ⟨g,mg,ig⟩ := hf.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let d : K → G := fun z => g (a⁻¹ * z)
  have md : Measurable d := mg.comp (measurable_const.mul measurable_id')
  have hd : ∀ᵐ z ∂U.law, f (d z) = a⁻¹ * z := by
    filter_upwards [ha] with z hz
    obtain ⟨x,hx : f x = a⁻¹ * z⟩ := hz
    change f (g (a⁻¹ * z)) = a⁻¹ * z
    rw [← hx,show g (f x) = x from congrFun ig x]
  let k : K × K → G := fun z => (d z.1)⁻¹ * d z.2
  have mk : Measurable k := (md.comp measurable_fst).inv.mul (md.comp measurable_snd)
  have hk : (P.map k).map f = L.map f := by
    rw [mm _ hf.measurable mk, ← pr]
    apply mc P (hf.measurable.comp mk) mr
    rw [← prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_snd.ae hd] with z hz ht
    change f ((d z.1)⁻¹ * d z.2) = z.1⁻¹ * z.2
    rw [map_mul,map_inv,hz,ht]
    simp [mul_assoc]
  have hk' : P.map k = L := by
    have t := congrArg (fun Q : Label (X * X).End K => Q.map g) hk
    change ((P.map k).map f).map g = (L.map f).map g at t
    rw [mm _ mg hf.measurable,mm _ mg hf.measurable,ig,mi,mi] at t
    exact t
  let F : K × K → G × G := fun z => (d z.1,k z)
  have mF : Measurable F := (md.comp measurable_fst).prodMk mk
  refine ⟨U.map d,P.map F,?_,?_,?_⟩
  · unfold Label.fst
    rw [mm _ measurable_fst mF]
    change P.map (d ∘ Prod.fst) = _
    rw [← mm P md measurable_fst,p1]
    apply Label.ext
    intro s hs
    rw [evMapPb _ md hs, er, er, evMapPb _ md hs]
  · unfold Label.snd
    rw [mm _ measurable_snd mF]
    exact hk'
  · rw [mm _ (g := fun z : G × G => z.1 * z.2) (measurable_fst.mul measurable_snd) mF]
    have hh : (fun z : G × G => z.1 * z.2) ∘ F = d ∘ Prod.snd :=
      funext fun z => mul_inv_cancel_left (d z.1) (d z.2)
    rw [hh,← mm P md measurable_snd,p2]
    apply Label.ext
    intro s hs
    rw [evMapPb _ md hs, el, el, evMapPb _ md hs]
