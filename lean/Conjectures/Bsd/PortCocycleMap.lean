import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.ArrMetricLabel
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore

/- SPDX-License-Identifier: Apache-2.0
   Based on OpenAI contributors, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Label and C08/Split/Subgroup, via the ported sheet definitions.
   The joint-label argument follows ClosureLabelTriangleApi. -/

noncomputable section
namespace BsdCocyclePush
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08
open MeasureTheory Set
open scoped Classical ENNReal

section
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem picked {p : Label R α → Prop} {ne : Nontrivial R → Nonempty α}
    (h : ∃ J, p J) : p (Label.pick p ne) := by
  rw [Label.pick, dif_pos h]
  exact h.choose_spec

theorem extend (φ : R →+* S) (c : ℝ) (hc : 0 ≤ c) (hr : ∀ x, rr (φ x) = c * rr x)
    (L : Label R α) : ∃ J : Label S α, ∀ s, J.event s = φ (L.event s) := by
  let e := fun s => φ (L.event s)
  have h1 : e univ = 1 := by simp only [e, L.event_univ, map_one]
  have h2 : ∀ {s}, MeasurableSet s → e sᶜ = 1 - e s := by
    intro s hs
    simp only [e, L.event_compl hs, map_sub, map_one]
  have h3 : ∀ {s t}, MeasurableSet s → MeasurableSet t → e (s ∩ t) = e s * e t := by
    intro s t hs ht
    simp only [e, L.event_inter hs ht, map_mul]
  have h4 : ∀ {s}, MeasurableSet s →
      (ENNReal.ofReal c • L.law) s = ENNReal.ofReal (rr (e s)) := by
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, L.law_apply hs]
    simp only [e, hr, ENNReal.ofReal_mul hc]
  refine ⟨Label.ofEvent e (ENNReal.ofReal c • L.law) h1 h2 h3 h4, fun s => ?_⟩
  change (if MeasurableSet s then e s else 0) = φ (L.event s)
  by_cases hs : MeasurableSet s
  · rw [if_pos hs] <;> rfl
  · rw [if_neg hs, L.event_nonmeas hs, map_zero]

theorem ev (L : Label R α) {f : α → β} (hf : Measurable f) {s : Set β}
    (hs : MeasurableSet s) : (L.map f).event s = L.event (f ⁻¹' s) := by
  rw [Label.map, dif_pos hf]
  simp only [Label.mapMeasurable, Label.ofEvent, if_pos hs]

theorem compose (L : Label R α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (L.map f).map g = L.map (g ∘ f) := by
  refine Label.ext fun s hs => ?_
  rw [ev _ hg hs, ev _ hf (hg hs), ev _ (hg.comp hf) hs, Set.preimage_comp]

theorem prod {G K : Type} [Group G] [Group K] [MeasurableSpace G] [MeasurableSpace K]
    [MeasurableMul₂ G] [MeasurableMul₂ K] (f : G →* K) (hf : Measurable f)
    {L M N : Label R G} (h : Label.IsProd L M N) :
    Label.IsProd (L.map f) (M.map f) (N.map f) := by
  obtain ⟨J, h₁, h₂, h₃⟩ := h
  let F : G × G → K × K := fun p => (f p.1, f p.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  refine ⟨J.map F, ?_, ?_, ?_⟩
  · rw [← h₁]
    unfold Label.fst
    rw [compose J hF measurable_fst, compose J measurable_fst hf] <;> rfl
  · rw [← h₂]
    unfold Label.snd
    rw [compose J hF measurable_snd, compose J measurable_snd hf] <;> rfl
  · rw [← h₃, compose J hF measurable_mul, compose J measurable_mul hf]
    exact congrArg J.map (funext fun p : G × G => (map_mul f p.1 p.2).symm)

end

section
variable {C : Sheet} [C.Length] [C.Ranked]
  {X Y : C.Ob} {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  [Nonempty α] [Nonempty β]

theorem rank (p : X.End) : rr p = len p.arr := by
  have hp := p.par (0 : X.End)
  change (dist p.arr.graph (0 : X.End).arr.graph / 2 +
    if p.arr.Par (0 : X.End).arr then (0 : ℝ) else 1) = _
  rw [if_pos hp, add_zero, Arr.dist_graph hp, ← Ob.Hom.arr_sub, sub_zero]
  ring

theorem rehostSelf (L : Label X.End α) : L.rehost X = L := by
  have h : L.Same (L.rehost X) := by
    unfold Label.rehost
    exact picked (p := fun J : Label X.End α => L.Same J) ⟨L, rfl, fun _ => rfl⟩
  exact Label.ext fun s _ => Ob.Hom.ext (h.proj_eq s).symm

theorem rehostMap (L : Label X.End α) {f : α → β} (hf : Measurable f) (h : X = Y) :
    (L.map f).rehost Y = (L.rehost Y).map f := by
  subst Y
  rw [rehostSelf, rehostSelf]

def conjugate (u : X.End) (hu : u * u = 1) : X.End →+* X.End where
  toFun p := u * p * u
  map_zero' := by simp
  map_one' := by simp [hu]
  map_add' p q := by rw [mul_add, add_mul]
  map_mul' p q := by
    have e : ∀ x, u * (u * x) = x := fun x => by rw [← mul_assoc, hu, one_mul]
    simp only [mul_assoc, e]

theorem conjRank (u : X.End) (hu : u * u = 1) (p : X.End) :
    rr (conjugate u hu p) = 1 * rr p := by
  have h : ∀ q : X.End, rr (u * q * u) ≤ rr q := by
    intro q
    rw [rank, rank, Ob.Hom.arr_mul, Ob.Hom.arr_mul]
    exact (Arr.len_comp_le_left _ _).trans (Arr.len_comp_le_right _ _)
  rw [one_mul]
  refine le_antisymm (h p) ?_
  have e : u * (u * p * u) * u = p := by
    rw [← mul_assoc u (u * p) u, ← mul_assoc u u p, hu, one_mul,
        mul_assoc p u u, hu, mul_one]
  exact (congrArg rr e).symm.le.trans (h _)

theorem pushEvent (L : Label X.End α) (u : X.End) (hu : u * u = 1) (s : Set α) :
    (L.push X u.arr).event s = u * L.event s * u := by
  have h : L.Intertwines (L.push X u.arr) u.arr := by
    unfold Label.push
    refine picked (p := fun J => L.Intertwines J u.arr) ?_
    obtain ⟨J,hJ⟩ := extend (conjugate u hu) 1 zero_le_one (conjRank u hu) L
    refine ⟨J, u.on, fun t => ?_⟩
    change (u * L.event t).arr = (J.event t * u).arr
    rw [hJ]
    change (u * L.event t).arr = (u * L.event t * u * u).arr
    rw [mul_assoc (u * L.event t), hu, mul_one]
  have e : u * L.event s = (L.push X u.arr).event s * u := Ob.Hom.ext (h.comm s)
  rw [e, mul_assoc, hu, mul_one]

theorem pushMap (L : Label X.End α) {f : α → β} (hf : Measurable f)
    (u : X.End) (hu : u * u = 1) :
    (L.map f).push X u.arr = (L.push X u.arr).map f := by
  refine Label.ext fun s hs => ?_
  rw [pushEvent _ u hu, ev _ hf hs, ev _ hf hs, pushEvent _ u hu]

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

def right (X Y : C.Ob) : X.End →+* (X*Y).End where
  toFun p := ⟨p.arr * Y.id, p.on.mul (show Arr.On Y.id Y Y from ⟨rfl,rfl⟩)⟩
  map_zero' := Ob.Hom.ext (Arr.zero_mul_arr X X Y.id)
  map_one' := Ob.Hom.ext (Ob.id_mul X Y).symm
  map_add' p q := Ob.Hom.ext (Arr.add_mul_arr (p.par q) Y.id)
  map_mul' p q := Ob.Hom.ext (Arr.comp_mul_id (q.on.tgt.trans p.on.src.symm) Y)

def left (X Y : C.Ob) : X.End →+* (Y*X).End where
  toFun p := ⟨Y.id * p.arr, (show Arr.On Y.id Y Y from ⟨rfl,rfl⟩).mul p.on⟩
  map_zero' := Ob.Hom.ext (Arr.mul_zero_arr Y.id X X)
  map_one' := Ob.Hom.ext (Ob.id_mul Y X).symm
  map_add' p q := Ob.Hom.ext (Arr.mul_add_arr Y.id (p.par q))
  map_mul' p q := Ob.Hom.ext (Arr.id_mul_comp Y (q.on.tgt.trans p.on.src.symm))

theorem rightEvent (L : Label X.End α) (Y : C.Ob) (s : Set α) :
    (L.tensorRight Y).event s = right X Y (L.event s) := by
  have hc : 0 ≤ Y.rk := by
    have h := rr_nonneg (1 : Y.End)
    rwa [rank, Ob.Hom.arr_one, Ob.len_id] at h
  have hr : ∀ p, rr (right X Y p) = Y.rk * rr p := by
    intro p
    rw [rank, rank]
    change len (p.arr * Y.id) = _
    rw [Arr.len_mul, Ob.len_id, mul_comm]
  have h : ∀ t, (L.tensorRight Y).proj t = L.proj t * Y.id := by
    unfold Label.tensorRight
    refine picked (p := fun J : Label (X*Y).End α => ∀ t, J.proj t = L.proj t * Y.id) ?_
    obtain ⟨J, hJ⟩ := extend (right X Y) _ hc hr L
    exact ⟨J, fun t => congrArg Ob.Hom.arr (hJ t)⟩
  exact Ob.Hom.ext (h s)

theorem leftEvent (L : Label X.End α) (Y : C.Ob) (s : Set α) :
    (L.tensorLeft Y).event s = left X Y (L.event s) := by
  have hc : 0 ≤ Y.rk := by
    have h := rr_nonneg (1 : Y.End)
    rwa [rank, Ob.Hom.arr_one, Ob.len_id] at h
  have hr : ∀ p, rr (left X Y p) = Y.rk * rr p := by
    intro p
    rw [rank, rank]
    change len (Y.id * p.arr) = _
    rw [Arr.len_mul, Ob.len_id]
  have h : ∀ t, (L.tensorLeft Y).proj t = Y.id * L.proj t := by
    unfold Label.tensorLeft
    refine picked (p := fun J : Label (Y*X).End α => ∀ t, J.proj t = Y.id * L.proj t) ?_
    obtain ⟨J, hJ⟩ := extend (left X Y) _ hc hr L
    exact ⟨J, fun t => congrArg Ob.Hom.arr (hJ t)⟩
  exact Ob.Hom.ext (h s)

theorem rightMap (L : Label X.End α) (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.map f).tensorRight Y = (L.tensorRight Y).map f := by
  refine Label.ext fun s hs => ?_
  rw [rightEvent, ev _ hf hs, ev _ hf hs, rightEvent]

theorem leftMap (L : Label X.End α) (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.map f).tensorLeft Y = (L.tensorLeft Y).map f := by
  refine Label.ext fun s hs => ?_
  rw [leftEvent, ev _ hf hs, ev _ hf hs, leftEvent]

def swapper (X : C.Ob) : (X * X * X).End :=
  ⟨X.id * X.swap X, by
    rw [mul_assoc]
    exact (show Arr.On X.id X X from ⟨rfl,rfl⟩).mul (Ob.swap_on X X)⟩

theorem swapper_sq (X : C.Ob) : swapper X * swapper X = 1 := by
  apply Ob.Hom.ext
  change (X.id * X.swap X).comp (X.id * X.swap X) = (X * X * X).id
  rw [← Arr.id_mul_comp X ((Ob.swap_on X X).tgt.trans (Ob.swap_on X X).src.symm),
      Ob.swap_swap, ← Ob.id_mul, mul_assoc]

theorem insertMap (L : Label (X * X).End α) {f : α → β} (hf : Measurable f) :
    (L.map f).insertFactor X = (L.insertFactor X).map f := by
  unfold Label.insertFactor
  rw [rightMap L X hf]
  exact pushMap (L.tensorRight X) hf (swapper X) (swapper_sq X)

end
end BsdCocyclePush

open BsdCocyclePush Conjectures.Bsd.RadcomMegaC07C08

set_option maxHeartbeats 3000000 in
theorem Conjectures.Bsd.PortCocycleMap : (by
  classical
  exact ∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete], ∀ (G K : Type) [Group G] [Group K] [MeasurableSpace G] [MeasurableSpace K] [MeasurableMul₂ G] [MeasurableMul₂ K] [MeasurableInv G] [MeasurableInv K] [StandardBorelSpace G] [StandardBorelSpace K] (f : G →* K), MeasurableEmbedding f → ∀ (X : C.Ob), 0 < X.rk → ∀ L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G, L.IsCocycle → (L.map f).IsCocycle) := by
  intro C _ _ _ _ _ _ G K _ _ _ _ _ _ _ _ _ _ f hf X _ L hL
  unfold Label.IsCocycle Label.Triangle at hL ⊢
  rw [rightMap L X hf.measurable, leftMap L X hf.measurable,
      rehostMap _ hf.measurable (mul_assoc X X X).symm, insertMap L hf.measurable]
  exact BsdCocyclePush.prod f hf.measurable hL
