import Conjectures.Bsd.PortNeutralUnitary.A30

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C06.Label.Post.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
open scoped RankedRing symmDiff
namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
section Relation
variable [RankedRing R] [RankedRing S]

lemma exists_related (L : Label R α) (p : R → S → Prop)
    (one : p 1 1)
    (sub : ∀ ⦃x y x' y'⦄, p x y → p x' y' → p (x - x') (y - y'))
    (mul : ∀ ⦃x y x' y'⦄, p x y → p x' y' → p (x * x') (y * y'))
    (cont : ∀ x : ℕ → R, ∀ y : ℕ → S, (∀ i, p (x i) (y i)) →
      Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 0))
    (exists_event : ∀ s, ∃ y, p (L.event s) y) :
    ∃ M : Label S α, ∀ s, p (L.event s) (M.event s) := by
  have uniq {x y y'} (h : p x y) (h' : p x y') : y = y' := by
    have h0 : p 0 (y - y') := by simpa only [sub_self] using sub h h'
    exact sub_eq_zero.mp <| tendsto_nhds_unique tendsto_const_nhds
      (cont (fun _ ↦ 0) (fun _ ↦ y - y') (fun _ ↦ h0) tendsto_const_nhds)
  choose e he using exists_event
  have h : ∃ M : Label S α, ∀ s, MeasurableSet s → M.event s = e s := by
    refine exists_of_event e (uniq (he _) ?_) (fun hs ↦ uniq (he _) ?_)
      (fun hs ht ↦ uniq (he _) ?_) ?_
    · rwa [L.event_univ]
    · rw [L.event_compl hs]; exact sub one (he _)
    · rw [L.event_inter hs ht]; exact mul (he _) (he _)
    · intro s hs ha h0
      apply cont _ _ (fun i ↦ he (s i))
      simpa only [h0, event_empty] using L.tendsto_event_iInter hs ha
  obtain ⟨M,hM⟩ := h
  refine ⟨M, fun s ↦ ?_⟩
  by_cases hs : MeasurableSet s
  · rw [hM s hs]; exact he s
  rw [L.event_nonmeas hs, M.event_nonmeas hs]
  simpa only [sub_self] using sub one one

omit [RankedRing R] [RankedRing S] in
lemma cont_related_of_rr {p : R → S → Prop}
    (c : ℝ) (h : ∀ x y, p x y → rr y ≤ c * rr x)
    (x : ℕ → R) (y : ℕ → S) (hp : ∀ i, p (x i) (y i)) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hb := hx.const_mul c
  rw [mul_zero] at hb
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ h _ _ (hp i)) hb
end Relation
section Law
variable {L : Label R α} {M : Label S α}

lemma law_eq_of_rr (h : ∀ s, rr (L.event s) = rr (M.event s)) : L.law = M.law :=
  Measure.ext fun s hs ↦ by rw [L.law_apply hs, M.law_apply hs, h]

lemma law_le_of_rr (h : ∀ s, rr (L.event s) ≤ rr (M.event s)) : L.law ≤ M.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs]
  exact ENNReal.ofReal_le_ofReal (h _)

lemma law_smul_of_rr (c : ℝ) (h : ∀ s, rr (L.event s) = c * rr (M.event s)) :
    L.law = ENNReal.ofReal c • M.law :=
  Measure.ext fun s hs ↦ by
    rw [L.law_apply hs, Measure.smul_apply, M.law_apply hs,
      h, ENNReal.ofReal_mul' (rr_nonneg _), smul_eq_mul]

lemma law_ac_of_event (h : ∀ s, M.event s = 0 → L.event s = 0) :
    L.law ≪ M.law := by
  exact .mk fun s hs h0 ↦ (L.event_eq_zero hs).mp (h s ((M.event_eq_zero hs).mpr h0))
end Law
variable (L : Label R α)
section Subring

def toSubring (A : Subring R) (h : ∀ s, L.event s ∈ A) : Label A α where
  event s := ⟨_, h s⟩
  law := L.law
  event_univ := Subtype.ext L.event_univ
  event_compl hs := Subtype.ext (L.event_compl hs)
  event_inter hs ht := Subtype.ext (L.event_inter hs ht)
  event_nonmeas hs := Subtype.ext (L.event_nonmeas hs)
  law_apply hs := L.law_apply hs

@[simp] lemma event_toSubring (A : Subring R) (h) (s) :
    ((L.toSubring A h).event s : R) = L.event s := rfl

@[simp] lemma law_toSubring (A : Subring R) (h) :
    (L.toSubring A h).law = L.law := rfl
end Subring
variable {f : R →+* S}

lemma post_eq {L : Label R α} {M : Label S α} (h : ∀ s, M.event s = f (L.event s)) :
    L.post f = M := by
  have h' : ∀ s, (L.post f).event s = f (L.event s) :=
    pick_spec (p := fun N ↦ ∀ s, N.event s = f (L.event s)) ⟨M, h⟩
  exact ext fun s _ ↦ (h' s).trans (h s).symm

@[simp] lemma post_toSubring (A : Subring R) (h) :
    (L.toSubring A h).post A.subtype = L := post_eq fun _ ↦ rfl

@[simp] lemma post_id : L.post (.id R) = L := post_eq fun _ ↦ rfl

lemma post_const (x : α) (f : R →+* S) : (const R x).post f = const S x :=
  post_eq fun s ↦ by
    by_cases hs : MeasurableSet s
    · rw [event_const _ hs, event_const _ hs]; split <;> simp
    · rw [event_nonmeas _ hs, event_nonmeas _ hs, map_zero]
variable [RankedRing R] [RankedRing S]

lemma event_post (hf : Continuous f) :
    ∀ s, (L.post f).event s = f (L.event s) := by
  apply pick_spec (p := fun N ↦ ∀ s, N.event s = f (L.event s))
  refine L.exists_related (fun x y ↦ y = f x) (map_one f).symm
    (by rintro _ _ _ _ rfl rfl; rw [map_sub])
    (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ (fun s ↦ ⟨_, rfl⟩)
  intro x y h hx
  have hz := (hf.tendsto _).comp hx
  rw [map_zero] at hz
  exact hz.congr (fun i ↦ (h i).symm)

lemma post_map (hf : Continuous f) {g : α → β} (hg : Measurable g) :
    (L.map g).post f = (L.post f).map g :=
  ext fun s hs ↦ by rw [event_post _ hf, event_map _ hg hs, event_map _ hg hs, event_post _ hf]

lemma post_post {T : Type*} [Ring T] [MetricSpace T] [RankedRing T]
    (hf : Continuous f) {g : S →+* T} (hg : Continuous g) :
    (L.post f).post g = L.post (g.comp f) :=
  (post_eq fun _ ↦ by rw [event_post _ hg, event_post _ hf]; rfl).symm

lemma Commutes.post {L : Label R α} {M : Label R β} (h : L.Commutes M) (hf : Continuous f) :
    (L.post f).Commutes (M.post f) :=
  fun s t ↦ by rw [event_post _ hf, event_post _ hf]; exact (h s t).map f

lemma post_injective (hf : Continuous f) (hinj : Function.Injective f) :
    Function.Injective (fun L : Label R α ↦ L.post f) :=
  fun L M (h : L.post f = M.post f) ↦ ext fun s _ ↦ hinj (by rw [← L.event_post hf, ← M.event_post hf, h])

lemma law_post_ac (hf : Continuous f) : (L.post f).law ≪ L.law :=
  law_ac_of_event fun _ h ↦ by rw [event_post _ hf, h, map_zero]

lemma law_post_ac' (hf : Continuous f) (hinj : Function.Injective f) :
    L.law ≪ (L.post f).law :=
  law_ac_of_event fun _ h ↦ hinj (by rw [map_zero, ← event_post _ hf]; exact h)

lemma law_post (hf : Isometry f) : (L.post f).law = L.law :=
  law_eq_of_rr fun s ↦ by
    rw [event_post _ hf.continuous]
    simpa [rr] using hf.dist_eq (L.event s) 0

lemma exists_post (M : Label S α) (hf : Isometry f)
    (h : ∀ s, M.event s ∈ range f) : ∃ L : Label R α, L.post f = M := by
  have h' : ∃ L : Label R α, ∀ s, f (L.event s) = M.event s := by
    refine M.exists_related (fun x y ↦ f y = x) (map_one f)
      (by rintro _ _ _ _ rfl rfl; rw [map_sub])
      (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ h
    refine cont_related_of_rr (p := fun x y ↦ f y = x) 1 ?_
    rintro _ y rfl
    rw [one_mul]
    simpa [rr] using (hf.dist_eq y 0).ge
  obtain ⟨L,hL⟩ := h'
  exact ⟨L, post_eq fun s ↦ (hL s).symm⟩

lemma fst_post (J : Label R (α × β)) (hf : Continuous f) :
    (J.post f).fst = J.fst.post f := (J.post_map hf measurable_fst).symm

lemma snd_post (J : Label R (α × β)) (hf : Continuous f) :
    (J.post f).snd = J.snd.post f := (J.post_map hf measurable_snd).symm

lemma coord_post {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (J : Label R (∀ i, X i)) (hf : Continuous f) (i) :
    (J.post f).coord i = (J.coord i).post f :=
  (J.post_map hf (measurable_pi_apply i)).symm
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.ArrContTensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Topology
variable {C : Sheet} [C.Length] {X Y Z : C.Ob} {U V : C.Cut} {f g f' g' : C.Arr}
variable [C.Tensor] [C.Rectangle] [C.ProductLength]
namespace Arr

lemma dist_mul_right (p : f.Par f') (g : C.Arr) :
    dist (f*g) (f'*g) = dist f f' * len g := by
  have p' : (f*g).Par (f'*g) := by simp [p.src,p.tgt]
  rw [dist_eq p', dist_eq p, ← sub_mul_arr p, len_mul]

lemma dist_mul_left (f : C.Arr) (q : g.Par g') :
    dist (f*g) (f*g') = len f * dist g g' := by
  have q' : (f*g).Par (f*g') := by simp [q.src,q.tgt]
  rw [dist_eq q', dist_eq q, ← mul_sub_arr f q, len_mul]

lemma dist_mul_le (p : f.Par f') (q : g.Par g') :
    dist (f*g) (f'*g') ≤ dist f f' * len g + len f' * dist g g' := by
  rw [← dist_mul_right p, ← dist_mul_left _ q]
  exact dist_triangle ..

instance : ContinuousMul C.Arr where
  continuous_mul := by
    refine continuous_of_dist_bound
      (fun x y ↦ dist y.1 x.1 * len y.2 + len x.1 * dist y.2 x.2)
      (fun _ => ((continuous_fst.dist continuous_const).mul (continuous_len.comp continuous_snd)).add
        (continuous_const.mul (continuous_snd.dist continuous_const))) (by simp) (fun x ↦ ?_)
    filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
      (continuous_snd.tendsto x).eventually (eventually_par _)] with _ p q using dist_mul_le p q
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C06.Label.Cylinder.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Sheet.Ob
open Arr
variable {C : Sheet} [C.Tensor]

def whiskerEndRight (X Y : C.Ob) : X.End →+* (X * Y).End where
  toFun f := ⟨f.arr * Y.id, f.on.mul ⟨rfl,rfl⟩⟩
  map_one' := Hom.ext (id_mul ..).symm
  map_mul' f g := Hom.ext (comp_mul_id (by simp) _)
  map_zero' := Hom.ext (zero_mul_arr ..)
  map_add' f g := Hom.ext (add_mul_arr (f.par g) _)

@[simp] lemma arr_whiskerEndRight (X Y : C.Ob) (f : X.End) :
    (X.whiskerEndRight Y f).arr = f.arr * Y.id := rfl

def whiskerEndLeft (X Y : C.Ob) : X.End →+* (Y * X).End where
  toFun f := ⟨Y.id * f.arr, On.mul ⟨rfl,rfl⟩ f.on⟩
  map_one' := Hom.ext (id_mul ..).symm
  map_mul' f g := Hom.ext (id_mul_comp _ (by simp))
  map_zero' := Hom.ext (mul_zero_arr ..)
  map_add' f g := Hom.ext (mul_add_arr _ (f.par g))

@[simp] lemma arr_whiskerEndLeft (X Y : C.Ob) (f : X.End) :
    (X.whiskerEndLeft Y f).arr = Y.id * f.arr := rfl
variable [C.Rectangle] [C.Length] [C.ProductLength]

lemma continuous_whiskerEndRight (X Y : C.Ob) :
    Continuous (X.whiskerEndRight Y) :=
  Hom.isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (Hom.continuous_arr.mul continuous_const)

lemma continuous_whiskerEndLeft (X Y : C.Ob) :
    Continuous (X.whiskerEndLeft Y) :=
  Hom.isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (continuous_const.mul Hom.continuous_arr)
end Sheet.Ob
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
  {X Y Z W : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  (L : Label X.End α)

@[simp] lemma proj_tensorRight (Y : C.Ob) :
    ∀ s, (L.tensorRight Y).proj s = L.proj s * Y.id := by
  refine pick_spec (p := fun M ↦ ∀ s, M.proj s = L.proj s * Y.id)
    ⟨L.post (X.whiskerEndRight Y), fun s ↦ ?_⟩
  rw [proj, L.event_post (Ob.continuous_whiskerEndRight _ _)]
  rfl

@[simp] lemma cut_tensorRight (Y : C.Ob) (s) :
    (L.tensorRight Y).cut s = L.cut s * Y.full := by
  rw [cut, proj_tensorRight, Arr.im_mul]
  simp

lemma tensorRight_eq_post (Y : C.Ob) :
    L.tensorRight Y = L.post (X.whiskerEndRight Y) :=
  (post_eq fun s ↦ Ob.Hom.ext (L.proj_tensorRight Y s)).symm

@[simp] lemma proj_tensorLeft (Y : C.Ob) :
    ∀ s, (L.tensorLeft Y).proj s = Y.id * L.proj s := by
  refine pick_spec (p := fun M ↦ ∀ s, M.proj s = Y.id * L.proj s)
    ⟨L.post (X.whiskerEndLeft Y), fun s ↦ ?_⟩
  rw [proj, L.event_post (Ob.continuous_whiskerEndLeft _ _)]
  rfl

@[simp] lemma cut_tensorLeft (Y : C.Ob) (s) :
    (L.tensorLeft Y).cut s = Y.full * L.cut s := by
  rw [cut, proj_tensorLeft, Arr.im_mul]
  simp

lemma tensorLeft_eq_post (Y : C.Ob) :
    L.tensorLeft Y = L.post (X.whiskerEndLeft Y) :=
  (post_eq fun s ↦ Ob.Hom.ext (L.proj_tensorLeft Y s)).symm

lemma law_tensorRight (Y : C.Ob) :
    (L.tensorRight Y).law = ENNReal.ofReal Y.rk • L.law :=
  law_smul_of_rr _ (fun s ↦ by simp [rr_event, Arr.len_mul, mul_comm])

lemma ae_tensorRight (Y : C.Ob) :
    ae (L.tensorRight Y).law ≤ ae L.law := by
  rw [tensorRight_eq_post]
  exact (L.law_post_ac (Ob.continuous_whiskerEndRight _ _)).ae_le

lemma map_tensorRight [Nonempty β] (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.tensorRight Y).map f = (L.map f).tensorRight Y := by
  rw [tensorRight_eq_post, tensorRight_eq_post,
    post_map _ (Ob.continuous_whiskerEndRight _ _) hf]

lemma const_tensorRight (X Y : C.Ob) (x : α) :
    (const X.End x).tensorRight Y = const (X * Y).End x := by
  rw [tensorRight_eq_post, post_const]

lemma law_tensorLeft (Y : C.Ob) :
    (L.tensorLeft Y).law = ENNReal.ofReal Y.rk • L.law :=
  law_smul_of_rr _ (fun s ↦ by simp [rr_event, Arr.len_mul])

lemma ae_tensorLeft (Y : C.Ob) :
    ae (L.tensorLeft Y).law ≤ ae L.law := by
  rw [tensorLeft_eq_post]
  exact (L.law_post_ac (Ob.continuous_whiskerEndLeft _ _)).ae_le

lemma map_tensorLeft [Nonempty β] (Y : C.Ob) {f : α → β} (hf : Measurable f) :
    (L.tensorLeft Y).map f = (L.map f).tensorLeft Y := by
  rw [tensorLeft_eq_post, tensorLeft_eq_post,
    post_map _ (Ob.continuous_whiskerEndLeft _ _) hf]

lemma const_tensorLeft (X Y : C.Ob) (x : α) :
    (const X.End x).tensorLeft Y = const (Y * X).End x := by
  rw [tensorLeft_eq_post, post_const]
variable {L} {f g : C.Arr} {U V : C.Cut}
open Arr

lemma Commutes.tensorRight [Nonempty β] {M : Label X.End β}
    (h : L.Commutes M) (Y : C.Ob) :
    (L.tensorRight Y).Commutes (M.tensorRight Y) := by
  rw [tensorRight_eq_post, tensorRight_eq_post]
  exact h.post (Ob.continuous_whiskerEndRight _ _)

lemma Intertwines.tensorRight {M : Label Z.End α} (h : L.Intertwines M f)
    (hg : (Sheet.Arr.On g Y W)) :
    (L.tensorRight Y).Intertwines (M.tensorRight W) (f * g) := by
  have hf := h.on
  refine ⟨hf.mul hg, fun s ↦ ?_⟩
  rw [Label.projDesk, Label.projDesk, proj_tensorRight, proj_tensorRight, ← comp_mul_comp (by exact Eq.trans (tgt_proj L s) (Eq.symm (on_iff.mp hf).left)) (by exact Eq.trans (Ob.tgt_id Y) (Eq.symm (on_iff.mp hg).left)),
    ← comp_mul_comp (by exact Eq.trans (on_iff.mp hf).right (Eq.symm (src_proj M s))) (by exact Eq.trans (on_iff.mp hg).right (Eq.symm (Ob.src_id W))), h.commP]
  simp [← hg.src, ← hg.tgt]

lemma Stable.tensorRight (h : L.Stable U) (k : V ≤ Y.full) :
    (L.tensorRight Y).Stable (U * V) := by
  refine ⟨Cut.mul_le_full h.le_full k, fun s ↦ ?_⟩
  rw [proj_tensorRight, map_mul_cut, Ob.map_id, inf_of_le_left k]
  · exact mul_le_mul' (h.map_le s) le_rfl
  · rw [src_proj]; exact h.le_full
  · exact k

lemma Commutes.tensorLeft [Nonempty β] {M : Label X.End β}
    (h : L.Commutes M) (Y : C.Ob) :
    (L.tensorLeft Y).Commutes (M.tensorLeft Y) := by
  rw [tensorLeft_eq_post, tensorLeft_eq_post]
  exact h.post (Ob.continuous_whiskerEndLeft _ _)

lemma Intertwines.tensorLeft {M : Label Z.End α} (h : L.Intertwines M f)
    (hg : (Sheet.Arr.On g Y W)) :
    (L.tensorLeft Y).Intertwines (M.tensorLeft W) (g * f) := by
  have hf := h.on
  refine ⟨hg.mul hf, fun s ↦ ?_⟩
  rw [Label.projDesk, Label.projDesk, proj_tensorLeft, proj_tensorLeft, ← comp_mul_comp (by exact Eq.trans (Ob.tgt_id Y) (Eq.symm (on_iff.mp hg).left)) (by exact Eq.trans (tgt_proj L s) (Eq.symm (on_iff.mp hf).left)),
    ← comp_mul_comp (by exact Eq.trans (on_iff.mp hg).right (Eq.symm (Ob.src_id W))) (by exact Eq.trans (on_iff.mp hf).right (Eq.symm (src_proj M s))), h.commP]
  simp [← hg.src, ← hg.tgt]

lemma Stable.tensorLeft (h : L.Stable U) (k : V ≤ Y.full) :
    (L.tensorLeft Y).Stable (V * U) := by
  refine ⟨Cut.mul_le_full k h.le_full, fun s ↦ ?_⟩
  rw [proj_tensorLeft, map_mul_cut, Ob.map_id, inf_of_le_left k]
  · exact mul_le_mul' le_rfl (h.map_le s)
  · exact k
  · rw [src_proj]; exact h.le_full
variable (L)

lemma commutes_cylinders [Nonempty β] (M : Label Y.End β) :
    (L.tensorRight Y).Commutes (M.tensorLeft X) := by
  refine (commutes_iff _ _).mpr fun s t ↦ ?_
  rw [proj_tensorRight, proj_tensorLeft, ← comp_mul_comp (by exact Eq.trans (Ob.tgt_id X) (Eq.symm (src_proj L s))) (by exact Eq.trans (tgt_proj M t) (Eq.symm (Ob.src_id Y))),
    ← comp_mul_comp (by exact Eq.trans (tgt_proj L s) (Eq.symm (Ob.src_id X))) (by exact Eq.trans (Ob.tgt_id Y) (Eq.symm (src_proj M t)))]
  simp

lemma tensorRight_one : (L.tensorRight 1).Same L :=
  Same.mk' fun s _ ↦ by rw [proj_tensorRight, Ob.id_one, mul_one]

lemma tensorLeft_one : (L.tensorLeft 1).Same L :=
  Same.mk' fun s _ ↦ by rw [proj_tensorLeft, Ob.id_one, one_mul]

lemma tensorRight_mul (Y Z : C.Ob) :
    ((L.tensorRight Y).tensorRight Z).Same (L.tensorRight (Y * Z)) :=
  Same.mk' fun s _ ↦ by simp [Ob.id_mul, mul_assoc]

lemma tensorLeft_mul (Y Z : C.Ob) :
    ((L.tensorLeft Z).tensorLeft Y).Same (L.tensorLeft (Y * Z)) :=
  Same.mk' fun s _ ↦ by simp [Ob.id_mul, mul_assoc]

lemma tensorLeft_tensorRight (Y Z : C.Ob) :
    ((L.tensorLeft Y).tensorRight Z).Same ((L.tensorRight Z).tensorLeft Y) :=
  Same.mk' fun s _ ↦ by simp [mul_assoc]

lemma swap_tensorRight (Y : C.Ob) :
    (L.tensorRight Y).Intertwines (L.tensorLeft Y) (X.swap Y) :=
  ⟨Ob.swap_on _ _, fun s ↦ by
    rw [Label.projDesk, Label.projDesk, proj_tensorRight, proj_tensorLeft]
    exact Ob.swap_nat_on (L.on_proj _) (by exact on_iff.mpr ⟨Ob.src_id Y, Ob.tgt_id Y⟩)⟩

lemma swap_tensorLeft (Y : C.Ob) :
    (L.tensorLeft Y).Intertwines (L.tensorRight Y) (Y.swap X) :=
  ⟨Ob.swap_on _ _, fun s ↦ by
    rw [Label.projDesk, Label.projDesk, proj_tensorRight, proj_tensorLeft]
    exact Ob.swap_nat_on (by exact on_iff.mpr ⟨Ob.src_id Y, Ob.tgt_id Y⟩) (L.on_proj _)⟩

lemma tensor_same_apart (h : X.Apart Y) :
    (L.tensorRight Y).Same (L.tensorLeft Y) := by
  refine Same.mk' fun s _ ↦ ?_
  have hc := (L.swap_tensorRight Y).commP s
  rw [h.swap] at hc
  rwa [id_comp (by exact tgt_proj (L.tensorRight Y) s), comp_id (by simp [h.eq])] at hc
variable {L}

lemma tensorRight_injective (hy : Y.rk ≠ 0) :
    Function.Injective (fun L : Label X.End α ↦ L.tensorRight Y) := by
  intro L M h
  apply ext_proj'
  intro s
  have hh : L.proj s * Y.id = M.proj s * Y.id := by
    rw [← proj_tensorRight, ← proj_tensorRight]
    exact congrArg (fun J ↦ J.proj s) h
  have p : (L.proj s).Par (M.proj s) := by exact par_iff.mpr ⟨Eq.trans (src_proj L s) (Eq.symm (src_proj M s)), Eq.trans (tgt_proj L s) (Eq.symm (tgt_proj M s))⟩
  have := dist_eq_zero.mpr hh
  rw [Arr.dist_mul_right p] at this
  simpa [hy] using this

lemma tensorLeft_injective (hy : Y.rk ≠ 0) :
    Function.Injective (fun L : Label X.End α ↦ L.tensorLeft Y) := by
  intro L M h
  apply ext_proj'
  intro s
  have hh : Y.id * L.proj s = Y.id * M.proj s := by
    rw [← proj_tensorLeft, ← proj_tensorLeft]
    exact congrArg (fun J ↦ J.proj s) h
  have p : (L.proj s).Par (M.proj s) := by exact par_iff.mpr ⟨Eq.trans (src_proj L s) (Eq.symm (src_proj M s)), Eq.trans (tgt_proj L s) (Eq.symm (tgt_proj M s))⟩
  have := dist_eq_zero.mpr hh
  rw [Arr.dist_mul_left _ p] at this
  simpa [hy] using this
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Label.Restrict.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (L : Label X.End α)
variable {L} {M : Label Y.End α} {N : Label Z.End α}
  {f g : C.Arr} {U V : C.Cut}

lemma exists_pull (L : Label X.End α) (hf : (Sheet.Arr.On f Y X)) (m : f.Mono)
    (h : L.Stable f.im) :
    ∃ M : Label Y.End α, M.Intertwines L f := by
  let p (a : X.End) (b : Y.End) := (Sheet.Arr.comp f b.arr) = (Sheet.Arr.comp a.arr f)
  suffices ∃ M : Label Y.End α, ∀ s, p (L.event s) (M.event s) from
    this.imp fun _ h ↦ ⟨hf, h⟩
  refine L.exists_related p (comm_arr_one hf)
    (fun _ _ _ _ ↦ comm_arr_sub) (fun _ _ _ _ ↦ comm_arr_mul)
    (cont_related_of_rr (p := p) 1 ?_) ?_
  · intro a b he
    unfold p at he
    rw [one_mul, Ob.Hom.rr_eq, Ob.Hom.rr_eq,
      ← m.len_comp (f := b.arr) (by simp [hf.src]), he]
    exact Arr.len_comp_le_left _ _
  · intro s
    refine ⟨⟨((Sheet.Arr.comp (L.proj s) f)).into f, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_into ((L.proj s).comp f) f) (Eq.trans (Arr.src_comp (L.proj s) f) (Arr.on_iff.mp hf).left), Eq.trans (Arr.tgt_into ((L.proj s).comp f) f) (Arr.on_iff.mp hf).left⟩⟩, ?_⟩
    exact Arr.comp_into m (by exact Eq.trans (Eq.trans (Arr.tgt_comp (L.proj s) f) (tgt_proj L s)) (Eq.symm (Arr.on_iff.mp hf).right)) (by rw [Arr.im_comp]; exact h.map_le _)

lemma exists_push (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (e : f.Epi)
    (h : L.Stable f.ker) :
    ∃ M : Label Y.End α, L.Intertwines M f := by
  let p (a : X.End) (b : Y.End) := (Sheet.Arr.comp f a.arr) = (Sheet.Arr.comp b.arr f)
  suffices ∃ M : Label Y.End α, ∀ s, p (L.event s) (M.event s) from
    this.imp fun _ h ↦ ⟨hf, h⟩
  refine L.exists_related p (comm_arr_one hf)
    (fun _ _ _ _ ↦ comm_arr_sub) (fun _ _ _ _ ↦ comm_arr_mul)
    (cont_related_of_rr (p := p) 1 ?_) ?_
  · intro a b he
    unfold p at he
    rw [one_mul, Ob.Hom.rr_eq, Ob.Hom.rr_eq,
      ← e.len_comp (g := b.arr) (by simp [hf.tgt]), ← he]
    exact Arr.len_comp_le_right _ _
  · intro s
    refine ⟨⟨((Sheet.Arr.comp f (L.proj s))).outOf f, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf (f.comp (L.proj s)) f) (Arr.on_iff.mp hf).right, Eq.trans (Arr.tgt_outOf (f.comp (L.proj s)) f) (Eq.trans (Arr.tgt_comp f (L.proj s)) (Arr.on_iff.mp hf).right)⟩⟩, ?_⟩
    have hk : f.ker ≤ ((Sheet.Arr.comp f (L.proj s))).ker := by
      rw [Arr.ker_comp (by exact Eq.trans (tgt_proj L s) (Eq.symm (Arr.on_iff.mp hf).left))]
      exact (Arr.map_le_iff_le_comap (by exact le_trans (Arr.ker_le_full f) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (L.proj s).src.full) (Arr.on_iff.mp hf).left) (congrArg (fun x => X.full ≤ x.full) (src_proj L s))) (le_refl X.full)))).mp (h.map_le _)
    exact (Arr.outOf_comp e (by exact Eq.trans (Eq.trans (Arr.src_comp f (L.proj s)) (src_proj L s)) (Eq.symm (Arr.on_iff.mp hf).left)) hk).symm
variable [Nonempty α]

lemma Stable.pull (h : L.Stable f.im) (hf : (Sheet.Arr.On f Y X)) (m : f.Mono) :
    (L.pull Y f).Intertwines L f :=
  pick_spec (p := fun M ↦ M.Intertwines L f) (L.exists_pull hf m h)

lemma Stable.push (h : L.Stable f.ker) (hf : (Sheet.Arr.On f X Y)) (e : f.Epi) :
    L.Intertwines (L.push Y f) f :=
  pick_spec (p := fun M ↦ L.Intertwines M f) (L.exists_push hf e h)

lemma Intertwines.pull_eq (h : M.Intertwines L f) (m : f.Mono) :
    L.pull Y f = M :=
  (h.stable_im.pull h.on m).eq_src m h

lemma Intertwines.push_eq (h : L.Intertwines M f) (e : f.Epi) :
    L.push Y f = M :=
  (h.stable_ker.push h.on e).eq_tgt e h

lemma cut_pull (h : L.Stable f.im) (hf : (Sheet.Arr.On f Y X)) (m : f.Mono) (s) :
    (L.pull Y f).cut s = f.comap (L.cut s) := ((h.pull hf m).comap_cut_mono m s).symm

lemma cut_push (h : L.Stable f.ker) (hf : (Sheet.Arr.On f X Y)) (e : f.Epi) (s) :
    (L.push Y f).cut s = f.map (L.cut s) := ((h.push hf e).map_cut_epi e s).symm

@[simp] lemma pull_id (L : Label X.End α) : L.pull X X.id = L :=
  L.intertwines_id.pull_eq (by exact Arr.Iso.mono (Ob.iso_id X))

@[simp] lemma push_id (L : Label X.End α) : L.push X X.id = L :=
  L.intertwines_id.push_eq (by exact Arr.Iso.epi (Ob.iso_id X))

lemma push_iso (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) :
    L.Intertwines (L.push Y f) f :=
  Stable.push (by rw [hi.mono]; exact L.stable_bot) hf hi.epi

lemma cut_push_iso (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) (s) :
    (L.push Y f).cut s = f.map (L.cut s) :=
  ((L.push_iso hf hi).map_cut_epi hi.epi s).symm

omit [Nonempty α] in
lemma Intertwines.proj_eq (h : L.Intertwines M f) (hi : f.Iso) (s) :
    M.proj s = (Sheet.Arr.comp f ((Sheet.Arr.comp (L.proj s) f.inv))) := by
  rw [← Arr.comp_assoc, h.commP, Arr.comp_assoc, hi.comp_inv, h.on.tgt]
  simp

lemma proj_push_iso (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) (s) :
    (L.push Y f).proj s = (Sheet.Arr.comp f ((Sheet.Arr.comp (L.proj s) f.inv))) :=
  (L.push_iso hf hi).proj_eq hi s

lemma law_push_iso (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) :
    (L.push Y f).law = L.law := ((L.push_iso hf hi).law_eq hi).symm

lemma map_push_iso [Nonempty β] (L : Label X.End α) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso)
    {k : α → β} (hk : Measurable k) :
    (L.push Y f).map k = (L.map k).push Y f :=
  (((L.push_iso hf hi).map hk).push_eq hi.epi).symm
section Sub
variable [C.Reg]

lemma Stable.incl (h : L.Stable U) : (L.sub U).Intertwines L (X.incl U) :=
  Stable.pull (by rwa [Ob.im_incl h.le_full]) (by exact Arr.on_iff.mpr ⟨Ob.src_incl X U, Ob.tgt_incl X U⟩) (by exact Ob.mono_incl X U)

lemma proj_sub (h : L.Stable U) (s) :
    (L.sub U).proj s = (L.proj s).subMap U U := by
  apply (X.mono_incl U).cancel (by exact Eq.trans (tgt_proj (L.sub U) s) (Eq.symm (Ob.src_incl X U))) (by exact Eq.trans (Eq.trans (Arr.tgt_subMap (L.proj s) U U) (congrArg (fun x => x.sub U) (tgt_proj L s))) (Eq.symm (Ob.src_incl X U)))
  rw [h.incl.commP]
  simpa only [src_proj,tgt_proj] using (Arr.incl_subMap (h.map_le s)).symm

lemma cut_sub (h : L.Stable U) (s) :
    (L.sub U).cut s = (X.incl U).comap (L.cut s) :=
  (h.incl.comap_cut_mono (by exact Ob.mono_incl X U) s).symm

lemma map_cut_sub (h : L.Stable U) (s) :
    (X.incl U).map ((L.sub U).cut s) = U ⊓ L.cut s := by
  rw [h.incl.map_cut, Ob.im_incl h.le_full]

lemma law_sub_real (h : L.Stable U) {s} (hs : MeasurableSet s) :
    (L.sub U).law.real s = len (U ⊓ L.cut s) := by
  simpa only [Ob.im_incl h.le_full, len_cut, len_proj _ hs] using
    (h.incl.len_inf_cut (by exact Ob.mono_incl X U) s).symm

lemma law_sub_le (h : L.Stable U) : (L.sub U).law ≤ L.law := h.incl.law_le (by exact Ob.mono_incl X U)

omit [C.Reg] [Nonempty α] in
lemma Intertwines.law_restrict (h : L.Intertwines M f) (m : f.Mono)
    {s} (hs : MeasurableSet s) (hi : f.im = M.cut s) :
    L.law = M.law.restrict s := by
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, inter_comm, L.law_apply ht, M.law_apply (hs.inter ht),
    rr_event, rr_event, ← len_cut, ← len_cut, M.cut_inter hs ht, ← hi, h.len_inf_cut m]

lemma law_sub_cut (L : Label X.End α) {s} (hs : MeasurableSet s) :
    (L.sub (L.cut s)).law = L.law.restrict s :=
  (L.stable_cut s).incl.law_restrict (by exact Ob.mono_incl X (L.cut s)) hs (Ob.im_incl (by exact cut_le_full L s))

lemma map_sub [Nonempty β] (h : L.Stable U) {k : α → β} (hk : Measurable k) :
    (L.sub U).map k = (L.map k).sub U :=
  ((h.incl.map hk).pull_eq (by exact Ob.mono_incl X U)).symm

lemma Intertwines.sub (h : L.Intertwines M f)
    (hU : L.Stable U) (hV : M.Stable V) (huv : f.map U ≤ V) :
    (L.sub U).Intertwines (M.sub V) (f.subMap U V) := by
  have hf := h.on
  apply hV.incl.cancel_mono (by exact Ob.mono_incl Y V) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_subMap f U V) (congrArg (fun x => x.sub U) (Arr.on_iff.mp hf).left), Eq.trans (Arr.tgt_subMap f U V) (congrArg (fun x => x.sub V) (Arr.on_iff.mp hf).right)⟩)
  have he := Arr.incl_subMap huv
  rw [hf.src,hf.tgt] at he
  rw [he]
  exact h.comp hU.incl
end Sub
section Quot
variable [C.Coker]

lemma Stable.proj (h : L.Stable U) : L.Intertwines (L.quot U) (X.proj U) :=
  Stable.push (by rwa [Ob.ker_proj h.le_full]) (by exact Arr.on_iff.mpr ⟨Ob.src_proj X U, Ob.tgt_proj X U⟩) (by exact Ob.epi_proj X U)

lemma proj_quot (h : L.Stable U) (s) :
    (L.quot U).proj s = (L.proj s).quotMap U U := by
  apply (X.epi_proj U).cancel (by exact Eq.trans (Ob.tgt_proj X U) (Eq.symm (src_proj (L.quot U) s))) (by exact Eq.trans (Ob.tgt_proj X U) (Eq.symm (Eq.trans (Arr.src_quotMap (L.proj s) U U) (congrArg (fun x => x.quot U) (src_proj L s)))))
  rw [← h.proj.commP]
  simpa only [src_proj,tgt_proj] using (Arr.quotMap_proj (h.map_le s)).symm

lemma cut_quot (h : L.Stable U) (s) :
    (L.quot U).cut s = (X.proj U).map (L.cut s) :=
  (h.proj.map_cut_epi (by exact Ob.epi_proj X U) s).symm

lemma law_quot_le (h : L.Stable U) : (L.quot U).law ≤ L.law := h.proj.law_ge (by exact Ob.epi_proj X U)

lemma map_quot [Nonempty β] (h : L.Stable U) {k : α → β} (hk : Measurable k) :
    (L.quot U).map k = (L.map k).quot U :=
  ((h.proj.map hk).push_eq (by exact Ob.epi_proj X U)).symm

lemma Intertwines.quot (h : L.Intertwines M f)
    (hU : L.Stable U) (hV : M.Stable V) (huv : f.map U ≤ V) :
    (L.quot U).Intertwines (M.quot V) (f.quotMap U V) := by
  have hf := h.on
  apply hU.proj.cancel_epi (by exact Ob.epi_proj X U) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_quotMap f U V) (congrArg (fun x => x.quot U) (Arr.on_iff.mp hf).left), Eq.trans (Arr.tgt_quotMap f U V) (congrArg (fun x => x.quot V) (Arr.on_iff.mp hf).right)⟩)
  have he := Arr.quotMap_proj huv
  rw [hf.src,hf.tgt] at he
  rw [he]
  exact hV.proj.comp h
end Quot

lemma law_sub_add_quot [C.Reg] [C.Coker] (h : L.Stable U) :
    (L.sub U).law + (L.quot U).law = L.law :=
  (h.incl.law_add h.proj (by exact Ob.mono_incl X U) (by exact Ob.epi_proj X U)
    (by rw [Ob.im_incl h.le_full, Ob.ker_proj h.le_full])).symm
section Cell
variable [C.Ab]

lemma Stable.cls (hV : L.Stable V) (hU : L.Stable U) :
    (L.sub V).Intertwines (L.cell U V) (X.cls U V) :=
  (hV.incl.comap_stable hU).proj

lemma law_sub_add_cell (hU : L.Stable U) (hV : L.Stable V) (hle : U ≤ V) :
    (L.sub U).law + (L.cell U V).law = (L.sub V).law := by
  have e : X.id.map U = U := by rw [Ob.map_id, inf_of_le_left hU.le_full]
  have m := e.le.trans hle
  refine ((L.intertwines_id.sub hU hV m).law_add (hV.cls hU)
    (Arr.Mono.subMap (by exact Arr.Iso.mono (Ob.iso_id X)) m) (by exact Ob.epi_cls X U V) ?_).symm
  rw [Arr.im_subMap m, e, Ob.ker_cls]
  rfl

lemma cut_cell (hU : L.Stable U) (hV : L.Stable V) (s) :
    (L.cell U V).cut s = (X.cls U V).map ((X.incl V).comap (L.cut s)) := by
  rw [← (hV.cls hU).map_cut_epi (by exact Ob.epi_cls X U V), cut_sub hV]

lemma map_cell [Nonempty β] (hU : L.Stable U) (hV : L.Stable V)
    {k : α → β} (hk : Measurable k) :
    (L.cell U V).map k = (L.map k).cell U V := by
  exact (map_quot (hV.incl.comap_stable hU) hk).trans
    (congrArg (fun J ↦ Label.quot J _) (map_sub hV hk))
end Cell
section Commutes
variable {A : Label X.End β} {B : Label Y.End β}

omit [Nonempty α] in
lemma commutes_of_mono (h : L.Intertwines M f) (k : A.Intertwines B f)
    (m : f.Mono) (hc : M.Commutes B) : L.Commutes A := by
  refine commutes_iff_stable.mpr fun t ↦ ?_
  rw [← k.comap_cut_mono m t]
  exact h.comap_stable (hc.stable_cut _)

omit [Nonempty α] in
lemma commutes_of_epi (h : L.Intertwines M f) (k : A.Intertwines B f)
    (e : f.Epi) (hc : L.Commutes A) : M.Commutes B := by
  refine commutes_iff_stable.mpr fun t ↦ ?_
  rw [← k.map_cut_epi e t]
  exact h.map_stable (hc.stable_cut _)
variable [Nonempty β]

lemma Commutes.sub [C.Reg] (hc : L.Commutes A) (h : L.Stable U) (k : A.Stable U) :
    (L.sub U).Commutes (A.sub U) :=
  commutes_of_mono h.incl k.incl (by exact Ob.mono_incl X U) hc

lemma Commutes.quot [C.Coker] (hc : L.Commutes A) (h : L.Stable U) (k : A.Stable U) :
    (L.quot U).Commutes (A.quot U) :=
  commutes_of_epi h.proj k.proj (by exact Ob.epi_proj X U) hc

lemma Commutes.push_iso (hc : L.Commutes A) (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) :
    (L.push Y f).Commutes (A.push Y f) :=
  commutes_of_epi (L.push_iso hf hi) (A.push_iso hf hi) hi.epi hc
end Commutes
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Label.Joint.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
open scoped RankedRing symmDiff
namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
open MeasurableSpace
variable {ι : Type*}

def bit (i : ι) : Set (ι → Bool) := {x | x i = true}

@[simp] lemma measurableSet_bit (i : ι) : MeasurableSet (bit i) :=
  measurable_pi_apply (X := fun _ => Bool) i (measurableSet_singleton true)

lemma gen_bit : generateFrom (range (bit (ι := ι))) = .pi := by
  apply le_antisymm
  · exact generateFrom_le (by rintro _ ⟨i,rfl⟩; exact measurableSet_bit i)
  · let m := generateFrom (range (bit (ι := ι)))
    refine iSup_le fun i ↦ measurable_iff_comap_le.mp (measurable_to_countable' ?_)
    have h : MeasurableSet (bit i) := GenerateMeasurable.basic _ (mem_range_self i)
    rintro (_|_)
    · convert h.compl using 1; ext x; simp [bit]
    · exact h

lemma ext_bit [RankedRing R] {A B : Label R (ι → Bool)}
    (h : ∀ i, A.event (bit i) = B.event (bit i)) : A = B :=
  ext_of_generateFrom gen_bit (by rintro _ ⟨i,rfl⟩; exact h i)
namespace Bits
section
omit [MetricSpace R]
variable (p : ι → R)

private def Sim (a : Finset ι) (x : ι → Bool) (z : R) : Prop :=
  ∀ i ∈ a, p i * z = if x i then z else 0
variable (hi : ∀ i, IsIdempotentElem (p i))
  (hc : Pairwise (fun i j ↦ Commute (p i) (p j)))

include hi hc in
private lemma eq_of_mul_sim (a : Finset ι) (b c : R)
    (h : ∀ x z, Sim p a x z → b * z = c * z) : b = c := by
  induction a using Finset.induction_on with
  | empty => simpa using h (fun _ ↦ false) 1 (fun _ hi ↦ by simp at hi)
  | @insert i a him ih =>
    apply ih
    intro x z hx
    have hs (j) (hj : j ∈ a) : p j * (p i * z) = if x j then p i * z else 0 := by
      rw [(hc (ne_of_mem_of_not_mem hj him)).left_comm, hx j hj]
      split <;> simp
    have h₁ : Sim p (insert i a) (Function.update x i true) (p i * z) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc, hi _, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj him), hs j hj]
    have h₀ : Sim p (insert i a) (Function.update x i false) (z - p i * z) := by
      intro j hj
      rw [mul_sub]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc, hi _, sub_self, Function.update_self]; simp
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj him), hs j hj, hx j hj]
        split <;> simp
    rw [← sub_add_cancel z (p i * z), mul_add, mul_add c, h _ _ h₁, h _ _ h₀]

private def Rep (s : Set (ι → Bool)) (b : R) : Prop :=
  ∃ a, ∀ x z, Sim p a x z → b * z = if x ∈ s then z else 0
variable {p} {s t : Set (ι → Bool)} {b c : R}

include hi hc in
private lemma Rep.eq (hb : Rep p s b) (hc' : Rep p s c) : b = c := by
  obtain ⟨a,h⟩ := hb
  obtain ⟨a',h'⟩ := hc'
  exact eq_of_mul_sim p hi hc (a ∪ a') b c fun x z hx ↦
    (h x z fun i hi ↦ hx i (Finset.mem_union_left _ hi)).trans
      (h' x z fun i hi ↦ hx i (Finset.mem_union_right _ hi)).symm

private lemma rep_bit (p : ι → R) (i) : Rep p (bit i) (p i) :=
  ⟨{i}, fun x z hx ↦ by rw [hx i (by simp)]; by_cases u : x i = true <;> simp [bit, u]⟩

private lemma rep_univ (p : ι → R) : Rep p univ 1 :=
  ⟨∅, fun _ _ _ ↦ by simp⟩

private lemma Rep.compl (hb : Rep p s b) : Rep p sᶜ (1-b) := by
  obtain ⟨a,h⟩ := hb
  refine ⟨a, fun x z hx ↦ ?_⟩
  rw [sub_mul, one_mul, h x z hx]
  by_cases x ∈ s <;> simp [*]

private lemma Rep.inter (hb : Rep p s b) (hc' : Rep p t c) : Rep p (s ∩ t) (b * c) := by
  obtain ⟨a,h⟩ := hb
  obtain ⟨a',h'⟩ := hc'
  refine ⟨a ∪ a', fun x z hx ↦ ?_⟩
  rw [mul_assoc, h' x z fun i hi ↦ hx i (Finset.mem_union_right _ hi)]
  by_cases ht : x ∈ t
  · simpa [ht] using h x z fun i hi ↦ hx i (Finset.mem_union_left _ hi)
  simp [ht]
variable (p)

private def alg : Set (Set (ι → Bool)) :=
  {s | MeasurableSet s ∧ IsClopen s ∧ ∃ b, Rep p s b}

private lemma bit_mem (i) : bit i ∈ alg p :=
  ⟨measurableSet_bit _, (isClopen_discrete {true}).preimage (continuous_apply i),
   _, rep_bit _ _⟩

private lemma isAlg : IsSetAlgebra (alg p) := by
  have c {s} (hs : s ∈ alg p) : sᶜ ∈ alg p := by
    obtain ⟨h,k,b,l⟩ := hs
    exact ⟨h.compl, k.compl, _, l.compl⟩
  refine ⟨?_, fun _ h ↦ c h, ?_⟩
  · rw [← compl_univ]
    exact c ⟨.univ, isClopen_univ, _, rep_univ p⟩
  intro s t hs ht
  obtain ⟨h,k,b,l⟩ := c hs
  obtain ⟨h',k',b',l'⟩ := c ht
  rw [← compl_compl (s ∪ t), compl_union]
  exact c ⟨h.inter h', k.inter k', _, l.inter l'⟩

private lemma gen : generateFrom (alg p) = .pi :=
  le_antisymm (generateFrom_le fun _ h ↦ h.1) <|
    gen_bit.symm.trans_le <| generateFrom_mono (range_subset_iff.mpr (bit_mem p))
end
end Bits
open Bits in
lemma exists_bit [RankedRing R] [CompleteSpace R]
    (p : ι → R) (hi : ∀ i, IsIdempotentElem (p i))
    (hc : Pairwise (fun i j ↦ Commute (p i) (p j))) :
    ∃ B : Label R (ι → Bool), ∀ i, B.event (bit i) = p i := by
  choose! e he using (fun s (h : s ∈ alg p) ↦ h.2.2)
  have ha := isAlg p
  have g : OnGen (alg p) e :=
    ⟨ha, gen p,
     (he _ ha.univ_mem).eq hi hc (rep_univ _),
     fun hs ↦ (he _ (ha.compl_mem hs)).eq hi hc (he _ hs).compl,
     fun hs ht ↦ (he _ (ha.inter_mem hs ht)).eq hi hc ((he _ hs).inter (he _ ht))⟩
  refine Exists.elim (g.exists_of_cont ?_) (fun B hB ↦ ⟨B, fun i ↦ (hB _ (bit_mem p i)).trans
    ((he _ (bit_mem p i)).eq hi hc (rep_bit p i))⟩)
  intro s hs ha h0
  have : ∃ i, s i = ∅ := by
    by_contra! hn
    have hC i := (hs i).2.1.isClosed
    exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun i ↦ ha (Nat.le_succ _)) hn
      (hC 0).isCompact hC).ne_empty h0
  obtain ⟨i,hi⟩ := this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  have hj : s j = ∅ := subset_empty_iff.mp ((ha hj).trans hi.subset)
  exact (hj ▸ g.bot).symm
variable [RankedRing R] [CompleteSpace R]
  [StandardBorelSpace α] [StandardBorelSpace β]

private def bits (L : Label R α) (n : ℕ) :=
  L.event (mapNatBool α ⁻¹' bit n)

omit [CompleteSpace R] in
private lemma extract (hr : Nontrivial R) (L : Label R α)
    (B : Label R (ι → Bool)) (h : ∀ n, ∃ i, B.event (bit i) = bits L n) :
    ∃ f, Measurable f ∧ B.map f = L := by
  choose i hi using h
  let g (x : ι → Bool) (n) := x (i n)
  have hg : Measurable g := Measurable.of_eval fun n ↦ measurable_pi_apply _
  have he : MeasurableEmbedding (mapNatBool α) :=
    (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)
  have hB : B.map g = L.map (mapNatBool α) := by
    refine ext_bit fun n ↦ ?_
    rw [event_map _ hg (measurableSet_bit _), event_map _ he.measurable (measurableSet_bit _)]
    exact hi n
  obtain ⟨d,hd,hd'⟩ := he.exists_measurable_extend measurable_id
    fun _ ↦ L.nonempty_of_nontrivial hr
  exact ⟨d ∘ g, hd.comp hg, by rw [← map_map _ hd hg, hB, map_map _ hd he.measurable, hd', map_id]⟩
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

lemma coord_pi {M : ∀ i, Label R (X i)} (h : Pairwise fun i j ↦ (M i).Commutes (M j)) (i) :
    (pi M).coord i = M i := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact Subsingleton.elim _ _
  have hc : ∀ i j, (M i).Commutes (M j) := by
    intro i j
    by_cases hij : i = j
    · subst j; exact .refl _
    exact h hij
  obtain ⟨B,hB⟩ := exists_bit (fun z : ι × ℕ ↦ bits (M z.1) z.2)
    (fun z ↦ (M z.1).event_idem _) (fun _ _ _ ↦ hc _ _ _ _)
  choose f hf e using (fun i ↦ extract hr (M i) B fun n ↦ ⟨_, hB (i,n)⟩)
  have h' : ∀ i, (B.map fun x i ↦ f i x).coord i = M i :=
    fun i ↦ (B.map_map (measurable_pi_apply (X := X) i) (Measurable.of_eval hf)).trans (e i)
  rw [pi_eq h']
  exact h' i
variable {L : Label R α} {M : Label R β}

private lemma pair_spec (h : L.Commutes M) :
    (L.pair M).fst = L ∧ (L.pair M).snd = M := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let p := Sum.elim (bits L) (bits M)
  have hi : ∀ i, IsIdempotentElem (p i)
    | .inl _ => L.event_idem _
    | .inr _ => M.event_idem _
  have hc : ∀ i j, Commute (p i) (p j)
    | .inl _, .inl _ => L.event_commute _ _
    | .inr _, .inr _ => M.event_commute _ _
    | .inl _, .inr _ => h _ _
    | .inr _, .inl _ => h.symm _ _
  obtain ⟨B,hB⟩ := exists_bit p hi (fun i j _ ↦ hc i j)
  obtain ⟨f,hf,ef⟩ := extract hr L B fun n ↦ ⟨_, hB (.inl n)⟩
  obtain ⟨g,hg,eg⟩ := extract hr M B fun n ↦ ⟨_, hB (.inr n)⟩
  let J := B.map fun x ↦ (f x, g x)
  have hf' : J.fst = L := (B.map_map measurable_fst (hf.prodMk hg)).trans ef
  have hg' : J.snd = M := (B.map_map measurable_snd (hf.prodMk hg)).trans eg
  rw [pair_eq hf' hg']
  exact ⟨hf', hg'⟩

lemma fst_pair (h : L.Commutes M) : (L.pair M).fst = L := (pair_spec h).1

lemma snd_pair (h : L.Commutes M) : (L.pair M).snd = M := (pair_spec h).2

lemma event_pair_prod (h : L.Commutes M)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.pair M).event (s ×ˢ t) = L.event s * M.event t := by
  rw [event_prod _ hs ht, fst_pair h, snd_pair h]

lemma commutes_pair {N : Label R γ} (h : L.Commutes M)
    (hl : N.Commutes L) (hm : N.Commutes M) : N.Commutes (L.pair M) :=
  commutes_prod (by rwa [fst_pair h]) (by rwa [snd_pair h])

lemma map_fst_pair (h : L.Commutes M) : (L.pair M).map Prod.fst = L := fst_pair h

lemma map_snd_pair (h : L.Commutes M) : (L.pair M).map Prod.snd = M := snd_pair h

lemma map_swap_pair (h : L.Commutes M) :
    (L.pair M).map Prod.swap = M.pair L :=
  (pair_eq ((map_map _ measurable_fst measurable_swap).trans (snd_pair h))
    ((map_map _ measurable_snd measurable_swap).trans (fst_pair h))).symm

lemma map_prodMap_pair {δ : Type*} [MeasurableSpace δ]
    (h : L.Commutes M) {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.pair M).map (Prod.map f g) = (L.map f).pair (M.map g) := by
  refine ((L.pair M).pair_map_map (hf.comp measurable_fst) (hg.comp measurable_snd)).symm.trans ?_
  rw [← map_map _ hf measurable_fst, ← map_map _ hg measurable_snd, map_fst_pair h, map_snd_pair h]
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C06.Split.Triangle.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Sheet
section
variable {G : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G]
    {R S : Type*} [Ring R] [MetricSpace R] [RankedRing R]
    [Ring S] [MetricSpace S] [RankedRing S]
    {L M N : Label R G} {f : R →+* S}

theorem IsProd.post (h : IsProd L M N) (hf : Continuous f) :
    IsProd (L.post f) (M.post f) (N.post f) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  exact ⟨J.post f, J.fst_post hf, J.snd_post hf, (J.post_map hf measurable_mul).symm⟩

omit [MeasurableMul₂ G] in
theorem IsProd.map_eq (h : IsProd L M N) {J : Label R (G × G)}
    (hl : J.fst = L) (hr : J.snd = M) :
    J.map (fun x => x.1 * x.2) = N := by
  obtain ⟨K, rfl, rfl, rfl⟩ := h
  rw [ext_prod hl hr]

theorem IsProd.of_post [CompleteSpace R] [StandardBorelSpace G]
    (h : IsProd (L.post f) (M.post f) (N.post f))
    (hf : Continuous f) (hi : Function.Injective f) : IsProd L M N := by
  have hc : L.Commutes M := by
    intro s t
    refine Commute.of_map hi ?_
    rw [← event_post _ hf, ← event_post _ hf]
    exact h.commutes s t
  refine ⟨L.pair M, fst_pair hc, snd_pair hc, post_injective hf hi ?_⟩
  refine ((L.pair M).post_map hf measurable_mul).trans (h.map_eq ?_ ?_)
  · rw [fst_post _ hf, fst_pair hc]
  · rw [snd_post _ hf, snd_pair hc]
end
variable {C : Sheet} [C.Length] [C.Ranked] {G : Type*} [MeasurableSpace G]
    {X X' Y Y' Z Z' : C.Ob} {f g k : C.Arr}

theorem Stable.of_same {L : Label X.End G} {L' : Label X'.End G} {u : C.Cut}
    (h : L.Stable u) (e : L'.Same L) : L'.Stable u := by
  cases e.obj; rw [e.eq]; exact h

theorem Intertwines.of_same {L : Label X.End G} {M : Label Y.End G}
    {L' : Label X'.End G} {M' : Label Y'.End G} (h : L.Intertwines M f)
    (e : L'.Same L) (e' : M'.Same M) : L'.Intertwines M' f := by
  cases e.obj; cases e'.obj; rw [e.eq, e'.eq]; exact h
section
variable [Mul G] {L M N : Label X.End G} {L' M' N' : Label X'.End G}

theorem IsProd.of_same (h : IsProd L M N)
    (hl : L'.Same L) (hm : M'.Same M) (hn : N'.Same N) : IsProd L' M' N' := by
  cases hl.obj; rw [hl.eq, hm.eq, hn.eq]; exact h

theorem IsProd.stable (h : IsProd L M N) {u : C.Cut}
    (hl : L.Stable u) (hm : M.Stable u) : N.Stable u := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  exact (stable_prod hl hm).map _
variable [MeasurableMul₂ G]

theorem IsProd.of_mono (h : IsProd L' M' N')
    (hl : L.Intertwines L' f) (hm : M.Intertwines M' f) (hn : N.Intertwines N' f)
    (mono : f.Mono) : IsProd L M N := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  obtain ⟨K, hk⟩ := J.exists_pull hl.on mono (stable_prod hl.stable_im hm.stable_im)
  exact ⟨K, hk.fst.eq_src mono hl, hk.snd.eq_src mono hm,
    (hk.map measurable_mul).eq_src mono hn⟩

theorem IsProd.of_epi (h : IsProd L M N)
    (hl : L.Intertwines L' f) (hm : M.Intertwines M' f) (hn : N.Intertwines N' f)
    (epi : f.Epi) : IsProd L' M' N' := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  obtain ⟨K, hk⟩ := J.exists_push hl.on epi (stable_prod hl.stable_ker hm.stable_ker)
  exact ⟨K, hk.fst.eq_tgt epi hl, hk.snd.eq_tgt epi hm,
    (hk.map measurable_mul).eq_tgt epi hn⟩
end
open Sheet.Arr Sheet.Ob
variable [C.Tensor]
section
variable [Nonempty G]

theorem Same.tensorRight {L : Label X.End G} {L' : Label X'.End G}
    (h : L.Same L') (Y : C.Ob) : (L.tensorRight Y).Same (L'.tensorRight Y) := by
  cases h.obj; rw [h.eq] <;> exact Label.Same.refl _

theorem Same.tensorLeft {L : Label X.End G} {L' : Label X'.End G}
    (h : L.Same L') (Y : C.Ob) : (L.tensorLeft Y).Same (L'.tensorLeft Y) := by
  cases h.obj; rw [h.eq] <;> exact Label.Same.refl _
variable (N : Label (X * Z).End G)

theorem into_insert_right (Y : C.Ob) :
    (N.tensorRight Y).Intertwines (N.insertFactor Y) (X.id * Z.swap Y) :=
  push_iso _ (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).src) (src_id X)) (congrArg (fun x => X * x) (src_swap Z Y)))) (Eq.symm (mul_assoc X Z Y)), Eq.trans (Eq.trans (tgt_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swap Z Y)))) (Eq.symm (mul_assoc X Y Z))⟩) (by exact Iso.mul (iso_id X) (iso_swap Z Y))

theorem proj_insertFactor (Y : C.Ob) [C.Rectangle] [C.ProductLength] (s : Set G) :
    (N.insertFactor Y).proj s =
      (Sheet.Arr.comp (X.id * Z.swap Y) ((Sheet.Arr.comp ((N.proj s * Y.id)) (X.id * Y.swap Z)))) := by
  rw [(N.into_insert_right Y).proj_eq (by exact Iso.mul (iso_id X) (iso_swap Z Y)), proj_tensorRight,
    Iso.inv_mul (by exact iso_id X) (by exact iso_swap Z Y)]
  have e : X.id.inv = X.id :=
    Iso.inv_eq_of_right (by exact iso_id X) (by exact Eq.trans (tgt_id X) (Eq.symm (src_id X))) (by rw [comp_id (by exact src_id X), tgt_id])
  rw [e, inv_swap]
variable [C.Rectangle] [C.ProductLength]

theorem cut_insertFactor (Y : C.Ob) (s : Set G) :
    (N.insertFactor Y).cut s = (X.id * Z.swap Y).map (N.cut s * Y.full) := by
  rw [← (N.into_insert_right Y).map_cut_epi (by exact Iso.epi (Iso.mul (iso_id X) (iso_swap Z Y))), cut_tensorRight]

theorem into_insert_left (Y : C.Ob) :
    (N.tensorLeft Y).Intertwines (N.insertFactor Y) (Y.swap X * Z.id) := by
  have h := (N.swap_tensorLeft Y).andThen (N.into_insert_right Y)
  rwa [swap_mul_right, ← comp_assoc, ← id_mul_comp X (by exact Eq.trans (tgt_swap Y Z) (Eq.symm (src_swap Z Y))),
    swap_swap, ← id_mul, id_comp (by exact Eq.trans (tgt_mul (Y.swap X) Z.id) (Eq.trans (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_swap Y X)) (congrArg (fun x => X * Y * x) (tgt_id Z))) (mul_assoc X Y Z)))] at h

theorem law_insertFactor (Y : C.Ob) :
    (N.insertFactor Y).law = ENNReal.ofReal Y.rk • N.law :=
  ((N.into_insert_right Y).law_eq (by exact Iso.mul (iso_id X) (iso_swap Z Y))).symm.trans (N.law_tensorRight Y)

theorem insert_more_left (P Y : C.Ob) :
    ((N.insertFactor Y).tensorLeft P).Intertwines (N.insertFactor (P * Y))
      (P.swap X * (Y * Z).id) := by
  apply ((N.into_insert_left Y).tensorLeft (show (Sheet.Arr.On P.id P P) from by exact on_iff.mpr ⟨src_id P, tgt_id P⟩)).cancel_epi
    (by exact Iso.epi (Iso.mul (iso_id P) (Iso.mul (iso_swap Y X) (iso_id Z)))) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (P.swap X) (Y * Z).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (Y * Z).id.src) (src_swap P X)) (congrArg (fun x => P * X * x) (src_id (Y * Z)))) (mul_assoc P X (Y * Z)))) (Eq.symm (congrArg (fun x => P * x) (mul_assoc X Y Z))), Eq.trans (Eq.trans (tgt_mul (P.swap X) (Y * Z).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (Y * Z).id.tgt) (tgt_swap P X)) (congrArg (fun x => X * P * x) (tgt_id (Y * Z)))) (mul_assoc X P (Y * Z)))) (Eq.symm (Eq.trans (mul_assoc X (P * Y) Z) (congrArg (fun x => X * x) (mul_assoc P Y Z))))⟩)
  have h := (N.into_insert_left (P * Y)).of_same (N.tensorLeft_mul P Y) (.refl _)
  rw [swap_mul_left, comp_mul_id (by exact Eq.trans (Eq.trans (tgt_mul P.id (Y.swap X)) (Eq.trans (congrArg (fun x => x * (Y.swap X).tgt) (tgt_id P)) (congrArg (fun x => P * x) (tgt_swap Y X)))) (Eq.symm (Eq.trans (src_mul (P.swap X) Y.id) (Eq.trans (Eq.trans (congrArg (fun x => x * Y.id.src) (src_swap P X)) (congrArg (fun x => P * X * x) (src_id Y))) (mul_assoc P X Y)))))] at h
  simpa only [id_mul, mul_assoc (G := C.Arr)] using h

theorem insert_more_right (Y P : C.Ob) :
    ((N.insertFactor Y).tensorRight P).Intertwines (N.insertFactor (Y * P))
      ((X * Y).id * Z.swap P) := by
  apply ((N.into_insert_right Y).tensorRight (show (Sheet.Arr.On P.id P P) from by exact on_iff.mpr ⟨src_id P, tgt_id P⟩)).cancel_epi
    (by exact Iso.epi (Iso.mul (Iso.mul (iso_id X) (iso_swap Z Y)) (iso_id P))) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (X * Y).id (Z.swap P)) (Eq.trans (Eq.trans (congrArg (fun x => x * (Z.swap P).src) (src_id (X * Y))) (congrArg (fun x => X * Y * x) (src_swap Z P))) (mul_assoc X Y (Z * P)))) (Eq.symm (Eq.trans (mul_assoc (X * Y) Z P) (mul_assoc X Y (Z * P)))), Eq.trans (Eq.trans (tgt_mul (X * Y).id (Z.swap P)) (Eq.trans (Eq.trans (congrArg (fun x => x * (Z.swap P).tgt) (tgt_id (X * Y))) (congrArg (fun x => X * Y * x) (tgt_swap Z P))) (mul_assoc X Y (P * Z)))) (Eq.symm (Eq.trans (mul_assoc X (Y * P) Z) (congrArg (fun x => X * x) (mul_assoc Y P Z))))⟩)
  have h := (N.into_insert_right (Y * P)).of_same (N.tensorRight_mul Y P) (.refl _)
  rw [swap_mul_right, id_mul_comp X (by exact Eq.trans (Eq.trans (tgt_mul (Z.swap Y) P.id) (Eq.trans (Eq.trans (congrArg (fun x => x * P.id.tgt) (tgt_swap Z Y)) (congrArg (fun x => Y * Z * x) (tgt_id P))) (mul_assoc Y Z P))) (Eq.symm (Eq.trans (src_mul Y.id (Z.swap P)) (Eq.trans (congrArg (fun x => x * (Z.swap P).src) (src_id Y)) (congrArg (fun x => Y * x) (src_swap Z P))))))] at h
  simpa only [id_mul, mul_assoc (G := C.Arr)] using h

omit [C.Tensor] [Nonempty G] [C.Rectangle] [C.ProductLength] in
theorem Intertwines.same_tgt {L : Label X.End G} {M : Label Y.End G} {N : Label Z.End G}
    (h : L.Intertwines M f) (e : f.Epi) (k : L.Intertwines N f) : M.Same N := by
  cases h.on.tgt.symm.trans k.on.tgt
  exact .of_eq (h.eq_tgt e k)
variable {N}

theorem insert_assoc {M : Label (X * Z').End G} (P Y : C.Ob)
    (hz : Z' = Y * Z) (h : M.Same (N.insertFactor Y)) :
    (M.insertFactor P).Same (N.insertFactor (P * Y)) := by
  subst Z'
  exact (M.into_insert_left P).same_tgt (by exact Iso.epi (Iso.mul (iso_swap P X) (iso_id (Y * Z))))
    ((N.insert_more_left P Y).of_same (h.tensorLeft P) (.refl _))

theorem Intertwines.insertFactor {N' : Label (X' * Z').End G}
    (h : N.Intertwines N' (f * k)) (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y Y')) (hk : (Sheet.Arr.On k Z Z')) :
    (N.insertFactor Y).Intertwines (N'.insertFactor Y') (f * g * k) := by
  apply (N.into_insert_left Y).cancel_epi (by exact Iso.epi (Iso.mul (iso_swap Y X) (iso_id Z))) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (f * g) k) (Eq.trans (Eq.trans (congrArg (fun x => x * k.src) (Eq.trans (src_mul f g) (Eq.trans (congrArg (fun x => x * g.src) (on_iff.mp hf).left) (congrArg (fun x => X * x) (on_iff.mp hg).left)))) (congrArg (fun x => X * Y * x) (on_iff.mp hk).left)) (mul_assoc X Y Z))) (Eq.symm (mul_assoc X Y Z)), Eq.trans (Eq.trans (tgt_mul (f * g) k) (Eq.trans (Eq.trans (congrArg (fun x => x * k.tgt) (Eq.trans (tgt_mul f g) (Eq.trans (congrArg (fun x => x * g.tgt) (on_iff.mp hf).right) (congrArg (fun x => X' * x) (on_iff.mp hg).right)))) (congrArg (fun x => X' * Y' * x) (on_iff.mp hk).right)) (mul_assoc X' Y' Z'))) (Eq.symm (mul_assoc X' Y' Z'))⟩)
  have e : (Sheet.Arr.comp (f * g * k) (Y.swap X * Z.id)) = (Sheet.Arr.comp (Y'.swap X' * Z'.id) (g * (f * k))) := by
    rw [← mul_assoc g, ← comp_mul_comp (by exact Eq.trans (tgt_swap Y X) (Eq.symm (Eq.trans (src_mul f g) (Eq.trans (congrArg (fun x => x * g.src) (on_iff.mp hf).left) (congrArg (fun x => X * x) (on_iff.mp hg).left))))) (by exact Eq.trans (tgt_id Z) (Eq.symm (on_iff.mp hk).left)), ← comp_mul_comp (by exact Eq.trans (Eq.trans (tgt_mul g f) (Eq.trans (congrArg (fun x => x * f.tgt) (on_iff.mp hg).right) (congrArg (fun x => Y' * x) (on_iff.mp hf).right))) (Eq.symm (src_swap Y' X'))) (by exact Eq.trans (on_iff.mp hk).right (Eq.symm (src_id Z'))),
      swap_nat_on hg hf, comp_id hk.src, id_comp hk.tgt]
  rw [e]
  exact (h.tensorLeft hg).andThen (N'.into_insert_left Y')
section
variable [Mul G] [MeasurableMul₂ G] {L M N : Label X.End G}

theorem IsProd.tensorRight (h : IsProd L M N) (Y : C.Ob) :
    IsProd (L.tensorRight Y) (M.tensorRight Y) (N.tensorRight Y) := by
  simp only [tensorRight_eq_post]
  exact h.post (continuous_whiskerEndRight ..)

theorem IsProd.tensorLeft (h : IsProd L M N) (Y : C.Ob) :
    IsProd (L.tensorLeft Y) (M.tensorLeft Y) (N.tensorLeft Y) := by
  simp only [tensorLeft_eq_post]
  exact h.post (continuous_whiskerEndLeft ..)
end
end
variable [Group G] {L : Label (X * Y).End G} {M : Label (Y * Z).End G}
  {N : Label (X * Z).End G}
  {L' : Label (X' * Y').End G} {M' : Label (Y' * Z').End G}
  {N' : Label (X' * Z').End G}

theorem Triangle.of_same (h : Triangle L M N) (hx : X' = X) (hy : Y' = Y) (hz : Z' = Z)
    (hl : L'.Same L) (hm : M'.Same M) (hn : N'.Same N) : Triangle L' M' N' := by
  subst X' Y' Z'
  rwa [hl.eq, hm.eq, hn.eq]

theorem Triangle.isProd (h : Triangle L M N) :
    IsProd (L.tensorRight Z) ((M.tensorLeft X).rehost _) (N.insertFactor Y) := h
variable [C.Rectangle] [C.ProductLength] [MeasurableMul₂ G]

omit [MeasurableMul₂ G] in
private theorem via23 (hf : (Sheet.Arr.On f X X')) (hm : M.Intertwines M' (g * k)) :
    ((M.tensorLeft X).rehost (X * Y * Z)).Intertwines
      ((M'.tensorLeft X').rehost (X' * Y' * Z')) (f * g * k) := by
  rw [mul_assoc f]
  exact (hm.tensorLeft hf).of_same (rehost_same _ (mul_assoc ..).symm)
    (rehost_same _ (mul_assoc ..).symm)

theorem Triangle.of_mono (h : Triangle L' M' N') (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y Y')) (hk : (Sheet.Arr.On k Z Z'))
    (hl : L.Intertwines L' (f * g)) (hm : M.Intertwines M' (g * k)) (hn : N.Intertwines N' (f * k))
    (mono : (f * g * k).Mono) : Triangle L M N :=
  h.isProd.of_mono (hl.tensorRight hk) (via23 hf hm) (hn.insertFactor hf hg hk) mono

theorem Triangle.of_epi (h : Triangle L M N) (hf : (Sheet.Arr.On f X X')) (hg : (Sheet.Arr.On g Y Y')) (hk : (Sheet.Arr.On k Z Z'))
    (hl : L.Intertwines L' (f * g)) (hm : M.Intertwines M' (g * k)) (hn : N.Intertwines N' (f * k))
    (epi : (f * g * k).Epi) : Triangle L' M' N' :=
  h.isProd.of_epi (hl.tensorRight hk) (via23 hf hm) (hn.insertFactor hf hg hk) epi

theorem Triangle.add₂ (h : Triangle L M N) (P : C.Ob) (he : Y' = P * Y)
    {L₂ : Label (X * Y').End G} {M₂ : Label (Y' * Z).End G}
    (hl : L₂.Same (L.insertFactor P)) (hm : M₂.Same (M.tensorLeft P)) :
    Triangle L₂ M₂ N := by
  subst Y'
  refine (h.isProd.tensorLeft P).of_epi ?_ ?_ (N.insert_more_left P Y) (by exact Iso.epi (Iso.mul (iso_swap P X) (iso_id (Y * Z))))
  · rw [id_mul, ← mul_assoc (swap P X)]
    exact ((L.into_insert_left P).tensorRight (show (Sheet.Arr.On Z.id Z Z) from by exact on_iff.mpr ⟨src_id Z, tgt_id Z⟩)).of_same
      (tensorLeft_tensorRight ..).symm (hl.tensorRight Z)
  · exact (M.intertwines_id.tensorLeft (swap_on P X)).of_same
      (((rehost_same _ (by exact Eq.symm (mul_assoc X Y Z))).tensorLeft P).trans (M.tensorLeft_mul P X))
      ((rehost_same _ (by exact Eq.trans (congrArg (fun x => X * x) (mul_assoc P Y Z)) (Eq.symm (Eq.trans (mul_assoc X (P * Y) Z) (congrArg (fun x => X * x) (mul_assoc P Y Z)))))).trans ((hm.tensorLeft X).trans (M.tensorLeft_mul X P)))

theorem Triangle.add₃ (h : Triangle L M N) (P : C.Ob) (he : Z' = P * Z)
    {M₃ : Label (Y * Z').End G} {N₃ : Label (X * Z').End G}
    (hm : M₃.Same (M.insertFactor P)) (hn : N₃.Same (N.insertFactor P)) :
    Triangle L M₃ N₃ := by
  subst Z'
  refine (h.isProd.tensorRight P).of_epi ?_ ?_
    ((N.insert_more_right Y P).of_same (.refl _) (insert_assoc Y P rfl hn)) (by exact Iso.epi (Iso.mul (iso_id (X * Y)) (iso_swap Z P)))
  · exact (L.intertwines_id.tensorRight (swap_on Z P)).of_same (L.tensorRight_mul Z P) (.refl _)
  · rw [id_mul, mul_assoc X.id]
    exact ((M.into_insert_right P).tensorLeft (show (Sheet.Arr.On X.id X X) from by exact on_iff.mpr ⟨src_id X, tgt_id X⟩)).of_same
      (((rehost_same _ (by exact Eq.symm (mul_assoc X Y Z))).tensorRight P).trans (tensorLeft_tensorRight ..))
      ((rehost_same _ (by exact Eq.symm (mul_assoc X Y (P * Z)))).trans (hm.tensorLeft X))
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Cut

theorem Stable.of_left_cylinder {α : Type*} [MeasurableSpace α] [Nonempty α]
    {K : Label Y.End α} {v : C.Cut}
    (h : (K.tensorLeft X).Stable (X.full * v)) (hx : X.rk ≠ 0) (hv : v ≤ Y.full) : K.Stable v := by
  refine ⟨hv, fun s => gap_eq_zero.mp ?_⟩
  have e := gap_eq_zero.mpr (h.map_le s)
  rw [proj_tensorLeft, map_mul_cut (by simp) (by simpa), Ob.map_id, inf_idem,
    gap_mul_left le_rfl _ hv] at e
  · exact (mul_eq_zero.mp e).resolve_left hx
  · simpa using map_le_full (K.proj s) v

theorem Triangle.stable_rect [MeasurableInv G] (h : Triangle L M N) (hx : X.rk ≠ 0)
    {u v : C.Cut} (hu : u ≤ Y.full) (hv : v ≤ Z.full)
    (hl : L.Stable (X.full * u)) (hn : N.Stable (X.full * v)) : M.Stable (u * v) := by
  apply Stable.of_left_cylinder _ hx (mul_le_full hu hv)
  rw [← mul_assoc X.full]
  refine Stable.of_same (h.isProd.inv_left.stable ((hl.tensorRight hv).map _) ?_)
    (rehost_same _ (by exact Eq.symm (mul_assoc X Y Z))).symm
  have e : (X.id * Z.swap Y).map (X.full * v * u) = X.full * u * v := by
    rw [mul_assoc X.full v, map_mul_cut (by simp)
      (by simpa using mul_le_full hv hu), Ob.map_id, inf_idem, map_swap_mul hv hu, mul_assoc X.full]
  exact e ▸ (N.into_insert_right Y).map_stable (hn.tensorRight hu)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
end
end
end

-- C06.Label.MapDefs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable (F : C.Map D) {X : C.Ob} {Y : D.Ob}
variable {α : Type*} [MeasurableSpace α]

def label [Nonempty α] (L : Label X.End α) : Label (F.ob X).End α :=
  .pick (fun J ↦ ∀ s, J.proj s = F.arr (L.proj s)) (fun _ ↦ inferInstance)
variable {F}

structure Link.MapsLabel (l : F.Link) (L : Label X.End α) (M : Label Y.End α) : Prop where
  src : l.src = X
  tgt : l.tgt = Y
  proj (s) : l.arr l (L.proj s) = M.proj s

def Link.label (l : F.Link) [Nonempty α] (L : Label X.End α) : Label l.tgt.End α :=
  .pick (l.MapsLabel L) (fun _ ↦ inferInstance)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C06.Label.Link.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Filter Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Filter MeasureTheory Set
open scoped Topology
variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}
namespace Link
variable {l l' : F.Link}
namespace MapsLabel

lemma same (h : l.MapsLabel L M) (h' : l.MapsLabel L M') : M.Same M' :=
  ⟨h.tgt.symm.trans h'.tgt, fun s ↦ (h.proj s).symm.trans (h'.proj s)⟩

lemma congr (h : l.MapsLabel L M) (hL : L.Same L') (hM : M.Same M') :
    l.MapsLabel L' M' := by
  induction hL using Label.Same.recRefl
  induction hM using Label.Same.recRefl
  exact h

lemma same_label [Nonempty α] (h : l.MapsLabel L M) : M.Same (l.label L) := by
  obtain rfl := h.tgt
  exact h.same (Label.pick_spec ⟨M, h⟩)

lemma eq_post {L : Label l.src.End α} {M : Label l.tgt.End α}
    (h : l.MapsLabel L M) : M = L.post l.mapEnd :=
  Eq.symm <| Label.post_eq fun s ↦ Ob.Hom.ext (h.proj s).symm

lemma mk' (hx : l.src = X)
    (h : ∀ s, MeasurableSet s → l.arr l (L.proj s) = M.proj s) : l.MapsLabel L M := by
  subst X
  have hy : l.tgt = Y := by simpa using congrArg Arr.src (h _ .univ)
  subst Y
  refine ⟨rfl, rfl, fun s ↦ ?_⟩
  by_cases hs : MeasurableSet s
  · exact h s hs
  rw [L.proj_nonmeas hs, M.proj_nonmeas hs, arr_zero]

lemma map (h : l.MapsLabel L M) {f : α → β} (hf : Measurable f) :
    l.MapsLabel (L.map f) (M.map f) :=
  mk' h.src fun s hs ↦ by rw [L.proj_map hf hs, M.proj_map hf hs, h.proj]

lemma same_left [F.Faithful] (h : l.MapsLabel L M) (h' : l.MapsLabel L' M) : L.Same L' := by
  obtain rfl := h.src
  obtain rfl := h'.src
  exact ⟨rfl, fun s ↦ (l.arr_inj l (L.on_proj s) (L'.on_proj s)).mp <|
    (h.proj s).trans (h'.proj s).symm⟩

lemma intertwines (h : l.MapsLabel L M) (h' : l'.MapsLabel L' M')
    {f} (hf : L.Intertwines L' f) : M.Intertwines M' (l.arr l' f) := by
  obtain rfl := h.src; obtain rfl := h'.src
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  exact ⟨l.arr_on l' _, fun s ↦ by
    rw [Label.projDesk, Label.projDesk, ← h.proj, ← h'.proj, ← arr_comp _ _ _ (L.on_proj _) hf.on,
      hf.commP, arr_comp _ _ _ hf.on (L'.on_proj _)]⟩

lemma intertwines_iff [F.Faithful] (h : l.MapsLabel L M) (h' : l'.MapsLabel L' M')
    {f} (hf : (Sheet.Arr.On f X X')) :
    M.Intertwines M' (l.arr l' f) ↔ L.Intertwines L' f := by
  obtain rfl := h.src; obtain rfl := h'.src
  refine ⟨fun ht ↦ ⟨hf, fun s ↦ ?_⟩, h.intertwines h'⟩
  rw [Label.projDesk, Label.projDesk, ← arr_inj l l' (hf.comp <| L.on_proj _) ((L'.on_proj _).comp hf),
    arr_comp _ _ _ (L.on_proj _) hf, arr_comp _ _ _ hf (L'.on_proj _), h.proj, h'.proj]
  exact ht.commP s
variable {K : Label X.End β} {N : Label Y.End β}

private lemma commutes_iff_intertwines : L.Commutes K ↔ ∀ s, K.Intertwines K (L.proj s) :=
  ⟨fun h ↦ h.symm.intertwines_proj, fun h ↦ (Label.commutes_iff _ _).mpr fun s ↦ (h s).commP⟩

lemma commutes (h : l.MapsLabel L M) (h' : l.MapsLabel K N)
    (hc : L.Commutes K) : M.Commutes N := by
  rw [commutes_iff_intertwines] at hc ⊢
  exact fun s ↦ h.proj s ▸ h'.intertwines h' (hc s)

lemma commutes_iff [F.Faithful] (h : l.MapsLabel L M) (h' : l.MapsLabel K N) :
    M.Commutes N ↔ L.Commutes K := by
  refine ⟨fun hc ↦ ?_, h.commutes h'⟩
  rw [commutes_iff_intertwines] at hc ⊢
  intro s
  rw [← h'.intertwines_iff h' (L.on_proj _), h.proj]
  exact hc s
variable [F.PP] {u : C.Cut}

lemma cut (h : l.MapsLabel L M) (s) : l.cut (L.cut s) = M.cut s := by
  obtain rfl := h.src
  rw [Label.cut, cut_im l l (L.on_proj _), h.proj, Label.im_proj]

lemma stable (h : l.MapsLabel L M) (hu : L.Stable u) : M.Stable (l.cut u) := by
  obtain rfl := h.src
  obtain rfl := h.tgt
  refine ⟨l.cut_le_full u, fun s ↦ ?_⟩
  rw [← h.proj, ← l.cut_map l _ (L.on_proj _)]
  exact l.cut_mono (hu.map_le s)

lemma stable_iff [F.Reflects] (h : l.MapsLabel L M) (hu : u ≤ X.full) :
    M.Stable (l.cut u) ↔ L.Stable u := by
  obtain rfl := h.src
  refine ⟨fun hm ↦ ⟨hu, fun s ↦ ?_⟩, h.stable⟩
  rw [← l.cut_le_cut (by simpa using (L.proj s).map_le_full u),
      l.cut_map l _ (L.on_proj _), h.proj]
  exact hm.map_le _
end MapsLabel
variable (l)

lemma mapsLabel_post_of_continuous (hc : Continuous l.mapEnd) (L : Label l.src.End α) :
    l.MapsLabel L (L.post l.mapEnd) :=
  ⟨rfl, rfl, fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s).symm⟩

lemma mapsLabel_of_continuous [Nonempty α] (hc : Continuous l.mapEnd) (hx : l.src = X)
    (L : Label X.End α) : l.MapsLabel L (l.label L) := by
  subst X
  exact Label.pick_spec ⟨_, l.mapsLabel_post_of_continuous hc L⟩
variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (l' : F.Link) : Isometry (l.hom l') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact l.len_arr l' (f - g).on

lemma isometry_mapEnd : Isometry l.mapEnd := l.isometry_hom l

lemma MapsLabel.law {l : F.Link} (h : l.MapsLabel L M) : M.law = L.law := by
  obtain rfl := h.src
  obtain rfl := h.tgt
  rw [h.eq_post, L.law_post l.isometry_mapEnd]

lemma mapsLabel_post (L : Label l.src.End α) : l.MapsLabel L (L.post l.mapEnd) :=
  l.mapsLabel_post_of_continuous l.isometry_mapEnd.continuous L
variable [Nonempty α] (hx : l.src = X) (L : Label X.End α)

lemma mapsLabel (hx : l.src = X) (L : Label X.End α) : l.MapsLabel L (l.label L) :=
  l.mapsLabel_of_continuous l.isometry_mapEnd.continuous hx L

lemma label_eq_post (L : Label l.src.End α) : l.label L = L.post l.mapEnd :=
  (l.mapsLabel rfl L).eq_post
include hx

lemma proj_label (s) : (l.label L).proj s = l.arr l (L.proj s) :=
  ((l.mapsLabel hx L).proj s).symm

lemma law_label : (l.label L).law = L.law := (l.mapsLabel hx L).law

lemma cut_label (s) : (l.label L).cut s = l.cut (L.cut s) :=
  ((l.mapsLabel hx L).cut s).symm

lemma label_map [Nonempty β] {f : α → β} (hf : Measurable f) :
    l.label (L.map f) = (l.label L).map f :=
  ((l.mapsLabel hx L).map hf).same_label.symm.eq
end Link
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C06.Label.Map.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Filter MeasureTheory Set
open scoped Topology
variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}
variable (F)
section Continuous
variable [Nonempty α]

lemma label_eq {M : Label (F.ob X).End α} (h : ∀ s, M.proj s = F.arr (L.proj s)) :
    F.label L = M := by
  have eq : ∀ s, (F.label L).proj s = F.arr (L.proj s) :=
    Label.pick_spec (p := fun J ↦ ∀ s, J.proj s = F.arr (L.proj s)) ⟨M, h⟩
  exact Label.ext_proj' fun s ↦ (eq s).trans (h s).symm

lemma label_eq_post_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) : F.label L = L.post (F.mapEnd dx) :=
  F.label_eq fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s)

lemma proj_label_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) (s) :
    (F.label L).proj s = F.arr (L.proj s) := by
  rw [F.label_eq_post_of_continuous dx hc]
  exact congrArg Ob.Hom.arr (L.event_post hc s)
end Continuous
variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (dx : F.Dom X) (dx' : F.Dom X') : Isometry (F.hom dx dx') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact F.len_arr (by exact Eq.mpr (congrArg (fun x => F.1 x) (Ob.Hom.src_arr (f - g))) dx) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Ob.Hom.tgt_arr (f - g))) dx')

lemma isometry_mapEnd (dx : F.Dom X) : Isometry (F.mapEnd dx) := F.isometry_hom dx dx
variable [Nonempty α] (dx : F.Dom X)
include dx
section
variable (L : Label X.End α)

lemma label_eq_post : F.label L = L.post (F.mapEnd dx) :=
  F.label_eq_post_of_continuous dx (F.isometry_mapEnd dx).continuous L

lemma proj_label (s) : (F.label L).proj s = F.arr (L.proj s) :=
  F.proj_label_of_continuous dx (F.isometry_mapEnd dx).continuous L s

lemma link_mapsLabel : (F.link X).MapsLabel L (F.label L) where
  src := F.src_link dx
  tgt := F.tgt_link dx
  proj s := by rw [F.proj_label dx, F.link_arr (L.on_proj s) dx dx]

lemma cut_label (s) : (F.label L).cut s = F.cut (L.cut s) := by
  rw [← (F.link_mapsLabel dx L).cut, F.link_cut dx (L.cut_le_full s)]

lemma law_label : (F.label L).law = L.law := (F.link_mapsLabel dx L).law

lemma label_map [Nonempty β] {f : α → β} (hf : Measurable f) :
    F.label (L.map f) = (F.label L).map f :=
  ((F.link_mapsLabel dx _).same ((F.link_mapsLabel dx L).map hf)).eq

lemma label_injective : Function.Injective (F.label (X := X) (α := α)) := by
  let := F.reflects_of_length
  intro L M eq
  exact ((F.link_mapsLabel dx L).same_left (eq.symm ▸ F.link_mapsLabel dx M)).eq

lemma label_surjective [F.Full] : Function.Surjective (F.label (X := X) (α := α)) := by
  intro M
  obtain ⟨L, h⟩ := M.exists_post (F.isometry_mapEnd dx) fun s ↦ F.mapEnd_surjective dx _
  exact ⟨L, (F.label_eq_post dx L).trans h⟩

lemma commutes_label [Nonempty β] (K : Label X.End β) :
    (F.label L).Commutes (F.label K) ↔ L.Commutes K := by
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).commutes_iff (F.link_mapsLabel dx K)

lemma stable_label {u : C.Cut} (hu : u ≤ X.full) :
    (F.label L).Stable (F.cut u) ↔ L.Stable u := by
  rw [← F.link_cut dx hu]
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).stable_iff hu
end

lemma intertwines_label_iff (dx' : F.Dom X') {f : C.Arr} (hf : (Sheet.Arr.On f X X')) :
    (F.label L).Intertwines (F.label L') (F.arr f) ↔ L.Intertwines L' f := by
  rw [← F.link_arr hf dx dx']
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).intertwines_iff (F.link_mapsLabel dx' L') hf

lemma intertwines_label (dx' : F.Dom X') {f : C.Arr} (h : L.Intertwines L' f) :
    (F.label L).Intertwines (F.label L') (F.arr f) :=
  (F.intertwines_label_iff dx dx' h.on).mpr h
omit dx
variable {F}

lemma Link.MapsLabel.iso {l : F.Link} (h : l.MapsLabel L M) :
    (F.label L).Intertwines M l.iso := by
  obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨l.iso_on, fun s ↦ by
    rw [Label.projDesk, Label.projDesk, F.proj_label l.dom, ← h.proj, l.arr_iso l (L.src_proj s)]⟩

lemma Link.mapsLabel_of_iso (l : F.Link) (hx : l.src = X)
    (h : (F.label L).Intertwines M l.iso) : l.MapsLabel L M := by
  subst X
  apply Link.MapsLabel.mk' rfl
  intro s _
  rw [Link.arr, ← F.proj_label l.dom]
  have := h.on.tgt
  have := M.on_proj s
  (focus (rewrite [← Arr.comp_assoc, h.commP, Arr.comp_assoc, l.isIso.comp_inv, Arr.comp_id]; rotate_left; (expose_names; exact Eq.mpr (Eq.trans (congrArg (fun x => x = l.iso.tgt) (Label.src_proj M s)) (congrArg (fun x => Y = x) (tgt_iso l))) (Eq.trans (Eq.symm this_1) (tgt_iso l))); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C06.Label.Tensor.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
namespace Label
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  {X Y Z W : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  (L : Label X.End α)
variable [Nonempty β] [StandardBorelSpace α] [StandardBorelSpace β]
  (M : Label Y.End β)

@[simp] lemma fst_tensor : (L.tensor M).fst = L.tensorRight Y :=
  fst_pair (L.commutes_cylinders M)

@[simp] lemma snd_tensor : (L.tensor M).snd = M.tensorLeft X :=
  snd_pair (L.commutes_cylinders M)

lemma proj_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).proj (s ×ˢ t) = L.proj s * M.proj t := by
  rw [proj_prod _ hs ht, fst_tensor, snd_tensor, proj_tensorRight, proj_tensorLeft,
    ← Arr.comp_mul_comp (by exact Eq.trans (Ob.tgt_id X) (Eq.symm (src_proj L s))) (by exact Eq.trans (tgt_proj M t) (Eq.symm (Ob.src_id Y)))]
  simp

lemma cut_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).cut (s ×ˢ t) = L.cut s * M.cut t := by
  rw [cut, proj_tensor _ _ hs ht, Arr.im_mul]
  rfl

lemma law_tensor : (L.tensor M).law = L.law.prod M.law := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [law_apply _ (hs.prod ht), L.law_apply hs, M.law_apply ht, rr_event, rr_event, rr_event,
    proj_tensor _ _ hs ht, Arr.len_mul, ENNReal.ofReal_mul (Arr.len_nonneg _)]
variable {L M}

lemma Stable.tensor {U V} (h : L.Stable U) (k : M.Stable V) :
    (L.tensor M).Stable (U*V) := by
  apply stable_prod
  · rw [fst_tensor]; exact h.tensorRight k.le_full
  · rw [snd_tensor]; exact k.tensorLeft h.le_full

lemma Intertwines.tensor {L' : Label Z.End α} {M' : Label W.End β}
    {f g} (h : L.Intertwines L' f) (k : M.Intertwines M' g) :
    (L.tensor M).Intertwines (L'.tensor M') (f*g) := by
  apply intertwines_prod
  · rw [fst_tensor, fst_tensor]; exact h.tensorRight k.on
  · rw [snd_tensor, snd_tensor]; exact k.tensorLeft h.on
variable {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] [Nonempty γ] [Nonempty δ]

lemma map_tensor (L : Label X.End α) (M : Label Y.End β)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.tensor M).map (Prod.map f g) = (L.map f).tensor (M.map g) := by
  rw [tensor, map_prodMap_pair (L.commutes_cylinders M) hf hg,
    map_tensorRight _ _ hf, map_tensorLeft _ _ hg]
  rfl
variable (L M)

lemma swap_tensor :
    (L.tensor M).Intertwines ((M.tensor L).map Prod.swap) (X.swap Y) := by
  have e₁ : ((M.tensor L).map Prod.swap).fst = L.tensorLeft Y :=
    ((M.tensor L).map_map measurable_fst measurable_swap).trans (snd_tensor _ _)
  have e₂ : ((M.tensor L).map Prod.swap).snd = M.tensorRight X :=
    ((M.tensor L).map_map measurable_snd measurable_swap).trans (fst_tensor _ _)
  apply intertwines_prod
  · rw [fst_tensor, e₁]; exact L.swap_tensorRight Y
  · rw [snd_tensor, e₂]; exact M.swap_tensorLeft X

lemma Commutes.tensor [StandardBorelSpace γ] [StandardBorelSpace δ]
    {L : Label X.End α} {M : Label Y.End β}
    {L' : Label X.End γ} {M' : Label Y.End δ}
    (h : L.Commutes L') (k : M.Commutes M') :
    (L.tensor M).Commutes (L'.tensor M') := by
  refine commutes_prod (.symm (commutes_prod ?_ ?_)) (.symm (commutes_prod ?_ ?_))
  · simpa using h.symm.tensorRight Y
  · simpa using L'.commutes_cylinders M
  · simpa using (L.commutes_cylinders M').symm
  · simpa using k.symm.tensorLeft X

lemma tensor_const (x : α) (y : β) :
    (const X.End x).tensor (const Y.End y) = const (X*Y).End (x,y) := by
  apply ext_prod
  · rw [fst_tensor, const_tensorRight, fst, const_map measurable_fst]
  · rw [snd_tensor, const_tensorLeft, snd, const_map measurable_snd]

omit [C.Tensor] [C.Rectangle] [C.ProductLength] [Nonempty α] [Nonempty β]
  [StandardBorelSpace α] [StandardBorelSpace β] in
private lemma same_prod {J : Label X.End (α × β)} {K : Label Y.End (α × β)}
    (h : J.fst.Same K.fst) (k : J.snd.Same K.snd) : J.Same K := by
  cases h.obj
  exact .of_eq (ext_prod h.eq k.eq)

lemma tensor_assoc [StandardBorelSpace γ] (N : Label Z.End γ) :
    (((L.tensor M).tensor N).map MeasurableEquiv.prodAssoc).Same (L.tensor (M.tensor N)) := by
  let J := (L.tensor M).tensor N
  let J' := J.map MeasurableEquiv.prodAssoc
  have e₁ : J'.fst = J.fst.fst :=
    (J.map_map measurable_fst (MeasurableEquiv.measurable _)).trans
      (J.map_map measurable_fst measurable_fst).symm
  apply same_prod
  · rw [show ((J.map MeasurableEquiv.prodAssoc)).fst = _ from e₁]
    unfold J
    rw [fst_tensor, fst_tensor, fst, map_tensorRight _ _ measurable_fst,
      ← fst, fst_tensor]
    exact L.tensorRight_mul _ _
  · rw [snd_tensor]
    apply same_prod
    · have e : J'.snd.fst = J.fst.snd := by
        unfold fst snd J'
        rw [map_map _ measurable_snd (MeasurableEquiv.measurable _),
          map_map _ measurable_fst (measurable_snd.comp (MeasurableEquiv.measurable _)),
          map_map _ measurable_snd measurable_fst]
        rfl
      change J'.snd.fst.Same _
      rw [e]
      unfold J
      rw [fst_tensor, fst, map_tensorLeft _ _ measurable_fst, ← fst, fst_tensor,
        snd, map_tensorRight _ _ measurable_snd, ← snd, snd_tensor]
      exact M.tensorLeft_tensorRight _ _
    · have e : J'.snd.snd = J.snd := by
        unfold snd J'
        rw [map_map _ measurable_snd (MeasurableEquiv.measurable _),
          map_map _ measurable_snd (measurable_snd.comp (MeasurableEquiv.measurable _))]
        rfl
      change J'.snd.snd.Same _
      rw [e]
      unfold J
      rw [snd_tensor, snd, map_tensorLeft _ _ measurable_snd, ← snd, snd_tensor]
      exact (N.tensorLeft_mul _ _).symm
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end
