import Conjectures.Bsd.PortNeutralUnitary.A36

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Hub.Spect.Slicing.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr Ob Slice
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {n : ℕ}

def SpectBetween (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (a b : C.Cut) : Prop :=
  ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)
variable [C.Ab] [C.Biexact]
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}
          (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full) {s : C.Slice}
include d k

omit d k [C.Length] in
private theorem pull_cyl (hs : s.Valid) {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) :
    (X.whole*s).pull (U * s.obj.full) = U*s.hi ⊔ X.full*s.lo := by
  rw [X.valid_whole.pull_mul hs u le_rfl, pull_whole, hs.pull_full, hs.lo_whole_mul,
      inf_eq_left.mpr u]

private theorem spectCut_len (hs : s.Valid) {M : C.Cut} {Z : Fin n → C.Cut}
    (m : M ≤ (P*s.obj).full) (z : ∀ j, Z j ≤ (P*s.obj).full) :
    len (spectSlice T P D K s.lo s.hi ((P.whole*s).pull M) (fun j => (P.whole*s).pull (Z j))) =
    len (spectCut T P D K s.obj M Z) + len ((T*P).full * s.lo) := by
  have hs' := P.valid_whole.mul hs
  have hs'' := (T*P).valid_whole.mul hs
  have f : T.Flat := by exact flat T
  rw [← hs.lo_whole_mul, ← hs''.len_pull (spectCut_le (K := K) (M := M) (Z := Z)
      (X := s.obj) d)]
  symm
  congr 1
  unfold spectCut spectSlice
  apply spectFold_map hs''.pull_inf
  · rw [hs''.pull_inf, pull_cyl hs d, whole_mul, mul_assoc, hs'.pull_whole_mul f m]
  · intro j
    unfold Ob.cross
    rw [hs''.pull_sup, whole_mul, mul_assoc, hs'.pull_whole_mul f (z j)]
    change (T.whole*(P.whole*s)).pull (K j * (P.whole*s).obj.full) ⊔ _ = _
    rw [pull_cyl hs' (k j), sup_assoc,
        sup_eq_right.mpr (mul_le_mul' le_rfl ((P.whole*s).lo_le_pull (Z j))),
        hi_mul, hi_whole]
include k'

theorem spectAt_iff_between (hs : s.Valid) :
    SpectAt T P D K K' r s.obj ↔ SpectBetween T P D K K' r s.lo s.hi := by
  let s' := P.whole*s
  have v : s'.Valid := P.valid_whole.mul hs
  have hi : s'.hi = P.full*s.hi := by simp only [s', hi_mul, hi_whole]
  have lo : s'.lo = P.full*s.lo := hs.lo_whole_mul P
  constructor
  · intro h M Z ml mu zl zu
    rw [← hi] at mu zu
    rw [← lo] at ml zl
    let A := s'.push M
    let B := fun j => s'.push (Z j)
    have a : A ≤ (P*s.obj).full := v.push_le M
    have b : ∀ j, B j ≤ (P*s.obj).full := fun _ => v.push_le _
    have ea : (P.whole*s).pull A = M := v.pull_push ml mu
    have eb : (fun j => (P.whole*s).pull (B j)) = Z := funext fun j => v.pull_push (zl j) (zu j)
    rw [← ea, ← eb, ← hs.rk_obj, spectCut_len d k hs a b, spectCut_len d k' hs a b, add_sub_add_right_eq_sub]

    exact h A B a b
  · intro h M Z m z
    have l (U) := lo.ge.trans (s'.lo_le_pull U)
    have u (U) := (s'.pull_le_hi U).trans hi.le
    have h' := h _ (fun j => s'.pull (Z j)) (l M) (u M) (fun j => l (Z j)) (fun j => u (Z j))
    unfold s' at h'
    rw [spectCut_len d k hs m z, spectCut_len d k' hs m z, add_sub_add_right_eq_sub, ← hs.rk_obj] at h'

    exact h'

theorem SpectOn.atSlice (hs : s.Valid) (h : SpectOn T P D K K' r s.host) :
    SpectAt T P D K K' r s.obj :=
  (spectAt_iff_between d k k' hs).mpr (h _ _ s.lo_le_hi hs.hi_le)

omit d k k' in
theorem SpectBound.on (h : SpectBound T P D K K' r) (Y : C.Ob) :
    SpectOn T P D K K' r Y := by
  intro a b ab hb
  have sb := (spectAt_iff_between h.d_le h.k_le h.k'_le (Y.valid_slice a b)).mp (h.atObj _)
  rw [lo_slice ab hb, hi_slice hb] at sb
  exact sb

theorem spectBound_of_on_slice (A : Set C.Ob)
    (cover : ∀ X, ∃ s : C.Slice, s.Valid ∧ s.host ∈ A ∧ s.obj = X)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  refine ⟨d, k, k', fun X => ?_⟩
  obtain ⟨s, hs, hy, rfl⟩ := cover X
  exact (h _ hy).atSlice d k k' hs

theorem spectBound_of_on (A : Set C.Ob)
    (cover : ∀ X : C.Ob, ∃ Y ∈ A, ∃ lo hi f, lo ≤ hi ∧ hi ≤ Y.full ∧
              ((Sheet.Arr.On f (Y.cell lo hi) X)) ∧ f.Iso)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  apply spectBound_of_on_slice d k k' A _ h
  intro X
  obtain ⟨Y, hy, lo, hi, f, _, _, hf, i⟩ := cover X
  let s := Y.slice lo hi
  have v : s.Valid := Y.valid_slice lo hi
  change (Sheet.Arr.On f s.obj X) at hf
  refine ⟨⟨s.host, s.mid, X, s.i, (Sheet.Arr.comp f s.p)⟩, ⟨v.i, ?_, v.mono, ?_⟩, hy, rfl⟩
  · exact hf.comp v.p
  · exact i.epi.comp v.epi (by exact Eq.trans (Eq.trans (Valid.tgt_p v) (obj_slice Y lo hi)) (Eq.symm (Eq.trans (on_iff.mp hf).left (obj_slice Y lo hi))))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- C06.Split.Return.Assembly.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
open Cardinal hiding mk
variable {W V : Coh} [W.Strict] [V.Strict]
variable {B : W.C.Ob} {R : Retention B} {F : W.Map V}
variable {I : Type 1} {A : W.Anchors I}
variable {k : Cardinal.{1}}

theorem cutSize (m : Mirror R A F) (x) :
    V.cutSize (image A F x) ≤ W.cutSize (A.bun x * B) := by
  (focus (rewrite [Coh.cutSize, Coh.cutSize, eta_image, W.η.ob_mul]; rotate_left; exact Map.dom_all W.η (A.bun x); exact Map.dom_all W.η B; try with_reducible rfl))
  exact Cardinal.mk_le_of_injective
    (f := fun u => ⟨m.cut x u.val, m.limit u.property⟩)
    (fun u v e => Subtype.ext ((m.inj u.property v.property).mp (congrArg Subtype.val e)))

def Cover (A : W.Anchors I) (F : W.Map V) : Prop :=
  ∀ X : V.G.Ob, ∃ x, ∃ s : V.G.Slice,
    s.Valid ∧ s.host = fiber A F x ∧ s.obj = X
section
variable {P : Carpet (studio I)} (r : P.Realization V)

def Matched (A : W.Anchors I) (F : W.Map V) : Prop :=
  ∀ x, ∃ f, ((Sheet.Arr.On f (image A F x) (r.anchors.bun x))) ∧ f.Iso
variable {r}

theorem matched_iso (e : Matched r A F) {x} (l : r.Link x) :
    ∃ f, ((Sheet.Arr.On f (r.bun l) (image A F x))) ∧ f.Iso := by
  obtain ⟨f,hf,if'⟩ := e x
  rw [r.anchors_bun] at hf
  obtain ⟨g,hg,ig,-⟩ := r.alias_iso l (r.mark x)
  exact ⟨(Sheet.Arr.comp f.inv g), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp f.inv g) (Arr.on_iff.mp hg).left, Eq.trans (Arr.tgt_comp f.inv g) (Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hf).left)⟩, by exact Arr.Iso.comp (Arr.Iso.inv if') ig (Eq.trans (Arr.on_iff.mp hg).right (Eq.symm (Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hf).right)))⟩

theorem matched_generic (e : Matched r A F) {x} (l : r.Link x) :
    ∃ f, ((Sheet.Arr.On f (r.ob l) (fiber A F x))) ∧ f.Iso := by
  obtain ⟨f,hf,i⟩ := matched_iso e l
  rw [← r.eta, ← eta_image]
  exact ⟨V.η.arr f, by exact Arr.on_iff.mpr ⟨Eq.trans (V.η.src_arr f) (congrArg (fun x => V.η.5 x) (Arr.on_iff.mp hf).left), Eq.trans (V.η.tgt_arr f) (congrArg (fun x => V.η.5 x) (Arr.on_iff.mp hf).right)⟩, by exact Map.iso_arr V.η i (Map.dom_all V.η f.src)⟩

theorem cover_of (e : Matched r A F) (g : r.Generated) : Cover A F := by
  intro X
  obtain ⟨x,l,a,b,t,-,-,ht,it⟩ := g X
  obtain ⟨f,hf,i⟩ := matched_generic e l
  refine ⟨x, ⟨_, (r.ob l).sub b, _, (Sheet.Arr.comp f ((r.ob l).incl b)), (Sheet.Arr.comp t ((r.ob l).cls a b))⟩, ?_, rfl, rfl⟩
  constructor <;> dsimp <;> (first | exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp f ((r.ob l).incl b)) (Ob.src_incl (r.ob l) b), Eq.trans (Arr.tgt_comp f ((r.ob l).incl b)) (Arr.on_iff.mp hf).right⟩ | exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp t ((r.ob l).cls a b)) (Ob.src_cls (r.ob l) a b), Eq.trans (Arr.tgt_comp t ((r.ob l).cls a b)) (Arr.on_iff.mp ht).right⟩ | exact Arr.Mono.comp (Arr.Iso.mono i) (Ob.mono_incl (r.ob l) b) (Eq.trans (Ob.tgt_incl (r.ob l) b) (Eq.symm (Arr.on_iff.mp hf).left)) | exact Arr.Epi.comp (Arr.Iso.epi it) (Ob.epi_cls (r.ob l) a b) (Eq.trans (Ob.tgt_cls (r.ob l) a b) (Eq.symm (Arr.on_iff.mp ht).left)))
end

theorem weight_of (h : R.Good) (m : Mirror R (palette W) F)
    {P : Carpet (studio {X // W.Bundle X})} {r : P.Realization V}
    (e : Matched r (palette W) F) (spans : r.Spans) (hk : ℵ₀ ≤ k) (w : W.Weight k) :
    V.Weight k := by
  obtain ⟨s,size,valid,ess⟩ := w.bundle
  apply spans.weight hk (fun i : s => F.c.ob i.val) size
  · rintro ⟨X,hX⟩
    have b := valid X hX
    exact (m.cutSize (spot b)).trans (w.cut (X * B) (b.mul h.anchor))
  · intro x
    obtain ⟨X,hX,g,hg,i⟩ := ess _ ((palette W).bundle x)
    obtain ⟨f,hf,j⟩ := matched_iso e (r.mark x)
    unfold image at hf
    refine ⟨r.mark x, ⟨X,hX⟩, (Sheet.Arr.comp (F.c.arr g) f), ?_, by exact Arr.Iso.comp (Map.iso_arr F.c i (Map.dom_all F.c g.src)) j (Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Eq.trans (F.c.src_arr g) (congrArg (fun x => F.c.5 x) (Arr.on_iff.mp hg).left))))⟩
    dsimp
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (F.c.arr g) f) (Arr.on_iff.mp hf).left, Eq.trans (Arr.tgt_comp (F.c.arr g) f) (Eq.trans (F.c.tgt_arr g) (congrArg (fun x => F.c.5 x) (Arr.on_iff.mp hg).right))⟩

theorem extend [ComparisonTheory] [Carpet.RealizationTheory] [Freshness]
    [W.Metric] [W.G.FreeShape] [W.Trimmed] [W.Dense] [W.TensorCompat]
    (infPlaces : W.InfPlaces) (hk : ℵ₀ ≤ k) (w : W.Weight k) (h : R.Good) :
    ∃ (V : Coh) (_ : V.Core) (F : W.Strong V),
      Nonempty (Mirror R (palette W) F.toMap) ∧ Cover (palette W) F.toMap ∧ V.Weight k := by
  obtain ⟨P,ready,upper,next⟩ := h.integrate palette_covers
  obtain ⟨Z,s,metric,dense,_,shape,c,r,g,spans⟩ := Carpet.RealizationTheory.realize ready
  obtain ⟨F,⟨m⟩,e⟩ := next Z r.anchors r.view r.view_exact
  have := c upper
  have := Freshness.tilt (Freshness.push F infPlaces)
  let : Z.Core := { free := shape }
  let F' := F.asStrong infPlaces (fun _ b => m.slope h (spot b))
  exact ⟨Z, inferInstance, F', ⟨m⟩, cover_of e g, weight_of h m e spans hk w⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict]
variable {B : W.C.Ob} {R : Retention B} {A : W.Anchors I} {F : W.Map V}
variable (m : Mirror R A F)
variable {x y z : Expr I} {n : ℕ}

structure Twins (x) (u v) : Prop where
  limit : u ≤ limitCut A F x
  eqn : m.cut x u = v

theorem twins {u} (hu : u ≤ limitCut A F x) : m.Twins x u (m.cut x u) := ⟨hu,rfl⟩
namespace Twins
variable {m} {u w : V.G.Cut} {v t : W.G.Cut}

theorem limit_old (h : m.Twins x u v) : v ≤ (A.host x * gen B).full := by
  rw [← h.eqn]
  exact m.limit h.limit

theorem length (h : m.Twins x u v) : len u = len v := by
  rw [← h.eqn]
  exact (m.len_cut h.limit).symm

theorem mono (h : m.Twins x u v) (k : m.Twins x w t) (le : u ≤ w) : v ≤ t := by
  rw [← h.eqn, ← k.eqn]
  exact m.mono k.limit le

theorem inf (h : m.Twins x u v) (k : m.Twins x w t) : m.Twins x (u ⊓ w) (v ⊓ t) :=
  ⟨inf_le_left.trans h.limit, by rw [m.inf h.limit k.limit, h.eqn, k.eqn]⟩

theorem sup (h : m.Twins x u v) (k : m.Twins x w t) : m.Twins x (u ⊔ w) (v ⊔ t) :=
  ⟨sup_le h.limit k.limit, by rw [m.sup h.limit k.limit, h.eqn, k.eqn]⟩

theorem left (h : m.Twins y u v) (x) :
    m.Twins (x*y) (limitCut A F x * u) (A.top x * v) :=
  ⟨limit_prod le_rfl h.limit, by rw [m.left _ h.limit, h.eqn]⟩

theorem mixed (h : m.Twins y u v) (k : t ≤ A.top x) :
    m.Twins (x*y) (F.g.cut t * u) (t * v) :=
  ⟨limit_prod (Mirror.limit_old F k) h.limit, by rw [m.mixed k h.limit, h.eqn]⟩

theorem fold (s : Finset (Fin n)) {f g}
    (h : m.Twins x u v) (k : ∀ j, m.Twins x (f j) (g j)) :
    m.Twins x (s.fold (· ⊓ ·) u f) (s.fold (· ⊓ ·) v g) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj, Finset.fold_insert hj]
    exact (k j).inf ih
end Twins
variable {D : W.G.Cut} {K K' : Fin n → W.G.Cut} {r : ℝ}

theorem twins_spect
    (hD : D ≤ A.top (x*y)) (hK : ∀ j, K j ≤ A.top x)
    {a a' b b' M M' Z Z'}
    (ha : m.Twins z a a') (hb : m.Twins z b b')
    (hM : m.Twins (y*z) M M') (hZ : ∀ j, m.Twins (y*z) (Z j) (Z' j)) :
    m.Twins (x*(y*z))
      (spectSlice (fiber A F x) (fiber A F y) (F.g.cut D) (F.g.cut ∘ K) a b M Z)
      (spectSlice (A.host x) (A.host y) D K a' b' M' Z') := by
  unfold spectSlice
  rw [← fiber_mul, ← A.host_mul]
  refine Twins.fold _ (Twins.inf ?_ (hM.left x)) fun j =>
    ((hb.left y).mixed (hK j)).sup ((hZ j).left x)
  rw [← mul_assoc]
  exact (hb.mixed hD).sup (ha.left (x*y))
include m

theorem spectOn
    (hD : D ≤ (A.host x * A.host y).full) (hK : ∀ j, K j ≤ (A.host x).full)
    (hK' : ∀ j, K' j ≤ (A.host x).full)
    (h : SpectOn (A.host x) (A.host y) D K K' r (A.host z * gen B)) :
    SpectOn (fiber A F x) (fiber A F y) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K')
      r (fiber A F z) := by
  rw [← A.host_mul] at hD
  intro a b ab b_le M Z la ub lz uz
  have ha := m.twins (ab.trans b_le)
  have hb := m.twins b_le
  have ha' := ha.left y
  have hb' := hb.left y
  have hM := m.twins (ub.trans hb'.limit)
  have hZ := fun j => m.twins ((uz j).trans hb'.limit)
  rw [(m.twins_spect hD hK ha hb hM hZ).length,
      (m.twins_spect hD hK' ha hb hM hZ).length, ha.length, hb.length]
  exact h _ _ (ha.mono hb ab) hb.limit_old _ _
    (ha'.mono hM la) (hM.mono hb' ub)
    (fun j => ha'.mono (hZ j) (lz j)) (fun j => (hZ j).mono hb' (uz j))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W D V : Coh} [W.Core] [D.Core] [V.Core]
variable {B : W.C.Ob} {R : Retention B} {A : W.Anchors I}
section
variable (G : Strong D V) (F : Strong W D)

theorem limit_comp (A : W.Anchors I) (x) :
    G.g.cut (limitCut A F.toMap x) = limitCut A (G.comp F).toMap x :=
  G.g.cut_full (by exact Map.dom_all G.g (fiber A F.toMap x))

theorem limit_outer {u x} (hu : u ≤ limitCut A F.toMap x) :
    G.g.cut u ≤ limitCut A (G.comp F).toMap x :=
  G.g.cut_le_fullT hu

theorem reg_outer {u x} (hu : D.Reg (image A F.toMap x) u) :
    V.Reg (image A (G.comp F).toMap x) (G.g.cut u) := G.reg hu
variable [D.Dense] [D.Trimmed] [G.Trim]

def trim (m : Mirror R A (G.comp F).toMap) : Mirror R A F.toMap where
  cut x u := m.cut x (G.g.cut u)
  limit hu := m.limit (limit_outer G F hu)
  inf hu hv := by rw [G.g.cut_infT hu hv, m.inf (limit_outer G F hu) (limit_outer G F hv)]
  sup hu hv := by rw [G.g.cut_sup, m.sup (limit_outer G F hu) (limit_outer G F hv)]
  len_cut hu := (m.len_cut (limit_outer G F hu)).trans (G.len_cut hu)
  keep hu := m.keep (reg_outer G F hu)
  surj {x _} hw := by
    obtain ⟨v,hv,rfl⟩ := m.surj hw
    obtain ⟨u,hu,rfl⟩ := G.liftReg (A := image A F.toMap x) hv
    exact ⟨u,hu,rfl⟩
  deg hu := (G.deg hu).symm.trans (m.deg (reg_outer G F hu))
  left x hu := by rw [G.g.cut_mul, limit_comp, m.left x (limit_outer G F hu)]
  right y hu := by rw [G.g.cut_mul, limit_comp, m.right y (limit_outer G F hu)]
  old hw := m.old hw
end

theorem direct {H : Strong W V} (m : Mirror R A H.toMap) (hr : Returns H)
    {p : Strong W W → Prop} (hp : W.near.Eventually p) :
    ∃ (D : Coh) (_ : D.Core) (F : Strong W D) (K : Strong D W),
      Nonempty (Mirror R A F.toMap) ∧ p (K.comp F) := by
  obtain ⟨D,_,_,_,r,he⟩ := hr hp
  refine ⟨D,inferInstance,r.up,r.back,⟨trim r.via r.up ?_⟩,?_⟩
  · rw [r.out.eq]; exact m
  · rw [r.roundtrip_eq.eq]; exact he
section
variable {F : Strong W D} (m : Mirror R A F.toMap) (K : Strong D W)
variable {x y : Expr I} {w : W.G.Cut}

def send (x) (w) := K.g.cut (m.lift x w)

theorem back (hx : (K.comp F).c.ob (A.bun x) = A.bun x) :
    R.Back (A.bun x) (m.send K x) where
  reg hw := by
    rw [← hx]
    exact K.reg (m.reg_lift hw)
  deg hw := by
    conv_lhs => rw [← hx]
    exact (K.deg (m.reg_lift hw)).trans (m.lift_deg hw)
  length hw := (K.len_cut (limit_reg (m.reg_lift hw))).trans (m.lift_len hw)
  sup hw hz := by unfold send; rw [m.lift_sup hw hz, K.g.cut_sup]
  inf hw hz := by
    unfold send
    rw [m.lift_inf hw hz,
      K.g.cut_infT (limit_reg (m.reg_lift hw)) (limit_reg (m.reg_lift hz))]

theorem send_old (hw : W.Reg (A.bun x) w) (e : (K.comp F).g.cut w = w) :
    m.send K x (w * (gen B).full) = w := by
  rw [send, m.lift_old hw]
  exact e

theorem send_top (hx : (K.comp F).c.ob (A.bun x) = A.bun x) :
    K.g.cut (limitCut A F.toMap x) = A.top x := by
  rw [limit_comp, limitCut, ← eta_image, image, hx]

theorem send_right (hy : (K.comp F).c.ob (A.bun y) = A.bun y) (hw : R.Keep (A.bun x) w) :
    m.send K (x*y) (gcyl B (A.bun x) (A.bun y) w) = m.send K x w * A.top y := by
  unfold send
  rw [m.lift_right y hw, K.g.cut_mul, send_top K hy]

theorem send_left (hx : (K.comp F).c.ob (A.bun x) = A.bun x) (hw : R.Keep (A.bun y) w) :
    m.send K (x*y) (A.top x * w) = A.top x * m.send K y w := by
  unfold send
  rw [m.lift_left x hw, K.g.cut_mul, send_top K hx]
end

theorem pair {H : Strong W V} (m : Mirror R A H.toMap) (hr : Returns H)
    (x y : Expr I) {J : Type} (old : J → W.G.Cut)
    (ho : ∀ i, W.Reg (A.bun x * A.bun y) (old i)) :
    ∃ f g, R.Back (A.bun x) f ∧ R.Back (A.bun x * A.bun y) g ∧
      (∀ i, g (old i * (gen B).full) = old i) ∧
      (∀ w, R.Keep (A.bun x) w →
        g (gcyl B (A.bun x) (A.bun y) w) = f w * A.top y) ∧
      (x = y → ∀ w, R.Keep (A.bun x) w → g (A.top x * w) = A.top x * f w) := by
  have hall : W.near.Eventually fun E => ∀ i, E.g.cut (old i) = old i :=
    W.near_forall (fun _ => W.near_g_cut _)
  obtain ⟨_,_,_,K,⟨r⟩,hx,hy,hxy,hold⟩ := m.direct hr ((W.near_c_ob (A.bun x)).and
    ((W.near_c_ob (A.bun y)).and ((W.near_c_ob (A.bun (x*y))).and hall)))
  rw [← A.bun_mul] at ho ⊢
  refine ⟨_, _, r.back K hx, r.back K hxy, fun i => r.send_old K (ho i) (hold i),
    fun _ => r.send_right K hy, ?_⟩
  rintro rfl
  exact fun _ => r.send_left K hx

theorem returns {H : Strong W V} (m : Mirror R (palette W) H.toMap)
    (hr : Returns H) : R.Returns := by
  intro X Y hX hY _ old ho
  obtain ⟨f,g,hf,hg,h,hr',hl⟩ := m.pair hr (spot hX) (spot hY) old ho
  exact ⟨f,g,hf,hg,h,hr',by rintro rfl; exact hl rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Mirror
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log Mirror
variable {W V : Coh} [W.Core] [V.Core] {B : W.C.Ob} {R : Retention B}
variable {F : Strong W V}

theorem spect_at {I : Type 1} {A : W.Anchors I} (m : Mirror R A F.toMap)
    (cover : Cover A F.toMap) (x y : Expr I) : F.SpectAt (A.host x) (A.host y) := by
  intro n D K K' r h
  refine spectBound_of_on_slice ?_ ?_ ?_ (Set.range (fiber A F.toMap)) ?_ ?_
  · (focus (rewrite [← F.g.ob_mul]; rotate_left; exact Map.dom_all F.g (A.host x); exact Map.dom_all F.g (A.host y); try with_reducible rfl))
    exact F.g.cut_le_fullT h.d_le
  · exact fun j => F.g.cut_le_fullT (h.k_le j)
  · exact fun j => F.g.cut_le_fullT (h.k'_le j)
  · intro X
    obtain ⟨z,s,v,e,p⟩ := cover X
    exact ⟨s,v,⟨z,e.symm⟩,p⟩
  · rintro _ ⟨z,rfl⟩
    exact m.spectOn h.d_le h.k_le h.k'_le (h.on _)

theorem retentionTheory [ComparisonTheory] [Carpet.RealizationTheory] [Freshness] :
    RetentionTheory where
  returnsRetained W _ _ _ _ _ _ h := by
    have p : W.InfPlaces := InfPlaces.of_infinite W.place (fun _ _ => W.coprime)
    obtain ⟨k,s⟩ := Monster.some (W := W)
    obtain ⟨V,_,F,⟨m⟩,cover,w⟩ := extend p s.infinite s.weight h
    have spec : F.Spect := fun _ _ a b => spect_at m cover (spot a) (spot b)
    exact m.returns (s.returns F spec w)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C06.Split.Compare.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Scale
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L : Type*} [ValLat L] (p : Scale) (D : Deg L ℝ)

structure Roof (u y : ℕ → L) : Prop where
  reg (n) : D.Reg (y n)
  le : y ≤ u
  clamp {z : ℕ → L} : (∀ n, D.Reg (z n)) → z ≤ u → p.Below z y → ∀ t,
    p.Pre (fun n => D.score t (z n)) (fun n => D.score t (z n ⊓ y n))

structure Floor (x : ℕ → L) : Prop where
  reg (n) : D.Reg (x n)
  clamp {z : ℕ → L} : (∀ n, D.Reg (z n)) → p.Below x z → ∀ t,
    p.Pre (fun n => D.score t (z n)) (fun n => D.score t (z n ⊔ x n))

structure Peak (x y : ℕ → L) (σ : SLaw) (t : ℝ) (a : ℕ → L) : Prop where
  reg (n) : D.Reg (a n)
  lower : x ≤ a
  upper : a ≤ y
  opt (n) {z} : D.Reg z → x n ≤ z → z ≤ y n → D.score t z ≤ D.score t (a n)
  size (n) : len (a n) - len (x n) = σ.μ.real (Set.Ici t) * p.mass n

structure Profile (u x y : ℕ → L) (σ : SLaw) : Prop where
  floor : p.Floor D x
  roof : p.Roof D u y
  peak (t) : ∃ a, p.Peak D x y σ t a
variable {p D} [Bot L] {u x y x' y' : ℕ → L}

theorem Roof.inf (h : p.Roof D u y) (h' : p.Roof D u y') (hD : D.Law) :
    p.Roof D u (y ⊓ y') where
  reg n := hD.inf (h.reg n) (h'.reg n)
  le := inf_le_left.trans h.le
  clamp {z} hz hle hb t := by
    refine (h.clamp hz hle (hb.trans_of_le inf_le_left) t).trans ?_
    simp only [Pi.inf_apply, ← inf_assoc]
    exact h'.clamp (z := z ⊓ y) (fun n => hD.inf (hz n) (h.reg n))
      (inf_le_left.trans hle) ((hb.trans_of_le inf_le_right).of_le_trans inf_le_left) t

theorem Floor.sup (h : p.Floor D x) (h' : p.Floor D x') (hD : D.Law) :
    p.Floor D (x ⊔ x') where
  reg n := hD.sup (h.reg n) (h'.reg n)
  clamp {z} hz hb t := by
    refine (h.clamp hz (hb.of_le_trans le_sup_left) t).trans ?_
    simp only [Pi.sup_apply, ← sup_assoc]
    exact h'.clamp (z := z ⊔ x) (fun n => hD.sup (hz n) (h.reg n))
      ((hb.of_le_trans le_sup_right).trans_of_le le_sup_left) t

private theorem sort_score (hD : D.Law) {a b : L} (ha : D.Reg a) (hb : D.Reg b)
    (t s : ℝ) :
    (t - s) * gap a b ≤
      D.score t (a ⊓ b) + D.score s (a ⊔ b) - (D.score t a + D.score s b) := by
  rw [sub_mul]
  nth_rw 1 [gap_eq]
  rw [gap_eq_sup]
  unfold Deg.score
  linear_combination hD.supermod ha hb

theorem roof_of_bound (hD : D.Law) (hy : ∀ n, D.Reg (y n)) (hle : y ≤ u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ t, ∃ s ≥ t, ∀ n z, D.Reg z → y n ≤ z → z ≤ u n →
      D.score s z - D.score s (y n) ≤ ε * p.mass n) :
    p.Roof D u y where
  reg := hy
  le := hle
  clamp {z} hz hzu hb t := by
    refine Pre.of_forall_add fun ε hε => ?_
    obtain ⟨s, hs, hbound⟩ := h ε hε t
    refine (hb.gap_pre.const_mul_zero (sub_nonneg.mpr hs)).of_sub_le fun n => ?_
    linear_combination sort_score hD (hz n) (hy n) t s +
      hbound n _ (hD.sup (hz n) (hy n)) le_sup_right (sup_le (hzu n) (hle n))

theorem floor_of_bound (hD : D.Law) (hx : ∀ n, D.Reg (x n))
    (h : ∀ ε : ℝ, 0 < ε → ∀ t, ∃ s ≤ t, ∀ n z, D.Reg z → z ≤ x n →
      D.score s z - D.score s (x n) ≤ ε * p.mass n) :
    p.Floor D x where
  reg := hx
  clamp {z} hz hb t := by
    refine Pre.of_forall_add fun ε hε => ?_
    obtain ⟨s, hs, hbound⟩ := h ε hε t
    refine (hb.gap_pre.const_mul_zero (sub_nonneg.mpr hs)).of_sub_le fun n => ?_
    rw [sup_comm]
    linear_combination sort_score hD (hx n) (hz n) s t +
      hbound n _ (hD.inf (hx n) (hz n)) inf_le_left
variable {σ τ : SLaw} {t s : ℝ} {a b : ℕ → L}
open MeasureTheory Filter Set

private theorem tail_approx (τ : SLaw) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s < t, τ.μ.real (Ici s) - τ.μ.real (Ici t) ≤ ε := by
  obtain ⟨w, hw, hlt, lim⟩ := exists_seq_strictMono_tendsto t
  have eq : (⋂ n, Ici (w n)) = Ici t := by
    ext z
    rw [mem_iInter]
    exact ⟨fun hz => le_of_tendsto' lim hz, fun hz n => (hlt n).le.trans hz⟩
  have lim' := tendsto_measure_iInter_atTop (μ := τ.μ) (s := fun n => Ici (w n))
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ le => Ici_subset_Ici.mpr (hw.monotone le)) ⟨0, measure_ne_top _ _⟩
  rw [eq] at lim'
  have tlim := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim').sub_const
    (τ.μ (Ici t)).toReal
  rw [sub_self] at tlim
  obtain ⟨n, hn⟩ := (tlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hlt n, hn.le⟩
namespace Profile
variable (h : p.Profile D u x y σ) (h' : p.Profile D u x' y' τ) (hD : D.Law)
  (hx : p.Near x x') (hy : p.Near y y')
include h h' hD hx hy

theorem sort (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ s b)
    (hst : s < t) : p.Below a b := by
  have h₁ : p.Pre (fun n => D.score t (a n ⊓ b n)) (fun n => D.score t (a n)) :=
    (h.floor.clamp (z := a ⊓ b) (fun n => hD.inf (ha.reg n) (hb.reg n))
      (Below.below_inf (.of_le ha.lower) (hx.1.trans_of_le hb.lower)) t).trans_of_le
      (fun n => ha.opt n (hD.sup (hD.inf (ha.reg n) (hb.reg n)) (h.floor.reg n))
        le_sup_right
        ((sup_le inf_le_left (ha.lower n)).trans (ha.upper n)))
  have h₂ : p.Pre (fun n => D.score s (a n ⊔ b n)) (fun n => D.score s (b n)) :=
    (h'.roof.clamp (z := a ⊔ b) (fun n => hD.sup (ha.reg n) (hb.reg n))
      (sup_le (ha.upper.trans h.roof.le) (hb.upper.trans h'.roof.le))
      ((hy.1.of_le_trans ha.upper).sup_below (.of_le hb.upper)) s).trans_of_le
      (fun n => hb.opt n (hD.inf (hD.sup (ha.reg n) (hb.reg n)) (h'.roof.reg n))
        ((hb.lower n).trans (le_inf le_sup_right (hb.upper n)))
        inf_le_right)
  exact Pre.of_const_mul_zero (sub_pos.mpr hst)
    ((h₁.add h₂).of_sub_le fun n => by rw [sub_zero]; exact sort_score hD (ha.reg n) (hb.reg n) _ _)

theorem below_peak (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ t b) :
    p.Below a b := by
  refine Pre.of_forall_pos fun ε hε => ?_
  obtain ⟨s, hst, hsmall⟩ := tail_approx τ t hε
  obtain ⟨c, hc⟩ := h'.peak s
  have hac := h.sort h' hD hx hy ha hc hst
  have hbc := h'.sort h' hD (.refl _ _) (.refl _ _) hb hc hst
  refine (hac.gap_pre.add_err hbc.gap_pre).of_sub_le fun n => ?_
  unfold mul
  linear_combination gap_triangle (a n) (c n) (b n) +
    gap_sub_rev (c n) (b n) + hc.size n - hb.size n +
    mul_le_mul_of_nonneg_right hsmall (p.mass_pos n).le

theorem near_peak (ha : p.Peak D x y σ t a) (hb : p.Peak D x' y' τ t b) :
    p.Near a b :=
  ⟨h.below_peak h' hD hx hy ha hb, h'.below_peak h hD hx.symm hy.symm hb ha⟩

theorem tail_le (t : ℝ) : σ.μ.real (Ici t) ≤ τ.μ.real (Ici t) := by
  obtain ⟨a, ha⟩ := h.peak t
  obtain ⟨b, hb⟩ := h'.peak t
  refine pre_mul_iff.mp (((h.below_peak h' hD hx hy ha hb).len_pre.add
    hx.2.len_pre).of_sub_le fun n => ?_)
  unfold mul
  rw [← ha.size, ← hb.size]
  exact le_of_eq (by ring)

theorem compare : σ = τ :=
  SLaw.ext (Measure.ext_of_Ici _ _ fun t =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (le_antisymm (h.tail_le h' hD hx hy t) (h'.tail_le h hD hx.symm hy.symm t)))
end Profile
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Scale
end
end
end

-- C06.Split.SightAPI.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Coh Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {W : Coh} {p : Scale} {u : ℕ → W.G.Cut}
namespace Scale

structure Frame (p : Scale) (A : W.C.Ob) (x y : ℕ → W.G.Cut) (σ : SLaw) : Prop where
  box (n) : Box A (x n) (y n)
  law (n) : cellLaw A (x n) (y n) = p.mass n • σ
namespace Frame
variable [W.Metric] {A : W.C.Ob} {x y : ℕ → W.G.Cut} {σ : SLaw}

lemma roof (h : p.Frame A x y σ) : p.Roof (W.D A) y x := by
  refine roof_of_bound ?_ (fun n ↦ (h.box n).left) (fun n ↦ (h.box n).le) ?_
  · exact (h.box 0).bundle.good.toLaw
  intro ε he t
  obtain ⟨s, ts, hs⟩ := ((eventually_ge_atTop t).and
    (σ.call_tail.eventually (gt_mem_nhds he))).exists
  refine ⟨s, ts, fun n _ hz l r ↦ ((h.box n).le_call s hz l r).trans ?_⟩
  rw [h.law, SLaw.call_smul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (p.mass_pos n).le

lemma floor (h : p.Frame A ⊥ y σ) : p.Floor (W.D A) y := by
  refine floor_of_bound (h.box 0).bundle.good.toLaw (fun n ↦ (h.box n).right) ?_
  intro ε he t
  obtain ⟨s, st, hs⟩ := ((eventually_le_atBot t).and
    (σ.put_tail.eventually (gt_mem_nhds he))).exists
  refine ⟨s, st, fun n _ hz r ↦ ((h.box n).le_put s hz bot_le r).trans ?_⟩
  rw [h.law, SLaw.put_smul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (p.mass_pos n).le

lemma at_peak (h : p.Frame A x y σ) (t) :
    p.Peak (W.D A) x y σ t (fun n ↦ peak A (x n) (y n) t) where
  reg n := ((h.box n).lower t).right
  lower n := ((h.box n).lower t).le
  upper n := ((h.box n).upper t).le
  opt n := (h.box n).score_le t
  size n := by rw [(h.box n).tail, h.law, SLaw.μ_smul, MeasureTheory.measureReal_nnreal_smul_apply,
    mul_comm]

lemma profile (h : p.Frame A x y σ) (l : p.Floor (W.D A) x) (r : p.Roof (W.D A) u y) :
    p.Profile (W.D A) u x y σ :=
  ⟨l, r, fun t ↦ ⟨_, h.at_peak t⟩⟩
end Frame
end Scale
namespace Sight
variable {B C D P Q : W.C.Ob} {L : Sight B} {R : Sight C} {x x' y y' : W.G.Cut}

def sky (P B : W.C.Ob) : W.G.Cut := (gen P).full * (gen B).full

def ceiling (P : W.C.Ob) (u : ℕ → W.G.Cut) : ℕ → W.G.Cut := fun n ↦ (gen P).full * u n

structure Window (L : Sight B) (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  lo : L.Sees P x
  hi : L.Sees P y
  le : x ≤ y
namespace Good
variable (g : L.Good D u)
include g

lemma bot (a : W.Bundle P) : L.Sees P ⊥ := by simpa using g.old a.reg_bot

lemma view_bot (a : W.Bundle P) : L.view P ⊥ = ⊥ := by
  funext n; simpa using g.old_view a.reg_bot n

lemma low (hx : L.Sees P x) : L.Window P ⊥ x :=
  ⟨g.bot (g.bundle hx), hx, bot_le⟩

lemma sees_sky (a : W.Bundle P) : L.Sees P (sky P B) := g.old a.reg_full

lemma view_sky (a : W.Bundle P) : L.view P (sky P B) = ceiling P u := funext (g.old_view a.reg_full)

lemma box (w : L.Window P x y) : Box (P*B) x y :=
  ⟨g.reg w.lo, g.reg w.hi, w.le⟩

lemma mono (w : L.Window P x y) : L.view P x ≤ L.view P y :=
  inf_eq_left.mp (by rw [← g.view_inf w.lo w.hi, inf_eq_left.mpr w.le])

lemma measured (w : L.Window P x y) (n) : Box (P*D) (L.view P x n) (L.view P y n) :=
  ⟨g.reg_view w.lo n, g.reg_view w.hi n, g.mono w n⟩

lemma window_left (a : W.Bundle P) (w : L.Window Q x y) :
    L.Window (P*Q) ((gen P).full * x) ((gen P).full * y) :=
  ⟨g.left a w.lo, g.left a w.hi, mul_le_mul' le_rfl w.le⟩
variable [W.Strict]

lemma le (hx : L.Sees P x) : x ≤ (gen P * gen B).full := gen_mul P B ▸ (g.reg hx).le

lemma high (hx : L.Sees P x) : L.Window P x (sky P B) :=
  ⟨hx, g.sees_sky (g.bundle hx), by rw [sky, ← Ob.full_mul]; exact g.le hx⟩

lemma bounded (hx : L.Sees P x) : L.view P x ≤ ceiling P u :=
  (g.mono (g.high hx)).trans_eq (g.view_sky (g.bundle hx))

lemma insert_cyl (hx : L.Sees P x) (a : W.Bundle Q) : L.Sees (P*Q) (gcyl B P Q x) :=
  g.map (W.isom_swap a (g.bundle hx)).toIntegral (g.left a hx)

lemma window_cyl (w : L.Window P x y) (a : W.Bundle Q) :
    L.Window (P*Q) (gcyl B P Q x) (gcyl B P Q y) :=
  ⟨g.insert_cyl w.lo a, g.insert_cyl w.hi a, cyl_mono w.le⟩
end Good

structure Exact (L : Sight B) (D : W.C.Ob) (u : ℕ → W.G.Cut) (p : Scale) : Prop
    extends L.Good D u where
  law {P : W.C.Ob} {x y : W.G.Cut} : L.Window P x y → ∀ n,
    cellLaw (P*D) (L.view P x n) (L.view P y n) = p.mass n • cellLaw (P*B) x y
namespace Exact
variable (g : L.Exact D u p)
include g

lemma frame (w : L.Window P x y) :
    p.Frame (P*D) (L.view P x) (L.view P y) (cellLaw (P*B) x y) :=
  ⟨g.measured w, g.law w⟩
variable [W.Metric]

lemma scales : L.Scales p := by
  intro P x hx n
  have e := congrArg SLaw.mass (g.law (g.low hx) n)
  rwa [g.view_bot (g.bundle hx), Pi.bot_apply, mass_low (g.reg_view hx n),
    SLaw.mass_smul, mass_low (g.reg hx), mul_comm] at e

lemma dist_view (hx : L.Sees P x) (hy : L.Sees P y) (n) :
    dist (L.view P x n) (L.view P y n) = p.mul (dist x y) n := by
  rw [Cut.dist_eq, d1_eq_sub, ← Pi.sup_apply, ← Pi.inf_apply,
    ← g.view_sup hx hy, ← g.view_inf hx hy,
    g.scales (g.sup hx hy), g.scales (g.inf hx hy), Scale.mul, Cut.dist_eq, d1_eq_sub, sub_mul]

lemma floor (hx : L.Sees P x) : p.Floor (W.D (P*D)) (L.view P x) := by
  have f := g.frame (g.low hx)
  rw [g.view_bot (g.bundle hx)] at f
  exact f.floor

lemma peak_view (w : L.Window P x y) (t) :
    p.Peak (W.D (P*D)) (L.view P x) (L.view P y) (cellLaw (P*B) x y) t
      (L.view P (peak (P*B) x y t)) := by
  suffices L.view P (peak (P*B) x y t) =
      fun n ↦ peak (P*D) (L.view P x n) (L.view P y n) t from
    this.symm ▸ (g.frame w).at_peak t
  have z := g.opt w.lo w.hi w.le t
  have l : L.Window P x (peak (P*B) x y t) := ⟨w.lo, z, ((g.box w).lower t).le⟩
  have r : L.Window P (peak (P*B) x y t) y := ⟨z, w.hi, ((g.box w).upper t).le⟩
  exact funext fun n ↦ ((g.box w).peak_smul (g.measured l n) (g.measured r n)
    (g.law w n) (g.law l n)).symm
variable [W.Strict]

lemma roof (hx : L.Sees P x) : p.Roof (W.D (P*D)) (ceiling P u) (L.view P x) := by
  rw [← g.view_sky (g.bundle hx)]
  exact (g.frame (g.high hx)).roof

lemma profile (w : L.Window P x y) :
    p.Profile (W.D (P*D)) (ceiling P u) (L.view P x) (L.view P y) (cellLaw (P*B) x y) :=
  (g.frame w).profile (g.floor w.lo) (g.roof w.hi)
end Exact
variable [W.Strict]
namespace Coupled
variable (h : L.Coupled R D u p)
include h

omit [W.Strict] in
lemma mixed_bot_left (a : W.Bundle P) (b : W.Bundle Q) (y) : mixed L R P Q ⊥ y = ⊥ := by
  rw [mixed, gcyl, cyl_bot, h.left.view_bot (a.mul b), bot_inf_eq]

omit [W.Strict] in
lemma mixed_bot_right (a : W.Bundle P) (b : W.Bundle Q) (x) : mixed L R P Q x ⊥ = ⊥ := by
  rw [mixed, show (gen P).full * ⊥ = ⊥ by simp, h.right.view_bot (a.mul b), inf_bot_eq]

private lemma mixed_unit_left (hy : R.Sees Q y) :
    mixed L R 1 Q (sky 1 B) y = R.view Q y := by
  rw [mixed, one_mul, sky, gcyl, cyl_prod le_rfl le_rfl]
  have e : (gen (W := W) 1).full = 1 := by rw [gen, W.η.ob_one, Ob.full_one]
  rw [e, one_mul, one_mul, ← sky, h.left.view_sky (h.right.bundle hy)]
  exact inf_eq_right.mpr (h.right.bounded hy)

private lemma mixed_unit_right (hx : L.Sees P x) :
    mixed L R P 1 x (sky 1 C) = L.view P x := by
  have e : gen (W := W) 1 = 1 := W.η.ob_one
  rw [mixed, mul_one, sky, gcyl, e, Ob.full_one, one_mul, cyl_one (h.left.le hx), ← sky,
    h.right.view_sky (h.left.bundle hx)]
  exact inf_eq_left.mpr (h.left.bounded hx)
variable [W.Metric]

omit h in
private lemma law_unit (g : L.Good D u) : cellLaw (1*B) ⊥ (sky 1 B) = 1 := by
  rw [sky, ← Ob.full_mul, ← gen_mul, one_mul, cellLaw_full g.anchor, g.slope]

lemma exLeft : L.Exact D u p where
  toGood := h.left
  law w n := by
    have z := h.right.low (h.right.sees_sky W.bundle_one)
    have e := h.law w.lo w.hi w.le z.lo z.hi z.le n
    rwa [law_unit h.right, mul_one, h.mixed_bot_right (h.left.bundle w.lo) W.bundle_one,
      Pi.bot_apply, sup_bot_eq, h.mixed_unit_right w.lo, h.mixed_unit_right w.hi, mul_one] at e

lemma exRight : R.Exact D u p where
  toGood := h.right
  law w n := by
    have z := h.left.low (h.left.sees_sky W.bundle_one)
    have e := h.law z.lo z.hi z.le w.lo w.hi w.le n
    rwa [law_unit h.left, one_mul, h.mixed_bot_left W.bundle_one (h.right.bundle w.lo),
      Pi.bot_apply, bot_sup_eq, h.mixed_unit_left w.lo, h.mixed_unit_left w.hi, one_mul] at e

lemma degLaw (a : W.Bundle P) : (W.D (P*D)).Law :=
  (a.mul (h.cap 0).bundle).good.toLaw

omit [W.Metric] in
private lemma frame (v : L.Window P x x') (w : R.Window Q y y') :
    p.Frame (P*Q*D)
      (mixed L R P Q x y' ⊔ mixed L R P Q x' y) (mixed L R P Q x' y')
      (cellLaw (P*B) x x' * cellLaw (Q*C) y y') where
  law := h.law v.lo v.hi v.le w.lo w.hi w.le
  box n :=
    have l := h.left.measured (h.left.window_cyl v (h.right.bundle w.lo)) n
    have r := h.right.measured (h.right.window_left (h.left.bundle v.lo) w) n
    ⟨(l.left.inf r.right).sup (l.right.inf r.left), l.right.inf r.right,
     sup_le (inf_le_inf l.le le_rfl) (inf_le_inf le_rfl r.le)⟩

private lemma floor (hx : L.Sees P x) (hy : R.Sees Q y) :
    p.Floor (W.D (P*Q*D)) (mixed L R P Q x y) := by
  have a := h.left.bundle hx
  have b := h.right.bundle hy
  have f := h.frame (h.left.low hx) (h.right.low hy)
  rw [h.mixed_bot_left a b, h.mixed_bot_right a b, sup_idem] at f
  exact f.floor

lemma mixed_profile (v : L.Window P x x') (w : R.Window Q y y') :
    p.Profile (W.D (P*Q*D)) (ceiling (P*Q) u)
      (mixed L R P Q x y' ⊔ mixed L R P Q x' y) (mixed L R P Q x' y')
      (cellLaw (P*B) x x' * cellLaw (Q*C) y y') := by
  have a := h.left.bundle v.hi
  have b := h.right.bundle w.hi
  have d := h.degLaw (a.mul b)
  exact (h.frame v w).profile
    ((h.floor v.lo w.hi).sup (h.floor v.hi w.lo) d)
    ((h.exLeft.roof (h.left.insert_cyl v.hi b)).inf
      (h.exRight.roof (h.right.left a w.hi)) d)
end Coupled
end Sight
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.SightFinish.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Sight.Coupled
open Coh Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {W : Coh} {p : Scale} {u : ℕ → W.G.Cut}
  {B C D P Q : W.C.Ob} {L : Sight B} {R : Sight C} {x x' y y' : W.G.Cut}
  (h : L.Coupled R D u p)
include h

lemma old (hx : W.Reg P x) :
    Match L R p P (x * (gen B).full) (x * (gen C).full) := by
  refine ⟨h.left.old hx, h.right.old hx, ?_⟩
  rw [funext (h.left.old_view hx), funext (h.right.old_view hx)]
  exact Scale.Near.refl _ _

lemma bot (a : W.Bundle P) : Match L R p P ⊥ ⊥ := by simpa using h.old a.reg_bot

lemma inf (m : Match L R p P x y) (k : Match L R p P x' y') :
    Match L R p P (x ⊓ x') (y ⊓ y') := by
  refine ⟨h.left.inf m.left k.left, h.right.inf m.right k.right, ?_⟩
  rw [h.left.view_inf m.left k.left, h.right.view_inf m.right k.right]
  exact m.near.inf k.near

lemma sup (m : Match L R p P x y) (k : Match L R p P x' y') :
    Match L R p P (x ⊔ x') (y ⊔ y') := by
  refine ⟨h.left.sup m.left k.left, h.right.sup m.right k.right, ?_⟩
  rw [h.left.view_sup m.left k.left, h.right.view_sup m.right k.right]
  exact m.near.sup k.near

lemma match_left (a : W.Bundle P) (m : Match L R p Q x y) :
    Match L R p (P*Q) ((gen P).full * x) ((gen P).full * y) := by
  refine ⟨h.left.left a m.left, h.right.left a m.right, ?_⟩
  refine m.near.of_lipschitz (gen P).rk_nonneg fun n ↦ ?_
  rw [h.left.view_left a m.left, h.right.view_left a m.right, ← Cut.dist_eq, ← Cut.dist_eq,
    Cut.dist_mul_left le_rfl (h.left.reg_view m.left n).le (h.right.reg_view m.right n).le]
  exact le_rfl

lemma match_map {g} (i : W.Integral P Q g) (m : Match L R p P x y) :
    Match L R p Q ((g * (gen B).id).map x) ((g * (gen C).id).map y) := by
  refine ⟨h.left.map i m.left, h.right.map i m.right, ?_⟩
  refine m.near.of_lipschitz zero_le_one fun n ↦ ?_
  rw [h.left.view_map i m.left, h.right.view_map i m.right, one_mul, ← Cut.dist_eq, ← Cut.dist_eq]
  exact Arr.dist_map_le ..

lemma liftPair (m : (L.retain R p).Keep P x) (k : (L.retain R p).Keep P x') (l : x ≤ x') :
    ∃ y y', Match L R p P x y ∧ Match L R p P x' y' ∧ L.Window P x x' ∧ R.Window P y y' := by
  obtain ⟨y, m⟩ := m
  obtain ⟨z, n⟩ := k
  have u := h.sup m n
  rw [sup_eq_right.mpr l] at u
  exact ⟨y, y ⊔ z, m, u, ⟨m.left, n.left, l⟩, ⟨m.right, u.right, le_sup_left⟩⟩
variable [W.Strict] [W.Metric]

lemma compare_law (m : Match L R p P x y) (k : Match L R p P x' y')
    (v : L.Window P x x') (w : R.Window P y y') :
    cellLaw (P*B) x x' = cellLaw (P*C) y y' :=
  (h.exLeft.profile v).compare (h.exRight.profile w)
    (h.degLaw (h.left.bundle v.lo)) m.near k.near

lemma compare_low (m : Match L R p P x y) :
    cellLaw (P*B) ⊥ x = cellLaw (P*C) ⊥ y :=
  h.compare_law (h.bot (h.left.bundle m.left)) m (h.left.low m.left) (h.right.low m.right)

lemma compare_peak (m : Match L R p P x y) (k : Match L R p P x' y')
    (v : L.Window P x x') (w : R.Window P y y') (t) :
    Match L R p P (peak (P*B) x x' t) (peak (P*C) y y' t) :=
  ⟨h.left.opt v.lo v.hi v.le t, h.right.opt w.lo w.hi w.le t,
   (h.exLeft.profile v).near_peak (h.exRight.profile w) (h.degLaw (h.left.bundle v.lo))
    m.near k.near (h.exLeft.peak_view v t) (h.exRight.peak_view w t)⟩

lemma deg_eq (m : Match L R p P x y) : W.deg (P*B) x = W.deg (P*C) y := by
  rw [← moment_low (h.left.reg m.left), h.compare_low m, moment_low (h.right.reg m.right)]

lemma len_eq (m : Match L R p P x y) : len x = len y := by
  rw [← mass_low (h.left.reg m.left), h.compare_low m, mass_low (h.right.reg m.right)]

lemma dist_eq (m : Match L R p P x y) (k : Match L R p P x' y') :
    dist x x' = dist y y' := by
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub,
    h.len_eq (h.inf m k), h.len_eq (h.sup m k)]

lemma match_limit (a : L.Sees P x) (b : R.Sees P y) {X Y : ℕ → W.G.Cut}
    (m : ∀ i, Match L R p P (X i) (Y i))
    (lx : Tendsto X atTop (𝓝 x)) (ly : Tendsto Y atTop (𝓝 y)) :
    Match L R p P x y := by
  refine ⟨a, b, .of_d1_pre (.of_forall_pos fun ε he ↦ ?_)⟩
  have t := ((tendsto_const_nhds (x := x)).dist lx).add (ly.dist (tendsto_const_nhds (x := y)))
  rw [dist_self, dist_self, add_zero] at t
  obtain ⟨i, hi⟩ := (t.eventually (gt_mem_nhds he)).exists
  have le : dist x (X i) + dist (Y i) y ≤ ε := hi.le
  refine (m i).near.d1_pre.of_sub_le fun n ↦ ?_
  rw [← Cut.dist_eq, ← Cut.dist_eq, sub_zero, sub_le_iff_le_add]
  refine (dist_triangle4 _ (L.view P (X i) n) (R.view P (Y i) n) _).trans ?_
  rw [h.exLeft.dist_view a (m i).left, h.exRight.dist_view (m i).right b]
  unfold Scale.mul
  linarith [mul_le_mul_of_nonneg_right le (p.mass_pos n).le]

lemma closed (a : W.Bundle P) :
    IsClosed {z : W.G.Cut × ℝ | (L.retain R p).Keep P z.1 ∧ z.2 ≤ W.deg (P*B) z.1} := by
  apply IsSeqClosed.isClosed
  intro X x hx lx
  choose Y m using show ∀ i, ∃ y, Match L R p P (X i).1 y from fun i ↦ (hx i).1
  have cy : CauchySeq Y := by
    refine Metric.cauchySeq_iff.mpr fun ε he ↦ ?_
    obtain ⟨N, k⟩ := Metric.cauchySeq_iff.mp lx.fst_nhds.cauchySeq ε he
    exact ⟨N, fun i hi j hj ↦ (h.dist_eq (m i) (m j)).symm.trans_lt (k i hi j hj)⟩
  obtain ⟨y, -, ly⟩ := IicComplete.complete (gen (P*C)).full _ cy
    (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem
      (fun i _ ↦ (h.right.reg (m i).right).le))))
  change Tendsto Y atTop (𝓝 y) at ly
  have l := (h.left.closed a).mem_of_tendsto lx
    (.of_forall fun i ↦ ⟨(m i).left, (hx i).2⟩)
  have r := (h.right.closed a).mem_of_tendsto (ly.prodMk_nhds lx.snd_nhds)
    (.of_forall fun i ↦ ⟨(m i).right, (hx i).2.trans_eq (h.deg_eq (m i))⟩)
  exact ⟨⟨y, h.match_limit l.1 r.1 m lx.fst_nhds ly⟩, l.2⟩

omit [W.Metric] in
lemma rectangle (a : L.Sees P x) {z} (m : Match L R p Q y z) :
    L.Sees (P*Q) (rect B P Q x y) ∧
      p.Near (L.view (P*Q) (rect B P Q x y)) (mixed L R P Q x z) := by
  have l := h.left.insert_cyl a (h.left.bundle m.left)
  have k := h.match_left (h.left.bundle a) m
  refine ⟨h.left.inf l k.left, ?_⟩
  rw [rect, h.left.view_inf l k.left]
  exact (Scale.Near.refl _ _).inf k.near

lemma grid (v : L.Window P x x') (m : (L.retain R p).Keep Q y) (k : (L.retain R p).Keep Q y')
    (le : y ≤ y') :
    cellLaw (P*Q*B) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') =
      cellLaw (P*B) x x' * cellLaw (Q*B) y y' := by
  obtain ⟨z, z', a, b, l, r⟩ := h.liftPair m k le
  obtain ⟨s, sn⟩ := h.rectangle v.lo b
  obtain ⟨t, tn⟩ := h.rectangle v.hi a
  obtain ⟨e, en⟩ := h.rectangle v.hi b
  have w : L.Window (P*Q) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') :=
    ⟨h.left.sup s t, e, sup_le (inf_le_inf (cyl_mono v.le) le_rfl)
      (inf_le_inf le_rfl (mul_le_mul' le_rfl le))⟩
  rw [h.compare_law a b l r]
  refine (h.exLeft.profile w).compare (h.mixed_profile v r)
    (h.degLaw (h.left.bundle e)) ?_ en
  rw [h.left.view_sup s t]
  exact sn.sup tn

lemma good : (L.retain R p).Good where
  anchor := h.left.anchor
  slope := h.left.slope
  bundle := by rintro _ _ ⟨_, a⟩; exact h.left.bundle a.left
  reg := by rintro _ _ ⟨_, a⟩; exact h.left.reg a.left
  old hx := ⟨_, h.old hx⟩
  inf := by rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, h.inf a b⟩
  sup := by rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, h.sup a b⟩
  left a := by rintro ⟨_, b⟩; exact ⟨_, h.match_left a b⟩
  map g := by rintro ⟨_, b⟩; exact ⟨_, h.match_map g b⟩
  closed := h.closed
  opt m k l t := by
    obtain ⟨_, _, a, b, v, w⟩ := h.liftPair m k l
    have d := h.left.box v
    have o := d.opt t
    exact ⟨⟨_, o.1.2⟩, ⟨_, h.compare_peak a b v w t⟩, (d.seg.opt_interval _).mpr o⟩
  grid := by rintro _ _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ l; exact h.grid ⟨a.left, b.left, l⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Sight.Coupled
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split

theorem sightTheory : SightTheory where
  apply h := ⟨h.exLeft.scales, h.exRight.scales, h.good⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C06.Split.ViewFinish.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Cut Arr Coh Label Filter TopologicalSpace
open scoped Topology
variable {W : Coh} [W.Strict]

private lemma GM (P Q : W.C.Ob) : gen (P*Q) = gen P * gen Q := by exact Map.ob_mul W.η (Map.dom_all W.η P) (Map.dom_all W.η Q)
variable {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}
  {d : Duel o} {s : Shore o} {P Q : W.C.Ob} {x y : W.G.Cut}

lemma Shore.sees_le (h : s.domain.Sees P x) : x ≤ (gen P * gen s.B).full := by
  rw [← GM]
  exact h.2.reg.le

lemma Shore.Valid.sound [MeasurableMul₂ G] [W.Metric] [W.TensorCompat]
    (v : s.Valid) : s.domain.Sound where
  anchor := v.bundle
  bundle h := h.1
  reg h := h.2.reg
  old h := ⟨h.bundle, v.inv_full.pad h⟩
  inf h k := ⟨h.1, h.2.inf k.2⟩
  sup h k := ⟨h.1, h.2.sup k.2⟩
  left a h := ⟨a.mul h.1, by rw [← pad_pad]; exact h.2.pad a.reg_full⟩
  map i h := ⟨i.right, v.inv_map i h.2⟩
  opt h k l t := ⟨h.1, (v.pad h.1).inv_peak ⟨h.2, k.2, l⟩ t⟩
  closed {P} a := by
    apply IsSeqClosed.isClosed
    intro f z h t
    obtain ⟨m, e⟩ := (Metric.closed (a.mul v.bundle)).mem_of_tendsto t
      (.of_forall fun n => ⟨(h n).1.2.reg, (h n).2⟩)
    have u : Tendsto (fun n => (gen o.A).full * (f n).1) atTop (𝓝 ((gen o.A).full * z.1)) := by
      have l := (tendsto_iff_dist_tendsto_zero.mp t.fst_nhds).const_mul (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (gen o.A).full)
      rw [mul_zero] at l
      exact tendsto_iff_dist_tendsto_zero.mpr (l.congr fun n =>
        (dist_mul_left le_rfl (h n).1.2.reg.le m.le).symm)
    exact ⟨⟨a, m, (s.pad P).U.isClosed_stable.mem_of_tendsto u
      (.of_forall fun n => (h n).1.2.stable)⟩, e⟩
namespace Duel
variable {F : ℕ → Set G}
section

lemma good (v : d.Valid) {B} {S : Sight B} (sound : S.toDomain.Sound)
    (slope : W.slope B = 1)
    (lift : W.C.Ob → W.G.Cut → W.G.Cut)
    (view : ∀ P x n, S.view P x n = lift P x ⊓ (gen P).full * d.cap F n)
    (reg : ∀ {P x}, S.Sees P x → W.Reg (P*(d.l.B * d.r.B)) (lift P x))
    (stable : ∀ {P x}, S.Sees P x → (d.V.tensorLeft (gen P)).Stable (lift P x))
    (old : ∀ {P x}, W.Reg P x → lift P (x * (gen B).full) = x * (gen (d.l.B * d.r.B)).full)
    (meet : ∀ {P x y}, S.Sees P x → S.Sees P y → lift P (x ⊓ y) = lift P x ⊓ lift P y)
    (join : ∀ P x y, lift P (x ⊔ y) = lift P x ⊔ lift P y)
    (left : ∀ {P Q x}, S.Sees Q x → lift (P*Q) ((gen P).full*x) = (gen P).full*lift Q x)
    (map : ∀ {P Q g x}, W.Integral P Q g → S.Sees P x →
      lift Q ((g * (gen B).id).map x) = (g * (gen (d.l.B * d.r.B)).id).map (lift P x)) :
    S.Good (d.l.B * d.r.B) (d.cap F) where
  toSound := sound
  slope := slope
  reg_view h n := by
    rw [view]
    exact (reg h).inf ((sound.bundle h).reg_full.mul (v.integral.reg _))
  old_view h n := by
    have k : d.cap F n ≤ (gen (d.l.B * d.r.B)).full := (v.integral.reg _).le
    rw [view, old h, mul_inf_mul_cut h.le le_rfl le_rfl k,
      inf_eq_left.mpr h.le, inf_eq_right.mpr k]
  view_inf h k := by
    funext n
    rw [Pi.inf_apply, view, view, view, meet h k, inf_inf_inf_comm _ ((gen _).full * _), inf_idem]
  view_sup h k := by
    funext n
    rw [Pi.sup_apply, view, view, view, join]
    simpa only [cut_tensorLeft, cap] using sup_inf_cut (stable h) (stable k) (F n)
  view_left _ h n := by
    rw [view, view, left h, GM, full_mul, mul_assoc]
    exact (mul_inf_cut le_rfl (reg h).le
      (((sound.bundle h).reg_full.mul (v.integral.reg _)).le)).symm
  view_map i h n := by
    rw [view, view, map i h, GM]
    simpa only [cut_tensorLeft, cap] using
      ((d.V.intertwines_id.tensorLeft i.on).map_inf_cut (stable h) (F n)).symm
end
section
variable [MeasurableMul₂ G] [MeasurableInv G] [W.Metric] [W.TensorCompat]

lemma left_good (v : d.Valid) (s : W.slope d.l.B = 1) :
    (d.leftSight F).Good (d.l.B * d.r.B) (d.cap F) := by
  refine good v v.left.sound s (fun _ x => x * (gen d.r.B).full)
    (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P x h
    rw [← mul_assoc]
    exact h.2.reg.mul v.right.bundle.reg_full
  · intro P x h
    exact ((v.padLeft h.1).stable h.2 v.right.inv_full).of_same (d.padLeft_V P).symm
  · intro P x h
    rw [GM, full_mul, mul_assoc]
  · intro P x y h k
    exact inf_mul_cut h.2.reg.le k.2.reg.le le_rfl
  · intros; rw [sup_mul_cut]
  · intros; rw [mul_assoc]
  · intro P Q g x i h
    have k := d.l.sees_le h
    (focus (rewrite [GM, id_mul, ← mul_assoc, map_mul_id]; rotate_left; exact le_trans k (Eq.mpr (congrArg (fun x => (gen P * gen d.l.B).full ≤ x.full) (Eq.trans (src_mul g (gen d.l.B).id) (Eq.trans (congrArg (fun x => x * (gen d.l.B).id.src) (on_iff.mp i.on).left) (congrArg (fun x => W.η.ob P * x) (src_id (gen d.l.B)))))) (le_refl (gen P * gen d.l.B).full)); exact le_refl (gen d.r.B).full; try with_reducible rfl))

omit [MeasurableMul₂ G] [MeasurableInv G] [W.Metric] [W.TensorCompat] in
lemma right_cross (d : Duel o) (P) :
    (d.padRight P).V.Intertwines (d.V.tensorLeft (gen P))
      ((gen d.l.B).swap (gen P) * (gen d.r.B).id) := by
  have a := (d.V.into_insert_left (gen P)).inv (by exact Iso.mul (iso_swap (gen P) (gen d.l.B)) (iso_id (gen d.r.B)))
  have i : (gen d.r.B).id.inv = (gen d.r.B).id :=
    (iso_id _).inv_eq_of_right rfl (by simp)
  (focus (rewrite [Iso.inv_mul, inv_swap, i] at a; rotate_left; exact iso_swap (gen P) (gen d.l.B); exact iso_id (gen d.r.B); try with_reducible rfl))
  exact a.of_same (d.padRight_V P) (.refl _)

lemma right_good (v : d.Valid) (s : W.slope d.r.B = 1) :
    (d.rightSight F).Good (d.l.B * d.r.B) (d.cap F) := by
  refine good v v.right.sound s (fun P => gcyl d.r.B P d.l.B)
    (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P x h
    have i := (W.isom_swap v.left.bundle h.1).mul (W.isom_id v.right.bundle)
    rw [mul_assoc, mul_assoc] at i
    exact i.reg_map (v.left.bundle.reg_full.mul h.2.reg)
  · intro P x h
    exact (d.right_cross P).map_stable ((v.padRight h.1).stable v.left.inv_full h.2)
  · intro P x h
    rw [gcyl, cyl_prod h.le le_rfl, GM, full_mul, mul_assoc]
  · intro P x y h k
    exact cyl_inf (d.r.sees_le h) (d.r.sees_le k) _
  · intros; exact cyl_sup ..
  · intro P Q x h
    rw [gcyl, GM, cyl_mul_left le_rfl (d.r.sees_le h)]
  · intro P Q g x i h
    rw [GM, id_mul, ← mul_assoc]
    exact (map_cyl i.on (by exact on_iff.mpr ⟨src_id (gen d.r.B), tgt_id (gen d.r.B)⟩) (d.r.sees_le h) _).symm
end
lemma cross_isom (v : d.Valid) (p : W.Bundle P) (q : W.Bundle Q) :
    W.Isom ((P*d.l.B)*(Q*d.r.B)) (P*Q*(d.l.B*d.r.B)) (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) * Ob.id (gen (Shore.B (Duel.r d))))) := by
  have i := (W.isom_id p).mul ((W.isom_swap v.left.bundle q).mul (W.isom_id v.right.bundle))
  simpa only [mul_assoc] using i

lemma cross_cut (d : Duel o) (P Q E) :
    (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) * Ob.id (gen (Shore.B (Duel.r d))))).map ((d.pad P Q).V.cut E) = (gen (P*Q)).full * d.V.cut E := by
  (focus (rewrite [pad, ((d.padRight Q).padLeft_V P).cut_eq, cut_tensorLeft, map_id_mul le_rfl,
    (d.right_cross Q).map_cut, Epi.im, inf_of_le_right, cut_tensorLeft, GM, full_mul, mul_assoc]; rotate_left; exact le_trans (cut_le_full (d.V.tensorLeft (gen Q)) E) (Eq.mpr (congrArg (fun x => (gen Q * (gen d.l.B * gen d.r.B)).full ≤ x.full) (Eq.trans (tgt_mul ((gen d.l.B).swap (gen Q)) (gen d.r.B).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (gen d.r.B).id.tgt) (tgt_swap (gen d.l.B) (gen Q))) (congrArg (fun x => gen Q * gen d.l.B * x) (tgt_id (gen d.r.B)))) (mul_assoc (gen Q) (gen d.l.B) (gen d.r.B))))) (le_refl (gen Q * (gen d.l.B * gen d.r.B)).full)); exact Epi.mul (Iso.epi (iso_swap (gen d.l.B) (gen Q))) (Iso.epi (iso_id (gen d.r.B))); exact le_trans (cut_le_full (d.padRight Q).V E) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ ((gen d.l.B).swap (gen Q) * (gen d.r.B).id).src.full) (Eq.trans (congrArg (fun x => W.η.5 x * gen (d.padRight Q).r.B) (padRight_l_B d)) (congrArg (fun x => W.η.5 d.l.B * x) (Eq.trans (congrArg (fun x => W.η.5 x) (padRight_r_B d)) (Map.ob_mul W.η (Map.dom_all W.η Q) (Map.dom_all W.η d.r.B)))))) (congrArg (fun x => (W.η.5 d.l.B * (W.η.ob Q * W.η.ob d.r.B)).full ≤ x.full) (Eq.trans (src_mul ((gen d.l.B).swap (gen Q)) (gen d.r.B).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (gen d.r.B).id.src) (src_swap (gen d.l.B) (gen Q))) (congrArg (fun x => gen d.l.B * gen Q * x) (src_id (gen d.r.B)))) (mul_assoc (gen d.l.B) (gen Q) (gen d.r.B)))))) (le_refl (W.η.5 d.l.B * (W.η.ob Q * W.η.ob d.r.B)).full)); try with_reducible rfl))

lemma cross_left (h : d.l.domain.Sees P x) (Q) :
    (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) * Ob.id (gen (Shore.B (Duel.r d))))).map (x * (gen Q * gen d.r.B).full) =
      gcyl d.l.B P Q x * (gen d.r.B).full := by
  have k := d.l.sees_le h
  (focus (rewrite [← mul_assoc, full_mul, ← mul_assoc, map_mul_id, gcyl, cyl_eq k]; rotate_left; exact Eq.mpr (congrArg (fun x_1 => x * (gen Q).full ≤ x_1.full) (Eq.trans (src_mul (gen P).id ((gen d.l.B).swap (gen Q))) (Eq.trans (congrArg (fun x => x * ((gen d.l.B).swap (gen Q)).src) (src_id (gen P))) (congrArg (fun x => gen P * x) (src_swap (gen d.l.B) (gen Q)))))) (wt_mul_rotation (mul_le_full k (le_refl (gen Q).full))); exact le_refl (gen d.r.B).full; try with_reducible rfl))

lemma cross_right (h : d.r.domain.Sees Q y) (P) :
    (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) * Ob.id (gen (Shore.B (Duel.r d))))).map ((gen P * gen d.l.B).full * y) =
      gcyl d.r.B (P*Q) d.l.B ((gen P).full * y) := by
  have k := d.r.sees_le h
  (focus (rewrite [full_mul, mul_assoc, map_id_mul, gcyl, GM, cyl_mul_left le_rfl k]; rotate_left; exact le_refl (gen P).full; exact Eq.mpr (congrArg (fun x => (gen d.l.B).full * y ≤ x.full) (Eq.trans (src_mul ((gen d.l.B).swap (gen Q)) (gen d.r.B).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (gen d.r.B).id.src) (src_swap (gen d.l.B) (gen Q))) (congrArg (fun x => gen d.l.B * gen Q * x) (src_id (gen d.r.B)))) (mul_assoc (gen d.l.B) (gen Q) (gen d.r.B))))) (mul_le_full (le_refl (gen d.l.B).full) k); try with_reducible rfl))
  rfl

lemma cross_mixed (h : d.l.domain.Sees P x) (k : d.r.domain.Sees Q y) (n) :
    (Ob.id (gen P) * (Ob.swap (gen (Shore.B (Duel.l d))) (gen Q) * Ob.id (gen (Shore.B (Duel.r d))))).map (x * y ⊓ (d.pad P Q).V.cut (F n)) =
      (d.leftSight F).mixed (d.rightSight F) P Q x y n := by
  have a := d.l.sees_le h
  have b := d.r.sees_le k
  have e := mul_inf_mul_cut a le_rfl le_rfl b
  rw [inf_eq_left.mpr a, inf_eq_right.mpr b] at e
  (focus (rewrite [Mono.map_inf, cross_cut, ← e, Mono.map_inf, cross_left h, cross_right k]; rotate_left; exact Mono.mul (Iso.mono (iso_id (gen P))) (Mono.mul (Iso.mono (iso_swap (gen d.l.B) (gen Q))) (Iso.mono (iso_id (gen d.r.B)))); exact Mono.mul (Iso.mono (iso_id (gen P))) (Mono.mul (Iso.mono (iso_swap (gen d.l.B) (gen Q))) (Iso.mono (iso_id (gen d.r.B)))); try with_reducible rfl))
  change _ = (_ ⊓ _) ⊓ (_ ⊓ _)
  conv_rhs => rw [inf_inf_inf_comm, inf_idem]
  rfl
variable [W.Metric] [W.TensorCompat]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]

lemma coupled (play : o.Play) (v : d.Base) (hF : ∀ n, MeasurableSet (F n))
    {p : Scale} (hp : ∀ n, p.mass n = o.game.prob d (F n)) :
    (d.leftSight F).Coupled (d.rightSight F) (d.l.B * d.r.B) (d.cap F) p where
  cap n := v.integral.reg _
  left := left_good v.toValid v.slopeL
  right := right_good v.toValid v.slopeR
  law {P Q x x' y y'} h h' hx k k' hy n := by
    obtain ⟨valid, scale⟩ := play.pad v.toValid h.1 k.1
    have m := (o.game.matches_prob d).smul _ scale
    rw [hp]
    have target := play.region v.max valid m h.2 h'.2 hx k.2 k'.2 hy (hF n)
    simp only [pad_l, pad_r, Shore.pad_B] at target
    refine Eq.trans ?_ target
    have b : Box ((d.pad P Q).l.B * (d.pad P Q).r.B) (x*y' ⊔ x'*y) (x'*y') :=
      ⟨(h.2.reg.mul k'.2.reg).sup (h'.2.reg.mul k.2.reg), h'.2.reg.mul k'.2.reg,
        sup_le (mul_le_mul' hx le_rfl) (mul_le_mul' le_rfl hy)⟩
    rw [region, ← (b.inf (valid.integral.reg (F n))).law_isom
      (cross_isom v.toValid h.1 k.1), sup_inf_cut (valid.stable h.2 k'.2) (valid.stable h'.2 k.2),
      Arr.map_sup, cross_mixed h k' n, cross_mixed h' k n, cross_mixed h' k' n]
end Duel

theorem viewTheory [GameTheory] : ViewTheory where
  coupled v _ hF _ hp := Duel.coupled (GameTheory.play v.toValid.root) v hF hp
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C08.Split.Slot.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Arr
variable {C : Sheet} [C.Tensor] [C.Rectangle]

structure Slot (X Y : C.Ob) where
  cut : C.Cut → C.Cut
  op : X.End →+* Y.End
  cut_restrict (U) : cut (U ⊓ X.full) = cut U
  spec :
    ∃ (S : C.Ob) (a : C.Arr), ((Sheet.Arr.On a (X * S) Y)) ∧ a.Iso ∧
      (∀ U, U ≤ X.full → cut U = a.map (U * S.full)) ∧
      (∀ f, (Sheet.Arr.comp ((op f).arr) a) = (Sheet.Arr.comp a (f.arr * S.id)))

omit [C.Tensor] [C.Rectangle] in
theorem invIdentity (X : C.Ob) : X.id.inv = X.id :=
  X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
namespace Slot
variable {X Y Z W : C.Ob}
variable {U : C.Cut}

theorem ext {s t : Slot X Y}
    (h : ∀ U, U ≤ X.full → s.cut U = t.cut U)
    (g : ∀ f, (s.op f).arr = (t.op f).arr) :
    s = t := by
  have : s.cut = t.cut := funext fun U => by
    rw [← s.cut_restrict, ← t.cut_restrict]
    exact h _ inf_le_right
  have : s.op = t.op := RingHom.ext fun f => Hom.ext (g f)
  cases s; cases t; congr

theorem cut_le_full (s : Slot X Y) (U : C.Cut) : s.cut U ≤ Y.full := by
  obtain ⟨S, a, ha, -, e, -⟩ := s.spec
  rw [← s.cut_restrict, e _ inf_le_right]
  exact le_trans (map_le_full a ((U ⊓ X.full) * S.full)) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (on_iff.mp ha).right) (le_refl Y.full))

def comp (s : Slot Y Z) (t : Slot X Y) : Slot X Z where
  cut U := s.cut (t.cut U)
  op := s.op.comp t.op
  cut_restrict _ := by rw [t.cut_restrict]
  spec := by
    obtain ⟨T, a, ha, hai, ha₁, ha₂⟩ := t.spec
    obtain ⟨S, b, hb, hbi, hb₁, hb₂⟩ := s.spec
    refine ⟨T * S, (Sheet.Arr.comp b (a * S.id)), by exact on_iff.mpr ⟨Eq.trans (src_comp b (a * S.id)) (Eq.trans (src_mul a S.id) (Eq.trans (Eq.trans (congrArg (fun x => x * S.id.src) (on_iff.mp ha).left) (congrArg (fun x => X * T * x) (src_id S))) (mul_assoc X T S))), Eq.trans (tgt_comp b (a * S.id)) (on_iff.mp hb).right⟩, by exact Iso.comp hbi (Iso.mul hai (iso_id S)) (Eq.trans (Eq.trans (tgt_mul a S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (on_iff.mp ha).right) (congrArg (fun x => Y * x) (tgt_id S)))) (Eq.symm (on_iff.mp hb).left)), ?_, ?_⟩
    · intro U hU
      (focus (rewrite [hb₁, ha₁, map_comp, full_mul, ← mul_assoc U, map_mul_id]; rotate_left; exact Eq.mpr (congrArg (fun x => U * T.full ≤ x.full) (on_iff.mp ha).left) (Cut.mul_le_full hU (le_refl T.full)); exact le_refl S.full; exact hU; exact cut_le_full t U; try with_reducible rfl))
    · intro f
      (focus (rewrite [RingHom.comp_apply, ← comp_assoc, hb₂, comp_assoc, ← comp_mul_id, ha₂,
        comp_mul_id, id_mul, ← mul_assoc, ← comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul f.arr T.id) (Eq.trans (congrArg (fun x => x * T.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id T)))) (Eq.symm (on_iff.mp ha).left); exact Eq.trans (on_iff.mp ha).right (Eq.symm (Hom.src_arr (t.op f))); try with_reducible rfl))

theorem comp_assoc (r : Slot Z W) (s : Slot Y Z) (t : Slot X Y) :
    (r.comp s).comp t = r.comp (s.comp t) := rfl

@[simp] theorem comp_cut (s : Slot Y Z) (t : Slot X Y) (U : C.Cut) :
    (s.comp t).cut U = s.cut (t.cut U) := rfl

@[simp] theorem comp_op (s : Slot Y Z) (t : Slot X Y) (f : X.End) :
    (s.comp t).op f = s.op (t.op f) := rfl

def ofIso (a : C.Arr) (h : (Sheet.Arr.On a X Y)) (i : a.Iso) : Slot X Y where
  cut := a.map
  op := {
    toFun := fun f => ⟨(Sheet.Arr.comp a ((Sheet.Arr.comp f.arr a.inv))), by exact on_iff.mpr ⟨Eq.trans (src_comp a (f.arr.comp a.inv)) (Eq.trans (src_comp f.arr a.inv) (Eq.trans (src_inv a) (on_iff.mp h).right)), Eq.trans (tgt_comp a (f.arr.comp a.inv)) (on_iff.mp h).right⟩⟩
    map_one' := Hom.ext (show (Sheet.Arr.comp a ((Sheet.Arr.comp X.id a.inv))) = Y.id by (focus (rewrite [id_comp, i.comp_inv, h.tgt]; rotate_left; exact Eq.trans (tgt_inv a) (on_iff.mp h).left; try with_reducible rfl)))
    map_zero' := Hom.ext (show (Sheet.Arr.comp a ((Sheet.Arr.comp (X.zero X) a.inv))) = Y.zero Y by simp [h.tgt])
    map_mul' := fun f g => Hom.ext (show (Sheet.Arr.comp a ((Sheet.Arr.comp (((Sheet.Arr.comp f.arr g.arr))) a.inv))) =
      (Sheet.Arr.comp (((Sheet.Arr.comp a ((Sheet.Arr.comp f.arr a.inv))))) ((Sheet.Arr.comp a ((Sheet.Arr.comp g.arr a.inv))))) by
      simp only [Arr.comp_assoc]
      (focus (rewrite [← Arr.comp_assoc a.inv, i.inv_comp, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp g.arr a.inv) (Hom.tgt_arr g)) (Eq.symm (on_iff.mp h).left); try with_reducible rfl)))
    map_add' := fun f g => Hom.ext (show (Sheet.Arr.comp a ((Sheet.Arr.comp ((f.arr + g.arr)) a.inv))) =
      (Sheet.Arr.comp a ((Sheet.Arr.comp f.arr a.inv))) + (Sheet.Arr.comp a ((Sheet.Arr.comp g.arr a.inv))) by (focus (rewrite [add_comp, comp_add]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f.arr a.inv) (Eq.trans (src_inv a) (on_iff.mp h).right)) (Eq.symm (Eq.trans (src_comp g.arr a.inv) (Eq.trans (src_inv a) (on_iff.mp h).right))), Eq.trans (Eq.trans (tgt_comp f.arr a.inv) (Hom.tgt_arr f)) (Eq.symm (Eq.trans (tgt_comp g.arr a.inv) (Hom.tgt_arr g)))⟩; exact par_iff.mpr ⟨Eq.trans (Hom.src_arr f) (Eq.symm (Hom.src_arr g)), Eq.trans (Hom.tgt_arr f) (Eq.symm (Hom.tgt_arr g))⟩; try with_reducible rfl)))
  }
  cut_restrict _ := by rw [← h.src, map_inf_src]
  spec := by
    refine ⟨1, a, by exact on_iff.mpr ⟨Eq.trans (on_iff.mp h).left (Eq.symm (mul_one X)), (on_iff.mp h).right⟩, i, fun U _ => by rw [full_one, mul_one], ?_⟩
    intro f
    change (Sheet.Arr.comp (((Sheet.Arr.comp a ((Sheet.Arr.comp f.arr a.inv))))) a) = _
    (focus (rewrite [id_one, mul_one, Arr.comp_assoc, Arr.comp_assoc, i.inv_comp, comp_id]; rotate_left; exact Eq.trans (Hom.src_arr f) (Eq.symm (on_iff.mp h).left); try with_reducible rfl))

@[simp] theorem ofIso_cut (a : C.Arr) (h : (Sheet.Arr.On a X Y)) (i : a.Iso) (U : C.Cut) :
    (ofIso a h i).cut U = a.map U := rfl

@[simp] theorem arr_ofIso_op (a : C.Arr) (h : (Sheet.Arr.On a X Y)) (i : a.Iso) (f : X.End) :
    ((ofIso a h i).op f).arr = (Sheet.Arr.comp a ((Sheet.Arr.comp f.arr a.inv))) := rfl

theorem comp_ofIso (b : C.Arr) (hb : (Sheet.Arr.On b Y Z)) (bi : b.Iso)
    (a : C.Arr) (ha : (Sheet.Arr.On a X Y)) (ai : a.Iso) :
    (ofIso b hb bi).comp (ofIso a ha ai) = ofIso ((Sheet.Arr.comp b a)) (by exact on_iff.mpr ⟨Eq.trans (src_comp b a) (on_iff.mp ha).left, Eq.trans (tgt_comp b a) (on_iff.mp hb).right⟩) (by exact Iso.comp bi ai (Eq.trans (on_iff.mp ha).right (Eq.symm (on_iff.mp hb).left))) := by
  apply ext
  · intro U _
    simp [map_comp]
  · intro f
    simp [inv_comp_eq bi ai (by exact Eq.trans (on_iff.mp ha).right (Eq.symm (on_iff.mp hb).left)), Arr.comp_assoc]

def ofEq (h : X = Y) : Slot X Y := ofIso X.id (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id X) h) (Eq.symm h), Eq.trans (tgt_id X) h⟩) (by exact iso_id X)

theorem ofEq_cut (h : X = Y) (hU : U ≤ X.full) :
    (ofEq h).cut U = U :=
  (map_id ..).trans (inf_eq_left.mpr hU)

@[simp] theorem arr_ofEq_op (h : X = Y) (f : X.End) :
    ((ofEq h).op f).arr = f.arr := by
  (focus (rewrite [ofEq, arr_ofIso_op, invIdentity, comp_id, id_comp]; rotate_left; exact Eq.trans (Eq.trans (Hom.tgt_arr f) h) (Eq.symm h); exact Eq.trans (Eq.trans (Hom.src_arr f) h) (Eq.symm h); try with_reducible rfl))

@[simp] theorem ofEq_refl_comp (s : Slot X Y) :
    (ofEq rfl).comp s = s := by
  apply ext
  · intro U _
    (focus (rewrite [comp_cut, ofEq_cut]; rotate_left; exact cut_le_full s U; try with_reducible rfl))
  · simp

@[simp] theorem comp_ofEq_refl (s : Slot X Y) :
    s.comp (ofEq rfl) = s := by
  apply ext
  · intro U hU
    (focus (rewrite [comp_cut, ofEq_cut]; rotate_left; exact hU; try with_reducible rfl))
  · intro f
    rw [comp_op, show (ofEq rfl).op f = f from Hom.ext (arr_ofEq_op ..)]

theorem ofEq_comp (h : Y = Z) {a : C.Arr} (ha : (Sheet.Arr.On a X Y)) (i : a.Iso) :
    (ofEq h).comp (ofIso a ha i) = ofIso a (by exact on_iff.mpr ⟨(on_iff.mp ha).left, Eq.trans (on_iff.mp ha).right h⟩) i := by cases h; simp

theorem ofIso_comp_eq {a : C.Arr} (ha : (Sheet.Arr.On a Y Z)) (i : a.Iso) (h : X = Y) :
    (ofIso a ha i).comp (ofEq h) = ofIso a (by exact on_iff.mpr ⟨Eq.trans (on_iff.mp ha).left (Eq.symm h), (on_iff.mp ha).right⟩) i := by cases h; simp

def right (X Y : C.Ob) : Slot X (X * Y) where
  cut U := (U ⊓ X.full) * Y.full
  op := {
    toFun := fun f => ⟨f.arr * Y.id, by exact on_iff.mpr ⟨Eq.trans (src_mul f.arr Y.id) (Eq.trans (congrArg (fun x => x * Y.id.src) (Hom.src_arr f)) (congrArg (fun x => X * x) (src_id Y))), Eq.trans (tgt_mul f.arr Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id Y)))⟩⟩
    map_one' := Hom.ext (id_mul ..).symm
    map_mul' := fun f g => Hom.ext (comp_mul_id (by exact Eq.trans (Hom.tgt_arr g) (Eq.symm (Hom.src_arr f))) Y)
    map_zero' := Hom.ext (show (X.zero X) * Y.id = _ by simp)
    map_add' := fun _ _ => Hom.ext (add_mul_arr (by (expose_names; exact par_iff.mpr ⟨Eq.trans (Hom.src_arr x) (Eq.symm (Hom.src_arr x_1)), Eq.trans (Hom.tgt_arr x) (Eq.symm (Hom.tgt_arr x_1))⟩)) _)
  }
  cut_restrict _ := by rw [inf_assoc, inf_idem]
  spec := by
    refine ⟨Y, (X * Y).id, by exact on_iff.mpr ⟨src_id (X * Y), tgt_id (X * Y)⟩, by exact iso_id (X * Y), ?_, ?_⟩
    · intro U hU
      rw [inf_eq_left.mpr hU, map_id, inf_eq_left.mpr (by exact Cut.mul_le_full hU (le_refl Y.full))]
    · intro f
      change (Sheet.Arr.comp (f.arr * Y.id) ((X * Y).id)) = _
      (focus (rewrite [id_comp, comp_id]; rotate_left; exact Eq.trans (src_mul f.arr Y.id) (Eq.trans (congrArg (fun x => x * Y.id.src) (Hom.src_arr f)) (congrArg (fun x => X * x) (src_id Y))); exact Eq.trans (tgt_mul f.arr Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id Y))); try with_reducible rfl))

theorem right_cut (Y : C.Ob) (hU : U ≤ X.full) :
    (right X Y).cut U = U * Y.full := by
  change (_ ⊓ X.full) * _ = _
  rw [inf_eq_left.mpr hU]

@[simp] theorem arr_right_op (Y : C.Ob) (f : X.End) :
    ((right X Y).op f).arr = f.arr * Y.id := rfl

def swap (X Y : C.Ob) : Slot (X * Y) (Y * X) := ofIso (X.swap Y) (by exact on_iff.mpr ⟨src_swap X Y, tgt_swap X Y⟩) (by exact iso_swap X Y)

def left (X Y : C.Ob) : Slot Y (X * Y) :=
  (swap Y X).comp (right Y X)

theorem left_cut (X : C.Ob) (hU : U ≤ Y.full) :
    (left X Y).cut U = X.full * U := by
  (focus (rewrite [left, comp_cut, right_cut, swap, ofIso_cut, map_swap_mul]; rotate_left; exact hU; exact le_refl X.full; exact hU; try with_reducible rfl))

@[simp] theorem arr_left_op (X : C.Ob) (f : Y.End) :
    ((left X Y).op f).arr = X.id * f.arr := by
  (focus (rewrite [left, comp_op, swap, arr_ofIso_op, arr_right_op, inv_swap, ← Arr.comp_assoc,
    swap_nat_on f.on (show (Sheet.Arr.On X.id X X) by exact on_iff.mpr ⟨src_id X, tgt_id X⟩), Arr.comp_assoc,
    swap_swap, comp_id]; rotate_left; exact Eq.trans (src_mul X.id f.arr) (Eq.trans (congrArg (fun x => x * f.arr.src) (src_id X)) (congrArg (fun x => X * x) (Hom.src_arr f))); try with_reducible rfl))

def mid (X Y Z : C.Ob) : Slot (X * Z) (X * Y * Z) :=
  (ofIso (X.id * Z.swap Y) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).src) (src_id X)) (congrArg (fun x => X * x) (src_swap Z Y)))) (Eq.symm (mul_assoc X Z Y)), Eq.trans (Eq.trans (tgt_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swap Z Y)))) (Eq.symm (mul_assoc X Y Z))⟩) (by exact Iso.mul (iso_id X) (iso_swap Z Y))).comp (right _ Y)

def amp (X S : C.Ob) : Slot (X * X) (X * S * (X * S)) :=
  (ofEq (mul_assoc ..)).comp ((right _ S).comp (mid X S X))

theorem commute_op (f : X.End) (g : Y.End) :
    Commute ((right X Y).op f) ((left X Y).op g) := by
  apply Hom.ext
  simp only [Hom.arr_mul, arr_right_op, arr_left_op]
  (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]; rotate_left; exact Hom.src_arr g; exact Hom.tgt_arr f; exact Hom.tgt_arr g; exact Hom.src_arr f; exact Eq.trans (Hom.tgt_arr f) (Eq.symm (src_id X)); exact Eq.trans (tgt_id Y) (Eq.symm (Hom.src_arr g)); exact Eq.trans (tgt_id X) (Eq.symm (Hom.src_arr f)); exact Eq.trans (Hom.tgt_arr g) (Eq.symm (src_id Y)); try with_reducible rfl))

theorem right_assoc (X Y Z : C.Ob) :
    (ofEq (mul_assoc X Y Z)).comp ((right (X * Y) Z).comp (right X Y)) =
      right X (Y * Z) := by
  apply ext
  · intro U hU
    (focus (rewrite [comp_cut, ofEq_cut, comp_cut, right_cut, right_cut, right_cut, mul_assoc, full_mul]; rotate_left; exact hU; exact hU; exact cut_le_full (right X Y) U; exact cut_le_full ((right (X * Y) Z).comp (right X Y)) U; try with_reducible rfl))
  · simp [id_mul, mul_assoc]

theorem right_one (X : C.Ob) :
    right X 1 = ofEq (mul_one _).symm := by
  apply ext
  · intro U hU
    (focus (rewrite [right_cut, ofEq_cut, full_one, mul_one]; rotate_left; exact hU; exact hU; try with_reducible rfl))
  · simp [id_one]

theorem right_iso {a b : C.Arr} (ha : (Sheet.Arr.On a X Y)) (hb : (Sheet.Arr.On b Z W))
    (ai : a.Iso) (bi : b.Iso) :
    (ofIso (a * b) (by exact on_iff.mpr ⟨Eq.trans (src_mul a b) (Eq.trans (congrArg (fun x => x * b.src) (on_iff.mp ha).left) (congrArg (fun x => X * x) (on_iff.mp hb).left)), Eq.trans (tgt_mul a b) (Eq.trans (congrArg (fun x => x * b.tgt) (on_iff.mp ha).right) (congrArg (fun x => Y * x) (on_iff.mp hb).right))⟩) (by exact Iso.mul ai bi)).comp (right X Z) =
      (right Y W).comp (ofIso a ha ai) := by
  apply ext
  · intro U hU
    (focus (rewrite [comp_cut, comp_cut, right_cut, ofIso_cut, right_cut, map_mul_cut,
      map_full, bi.epi.im, hb.tgt, ofIso_cut]; rotate_left; exact (on_iff.mp hb).left; exact le_trans hU (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (on_iff.mp ha).left) (le_refl X.full)); exact Eq.mpr (congrArg (fun x => Z.full ≤ x.full) (on_iff.mp hb).left) (le_refl Z.full); exact cut_le_full (ofIso a ha ai) U; exact hU; try with_reducible rfl))
  · intro f
    simp only [comp_op, arr_ofIso_op, arr_right_op, ai.inv_mul bi]
    (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, id_comp, bi.comp_inv, hb.tgt]; rotate_left; exact Eq.trans (tgt_inv b) (on_iff.mp hb).left; exact Eq.trans (Eq.trans (tgt_comp f.arr a.inv) (Hom.tgt_arr f)) (Eq.symm (on_iff.mp ha).left); exact Eq.trans (Eq.trans (tgt_comp Z.id b.inv) (tgt_id Z)) (Eq.symm (on_iff.mp hb).left); exact Eq.trans (Eq.trans (tgt_inv a) (on_iff.mp ha).left) (Eq.symm (Hom.src_arr f)); exact Eq.trans (Eq.trans (tgt_inv b) (on_iff.mp hb).left) (Eq.symm (src_id Z)); try with_reducible rfl))
variable (s : Slot X Y)

@[simp] theorem cut_bot : s.cut ⊥ = ⊥ := by
  obtain ⟨_, _, -, -, e, -⟩ := s.spec
  (focus (rewrite [e, Cut.bot_mul_cut, map_bot]; rotate_left; exact Cut.wt_bot_le X.full; try with_reducible rfl))

@[simp] theorem cut_full : s.cut X.full = Y.full := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  (focus (rewrite [e, ← full_mul, map_full, ai.epi.im, ha.tgt]; rotate_left; exact (on_iff.mp ha).left; exact le_refl X.full; try with_reducible rfl))

@[simp] theorem cut_sup (U V : C.Cut) : s.cut (U ⊔ V) = s.cut U ⊔ s.cut V := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  (focus (rewrite [← s.cut_restrict U, ← s.cut_restrict V, ← s.cut_restrict (U ⊔ V),
    ← map_id, map_sup, map_id, map_id, e, e, e, Cut.sup_mul_cut, map_sup]; rotate_left; exact inf_le_right; exact inf_le_right; exact sup_le inf_le_right inf_le_right; try with_reducible rfl))

theorem cut_mono : Monotone s.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_map (f : X.End) (U : C.Cut) :
    s.cut (f.arr.map U) = (s.op f).arr.map (s.cut U) := by
  obtain ⟨S, a, ha, ai, e, p⟩ := s.spec
  (focus (rewrite [e, ← s.cut_restrict U, e, ← map_comp, p, map_comp, map_mul_id,
    ← congrArg Ob.full f.on.src, map_inf_src]; rotate_left; exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr f)) (le_refl X.full)); exact le_refl S.full; exact inf_le_right; exact le_trans (map_le_full f.arr U) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.tgt_arr f)) (le_refl X.full)); try with_reducible rfl))

theorem cut_im (f : X.End) : s.cut f.arr.im = (s.op f).arr.im := by
  rw [im, im, cut_map, f.on.src, cut_full, Hom.src_arr]
variable [C.FlatRects]

@[simp] theorem cut_inf (U V : C.Cut) : s.cut (U ⊓ V) = s.cut U ⊓ s.cut V := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  (focus (rewrite [← s.cut_restrict U, ← s.cut_restrict V, ← s.cut_restrict (U ⊓ V),
    e, e, e, ← ai.mono.map_inf, ← Cut.inf_mul_cut (X := X) (Y := S)]; rotate_left; exact inf_le_right; exact inf_le_right; exact le_refl S.full; exact inf_le_right; exact inf_le_right; exact inf_le_right; try with_reducible rfl))
  rw [inf_inf_inf_comm, inf_idem]

theorem cut_comap (f : X.End) (U : C.Cut) :
    s.cut (f.arr.comap U) = (s.op f).arr.comap (s.cut U) := by
  obtain ⟨S, a, ha, ai, e, p⟩ := s.spec
  apply (ai.epi.comap_inj (by exact le_trans (cut_le_full s (f.arr.comap U)) (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp ha).right) (le_refl Y.full))) (by exact le_trans (comap_le_full (s.op f).arr (s.cut U)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ a.tgt.full) (Hom.src_arr (s.op f))) (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp ha).right)) (le_refl Y.full)))).mp
  (focus (rewrite [e, ai.mono.comap_map, ← comap_comp, p, comap_comp,
    ← s.cut_restrict U, e, ai.mono.comap_map, comap_mul_id,
    ← congrArg Ob.full f.on.tgt, comap_inf_tgt]; rotate_left; exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (Hom.tgt_arr f)) (le_refl X.full)); exact Eq.mpr (congrArg (fun x => (U ⊓ X.full) * S.full ≤ x.full) (on_iff.mp ha).left) (Cut.mul_le_full inf_le_right (le_refl S.full)); exact inf_le_right; exact Eq.trans (Eq.trans (tgt_mul f.arr S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id S)))) (Eq.symm (on_iff.mp ha).left); exact Eq.trans (on_iff.mp ha).right (Eq.symm (Hom.src_arr (s.op f))); exact Eq.mpr (congrArg (fun x => f.arr.comap U * S.full ≤ x.full) (on_iff.mp ha).left) (Cut.mul_le_full (le_trans (comap_le_full f.arr U) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr f)) (le_refl X.full))) (le_refl S.full)); exact le_trans (comap_le_full f.arr U) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.src_arr f)) (le_refl X.full)); try with_reducible rfl))

theorem cut_ker (f : X.End) : s.cut f.arr.ker = (s.op f).arr.ker := by
  rw [ker, ker, cut_comap, cut_bot]
end Slot
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Pair.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet
variable {C : Sheet} [C.Tensor]

abbrev pairHost (B H : C.Ob) : C.Ob := B * B * (B * (H * H))
namespace Slot
variable [C.Rectangle]

def test₁ (B H : C.Ob) : Slot (B * B * H) (pairHost B H) :=
  (mid B B (B * (H * H))).comp <|
    (ofEq (mul_assoc ..)).comp <|
    (ofEq (mul_assoc ..)).comp <|
    right _ H

def test₂ (B H : C.Ob) : Slot (B * B * H) (pairHost B H) :=
  (ofEq (mul_assoc ..).symm).comp <|
    (left B _).comp <|
    (ofEq (mul_assoc ..)).comp <|
    (ofEq (mul_assoc ..)).comp <|
    mid (B * B) H H

def revTest (B H : C.Ob) : Slot (B * B * H) (B * B * H) :=
  ofIso (B.swap B * H.id) (by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (B.swap B) H.id) (Eq.trans (Eq.trans (congrArg (fun x => x * H.id.src) (Ob.src_swap B B)) (congrArg (fun x => B * B * x) (Ob.src_id H))) (mul_assoc B B H))) (Eq.symm (mul_assoc B B H)), Eq.trans (Eq.trans (Arr.tgt_mul (B.swap B) H.id) (Eq.trans (Eq.trans (congrArg (fun x => x * H.id.tgt) (Ob.tgt_swap B B)) (congrArg (fun x => B * B * x) (Ob.tgt_id H))) (mul_assoc B B H))) (Eq.symm (mul_assoc B B H))⟩) (by exact Arr.Iso.mul (Ob.iso_swap B B) (Ob.iso_id H))

def ampTest (X S H : C.Ob) : Slot (X * X) (X * S * (X * S) * H) :=
  (right _ H).comp (amp X S)
end Slot
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Approx.Spec.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
variable (C : Sheet) [C.Tensor] [C.Length]

def ApproxSplit : Prop :=
  ∀ f : C.Arr, f.Epi → 0 < f.src.rk →
  ∀ ε : ℝ, 0 < ε →
  ∃ S : C.Ob, S.rk = 1 ∧ ∃ U : C.Cut, U ≤ (f.src * S).full ∧
    len (U ⊓ (f * S.id).ker) +
      ((f.tgt * S).rk - len ((f * S.id).map U)) ≤ ε * (f.src * S).rk

def SplitEpi : Prop :=
  ∀ f : C.Arr, f.Epi →
  ∃ S : C.Ob, 0 < S.rk ∧ ∃ g : C.Arr, ((Sheet.Arr.On g (f.tgt * S) (f.src * S))) ∧
    (Sheet.Arr.comp ((f * S.id)) g) = (f.tgt * S).id
end
variable {C : Sheet} [C.Tensor] {K : Type} [MetricSpace K] [Group K] {L : Type}
variable [C.Length]

def Flat (δ α : ℝ) (X : C.Ob) (p : L → (X * X).End) (k : L → K) : Prop :=
  let a := fun i => (p i).arr * X.id
  let b := fun i => X.id * (p i).arr
  let s := X.id * X.swap X
  let c := fun i => (Sheet.Arr.comp s ((Sheet.Arr.comp (a i) s)))
  let bnd := α * (X * X * X).rk
  (∀ i j, len ((Sheet.Arr.comp (a i) (b j)) - (Sheet.Arr.comp (b j) (a i))) ≤ bnd) ∧
  (∀ i l, len ((Sheet.Arr.comp (a i) (c l)) - (Sheet.Arr.comp (c l) (a i))) ≤ bnd) ∧
  (∀ j l, len ((Sheet.Arr.comp (b j) (c l)) - (Sheet.Arr.comp (c l) (b j))) ≤ bnd) ∧
  (∀ i j l, δ < dist (k i * k j) (k l) → len ((Sheet.Arr.comp (a i) ((Sheet.Arr.comp (b j) (c l))))) ≤ bnd)
variable [C.Rectangle]

def Reads [Fintype L] (ε : ℝ) (X : C.Ob) (p : L → (X * X).End)
    (k : L → K) {J : Type} [Fintype J] (n : J ↪ ℕ) (v : J → K)
    (S H : C.Ob) (d : (X * S * (X * S) * H).End) : Prop :=
  (1 - ε) * (X * S * (X * S) * H).rk ≤
    ∑ j, len ((d - ↑(n j)).arr.ker ⊓ ((Slot.ampTest X S H).op
      (∑ l ∈ Finset.univ.filter (fun l => dist (k l) (v j) ≤ ε), p l)).arr.im)

def LowComm (η : ℝ) (B H : C.Ob) (d : (B * B * H).End) : Prop :=
  let f := (Slot.test₁ B H).op d
  let g := (Slot.test₂ B H).op d
  len (f * g - g * f).arr ≤ η * (pairHost B H).rk

def ApproxComm (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Prop :=
  SplitEpi C →
  ∀ (G : Type) [MetricSpace G] [CompactSpace G] [Group G],
    (∀ a b c : G, dist (a * b) (a * c) = dist b c) →
    (∀ a b c : G, dist (a * c) (b * c) = dist a b) →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (I : Type) [Fintype I] [Nonempty I], ∃ α : ℝ, 0 < α ∧
  ∀ (X : C.Ob) (p : I → (X * X).End) (k : I → G),
    0 < X.rk → CompleteOrthogonalIdempotents p → Flat δ α X p k →
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J ↪ ℕ) (v : J → G),
  ∀ η : ℝ, 0 < η →
  ∃ (S H : C.Ob) (d : (X * S * (X * S) * H).End), S.rk = 1 ∧ H.rk = 1 ∧
    Reads ε X p k n v S H d ∧ LowComm η _ _ d ∧
    LowComm η _ _ ((Slot.revTest _ _).op d)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Task.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx

class SplitTask : Prop where
  split (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) :
    ApproxSplit C

class CommTask : Prop where
  approx (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) (h : ℚ →+* (1 : C.Ob).End) :
    ApproxComm C
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end
