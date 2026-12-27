import Conjectures.Bsd.PortNeutralUnitary.A05

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Maps.TotalTensor.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y Z W : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem iso_plus_linkT (X : C.Ob) (Y : C.Ob) : ((Sheet.HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y :=
  F.iso_plus_link (F.dom_all _) (F.dom_all _)

theorem link_plusT (X : C.Ob) (Y : C.Ob) [F.StrictAdd] : F.link ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (F.link X) (F.link Y)) :=
  F.link_plus (F.dom_all _) (F.dom_all _)

theorem addator_pairT (h : f.src = g.src) :
    (Sheet.Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) :=
  F.addator_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem copair_addatorT (h : f.tgt = g.tgt) :
    (Sheet.Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) :=
  F.copair_addator h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem addator_plusT (f : C.Arr) (g : C.Arr) :
    (Sheet.Arr.comp (F.addator f.tgt g.tgt) (F.arr ((Sheet.HasPlus.plus f g)))) = (Sheet.Arr.comp (((Sheet.HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) :=
  F.addator_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)
section
variable [F.StrictAdd]

theorem arr_pairT (h : f.src = g.src) : F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_copairT (h : f.tgt = g.tgt) : F.arr (f.copair g) = (F.arr f).copair (F.arr g) :=
  F.arr_copair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_plusT (f : C.Arr) (g : C.Arr) : F.arr ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (F.arr f) (F.arr g)) :=
  F.arr_plusP (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)
end
variable [C.Tensor] [D.Tensor]
section
variable [F.Sym]

theorem iso_splitT (X : C.Ob) (Y : C.Ob) : (F.split X Y).Iso :=
  F.iso_split (F.dom_all _) (F.dom_all _)

theorem split_one_mulT (X : C.Ob) : (Sheet.Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id :=
  F.split_one_mul (F.dom_all _)

theorem split_mul_oneT (X : C.Ob) : (Sheet.Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id :=
  F.split_mul_one (F.dom_all _)

theorem split_assocT (X : C.Ob) (Y : C.Ob) (Z : C.Ob) :
    (Sheet.Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) = (Sheet.Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.split_assoc (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_natT (f : C.Arr) (g : C.Arr) :
    (Sheet.Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Sheet.Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_onT (hf : (Sheet.Arr.On f X Y)) (hg : (Sheet.Arr.On g Z W)) :
    (Sheet.Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Sheet.Arr.comp (F.split Y W) (F.arr (f * g))) :=
  F.split_nat_on hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_srcT (hf : f.src = X) (hg : g.src = Y) :
    (Sheet.Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Sheet.Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat_src hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_tgtT (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Sheet.Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Sheet.Arr.comp (F.split X Y) (F.arr (f * g))) :=
  F.split_nat_tgt hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_swapT (X : C.Ob) (Y : C.Ob) :
    (Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Sheet.Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  F.split_swap (F.dom_all _) (F.dom_all _)

theorem iso_mul_linkT (X : C.Ob) (Y : C.Ob) : (F.link X * F.link Y).iso = F.split X Y :=
  F.iso_mul_link (F.dom_all _) (F.dom_all _)
section
variable [C.Rectangle] [D.Rectangle] [F.PP]

theorem split_cutT [F.Rect] (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  F.split_cut (F.dom_all _) (F.dom_all _) u v
end
variable [F.StrictMul]

theorem split_idT (X : C.Ob) (Y : C.Ob) : F.split X Y = (F.ob X * F.ob Y).id :=
  F.split_id (F.dom_all _) (F.dom_all _)

theorem ob_mulT (X : C.Ob) (Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y :=
  F.ob_mul (F.dom_all _) (F.dom_all _)

theorem arr_mulT (f : C.Arr) (g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g :=
  F.arr_mul (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_swapT (X : C.Ob) (Y : C.Ob) : F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) :=
  F.arr_swap (F.dom_all _) (F.dom_all _)

theorem apart_obT (h : X.Apart Y) : (F.ob X).Apart (F.ob Y) :=
  F.apart_ob (F.dom_all _) (F.dom_all _) h

theorem link_mulT (X : C.Ob) (Y : C.Ob) : F.link (X * Y) = F.link X * F.link Y :=
  F.link_mul (F.dom_all _) (F.dom_all _)
end
variable [C.Tag] [D.Tag] [F.StrictTag]

theorem arr_enterT (X : C.Ob) (r : ℝ) : F.arr (X.enter r) = (F.ob X).enter r :=
  F.arr_enter (F.dom_all _) r

theorem ob_tagT (X : C.Ob) (r : ℝ) : F.ob (X.tag r) = (F.ob X).tag r :=
  F.ob_tag (F.dom_all _) r

theorem link_tagT (X : C.Ob) (r : ℝ) : F.link (X.tag r) = (F.link X).tag r :=
  F.link_tag (F.dom_all _) r
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C03.Limit.BArr.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace BLink
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
section
variable (a b : L.BLink)

theorem arr_on (f) : (Sheet.Arr.On (a.arr b f) a.tgt b.tgt) :=
  V.lift_on ..

@[simp] theorem src_arr (f) : (a.arr b f).src = a.tgt := (a.arr_on b f).src

@[simp] theorem tgt_arr (f) : (a.arr b f).tgt = b.tgt := (a.arr_on b f).tgt

theorem arr_congr (h : ∀ᶠ i in U, f i = g i) : a.arr b f = a.arr b g :=
  congrArg (V.lift a.tgt b.tgt) (a.g.arr_congr b.g (h.mono fun _ hi => congrArg _ hi))

theorem arr_self [L.BundleLaws] (h : ∀ᶠ i in U, (Sheet.Arr.On (f i) (a.src i) (b.src i))) :
    a.Arr b f (a.arr b f) :=
  BundleLaws.arr a b h
end
variable {a b c d : L.BLink}
namespace Arr

theorem src (h : a.Arr b f f') : f'.src = a.tgt := h.on.src

theorem tgt (h : a.Arr b f f') : f'.tgt = b.tgt := h.on.tgt

theorem eq (h : a.Arr b f f') : a.arr b f = f' := by
  rw [arr,h.eta.eq]
  exact V.lift_eta a.bundle_tgt b.bundle_tgt h.on

theorem unique (h : a.Arr b f f') (k : a.Arr b f g') : f' = g' := h.eq.symm.trans k.eq

theorem eq_of (h : a.Arr b f f') (k : a.Arr b g g') (e : ∀ᶠ i in U, f i = g i) :
    f' = g' :=
  h.eq.symm.trans ((a.arr_congr b e).trans k.eq)

theorem congr (h : a.Arr b f f') (e : ∀ᶠ i in U, f i = g i) : a.Arr b g f' :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.on,
   h.eta.congr (e.mono fun _ he => congrArg _ he)⟩

theorem short [L.BundleLaws] (h : a.Arr b f f') (k : b.Arr c g g')
    (s : ∀ᶠ i in U, ShortExact (f i) (g i)) : ShortExact f' g' :=
  BundleLaws.short h k s
end Arr
section
variable (a b) [L.BundleLaws]
variable {s : ∀ i, (W i).G.Arr} {t : V.G.Arr}

theorem integral (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Integral (a.src i) (b.src i) (s i)) :
    V.Integral a.tgt b.tgt t := by
  let f := fun i => (W i).lift (a.src i) (b.src i) (s i)
  have k := a.arr_self b (f := f) (.of_forall fun _ => lift_on ..)
  exact ⟨a.bundle_tgt, b.bundle_tgt, by rw [a.eta_tgt,b.eta_tgt]; exact h.on,
    _, k.on, (k.eta.congr (e.mono fun _ hi => hi.eta_lift)).unique h⟩

theorem Arr.lift (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Integral (a.src i) (b.src i) (s i)) :
    a.Arr b (fun i => (W i).lift (a.src i) (b.src i) (s i)) (V.lift a.tgt b.tgt t) where
  host := .of_forall fun _ => lift_on ..
  on := V.lift_on ..
  eta := by
    rw [(a.integral b h e).eta_lift]
    exact h.congr (e.mono fun _ hi => hi.eta_lift.symm)
end
section
variable (a b)

theorem id_eta (e : a.g = b.g) :
    a.g.Arr b.g (fun i => ((W i).η.ob (a.src i)).id) (V.η.ob a.tgt).id := by
  rw [← e, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.id a.g).congr
    (a.eta_src.mono fun _ hi => congrArg _ hi.symm)

theorem below [L.BundleLaws] (e : a.g = b.g)
    (h : ∀ᶠ i in U, (W i).Below (a.src i) (b.src i)) :
    V.Below a.tgt b.tgt :=
  ⟨a.integral b (a.id_eta b e) (h.mono fun _ hi => hi.toIntegral)⟩

theorem Arr.incl [L.BundleLaws] (e : a.g = b.g)
    (h : ∀ᶠ i in U, (W i).Below (a.src i) (b.src i)) :
    a.Arr b (fun i => (W i).incl (a.src i) (b.src i)) (V.incl a.tgt b.tgt) :=
  Arr.lift a b (a.id_eta b e) (h.mono fun _ hi => hi.toIntegral)
end
namespace Arr

theorem id (a : L.BLink) : a.Arr a (fun i => (a.src i).id) a.tgt.id where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by simpa only [Sheet.Map.arr_idT] using a.id_eta a rfl

theorem comp (h : b.Arr c g g') (k : a.Arr b f f') :
    a.Arr c (fun i => (Sheet.Arr.comp (g i) (f i))) ((Sheet.Arr.comp g' f')) where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.comp ki
  on := h.on.comp k.on
  eta := by
    rw [V.η.arr_compT (k.tgt.trans h.src.symm)]
    exact (h.eta.comp k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_compT (ki.tgt.trans hi.src.symm)).symm)

theorem add (h : a.Arr b f f') (k : a.Arr b g g') :
    a.Arr b (fun i => f i + g i) (f' + g') where
  host := h.host.mono fun _ hi => ⟨hi.src,hi.tgt⟩
  on := ⟨h.src,h.tgt⟩
  eta := by
    rw [V.η.arr_addT (h.on.par k.on)]
    exact (h.eta.add k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_addT (hi.par ki)).symm)

theorem sub (h : a.Arr b f f') (k : a.Arr b g g') :
    a.Arr b (fun i => f i - g i) (f' - g') where
  host := h.host.mono fun _ hi => ⟨hi.src,hi.tgt⟩
  on := ⟨h.src,h.tgt⟩
  eta := by
    rw [V.η.arr_subT (h.on.par k.on)]
    exact (h.eta.sub k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_subT (hi.par ki)).symm)

theorem neg (h : a.Arr b f f') : a.Arr b (fun i => -f i) (-f') where
  host := h.host.mono fun _ hi => hi.neg
  on := h.on.neg
  eta := by simpa only [Sheet.Map.arr_negT] using h.eta.neg

theorem zero (a b : L.BLink) :
    a.Arr b (fun i => (a.src i).zero (b.src i)) (a.tgt.zero b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_zeroT, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.zero a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem mono (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Mono) : f'.Mono :=
  a.bundle_tgt.mono h.src (h.eta.mono (e.mono fun i hi => (W i).η.mono_arrT hi))

theorem iso [L.BundleLaws] (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Iso) : f'.Iso := by
  refine a.bundle_tgt.iso h.on (h.eta.iso (e.mono fun i hi => (W i).η.iso_arrT hi)) ?_
  exact le_of_tendsto_of_tendsto b.d a.d ((h.host.and e).mono fun i ⟨hi,ki⟩ =>
    ((W i).d_iso hi ki).ge)

theorem inv [L.BundleLaws] (h : a.Arr b f f') (e : ∀ᶠ i in U, (f i).Iso) :
    b.Arr a (fun i => (f i).inv) f'.inv where
  host := h.host.mono fun _ hi => by simp [hi.src, hi.tgt]
  on := by simp [h.src,h.tgt]
  eta := by
    rw [V.η.arr_invT (h.iso e)]
    exact (h.eta.inv (e.mono fun i hi => (W i).η.iso_arrT hi)).congr
      (e.mono fun i hi => ((W i).η.arr_invT hi).symm)
variable [∀ i, (W i).Strict] [V.Strict]

theorem fst (a b : L.BLink) :
    (a.plus b).Arr a (fun i => (a.src i).fst (b.src i)) (a.tgt.fst b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_fstT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.fst a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem snd (a b : L.BLink) :
    (a.plus b).Arr b (fun i => (a.src i).snd (b.src i)) (a.tgt.snd b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_sndT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.snd a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem inl (a b : L.BLink) :
    a.Arr (a.plus b) (fun i => (a.src i).inl (b.src i)) (a.tgt.inl b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_inlT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.inl a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem inr (a b : L.BLink) :
    b.Arr (a.plus b) (fun i => (a.src i).inr (b.src i)) (a.tgt.inr b.tgt) where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  on := ⟨rfl,rfl⟩
  eta := by
    simp only [Sheet.Map.arr_inrT, g_plus, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.inr a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem swap (a b : L.BLink) :
    (a * b).Arr (b * a) (fun i => (a.src i).swap (b.src i)) (a.tgt.swap b.tgt) where
  host := .of_forall fun _ => Ob.swap_on ..
  on := Ob.swap_on ..
  eta := by
    simp only [Sheet.Map.arr_swapT, g_mul, a.eta_tgt, b.eta_tgt]
    apply (Sheet.Map.UPLink.Arr.swap a.g b.g).congr
    filter_upwards [a.eta_src,b.eta_src] with i ha hb
    rw [ha,hb]

theorem plus (h : a.Arr b f f') (k : c.Arr d g g') :
    (a.plus c).Arr (b.plus d) (fun i => (Sheet.HasPlus.plus (f i) (g i))) ((Sheet.HasPlus.plus f' g')) where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.plus ki
  on := h.on.plus k.on
  eta := by simpa only [Sheet.Map.arr_plusT, g_plus] using h.eta.plus k.eta

theorem mul (h : a.Arr b f f') (k : c.Arr d g g') :
    (a * c).Arr (b * d) (fun i => f i * g i) (f' * g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.mul ki
  on := h.on.mul k.on
  eta := by simpa only [Sheet.Map.arr_mulT, g_mul] using h.eta.mul k.eta

theorem pair (h : a.Arr b f f') (k : a.Arr c g g') :
    a.Arr (b.plus c) (fun i => (f i).pair (g i)) (f'.pair g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.pair ki
  on := h.on.pair k.on
  eta := by
    rw [V.η.arr_pairT (h.src.trans k.src.symm)]
    exact (h.eta.pair k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_pairT (hi.src.trans ki.src.symm)).symm)

theorem copair (h : a.Arr b f f') (k : c.Arr b g g') :
    (a.plus c).Arr b (fun i => (f i).copair (g i)) (f'.copair g') where
  host := (h.host.and k.host).mono fun _ ⟨hi,ki⟩ => hi.copair ki
  on := h.on.copair k.on
  eta := by
    rw [V.η.arr_copairT (h.tgt.trans k.tgt.symm)]
    exact (h.eta.copair k.eta).congr ((h.host.and k.host).mono fun i ⟨hi,ki⟩ =>
      ((W i).η.arr_copairT (hi.tgt.trans ki.tgt.symm)).symm)
end Arr

theorem Arr.one : (1 : L.BLink).Arr 1 (fun _ => 1) 1 := by
  simpa only [src_one,Pi.one_apply,tgt_one,Ob.id_one] using Arr.id (1 : L.BLink)

def cmp (a b : L.BLink) : V.C.Arr :=
  a.arr b (fun i => (a.src i).id)

theorem cmp_on (a b : L.BLink) : (Sheet.Arr.On (a.cmp b) a.tgt b.tgt) := a.arr_on b _

@[simp] theorem src_cmp (a b : L.BLink) : (a.cmp b).src = a.tgt := (a.cmp_on b).src

@[simp] theorem tgt_cmp (a b : L.BLink) : (a.cmp b).tgt = b.tgt := (a.cmp_on b).tgt

@[simp] theorem cmp_self (a : L.BLink) : a.cmp a = a.tgt.id := (Arr.id a).eq

structure Same (a b : L.BLink) : Prop where
  src : ∀ᶠ i in U, a.src i = b.src i
  tgt : a.tgt = b.tgt
  g : a.g.Same b.g
namespace Same

theorem refl (a : L.BLink) : a.Same a :=
  ⟨.of_forall fun _ => rfl, rfl, rfl⟩

theorem symm (h : a.Same b) : b.Same a :=
  ⟨h.src.mono fun _ hi => hi.symm, h.tgt.symm, h.g.symm⟩

theorem trans (h : a.Same b) (k : b.Same c) : a.Same c :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => hi.trans ki, h.tgt.trans k.tgt, h.g.trans k.g⟩

theorem plus (h : a.Same c) (k : b.Same d) : (a.plus b).Same (c.plus d) :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => congrArg₂ _ hi ki,
   congrArg₂ _ h.tgt k.tgt, h.g.plus k.g⟩

theorem mul (h : a.Same c) (k : b.Same d) : (a * b).Same (c * d) :=
  ⟨(h.src.and k.src).mono fun _ ⟨hi,ki⟩ => congrArg₂ _ hi ki,
   congrArg₂ _ h.tgt k.tgt, h.g.mul k.g⟩

theorem arr (h : a.Same c) (k : b.Same d) : a.arr b = c.arr d := by
  unfold BLink.arr
  rw [h.tgt,k.tgt,h.g.arr k.g]

theorem cmp (h : a.Same b) : a.cmp b = a.tgt.id := by
  rw [BLink.cmp, (refl a).arr h.symm]
  exact cmp_self a
end Same

theorem Arr.same (h : a.Arr b f f') (j : a.Same c) (k : b.Same d) :
    c.Arr d f f' where
  host := by
    filter_upwards [h.host,j.src,k.src] with i hi ji ki
    rwa [← ji, ← ki]
  on := by rw [← j.tgt, ← k.tgt]; exact h.on
  eta := h.eta.same j.g k.g
variable [L.BundleLaws]

theorem isom (a b : L.BLink) {s t} (h : a.g.Arr b.g s t)
    (e : ∀ᶠ i in U, (W i).Isom (a.src i) (b.src i) (s i)) :
    V.Isom a.tgt b.tgt t :=
  have he := e.mono (fun _ hi => hi.toIntegral)
  ⟨a.integral b h he, (Arr.lift a b h he).iso (e.mono fun _ hi => hi.iso_lift)⟩
section
variable (h : ∀ᶠ i in U, a.src i = b.src i)
include h

theorem arr_cmp : a.Arr b (fun i => (a.src i).id) (a.cmp b) :=
  a.arr_self b (h.mono fun _ hi => ⟨rfl,hi⟩)

theorem iso_cmp : (a.cmp b).Iso :=
  (arr_cmp h).iso (.of_forall fun _ => Ob.iso_id _)

theorem eta_cmp : V.η.arr (a.cmp b) = a.g.cmp b.g := by
  refine (arr_cmp h).eta.unique ((Sheet.Map.UPLink.arr_cmp ?_).congr ?_)
  · filter_upwards [a.eta_src, b.eta_src, h] with i ha hb hi
    rw [← ha, ← hb, hi]
  · filter_upwards [a.eta_src] with i hi
    rw [(W i).η.arr_idT,hi]

theorem isom_cmp : V.Isom a.tgt b.tgt (a.g.cmp b.g) :=
  V.isom a.bundle_tgt (a.cmp_on b) (iso_cmp h) (eta_cmp h)

theorem Same.of_g [V.Strict] (k : a.g.Same b.g) : a.Same b :=
  ⟨h, Coh.Isom.eq (by rw [a.eta_tgt, ← k.cmp]; exact isom_cmp h), k⟩

theorem transport_cmp [V.Strict] :
    V.transport a.tgt (a.g.cmp b.g) = b.tgt :=
  (isom_cmp h).transport_eq

theorem cmp_cmp (k : ∀ᶠ i in U, b.src i = c.src i) :
    (Sheet.Arr.comp (b.cmp c) (a.cmp b)) = a.cmp c := by
  refine ((arr_cmp k).comp (arr_cmp h)).eq_of
    (arr_cmp ((h.and k).mono fun _ ⟨hi,ki⟩ => hi.trans ki)) ?_
  filter_upwards [h] with i hi
  simp [hi]

theorem inv_cmp : (a.cmp b).inv = b.cmp a := by
  apply (iso_cmp h).epi.cancel (by simp) (by simp)
  rw [(iso_cmp h).inv_comp, cmp_cmp h (h.mono fun _ hi => hi.symm), cmp_self, src_cmp]
end

theorem Arr.cmp (h : a.Arr b f f') (k : c.Arr d f g') :
    (Sheet.Arr.comp g' (a.cmp c)) = (Sheet.Arr.comp (b.cmp d) f') := by
  have e := h.host.and k.host
  have s := e.mono fun _ ⟨hi,ki⟩ => hi.src.symm.trans ki.src
  have t := e.mono fun _ ⟨hi,ki⟩ => hi.tgt.symm.trans ki.tgt
  exact (k.comp (arr_cmp s)).eq_of ((arr_cmp t).comp h)
    (h.host.mono fun _ hi => by rw [Sheet.Arr.comp_id hi.src, Sheet.Arr.id_comp hi.tgt])
end BLink
variable [L.BundleLaws] [V.Strict]

theorem Pass.same {A l m B} (h : L.Pass A l B) (e : l.Same m) : L.Pass A m B := by
  let a : L.BLink := ⟨_,_,_,h⟩
  obtain ⟨C,k⟩ := L.passLaw.exists_pass a.adm m
    ((a.eta_src.and e.src).mono fun _ ⟨hi,ei⟩ => hi.trans ei)
  let b : L.BLink := ⟨_,_,_,k⟩
  have p : a.Same b := .of_g (.of_forall fun _ => rfl) e
  rw [show B = C from p.tgt]
  exact k

def BLink.tighten (a : L.BLink) : L.BLink where
  src := a.src
  tgt := a.tgt
  g := a.g.replaceSrc (a.eta_src.mono fun _ hi => hi.symm)
  pass := a.pass.same (a.g.same_replaceSrc _)

theorem BLink.same_tighten (a : L.BLink) : a.Same a.tighten :=
  ⟨.of_forall fun _ => rfl, rfl, a.g.same_replaceSrc (a.eta_src.mono fun _ hi => hi.symm)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.LinkOps.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace TLink
variable [L.FractionLaws] (x y : L.TLink) (a b : L.BLink)

@[simp] theorem src_zero : (0 : L.TLink).src = 0 := rfl

@[simp] theorem tgt_zero : (0 : L.TLink).tgt = 0 := rfl

@[simp] theorem num_zero : (0 : L.TLink).num = 0 := rfl

@[simp] theorem p_zero : (0 : L.TLink).p = fun i => (0 : (W i).C.Ob).id := rfl

@[simp] theorem q_zero : (0 : L.TLink).q = (0 : V.C.Ob).id := rfl

@[simp] theorem src_mul : (x * y).src = x.src * y.src := rfl

@[simp] theorem tgt_mul : (x * y).tgt = x.tgt * y.tgt := rfl

@[simp] theorem num_mul : (x * y).num = x.num * y.num := rfl

@[simp] theorem p_mul : (x * y).p = x.p * y.p := rfl

@[simp] theorem q_mul : (x * y).q = x.q * y.q := rfl

@[simp] theorem src_plusP : (x.plus y).src = fun i => (Sheet.HasPlus.plus (x.src i) (y.src i)) := rfl

@[simp] theorem tgt_plusP : (x.plus y).tgt = (Sheet.HasPlus.plus x.tgt y.tgt) := rfl

@[simp] theorem num_plus : (x.plus y).num = x.num.plus y.num := rfl

@[simp] theorem p_plus : (x.plus y).p = fun i => (Sheet.HasPlus.plus (x.p i) (y.p i)) := rfl

@[simp] theorem q_plus : (x.plus y).q = (Sheet.HasPlus.plus x.q y.q) := rfl

@[simp] theorem src_mulLeft : (x.mulLeft a).src = a.src * x.src := rfl

@[simp] theorem tgt_mulLeft : (x.mulLeft a).tgt = a.tgt * x.tgt := rfl

@[simp] theorem num_mulLeft : (x.mulLeft a).num = a * x.num := rfl

@[simp] theorem p_mulLeft : (x.mulLeft a).p = fun i => (a.src i).id * x.p i := rfl

@[simp] theorem q_mulLeft : (x.mulLeft a).q = a.tgt.id * x.q := rfl

@[simp] theorem src_mulRight : (x.mulRight a).src = x.src * a.src := rfl

@[simp] theorem tgt_mulRight : (x.mulRight a).tgt = x.tgt * a.tgt := rfl

@[simp] theorem num_mulRight : (x.mulRight a).num = x.num * a := rfl

@[simp] theorem p_mulRight : (x.mulRight a).p = fun i => x.p i * (a.src i).id := rfl

@[simp] theorem q_mulRight : (x.mulRight a).q = x.q * a.tgt.id := rfl

instance : Semigroup L.TLink where
  mul_assoc _ _ _ := ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)
    (mul_assoc ..)

@[simp] theorem mulLeft_one : x.mulLeft 1 = x := by
  apply ext <;> simp [Ob.id_one]

@[simp] theorem mulRight_one : x.mulRight 1 = x := by
  apply ext <;> simp [Ob.id_one]

theorem mulLeft_mul : x.mulLeft (a * b) = (x.mulLeft b).mulLeft a := by
  apply ext <;> simp [Ob.id_mul, mul_assoc]

theorem mulRight_mul : x.mulRight (a * b) = (x.mulRight a).mulRight b := by
  apply ext <;> simp [Ob.id_mul, mul_assoc]

theorem mulRight_mulLeft :
    (x.mulLeft a).mulRight b = (x.mulRight b).mulLeft a := by
  apply ext <;> simp [mul_assoc]

theorem mulLeft_mul_assoc : x.mulLeft a * y = (x * y).mulLeft a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..

theorem mul_mulRight_assoc : (x * y).mulRight a = x * y.mulRight a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..

theorem mulRight_mul_assoc : x.mulRight a * y = x * y.mulLeft a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..
namespace Cut
variable {x} {A : ∀ i, (W i).C.Cut} {B : V.C.Cut} (h : x.Cut A B)

@[simp] theorem src_sub : h.sub.src = fun i => (x.src i).sub (A i) := rfl

@[simp] theorem tgt_sub : h.sub.tgt = x.tgt.sub B := rfl

@[simp] theorem num_sub : h.sub.num = h.numerator := rfl

@[simp] theorem p_sub : h.sub.p = fun i => (x.p i).subMap ((x.p i).comap (A i)) (A i) := rfl

@[simp] theorem q_sub : h.sub.q = x.q.subMap (x.q.comap B) B := rfl

@[simp] theorem src_quot : h.quot.src = fun i => (x.src i).quot (A i) := rfl

@[simp] theorem tgt_quot : h.quot.tgt = x.tgt.quot B := rfl

@[simp] theorem num_quot : h.quot.num = x.num := rfl

@[simp] theorem p_quot : h.quot.p = fun i => (Sheet.Arr.comp ((x.src i).proj (A i)) (x.p i)) := rfl

@[simp] theorem q_quot : h.quot.q = (Sheet.Arr.comp (x.tgt.proj B) x.q) := rfl
omit [L.FractionLaws]

@[simp] theorem src_numerator :
    h.numerator.src = fun i => (x.num.src i).sub ((x.p i).comap (A i)) := rfl

@[simp] theorem tgt_numerator : h.numerator.tgt = x.num.tgt.sub (x.q.comap B) := rfl

@[simp] theorem g_numerator : h.numerator.g = x.num.g := rfl
end Cut
end TLink
namespace Lines
variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable (s t : ℝ) (a : L.BLink) (x : L.TLink)

@[simp] theorem src_line : (p.line t).src = fun i => (v i).line t := rfl

@[simp] theorem tgt_line : (p.line t).tgt = w.line t := rfl

@[simp] theorem g_line : (p.line t).g = 1 := rfl

@[simp] theorem src_shift : (p.shift t a).src = fun i => (v i).shift t (a.src i) := rfl

@[simp] theorem tgt_shift : (p.shift t a).tgt = w.shift t a.tgt := rfl

@[simp] theorem g_shift : (p.shift t a).g = a.g := one_mul a.g

@[simp] theorem line_zero : p.line 0 = 1 :=
  BLink.ext (funext fun i => (v i).zero) w.zero rfl

theorem line_add : p.line (s+t) = p.line s * p.line t :=
  BLink.ext (funext fun i => (v i).add s t) (w.add s t) (one_mul 1).symm

@[simp] theorem shift_zero : p.shift 0 a = a := by simp [shift]

theorem shift_add : p.shift (s+t) a = p.shift s (p.shift t a) := by
  rw [shift, line_add, mul_assoc]
  rfl
variable [L.FractionLaws]
variable {h : ℝ} (hh : 0 ≤ h) {l u : ℝ} (e : l ≤ u)

@[simp] theorem src_shiftT : (p.shiftT t x).src = fun i => (v i).shift t (x.src i) := rfl

@[simp] theorem tgt_shiftT : (p.shiftT t x).tgt = w.shift t x.tgt := rfl

@[simp] theorem num_shiftT : (p.shiftT t x).num = p.shift t x.num := rfl

@[simp] theorem p_shiftT : (p.shiftT t x).p = fun i => (v i).shiftArr t (x.p i) := rfl

@[simp] theorem q_shiftT : (p.shiftT t x).q = w.shiftArr t x.q := rfl

@[simp] theorem src_red : (p.red hh a).src = fun i => (v i).red h (a.src i) := rfl

@[simp] theorem tgt_red : (p.red hh a).tgt = w.red h a.tgt := rfl

@[simp] theorem num_red : (p.red hh a).num = a := rfl

@[simp] theorem p_red : (p.red hh a).p = fun i => (v i).reduce h (a.src i) := rfl

@[simp] theorem q_red : (p.red hh a).q = w.reduce h a.tgt := rfl

@[simp] theorem src_win : (p.win e a).src = fun i => (v i).win l u (a.src i) := rfl

@[simp] theorem tgt_win : (p.win e a).tgt = w.win l u a.tgt := rfl

@[simp] theorem num_win : (p.win e a).num = p.shift u a := rfl

@[simp] theorem p_win : (p.win e a).p = fun i => (v i).winProj l u (a.src i) := rfl

@[simp] theorem q_win : (p.win e a).q = w.winProj l u a.tgt := rfl

@[simp] theorem shiftT_zero : p.shiftT 0 x = x := by simp [shiftT]

theorem shiftT_add : p.shiftT (s+t) x = p.shiftT s (p.shiftT t x) := by
  rw [shiftT, line_add, TLink.mulLeft_mul]
  rfl
end Lines
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.TArr.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace TLink

theorem p_on (x : L.TLink) : ∀ᶠ i in U, (Sheet.Arr.On (x.p i) (x.num.src i) (x.src i)) :=
  x.frac.host.mono fun _ hi => hi.2.1

theorem q_on (x : L.TLink) : (Sheet.Arr.On x.q x.num.tgt x.tgt) := x.frac.on
variable {x y z w : L.TLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut} {a b : L.BLink}
variable [L.FractionLaws]

theorem Arr.src (h : x.Arr y f f') : f'.src = x.tgt := h.on.src

theorem Arr.tgt (h : x.Arr y f f') : f'.tgt = y.tgt := h.on.tgt
section
variable [L.ArrowLaws]

theorem arr_self (x y : L.TLink) (h : ∀ᶠ i in U, (Sheet.Arr.On (f i) (x.src i) (y.src i))) :
    x.Arr y f (x.arr y f) :=
  Classical.epsilon_spec (ArrowLaws.total x y h)
namespace Arr

theorem map (h : x.Arr y f f') (k : x.Cut A B) :
    y.Cut (fun i => (f i).map (A i)) (f'.map B) :=
  ArrowLaws.map h k

theorem comap (h : x.Arr y f f') (k : y.Cut A B) :
    x.Cut (fun i => (f i).comap (A i)) (f'.comap B) :=
  ArrowLaws.comap h k

theorem comp (h : y.Arr z g g') (k : x.Arr y f f') :
    x.Arr z (fun i => (Sheet.Arr.comp (g i) (f i))) ((Sheet.Arr.comp g' f')) :=
  ArrowLaws.comp h k

theorem plus (h : x.Arr y f f') (k : z.Arr w g g') :
    (x.plus z).Arr (y.plus w) (fun i => (Sheet.HasPlus.plus (f i) (g i))) ((Sheet.HasPlus.plus f' g')) :=
  ArrowLaws.plus h k

theorem mul (h : x.Arr y f f') (k : z.Arr w g g') :
    (x * z).Arr (y * w) (fun i => f i * g i) (f' * g') :=
  ArrowLaws.mul h k

theorem mulLeft (h : x.Arr y f f') (k : a.Arr b g g') :
    (x.mulLeft a).Arr (y.mulLeft b) (fun i => g i * f i) (g' * f') :=
  ArrowLaws.mul_left k h

theorem mulRight (h : x.Arr y f f') (k : a.Arr b g g') :
    (x.mulRight a).Arr (y.mulRight b) (fun i => f i * g i) (f' * g') :=
  ArrowLaws.mul_right h k
end Arr

theorem Cut.incl (h : x.Cut A B) :
    h.sub.Arr x (fun i => (x.src i).incl (A i)) (x.tgt.incl B) :=
  ArrowLaws.incl h

theorem Cut.proj (h : x.Cut A B) :
    x.Arr h.quot (fun i => (x.src i).proj (A i)) (x.tgt.proj B) :=
  ArrowLaws.proj h
end
variable [L.CutLaws]
namespace Arr

theorem unique (h : x.Arr y f f') (k : x.Arr y f g') : f' = g' :=
  (Sheet.Arr.graph_inj (h.on.par k.on)).mp (h.graph.unique k.graph)

theorem congr (h : x.Arr y f f') (e : ∀ᶠ i in U, f i = g i) : x.Arr y g f' :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.on,
   h.graph.congr (e.mono fun _ hi => congrArg _ hi)⟩

theorem eq_of (h : x.Arr y f f') (k : x.Arr y g g') (e : ∀ᶠ i in U, f i = g i) :
    f' = g' :=
  (h.congr e).unique k

theorem eq (h : x.Arr y f f') : x.arr y f = f' :=
  h.unique (Classical.epsilon_spec ⟨_,h⟩) |>.symm

theorem square (m : x.num.Arr y.num f f')
    (p : ∀ᶠ i in U, ((Sheet.Arr.On (g i) (x.src i) (y.src i))) ∧ (Sheet.Arr.comp (g i) (x.p i)) = (Sheet.Arr.comp (y.p i) (f i)))
    (on : (Sheet.Arr.On g' x.tgt y.tgt)) (q : (Sheet.Arr.comp g' x.q) = (Sheet.Arr.comp y.q f')) :
    x.Arr y g g' :=
  CutLaws.square m p on q
open Sheet.Arr

theorem id (x : L.TLink) : x.Arr x (fun i => (x.src i).id) x.tgt.id := by
  refine square (BLink.Arr.id x.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on] with i h
    exact ⟨⟨rfl,rfl⟩, by rw [id_comp h.tgt, comp_id h.src]⟩
  · rw [id_comp x.q_on.tgt, comp_id x.q_on.src]

theorem zero (x y : L.TLink) :
    x.Arr y (fun i => (x.src i).zero (y.src i)) (x.tgt.zero y.tgt) := by
  refine square (BLink.Arr.zero x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    exact ⟨⟨rfl,rfl⟩, by simp [hx.src,hy.tgt]⟩
  · simp [x.q_on.src,y.q_on.tgt]
section
variable [∀ i, (W i).Strict] [V.Strict]

theorem fst (x y : L.TLink) :
    (x.plus y).Arr x (fun i => (x.src i).fst (y.src i)) (x.tgt.fst y.tgt) := by
  refine square (BLink.Arr.fst x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, fst_plusP hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, fst_plusP x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem snd (x y : L.TLink) :
    (x.plus y).Arr y (fun i => (x.src i).snd (y.src i)) (x.tgt.snd y.tgt) := by
  refine square (BLink.Arr.snd x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, snd_plusP hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, snd_plusP x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem inl (x y : L.TLink) :
    x.Arr (x.plus y) (fun i => (x.src i).inl (y.src i)) (x.tgt.inl y.tgt) := by
  refine square (BLink.Arr.inl x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, plus_inlP hx.src hy.src, hx.tgt, hy.tgt]
  · rw [q_plus, plus_inlP x.q_on.src y.q_on.src, x.q_on.tgt, y.q_on.tgt]

theorem inr (x y : L.TLink) :
    y.Arr (x.plus y) (fun i => (x.src i).inr (y.src i)) (x.tgt.inr y.tgt) := by
  refine square (BLink.Arr.inr x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, plus_inrP hx.src hy.src, hx.tgt, hy.tgt]
  · rw [q_plus, plus_inrP x.q_on.src y.q_on.src, x.q_on.tgt, y.q_on.tgt]

theorem swap (x y : L.TLink) :
    (x * y).Arr (y * x) (fun i => (x.src i).swap (y.src i)) (x.tgt.swap y.tgt) := by
  refine square (BLink.Arr.swap x.num y.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx hy⟩
  · exact Ob.swap_nat_on x.q_on y.q_on

theorem swapLeft (a : L.BLink) (x : L.TLink) :
    (x.mulLeft a).Arr (x.mulRight a)
      (fun i => (a.src i).swap (x.src i)) (a.tgt.swap x.tgt) := by
  refine square (BLink.Arr.swap a x.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on ⟨rfl,rfl⟩ hx⟩
  · exact Ob.swap_nat_on ⟨rfl,rfl⟩ x.q_on

theorem swapRight (x : L.TLink) (a : L.BLink) :
    (x.mulRight a).Arr (x.mulLeft a)
      (fun i => (x.src i).swap (a.src i)) (x.tgt.swap a.tgt) := by
  refine square (BLink.Arr.swap x.num a) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx ⟨rfl,rfl⟩⟩
  · exact Ob.swap_nat_on x.q_on ⟨rfl,rfl⟩
end

theorem id_neg (x : L.TLink) : x.Arr x (fun i => -(x.src i).id) (-x.tgt.id) := by
  refine square (BLink.Arr.id x.num).neg ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨⟨rfl,rfl⟩, by rw [neg_comp, comp_neg, id_comp hx.tgt, comp_id hx.src]⟩
  · rw [neg_comp, comp_neg, id_comp x.q_on.tgt, comp_id x.q_on.src]
variable [L.ArrowLaws]

theorem neg (h : x.Arr y f f') : x.Arr y (fun i => -f i) (-f') := by
  have k := (id_neg y).comp h
  rw [neg_comp, id_comp h.tgt] at k
  exact k.congr (h.host.mono fun _ hi => by rw [neg_comp, id_comp hi.tgt])
section
variable [∀ i, (W i).Strict] [V.Strict]

theorem pair (h : x.Arr y f f') (k : x.Arr z g g') :
    x.Arr (y.plus z) (fun i => (f i).pair (g i)) (f'.pair g') := by
  have p := h.host.and k.host
  obtain ⟨s,t⟩ := ArrowLaws.total x (y.plus z) (p.mono fun _ ⟨hi,ki⟩ => hi.pair ki)
  have e := ((fst y z).comp t).eq_of h
    (p.mono fun _ ⟨hi,ki⟩ => fst_comp_pairP hi.tgt ki.tgt)
  have d := ((snd y z).comp t).eq_of k
    (p.mono fun _ ⟨hi,ki⟩ => snd_comp_pair hi.tgt ki.tgt (hi.src.trans ki.src.symm))
  rwa [← e, ← d, pair_eta (show s.tgt = (Sheet.HasPlus.plus y.tgt z.tgt) from t.tgt)]

theorem copair (h : x.Arr z f f') (k : y.Arr z g g') :
    (x.plus y).Arr z (fun i => (f i).copair (g i)) (f'.copair g') := by
  have p := h.host.and k.host
  obtain ⟨s,t⟩ := ArrowLaws.total (x.plus y) z (p.mono fun _ ⟨hi,ki⟩ => hi.copair ki)
  have e := (t.comp (inl x y)).eq_of h
    (p.mono fun _ ⟨hi,ki⟩ => copair_inl hi.src ki.src)
  have d := (t.comp (inr x y)).eq_of k
    (p.mono fun _ ⟨hi,ki⟩ => copair_inr hi.src ki.src (hi.tgt.trans ki.tgt.symm))
  rwa [← e, ← d, copair_eta (show s.src = (Sheet.HasPlus.plus x.tgt y.tgt) from t.src)]

theorem add (h : x.Arr y f f') (k : x.Arr y g g') :
    x.Arr y (fun i => f i + g i) (f' + g') := by
  have t := ((id y).copair (id y)).comp (h.pair k)
  rw [copair_pair h.tgt k.tgt, id_comp h.tgt, id_comp k.tgt] at t
  refine t.congr ?_
  filter_upwards [h.host, k.host] with i hi ki
  rw [copair_pair hi.tgt ki.tgt, id_comp hi.tgt, id_comp ki.tgt]

theorem sub (h : x.Arr y f f') (k : x.Arr y g g') :
    x.Arr y (fun i => f i - g i) (f' - g') :=
  h.add k.neg
end

theorem im (h : x.Arr y f f') : y.Cut (fun i => (f i).im) f'.im := by
  rw [← map_full h.src]
  exact (h.map (Cut.full _)).congr (h.host.mono fun _ hi => map_full hi.src)

theorem ker (h : x.Arr y f f') : x.Cut (fun i => (f i).ker) f'.ker :=
  h.comap (Cut.bot _)

theorem mono (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Mono) : f'.Mono :=
  h.ker.eq_of (Cut.bot _) e

theorem epi (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Epi) : f'.Epi := by
  rw [Epi, h.tgt]
  refine h.im.eq_of (Cut.full _) ?_
  filter_upwards [h.host,e] with i hi ki
  rw [← hi.tgt]; exact ki

theorem iso (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Iso) : f'.Iso :=
  ⟨h.mono (e.mono fun _ hi => hi.1), h.epi (e.mono fun _ hi => hi.2)⟩

theorem exact_of (h : x.Arr y f f') (k : y.Arr z g g')
    (e : ∀ᶠ i in U, Exact (f i) (g i)) : Exact f' g' :=
  ⟨h.tgt.trans k.src.symm, h.im.eq_of k.ker (e.mono fun _ hi => hi.eq)⟩

theorem short (h : x.Arr y f f') (k : y.Arr z g g')
    (e : ∀ᶠ i in U, ShortExact (f i) (g i)) : ShortExact f' g' :=
  ⟨h.exact_of k (e.mono fun _ hi => hi.toExact), h.mono (e.mono fun _ hi => hi.mono),
   k.epi (e.mono fun _ hi => hi.epi)⟩

theorem of_mono (k : y.Arr z g g') (m : g'.Mono)
    (host : ∀ᶠ i in U, (Sheet.Arr.On (f i) (x.src i) (y.src i)))
    (on : (Sheet.Arr.On f' x.tgt y.tgt))
    (h : x.Arr z (fun i => (Sheet.Arr.comp (g i) (f i))) ((Sheet.Arr.comp g' f'))) :
    x.Arr y f f' := by
  obtain ⟨u,t⟩ := ArrowLaws.total x y host
  have := m.cancel (t.tgt.trans k.src.symm) (on.tgt.trans k.src.symm) ((k.comp t).unique h)
  rwa [← this]

theorem of_epi (k : x.Arr y g g') (m : g'.Epi)
    (host : ∀ᶠ i in U, (Sheet.Arr.On (f i) (y.src i) (z.src i)))
    (on : (Sheet.Arr.On f' y.tgt z.tgt))
    (h : x.Arr z (fun i => (Sheet.Arr.comp (f i) (g i))) ((Sheet.Arr.comp f' g'))) :
    y.Arr z f f' := by
  obtain ⟨u,t⟩ := ArrowLaws.total y z host
  have := m.cancel (k.tgt.trans t.src.symm) (k.tgt.trans on.src.symm) ((t.comp k).unique h)
  rwa [← this]

theorem inv (h : x.Arr y f f') (e : ∀ᶠ i in U, (f i).Iso) :
    y.Arr x (fun i => (f i).inv) f'.inv := by
  refine h.of_epi (h.iso e).epi (h.host.mono fun _ hi => by simp [hi.src,hi.tgt])
    (by simp [h.src,h.tgt]) ?_
  rw [(h.iso e).inv_comp, h.src]
  refine (id x).congr ?_
  filter_upwards [h.host,e] with i hi ki
  rw [ki.inv_comp, hi.src]
end Arr
end TLink
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.ArrowCore.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.ArrowProofs
open Sheet Filter Topology
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
open TLink

theorem cfst (h : x.Cut F G) (y : L.TLink) :
    (x.plus y).Cut (fun i => ((x.src i).fst (y.src i)).comap (F i))
      ((x.tgt.fst y.tgt).comap G) := by
  simp_rw [← Ob.box_full_right]
  exact h.box (TLink.Cut.full y)

theorem csnd (h : y.Cut F G) (x : L.TLink) :
    (x.plus y).Cut (fun i => ((x.src i).snd (y.src i)).comap (F i))
      ((x.tgt.snd y.tgt).comap G) := by
  simp_rw [← Ob.box_full_left]
  exact (TLink.Cut.full x).box h

theorem mfst (h : (x.plus y).Cut F G) :
    x.Cut (fun i => ((x.src i).fst (y.src i)).map (F i))
      ((x.tgt.fst y.tgt).map G) := by
  obtain ⟨K, k⟩ := CutLaws.total x
    (F := fun i => ((x.src i).fst (y.src i)).map (F i))
    (.of_forall fun i => Arr.map_le_full ..)
  have l := h.le
  have e : K = (x.tgt.fst y.tgt).map G := by
    apply ((Ob.epi_fstP x.tgt y.tgt).comap_inj k.le (Arr.map_le_full ..)).mp
    erw [Arr.comap_map, inf_eq_left.mpr l]
    refine (cfst k y).eq_of ((cfst (TLink.Cut.bot x) y).sup h) ?_
    filter_upwards [h.host] with i hi
    erw [Arr.comap_map, inf_eq_left.mpr hi]; rfl
  rwa [← e]

theorem msnd (h : (x.plus y).Cut F G) :
    y.Cut (fun i => ((x.src i).snd (y.src i)).map (F i))
      ((x.tgt.snd y.tgt).map G) := by
  obtain ⟨K, k⟩ := CutLaws.total y
    (F := fun i => ((x.src i).snd (y.src i)).map (F i))
    (.of_forall fun i => Arr.map_le_full ..)
  have l := h.le
  have e : K = (x.tgt.snd y.tgt).map G := by
    apply ((Ob.epi_sndP x.tgt y.tgt).comap_inj k.le (Arr.map_le_full ..)).mp
    erw [Arr.comap_map, inf_eq_left.mpr l]
    refine (csnd k x).eq_of ((csnd (TLink.Cut.bot y) x).sup h) ?_
    filter_upwards [h.host] with i hi
    erw [Arr.comap_map, inf_eq_left.mpr hi]; rfl
  rwa [← e]

theorem cinr (h : (x.plus y).Cut F G) :
    y.Cut (fun i => ((x.src i).inr (y.src i)).comap (F i))
      ((x.tgt.inr y.tgt).comap G) := by
  have aux {C : Sheet} (X Y : C.Ob) (Z : C.Cut) :
      (X.inr Y).comap Z = (X.snd Y).map (X.box Y ⊥ Y.full ⊓ Z) := by
    rw [← Ob.im_inr, ← Arr.map_comap, ← Arr.map_comp, Ob.snd_inr, Ob.map_id,
      inf_eq_left.mpr (by exact le_trans (Arr.comap_le_full (X.inr Y) Z) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (Ob.src_inr X Y)) (le_refl Y.full)))]
  simp_rw [aux]
  exact msnd (((TLink.Cut.bot x).box (TLink.Cut.full y)).inf h)

theorem total (x y : L.TLink) (h : ∀ᶠ i in U, (Sheet.Arr.On (f i) (x.src i) (y.src i))) :
    ∃ f', x.Arr y f f' := by
  obtain ⟨G, k⟩ := CutLaws.total (x.plus y) (F := fun i => (f i).graph)
    (h.mono fun _ p => p.graph_le_full)
  have is : x.tgt.IsGraph y.tgt G :=
    ⟨k.le,
      (mfst k).eq_of (TLink.Cut.full x) (h.mono fun _ p => p.isGraph.total),
      (cinr k).eq_of (TLink.Cut.bot y) (h.mono fun _ p => p.isGraph.single)⟩
  obtain ⟨g, on, rfl⟩ := is.exists_arr
  exact ⟨g, h, on, k⟩

theorem map (u : x.Arr y f f') (h : x.Cut F G) :
    y.Cut (fun i => (f i).map (F i)) (f'.map G) := by
  rw [f'.map_via_graph, u.src, u.tgt]
  refine (msnd (u.graph.inf (cfst h y))).congr ?_
  filter_upwards [u.host] with i p
  rw [(f i).map_via_graph, p.src, p.tgt]

theorem comap (u : x.Arr y f f') (h : y.Cut F G) :
    x.Cut (fun i => (f i).comap (F i)) (f'.comap G) := by
  rw [f'.comap_via_graph, u.src, u.tgt]
  refine (mfst (u.graph.inf (csnd h x))).congr ?_
  filter_upwards [u.host] with i p
  rw [(f i).comap_via_graph, p.src, p.tgt]
end
section
variable {S : Sheet} (A B C D : S.Ob)

private def sh : S.Arr :=
  ((Sheet.HasPlus.plus (A.fst B) (C.fst D))).pair ((Sheet.HasPlus.plus (A.snd B) (C.snd D)))

private theorem sh_on : (Sheet.Arr.On (sh A B C D) ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) (((Sheet.HasPlus.plus C D))))) ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A C))) (((Sheet.HasPlus.plus B D)))))) := by
  unfold sh; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_pair (HasPlus.plus (A.fst B) (C.fst D)) (HasPlus.plus (A.snd B) (C.snd D))) (Eq.trans (Arr.src_plusP (A.fst B) (C.fst D)) (Eq.trans (congrArg (fun x => HasPlus.plus x (C.fst D).src) (Ob.src_fstP A B)) (congrArg (fun x => HasPlus.plus (HasPlus.plus A B) x) (Ob.src_fstP C D)))), Eq.trans (Arr.tgt_pairP (HasPlus.plus (A.fst B) (C.fst D)) (HasPlus.plus (A.snd B) (C.snd D))) (Eq.trans (congrArg (fun x => HasPlus.plus x (HasPlus.plus (A.snd B) (C.snd D)).tgt) (Eq.trans (Arr.tgt_plusP (A.fst B) (C.fst D)) (Eq.trans (congrArg (fun x => HasPlus.plus x (C.fst D).tgt) (Ob.tgt_fst A B)) (congrArg (fun x => HasPlus.plus A x) (Ob.tgt_fst C D))))) (congrArg (fun x => HasPlus.plus (HasPlus.plus A C) x) (Eq.trans (Arr.tgt_plusP (A.snd B) (C.snd D)) (Eq.trans (congrArg (fun x => HasPlus.plus x (C.snd D).tgt) (Ob.tgt_snd A B)) (congrArg (fun x => HasPlus.plus B x) (Ob.tgt_snd C D))))))⟩
variable {A B C D}

private theorem sh_nat {A' B' C' D' : S.Ob} {a b c d : S.Arr}
    (ha : (Sheet.Arr.On a A A')) (hb : (Sheet.Arr.On b B B')) (hc : (Sheet.Arr.On c C C')) (hd : (Sheet.Arr.On d D D')) :
    (Sheet.Arr.comp (sh A' B' C' D') (((Sheet.HasPlus.plus (((Sheet.HasPlus.plus a b))) (((Sheet.HasPlus.plus c d))))))) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (((Sheet.HasPlus.plus a c))) (((Sheet.HasPlus.plus b d)))))) (sh A B C D)) := by
  unfold sh
  (focus (rewrite [Arr.pair_comp, Arr.plus_pair, Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.fst_plusP, Arr.fst_plusP, Arr.snd_plusP, Arr.snd_plusP,
    ha.src, hb.src, hc.src, hd.src]; rotate_left; exact (Arr.on_iff.mp hc).right; exact (Arr.on_iff.mp hd).right; exact (Arr.on_iff.mp ha).right; exact (Arr.on_iff.mp hb).right; exact (Arr.on_iff.mp hc).right; exact (Arr.on_iff.mp hd).right; exact (Arr.on_iff.mp ha).right; exact (Arr.on_iff.mp hb).right; exact Eq.trans (Ob.tgt_snd A B) (Eq.symm (Arr.on_iff.mp hb).left); exact Eq.trans (Ob.tgt_snd C D) (Eq.symm (Arr.on_iff.mp hd).left); exact Eq.trans (Ob.tgt_fst A B) (Eq.symm (Arr.on_iff.mp ha).left); exact Eq.trans (Ob.tgt_fst C D) (Eq.symm (Arr.on_iff.mp hc).left); exact Eq.trans (Eq.trans (Arr.tgt_plusP a b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp ha).right) (congrArg (fun x => HasPlus.plus A' x) (Arr.on_iff.mp hb).right))) (Eq.symm (Ob.src_sndP A' B')); exact Eq.trans (Eq.trans (Arr.tgt_plusP c d) (Eq.trans (congrArg (fun x => HasPlus.plus x d.tgt) (Arr.on_iff.mp hc).right) (congrArg (fun x => HasPlus.plus C' x) (Arr.on_iff.mp hd).right))) (Eq.symm (Ob.src_sndP C' D')); exact Eq.trans (Eq.trans (Arr.tgt_plusP a b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp ha).right) (congrArg (fun x => HasPlus.plus A' x) (Arr.on_iff.mp hb).right))) (Eq.symm (Ob.src_fstP A' B')); exact Eq.trans (Eq.trans (Arr.tgt_plusP c d) (Eq.trans (congrArg (fun x => HasPlus.plus x d.tgt) (Arr.on_iff.mp hc).right) (congrArg (fun x => HasPlus.plus C' x) (Arr.on_iff.mp hd).right))) (Eq.symm (Ob.src_fstP C' D')); exact Eq.trans (Eq.trans (Arr.tgt_plusP (A.fst B) (C.fst D)) (Eq.trans (congrArg (fun x => HasPlus.plus x (C.fst D).tgt) (Ob.tgt_fst A B)) (congrArg (fun x => HasPlus.plus A x) (Ob.tgt_fst C D)))) (Eq.symm (Eq.trans (Arr.src_plusP a c) (Eq.trans (congrArg (fun x => HasPlus.plus x c.src) (Arr.on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp hc).left)))); exact Eq.trans (Eq.trans (Arr.tgt_plusP (A.snd B) (C.snd D)) (Eq.trans (congrArg (fun x => HasPlus.plus x (C.snd D).tgt) (Ob.tgt_snd A B)) (congrArg (fun x => HasPlus.plus B x) (Ob.tgt_snd C D)))) (Eq.symm (Eq.trans (Arr.src_plusP b d) (Eq.trans (congrArg (fun x => HasPlus.plus x d.src) (Arr.on_iff.mp hb).left) (congrArg (fun x => HasPlus.plus B x) (Arr.on_iff.mp hd).left)))); exact Eq.trans (Eq.trans (Arr.src_plusP (A'.fst B') (C'.fst D')) (Eq.trans (congrArg (fun x => HasPlus.plus x (C'.fst D').src) (Ob.src_fstP A' B')) (congrArg (fun x => HasPlus.plus (HasPlus.plus A' B') x) (Ob.src_fstP C' D')))) (Eq.symm (Eq.trans (Arr.src_plusP (A'.snd B') (C'.snd D')) (Eq.trans (congrArg (fun x => HasPlus.plus x (C'.snd D').src) (Ob.src_sndP A' B')) (congrArg (fun x => HasPlus.plus (HasPlus.plus A' B') x) (Ob.src_sndP C' D'))))); try with_reducible rfl))

private theorem sh_graph {a b : S.Arr} (ha : (Sheet.Arr.On a A B)) (hb : (Sheet.Arr.On b C D)) :
    ((Sheet.HasPlus.plus a b)).graph =
      (sh A B C D).map (((Sheet.HasPlus.plus A B)).box ((Sheet.HasPlus.plus C D)) a.graph b.graph) := by
  unfold sh Arr.graph
  rw [← ha.src, ← ha.tgt, ← hb.src, ← hb.tgt]
  have e := Arr.im_plusP (a.src.id.pair a) (b.src.id.pair b)
  simp only [Arr.tgt_pairP, Ob.tgt_id] at e
  (focus (rewrite [← e, ← Arr.im_comp, Arr.pair_comp, Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.fst_comp_pairP, Arr.fst_comp_pairP, Arr.snd_comp_pair, Arr.snd_comp_pair]; rotate_left; exact Eq.trans (Eq.trans (Ob.tgt_id b.src) (Arr.on_iff.mp hb).left) (Eq.symm (Arr.on_iff.mp hb).left); exact Eq.refl b.tgt; exact Eq.trans (Eq.trans (Ob.src_id b.src) (Arr.on_iff.mp hb).left) (Eq.symm (Arr.on_iff.mp hb).left); exact Eq.trans (Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left) (Eq.symm (Arr.on_iff.mp ha).left); exact Eq.refl a.tgt; exact Eq.trans (Eq.trans (Ob.src_id a.src) (Arr.on_iff.mp ha).left) (Eq.symm (Arr.on_iff.mp ha).left); exact Eq.trans (Eq.trans (Ob.tgt_id b.src) (Arr.on_iff.mp hb).left) (Eq.symm (Arr.on_iff.mp hb).left); exact Eq.refl b.tgt; exact Eq.trans (Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left) (Eq.symm (Arr.on_iff.mp ha).left); exact Eq.refl a.tgt; exact Eq.trans (Eq.trans (Arr.tgt_pairP a.src.id a) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left)) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right))) (Eq.symm (Eq.trans (Ob.src_sndP a.src a.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Arr.on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right)))); exact Eq.trans (Eq.trans (Arr.tgt_pairP b.src.id b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Eq.trans (Ob.tgt_id b.src) (Arr.on_iff.mp hb).left)) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right))) (Eq.symm (Eq.trans (Ob.src_sndP b.src b.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp hb).left) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right)))); exact Eq.trans (Eq.trans (Arr.tgt_pairP a.src.id a) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left)) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right))) (Eq.symm (Eq.trans (Ob.src_fstP a.src a.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Arr.on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right)))); exact Eq.trans (Eq.trans (Arr.tgt_pairP b.src.id b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Eq.trans (Ob.tgt_id b.src) (Arr.on_iff.mp hb).left)) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right))) (Eq.symm (Eq.trans (Ob.src_fstP b.src b.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp hb).left) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right)))); exact Eq.trans (Eq.trans (Arr.src_plusP (a.src.fst a.tgt) (b.src.fst b.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (b.src.fst b.tgt).src) (Eq.trans (Ob.src_fstP a.src a.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Arr.on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right)))) (congrArg (fun x => HasPlus.plus (HasPlus.plus A B) x) (Eq.trans (Ob.src_fstP b.src b.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp hb).left) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right)))))) (Eq.symm (Eq.trans (Arr.src_plusP (a.src.snd a.tgt) (b.src.snd b.tgt)) (Eq.trans (congrArg (fun x => HasPlus.plus x (b.src.snd b.tgt).src) (Eq.trans (Ob.src_sndP a.src a.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x a.tgt) (Arr.on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp ha).right)))) (congrArg (fun x => HasPlus.plus (HasPlus.plus A B) x) (Eq.trans (Ob.src_sndP b.src b.tgt) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (Arr.on_iff.mp hb).left) (congrArg (fun x => HasPlus.plus C x) (Arr.on_iff.mp hb).right))))))); try with_reducible rfl))
  simp

private theorem comp_graph {a b : S.Arr} (ha : (Sheet.Arr.On a A B)) (hb : (Sheet.Arr.On b B C)) :
    ((Sheet.Arr.comp b a)).graph = ((Sheet.HasPlus.plus A.id b)).map a.graph := by
  (focus (rewrite [Arr.graph, Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.src_comp]; rotate_left; exact Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left; exact Eq.trans (Eq.trans (Ob.tgt_id a.src) (Arr.on_iff.mp ha).left) (Eq.symm (Ob.src_id A)); exact Eq.trans (Arr.on_iff.mp ha).right (Eq.symm (Arr.on_iff.mp hb).left); try with_reducible rfl))
end
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
variable [∀ i, (W i).Strict] [V.Strict]

private theorem arrSh (x y z w : L.TLink) :
    ((x.plus y).plus (z.plus w)).Arr ((x.plus z).plus (y.plus w))
      (fun i => sh (x.src i) (y.src i) (z.src i) (w.src i))
      (sh x.tgt y.tgt z.tgt w.tgt) := by
  have m :=
    ((BLink.Arr.fst x.num y.num).plus (BLink.Arr.fst z.num w.num)).pair
      ((BLink.Arr.snd x.num y.num).plus (BLink.Arr.snd z.num w.num))
  refine TLink.Arr.square m ?_ (sh_on ..)
    (sh_nat x.q_on y.q_on z.q_on w.q_on)
  filter_upwards [x.p_on, y.p_on, z.p_on, w.p_on] with i a b c d
  exact ⟨sh_on .., sh_nat a b c d⟩

theorem plus (u : x.Arr y f f') (v : x'.Arr y' g g') :
    (x.plus x').Arr (y.plus y') (fun i => (Sheet.HasPlus.plus (f i) (g i))) ((Sheet.HasPlus.plus f' g')) where
  host := (u.host.and v.host).mono fun _ p => p.1.plus p.2
  on := u.on.plus v.on
  graph := by
    rw [sh_graph u.on v.on]
    exact (map (arrSh x y x' y') (u.graph.box v.graph)).congr
      ((u.host.and v.host).mono fun _ p => (sh_graph p.1 p.2).symm)

theorem comp (v : y.Arr z g g') (u : x.Arr y f f') :
    x.Arr z (fun i => (Sheet.Arr.comp (g i) (f i))) ((Sheet.Arr.comp g' f')) where
  host := (v.host.and u.host).mono fun _ p => p.1.comp p.2
  on := v.on.comp u.on
  graph := by
    rw [comp_graph u.on v.on]
    exact (map (plus (TLink.Arr.id x) v) u.graph).congr
      ((u.host.and v.host).mono fun _ p => (comp_graph p.1 p.2).symm)
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.ArrowProofs
end
end

-- Cat.StrictZero.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X : C.Ob} {U : C.Cut} {f : C.Arr}

theorem Arr.Mono.src_full_eq_bot (m : f.Mono) :
    f.src.full = ⊥ ↔ f.im = ⊥ := by
  simpa only [Arr.map_bot, Arr.map_full] using (m.map_inj le_rfl bot_le).symm

theorem Arr.Epi.tgt_full_eq_bot (e : f.Epi) :
    f.tgt.full = ⊥ ↔ f.ker = f.src.full := by
  rw [eq_comm, ← e.comap_inj bot_le le_rfl, Arr.comap_bot, Arr.comap_full rfl]

theorem Ob.full_sub_eq_bot [C.Reg] (h : U ≤ X.full) :
    (X.sub U).full = ⊥ ↔ U = ⊥ := by
  simpa only [Ob.src_incl, Ob.im_incl h] using (X.mono_incl U).src_full_eq_bot

theorem Ob.full_quot_eq_bot [C.Coker] (h : U ≤ X.full) :
    (X.quot U).full = ⊥ ↔ U = X.full := by
  simpa only [Ob.src_proj, Ob.tgt_proj, Ob.ker_proj h] using (X.epi_proj U).tgt_full_eq_bot
variable [C.Ab] [C.StrictZero]
namespace Ob

theorem full_eq_bot : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

theorem full_ne_bot : X.full ≠ ⊥ ↔ X ≠ 0 := not_congr full_eq_bot

theorem sub_eq_zero (h : U ≤ X.full) :
    X.sub U = 0 ↔ U = ⊥ :=
  full_eq_bot.symm.trans (full_sub_eq_bot h)

theorem quot_eq_zero (h : U ≤ X.full) :
    X.quot U = 0 ↔ U = X.full :=
  full_eq_bot.symm.trans (full_quot_eq_bot h)
variable (X)

theorem sub_bot : X.sub ⊥ = 0 := (sub_eq_zero bot_le).mpr rfl

theorem quot_full : X.quot X.full = 0 := (quot_eq_zero le_rfl).mpr rfl

theorem incl_bot : X.incl ⊥ = (0 : C.Ob).zero X := by
  rw [← sub_bot X, Arr.eq_zero_iff_im (X.incl_on ⊥)]
  exact im_incl bot_le

theorem proj_full : X.proj X.full = X.zero 0 := by
  rw [← quot_full X, Arr.eq_zero_iff_ker (X.proj_on X.full)]
  exact ker_proj le_rfl

theorem incl_full : X.incl X.full = X.id :=
  StrictZero.incl_full X

theorem proj_bot : X.proj ⊥ = X.id :=
  StrictZero.proj_bot X

theorem sub_full : X.sub X.full = X := by
  simpa using congrArg Arr.src X.incl_full

theorem quot_bot : X.quot ⊥ = X := by
  simpa using congrArg Arr.tgt X.proj_bot
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- C03.Coh.Band.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Below
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B C D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

structure FullCut (A : W.C.Ob) (U : W.C.Cut) : Prop where
  bundle : W.Bundle A
  le : U ≤ A.full
  eta : W.η.cut U = (W.η.ob A).full
variable {W}

theorem Bundle.fullCut (a : W.Bundle A) : W.FullCut A A.full :=
  ⟨a, le_rfl, W.η.cut_fullT _⟩
namespace FullCut

theorem of_le (h : W.FullCut A U) (l : U ≤ V) (v : V ≤ A.full) :
    W.FullCut A V :=
  ⟨h.bundle, v, le_antisymm (W.η.cut_le_fullT v) (h.eta.ge.trans (W.η.cut_mono l))⟩

theorem inf (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊓ V) := by
  refine ⟨h.bundle, inf_le_left.trans h.le, ?_⟩
  rw [W.η.cut_infT h.le k.le, h.eta, k.eta, inf_idem]

theorem sup (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊔ V) := h.of_le le_sup_left (sup_le h.le k.le)

theorem comap (h : W.FullCut B V) (a : W.Bundle A) (hf : (Sheet.Arr.On f A B)) :
    W.FullCut A (f.comap V) := by
  have v := h.le
  refine ⟨a, by exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp hf).left) (le_refl A.full)), ?_⟩
  (focus (rewrite [W.η.cut_comapT, h.eta, Arr.comap_full, W.η.src_arr, hf.src]; rotate_left; exact Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hf).right); exact le_trans v (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem map (h : W.FullCut A U) (b : W.Bundle B) (hf : (Sheet.Arr.On f A B))
    (e : (W.η.arr f).Epi) : W.FullCut B (f.map U) := by
  have u := h.le
  refine ⟨b, by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)), ?_⟩
  (focus (rewrite [W.η.cut_mapT, h.eta, Arr.map_full, e.im, W.η.tgt_arr, hf.tgt]; rotate_left; exact Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hf).left); exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))

theorem tor (h : W.FullCut A U) : W.Tor (A.quot U) := by
  rw [Tor, W.r_quot h.le, h.eta, Ob.len_full, W.rk_eta, sub_self]
variable [W.Strict] (h : W.FullCut A U)
include h

theorem eta_sub : W.η.ob (A.sub U) = W.η.ob A := by
  rw [W.η.ob_subT h.le, h.eta, Ob.sub_full]

theorem eta_incl : W.η.arr (A.incl U) = (W.η.ob A).id := by
  rw [W.η.arr_inclT h.le, h.eta, Ob.incl_full]

theorem below : W.Below (A.sub U) A :=
  W.below (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem incl : W.incl (A.sub U) A = A.incl U :=
  W.incl_eq (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem im_incl : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]
end FullCut

theorem Bundle.fullCut_im (b : W.Bundle B) (t : f.tgt = B) (e : (W.η.arr f).Epi) :
    W.FullCut B f.im :=
  ⟨b, by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) t) (le_refl B.full)), by rw [W.η.cut_imT, e.im, W.η.tgt_arr, t]⟩
namespace Below

theorem im_le (A B : W.C.Ob) : (W.incl A B).im ≤ B.full := by exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full))

theorem fullCut (h : W.Below A B) : W.FullCut B (W.incl A B).im :=
  h.right.fullCut_im (by exact tgt_incl_bundle W A B) (by rw [h.eta_incl]; exact Ob.epi_id _)

theorem charge_im (h : W.Below A B) : W.charge (W.incl A B).im = W.d A :=
  W.d_im (by exact src_incl_bundle W A B) h.mono_incl

theorem im_trans (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).map (W.incl A B).im = (W.incl A C).im := by
  rw [← Arr.im_comp, k.incl_incl h]

theorem comap_im (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).comap (W.incl A C).im = (W.incl A B).im := by
  (focus (rewrite [← h.im_trans k, k.mono_incl.comap_map]; rotate_left; exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.incl B C).src.full) (tgt_incl_bundle W A B)) (congrArg (fun x => B.full ≤ x.full) (src_incl_bundle W B C))) (le_refl B.full)); try with_reducible rfl))

theorem im_mono (h : W.Below A B) (k : W.Below B C) :
    (W.incl A C).im ≤ (W.incl B C).im := by
  rw [← h.im_trans k]
  exact Arr.map_le_im ..

theorem integral_iff (k : W.Below B C) {p : W.G.Arr} (i : W.Integral A C p) :
    W.Integral A B p ↔ (W.lift A C p).im ≤ (W.incl B C).im := by
  constructor
  · intro h
    rw [← h.incl_lift k]
    exact Arr.im_comp_le_im ..
  · intro le
    obtain ⟨f,on,sq⟩ := (Arr.exists_comp_eq_iff k.mono_incl (by exact Eq.trans (tgt_lift W A C p) (Eq.symm (tgt_incl_bundle W B C)))).mpr le
    apply W.integral i.left k.left (i := f) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.on_iff.mp on).left (src_lift W A C p), Eq.trans (Arr.on_iff.mp on).right (src_incl_bundle W B C)⟩)
    (focus (rewrite [← i.eta_lift, ← sq, W.η.arr_compT, k.eta_incl, Arr.id_comp]; rotate_left; exact Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (Eq.trans (Arr.on_iff.mp on).right (src_incl_bundle W B C))); exact Eq.trans (Eq.trans (Arr.on_iff.mp on).right (src_incl_bundle W B C)) (Eq.symm (src_incl_bundle W B C)); try with_reducible rfl))

theorem below_iff (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im :=
  Iff.trans ⟨Below.toIntegral, Below.mk⟩ (k.integral_iff h.toIntegral)

theorem integral_between (h : W.Below A B) (k : W.Below C D)
    {p : W.G.Arr} (i : W.Integral B D p) :
    W.Integral A C p ↔ (W.lift B D p).map (W.incl A B).im ≤ (W.incl C D).im := by
  rw [k.integral_iff (i.shrink h), ← Arr.im_comp, i.lift_incl h]
variable [W.Strict]

theorem im_inj (h : W.Below A C) (k : W.Below B C) :
    (W.incl A C).im = (W.incl B C).im ↔ A = B :=
  ⟨fun e => ((h.below_iff k).mpr e.le).antisymm ((k.below_iff h).mpr e.ge),
    congrArg (fun P => (W.incl P C).im)⟩

theorem sub_im (h : W.Below A B) : B.sub (W.incl A B).im = A :=
  (h.fullCut.below.im_inj h).mp h.fullCut.im_incl

theorem incl_im (h : W.Below A B) : B.incl (W.incl A B).im = W.incl A B := by
  rw [← h.fullCut.incl, h.sub_im]
end Below
namespace FullCut
variable [W.Strict]

theorem below_iff (h : W.FullCut C U) (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by
  rw [h.below.below_iff k.below, h.im_incl, k.im_incl]

theorem sub_inj (h : W.FullCut C U) (k : W.FullCut C V) :
    C.sub U = C.sub V ↔ U = V := by
  rw [← h.below.im_inj k.below, h.im_incl, k.im_incl]

theorem integral_iff (h : W.FullCut A U) (k : W.FullCut B V)
    {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  rw [h.below.integral_between k.below i, h.im_incl, k.im_incl]

theorem sub_sub (h : W.FullCut A U) (k : W.FullCut (A.sub U) V) :
    (A.sub U).sub V = A.sub ((A.incl U).map V) := by
  rw [← h.incl]
  conv_rhs =>
    arg 2
    arg 2
    rw [← k.im_incl]
  rw [k.below.im_trans h.below, (k.below.trans h.below).sub_im]
end FullCut
variable (W)

@[simp] theorem src_bandProj (A B) : (W.bandProj A B).src = B :=
  B.src_proj _

@[simp] theorem tgt_bandProj (A B) : (W.bandProj A B).tgt = W.band A B :=
  B.tgt_proj _

theorem bandProj_on (A B) : (Sheet.Arr.On (W.bandProj A B) B (W.band A B)) := by exact Arr.on_iff.mpr ⟨src_bandProj W A B, tgt_bandProj W A B⟩

theorem epi_bandProj (A B) : (W.bandProj A B).Epi := B.epi_proj _

theorem ker_bandProj (A B) : (W.bandProj A B).ker = (W.incl A B).im :=
  Ob.ker_proj (by exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)))

theorem bandCut_le (A B C) : W.bandCut A B C ≤ (W.band A B).full :=
  by unfold bandCut; exact le_trans (Arr.map_le_full (W.bandProj A B) (W.incl C B).im) (Eq.mpr (congrArg (fun x => x.full ≤ (W.band A B).full) (tgt_bandProj W A B)) (le_refl (W.band A B).full))

@[simp] theorem bandCut_left (A B) : W.bandCut A B A = ⊥ :=
  B.map_proj_selfP _
namespace Below
variable {W}

theorem shortExact_band (h : W.Below A B) :
    ShortExact (W.incl A B) (W.bandProj A B) :=
  ⟨⟨by exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_bandProj W A B)), (W.ker_bandProj A B).symm⟩, h.mono_incl, W.epi_bandProj A B⟩

theorem tor_band (h : W.Below A B) : W.Tor (W.band A B) := h.fullCut.tor

theorem d_band (h : W.Below A B) : W.d (W.band A B) = W.d B - W.d A := by
  (focus (rewrite [band, W.d_quot, h.charge_im]; rotate_left; exact le_trans (Arr.im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)); try with_reducible rfl))

theorem bandCut_right (h : W.Below A B) :
    W.bandCut A B B = (W.band A B).full := by
  (focus (rewrite [bandCut, W.incl_self h.right, Ob.im_id, Arr.map_full, (W.epi_bandProj A B).im,
    W.tgt_bandProj]; rotate_left; exact src_bandProj W A B; try with_reducible rfl))

theorem bandCut_mono (h : W.Below C D) (k : W.Below D B) (A) :
    W.bandCut A B C ≤ W.bandCut A B D := Arr.map_mono _ (h.im_mono k)

theorem comap_bandCut (h : W.Below A C) (k : W.Below C B) :
    (W.bandProj A B).comap (W.bandCut A B C) = (W.incl C B).im :=
  Arr.comap_map_of_le ((W.ker_bandProj A B).le.trans (h.im_mono k)) (by exact le_trans (Arr.im_le_full (W.incl C B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.bandProj A B).src.full) (tgt_incl_bundle W C B)) (congrArg (fun x => B.full ≤ x.full) (src_bandProj W A B))) (le_refl B.full)))

theorem bandCut_le_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.bandCut A B C ≤ W.bandCut A B D ↔ W.Below C D := by
  (focus (rewrite [h.below_iff k, ← l.comap_bandCut k, ← Arr.map_le_iff_le_comap]; rotate_left; exact le_trans (Arr.im_le_full (W.incl C B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.bandProj A B).src.full) (tgt_incl_bundle W C B)) (congrArg (fun x => B.full ≤ x.full) (src_bandProj W A B))) (le_refl B.full)); try with_reducible rfl))
  rfl

theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by
  (focus (rewrite [bandCut, W.charge.map_eq_gap, W.ker_bandProj, Charge.gap,
    inf_eq_right.mpr (h.im_mono k), k.charge_im, (h.trans k).charge_im]; rotate_left; exact le_trans (Arr.im_le_full (W.incl C B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.bandProj A B).src.full) (tgt_incl_bundle W C B)) (congrArg (fun x => B.full ≤ x.full) (src_bandProj W A B))) (le_refl B.full)); try with_reducible rfl))

theorem fullCut_band (h : W.Below A B) (U) :
    W.FullCut B ((W.bandProj A B).comap U) := by
  apply h.fullCut.of_le _ (by exact le_trans (Arr.comap_le_full (W.bandProj A B) U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (src_bandProj W A B)) (le_refl B.full)))
  rw [← W.ker_bandProj]; exact Arr.ker_le_comap ..
variable [W.Strict]

theorem bandForm_right (h : W.Below A B) (U) : W.Below (W.bandForm A B U) B :=
  (h.fullCut_band U).below

theorem im_bandForm (h : W.Below A B) (U) :
    (W.incl (W.bandForm A B U) B).im = (W.bandProj A B).comap U :=
  (h.fullCut_band U).im_incl

theorem bandForm_left (h : W.Below A B) (U) : W.Below A (W.bandForm A B U) := by
  rw [h.below_iff (h.bandForm_right U), h.im_bandForm, ← W.ker_bandProj]
  exact Arr.ker_le_comap ..

theorem bandCut_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.bandCut A B (W.bandForm A B U) = U := by
  (focus (rewrite [bandCut, h.im_bandForm, (W.epi_bandProj A B).map_comap]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => (W.band A B).full ≤ x.full) (tgt_bandProj W A B)) (le_refl (W.band A B).full)); try with_reducible rfl))

theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by
  rw [bandForm, h.comap_bandCut k, k.sub_im]

theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← (h.bandForm_left U).charge_bandCut (h.bandForm_right U),
    h.bandCut_bandForm u]

theorem bandForm_bot (h : W.Below A B) : W.bandForm A B ⊥ = A := by
  rw [← W.bandCut_left A B, h.left.below.bandForm_bandCut h]

theorem bandForm_full (h : W.Below A B) : W.bandForm A B (W.band A B).full = B := by
  rw [← h.bandCut_right, h.bandForm_bandCut h.right.below]

theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) :=
  ((h.fullCut_band U).below_iff (h.fullCut_band V)).mpr (Arr.comap_mono _ l)
end Below
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.Saturation.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Saturated
open Conjectures.Bsd.SeedC03.Coh.Bundle
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

theorem Saturated.le_iff {W : Coh} {A U V} (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => W.η.cut_mono k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply h.bundle.le_ker (by exact Ob.tgt_proj A U) (by exact le_trans v (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Ob.src_proj A U)) (le_refl A.full)))
  rwa [← W.η.cut_kerT, Ob.ker_proj h.le]

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u,(W.bundle_iff _).mpr ?_⟩
  intro V v e
  rw [← (A.epi_proj U).map_comap (show V ≤ (A.proj U).tgt.full by exact le_trans v (Eq.mpr (congrArg (fun x => (A.quot U).full ≤ x.full) (Ob.tgt_proj A U)) (le_refl (A.quot U).full)))]
  (focus (rewrite [Arr.map_eq_bot_iff, Ob.ker_proj u]; rotate_left; exact Arr.comap_le_full (A.proj U) V; try with_reducible rfl))
  apply h (by exact le_trans (Arr.comap_le_full (A.proj U) V) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Ob.src_proj A U)) (le_refl A.full)))
  (focus (rewrite [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => (A.quot U).full ≤ x.full) (Ob.tgt_proj A U)) (le_refl (A.quot U).full)); try with_reducible rfl))

theorem saturated_of_max (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, U ≤ V → V ≤ A.full → W.η.cut V = W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  apply W.saturated_of_le u
  intro V v e
  apply le_trans le_sup_right
  apply h le_sup_left (sup_le u v)
  rw [W.η.cut_sup, sup_eq_left.mpr e]

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  constructor
  · exact fun h => h.bundle.of_mono (A.proj_on ⊥) A.iso_proj_bot.mono
  · exact fun h => ⟨bot_le, h.of_iso (A.proj_on ⊥) A.iso_proj_bot⟩

theorem Bundle.saturated_bot {W : Coh} {A} (h : W.Bundle A) : W.Saturated A ⊥ :=
  W.saturated_bot.mpr h

theorem saturated_full (A) : W.Saturated A A.full :=
  W.saturated_of_le le_rfl (fun _ h _ => h)
namespace Saturated
variable {W}

theorem eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((k.le_iff h.le).mpr e.le) ((h.le_iff k.le).mpr e.ge)

theorem eta_inj (h : W.Saturated A U) (k : W.Saturated A V) :
    W.η.cut U = W.η.cut V ↔ U = V :=
  ⟨h.eq_of_eta k, congrArg _⟩

theorem map_le_iff (h : W.Saturated B V) (hf : (Sheet.Arr.On f A B)) (u : U ≤ A.full) :
    f.map U ≤ V ↔ (W.η.arr f).map (W.η.cut U) ≤ W.η.cut V := by
  (focus (rewrite [h.le_iff, W.η.cut_mapT]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem comap (h : W.Saturated B V) (hf : (Sheet.Arr.On f A B)) : W.Saturated A (f.comap V) := by
  have v := h.le
  apply W.saturated_of_le (by exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp hf).left) (le_refl A.full)))
  intro U u e
  (focus (rewrite [← Arr.map_le_iff_le_comap, h.map_le_iff hf u, Arr.map_le_iff_le_comap]; rotate_left; exact Map.cut_le_src W.η (Map.dom_all W.η f.src) (le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full))); exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))
  rwa [← W.η.cut_comapT (by exact le_trans v (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)))]

theorem inf (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply W.saturated_of_le (inf_le_left.trans h.le)
  intro Z z e
  rwa [W.η.cut_infT h.le k.le, le_inf_iff, ← h.le_iff z, ← k.le_iff z, ← le_inf_iff] at e

theorem map (h : W.Saturated A U) (hf : (Sheet.Arr.On f A B))
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u := h.le
  apply W.saturated_of_le (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)))
  intro V v e
  have le := (k.le_iff v).mpr (e.trans (W.η.cut_mono (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  (focus (rewrite [h.le_iff, W.η.cut_comapT]; rotate_left; exact le_trans le (Arr.im_le_full f); exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))
  apply ((W.η.arr f).comap_mono e).trans
  (focus (rewrite [← W.η.cut_comapT, Arr.comap_map_of_le l]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact Arr.map_le_full f U; try with_reducible rfl))

theorem map_of_epi (h : W.Saturated A U) (hf : (Sheet.Arr.On f A B))
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  exact h.map hf (by rw [e.im,hf.tgt]; exact W.saturated_full B) l

theorem map_of_mono (h : W.Saturated A U) (hf : (Sheet.Arr.On f A B))
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  h.map hf k (by rw [m.ker]; exact bot_le)

theorem map_of_iso (h : W.Saturated A U) (hf : (Sheet.Arr.On f A B))
    (i : f.Iso) : W.Saturated B (f.map U) :=
  h.map_of_epi hf i.epi (by rw [i.mono.ker]; exact bot_le)
end Saturated

theorem Bundle.saturated_ker {W : Coh} {A B} {f : W.C.Arr} (h : W.Bundle B)
    (hf : (Sheet.Arr.On f A B)) : W.Saturated A f.ker :=
  h.saturated_bot.comap hf

theorem saturated_ker (hf : (Sheet.Arr.On f A B)) (e : f.Epi) :
    W.Saturated A f.ker ↔ W.Bundle B := by
  refine ⟨fun h => ?_, fun k => k.saturated_ker hf⟩
  have := h.map_of_epi hf e le_rfl
  rwa [Arr.map_ker, W.saturated_bot] at this

theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T,t,e,b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t,b⟩
  refine ⟨_, h.comap (A.proj_on U), ?_⟩
  (focus (rewrite [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]; rotate_left; exact le_trans t (Eq.mpr (congrArg (fun x => (A.quot U).full ≤ x.full) (Ob.tgt_proj A U)) (le_refl (A.quot U).full)); try with_reducible rfl))

theorem sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (W.exists_saturated u)

theorem Saturated.sat_eq {W : Coh} {A U X} (h : W.Saturated A U)
    (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k,l⟩ := W.sat_of_cut h.le
  exact k.eq_of_eta h l

theorem le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h,e⟩ := W.sat_of_cut u
  exact (h.le_iff u).mpr e.ge

theorem sat_full (A) : W.sat A (W.η.ob A).full = A.full :=
  (W.saturated_full A).sat_eq (W.η.cut_fullT A)

theorem saturated_sat_bot (A) : W.Saturated A (W.sat A ⊥) := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).1

@[simp] theorem eta_sat_bot (A) : W.η.cut (W.sat A ⊥) = ⊥ := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).2

theorem le_sat_bot_iff (u : U ≤ A.full) : U ≤ W.sat A ⊥ ↔ W.η.cut U = ⊥ := by
  rw [(W.saturated_sat_bot _).le_iff u, eta_sat_bot, le_bot_iff]

theorem tor_pre_bot (A) : W.Tor (W.pre A ⊥) :=
  (W.tor_sub (W.saturated_sat_bot A).le).mpr (W.eta_sat_bot A)

theorem tor_iff_sat_bot : W.Tor A ↔ W.sat A ⊥ = A.full := by
  rw [← (W.saturated_sat_bot A).le.ge_iff_eq, le_sat_bot_iff _ le_rfl, W.η.cut_fullT, tor_iff]

theorem Bundle.sat_bot {W : Coh} {A} (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  h.saturated_bot.sat_eq W.η.cut_bot

theorem bundle_iff_sat_bot : W.Bundle A ↔ W.sat A ⊥ = ⊥ :=
  ⟨Bundle.sat_bot, fun e => W.saturated_bot.mp (e ▸ W.saturated_sat_bot A)⟩
namespace Bundle
variable {W}

theorem reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, W.η.cut_le_fullT u⟩, U, u, rfl⟩

theorem reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ h.reg u

theorem reg_bot (h : W.Bundle A) : W.Reg A ⊥ := h.reg_of_eq bot_le W.η.cut_bot

theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  h.reg_of_eq le_rfl (W.η.cut_fullT A)

theorem reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  h.reg_of_eq (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) t) (le_refl B.full))) (W.η.cut_imT f)

theorem reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  h.reg_of_eq (by exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) s) (le_refl A.full))) (W.η.cut_kerT f)
end Bundle
namespace Reg
variable {W}

theorem saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).1

theorem eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).2

theorem sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := h.saturated.le

theorem le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [h.saturated.le_iff u, h.eta_sat]

theorem le_sat (h : W.Reg A X) (u : U ≤ A.full) (l : W.η.cut U ≤ X) :
    U ≤ W.sat A X := (h.le_sat_iff u).mpr l

theorem sat_le_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X ≤ W.sat A Y ↔ X ≤ Y := by
  rw [k.le_sat_iff h.sat_le, h.eta_sat]

theorem sat_mono (h : W.Reg A X) (k : W.Reg A Y) (le : X ≤ Y) :
    W.sat A X ≤ W.sat A Y := (h.sat_le_sat k).mpr le

theorem sat_inj (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X = W.sat A Y ↔ X = Y := by
  rw [le_antisymm_iff, h.sat_le_sat k, k.sat_le_sat h, ← le_antisymm_iff]

theorem eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [W.η.cut_infT h.sat_le k.sat_le, h.eta_sat, k.eta_sat]

theorem inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  h.bundle.reg_of_eq (by exact le_trans inf_le_left (sat_le h)) (h.eta_inf_sat k)

theorem sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  (h.saturated.inf k.saturated).sat_eq (h.eta_inf_sat k)

theorem eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [W.η.cut_sup, h.eta_sat, k.eta_sat]

theorem sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  h.bundle.reg_of_eq (by exact sup_le (sat_le h) (sat_le k)) (h.eta_sup_sat k)

theorem eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  (focus (rewrite [W.η.cut_mapT, h.eta_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) s) (le_refl A.full)); try with_reducible rfl))

theorem map (h : W.Reg A X) (b : W.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    W.Reg B ((W.η.arr f).map X) :=
  b.reg_of_eq (by exact le_trans (Arr.map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full))) (h.eta_map_sat hf.src)

theorem eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  (focus (rewrite [W.η.cut_comapT, k.eta_sat]; rotate_left; exact le_trans (sat_le k) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) t) (le_refl B.full)); try with_reducible rfl))

theorem comap (k : W.Reg B Y) (a : W.Bundle A) (hf : (Sheet.Arr.On f A B)) :
    W.Reg A ((W.η.arr f).comap Y) :=
  a.reg_of_eq (by exact le_trans (Arr.comap_le_full f (W.sat B Y)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (Arr.on_iff.mp hf).left) (le_refl A.full))) (k.eta_comap_sat hf.tgt)

theorem sat_comap (k : W.Reg B Y) (hf : (Sheet.Arr.On f A B)) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  (k.saturated.comap hf).sat_eq (k.eta_comap_sat hf.tgt)

theorem map_sat_le_iff (h : W.Reg A X) (k : W.Reg B Y) (hf : (Sheet.Arr.On f A B)) :
    f.map (W.sat A X) ≤ W.sat B Y ↔ (W.η.arr f).map X ≤ Y := by
  (focus (rewrite [k.le_sat_iff, h.eta_map_sat]; rotate_left; exact (Arr.on_iff.mp hf).left; exact le_trans (Arr.map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem map_sat_le (h : W.Reg A X) (k : W.Reg B Y) (hf : (Sheet.Arr.On f A B))
    (l : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y := (h.map_sat_le_iff k hf).mpr l

theorem sat_map_of_mono (h : W.Reg A X) (hf : (Sheet.Arr.On f A B))
    (m : f.Mono) (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem sat_map_of_iso (h : W.Reg A X) (hf : (Sheet.Arr.On f A B)) (i : f.Iso) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_iso hf i).sat_eq (h.eta_map_sat hf.src)

theorem ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  (focus (rewrite [h.le_sat_iff, W.η.cut_kerT]; rotate_left; exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) s) (le_refl A.full)); try with_reducible rfl))

theorem sat_map_of_epi (h : W.Reg A X) (hf : (Sheet.Arr.On f A B))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_epi hf e ((h.ker_le_sat_iff hf.src).mpr l)).sat_eq
    (h.eta_map_sat hf.src)
end Reg

theorem Bundle.sat_ker {W : Coh} {A B} {f : W.C.Arr} (b : W.Bundle B)
    (hf : (Sheet.Arr.On f A B)) : W.sat A (W.η.arr f).ker = f.ker :=
  (b.saturated_ker hf).sat_eq (W.η.cut_kerT f)

theorem charge_sat (A X) : W.charge (W.sat A X) = W.deg A X := rfl

@[simp] theorem deg_full (A) : W.deg A (W.η.ob A).full = W.d A := by
  rw [deg, sat_full, charge_full]

theorem Bundle.deg_bot {W : Coh} {A} (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [deg, a.sat_bot, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact W.charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm

theorem sat_eq_of_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (W.eq_of_charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm l).symm

theorem Saturated.deg_eq {W : Coh} {A U X} (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [deg, h.sat_eq e]
namespace Reg
variable {W}

theorem le_deg_map (h : W.Reg A X) (hf : (Sheet.Arr.On f A B)) (m : f.Mono) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by
  have := W.charge_le_deg (show _ ≤ B.full by exact le_trans (Arr.map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full))) (h.eta_map_sat hf.src)
  rwa [W.charge.map_mono_arr m (by exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full))), charge_sat] at this

theorem deg_map_of_mono (h : W.Reg A X) (hf : (Sheet.Arr.On f A B)) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  (focus (rewrite [deg, h.sat_map_of_mono hf m k, W.charge.map_mono_arr m, charge_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))

theorem deg_map_of_iso (h : W.Reg A X) (hf : (Sheet.Arr.On f A B)) (i : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X :=
  h.deg_map_of_mono hf i.mono (by rw [i.epi.im, hf.tgt]; exact W.saturated_full B)

theorem deg_map_of_epi (h : W.Reg A X) (hf : (Sheet.Arr.On f A B))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.deg B ((W.η.arr f).map X) = W.deg A X - W.charge f.ker := by
  (focus (rewrite [deg, h.sat_map_of_epi hf e l, W.charge.map_eq_gap, Charge.gap,
    inf_eq_right.mpr ((h.ker_le_sat_iff hf.src).mpr l), charge_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))

theorem deg_comap_of_mono (h : W.Reg B Y) (hf : (Sheet.Arr.On f A B)) (m : f.Mono)
    (k : W.Saturated B f.im) (l : Y ≤ (W.η.arr f).im) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y := by
  have le : W.sat B Y ≤ f.im := by
    rwa [k.le_iff h.sat_le, h.eta_sat, W.η.cut_imT]
  rw [deg, h.sat_comap hf, W.charge.comap_mono_arr m, inf_eq_right.mpr le, charge_sat]

theorem deg_comap_of_epi (h : W.Reg B Y) (hf : (Sheet.Arr.On f A B)) (e : f.Epi) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y + W.charge f.ker := by
  rw [deg, h.sat_comap hf, W.charge.comap, e.im, hf.tgt,
    inf_eq_right.mpr h.sat_le, charge_sat]
end Reg

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold deg
  rw [← W.charge.val, h.sat_inf k]
  exact add_le_add le_rfl (W.charge_le_deg (by exact sup_le (Reg.sat_le h) (Reg.sat_le k)) (h.eta_sup_sat k))

theorem map_balance (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f (show W.sat A X ≤ _ by exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full))) (W.sat B Y)
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold deg
  rw [h.sat_inf (k.comap h.bundle hf), k.sat_comap hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [W.η.cut_sup, k.eta_sat, h.eta_map_sat hf.src]

theorem map_supermod (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [W.map_balance hf h k]
  exact add_le_add le_rfl (W.charge_le_deg (by exact sup_le (Reg.sat_le k) (le_trans (Arr.map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full)))) (W.eta_sup_map_sat hf h k))

theorem deg_ker_im (hf : (Sheet.Arr.On f A B)) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, deg, b.sat_ker hf, add_comm]
  exact add_le_add le_rfl (W.charge_le_deg (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hf).right) (le_refl B.full))) (W.η.cut_imT f))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.CohLaw.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

abbrev hi (W : Coh) (A : W.C.Ob) := (W.D A).hi

abbrev lo (W : Coh) (A : W.C.Ob) := (W.D A).lo
namespace Bundle
variable {W : Coh} {A : W.C.Ob}

theorem law (h : W.Bundle A) : (W.D A).Law where
  sup := Reg.sup
  inf := Reg.inf
  bot := h.reg_bot
  deg_bot := h.deg_bot
  supermod := W.supermod
variable [W.Metric]

theorem good (h : W.Bundle A) : (W.D A).Good where
  toLaw := h.law
  closed := Metric.closed h
  bdd := Metric.bdd h
  host := ⟨_, fun _ hx => (show W.Reg A _ from hx).le⟩

theorem fullOn (h : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood := h.good
  top := h.reg_full
  le hx := (show W.Reg A _ from hx).le
end Bundle
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end
