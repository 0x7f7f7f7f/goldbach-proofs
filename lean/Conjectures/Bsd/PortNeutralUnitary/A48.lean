import Conjectures.Bsd.PortNeutralUnitary.A47

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Hub.Compare.Generic.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C D E : Sheet} [D.Length] [E.Length]

def ExactLengths (F : D.Map E) [F.PP] (X : D.Ob) : Prop :=
  ∀ ⦃U⦄, U ≤ X.full → len (F.cut U) = len U
variable [C.Length] {F : D.Map E} [F.Total] [F.PP]

lemma ExactLengths.of_mono {f : D.Arr} (h : ExactLengths F f.tgt)
    (m : f.Mono) : ExactLengths F f.src := by
  intro U hu
  have h' := h (f.map_le_full U)
  have le : F.cut U ≤ (F.arr f).src.full := by
    rw [src_arr]
    exact F.cut_le_full (by exact dom_all F f.src) hu
  rwa [F.cut_mapT hu, (F.mono_arrT m).len_map le, m.len_map hu] at h'

lemma ExactLengths.rk {X} (h : ExactLengths F X) :
    (F.ob X).rk = X.rk := by
  have k := h le_rfl
  rw [F.cut_full (by exact dom_all F X)] at k
  exact k

lemma ExactLengths.rk_epi {f : D.Arr} (h : ExactLengths F f.src)
    (e : f.Epi) : (F.ob f.tgt).rk = f.tgt.rk := by
  have s := (F.arr f).len_add_ker
  rw [← F.cut_kerT, h f.ker_le_full, (F.epi_arrT e).len_eq,
    tgt_arr, src_arr, h.rk, ← f.len_add_ker, e.len_eq] at s
  exact add_right_cancel s
variable (j : C.Map D) (k : C.Map E) [j.Total] [j.PP] [j.Embeds] [j.Spans]
  [k.Total] [k.PP] [j.LengthPreserving] [k.LengthPreserving]

omit [j.Total] in
lemma rk_of_factor (η : (F.comp j).Trans k) (hi : η.IsIso) (hr : η.Respects)
    (Z : D.Ob) :
    (F.ob Z).rk = Z.rk := by
  obtain ⟨X,d,P,i,p,hi',m,hp,e⟩ := j.presents Z
  have h : ExactLengths F (j.ob X) := by
    intro V hv
    obtain ⟨U,hu,rfl⟩ := CutSurj.cut_surj _ d V hv
    rw [j.len_cut d hu, ← k.len_cut (by exact dom_all k X) hu, ← hr.map_cut (by exact (comp_dom F j X).mpr ⟨d, dom_all F (j.ob X)⟩) hu]
    symm
    apply (hi X (by exact (comp_dom F j X).mpr ⟨d, dom_all F (j.ob X)⟩)).mono.len_map
    rw [Trans.src_app]
    exact (F.comp j).cut_le_full (by exact (comp_dom F j X).mpr ⟨d, dom_all F (j.ob X)⟩) hu
  rw [← hi'.tgt] at h
  have hp' := h.of_mono m
  rw [hi'.src, ← hp.src] at hp'
  rw [← hp.tgt]
  exact hp'.rk_epi e
variable [C.Tensor] [C.Rectangle] [C.PureRects]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.Tag] [D.StrictZero] [D.FreeShape]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.Biexact] [E.Tag] [E.StrictZero]
      [j.Sym] [j.Rect] [k.Sym] [k.Rect]

lemma extend_strict [AbelUpToTheory] :
    ∃ (G : D.Map E) (_ : G.Total) (_ : G.PP) (_ : G.Sym) (_ : G.Strict)
      (η : (G.comp j).Trans k),
      η.IsIso ∧ η.Monoidal ∧ η.Respects ∧ (∀ X, (G.ob X).rk = X.rk) := by
  obtain ⟨g,gt,gp,gs,η,yi,ym,yr⟩ := AbelUpToTheory.extend j k
  obtain ⟨G,t,p,s,d,ε,ei,em⟩ := g.strictify_simple
  let θ := ε.inv ei (by intros; (expose_names; exact dom_all g X))
  have θi : θ.IsIso := Trans.isIso_inv _ _
  let ζ := η.comp (θ.pre j)
  have zi : ζ.IsIso := yi.comp (θi.pre _)
  have zr : ζ.Respects := yr.comp (θi.respects.pre _)
  exact ⟨G,t,p,s,d,ζ,zi,ym.comp ((em.inv _ _).pre _),zr,rk_of_factor j k ζ zi zr⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.View
open Sheet Coh PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {P : Carpet (studio I)}
  {W : Coh} [W.Strict] {A : W.Anchors I} (v : P.View A)

def display : P.toSeed.Display W.G where
  obj := A.host
  arr := A.arr
  cut := v.cut
  arr_on := A.on_arr
  arr_id _ := by simp [A.arr_eq, A.host_eq]
  arr_comp _ _ := by simp [A.arr_eq]
  arr_add _ _ := by simp [A.arr_eq]
  cut_top := v.top
  cut_bot := v.bot
  cut_inf := v.inf
  cut_map := v.map
  cut_comap := v.comap

lemma strict : v.display.Strict := by
  constructor
  · exact A.host_plus
  all_goals simp [display, A.arr_eq, A.host_eq]

lemma realizes : P.Realizes v.display := by
  constructor
  · exact A.host_one
  · exact A.host_mul
  · simp [display, A.arr_eq, A.host_eq]
  · simp [display, A.arr_eq]
  · exact v.right

lemma exactCopy (h : v.Exact) : v.display.ExactCopy :=
  ⟨v.cut_le_cut, h.surj⟩

lemma fromSimulation [SimulationTheory]
    {C : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects] [C.Length]
    (d : P.toSeed.Display C) (hs : d.Simulation) (hz : d.obj (studio I).zero = 0)
    (hr : P.Realizes d) (hl : P.PreservesLen d) :
    ∃ (F : C.Map W.G) (_ : F.Total) (_ : F.PP) (_ : F.Sym)
      (_ : F.StrictMul) (_ : F.StrictAdd) (_ : F.Rect) (_ : F.LengthPreserving),
      d.Relates v.display F := by
  obtain ⟨F,p,s,t,m,r,h⟩ :=
    SimulationTheory.universal P d v.display hs hr v.realizes
  have l : P.PreservesLen v.display := fun {_} => v.len_cut
  exact ⟨F,t,p,s,m,h.strictAdd hs v.strict (h.ob_zero hz A.host_zero),r,
    preservesLen_map _ h hs hl l,h⟩

lemma spans [W.Trimmed] {C : Sheet} {d : P.toSeed.Display C} (cover : A.Covers)
    {F : C.Map W.G} [F.Total] [F.PP] (h : d.Relates v.display F) :
    F.Spans := by
  constructor
  intro X
  obtain ⟨B,lo,hi,f,hb,_,on,i⟩ := Trimmed.interval X
  obtain ⟨x,g,hg,j⟩ := cover hb.bundle
  let Y := W.η.ob B
  have hm : (Sheet.Arr.On ((W.η.arr g).inv) Y (v.display.obj x)) := by
    simp [Y,hg.src,hg.tgt,display,Anchors.host]
  have mj := (W.η.iso_arrT j).inv.mono
  refine ⟨d.obj x, F.dom_all _, Y.sub hi,
    (Sheet.Arr.comp ((W.η.arr g).inv) (Y.incl hi)), (Sheet.Arr.comp f ((Y.sub hi).proj ((Y.incl hi).comap lo))),
    ?_,mj.comp (Y.mono_incl hi) (by exact Eq.trans (Ob.tgt_incl Y hi) (Eq.symm (Eq.trans (Arr.src_inv (W.η.arr g)) (Eq.trans (W.η.tgt_arr g) (congrArg (fun x => W.η.5 x) (Arr.on_iff.mp hg).right))))), ?_, ?_⟩
  · rw [h.ob]; exact hm.comp (Y.incl_on hi)
  · exact on.comp ((Y.sub hi).proj_on _)
  · exact i.epi.comp ((Y.sub hi).epi_proj _) (by rw [Ob.tgt_proj,on.src]; rfl)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.View
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans

lemma app_plus_aux {C D : Sheet} {F G : C.Map D} [F.Total] [G.Total]
    [F.StrictAdd] [G.StrictAdd] (η : F.Trans G) (X Y) :
    η.app ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (η.app X) (η.app Y)) := by
  have h := η.addator_app (F.dom_all X) (F.dom_all Y)
  (focus (rewrite [G.addator_eq_id, F.addator_eq_id, Arr.id_comp, Arr.comp_id] at h; rotate_left; exact Eq.trans (Arr.src_plusP (η.app X) (η.app Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (η.app Y).src) (src_app η X)) (congrArg (fun x => HasPlus.plus (F.ob X) x) (src_app η Y))); exact Eq.trans (tgt_app η (HasPlus.plus X Y)) (ob_plus G (dom_all G X) (dom_all G Y)); exact dom_all F X; exact dom_all F Y; exact dom_all G X; exact dom_all G Y; try with_reducible rfl))
  exact h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Carpet

theorem genericViaTheory [AbelUpToTheory] [SimulationTheory] :
    GenericViaTheory where
  generic {I W V} _ _ _ _ _ _ {A B} p cover := by
    obtain ⟨P,pure,v,hv⟩ := A.exists_full_carpet
    obtain ⟨C,t,r,l,d,pureC,_,_,sim,zero,real,len⟩ :=
      SimulationTheory.simulation P pure
    let w := v.push p
    obtain ⟨j,jt,jp,js,jm,ja,jr,jl,hj⟩ := v.fromSimulation d sim zero real len
    obtain ⟨k,kt,kp,ks,km,ka,kr,kl,hk⟩ := w.fromSimulation d sim zero real len
    have emb := hj.embeds sim (v.exactCopy hv)
    have span := v.spans cover hj
    obtain ⟨g,gt,gp,gs,gd,η,yi,ym,yr,rk⟩ := Sheet.Map.extend_strict j k
    refine ⟨g,gt,gp,gs,gd,rk, ⟨{
      iso x := η.app (d.obj x)
      on x := ?_
      isIso x := yi _ (by exact (Map.comp_dom g j (d.obj x)).mpr ⟨Map.dom_all j (d.obj x), Map.dom_all g (j.ob (d.obj x))⟩)
      one := ?_
      plus := ?_
      mul := ?_
      cut := ?_
    }⟩⟩
    · have h := η.on (d.obj x)
      rw [Sheet.Map.comp_ob, hj.ob, hk.ob] at h
      exact h
    · have e : d.obj 1 = 1 := real.obj_one
      rw [e, ym.app_one]
    · intro x y
      have e : d.obj ((Sheet.HasPlus.plus x y)) = _ := sim.obj_plus x y
      rw [e, η.app_plus_aux]
    · intro x y
      (focus (rewrite [real.obj_mul, ym.app_mul]; rotate_left; exact (Map.comp_dom g j (d.obj x)).mpr ⟨Map.dom_all j (d.obj x), Map.dom_all g (j.ob (d.obj x))⟩; exact (Map.comp_dom g j (d.obj y)).mpr ⟨Map.dom_all j (d.obj y), Map.dom_all g (j.ob (d.obj y))⟩; try with_reducible rfl))
    · intro x U hu
      obtain ⟨a,rfl⟩ := hv.surj hu
      have le : d.cut a ≤ (d.obj x).full := by
        rw [← d.cut_top, sim.cut_le]
        exact le_top
      have e := yr.map_cut (by exact (Map.comp_dom g j (d.obj x)).mpr ⟨Map.dom_all j (d.obj x), Map.dom_all g (j.ob (d.obj x))⟩) le
      rw [Sheet.Map.comp_cut, hj.cut, hk.cut] at e
      exact e
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Hub.Sat.Return.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
open Cardinal hiding mk
universe u
variable {k : Cardinal.{1}} {W V : Coh} [W.Core] [V.Core]
section weight
variable {ι : Type u} [Small.{0} ι] {U : Ultrafilter ι}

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
variable [Small.{1} ι] [UPTheory]
variable (L : Limit U (fun _ => W) V)

omit [Small.{0} ι] [W.Core] [V.Core] in
private lemma pass_iso (a b : L.BLink)
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, ((Sheet.Arr.On f (a.src i) (b.src i))) ∧ f.Iso) :
    ∃ f : V.C.Arr, ((Sheet.Arr.On f a.tgt b.tgt)) ∧ f.Iso := by
  obtain ⟨f,h⟩ := h.choice
  have p := Ultra.BundleLaws.arr a b (h.mono fun _ h => h.1)
  refine ⟨_,p.on,?_⟩
  constructor
  · have q := Ultra.BundleLaws.arr b 0 (f := fun i => (b.src i).zero 0)
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (Ultra.BundleLaws.short p q ?_).mono
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.tgt, by rw [hi.2.epi.im, hi.1.tgt, Ob.ker_zero]⟩,
      hi.2.mono, by simp [Arr.Epi]⟩
  · have q := Ultra.BundleLaws.arr 0 a (f := fun i => Ob.zero 0 (a.src i))
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (Ultra.BundleLaws.short q p ?_).epi
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.src.symm, by rw [hi.2.mono.ker, Ob.im_zero]⟩,
      by simp [Arr.Mono], hi.2.epi⟩
include L
omit [W.Core] [V.Core]

private lemma limit_weight (hk : SaturationCard k) (h : W.Weight k) : V.Weight k where
  bundle := by
    obtain ⟨s,size,_,cov⟩ := h.bundle
    let R (x : ι → s) (A : V.C.Ob) : Prop :=
      ∃ a : L.BLink, a.tgt = A ∧ ∀ᶠ i in U,
        ∃ f : W.C.Arr, ((Sheet.Arr.On f (a.src i) ((x i).val))) ∧ f.Iso
    obtain ⟨t,ts,tt,tc⟩ := small_covered hk s size R
    refine ⟨t,ts,?_,?_⟩
    · intro A hA
      obtain ⟨_,a,rfl,_⟩ := tt _ hA
      exact a.bundle_tgt
    · intro A hA
      obtain ⟨a,rfl⟩ := L.surj_tgt hA
      obtain ⟨x,hx⟩ : ∃ x : ι → s, ∀ᶠ i in U, ∃ f : W.C.Arr,
          ((Sheet.Arr.On f (a.src i) ((x i).val))) ∧ f.Iso := by
        refine Filter.Eventually.choice (l := U)
          (r := fun i x => ∃ f : W.C.Arr, ((Sheet.Arr.On f (a.src i) ((x : s).val))) ∧ f.Iso) ?_
        filter_upwards [a.bundle_src] with i hi
        obtain ⟨B,sB,f⟩ := cov _ hi
        exact ⟨⟨B,sB⟩, f⟩
      obtain ⟨B,tB,b,rfl,hb⟩ := tc x ⟨_, a,rfl,hx⟩
      refine ⟨_,tB,pass_iso L a b ?_⟩
      filter_upwards [hx,hb] with i
      rintro ⟨f,o,hf⟩ ⟨g,p,hg⟩
      exact ⟨(Sheet.Arr.comp g.inv f), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp g.inv f) (Arr.on_iff.mp o).left, Eq.trans (Arr.tgt_comp g.inv f) (Eq.trans (Arr.tgt_inv g) (Arr.on_iff.mp p).left)⟩, by exact Arr.Iso.comp (Arr.Iso.inv hg) hf (Eq.trans (Arr.on_iff.mp o).right (Eq.symm (Eq.trans (Arr.src_inv g) (Arr.on_iff.mp p).right)))⟩
  cut A hA := by
    obtain ⟨a,rfl⟩ := L.surj_tgt hA
    obtain ⟨d,hd⟩ : ∃ d : ι → k.out → W.G.Cut,
        ∀ᶠ i in U, Set.Iic (a.g.src i).full ⊆ Set.range (d i) := by
      refine Filter.Eventually.choice (l := U)
        (r := fun i di => Set.Iic (a.g.src i).full ⊆ Set.range di) ?_
      filter_upwards [a.bundle_src, a.eta_src] with i hi he
      rw [← he]
      exact decoder _ (h.cut _ hi)
    obtain ⟨t,ts,_,tc⟩ := small_covered hk k.out (mk_out k).le
      (fun c X => a.g.cut (fun i => d i (c i)) = X)
    rw [a.eta_tgt]
    suffices Set.Iic a.g.tgt.full ⊆ t from (mk_subtype_mono this).trans ts
    intro X x
    obtain ⟨Y,y,p⟩ := a.g.cut_surj_all x
    obtain ⟨c,hc⟩ := (hd.mono fun i h => h (y i)).choice
    have p' := (p.congr (hc.mono fun _ h => h.symm)).eq
    obtain ⟨Z,tZ,eZ⟩ := tc c ⟨X,p'⟩
    rwa [← p', eZ]
end weight
section completeness
variable {F : Strong W V}

private lemma rtc [V.TorComplete] (ret : Returns F) : W.TorComplete where
  completeOn {A} tor := by
    refine ⟨tor.strict, fun a h hh => ?_⟩
    obtain ⟨D,c,d,t,r,e,p⟩ := ret <|
      (W.near_c_ob A).and (W.near_forall fun n => W.near_c_cut (a n))
    rw [← r.roundtrip_eq.c_ob] at e
    let : D.TorComplete := r.via.trim_torComplete_iff.mp inferInstance
    have tt := TorComplete.completeOn (r.up.tor tor)
    obtain ⟨x,hx,l⟩ :=
      tt.complete (r.up.c.cut ∘ a) (fun n => r.up.c.cut_le_fullT (h n)) (by
        simpa only [Function.comp_apply, r.up.charge_d1 (h _) (h _)] using hh)
    refine ⟨r.back.c.cut x, by rw [← e]; exact r.back.c.cut_le_fullT hx, ?_⟩
    have eq : (fun i => W.charge.d1 (a i) (r.back.c.cut x)) =
        fun i => D.charge.d1 (r.up.c.cut (a i)) x := by
      funext i
      rw [← r.back.charge_d1 (r.up.c.cut_le_fullT (h i)) hx, r.roundtrip_eq.c_cut, p]
    rw [eq]
    exact l

private lemma rfc [V.FormComplete] (ret : Returns F) : W.FormComplete where
  inc f c h hh := by
    obtain ⟨D,w,d,t,r,p⟩ := ret (W.near_forall fun n => W.near_c_ob (f n))
    let : D.FormComplete := r.via.trim_formComplete
    obtain ⟨A,g,e⟩ := FormComplete.inc (r.up.c.ob ∘ f) c (fun n => r.up.below (h n))
      (by simpa only [Function.comp_def,r.up.d])
    refine ⟨_, fun n => ?_, (r.back.d A).trans e⟩
    rw [← p n, ← r.roundtrip_eq.c_ob]
    exact r.back.below (g n)
  dec f c h hh := by
    obtain ⟨D,w,d,t,r,p⟩ := ret (W.near_forall fun n => W.near_c_ob (f n))
    let : D.FormComplete := r.via.trim_formComplete
    obtain ⟨A,g,e⟩ := FormComplete.dec (r.up.c.ob ∘ f) c (fun n => r.up.below (h n))
      (by simpa only [Function.comp_def,r.up.d])
    refine ⟨_, fun n => ?_, (r.back.d A).trans e⟩
    rw [← p n, ← r.roundtrip_eq.c_ob]
    exact r.back.below (g n)
end completeness

class ConstSpect : Prop where
  spect {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Core] [V.Core]
    (L : Limit U (fun _ => W) V) (D : L.Const) : D.toStrong.Spect

private lemma const_returns [W.Monster] [ConstSpect.{u}]
    {ι : Type u} [Small.{0} ι] [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    (L : Limit U (fun _ => W) V) (D : L.Const) :
    Returns D.toStrong := by
  obtain ⟨_,h⟩ := Monster.some (W := W)
  exact h.returns _ (ConstSpect.spect L D) (limit_weight L h.toSaturationCard h.weight)

theorem provideReturnTheory [ConstSpect.{u}] [ConstSpect.{0}] [UPTheory]
    [Limit.Theory.{0}] [Limit.DiagTheory.{0}] : ReturnTheory.{u} where
  returns L D := const_returns.{u} L D
  complete W _ _ := by
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨V,_,L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    have := L.formComplete
    have := L.torComplete
    have r := const_returns L L.const
    exact ⟨rfc r, rtc r⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- Hub.Spect.Limit.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Filter Map Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} {C : ι → Sheet}
    [UPTheory] [∀ i, (C i).Length] [∀ i, (C i).Tensor] [∀ i, (C i).Reg]
    [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    {E : Sheet} [E.Tensor] [E.Rectangle]
    {F : (UP U C).Map E} [F.PP] [F.Sym] [F.Rect] {n : ℕ}
variable {D : ∀ i, (C i).Cut} {K K' : ∀ i, Fin n → (C i).Cut}
    {d : E.Cut} {k k' : Fin n → E.Cut}

theorem spectCut_limit (t p x : F.UPLink)
    (hd : (t*p).Cut D d) (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    {M : ∀ i, (C i).Cut} {Z : ∀ i, Fin n → (C i).Cut} {m : E.Cut} {z : Fin n → E.Cut}
    (hm : (p*x).Cut M m) (hz : ∀ j, (p*x).Cut (fun i => Z i j) (z j)) :
    (t*p*x).Cut (fun i => spectCut (t.src i) (p.src i) (D i) (K i) (x.src i) (M i) (Z i))
      (spectCut t.tgt p.tgt d k x.tgt m z) := by
  have tF := UPLink.Cut.full t
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    apply UPLink.Cut.inf
    · exact hd.mul (UPLink.Cut.full x)
    · rw [mul_assoc]; exact tF.mul hm
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    apply UPLink.Cut.inf _ ih
    rw [mul_assoc]
    exact ((hk j).mul (UPLink.Cut.full (p*x))).sup (tF.mul (hz j))
variable [E.Length] [F.LengthPreserving] [F.CutSurj] [F.EssSurj]

theorem SpectBound.limit (t p : F.UPLink)
    (hd : (t*p).Cut D d)
    (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    (hk' : ∀ j, t.Cut (fun i => K' i j) (k' j))
    {R : ι → ℝ} {r : ℝ} (hr : Tendsto R (U : Filter ι) (𝓝 r))
    (h : ∀ᶠ i in (U : Filter ι),
      SpectBound (t.src i) (p.src i) (D i) (K i) (K' i) (R i)) :
    SpectBound t.tgt p.tgt d k k' r := by
  refine ⟨hd.le_full, fun j => (hk j).le_full, fun j => (hk' j).le_full, fun X => ?_⟩
  obtain ⟨x, rfl⟩ := UPLink.tgt_surjective (F := F) X
  intro m z mle zle
  obtain ⟨M, Mle, hm⟩ := (p*x).cut_surj_all mle
  choose Z Zle hz using fun j => (p*x).cut_surj_all (zle j)
  let ZZ := fun i j => Z j i
  have h1 := (spectCut_limit t p x (Z := ZZ) hd hk hm hz).len
  have h2 := (spectCut_limit t p x (Z := ZZ) hd hk' hm hz).len
  exact le_of_tendsto_of_tendsto (h1.sub h2).abs (hr.mul x.rk) (h.mono fun i hi =>
    hi.bound (x.src i) (M i) (ZZ i) (Mle i) (fun j => Zle j i))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Hub.Sat.ConstSpect.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter

theorem provideConstSpect : ConstSpect where
  spect L F := by
    intro T P _ _ n D K K' r h
    exact SpectBound.limit (F.link _) (F.link _)
      (K := fun _ => K) (K' := fun _ => K')
      (D := fun _ => D)
      (by rw [← F.link_mul]; exact F.const_cut h.1)
      (fun j => F.const_cut (h.2 j)) (fun j => F.const_cut (h.3 j))
      tendsto_const_nhds (.of_forall fun _ => h)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- Hub.Sat.NTheory.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

class NSatTheory : Prop where
  sat [Sheet.UPTheory] (W : Coh) [W.Core] [W.Monster] : W.N.Sat
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Limit.FaithfulLift.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
noncomputable section
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable (F : C.Map E) (J : D.Map E)
variable [F.Sym]

structure FaithfulLiftData where
  ob : C.Ob → D.Ob
  image (X) : J.ob (ob X) = F.ob X
  arr (f : C.Arr) : ∃ a, ((Sheet.Arr.On a (ob f.src) (ob f.tgt))) ∧ J.arr a = F.arr f
  unit : ∃ a, ((Sheet.Arr.On a (ob 1) 1)) ∧ J.arr a = F.unit
  split (X Y) : ∃ a, ((Sheet.Arr.On a (ob (X * Y)) (ob X * ob Y))) ∧ J.arr a = F.split X Y
namespace FaithfulLiftData
variable {F J} (s : F.FaithfulLiftData J)

def a (f : C.Arr) := (s.arr f).choose

theorem a_src (f : C.Arr) : (s.a f).src = s.ob f.src :=
  (s.arr f).choose_spec.1.src

theorem a_tgt (f : C.Arr) : (s.a f).tgt = s.ob f.tgt :=
  (s.arr f).choose_spec.1.tgt

theorem a_image (f : C.Arr) : J.arr (s.a f) = F.arr f :=
  (s.arr f).choose_spec.2

def u := s.unit.choose

def sp (X Y) := (s.split X Y).choose

theorem u_src : s.u.src = s.ob 1 := s.unit.choose_spec.1.src

theorem u_tgt : s.u.tgt = 1 := s.unit.choose_spec.1.tgt

theorem u_image : J.arr s.u = F.unit := s.unit.choose_spec.2

theorem sp_src (X Y) : (s.sp X Y).src = s.ob (X * Y) :=
  (s.split X Y).choose_spec.1.src

theorem sp_tgt (X Y) : (s.sp X Y).tgt = s.ob X * s.ob Y :=
  (s.split X Y).choose_spec.1.tgt

theorem sp_image (X Y) : J.arr (s.sp X Y) = F.split X Y :=
  (s.split X Y).choose_spec.2
variable [F.Total] [J.Total] [J.PP] [J.Reflects]

def lift : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := s.ob
  arr := s.a
  src_arr := s.a_src
  tgt_arr := s.a_tgt
  arr_id' X _ := by
    (focus (rewrite [← J.arr_injT, a_image, arr_idT, arr_idT, image]; rotate_left; exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (a_src s X.id) (congrArg (fun x => s.1 x) (Ob.src_id X))) (Eq.symm (Ob.src_id (s.ob X))), Eq.trans (Eq.trans (a_tgt s X.id) (congrArg (fun x => s.1 x) (Ob.tgt_id X))) (Eq.symm (Ob.tgt_id (s.ob X)))⟩; try with_reducible rfl))
  arr_add' f g h _ _ := by
    (focus (rewrite [← J.arr_injT, a_image, J.arr_addT, a_image, a_image, F.arr_addT]; rotate_left; exact Arr.par_iff.mpr ⟨(Arr.par_iff.mp h).left, (Arr.par_iff.mp h).right⟩; exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (a_src s f) (congrArg (fun x => s.1 x) (Arr.par_iff.mp h).left)) (Eq.symm (a_src s g)), Eq.trans (Eq.trans (a_tgt s f) (congrArg (fun x => s.1 x) (Arr.par_iff.mp h).right)) (Eq.symm (a_tgt s g))⟩; exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (a_src s (f + g)) (congrArg (fun x => s.1 x) (Eq.trans (Arr.src_add f g) (Arr.par_iff.mp h).left))) (Eq.symm (Eq.trans (Arr.src_add (s.a f) (s.a g)) (Eq.trans (a_src s f) (congrArg (fun x => s.1 x) (Arr.par_iff.mp h).left)))), Eq.trans (Eq.trans (a_tgt s (f + g)) (congrArg (fun x => s.1 x) (Eq.trans (Arr.tgt_add f g) (Arr.par_iff.mp h).right))) (Eq.symm (Eq.trans (Arr.tgt_add (s.a f) (s.a g)) (Eq.trans (a_tgt s f) (congrArg (fun x => s.1 x) (Arr.par_iff.mp h).right))))⟩; try with_reducible rfl))
  arr_comp' g f h _ _ _ := by
    (focus (rewrite [← J.arr_injT, a_image, J.arr_compT, a_image, a_image, F.arr_compT]; rotate_left; exact h; exact Eq.trans (Eq.trans (a_tgt s f) (congrArg (fun x => s.1 x) h)) (Eq.symm (a_src s g)); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (a_src s (g.comp f)) (congrArg (fun x => s.1 x) (Arr.src_comp g f))) (Eq.symm (Eq.trans (Arr.src_comp (s.a g) (s.a f)) (a_src s f))), Eq.trans (Eq.trans (a_tgt s (g.comp f)) (congrArg (fun x => s.1 x) (Arr.tgt_comp g f))) (Eq.symm (Eq.trans (Arr.tgt_comp (s.a g) (s.a f)) (a_tgt s g)))⟩; try with_reducible rfl))

instance : s.lift.Total := ⟨fun _ => trivial⟩

theorem lift_ob (X) : s.lift.ob X = s.ob X := by rfl

theorem image_ob (X) : J.ob (s.lift.ob X) = F.ob X := s.image X

theorem image_arr (f) : J.arr (s.lift.arr f) = F.arr f := s.a_image f

private theorem mid [F.PP] : s.lift.MidExact where
  mid h _ _ _ := by
    have := h.mid
    (focus (rewrite [← J.exact_arr_iffT, image_arr, image_arr]; rotate_left; (expose_names; exact Eq.trans (Eq.trans (s.lift.tgt_arr f) (congrArg (fun x => s.lift.5 x) this)) (Eq.symm (s.lift.src_arr g))); try with_reducible rfl))
    exact F.exact_arrT h

instance [F.PP] [C.Reg] : s.lift.PP :=
  let := s.mid
  s.lift.canonicalPP
variable [J.Sym] [J.StrictMul]

instance : s.lift.Sym where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := s.u
  split := s.sp
  unit_on := s.unit.choose_spec.1
  split_on X Y := (s.split X Y).choose_spec.1
  unit_iso := by rw [← J.iso_arr_iffT, u_image]; exact F.iso_unit
  split_iso X Y _ _ := by rw [← J.iso_arr_iffT, sp_image]; exact iso_split F (dom_all F X) (dom_all F Y)
  split_one_mul X _ := by
    (focus (rewrite [lift_ob, ← J.arr_injT, J.arr_compT, J.arr_mulT, J.arr_idT, u_image, sp_image, image, F.split_one_mulT]; rotate_left; exact Eq.trans (sp_tgt s 1 X) (Eq.symm (Eq.trans (Arr.src_mul s.u (s.ob X).id) (Eq.trans (congrArg (fun x => x * (s.ob X).id.src) (u_src s)) (congrArg (fun x => s.ob 1 * x) (Ob.src_id (s.ob X)))))); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (s.u * (s.ob X).id) (s.sp 1 X)) (Eq.trans (sp_src s 1 X) (congrArg (fun x => s.1 x) (one_mul X)))) (Eq.symm (Ob.src_id (s.ob X))), Eq.trans (Eq.trans (Arr.tgt_comp (s.u * (s.ob X).id) (s.sp 1 X)) (Eq.trans (Arr.tgt_mul s.u (s.ob X).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.ob X).id.tgt) (u_tgt s)) (congrArg (fun x => 1 * x) (Ob.tgt_id (s.ob X)))) (one_mul (s.ob X))))) (Eq.symm (Ob.tgt_id (s.ob X)))⟩; try with_reducible rfl))
  split_mul_one X _ := by
    (focus (rewrite [lift_ob, ← J.arr_injT, J.arr_compT, J.arr_mulT, J.arr_idT, u_image, sp_image, image, F.split_mul_oneT]; rotate_left; exact Eq.trans (sp_tgt s X 1) (Eq.symm (Eq.trans (Arr.src_mul (s.ob X).id s.u) (Eq.trans (congrArg (fun x => x * s.u.src) (Ob.src_id (s.ob X))) (congrArg (fun x => s.ob X * x) (u_src s))))); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp ((s.ob X).id * s.u) (s.sp X 1)) (Eq.trans (sp_src s X 1) (congrArg (fun x => s.1 x) (mul_one X)))) (Eq.symm (Ob.src_id (s.ob X))), Eq.trans (Eq.trans (Arr.tgt_comp ((s.ob X).id * s.u) (s.sp X 1)) (Eq.trans (Arr.tgt_mul (s.ob X).id s.u) (Eq.trans (Eq.trans (congrArg (fun x => x * s.u.tgt) (Ob.tgt_id (s.ob X))) (congrArg (fun x => s.ob X * x) (u_tgt s))) (mul_one (s.ob X))))) (Eq.symm (Ob.tgt_id (s.ob X)))⟩; try with_reducible rfl))
  split_assoc X Y Z _ _ _ := by
    (focus (rewrite [lift_ob, lift_ob, ← J.arr_injT, J.arr_compT, J.arr_compT, J.arr_mulT, J.arr_mulT, J.arr_idT, J.arr_idT, image, image, sp_image, sp_image, sp_image, sp_image, F.split_assocT]; rotate_left; exact Eq.trans (sp_tgt s X (Y * Z)) (Eq.symm (Eq.trans (Arr.src_mul (s.ob X).id (s.sp Y Z)) (Eq.trans (congrArg (fun x => x * (s.sp Y Z).src) (Ob.src_id (s.ob X))) (congrArg (fun x => s.ob X * x) (sp_src s Y Z))))); exact Eq.trans (sp_tgt s (X * Y) Z) (Eq.symm (Eq.trans (Arr.src_mul (s.sp X Y) (s.ob Z).id) (Eq.trans (congrArg (fun x => x * (s.ob Z).id.src) (sp_src s X Y)) (congrArg (fun x => s.ob (X * Y) * x) (Ob.src_id (s.ob Z)))))); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (s.sp X Y * (s.ob Z).id) (s.sp (X * Y) Z)) (Eq.trans (sp_src s (X * Y) Z) (congrArg (fun x => s.1 x) (mul_assoc X Y Z)))) (Eq.symm (Eq.trans (Arr.src_comp ((s.ob X).id * s.sp Y Z) (s.sp X (Y * Z))) (sp_src s X (Y * Z)))), Eq.trans (Eq.trans (Arr.tgt_comp (s.sp X Y * (s.ob Z).id) (s.sp (X * Y) Z)) (Eq.trans (Arr.tgt_mul (s.sp X Y) (s.ob Z).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (s.ob Z).id.tgt) (sp_tgt s X Y)) (congrArg (fun x => s.ob X * s.ob Y * x) (Ob.tgt_id (s.ob Z)))) (mul_assoc (s.ob X) (s.ob Y) (s.ob Z))))) (Eq.symm (Eq.trans (Arr.tgt_comp ((s.ob X).id * s.sp Y Z) (s.sp X (Y * Z))) (Eq.trans (Arr.tgt_mul (s.ob X).id (s.sp Y Z)) (Eq.trans (congrArg (fun x => x * (s.sp Y Z).tgt) (Ob.tgt_id (s.ob X))) (congrArg (fun x => s.ob X * x) (sp_tgt s Y Z))))))⟩; try with_reducible rfl))
  natural f g _ _ _ _ := by
    (focus (rewrite [← J.arr_injT, J.arr_compT, J.arr_compT, J.arr_mulT, image_arr, image_arr, sp_image, sp_image, image_arr, F.split_natT]; rotate_left; exact Eq.trans (Eq.trans (s.lift.tgt_arr (f * g)) (Eq.trans (lift_ob s (f * g).tgt) (congrArg (fun x => s.1 x) (Arr.tgt_mul f g)))) (Eq.symm (sp_src s f.tgt g.tgt)); exact Eq.trans (sp_tgt s f.src g.src) (Eq.symm (Eq.trans (Arr.src_mul (s.lift.arr f) (s.lift.arr g)) (Eq.trans (congrArg (fun x => x * (s.lift.arr g).src) (Eq.trans (s.lift.src_arr f) (lift_ob s f.src))) (congrArg (fun x => s.ob f.src * x) (Eq.trans (s.lift.src_arr g) (lift_ob s g.src)))))); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (s.lift.arr f * s.lift.arr g) (s.sp f.src g.src)) (sp_src s f.src g.src)) (Eq.symm (Eq.trans (Arr.src_comp (s.sp f.tgt g.tgt) (s.lift.arr (f * g))) (Eq.trans (s.lift.src_arr (f * g)) (Eq.trans (lift_ob s (f * g).src) (congrArg (fun x => s.1 x) (Arr.src_mul f g)))))), Eq.trans (Eq.trans (Arr.tgt_comp (s.lift.arr f * s.lift.arr g) (s.sp f.src g.src)) (Eq.trans (Arr.tgt_mul (s.lift.arr f) (s.lift.arr g)) (Eq.trans (congrArg (fun x => x * (s.lift.arr g).tgt) (Eq.trans (s.lift.tgt_arr f) (lift_ob s f.tgt))) (congrArg (fun x => s.ob f.tgt * x) (Eq.trans (s.lift.tgt_arr g) (lift_ob s g.tgt)))))) (Eq.symm (Eq.trans (Arr.tgt_comp (s.sp f.tgt g.tgt) (s.lift.arr (f * g))) (sp_tgt s f.tgt g.tgt)))⟩; try with_reducible rfl))
  swap X Y _ _ := by
    (focus (rewrite [lift_ob, lift_ob, ← J.arr_injT, J.arr_compT, J.arr_compT, J.arr_swapT, image, image, sp_image, sp_image, image_arr, F.split_swapT]; rotate_left; exact Eq.trans (Eq.trans (s.lift.tgt_arr (X.swap Y)) (Eq.trans (lift_ob s (X.swap Y).tgt) (congrArg (fun x => s.1 x) (Ob.tgt_swap X Y)))) (Eq.symm (sp_src s Y X)); exact Eq.trans (sp_tgt s X Y) (Eq.symm (Ob.src_swap (s.ob X) (s.ob Y))); exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp ((s.ob X).swap (s.ob Y)) (s.sp X Y)) (sp_src s X Y)) (Eq.symm (Eq.trans (Arr.src_comp (s.sp Y X) (s.lift.arr (X.swap Y))) (Eq.trans (s.lift.src_arr (X.swap Y)) (Eq.trans (lift_ob s (X.swap Y).src) (congrArg (fun x => s.1 x) (Ob.src_swap X Y)))))), Eq.trans (Eq.trans (Arr.tgt_comp ((s.ob X).swap (s.ob Y)) (s.sp X Y)) (Ob.tgt_swap (s.ob X) (s.ob Y))) (Eq.symm (Eq.trans (Arr.tgt_comp (s.sp Y X) (s.lift.arr (X.swap Y))) (sp_tgt s Y X)))⟩; try with_reducible rfl))

theorem image_unit : J.arr s.lift.unit = F.unit := s.u_image

theorem image_split (X Y) : J.arr (s.lift.split X Y) = F.split X Y :=
  s.sp_image X Y
end FaithfulLiftData
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end

-- C03.Limit.Neutral.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter

theorem lift_νη (V : Coh) {X Y : V.N.Ob} {f : V.G.Arr}
    (h : V.Integral X.widen Y.widen f) :
    ∃ a, ((Sheet.Arr.On a X Y)) ∧ V.νη.arr a = f := by
  rcases h with ⟨_,_,_,g,on,e⟩
  obtain ⟨a,ha,rfl⟩ := V.NIncl.arr_surjT (X := X) (Y := Y) on
  exact ⟨a,ha,e⟩
namespace Ultra
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)
variable [∀ i, (W i).Core] [V.Core] [L.BundleLaws]
variable {A B : ∀ i, (W i).N.Ob}
namespace BuildNeutral

def b (h : UP.Fits U A) : L.BLink :=
  L.mkBLink (A := fun i => (A i).widen)
    (.of_neutral (.of_forall fun i => (A i).widen_property) (h.ob (fun i => Coh.νη (W i))))
    (L.g.upLink (h.ob (fun i => Coh.νη (W i)))) (.of_forall fun _ => rfl)

theorem neutral_b (h : UP.Fits U A) : V.Neutral (b L h).tgt :=
  (b L h).neutral (.of_forall fun i => (A i).widen_property)

def n (X : ((UP U (fun i => Coh.N (W i)))).Ob) : V.N.Ob :=
  (b L (UP.fits_rep X)).tgt.narrow (neutral_b L _)
open Sheet.Map.UPLink

theorem n_widen (h : UP.Fits U A) :
    (n L (UP.ob U A)).widen = (b L h).tgt := by
  let B := UP.rep (UP.ob U A)
  have k : UP.Fits U B := UP.fits_rep _
  change (b L k).tgt = _
  have e : ∀ᶠ i in U, B i = A i := UP.rep_ob h
  suffices (b L k).Same (b L h) from this.tgt
  refine .of_g (e.mono fun _ hi => congrArg Ob.widen hi) ?_
  let e' : ∀ᶠ i in U, ((fun i => Coh.νη (W i)) i).ob (B i) = ((fun i => Coh.νη (W i)) i).ob (A i) :=
    e.mono fun _ hi => congrArg _ hi
  change (L.g.upLink (k.ob (fun i => Coh.νη (W i)))).Same (L.g.upLink (h.ob (fun i => Coh.νη (W i))))
  refine Sheet.Map.Link.ext (UP.ob_congr e') ?_
  simp only [iso_toLink,iso_upLink,UP.ob_congr e']

theorem image (X : ((UP U (fun i => Coh.N (W i)))).Ob) : V.νη.ob (n L X) = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).ob X := by
  obtain ⟨A,h,rfl⟩ := UP.ob_lift X
  rw [νη_ob,n_widen L h,(b L h).eta_tgt,
    Sheet.Map.comp_ob,UP.map_ob (fun i => Coh.νη (W i)) h]
  rfl

theorem arr_family {f : ∀ i, (W i).N.Arr} (h : UP.FitsArr U f) :
    ∃ a, ((Sheet.Arr.On a (n L (UP.arr U f).src) (n L (UP.arr U f).tgt))) ∧
      V.νη.arr a = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).arr (UP.arr U f) := by
  apply V.lift_νη
  rw [UP.src_arr, UP.tgt_arr, n_widen L h.src, n_widen L h.tgt,
    Sheet.Map.comp_arr, UP.map_arr (fun i => Coh.νη (W i)) h]
  refine (b L h.src).integral (b L h.tgt) (s := fun i => ((fun i => Coh.νη (W i)) i).arr (f i)) ?_ ?_
  · change (L.g.upLink (h.src.ob (fun i => Coh.νη (W i)))).Arr (L.g.upLink (h.tgt.ob (fun i => Coh.νη (W i)))) _ _
    have on : ∀ᶠ i in U, (Sheet.Arr.On (((fun i => Coh.νη (W i)) i).arr (f i)) (((fun i => Coh.νη (W i)) i).ob (f i).src) (((fun i => Coh.νη (W i)) i).ob (f i).tgt)) :=
      .of_forall fun i => by exact Arr.on_iff.mpr ⟨((fun i => νη (W i)) i).src_arr (f i), ((fun i => νη (W i)) i).tgt_arr (f i)⟩
    have t := L.g.arr_on (UP.arr_on on)
    exact arr_of_square on t.src (by (focus (rewrite [iso_upLink,iso_upLink,Sheet.Arr.comp_id,Sheet.Arr.id_comp]; rotate_left; exact Eq.mpr (congrArg (fun x => x = L.g.ob (UP.ob U fun i => (νη (W i)).ob (f i).tgt)) (L.g.tgt_arr (UP.arr U fun i => ((fun i => νη (W i)) i).arr (f i)))) (Eq.symm (Eq.trans (Eq.symm (Arr.on_iff.mp t).right) (L.g.tgt_arr (UP.arr U fun i => ((fun i => νη (W i)) i).arr (f i))))); exact Eq.mpr (congrArg (fun x => x = L.g.ob (UP.ob U fun i => (νη (W i)).ob (f i).src)) (L.g.src_arr (UP.arr U fun i => (νη (W i)).arr (f i)))) (Eq.symm (Eq.trans (Eq.symm (Arr.on_iff.mp t).left) (L.g.src_arr (UP.arr U fun i => ((fun i => νη (W i)) i).arr (f i))))); try with_reducible rfl)))
  · exact .of_forall fun i => (W i).integral_eta (bundle_widen ..)
      (bundle_widen ..) ((W i).NIncl.arr_on (f := f i) ⟨rfl,rfl⟩)

theorem arr (g : ((UP U (fun i => Coh.N (W i)))).Arr) :
    ∃ a, ((Sheet.Arr.On a (n L g.src) (n L g.tgt))) ∧ V.νη.arr a = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).arr g := by
  obtain ⟨s,f,hs,hf,m,e⟩ := UP.exists_fraction g
  obtain ⟨r,r_on,er⟩ := arr_family L hs.fits
  obtain ⟨a,a_on,ea⟩ := arr_family L hf
  rw [← e] at a_on ea
  have iso : r.Iso := by
    rw [← V.νη.iso_arr_iffT, er]
    exact ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).iso_arrT hs.iso
  refine ⟨(Sheet.Arr.comp a r.inv), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp a r.inv) (Eq.trans (Arr.src_inv r) (Eq.trans (Arr.on_iff.mp r_on).right (congrArg (fun x => n L x) m))), Eq.trans (Arr.tgt_comp a r.inv) (Eq.trans (Arr.on_iff.mp a_on).right (congrArg (fun x => n L x) (Arr.tgt_comp g (UP.arr U s))))⟩, ?_⟩
  (focus (rewrite [V.νη.arr_compT, V.νη.arr_invT iso, ea, er, ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).arr_compT m, Sheet.Arr.comp_assoc, (((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).iso_arrT hs.iso).comp_inv, Sheet.Arr.comp_id]; rotate_left; exact Eq.trans (Eq.trans ((Sheet.Map.comp L.g (UP.map U fun i => νη (W i))).src_arr g) (Map.comp_ob L.g (UP.map U fun i => νη (W i)) g.src)) (Eq.symm (Eq.trans ((Sheet.Map.comp L.g (UP.map U fun i => νη (W i))).tgt_arr (UP.arr U s)) (Eq.trans (Map.comp_ob L.g (UP.map U fun i => νη (W i)) (UP.arr U s).tgt) (congrArg (fun x => L.g.5 ((UP.map U fun i => νη (W i)).5 x)) m)))); exact Eq.trans (Eq.trans (Arr.tgt_inv r) (Arr.on_iff.mp r_on).left) (Eq.symm (Eq.trans (Arr.on_iff.mp a_on).left (congrArg (fun x => n L x) (Arr.src_comp g (UP.arr U s))))); try with_reducible rfl))

theorem compare (h : UP.Fits U A) (c : L.BLink)
    (e : ∀ᶠ i in U, c.src i = (A i).widen) :
    V.Isom (n L (UP.ob U A)).widen c.tgt c.g.iso := by
  rw [n_widen L h]
  have eq : ∀ᶠ i in U, (b L h).g.src i = c.g.src i := by
    filter_upwards [e,c.eta_src] with i hi k
    rw [← k,hi]; rfl
  have ib : (b L h).g.iso = (b L h).g.tgt.id := rfl
  (focus (rewrite [← cmp_iso eq, ib, Sheet.Arr.comp_id]; rotate_left; exact src_cmp (b L h).g c.g; try with_reducible rfl))
  exact BLink.isom_cmp (e.mono fun _ hi => hi.symm)

theorem unit : ∃ a, ((Sheet.Arr.On a (n L 1) 1)) ∧ V.νη.arr a = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).unit := by
  apply V.lift_νη
  (focus (rewrite [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one (F := (UP.map U (fun i => Coh.νη (W i)))), ← Ob.id_one, Sheet.Map.arr_idT, Sheet.Arr.comp_id]; rotate_left; exact Map.src_unit L.g; try with_reducible rfl))
  have i := compare L UP.fits_one 1 (.of_forall fun _ => rfl)
  rw [UP.ob_one] at i
  exact i.toIntegral

omit [V.Core] [L.BundleLaws] in
theorem b_toLink (h : UP.Fits U A) :
    (b L h).g.toLink = L.g.link (UP.ob U (fun i => ((fun i => Coh.νη (W i)) i).ob (A i))) :=
  Sheet.Map.Link.ext (by rw [L.g.src_link (L.g.dom_all _)]; rfl)
    (by rw [L.g.iso_link (L.g.dom_all _)]; rfl)

theorem split (X Y : ((UP U (fun i => Coh.N (W i)))).Ob) :
    ∃ a, ((Sheet.Arr.On a (n L (X * Y)) (n L X * n L Y))) ∧ V.νη.arr a = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).split X Y := by
  apply V.lift_νη
  (focus (rewrite [Sheet.Map.comp_split, ((UP.map U (fun i => Coh.νη (W i)))).split_idT, Sheet.Map.arr_idT, Sheet.Arr.comp_id]; rotate_left; exact Map.src_split L.g ((UP.map U fun i => νη (W i)).ob X) ((UP.map U fun i => νη (W i)).ob Y); try with_reducible rfl))
  obtain ⟨A,h,rfl⟩ := UP.ob_lift X
  obtain ⟨B,k,rfl⟩ := UP.ob_lift Y
  rw [← UP.ob_mul h k, Ob.widen_mul, n_widen L h, n_widen L k,
    UP.map_ob (fun i => Coh.νη (W i)) h, UP.map_ob (fun i => Coh.νη (W i)) k]
  have i := compare L (h.mul k) (b L h * b L k) (.of_forall fun _ => rfl)
  rw [BLink.g_mul, ← iso_toLink, toLink_mul, b_toLink, b_toLink] at i
  rw [← L.g.iso_mul_linkT]
  exact i.toIntegral

def data : ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).FaithfulLiftData V.νη :=
  ⟨n L, image L, arr L, unit L, split L⟩
end BuildNeutral
section
open BuildNeutral

def neutral : ((UP U (fun i => Coh.N (W i)))).Map V.N := (data L).lift

instance : L.neutral.Total := inferInstanceAs (data L).lift.Total

instance : L.neutral.PP := inferInstanceAs (data L).lift.PP

instance : L.neutral.Sym := inferInstanceAs (data L).lift.Sym

theorem neutral_ob (X) : V.νη.ob (L.neutral.ob X) = L.g.ob (((UP.map U (fun i => Coh.νη (W i)))).ob X) :=
  (data L).image_ob X

theorem neutral_arr (f) : V.νη.arr (L.neutral.arr f) = L.g.arr (((UP.map U (fun i => Coh.νη (W i)))).arr f) :=
  (data L).image_arr f

theorem neutral_cut (A) : V.νη.cut (L.neutral.cut A) = L.g.cut (((UP.map U (fun i => Coh.νη (W i)))).cut A) := by
  change (V.νη.comp L.neutral).cut _ = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).cut _
  exact Sheet.Map.cut_eq_of_arr L.neutral_arr A

theorem neutral_unit : V.νη.arr L.neutral.unit = L.g.unit := by
  have h := (data L).image_unit
  (focus (rewrite [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one (F := (UP.map U (fun i => Coh.νη (W i)))), ← Ob.id_one, Sheet.Map.arr_idT, Sheet.Arr.comp_id] at h; rotate_left; exact Map.src_unit L.g; try with_reducible rfl))
  exact h

theorem neutral_split (X Y) :
    V.νη.arr (L.neutral.split X Y) = L.g.split (((UP.map U (fun i => Coh.νη (W i)))).ob X) (((UP.map U (fun i => Coh.νη (W i)))).ob Y) := by
  have h := (data L).image_split X Y
  (focus (rewrite [Sheet.Map.comp_split, ((UP.map U (fun i => Coh.νη (W i)))).split_idT, Sheet.Map.arr_idT, Sheet.Arr.comp_id] at h; rotate_left; exact Map.src_split L.g ((UP.map U fun i => νη (W i)).ob X) ((UP.map U fun i => νη (W i)).ob Y); try with_reducible rfl))
  exact h

theorem comp_neutral : V.νη.comp L.neutral = (L.g.comp (UP.map U (fun i => Coh.νη (W i)))) := by
  apply Sheet.Map.ext_total
  exact L.neutral_arr

theorem comp_neutral_unit : (V.νη.comp L.neutral).unit = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).unit := by
  (focus (rewrite [Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one (F := V.νη), ← Ob.id_one, Sheet.Arr.id_comp]; rotate_left; exact Eq.trans ((νη V).tgt_arr L.neutral.unit) (Eq.trans (congrArg (fun x => (νη V).5 x) (Map.tgt_unit L.neutral)) (Map.ob_one (νη V))); try with_reducible rfl))
  exact (data L).image_unit

theorem comp_neutral_split (X Y) :
    (V.νη.comp L.neutral).split X Y = ((L.g.comp (UP.map U (fun i => Coh.νη (W i))))).split X Y := by
  (focus (rewrite [Sheet.Map.comp_split, V.νη.split_idT, Sheet.Arr.id_comp]; rotate_left; exact Eq.trans ((νη V).tgt_arr (L.neutral.split X Y)) (Eq.trans (congrArg (fun x => (νη V).5 x) (Map.tgt_split L.neutral X Y)) (Map.ob_mul (νη V) (Map.dom_all (νη V) (L.neutral.ob X)) (Map.dom_all (νη V) (L.neutral.ob Y)))); try with_reducible rfl))
  exact (data L).image_split X Y

instance : L.neutral.LengthPreserving := by
  refine .of_rk (fun X _ => ?_)
  (focus (rewrite [← V.νη.rk_ob, neutral_ob, L.g.rk_ob, Sheet.Map.rk_ob]; rotate_left; exact Map.dom_all (UP.map U fun i => νη (W i)) X; exact Map.dom_all L.g ((UP.map U fun i => νη (W i)).ob X); exact Map.dom_all (νη V) (L.neutral.ob X); try with_reducible rfl))

theorem pass_neutral (h : UP.Fits U A) :
    L.Pass (fun i => (A i).widen) (L.g.upLink (h.ob (fun i => Coh.νη (W i))))
      (L.neutral.ob (UP.ob U A)).widen := by
  rw [neutral,(data L).lift_ob]
  change L.Pass _ _ (n L (UP.ob U A)).widen
  rw [n_widen L h]
  exact (b L h).pass

theorem isom_neutral (h : UP.Fits U A) (c : L.BLink)
    (e : ∀ᶠ i in U, c.src i = (A i).widen) :
    V.Isom (L.neutral.ob (UP.ob U A)).widen c.tgt c.g.iso := by
  rw [neutral, (data L).lift_ob]
  exact BuildNeutral.compare L h c e
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- Cat.UP.Bind.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open UP
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

structure Bind (F : (UP U C).Map D) (A : ∀ i, (C i).Ob) (B : D.Ob) where
  fits : Fits U A
  dom : F.Dom (UP.ob U A)
  iso : D.Arr
  iso_on : (Sheet.Arr.On iso (F.ob (UP.ob U A)) B)
  isIso : iso.Iso
variable {F : (UP U C).Map D} {A : ∀ i, (C i).Ob} {B : D.Ob}

def Bind.link (b : F.Bind A B) : F.UPLink := { b with src := A, tgt := B }

@[simp] lemma Bind.src_link (b : F.Bind A B) : b.link.src = A := rfl

@[simp] lemma Bind.tgt_link (b : F.Bind A B) : b.link.tgt = B := rfl

def UPLink.bind (l : F.UPLink) : F.Bind l.src l.tgt := { l with }

@[simp] lemma UPLink.link_bind (l : F.UPLink) : l.bind.link = l := rfl

def Bind.mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) : F.Bind A B := by
  subst A B; exact l.bind

@[simp] lemma Bind.link_mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) :
    (Bind.mk' l ha hb).link = l := by
  subst A B; rfl

lemma Bind.ext {b b' : F.Bind A B} (e : b.link = b'.link) : b = b' := by
  rcases b; rcases b'; simp only [Bind.link] at e; cases e; rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.UP.Square.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

structure Square (φ : κ → ι)
    (F : (UP U C).Map D) (G : (UP V C').Map D')
    (S : ∀ i, (C (φ i)).Map (C' i)) (T : D.Map D') where
  tendsto : Filter.Tendsto φ V U
  bind (l : F.UPLink) : G.Bind (fun i => (S i).ob (l.src (φ i))) (T.ob l.tgt)
  natural {l m : F.UPLink} {f g} : l.Arr m f g →
    (bind l).link.Arr (bind m).link (fun i => (S i).arr (f (φ i))) (T.arr g)
namespace Square
variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

def send (l : F.UPLink) : G.UPLink := (q.bind l).link

@[simp] lemma src_send (l : F.UPLink) :
    (q.send l).src = fun i => (S i).ob (l.src (φ i)) := rfl

@[simp] lemma tgt_send (l : F.UPLink) :
    (q.send l).tgt = T.ob l.tgt := rfl

lemma arr {l m : F.UPLink} {f g} (h : l.Arr m f g) :
    (q.send l).Arr (q.send m) (fun i => (S i).arr (f (φ i))) (T.arr g) :=
  q.natural h

lemma ext {q q' : Square φ F G S T} (e : ∀ l, q.send l = q'.send l) : q = q' := by
  have h : q.bind = q'.bind := funext fun _ => Map.Bind.ext (e _)
  rcases q; rcases q'; cases h; rfl
end Square
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.UP.SquareBasic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.Square
open Filter Map.UPLink
variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}
variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

theorem reflect_arr [T.Total] [T.Faithful] {l m : F.UPLink} {f g}
    (hs : ∀ᶠ i in U, (Sheet.Arr.On (f i) (l.src i) (m.src i))) (ht : (Sheet.Arr.On g l.tgt m.tgt))
    (h : (q.send l).Arr (q.send m) (fun i => (S i).arr (f (φ i))) (T.arr g)) :
    l.Arr m f g :=
  ⟨hs, Map.Faithful.inj (by exact Arr.par_iff.mpr ⟨Eq.trans (Map.UPLink.src_arr l m f) (Eq.symm (Arr.on_iff.mp ht).left), Eq.trans (Map.UPLink.tgt_arr l m f) (Eq.symm (Arr.on_iff.mp ht).right)⟩) (by exact Map.dom_all T (l.arr m f).src) (by exact Map.dom_all T (l.arr m f).tgt)
    ((q.arr (show l.Arr m f _ from ⟨hs, rfl⟩)).unique h)⟩
section
variable [∀ i, (S i).StrictAdd] [T.StrictAdd]

@[simp] theorem send_zero : q.send 0 = 0 :=
  eq_zero (funext fun i => (S i).ob_zero) T.ob_zero

@[simp] theorem send_plus [∀ i, (S i).Total] [T.Total] (l m : F.UPLink) :
    q.send (l.plus m) = (q.send l).plus (q.send m) := by
  refine eq_plus (funext fun i => (S i).ob_plusT ..) ?_ ?_
  · simpa only [Map.arr_fstT] using! q.arr (Map.UPLink.Arr.fst l m)
  · simpa only [Map.arr_sndT] using! q.arr (Map.UPLink.Arr.snd l m)
end
variable [∀ i, (S i).Total]
variable {l m : F.UPLink}

theorem cmp_send (h : ∀ᶠ i in U, l.src i = m.src i) :
    (q.send l).cmp (q.send m) = T.arr (l.cmp m) := by
  refine (arr_cmp ?_).unique ?_
  · exact (q.tendsto.eventually h).mono fun i hi => congrArg (S i).ob hi
  · simpa only [Map.arr_idT] using! q.arr (arr_cmp h)

theorem injective_on [T.Total] [T.Faithful] (hs : l.src = m.src)
    (ht : l.tgt = m.tgt) (e : q.send l = q.send m) : l = m := by
  refine eq_of_cmp hs ?_
  have a : T.arr (l.cmp m) = T.arr l.tgt.id := by
    rw [← q.cmp_send (Eventually.of_forall (congrFun hs)), ← e, cmp_self, T.arr_idT]
    rfl
  exact Map.Faithful.inj (by exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (src_cmp l m) ht) (Eq.symm (Eq.trans (Ob.src_id l.tgt) ht)), Eq.trans (tgt_cmp l m) (Eq.symm (Eq.trans (Ob.tgt_id l.tgt) ht))⟩) (by exact Map.dom_all T (l.cmp m).src) (by exact Map.dom_all T (l.cmp m).tgt) a
variable [T.Total] [∀ i, (S i).PP] [T.PP]
variable [F.Total] [F.PP] [G.PP] [∀ i, (C i).Reg] [D.Reg]

theorem cut {A b} (h : l.Cut A b) :
    (q.send l).Cut (fun i => (S i).cut (A (φ i))) (T.cut b) := by
  have d := (q.arr (Map.UPLink.Arr.incl l A)).im
  rw [← T.cut_imT, Ob.im_incl (l.cut_le_full A), h.eq] at d
  refine d.congr ((q.tendsto.eventually h.host).mono fun i hi => ?_)
  rw [← (S i).cut_imT, Ob.im_incl hi]

theorem cut_send (l : F.UPLink) {A}
    (h : ∀ᶠ i in U, A i ≤ (l.src i).full) :
    (q.send l).cut (fun i => (S i).cut (A (φ i))) = T.cut (l.cut A) :=
  (q.cut (l.cut_self h)).eq
variable [G.Total]

theorem send_sub [∀ i, (C' i).Reg] [D'.Reg]
    [∀ i, (S i).StrictSub] [T.StrictSub] (l : F.UPLink) {A}
    (h : ∀ i, A i ≤ (l.src i).full) :
    q.send (l.sub A) = (q.send l).sub (fun i => (S i).cut (A (φ i))) := by
  refine eq_sub (funext fun i => (S i).ob_subT (h _)) ?_
  rw [q.cut_send l (Eventually.of_forall h)]
  have e := q.arr (Map.UPLink.Arr.incl l A)
  rw [T.arr_inclT (l.cut_le_full A)] at e
  exact e.congr (Eventually.of_forall fun i => (S i).arr_inclT (h _))

theorem send_quot [∀ i, (C i).Coker] [D.Coker] [∀ i, (C' i).Coker] [D'.Coker]
    [∀ i, (S i).StrictQuot] [T.StrictQuot] (l : F.UPLink) {A}
    (h : ∀ i, A i ≤ (l.src i).full) :
    q.send (l.quot A) = (q.send l).quot (fun i => (S i).cut (A (φ i))) := by
  refine eq_quot (funext fun i => (S i).ob_quotT (h _)) ?_
  rw [q.cut_send l (Eventually.of_forall h)]
  have e := q.arr (Map.UPLink.Arr.proj l A)
  rw [T.arr_projT (l.cut_le_full A)] at e
  exact e.congr (Eventually.of_forall fun i => (S i).arr_projT (h _))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP.Square
end
end
end

-- C03.Limit.NeutralSquare.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
open Sheet.Map.UPLink
variable [∀ i, (W i).Core] [V.Core] [L.BundleLaws]

variable (L) in
def nSquare :
    UP.Square (fun i => i) L.neutral L.g (fun i => Coh.νη (W i)) V.νη where
  tendsto := tendsto_id
  bind l := {
    fits := l.fits.ob (fun i => Coh.νη (W i))
    dom := L.g.dom_all _
    iso := V.νη.arr l.iso
    iso_on := by simpa only [neutral_ob, UP.map_ob (fun i => Coh.νη (W i)) l.fits] using V.νη.arr_on l.iso_on
    isIso := V.νη.iso_arrT l.isIso }
  natural {l m f g} h := by
    refine arr_of_square (h.host.mono fun i hi => ((fun i => Coh.νη (W i)) i).arr_on hi)
      (V.νη.arr_on h.on).src ?_
    have := congrArg V.νη.arr h.square
    rw [V.νη.arr_compT (l.iso_on.tgt.trans h.on.src.symm),
      V.νη.arr_compT ((L.neutral.arr_on h.up_on).tgt.trans m.iso_on.src.symm), neutral_arr, UP.map_arr (fun i => Coh.νη (W i)) h.fits] at this
    exact this
variable (l m : L.neutral.UPLink)

theorem iso_nSquare : (L.nSquare.send l).iso = V.νη.arr l.iso := rfl

variable (L) in
@[simp] theorem nSquare_one : L.nSquare.send 1 = 1 :=
  Sheet.Map.UPLink.ext (funext fun i => ((fun i => Coh.νη (W i)) i).ob_one) L.neutral_unit

@[simp] theorem nSquare_mul :
    L.nSquare.send (l * m) = L.nSquare.send l * L.nSquare.send m := by
  refine Sheet.Map.UPLink.ext (funext fun i => ((fun i => Coh.νη (W i)) i).ob_mulT ..) ?_
  rw [iso_nSquare, ← iso_toLink, ← iso_toLink, toLink_mul, toLink_mul,
    Sheet.Map.Link.iso_mul, Sheet.Map.Link.iso_mul]
  (focus (rewrite [V.νη.arr_compT, V.νη.arr_mulT, neutral_split]; rotate_left; exact Eq.trans (Eq.trans (Map.tgt_split L.neutral l.toLink.src m.toLink.src) (Eq.trans (congrArg (fun x => L.neutral.5 x * L.neutral.ob m.toLink.src) (src_toLink l)) (congrArg (fun x => L.neutral.5 (UP.ob U l.src) * L.neutral.5 x) (src_toLink m)))) (Eq.symm (Eq.trans (Arr.src_mul l.toLink.iso m.toLink.iso) (Eq.trans (congrArg (fun x => x * m.toLink.iso.src) (Eq.trans (Map.Link.src_iso l.toLink) (congrArg (fun x => L.neutral.5 x) (src_toLink l)))) (congrArg (fun x => L.neutral.5 (UP.ob U l.src) * x) (Eq.trans (Map.Link.src_iso m.toLink) (congrArg (fun x => L.neutral.5 x) (src_toLink m))))))); try with_reducible rfl))
  simp only [src_toLink, UP.map_ob (fun i => Coh.νη (W i)) l.fits, UP.map_ob (fun i => Coh.νη (W i)) m.fits]
  rfl
variable (L)

def ofNeutral (l : L.neutral.UPLink) : L.BLink where
  src i := (l.src i).widen
  tgt := l.tgt.widen
  g := L.nSquare.send l
  pass := by
    let d := L.mkBLink (L.passLaw.typed (L.pass_neutral l.fits)).1
      (L.nSquare.send l) (.of_forall fun _ => rfl)
    have i : V.Isom (L.neutral.ob (UP.ob U l.src)).widen l.tgt.widen d.g.iso :=
      V.isom (V.bundle_widen _) (V.NIncl.arr_on l.iso_on)
        (V.NIncl.iso_arrT l.isIso) rfl
    rw [← i.transport_eq, (L.isom_neutral l.fits d (.of_forall fun _ => rfl)).transport_eq]
    exact d.pass
variable {L}

@[simp] theorem src_ofNeutral : (L.ofNeutral l).src = fun i => (l.src i).widen := rfl

@[simp] theorem tgt_ofNeutral : (L.ofNeutral l).tgt = l.tgt.widen := rfl

@[simp] theorem g_ofNeutral : (L.ofNeutral l).g = L.nSquare.send l := rfl

variable (L) in
@[simp] theorem ofNeutral_one : L.ofNeutral 1 = 1 :=
  BLink.ext rfl rfl L.nSquare_one

@[simp] theorem ofNeutral_mul :
    L.ofNeutral (l * m) = L.ofNeutral l * L.ofNeutral m :=
  BLink.ext rfl rfl (nSquare_mul l m)

variable (L) in
@[simp] theorem ofNeutral_zero : L.ofNeutral 0 = 0 :=
  BLink.ext rfl rfl L.nSquare.send_zero

@[simp] theorem ofNeutral_plus :
    L.ofNeutral (l.plus m) = (L.ofNeutral l).plus (L.ofNeutral m) :=
  BLink.ext rfl rfl (L.nSquare.send_plus l m)

theorem ofNeutral_injective : Function.Injective L.ofNeutral := by
  intro l m h
  apply L.nSquare.injective_on _ _ (congrArg BLink.g h)
  · exact funext fun _ => Ob.widen_injective (congrFun (congrArg BLink.src h) _)
  · exact Ob.widen_injective (congrArg BLink.tgt h)

theorem ofNeutral_arr {f g} : l.Arr m f g ↔
    (L.ofNeutral l).Arr (L.ofNeutral m) (fun i => (f i).widen) g.widen := by
  refine ⟨fun h => ⟨h.host.mono (fun i hi => (W i).NIncl.arr_on hi),
    V.NIncl.arr_on h.on, L.nSquare.arr h⟩, fun k => ?_⟩
  exact L.nSquare.reflect_arr
    (k.host.mono fun _ hi => ⟨Ob.widen_injective hi.src,Ob.widen_injective hi.tgt⟩)
    ⟨Ob.widen_injective k.on.src,Ob.widen_injective k.on.tgt⟩ k.eta
variable {A : ∀ i, (W i).N.Ob} {B : V.N.Ob} {g : L.g.UPLink}

theorem exists_nBind (e : g.src = fun i => (W i).νη.ob (A i))
    (p : L.Pass (fun i => (A i).widen) g B.widen) :
    ∃ b : L.neutral.Bind A B, L.nSquare.send b.link = g := by
  have h : UP.Fits U A := (UP.fits_ob_iff (fun i => Coh.νη (W i))).mp (e ▸ g.fits)
  have iso := L.isom_neutral h ⟨_,_,_,p⟩ (.of_forall fun _ => rfl)
  obtain ⟨f,on,k⟩ := V.lift_νη (Y := B) iso.toIntegral
  have t : f.Iso := by
    rw [← V.νη.iso_arr_iffT, k]
    exact g.isIso
  exact ⟨⟨h,L.neutral.dom_all _,f,on,t⟩, Sheet.Map.UPLink.ext e.symm k⟩

theorem exists_nBind_iff :
    (∃ b : L.neutral.Bind A B, L.nSquare.send b.link = g) ↔
      g.src = (fun i => (W i).νη.ob (A i)) ∧ L.Pass (fun i => (A i).widen) g B.widen :=
  ⟨fun ⟨b,e⟩ => e ▸ ⟨rfl,(L.ofNeutral b.link).pass⟩,
    fun ⟨e,p⟩ => exists_nBind e p⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Slope.NarrowTarget.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr Cut
variable {C D : Sheet} [D.Ab] (F : C.Map D)
    {P : D.Ob → Prop} [Wide P] (h : ∀ X, P (F.ob X))

def narrowTarget : C.Map (D.narrow P) where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (F.ob X).narrow (h X)
  arr f := (F.arr f).narrow (by rw [src_arr]; exact h _) (by rw [tgt_arr]; exact h _)
  src_arr f := Ob.widen_injective (F.src_arr f)
  tgt_arr f := Ob.widen_injective (F.tgt_arr f)
  arr_id' X d := Arr.widen_injective (F.arr_id' X d)
  arr_add' f g p d e := Arr.widen_injective (F.arr_add' f g p d e)
  arr_comp' f g t d e k := Arr.widen_injective (F.arr_comp' f g t d e k)

@[simp] theorem widen_ob_narrowTarget (X) :
    ((F.narrowTarget h).ob X).widen = F.ob X := rfl

@[simp] theorem widen_arr_narrowTarget (f) :
    ((F.narrowTarget h).arr f).widen = F.arr f := rfl

instance portNarrowStrictAdd [F.StrictAdd] : (F.narrowTarget h).StrictAdd where
  zero := Ob.widen_injective (StrictAdd.zero (F := F))
  fst X Y d e := Arr.widen_injective (StrictAdd.fst (F := F) X Y d e)
  snd X Y d e := Arr.widen_injective (StrictAdd.snd (F := F) X Y d e)
section
variable [F.Total]

instance portNarrowTotal : (F.narrowTarget h).Total := ⟨fun X => Total.all (F := F) X⟩
variable [C.Reg] [F.PP]

include h in
theorem narrow_cut (U : C.Cut) : (F.cut U).Narrow P := by
  induction U using Cut.induction_sup with
  | sup _ _ hu hv => rw [cut_sup]; exact hu.sup hv
  | single X U u =>
    (focus (rewrite [← Ob.im_incl u, cut_im]; rotate_left; exact dom_all F (X.incl U).src; exact dom_all F (X.incl U).tgt; try with_reducible rfl))
    exact narrow_im _ (by rw [src_arr]; exact h _) (by rw [tgt_arr]; exact h _)

instance portNarrowPP : (F.narrowTarget h).PP where
  cut U := (F.cut U).narrow (F.narrow_cut h U)
  bot := Cut.widen_injective F.cut_bot
  sup U V := Cut.widen_injective (F.cut_sup U V)
  full X d := Cut.widen_injective (F.cut_full (X := X) d)
  inf _ _ _ d u v := Cut.widen_injective (F.cut_inf d u v)
  map f U d e u := Cut.widen_injective (PP.map (F := F) f U d e u)
  comap f U d e u := Cut.widen_injective (PP.comap (F := F) f U d e u)

@[simp] theorem widen_cut_narrowTarget (U) :
    ((F.narrowTarget h).cut U).widen = F.cut U := rfl

instance portNarrowStrictSub [F.StrictSub] : (F.narrowTarget h).StrictSub where
  incl X U d e u := Arr.widen_injective (StrictSub.incl (F := F) X U d e u)

instance portNarrowStrictQuot [C.Coker] [F.StrictQuot] : (F.narrowTarget h).StrictQuot where
  proj X U d e u := Arr.widen_injective (StrictQuot.proj (F := F) X U d e u)

instance portNarrowReflects [F.Reflects] : (F.narrowTarget h).Reflects where
  le_of d _ _ u v e := Reflects.le_of (F := F) d u v e
end
variable [C.Tensor] [D.Tensor] [WideTensor P]
section
variable [F.Sym]

instance portNarrowSym : (F.narrowTarget h).Sym where
  dom_one := F.splits.dom_one
  dom_mul := F.splits.dom_mul
  unit := F.splits.unit.narrow (by rw [F.splits.unit_on.src]; exact h _)
    (by rw [F.splits.unit_on.tgt]; exact WideTensor.one)
  split X Y := (F.splits.split X Y).narrow (by rw [(F.splits.split_on X Y).src]; exact h _)
    (by rw [(F.splits.split_on X Y).tgt]; exact WideTensor.mul (h _) (h _))
  unit_on := widen_on.mp F.splits.unit_on
  split_on X Y := widen_on.mp (F.splits.split_on X Y)
  unit_iso := widen_iso.mp F.splits.unit_iso
  split_iso X Y d e := widen_iso.mp (F.splits.split_iso X Y d e)
  split_one_mul X d := Arr.widen_injective (F.splits.split_one_mul X d)
  split_mul_one X d := Arr.widen_injective (F.splits.split_mul_one X d)
  split_assoc X Y Z d e k := Arr.widen_injective (F.splits.split_assoc X Y Z d e k)
  natural f g d e k l := Arr.widen_injective (Sym.natural (F := F) f g d e k l)
  swap X Y d e := Arr.widen_injective (Sym.swap (F := F) X Y d e)

@[simp] theorem widen_unit_narrowTarget : (F.narrowTarget h).unit.widen = F.unit := rfl

@[simp] theorem widen_split_narrowTarget (X Y) :
    ((F.narrowTarget h).split X Y).widen = F.split X Y := rfl

instance [F.StrictMul] : (F.narrowTarget h).StrictMul where
  unit_one := Arr.widen_injective (StrictMul.unit_one (F := F))
  split_id X Y d e := Arr.widen_injective (StrictMul.split_id (F := F) X Y d e)
end
variable [C.Tag] [D.Tag] [WideTag P]

instance [F.StrictTag] : (F.narrowTarget h).StrictTag where
  enter X r d := Arr.widen_injective (StrictTag.enter (F := F) X r d)

instance portNarrowStrict [C.Ab] [F.Total] [F.PP] [F.Sym] [F.Strict] : (F.narrowTarget h).Strict where
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Linear.Tower.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
section Tower
variable (C D : Sheet) (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [C.Linear L]
variable [C.Linear K] [C.Tower K L]
variable {C D}
variable [D.Linear K] [D.Linear L] [D.Tower K L]
end Tower
section rational
variable {C : Sheet}
lemma Arr.qsmul_on (q : ℚ) (f : C.Arr) : (Sheet.Arr.On (f.qsmul q) f.src f.tgt) := by
  unfold Arr.qsmul
  split
  next h =>
    let := Classical.choice h
    change (Sheet.Arr.On ((q • f)) _ _)
    exact ⟨rfl, ((Linear.scalar q).on _).tgt⟩
  next => exact ⟨rfl, rfl⟩

@[simp] lemma Arr.src_qsmul (q : ℚ) (f : C.Arr) : (f.qsmul q).src = f.src :=
  (f.qsmul_on q).src

@[simp] lemma Arr.tgt_qsmul (q : ℚ) (f : C.Arr) : (f.qsmul q).tgt = f.tgt :=
  (f.qsmul_on q).tgt
end rational
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Slope.NarrowLinear.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} [C.Ab]

def Center.narrow (P : C.Ob → Prop) [Wide P] (s : C.Center) : (C.narrow P).Center where
  app X := (s.app X.widen).narrow
    (by rw [(s.on _).src]; exact X.widen_property)
    (by rw [(s.on _).tgt]; exact X.widen_property)
  on X := Arr.widen_on.mp (s.on X.widen)
  natural f := Arr.widen_injective (s.natural f.widen)
  stable X U h := s.stable X.widen U.widen h
variable {P : C.Ob → Prop} [Wide P]

@[simp] lemma Center.widen_narrow_app (s : C.Center) (X : (C.narrow P).Ob) :
    ((s.narrow P).app X).widen = s.app X.widen := rfl
variable {K L : Type*} [Field K] [Field L] [C.Linear K]

instance : (C.narrow P).Linear K where
  scalar a := (Linear.scalar a).narrow P
  add X a b := Arr.widen_injective (Linear.add X.widen a b)
  mul X a b := Arr.widen_injective (Linear.mul X.widen a b)
  one X := Arr.widen_injective (Linear.one (K := K) X.widen)

@[simp] lemma Ob.widen_sca (X : (C.narrow P).Ob) (a : K) :
    (X.sca a).widen = X.widen.sca a := rfl

@[simp] lemma Arr.widen_smul (a : K) (f : (C.narrow P).Arr) :
    (a • f).widen = a • f.widen := rfl

instance : (C.narrowIncl P).Linear K where
  sca _ _ _ := rfl

instance [C.Tensor] [WideTensor P] [C.Compatible K] : (C.narrow P).Compatible K where
  tensor X Y a := Arr.widen_injective (Compatible.tensor X.widen Y.widen a)

instance [Algebra K L] [C.Linear L] [C.Tower K L] : (C.narrow P).Tower K L where
  sca X a := Arr.widen_injective (Tower.sca (L := L) X.widen a)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Slope.NarrowTargetLinear.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} [D.Ab] (F : C.Map D)
    {P : D.Ob → Prop} [Wide P] (h : ∀ X, P (F.ob X))
    {K : Type*} [Field K] [C.Linear K] [D.Linear K]

instance portNarrowLinear [F.Linear K] : (F.narrowTarget h).Linear K where
  sca X a d := Arr.widen_injective (Linear.sca (F := F) X a d)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C03.Strong.N.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Strong
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V)
variable [V.Metric]

abbrev nAux : W.N.Map V.N :=
  (F.c.comp W.NIncl).narrowTarget fun A => F.neutral A.widen_property

def n : W.N.Map V.N := F.nAux

instance : F.n.Total :=
    Sheet.Map.portNarrowTotal (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.PP :=
    Sheet.Map.portNarrowPP (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.Reflects :=
    Sheet.Map.portNarrowReflects (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.StrictAdd :=
    Sheet.Map.portNarrowStrictAdd (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.StrictSub :=
    Sheet.Map.portNarrowStrictSub (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.StrictQuot :=
    Sheet.Map.portNarrowStrictQuot (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance {K : Type*} [Field K] [W.C.Linear K] [V.C.Linear K] [F.c.Linear K] :
    F.n.Linear K :=
    Sheet.Map.portNarrowLinear (K := K) (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)
section
variable [W.Metric] [W.TensorCompat] [V.TensorCompat]

instance : F.n.Sym :=
    Sheet.Map.portNarrowSym (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)

instance : F.n.Strict :=
    Sheet.Map.portNarrowStrict (F.c.comp W.NIncl) (P := V.Neutral) (fun A => F.neutral A.widen_property)
end

@[simp] theorem widen_n_ob (a) : (F.n.ob a).widen = F.c.ob a.widen := rfl

theorem νη_ob (a) : V.νη.ob (F.n.ob a) = F.g.ob (W.νη.ob a) :=
  F.eta_ob _

@[simp] theorem widen_n_arr (a) : (F.n.arr a).widen = F.c.arr a.widen := rfl

theorem νη_arr (a) : V.νη.arr (F.n.arr a) = F.g.arr (W.νη.arr a) :=
  F.eta_arr _

@[simp] theorem widen_n_cut (a) : (F.n.cut a).widen = F.c.cut a.widen := rfl

theorem νη_cut (a) : V.νη.cut (F.n.cut a) = F.g.cut (W.νη.cut a) :=
  F.eta_cut _

theorem n_nCut {A X} (h : W.Clear A X) :
    F.n.cut (W.nCut A X) = V.nCut (F.c.ob A) (F.g.cut X) := by
  rw [← Cut.widen_inj, widen_n_cut, h.widen_nCut, (F.clear h).widen_nCut, F.cut_sat h.reg]

instance : F.n.LengthPreserving :=
  .of_rk fun A _ => by rw [← V.r_widen, widen_n_ob, F.r, W.r_widen]

theorem NIncl_comp_n : V.NIncl.comp F.n = F.c.comp W.NIncl := by
  apply Sheet.Map.ext_total; intros; rfl

theorem νη_comp_n : V.νη.comp F.n = F.g.comp W.νη := by
  apply Sheet.Map.ext_total; exact F.νη_arr

@[simp] theorem id_n_ob (a) : (id V).n.ob a = a := rfl

@[simp] theorem id_n_arr (a) : (id V).n.arr a = a := rfl

@[simp] theorem id_n_cut (a) : (id V).n.cut a = a := rfl

theorem id_n : (id V).n = V.N.idMap := by
  apply Sheet.Map.ext_total; intros; rfl
variable {U : Coh} [U.Strict] [W.Metric] (F' : U.Strong W)

@[simp] theorem comp_n_ob (a) : (F.comp F').n.ob a = F.n.ob (F'.n.ob a) := rfl

@[simp] theorem comp_n_arr (a) : (F.comp F').n.arr a = F.n.arr (F'.n.arr a) := rfl

@[simp] theorem comp_n_cut (a) : (F.comp F').n.cut a = F.n.cut (F'.n.cut a) := rfl

theorem comp_n : (F.comp F').n = F.n.comp F'.n := by
  apply Sheet.Map.ext_total; intros; rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
end
end
end

-- Hub.Sat.MonIso.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {B C D E : Sheet} [B.Tensor] [C.Tensor] [D.Tensor] [E.Tensor]

structure MonIso (F G : C.Map D) [F.Sym] [G.Sym] extends F.Trans G where
  isIso : toTrans.IsIso
  monoidal : toTrans.Monoidal
namespace MonIso
variable {F G H : C.Map D} [F.Sym] [G.Sym] [H.Sym]

def trans (p : F.MonIso G) (q : G.MonIso H) : F.MonIso H :=
  ⟨_, q.isIso.comp p.isIso, q.monoidal.comp p.monoidal⟩

def symm [F.Total] (p : F.MonIso G) : G.MonIso F :=
  ⟨p.toTrans.inv p.isIso (by intros; (expose_names; exact dom_all F X)), Trans.isIso_inv _ _, p.monoidal.inv ..⟩

def pre (p : F.MonIso G) (K : B.Map C) [K.Sym] : (F.comp K).MonIso (G.comp K) :=
  ⟨_, p.isIso.pre K, p.monoidal.pre K⟩

def post (p : F.MonIso G) (K : D.Map E) [K.Sym] : (K.comp F).MonIso (K.comp G) :=
  ⟨p.toTrans.post K (p.isIso.postDom K), p.isIso.post K _, p.monoidal.post ..⟩

def ofEqStrict [F.StrictMul] [G.StrictMul] [G.Total]
    (ob : ∀ X, F.ob X = G.ob X) (arr : ∀ f, F.arr f = G.arr f) :
    F.MonIso G := by
  have t := Trans.isId_ofEq (by intros; (expose_names; exact dom_all G X)) (fun X _ ↦ ob X) (fun f _ _ ↦ arr f)
  exact ⟨_, t.isIso, t.monoidal_strict⟩

def assoc (F : D.Map E) (G : C.Map D) (H : B.Map C) [F.Sym] [G.Sym] [H.Sym] :
    ((F.comp G).comp H).MonIso (F.comp (G.comp H)) := by
  have t := Trans.isId_ofEq (fun X ↦ (assoc_dom F G H X).mp)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨_, t.isIso, t.monoidal (assoc_unit ..) (fun _ _ ↦ assoc_split F G H)⟩
end MonIso
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Limit.DiagNeutral.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V Z : Coh}
variable [∀ i, (W i).Core] [V.Core] [Z.Core]
namespace Diag
variable {L : Ultra U W V} [L.BundleLaws]
variable {F : ∀ i, Z.Strong (W i)} (D : L.Diag F)

theorem n_exists (X : Z.N.Ob) :
    ∃ b : L.neutral.Bind (fun i => (F i).n.ob X) (D.n.ob X),
      L.nSquare.send b.link = D.link (Z.νη.ob X) :=
  exists_nBind (funext fun i => ((F i).νη_ob X).symm)
    (D.blink (Z.bundle_widen X)).pass

def nlink (X : Z.N.Ob) : L.neutral.UPLink :=
  (D.n_exists X).choose.link

@[simp] theorem src_nlink (X) : (D.nlink X).src = fun i => (F i).n.ob X := rfl

@[simp] theorem tgt_nlink (X) : (D.nlink X).tgt = D.n.ob X := rfl

@[simp] theorem nSquare_nlink (X) :
    L.nSquare.send (D.nlink X) = D.link (Z.νη.ob X) :=
  (D.n_exists X).choose_spec

theorem ofNeutral_nlink (X) :
    L.ofNeutral (D.nlink X) = D.blink (Z.bundle_widen X) :=
  BLink.ext rfl rfl (D.nSquare_nlink X)

theorem nlink_arr {X Y f} (hf : (Sheet.Arr.On f X Y)) :
    (D.nlink X).Arr (D.nlink Y) (fun i => (F i).n.arr f) (D.n.arr f) := by
  rw [ofNeutral_arr, ofNeutral_nlink, ofNeutral_nlink]
  exact D.blink_arr _ _ (Z.NIncl.arr_on hf)

@[simp] theorem nlink_one : D.nlink 1 = 1 := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_one) D.n.ob_one
  simp [Z.νη.ob_one]

@[simp] theorem nlink_mul (X Y) : D.nlink (X * Y) = D.nlink X * D.nlink Y := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_mulT X Y) (D.n.ob_mulT ..)
  simp [Z.νη.ob_mulT]

theorem nlink_cut {X : Z.N.Ob} {A} (h : A ≤ X.full) :
    (D.nlink X).Cut (fun i => (F i).n.cut A) (D.n.cut A) := by
  rw [← Ob.im_incl h]
  simp only [Sheet.Map.cut_imT]
  exact (D.nlink_arr (f := X.incl A) (X := X.sub A) (Y := X) (by exact Arr.on_iff.mpr ⟨Ob.src_incl X A, Ob.tgt_incl X A⟩)).im

@[simp] theorem nlink_zero : D.nlink 0 = 0 := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_zero) D.n.ob_zero
  simp [Z.νη.ob_zero]

@[simp] theorem nlink_plus (X Y) :
    D.nlink ((Sheet.HasPlus.plus X Y)) = (D.nlink X).plus (D.nlink Y) := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_plusT X Y) (D.n.ob_plusT ..)
  simp [Z.νη.ob_plusT]

def nViaIso (K : Z.N.Map (UP U (fun i => (W i).N))) [K.Total] [K.Sym] [K.StrictMul]
    (o : ∀ X, K.ob X = UP.ob U (fun i => (F i).n.ob X))
    (a : ∀ f, K.arr f = UP.arr U (fun i => (F i).n.arr f)) :
    (L.neutral.comp K).MonIso D.n where
  dom _ := D.n.dom_all _
  app X := (D.nlink X).iso
  on X := by
    rw [Sheet.Map.comp_ob,o]
    exact (D.nlink X).iso_on
  natural' f _ _ := by
    rw [Sheet.Map.comp_arr,a]
    exact (D.nlink_arr (f := f) ⟨rfl,rfl⟩).square
  isIso X _ := (D.nlink X).isIso
  monoidal := by
    constructor
    · dsimp only
      (focus (rewrite [D.nlink_one, Sheet.Map.StrictMul.unit_one, Sheet.Map.comp_unit, Sheet.Map.StrictMul.unit_one (F := K), ← Ob.id_one, ← Ob.id_one, Sheet.Arr.id_comp, L.neutral.arr_idT, Sheet.Arr.comp_id]; rotate_left; exact Map.src_unit L.neutral; exact Eq.trans (Map.UPLink.tgt_iso 1) Map.UPLink.tgt_one; try with_reducible rfl))
      rfl
    · intro X Y _ _
      dsimp only
      have t : (D.nlink X * D.nlink Y).iso.tgt = D.n.ob X * D.n.ob Y :=
        (D.nlink X * D.nlink Y).iso_on.tgt
      (focus (rewrite [D.nlink_mul, D.n.split_idT, Sheet.Map.comp_split, K.split_idT, Sheet.Arr.id_comp t, L.neutral.arr_idT, Sheet.Arr.comp_id, o, o]; rotate_left; exact Eq.trans (Eq.trans (Map.src_split L.neutral (K.ob X) (K.ob Y)) (congrArg (fun x => L.neutral.5 x) (Eq.trans (congrArg (fun x => x * K.ob Y) (o X)) (congrArg (fun x => (UP.ob U fun i => (Strong.n (F i)).ob X) * x) (o Y))))) (Eq.symm (congrArg (fun x => L.neutral.5 x) (Eq.trans (congrArg (fun x => x * K.ob Y) (o X)) (congrArg (fun x => (UP.ob U fun i => (Strong.n (F i)).ob X) * x) (o Y))))); try with_reducible rfl))
      rw [← Sheet.Map.UPLink.iso_toLink, Sheet.Map.UPLink.toLink_mul, Sheet.Map.Link.iso_mul]
      rfl

def nIso : (L.neutral.comp ((UP.map U (fun i => (F i).n)).comp (UP.diag U Z.N))).MonIso D.n :=
  D.nViaIso _ (fun _ => UP.map_ob _ (.const ..)) (fun _ => UP.map_arr _ (.const ..))
end Diag
namespace Const
variable {L : Ultra U (fun _ => Z) V} [L.BundleLaws]

def nConstIso (D : L.Const) : (L.neutral.comp (UP.diag U Z.N)).MonIso D.n :=
  D.nViaIso _ (fun _ => rfl) (fun _ => rfl)
end Const
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- Cat.Linear.Tensor.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
universe u v
variable {C D : Sheet} [C.Tensor] [D.Tensor]

abbrev UnitEnd (C : Sheet) [C.Tensor] := (1 : C.Ob).End
namespace Arr
variable {a b : C.Arr}

theorem commute_unit (h : (Sheet.Arr.On a 1 1)) (f : C.Arr) : Commute a f :=
  commute_of_apart (by simp [h.src]) (by simp [h.tgt])

theorem mul_eq_comp_unit (h : (Sheet.Arr.On a 1 1)) (k : (Sheet.Arr.On b 1 1)) :
    a * b = (Sheet.Arr.comp a b) := by
  rw [mul_eq_comp, k.tgt, h.src, id_one, mul_one, one_mul]

theorem unit_natural (h : (Sheet.Arr.On a 1 1)) (f : C.Arr) :
    (Sheet.Arr.comp f (a * f.src.id)) = (Sheet.Arr.comp (a * f.tgt.id) f) := by
  have k := mul_eq_comp' a f
  rw [h.tgt, id_one, one_mul] at k
  rw [← k, mul_eq_comp, h.src, id_one, one_mul]
end Arr

instance : CommRing ((1 : C.Ob).Hom 1) where
  mul_comm a b := Hom.ext (by
    (focus (rewrite [Hom.arr_mul, Hom.arr_mul, ← mul_eq_comp_unit, ← mul_eq_comp_unit]; rotate_left; exact on_iff.mpr ⟨Hom.src_arr b, Hom.tgt_arr b⟩; exact on_iff.mpr ⟨Hom.src_arr a, Hom.tgt_arr a⟩; exact on_iff.mpr ⟨Hom.src_arr a, Hom.tgt_arr a⟩; exact on_iff.mpr ⟨Hom.src_arr b, Hom.tgt_arr b⟩; try with_reducible rfl))
    exact commute_unit a.on b.arr)

class UnitStable (C : Sheet) [C.Tensor] : Prop where
  stable {a : C.Arr} : ((Sheet.Arr.On a 1 1)) → ∀ (X : C.Ob) U, U ≤ X.full → (a * X.id).map U ≤ U

instance [C.Reg] : C.UnitStable where
  stable {a} h X U u := by
    have k := unit_natural h (X.incl U)
    rw [tgt_incl] at k
    simpa only [k, im_comp, im_incl u] using
      (X.incl U).im_comp_le_im (a * (X.incl U).src.id)

instance (priority := 100) [C.Rectangle] : C.UnitStable where
  stable {a} h X U u := by
    have k : a.im ≤ 1 := by rw [← full_one]; exact le_trans (im_le_full a) (Eq.mpr (congrArg (fun x => x.full ≤ full 1) (on_iff.mp h).right) (le_refl (full 1)))
    calc
      _ = (a * X.id).map ((1 : C.Ob).full * U) := by rw [full_one, one_mul]
      _ = a.im * U := by (focus (rewrite [map_mul_id, map_full]; rotate_left; exact (on_iff.mp h).left; exact Eq.mpr (congrArg (fun x => full 1 ≤ x.full) (on_iff.mp h).left) (le_refl (full 1)); exact u; try with_reducible rfl))
      _ ≤ 1 * U := mul_le_mul_left k _
      _ = U := one_mul U
section
variable [C.UnitStable]

def UnitEnd.toCenter (a : C.UnitEnd) : C.Center where
  app X := a.arr * X.id
  on X := by exact on_iff.mpr ⟨Eq.trans (src_mul a.arr X.id) (Eq.trans (Eq.trans (congrArg (fun x => x * X.id.src) (Hom.src_arr a)) (congrArg (fun x => 1 * x) (src_id X))) (one_mul X)), Eq.trans (tgt_mul a.arr X.id) (Eq.trans (Eq.trans (congrArg (fun x => x * X.id.tgt) (Hom.tgt_arr a)) (congrArg (fun x => 1 * x) (tgt_id X))) (one_mul X))⟩
  natural := unit_natural a.on
  stable := UnitStable.stable a.on

@[simp] theorem UnitEnd.app_toCenter (a : C.UnitEnd) (X) :
    a.toCenter.app X = a.arr * X.id := rfl
variable (C)

def unitCenter : C.UnitEnd →+* C.Center where
  toFun := UnitEnd.toCenter
  map_zero' := Center.ext fun _ => by simp
  map_one' := Center.ext fun _ => by simp [id_one]
  map_add' _ _ := Center.ext fun _ => by
    simp only [UnitEnd.app_toCenter, Center.add_app, Hom.arr_add]
    (focus (rewrite [add_mul_arr]; rotate_left; (expose_names; exact par_iff.mpr ⟨Eq.trans (Hom.src_arr x) (Eq.symm (Hom.src_arr x_1)), Eq.trans (Hom.tgt_arr x) (Eq.symm (Hom.tgt_arr x_1))⟩); try with_reducible rfl))
  map_mul' _ _ := Center.ext fun _ => by
    simp only [UnitEnd.app_toCenter, Center.mul_app, Hom.arr_mul]
    (focus (rewrite [comp_mul_id]; rotate_left; (expose_names; exact Eq.trans (Hom.tgt_arr x_1) (Eq.symm (Hom.src_arr x))); try with_reducible rfl))

theorem unitCenter_one (a : C.UnitEnd) : (C.unitCenter a).app 1 = a.arr := by
  change a.arr * (1 : C.Ob).id = _
  rw [id_one, mul_one]
end
variable {K : Type u} [Field K] {L : Type v} [Field L]
section
variable [C.Linear K] [C.Compatible K]

theorem Ob.sca_tensor (X Y : C.Ob) (a : K) : (X * Y).sca a = X.sca a * Y.id :=
  Compatible.tensor X Y a

theorem Ob.sca_eq (X : C.Ob) (a : K) : X.sca a = (1 : C.Ob).sca a * X.id := by
  rw [← sca_tensor, one_mul]

theorem Ob.sca_tensor' (X Y : C.Ob) (a : K) : (X * Y).sca a = X.id * Y.sca a := by
  rw [sca_tensor, X.sca_eq, Y.sca_eq, (commute_unit (sca_on ..) X.id).eq, mul_assoc]

theorem Arr.smul_eq_unit (f : C.Arr) (a : K) : a • f = (1 : C.Ob).sca a * f := by
  (focus (rewrite [mul_eq_comp, src_sca, id_one, one_mul, ← Ob.sca_eq, sca_comp]; rotate_left; exact Eq.refl f.tgt; try with_reducible rfl))

theorem Arr.smul_mul_arr (a : K) (f g : C.Arr) : (a • f) * g = a • (f * g) := by
  rw [smul_eq_unit, smul_eq_unit, mul_assoc]

theorem Arr.mul_smul_arr (f : C.Arr) (a : K) (g : C.Arr) : f * (a • g) = a • (f * g) := by
  rw [smul_eq_unit, smul_eq_unit, ← mul_assoc,
    ← (commute_unit (sca_on ..) f).eq, mul_assoc]
end
section
variable (C) [C.UnitStable]

abbrev linearOfUnit (s : K →+* C.UnitEnd) : C.Linear K :=
  Linear.ofScalar (C.unitCenter.comp s)

theorem sca_linearOfUnit (s : K →+* C.UnitEnd) (X : C.Ob) (a : K) :
    letI := C.linearOfUnit s
    X.sca a = (s a).arr * X.id := rfl

theorem sca_linearOfUnit_one (s : K →+* C.UnitEnd) (a : K) :
    letI := C.linearOfUnit s
    (1 : C.Ob).sca a = (s a).arr := C.unitCenter_one _

theorem compatible_linearOfUnit (s : K →+* C.UnitEnd) :
    letI := C.linearOfUnit s
    C.Compatible K :=
  let := C.linearOfUnit s
  ⟨fun X Y a => by rw [sca_linearOfUnit, sca_linearOfUnit, id_mul, mul_assoc]⟩
end
namespace Map
variable (F : C.Map D) [F.Sym]

def mapUnit : C.UnitEnd →+* D.UnitEnd := (1 : F.Link).mapEnd

theorem arr_mapUnit (a : C.UnitEnd) :
    (F.mapUnit a).arr = (1 : F.Link).arr 1 a.arr := rfl

variable {F} in
theorem Link.arr_unit_mul (l m : F.Link) {f : C.Arr} (t : (Sheet.Arr.On f l.src m.src)) (a : C.UnitEnd) :
    l.arr m (a.arr * f) = (F.mapUnit a).arr * l.arr m f := by
  (focus (rewrite [arr_mapUnit, ← Link.arr_mul, one_mul, one_mul]; rotate_left; exact on_iff.mpr ⟨Eq.trans (Hom.src_arr a) (Eq.symm (src_one F)), Eq.trans (Hom.tgt_arr a) (Eq.symm (src_one F))⟩; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; try with_reducible rfl))

theorem arr_unit_mul {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) (a : C.UnitEnd) :
    F.arr (a.arr * f) = (F.mapUnit a).arr * F.arr f := by
  have h := (F.link f.src).arr_unit_mul (F.link f.tgt) (f := f) (by exact on_iff.mpr ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩) a
  (focus (rewrite [link_arr, link_arr] at h; rotate_left; exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩; exact d; exact e; exact on_iff.mpr ⟨Eq.trans (src_mul a.arr f) (Eq.trans (congrArg (fun x => x * f.src) (Hom.src_arr a)) (one_mul f.src)), Eq.trans (tgt_mul a.arr f) (Eq.trans (congrArg (fun x => x * f.tgt) (Hom.tgt_arr a)) (one_mul f.tgt))⟩; exact d; exact e; try with_reducible rfl))
  exact h

theorem arr_unitCenter [C.UnitStable] [D.UnitStable] {X : C.Ob} (d : F.Dom X) (a : C.UnitEnd) :
    F.arr ((C.unitCenter a).app X) = (D.unitCenter (F.mapUnit a)).app (F.ob X) := by
  change F.arr (a.arr * X.id) = (F.mapUnit a).arr * (F.ob X).id
  (focus (rewrite [arr_unit_mul, arr_id]; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id X)) d; try with_reducible rfl))
section
variable [C.Linear K] [C.Compatible K]

theorem arr_sca_unit {X : C.Ob} (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.mapUnit (algebraMap K C.UnitEnd a)).arr * (F.ob X).id := by
  rw [Ob.sca_eq]
  change F.arr ((algebraMap K C.UnitEnd a).arr * X.id) = _
  (focus (rewrite [arr_unit_mul, arr_id]; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id X)) d; try with_reducible rfl))

theorem semiLinear_iff_unit [D.Linear L] [D.Compatible L] (σ : K →+* L) :
    F.SemiLinear σ ↔
      ∀ a : K, F.mapUnit (algebraMap K C.UnitEnd a) = algebraMap L D.UnitEnd (σ a) := by
  constructor
  · intro h a
    exact Hom.ext (h.link_sca 1 a)
  · intro h X d a
    rw [F.arr_sca_unit d, h, Hom.arr_algebraMap, ← Ob.sca_eq]

theorem linear_iff_unit [D.Linear K] [D.Compatible K] :
    F.Linear K ↔ ∀ a : K, F.mapUnit (algebraMap K C.UnitEnd a) = algebraMap K D.UnitEnd a :=
  F.linear_iff.trans (F.semiLinear_iff_unit _)
variable [D.UnitStable] (K)

abbrev pushLinear : D.Linear K :=
  D.linearOfUnit (F.mapUnit.comp (algebraMap K C.UnitEnd))

omit [C.Compatible K] in
theorem compatible_push :
    letI := F.pushLinear K
    D.Compatible K := D.compatible_linearOfUnit _

theorem linear_push :
    letI := F.pushLinear K
    F.Linear K := by
  let := F.pushLinear K
  exact ⟨fun _ d a => F.arr_sca_unit d a⟩
end

include F in
theorem reflect_compatible [C.Linear K] [D.Linear K] [F.Linear K]
    [F.Total] [F.Faithful] [D.Compatible K] : C.Compatible K where
  tensor X Y a := by
    (focus (rewrite [← Link.arr_inj (F.link X * F.link Y) (F.link X * F.link Y), Link.arr_sca_of, Link.arr_mul, Link.arr_sca_of, Link.arr_id_of, Link.tgt_mul, sca_tensor]; rotate_left; exact Eq.symm (src_link F (dom_all F Y)); exact Eq.symm (src_link F (dom_all F X)); exact on_iff.mpr ⟨Eq.trans (src_sca X a) (Eq.symm (src_link F (dom_all F X))), Eq.trans (tgt_sca X a) (Eq.symm (src_link F (dom_all F X)))⟩; exact on_iff.mpr ⟨Eq.trans (src_id Y) (Eq.symm (src_link F (dom_all F Y))), Eq.trans (tgt_id Y) (Eq.symm (src_link F (dom_all F Y)))⟩; exact Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))); exact on_iff.mpr ⟨Eq.trans (src_sca (X * Y) a) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (tgt_sca (X * Y) a) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (X.sca a) Y.id) (Eq.trans (congrArg (fun x => x * Y.id.src) (src_sca X a)) (congrArg (fun x => X * x) (src_id Y)))) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y)))))), Eq.trans (Eq.trans (tgt_mul (X.sca a) Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) (tgt_sca X a)) (congrArg (fun x => X * x) (tgt_id Y)))) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * (link F Y).src) (src_link F (dom_all F X))) (congrArg (fun x => X * x) (src_link F (dom_all F Y))))))⟩; try with_reducible rfl))

variable (K) in
theorem compatible_pull [F.PP] [F.Total] [F.Reflects] [F.Full]
    [D.Linear K] [D.Compatible K] :
    letI := F.pullLinear K
    C.Compatible K := by
  let := F.pullLinear K
  let : F.Linear K := F.linear_pull K
  exact F.reflect_compatible
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Linear.TensorComp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C D E : Sheet}
variable {K L : Type*} [Field K] [Field L]
namespace Map
variable (F : C.Map D) [C.Linear K] [D.Linear K] [F.Linear K]

theorem arr_scaT [F.Total] (X : C.Ob) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca a := F.arr_sca (by exact dom_all F X) a

theorem arr_smulT [F.Total] (a : K) (f : C.Arr) :
    F.arr (a • f) = a • F.arr f := F.arr_smul a (by exact dom_all F f.src) (by exact dom_all F f.tgt)

theorem arr_sca_one [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] (a : K) :
    F.arr ((1 : C.Ob).sca a) = (1 : D.Ob).sca a := by
  (focus (rewrite [arr_sca, ob_one]; rotate_left; exact dom_one F; try with_reducible rfl))
end Map
variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem Tower.of_unit [Algebra K L]
    [C.Linear K] [C.Linear L] [C.Compatible K] [C.Compatible L]
    (h : ∀ a : K, (1 : C.Ob).sca (algebraMap K L a) = (1 : C.Ob).sca a) :
    C.Tower K L where
  sca X a := by rw [X.sca_eq, h, ← X.sca_eq]
namespace Map
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

theorem mapUnit_arr_comp (a : C.UnitEnd) :
    (Sheet.Arr.comp ((F.mapUnit a).arr) F.unit) = (Sheet.Arr.comp F.unit (F.arr a.arr)) :=
  Link.arr_iso 1 1 a.on.src

theorem mapUnit_comp (a : C.UnitEnd) :
    (G.comp F).mapUnit a = G.mapUnit (F.mapUnit a) := by
  have d := (G.comp F).dom_one
  have : G.Dom (F.ob 1) := d.2
  apply Hom.ext
  rw [arr_mapUnit]
  apply Link.arr_eq _ _ (by exact Eq.trans (Hom.src_arr a) (Eq.symm (Link.src_one (comp G F)))) (by exact Eq.trans (Hom.src_arr ((mapUnit G) ((mapUnit F) a))) (Eq.symm (Link.tgt_one (comp G F))))
  (focus (rewrite [Link.iso_one, comp_unit, ← comp_assoc, mapUnit_arr_comp, comp_assoc, ← G.arr_comp, F.mapUnit_arr_comp, G.arr_comp, comp_arr, comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (F.tgt_arr a.arr) (congrArg (fun x => F.5 x) (Hom.tgt_arr a))) (Eq.symm (src_unit F)); exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.src_arr a.arr) (congrArg (fun x => F.5 x) (Hom.src_arr a)))) this; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.tgt_arr a.arr) (congrArg (fun x => F.5 x) (Hom.tgt_arr a)))) this; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_unit F)) (dom_one G); exact Eq.trans (tgt_unit F) (Eq.symm (Hom.src_arr ((mapUnit F) a))); exact Eq.mpr (congrArg (fun x => G.1 x) (src_unit F)) this; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_unit F)) (dom_one G); exact Eq.mpr (congrArg (fun x => G.1 x) (Hom.tgt_arr ((mapUnit F) a))) (dom_one G); try with_reducible rfl))

theorem arr_mapUnit_strict [F.StrictMul] (a : C.UnitEnd) :
    (F.mapUnit a).arr = F.arr a.arr := by
  have h := F.mapUnit_arr_comp a
  (focus (rewrite [unit_eq_one, comp_one, one_comp] at h; rotate_left; exact Eq.trans (F.tgt_arr a.arr) (Eq.trans (congrArg (fun x => F.5 x) (Hom.tgt_arr a)) (ob_one F)); exact Hom.src_arr ((mapUnit F) a); try with_reducible rfl))
  exact h
variable [C.Linear K] [D.Linear K] [E.Linear K]
  [C.Compatible K] [D.Compatible K] [E.Compatible K]

theorem linear_comp_iff_left [F.Linear K] :
    (G.comp F).Linear K ↔ G.Linear K := by
  rw [linear_iff_unit, linear_iff_unit]
  simp_rw [mapUnit_comp, (F.linear_iff_unit (K := K)).mp (by infer_instance)]

theorem linear_iff_unit_strict [F.StrictMul] :
    F.Linear K ↔ ∀ a : K, F.arr ((1 : C.Ob).sca a) = (1 : D.Ob).sca a := by
  rw [linear_iff_unit]
  exact forall_congr' fun a => by
    constructor
    · intro h
      simpa only [arr_mapUnit_strict, Hom.arr_algebraMap] using congrArg Hom.arr h
    · intro h
      exact Hom.ext (by rw [arr_mapUnit_strict]; exact h)
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end
