import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A05AccessWinFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A06aMaskRegularFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A06bMaskRegularFullFixed

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math ShaFiniteness, Exact, Laminate, MaskCal,
Fee/Monotone and Fee/Proportion, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Uses the restriction, charged price and approximation arguments from
FR04d, OpsFeeCredit, OpsSpinAndGrading and OpsGoodView. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Stage Stage.Obj Filter Topology WC
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

section
variable (B : S.tape.Hist)
theorem fee_telescope (P : S.tape.Cut → Prop) (hP : ∀ a, P (S.tape.hn B a))
    (f : S.tape.Cut → ℝ) (c : ℝ)
    (h : ∀ a b x y, S.tape.Opt B a x → S.tape.Opt B b y → P x → P y → x ≤ y → a ≤ b →
      f x - f y ≤ c * (b-a) * (len y - len x))
    {a b x y} (ox : S.tape.Opt B a x) (oy : S.tape.Opt B b y)
    (px : P x) (py : P y) (le : x ≤ y) (ab : a ≤ b) : f x ≤ f y := by
  have aux (n : ℕ) : f x - f y ≤ c * (b-a) * (len y - len x) / 2^n := by
    induction n generalizing a b x y with
    | zero => simpa using h a b x y ox oy px py le ab
    | succ n ih =>
      rcases ab.eq_or_lt with rfl|lt
      · simpa using h a a x y ox oy px py le ab
      have hz : S.tape.Opt B ((a+b)/2) (S.tape.hn B ((a+b)/2)) :=
        tape_opt_hn S.tape S.tape_valid B _
      have l : a < (a+b)/2 := by linarith
      have r : (a+b)/2 < b := by linarith
      have lg := tape_opt_mono S.tape S.tape_valid ox hz l
      have rg := tape_opt_mono S.tape S.tape_valid hz oy r
      rw [pow_succ]
      linear_combination ih ox hz px (hP _) lg l.le + ih hz oy (hP _) py rg r.le
  exact sub_nonpos.mp (ge_of_tendsto'
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) aux)


end

theorem feePriceShift {B : S.tape.Hist} (h : FoldedValidFull S B)
    (s : S.menu) {X : S.tape.Cut} (hx : S.Good X) (b : ℝ)
    (hg : (scCharged S.toSquareFull S.view B s (b + s.val.width)).Good (S.view s X)) :
    (scCharged S.toSquareFull S.view B s (b + s.val.width)).price (S.view s X) =
      (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s X) +
        b * (s.val.nu * len X) := by
  have h0 := (sc_good_charged _ _ _ _ _).mp hg
  have h1 : (scCharged S.toSquareFull S.view B s s.val.width).Good (S.view s X) :=
    (sc_good_charged _ _ _ _ _).mpr h0
  have ht : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hr : s.val.rate * len (S.view s X) = s.val.nu * len X := by
    rw [feeLenView S s hx, ← mul_assoc, Stamp.rate, div_mul_cancel₀ _ ht.ne']
  apply Bundle.price_eq
  rw [WithBot.coe_add, ← h1.price, ← hr, add_comm b s.val.width]
  exact FeeWidth.modifiedDeg (feeCurrent S B h).core s hx s.val.width b
    (scBases S.toSquareFull S.view B s) (scBases_fin S.toSquareFull S.view B s)

private theorem modifiedPriceEq {V : Type} {wt : V → ℝ} {W : WC wt}
    {A B : W.Bundle} (he : A = B) {X : A.obj.Cut} {Y : B.obj.Cut} (h : HEq X Y) :
    A.price X = B.price Y := by
  subst B
  cases eq_of_heq h
  rfl

theorem feePriceEq (B : S.tape.Hist) (s : S.menu) (X : S.tape.Cut) :
    (chargedWithFull S B s s.val.width).price (S.view s X) =
      (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s X) := by
  exact modifiedPriceEq (charged_eq S B s _) HEq.rfl

theorem feeMonoOrdinary (hfull : ∀ s : S.menu, PlateFullFixed D (S.slot s))
    {B : S.tape.Hist} (h : FoldedValidFull S B)
    {a b : ℝ} {X Y : S.tape.Cut} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b) (s : S.menu) :
    potFull S B s none X ≤ potFull S B s none Y := by
  have hP : ∀ t, S.Fine (S.tape.hn B t) := fun t =>
    ⟨S.tie.good_hn h.active (fun m hm => (h.fine m hm).good) t,
      (tape_opt_hn S.tape S.tape_valid B t).1⟩
  simp only [potFull, feePriceEq]
  refine fee_telescope S B S.Fine hP
    (fun Z => (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s Z) -
      s.val.nu * S.tape.deg B Z) s.val.nu ?_ ox oy hx hy le ab
  intro a b x y ox oy px py le ab
  have qx := feeQuoteOpt S hfull h px ox s (add_le_add_left ab s.val.width)
  have qy := feeQuoteOpt S hfull h py oy s le_rfl
  have hv : S.view s x ≤ S.view s y := gap_eq_zero.mp (by
    rw [feeGapView S s px.good py.good, gap_eq_zero.mpr le, mul_zero])
  have q := qy.le hv qx.good
  rw [feePriceShift S h s px.good b qx.good, feePriceShift S h s py.good b qy.good,
    zero_mul, sub_zero] at q
  have ho : S.tape.deg B y + a * len y ≤ S.tape.deg B x + a * len x :=
    ((S.tape_valid.delay_good B).bound py.small a).trans_eq ox.2.symm
  have hn : 0 < s.val.nu := mul_pos s.val.t_pos s.val.toBand.mu_pos
  linear_combination q + mul_le_mul_of_nonneg_left ho hn.le


theorem fineBot : S.Fine ⊥ := ⟨S.tie.bot, tape_small_bot _ S.tape_valid⟩
theorem fineTop : S.Fine ⊤ := ⟨S.tie.top, tape_small_top _ S.tape_valid⟩

lemma optBot (B : S.tape.Hist) : S.tape.Opt B 0 ⊥ := by
  refine ⟨(fineBot S).small, le_antisymm (tape_le_len_sol _ S.tape_valid B (fineBot S).small 0) ?_⟩
  rw [Conjectures.Bsd.PriceFixed.Tp.deg_bot' _ S.tape_valid, zero_mul, add_zero]
  refine (len_mono (show S.tape.sol B 0 ≤ (⊤ : (S.V 0).obj.Cut) from le_top)).trans ?_
  rw [Obj.len_top, S.V_vol]
  simp

theorem feeViewLower (hfull : ∀ t : S.menu, PlateFullFixed D (S.slot t)) (s : S.menu)
    {X : S.tape.Cut} (hx : S.Fine X) :
    ↑(s.val.nu * (2 * S.tape.deg [] X)) ≤
      ((S.slot s).can s.val.width).deg (S.view s X) := by
  let r := s.val.nu * (2 * S.tape.deg [] X)
  let L := (S.slot s).can s.val.width
  have he : X ∈ closure {Y : S.tape.Cut | S.Good Y ∧ ↑r ≤ L.deg (S.view s Y)} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨B,a,Y,h,hy,oy,ha,hl,hd⟩ := feePriceApprox S hx ε hε
    refine ⟨Y, ⟨hy.good, ?_⟩, (dist_comm ..).trans_lt hd⟩
    have hbot : S.Fine ⊥ := ⟨S.tie.bot, (optBot S B).1⟩
    have k := feeMonoOrdinary S hfull h hbot (optBot S B)
      hy oy bot_le ha s
    simp only [potFull, core_view_bot, Conjectures.Bsd.PriceFixed.Tp.deg_bot' _ S.tape_valid,
      mul_zero, sub_zero, feePriceEq] at k
    erw [wc_price_bot, sub_nonneg] at k
    have hn : 0 < s.val.nu := mul_pos s.val.t_pos s.val.toBand.mu_pos
    have aux : r ≤ (scCharged S.toSquareFull S.view B s s.val.width).price (S.view s Y) :=
      (mul_le_mul_of_nonneg_left hl hn.le).trans k
    have hq := (feeQuoteOpt S hfull h hy oy s le_rfl).good
    have hg := (sc_good_charged S.toSquareFull S.view B s s.val.width (X := S.view s Y)).mpr
      ((sc_good_charged S.toSquareFull S.view B s (a+s.val.width) (X := S.view s Y)).mp hq)
    have hdg := WithBot.coe_le_coe.mpr aux
    rw [← hg.price] at hdg
    have hmod := wc_deg_modify ((S.slot s).can s.val.width)
      (scBases S.toSquareFull S.view B s) (scBases_fin S.toSquareFull S.view B s) (S.view s Y)
    have hdg' := hdg.trans_eq hmod
    refine hdg'.trans (add_le_of_nonpos_right ?_)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe]
    rw [← neg_nonneg, ← finsum_neg_distrib]
    exact finsum_nonneg fun u => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (S.W.pos u).le (by
      exact ((((S.slot s).can s.val.width).red u (S.view s Y)).idx_mono_left
        (scCurrent_bases_le (feeCurrent S B h) s u) _).trans_eq (Tower.Sub.idx_self ..)))
  obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp he
  have kt : Tendsto (fun n => S.view s (F n)) atTop (𝓝 (S.view s X)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e (n : ℕ) : dist (S.view s (F n)) (S.view s X) = s.val.width * dist (F n) X := by
      rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
      dsimp only [d1]
      rw [feeGapView S s (hF n).1 hx.good, feeGapView S s hx.good (hF n).1, mul_add]
    simp_rw [e]
    simpa using (tendsto_iff_dist_tendsto_zero.mp kF).const_mul s.val.width
  have hb : ↑r ≤ L.deg (S.view s X) := (Sound.usc L r).mem_of_tendsto kt
    (Eventually.of_forall fun n => (hF n).2)
  exact hb

theorem feeGoodView (hfull : ∀ t : S.menu, PlateFullFixed D (S.slot t)) (s : S.menu)
    {X : S.tape.Cut} (hx : S.Fine X) : ((S.slot s).can 0).Good (S.view s X) := by
  have hb := feeViewLower S hfull s hx
  exact (plate_good_can (S.slot s) s.val.width).mp ((WithBot.bot_lt_coe _).trans_le hb).ne'

theorem feeViewHeight (s : S.menu) (hs : s.val.nu ≤ 0.1)
    {X : S.tape.Cut} (hx : S.Fine X) :
    -S.tape.ht X ≤ ((S.slot s).can s.val.width).price (S.view s X) := by
  have h := feeViewLower S S.full s hx
  have hg : ((S.slot s).can s.val.width).Good (S.view s X) :=
    ((WithBot.bot_lt_coe _).trans_le h).ne'
  rw [hg.price, WithBot.coe_le_coe, Conjectures.Bsd.PriceFixed.Tp.deg_nil'] at h
  have hr : 0 ≤ S.tape.ht X := tape_ht_nonneg S.tape S.tape_valid hx.small
  exact le_trans (by nlinarith only [hr, mul_le_mul_of_nonneg_right hs hr]) h

variable {S} {s t : S.menu}

theorem cabinet_res_comp (C : CabinetFull D) {s t u : C.menu}
    (h : u.val.Thin t.val) (k : t.val.Thin s.val) :
    (C.res t u).comp (C.res s t) = C.res s u := by
  obtain ⟨w, hw⟩ := C.surj s
  apply Stage.Obj.Hom.ext; intro x
  obtain ⟨z, rfl⟩ := hw x
  have hk : u.val.Thin s.val := ⟨h.1.trans k.1, h.2.trans k.2⟩
  rw [Stage.Obj.Hom.comp_apply, ← Stage.Obj.Hom.comp_apply (C.res s t), C.res_ev k,
      ← Stage.Obj.Hom.comp_apply, C.res_ev h, ← Stage.Obj.Hom.comp_apply, C.res_ev hk]

/-- Indicated slots are successively thinner. -/
def Sheet (s : S.menu) (ts : List S.menu) : Prop :=
  (s :: ts).Pairwise fun a b => b.val.Thin a.val

theorem Sheet.tail {l} (h : Sheet s (t :: l)) : Sheet t l := (List.pairwise_cons.mp h).2

theorem Sheet.thin {l} (h : Sheet s (t :: l)) : t.val.Thin s.val :=
  (List.pairwise_cons.mp h).1 _ (List.mem_cons_self ..)

/-- Lamination. -/
def Layers (s : S.menu) : List S.menu → (S.slot s).obj.Cut → Prop
  | [], A => ∃ X : Tissue S, X.realize s = A
  | t :: ts, A => ∃ (X : Tissue S) (B : _), Layers t ts B ∧ B ≤ X.realize t ∧
      X.realize s ⊓ (S.res s t).comap B = A


namespace Layers

open Stage.Obj

section
variable {C : Stage} {X Y : C.Obj} {r : Hom X Y} {f : Hom X X} {g : Hom Y Y}

omit [TapeTheoryFull] in
private theorem img_lift (h : r.comp f = g.comp r) {A B : X.Cut}
    (k : r.map (A ⊓ f.comap B) = r.map A ⊓ g.comap (r.map B))
    {U V : Y.Cut} (hu : U ≤ r.map A) (hv : V ≤ r.map B) :
    (f.map A ⊔ B) ⊓ r.comap (g.map U ⊔ V) =
      f.map (A ⊓ r.comap U) ⊔ (B ⊓ r.comap V) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup (f.map_mono inf_le_left) inf_le_left) ?_)
  · have comm x : r (f x) = g (r x) := DFunLike.congr_fun h x
    intro x hx
    obtain ⟨p,q⟩ := Cut.mem_inf.mp hx
    obtain ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩ := Cut.mem_sup.mp p
    obtain ⟨_,⟨u,hu',rfl⟩,v,hv',e⟩ := Cut.mem_sup.mp (Hom.mem_comap.mp q)
    change g u + v = r (f a + b) at e
    rw [map_add, comm] at e
    have e' : g (u - r a) = r b - v := by rw [map_sub]; linear_combination (norm := abel) e
    obtain ⟨c,⟨hc,hc'⟩,rc⟩ : u - r a ∈ r.map (A ⊓ f.comap B) := by

      rw [k]
      refine ⟨(r.map A).sub_mem (hu hu') (r.map_mem ha), ?_⟩
      change g _ ∈ r.map B
      rw [e']
      exact (r.map B).sub_mem (r.map_mem hb) (hv hv')
    change r c = _ at rc
    refine Cut.mem_sup.mpr ⟨_,⟨a+c,⟨A.add_mem ha hc,?_⟩,rfl⟩, b - f c,
      ⟨B.sub_mem hb hc',?_⟩,?_⟩
    · change r (a+c) ∈ U
      rwa [map_add,rc, add_sub_cancel]
    · change r (b-f c) ∈ V
      rwa [map_sub,comm,rc,e',sub_sub_cancel]
    · change f (a+c) + (b - f c) = f a + b
      rw [map_add]
      abel
  · rw [← r.gc, r.map_sup, ← Hom.comp_map, h, Hom.comp_map,
      r.map_inf_comap, r.map_inf_comap]
    exact sup_le_sup (g.map_mono inf_le_right) inf_le_right
end


variable {l : List S.menu}

theorem grade {X Y} (hx : Layers s l X) (hy : Layers s l Y) (h : Sheet s l)
    {T : D.Bop} (r : scriptBopRat D T) :
    Layers s l (X ⊓ ((S.slot s).act T).comap Y) ∧
      Layers s l (((S.slot s).act T).map X ⊔ Y) := by
  induction l generalizing s with
  | nil =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,rfl⟩ := hx
    obtain ⟨B,rfl⟩ := hy
    exact ⟨⟨_,A.realize_ker B _ r⟩,⟨_,A.realize_img B _ r⟩⟩
  | cons t l ih =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,U,hU,hu,rfl⟩ := hx
    obtain ⟨B,V,hV,hv,rfl⟩ := hy
    obtain ⟨k,i⟩ := ih hU hV h.tail
    refine ⟨⟨A.ker B r,_,k,?_,?_⟩,⟨A.img B r,_,i,?_,?_⟩⟩

    · rw [A.realize_ker]
      exact inf_le_inf hu (Hom.comap_mono _ hv)
    · rw [A.realize_ker,Hom.comap_inf,Hom.comap_inf, ← Hom.comp_comap, ← S.res_act h.thin r,
        Hom.comp_comap]
      exact inf_inf_inf_comm ..
    · rw [A.realize_img]
      exact sup_le_sup (Hom.map_mono _ hu) hv
    · rw [A.realize_img]
      rw [← A.res h.thin] at hu
      rw [← B.res h.thin] at hv
      refine img_lift (S.res_act h.thin r) ?_ hu hv
      rw [← A.realize_ker B s r,Tissue.res _ h.thin,A.realize_ker,
        A.res h.thin,B.res h.thin]

theorem tissue (X : Tissue S) (h : Sheet s l) : Layers s l (X.realize s) := by
  induction l generalizing s with
  | nil => rw [Layers]; exact ⟨_,rfl⟩
  | cons t l ih =>
    rw [Layers]
    refine ⟨X,_,ih h.tail,le_rfl,inf_eq_left.mpr ?_⟩
    rw [← (S.res s t).gc,X.res h.thin]

theorem view {X} (k : S.Fine X) (h : Sheet s l) : Layers s l (S.view s X) := by
  simpa using tissue (.diag k) h

theorem bot (h : Sheet s l) : Layers s l ⊥ := by simpa only [core_view_bot] using view (fineBot S) h

theorem top (h : Sheet s l) : Layers s l ⊤ := by simpa only [core_view_top] using view (fineTop S) h


theorem suffix (ht : t ∈ l) (h : Sheet s l) : Layers s l (S.res s t).ker := by
  induction l generalizing s with
  | nil => simp at ht
  | cons u l ih =>
    rw [Layers]
    use Tissue.diag (fineTop S)
    simp only [Tissue.realize_diag,core_view_top,le_top,top_inf_eq,true_and]
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,bot h.tail,rfl⟩
    · refine ⟨_,ih ht h.tail,?_⟩
      rw [← cabinet_res_comp S.toCabinetFull ((List.pairwise_cons.mp h.tail).1 t ht) h.thin]
      rfl

end Layers


variable {X : (S.slot s).obj.Cut}

/-- All sufficiently detailed sheets work. -/
theorem eventually_layers (h : Mask S s X) :
    ∀ᶠ ts : Finset S.menu in atTop,
      ∀ l : List S.menu, Sheet s l →
        (∀ t ∈ ts, t.val.Thin s.val → t ∈ l) → Layers s l X := by
  classical
  induction h with
  | bot => exact Eventually.of_forall fun _ _ k _ => .bot k
  | top => exact Eventually.of_forall fun _ _ k _ => .top k
  | view h => exact Eventually.of_forall fun _ _ k _ => .view h k
  | ker t h =>
    filter_upwards [eventually_finset_mem_atTop t] with ts ht l k sub
    exact .suffix (sub t ht h) k
  | inf _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa only [BAction.act_one, Hom.one_map, Hom.one_comap, Hom.id_map, Hom.id_comap] using ((hx l k sub).grade (hy l k sub) k (scriptBopRat_one D)).1
  | sup _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa only [BAction.act_one, Hom.one_map, Hom.one_comap, Hom.id_map, Hom.id_comap] using ((hx l k sub).grade (hy l k sub) k (scriptBopRat_one D)).2
  | map _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((ih l k sub).grade (.bot k) k r).2
  | comap _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((Layers.top k).grade (ih l k sub) k r).1


/-- Presentation on one sheet. -/
theorem layers (h : Mask S s X) : ∃ l, Sheet s l ∧ Layers s l X := by
  classical
  obtain ⟨ts,hts⟩ := h.eventually_layers.exists
  let r (a b : S.menu) := b.val.t ≤ a.val.t
  have : Std.Total r := ⟨fun _ _ => le_total ..⟩
  have : IsTrans _ r := ⟨fun _ _ _ h k => le_trans k h⟩
  let l := (ts.filter fun t => t.val.Thin s.val).toList.insertionSort r
  have mem t : t ∈ l ↔ t ∈ ts ∧ t.val.Thin s.val := by simp [l]
  have thin t (ht : t ∈ l) := ((mem t).mp ht).2
  have sheet : Sheet s l := by
    refine List.pairwise_cons.mpr ⟨thin,?_⟩
    refine (List.pairwise_insertionSort r _).imp_of_mem ?_
    intro a b ha hb hab
    exact ⟨(thin b hb).1.trans (thin a ha).1.symm,hab⟩
  exact ⟨l,sheet,hts l sheet fun t i j => (mem t).mpr ⟨i,j⟩⟩


open FeeCal
variable (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
include hf

theorem Tissue.regular (A : Tissue S) (s : S.menu) :
    Regular (S.slot s).toBoard (A.realize s) := by
  obtain ⟨ho,he⟩ := feeOrtho S.toSquareFull s
  refine regular_by_blocks _ ho he _ (A.split s) fun σ => ?_
  change Regular (S.slot s).toBoard ((S.slot s).branch σ (A.realize s))
  rw [A.branch]
  refine ⟨?_, S.tie.cal_branch s σ (A.fine σ).good⟩
  obtain ⟨k,hk⟩ := plate_rational_pr (S.full s) σ 0 0
  have h := (good_grade (P := (S.slot s).toBoard) (Q := (S.slot s).toBoard) hk
    (feeGoodView S hf s (A.fine σ)) (regular_bot (S.slot s).toBoard).good).2
  erw [sup_bot_eq] at h
  exact h

theorem Layers.regular {l : List S.menu} (h : Layers s l X) (k : Sheet s l) :
    Regular (S.slot s).toBoard X := by
  induction l generalizing s with
  | nil =>
    rw [Layers] at h
    obtain ⟨A,rfl⟩ := h
    exact A.regular hf s
  | cons t l ih =>
    rw [Layers] at h
    obtain ⟨A,B,h,hb,rfl⟩ := h
    have a := A.regular hf s
    have b := ih h k.tail
    have j : Inter (S.slot s).toBoard (S.slot t).toBoard (S.res s t) :=
      fun q d => S.res_act k.thin (sc_rat_lift D (sc_rat_pow D q d))
    obtain ⟨c,hc⟩ := res_rational S.toCabinetFull k.thin
    refine ⟨(good_grade (P := (S.slot s).toBoard) (Q := (S.slot t).toBoard)
      hc a.good b.good).1, cal_of_rate _ (j.ker_stable a.cal.stable b.cal.stable) ?_⟩
    intro u
    have e := j.grade hc (fun v => ⟨S.rhot s t v, S.rsync k.thin 0 0 v, S.rhot_base k.thin v⟩)
      a.good b.good a.cal.stable b.cal.stable u
    have d := (S.res s t).len_grade (A.realize s) B
    rw [A.res k.thin, sup_eq_left.mpr hb] at d e
    rw [rate_eq _ a.cal, rate_eq _ b.cal, rate_eq _ (A.regular hf t).cal,
      same_rate k.thin, ← mul_add, ← d, mul_add] at e
    exact add_right_cancel e.symm

theorem regular (h : Mask S s X) : Regular (S.slot s).toBoard X := by
  obtain ⟨l,k,j⟩ := h.layers
  exact j.regular hf k

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain

theorem maskRegular_of_full {E : Script} [TapeTheoryFull] (T : FoldedSqFull E)
    (hf : ∀ t : T.menu, PlateFullFixed E (T.slot t)) (s : T.menu) : MaskRegular T s where
  cal h := (h.regular hf).cal
  good h := (h.regular hf).good

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

namespace Conjectures.Bsd.ShaAccessExact.FullFixed

theorem crossTheoryExact_of_full
    [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu),
      Conjectures.Bsd.ShowCurtain.PlateFullFixed E (T.slot s)) :
    CrossTheoryExact :=
  Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.crossTheoryExact_of_full hfull
    (fun T s => maskRegular_of_full T (hfull T) s)

local instance actDataNF6 {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal6 {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

theorem blockAccessVFullFixed
    [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
    {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a)
    (hfull : ∀ {E : Script} (T : FoldedSqFull E) (s : T.menu),
      Conjectures.Bsd.ShowCurtain.PlateFullFixed E (T.slot s))
    (hact : ActivationTheoryVFullFixed) :
    ∃ ac : AccountV a, ∀ S : ModelFull a.script, targetMenu ≤ S.menu →
      TensorModel (hereV (a := a) S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (hereV (a := a) S) q ac.bill :=
  Conjectures.Bsd.ShaAccessExact.blockAccessVFullFixed a kit hfull
    (fun T s => maskRegular_of_full T (hfull T) s) hact

end Conjectures.Bsd.ShaAccessExact.FullFixed
