import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM07
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse04
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   and the local BSD closure sources. -/

/-! ### Begin original module OpsProbeAct -/
section

noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShowCurtain
open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb Unram)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Stage Stage.Obj Tower WC

namespace FeeCal


variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

private theorem hot_inverse (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (ht : scriptBopRat D T) (hu : scriptBopRat D U) (h : U*T = 1) (x : (P.loc u).α) :
    P.hot u U (P.hot u T x) = x := by
  change ((P.hot u U).comp (P.hot u T)) x = _
  rw [← board_hot_mul P u hu ht, h, board_hot_one]
  rfl

private theorem sub_eq {H : Stage} {M : H.Motion} {T : Tower M} {U V : T.Sub}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem lat_eq {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem act_comm (P : Board D W s) {T : D.Bop} (ht : scriptBopRat D T)
    (q : Nat.Primes) (d : ℝ) :
    (P.act T).comp (P.vert (scriptPow D q d)) =
      (P.vert (scriptPow D q d)).comp (P.act T) := by
  rw [← P.act_mul ht (sc_rat_lift D (sc_rat_pow D q d)),
    ← P.act_mul (sc_rat_lift D (sc_rat_pow D q d)) ht]
  congr 1
  funext τ
  exact (sc_scalar_commute D (sc_scalar_pow D q d) _).eq.symm

lemma cal_act (P : Board D W s) {X : P.obj.Cut} (h : P.Cal X) (p : FeeProbe D) :
    P.Cal ((P.act p.A).map X) := by
  have ha : scriptBopRat D p.A := fun σ => op_good_rat (p.okA σ).1
  have hb : scriptBopRat D p.B := fun σ => op_good_rat (p.okB σ).1
  have he : (P.act p.B).comp (P.act p.A) = P.obj.id := by
    rw [← P.act_mul hb ha, show p.B * p.A = 1 from funext p.inv₁, P.act_one]
  have hs : P.Stable ((P.act p.A).map X) := by
    intro q d
    rw [Hom.Stable, ← Hom.comp_map, ← act_comm P ha, Hom.comp_map]
    exact (P.act p.A).map_mono (h.stable q d)
  refine ⟨hs, fun u => ⟨boardFlow P u, fun _ => rfl, ?_⟩⟩
  let e : Tower.Iso (P.loc u) (P.loc u) :=
    ⟨P.hot u p.A, P.hot u p.B, hot_inverse P u ha hb (funext p.inv₁),
      hot_inverse P u hb ha (funext p.inv₂)⟩
  have sub : e.sub (P.red u X) = P.red u ((P.act p.A).map X) := by
    apply sub_eq
    intro x
    constructor
    · intro hx
      have q := (P.sync ha 0 0 u).carries (X := X) le_rfl (show e.inv x ∈ P.red u X from hx)
      change e.hom (e.inv x) ∈ P.red u ((P.act p.A).map X) at q
      rwa [e.right] at q
    · intro hx
      have k : (P.act p.B).map ((P.act p.A).map X) ≤ X := by
        rw [← Hom.comp_map, he, Hom.id_map]
      exact (P.sync hb 0 0 u).carries k hx
  have ht : e.lat (boardShift P u 1 0) = boardShift P u 1 (e.lat 0) := by
    apply lat_eq
    intro x
    change P.power u (-1) (P.hot u p.B x) ∈ (0 : (P.loc u).Lat) ↔
      P.hot u p.B (P.power u (-1) x) ∈ (0 : (P.loc u).Lat)
    have ec : (P.power u (-1)).comp (P.hot u p.B) = (P.hot u p.B).comp (P.power u (-1)) := by
      rw [Board.power, ← board_hot_mul P u (sc_rat_lift D (sc_rat_pow D u.1 (-1))) hb,
        ← board_hot_mul P u hb (sc_rat_lift D (sc_rat_pow D u.1 (-1)))]
      congr 1
      funext σ
      exact (sc_scalar_commute D (sc_scalar_pow D u.1 (-1)) _).eq
    exact iff_of_eq (congrArg (fun y => y ∈ (0 : (P.loc u).Lat)) (DFunLike.congr_fun ec x))
  have q := e.idx_sub (P.red u X) 0 (boardShift P u 1 0)
  rw [sub, ht, FeeWidth.board_cal_idx_shift P h, mul_one] at q
  have v := FeeWidth.flow_idx_shift (boardFlow P u) (U := P.red u ((P.act p.A).map X))
    (fun d _ hx => (P.sync (sc_rat_lift D (sc_rat_pow D u.1 d)) 0 0 u).carries
      (hs u.1 d) hx) 1 (e.lat 0)
  rw [mul_one] at v
  have hl : Function.LeftInverse (P.act p.B) (P.act p.A) := fun x => DFunLike.congr_fun he x
  rw [Hom.len_map_of_injective hl.injective]
  exact v.symm.trans q

end FeeCal
end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsProbeAct -/

/-! ### Begin original module OpsProbeRate -/
section

noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShowCurtain
open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb Unram)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Stage Stage.Obj Tower WC

namespace FeeCal


/- Board tilt and grade arguments adapted from openai/math ShaFiniteness, Tilt
at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0. -/
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s t : Stamp}
  (P : Board D W s) (Q : Board D W t)

def rateAt (u : FinPlace D.K) (X : P.obj.Cut) :=
  (boardFlow P u).response (P.red u X)

lemma rate_eq {X : P.obj.Cut} (h : P.Cal X) (u : FinPlace D.K) :
    rateAt P u X = s.rate * len X := by
  obtain ⟨F,hF,e⟩ := h.eq u
  have a : F = boardFlow P u := by
    have ha : F.act = (boardFlow P u).act := funext hF
    cases F
    dsimp only [boardFlow] at ha
    subst ha
    rfl
  rw [a] at e
  exact e

lemma cal_of_rate {X : P.obj.Cut} (h : P.Stable X)
    (k : ∀ u, rateAt P u X = s.rate * len X) : P.Cal X :=
  ⟨h, fun u => ⟨boardFlow P u, fun _ => rfl, k u⟩⟩

lemma idx_shift {X : P.obj.Cut} (h : P.Stable X)
    (u : FinPlace D.K) (d : ℝ) (L : (P.loc u).Lat) :
    (P.red u X).idx L (boardShift P u d L) = rateAt P u X * d :=
  FeeWidth.flow_idx_shift (boardFlow P u)
    (fun x _ hz => (P.sync (sc_rat_lift D (sc_rat_pow D u.1 x)) 0 0 u).carries (h u.1 x) hz)
    d L

lemma deg_tilt {X : P.obj.Cut} (h : P.Stable X) (u : FinPlace D.K) (d : ℝ) :
    (boardTilt P 0 {u} (-d)).deg X = (P.can 0).deg X + ↑(scriptWt D u * (rateAt P u X * d)) := by
  classical
  have e := wc_deg_modify_sum (P.can 0) (tiltBases P {u} (-d))
    (tiltBases_fin P {u} (-d)) {u} (fun _ hu => ite_eq_right hu) X
  refine e.trans ?_
  rw [Finset.sum_singleton]
  change (P.can 0).deg X + ↑(scriptWt D u * (P.red u X).idx (tiltBases P {u} (-d) u) (P.base u)) = _
  rw [tiltBases, if_pos (Finset.mem_singleton_self _), Sub.idx_comm, idx_shift P h]
  simp

def Inter (f : P.obj.Hom Q.obj) : Prop := ∀ q d,
  f.comp (P.vert (scriptPow D q d)) = (Q.vert (scriptPow D q d)).comp f

variable {P Q} {f : P.obj.Hom Q.obj} {X : P.obj.Cut} {Y : Q.obj.Cut}

lemma Inter.move (h : Inter P Q f) (q d) (x : P.obj) :
    f (P.vert (scriptPow D q d) x) = Q.vert (scriptPow D q d) (f x) :=
  DFunLike.congr_fun (h q d) x

lemma Inter.ker_stable (h : Inter P Q f) (hx : P.Stable X) (hy : Q.Stable Y) :
    P.Stable (X ⊓ f.comap Y) := by
  intro q d
  rintro _ ⟨x, hx', rfl⟩
  refine ⟨hx q d ⟨_, hx'.1, rfl⟩, Hom.mem_comap.mpr ?_⟩
  erw [h.move q d x]
  exact hy q d ⟨_, Hom.mem_comap.mp hx'.2, rfl⟩

lemma Inter.im_stable (h : Inter P Q f) (hx : P.Stable X) (hy : Q.Stable Y) :
    Q.Stable (f.map X ⊔ Y) := by
  intro q d
  rw [Hom.Stable, Hom.map_sup]
  refine sup_le (le_trans ?_ le_sup_left) (le_trans (hy q d) le_sup_right)
  rw [← Hom.comp_map, ← h q d, Hom.comp_map]
  exact f.map_mono (hx q d)

lemma Inter.fee_tilt (h : Inter P Q f) {k : ℝ}
    (hf : (P.can 0).Fee (Q.can 0) f k)
    (hs : ∀ u, ∃ g, (P.can 0).Spec (Q.can 0) f u g) (u : FinPlace D.K) (d : ℝ) :
    (boardTilt P 0 {u} d).Fee (boardTilt Q 0 {u} d) f k := by
  classical
  apply wc_fee_modify hf
  intro v
  obtain ⟨g,hg⟩ := hs v
  refine ⟨g,hg,?_⟩
  by_cases hv : v ∈ ({u} : Finset (FinPlace D.K))
  · rw [tiltBases, tiltBases, if_pos hv, if_pos hv]
    have a := hg.sync.comp (P.sync (sc_rat_lift D (sc_rat_pow D v.1 (-d))) 0 0 v)
    have b := (Q.sync (sc_rat_lift D (sc_rat_pow D v.1 (-d))) 0 0 v).comp hg.sync
    have eq : g.comp (P.power v (-d)) = (Q.power v (-d)).comp g := by
      have ea := a.hot
      have eb := b.hot
      change (P.can 0).hot (Q.can 0) (f.comp (P.vert (scriptPow D v.1 (-d)))) v = _ at ea
      erw [h v.1 (-d)] at ea
      exact ea.symm.trans eb
    intro x hx
    change Q.power v (-d) (g x) ∈ Q.base v
    rw [← show g (P.power v (-d) x) = Q.power v (-d) (g x) from DFunLike.congr_fun eq x]
    exact hg.sends hx
  · rw [tiltBases, tiltBases, if_neg hv, if_neg hv]
    exact hg.sends

lemma good_grade {k : ℝ} (hf : (P.can 0).Fee (Q.can 0) f k)
    (hx : (P.can 0).Good X) (hy : (Q.can 0).Good Y) :
    (P.can 0).Good (X ⊓ f.comap Y) ∧ (Q.can 0).Good (f.map X ⊔ Y) := by
  have a := wc_fee_grade hf X Y
  rw [hx.price, hy.price, ← WithBot.coe_add] at a
  constructor <;> intro e <;> erw [e] at a <;> simp at a

lemma Inter.grade (h : Inter P Q f) {k : ℝ}
    (hf : (P.can 0).Fee (Q.can 0) f k)
    (hs : ∀ u, ∃ g, (P.can 0).Spec (Q.can 0) f u g)
    (hx : (P.can 0).Good X) (hy : (Q.can 0).Good Y)
    (sx : P.Stable X) (sy : Q.Stable Y) (u : FinPlace D.K) :
    rateAt P u X + rateAt Q u Y = rateAt P u (X ⊓ f.comap Y) + rateAt Q u (f.map X ⊔ Y) := by
  classical
  obtain ⟨ha,hb⟩ := good_grade (P := P) (Q := Q) hf hx hy
  have aux (d : ℝ) := wc_fee_grade (h.fee_tilt hf hs u (-d)) X Y
  have bound (d : ℝ) : d * (scriptWt D u * (rateAt P u X + rateAt Q u Y -
      (rateAt P u (X ⊓ f.comap Y) + rateAt Q u (f.map X ⊔ Y)))) ≤
      ((P.can 0).price (X ⊓ f.comap Y) + (Q.can 0).price (f.map X ⊔ Y) + k) -
      ((P.can 0).price X + (Q.can 0).price Y) := by
    have a := aux d
    erw [deg_tilt P sx, deg_tilt Q sy, deg_tilt P (h.ker_stable sx sy),
      deg_tilt Q (h.im_stable sx sy), hx.price, hy.price, ha.price, hb.price] at a
    simp only [← WithBot.coe_add, WithBot.coe_le_coe] at a
    linarith only [a]
  by_contra ne
  have hn := mul_ne_zero (show scriptWt D u ≠ 0 from (W.pos u).ne') (sub_ne_zero.mpr ne)
  obtain ⟨r,hr⟩ := exists_gt (((P.can 0).price (X ⊓ f.comap Y) +
    (Q.can 0).price (f.map X ⊔ Y) + k) - ((P.can 0).price X + (Q.can 0).price Y))
  exact hr.not_ge (by simpa only [div_mul_cancel₀ _ hn] using bound (r / (scriptWt D u * (rateAt P u X + rateAt Q u Y - (rateAt P u (X ⊓ f.comap Y) + rateAt Q u (f.map X ⊔ Y))))))

 
structure Regular (A : Board D W s) (V : A.obj.Cut) : Prop where
  good : (A.can 0).Good V
  cal : A.Cal V

lemma regular_bot (A : Board D W s) : Regular A ⊥ := by
  refine ⟨?_, cal_of_rate A ?_ ?_⟩
  · unfold Bundle.Good
    erw [Bundle.deg_bot]
    simp
  · intro q d
    rw [Hom.Stable, Hom.map_bot]
  · intro u
    unfold rateAt Flow.response
    change ((A.can 0).red u ⊥).idx _ _ = _
    erw [(A.can 0).red_bot, Sub.idx_bot, len_bot, mul_zero]

lemma Regular.sup (a : Regular P X) {Z : P.obj.Cut} (b : Regular P Z)
    (hd : X ⊓ Z = ⊥) : Regular P (X ⊔ Z) := by
  let f := P.obj.id
  have i : Inter P P f := fun _ _ => rfl
  have hf := Bundle.integral_id (P.can 0)
  have hg := (good_grade (P := P) (Q := P) hf a.good b.good).2
  have hs := i.im_stable a.cal.stable b.cal.stable
  dsimp only [f] at hs
  erw [Hom.id_map] at hg hs
  refine ⟨hg, cal_of_rate P hs ?_⟩
  intro u
  have h := i.grade hf (fun v => ⟨_, Sound.spec_id _ v⟩) a.good b.good
    a.cal.stable b.cal.stable u
  have e := f.len_grade X Z
  dsimp only [f] at h e
  rw [Hom.id_comap, Hom.id_map, hd, len_bot, zero_add] at e
  rw [Hom.id_comap, Hom.id_map, hd, rate_eq P (regular_bot P).cal,
    rate_eq P a.cal, rate_eq P b.cal, len_bot, mul_zero, zero_add] at h
  rw [← h, ← mul_add, e]

lemma res_rational (C : CabinetFull D) {a b : C.menu} (h : b.val.Thin a.val) :
    ((C.slot a).can 0).Rational ((C.slot b).can 0) (C.res a b) := by
  obtain ⟨w,hw⟩ := C.surj a
  let A := (C.slot a).can w
  let B := (C.slot b).can w
  have he : (A.obj.inl B.obj).comp (C.ev a w) + (A.obj.inr B.obj).comp (C.ev b w) =
      (C.ev a w).prod (C.ev b w) := Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _)
  have ha := Bundle.Fee.add
    (Bundle.Fee.comp (Bundle.integral_inl A B) (C.ev_integral a w))
    (Bundle.Fee.comp (Bundle.integral_inr A B) (C.ev_integral b w))
  erw [he] at ha
  simp only [add_zero] at ha
  have hd := wc_fee_grade ha ⊤ ⊥
  have e : ((C.ev a w).prod (C.ev b w)).map ⊤ = (C.res a b).graph := by
    apply Obj.Cut.ext
    rintro ⟨x,y⟩
    change (∃ z, z ∈ (⊤ : (C.V w).obj.Cut) ∧ (C.ev a w z, C.ev b w z) = (x,y)) ↔ C.res a b x = y
    rw [← C.res_ev h]
    constructor
    · rintro ⟨z, _, e⟩; cases e; rfl
    · rintro rfl
      obtain ⟨z,rfl⟩ := hw x
      exact ⟨z,trivial,rfl⟩
  erw [sup_bot_eq, e, Bundle.deg_bot, add_zero, WithBot.coe_zero, add_zero, (C.neutral w).top] at hd
  have hr : A.Fee B (C.res a b) A.mass := by
    unfold Bundle.Fee
    rw [wc_deg_top]
    exact le_add_of_nonneg_left (hd.trans (add_le_of_nonpos_left ((C.neutral w).le _)))
  have hr' := Bundle.Fee.comp ((C.slot b).fee_id w 0) (Bundle.Fee.comp hr ((C.slot a).fee_id 0 w))
  exact ⟨_, hr'⟩

variable [TapeTheoryFull] (S : FoldedSqFull D)

lemma cal_view (a : S.menu) {Z : S.tape.Cut} (hz : S.Good Z) :
    (S.slot a).Cal (S.view a Z) := by
  have ha : History.Active ([] : S.tape.Hist) := by intro m hm; cases hm
  have hg : History.On S.Fine ([] : S.tape.Hist) := by intro m hm; cases hm
  have c := (feeCurrent S [] ⟨ha, hg⟩).core
  have h := FeeWidth.sc_view_stable_pow c a hz
  refine cal_of_rate (S.slot a).toBoard h ?_
  intro u
  have hs (σ : D.Br) : ((S.slot a).hot u (scriptProj D {σ})).Sends
      ((S.slot a).enf u) ((S.slot a).enf u) := by
    apply (S.full a).enf_maps (sc_rat_proj D {σ})
    intro τ
    rw [sc_proj_apply]
    split
    · exact op_integralAt_one _
    · exact op_integralAt_zero _
  have k := FeeWidth.view_idx_shift_general c a hz u hs 1
  erw [idx_shift (S.slot a).toBoard h, mul_one, mul_one] at k
  exact k

lemma Regular.kernel {A : Board D W s} {B : Board D W t} {U : A.obj.Cut}
    (a : Regular A U) (g : A.obj.Hom B.obj) (hi : Inter A B g)
    (hr : (A.can 0).Rational (B.can 0) g)
    (hs : ∀ u, ∃ v, (A.can 0).Spec (B.can 0) g u v)
    (hb : B.Cal (g.map U)) (he : t.rate = s.rate) : Regular A (U ⊓ g.ker) := by
  obtain ⟨k,hk⟩ := hr
  have b := regular_bot B
  refine ⟨(good_grade (P := A) (Q := B) hk a.good b.good).1,
    cal_of_rate A (hi.ker_stable a.cal.stable b.cal.stable) ?_⟩
  intro u
  have q := hi.grade hk hs a.good b.good a.cal.stable b.cal.stable u
  rw [sup_bot_eq, rate_eq A a.cal, rate_eq B b.cal, rate_eq B hb, len_bot, mul_zero, add_zero,
    he, ← g.rank U, mul_add] at q
  change rateAt A u (U ⊓ g.comap ⊥) = _
  linarith only [q]

end FeeCal
end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsProbeRate -/


noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux.FeeCal
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj WC
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

lemma regular_by_blocks (P : Board D W s) {ι : Type} [Fintype ι]
    {p : ι → P.obj.Hom P.obj} (h : Ortho p) (he : ∑ i, p i = 1)
    (Y : P.obj.Cut) (hs : ∀ i, (p i).Stable Y)
    (hr : ∀ i, Regular P ((p i).map Y)) : Regular P Y := by
  classical
  have aux (F : Finset ι) : Regular P (F.sup fun i => (p i).map Y) := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact regular_bot P
    | @insert i F hi ih =>
      rw [Finset.sup_insert]
      refine (hr i).sup ih ?_
      have hk : F.sup (fun j => (p j).map Y) ≤ (p i).ker := by
        apply Finset.sup_le
        intro j hj
        have hz : (p i).comp (p j) = 0 := h.mul (by rintro rfl; contradiction)
        rintro _ ⟨x,_,rfl⟩
        exact Hom.mem_ker.mpr (DFunLike.congr_fun hz x)
      apply le_bot_iff.mp
      rintro x ⟨⟨z,hz,rfl⟩,hx⟩
      have e : (p i).comp (p i) = p i := h.sq i
      apply Obj.Cut.mem_bot.mpr
      exact (DFunLike.congr_fun e z).symm.trans (Hom.mem_ker.mp (hk hx))
  have k := aux Finset.univ
  rw [Finset.sup_univ_eq_iSup, Ortho.iSup_map he hs] at k
  exact k

lemma same_rate {a b : Stamp} (h : b.Thin a) : b.rate = a.rate := by
  have h₁ : a.t ≠ 0 := a.t_pos.ne'
  have h₂ : b.t ≠ 0 := b.t_pos.ne'
  change b.t * (b.toBand.a⁻¹ - b.toBand.b⁻¹) / (b.t * b.toBand.ell) =
    a.t * (a.toBand.a⁻¹ - a.toBand.b⁻¹) / (a.t * a.toBand.ell)
  rw [h.1, mul_div_mul_left _ _ h₂, mul_div_mul_left _ _ h₁]

end Conjectures.Bsd.ShaOpsV2MainAux.FeeCal

/- Lamination and mask regularity adapted from the A06 proofs of seat 53.
   The charged slot and calibration proofs above supply the common lemmas. -/
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.ChargedSlot
open Stage Stage.Obj Filter Topology

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

inductive Mask (s : S.menu) : (S.slot s).obj.Cut → Prop
  | bot : Mask s ⊥
  | top : Mask s ⊤
  | view {X} (h : S.Fine X) : Mask s (S.view s X)
  | ker (t : S.menu) (h : t.val.Thin s.val) : Mask s (S.res s t).ker
  | inf {X Y} (hx : Mask s X) (hy : Mask s Y) : Mask s (X ⊓ Y)
  | sup {X Y} (hx : Mask s X) (hy : Mask s Y) : Mask s (X ⊔ Y)
  | map {X} {T : D.Bop} (h : Mask s X) (r : scriptBopRat D T) :
      Mask s (((S.slot s).act T).map X)
  | comap {X} {T : D.Bop} (h : Mask s X) (r : scriptBopRat D T) :
      Mask s (((S.slot s).act T).comap X)

structure MaskRegular (S : FoldedSqFull D) (s : S.menu) : Prop where
  cal {M} : Mask S s M → (S.slot s).Cal M
  good {M} : Mask S s M → ((S.slot s).can 0).Good M

end Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross.Mask
open WC
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
variable {S} {s t : S.menu}
/-- Clear the scalar on the side where it acts on the original fine cut. -/
lemma fineImage {X : S.tape.Cut} (h : S.Fine X) {T : D.R} (r : Op.Rat D.n T) :
    S.Fine ((S.tape.act T).map X) ∧ S.Fine ((S.tape.act T).comap X) := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  refine ⟨⟨core_map_good S h.good r, ?_⟩, ⟨core_comap_good S h.good r, ?_⟩⟩
  · obtain ⟨a,ha,hg,hm⟩ := r
    have hr : Op.Rat D.n T := ⟨a,ha,hg,hm⟩
    have hc := op_good_rat hg
    have e := S.tape_valid.small_map hm h.small
    rwa [(Conjectures.Bsd.FsRebuildFixed.OpExt.scalar_commute a T).eq,
      S.tape_valid.act_mul hr hc, Hom.mul_map, (core_scalar S h.good ha hc).1] at e
  · obtain ⟨a,ha,hg,hm⟩ := r
    have hr : Op.Rat D.n T := ⟨a,ha,hg,hm⟩
    have hc := op_good_rat hg
    have e := S.tape_valid.small_comap hm h.small
    rwa [S.tape_valid.act_mul hc hr, Hom.mul_comap, (core_scalar S h.good ha hc).2] at e

section
variable {X Y : (S.slot s).obj.Cut} {T : D.Bop}

lemma split_grade (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (r : scriptBopRat D T) :
    (S.slot s).Split (X ⊓ ((S.slot s).act T).comap Y) ∧
    (S.slot s).Split (((S.slot s).act T).map X ⊔ Y) := by
  constructor <;> intro σ
  · refine Hom.map_le.mpr fun x h => ⟨hx σ ⟨x,h.1,rfl⟩, Hom.mem_comap.mpr ?_⟩
    have e := DFunLike.congr_fun (BAct.pr_commute (S.slot s).toBAction {σ}
      (sc_rat_proj D _) r).eq x
    exact hy σ ⟨_,Hom.mem_comap.mp h.2,e⟩
  · rw [BAct.branch_sup]
    refine sup_le_sup ?_ (hy σ)
    unfold BAction.branch
    rw [← Hom.mul_map, (BAct.pr_commute (S.slot s).toBAction {σ}
      (sc_rat_proj D _) r).eq, Hom.mul_map]
    exact Hom.map_mono _ (hx σ)

lemma branch_ker (σ : D.Br) (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (r : scriptBopRat D T) :
    (S.slot s).branch σ (X ⊓ ((S.slot s).act T).comap Y) =
      (S.slot s).branch σ X ⊓ ((S.slot s).vert (T σ)).comap ((S.slot s).branch σ Y) := by
  let p := (S.slot s).pr {σ}
  have e : p.comp ((S.slot s).act T) = ((S.slot s).vert (T σ)).comp p := by
    unfold p BAction.pr BAction.vert
    rw [← (S.slot s).act_mul (sc_rat_proj D _) r, scriptProj_mul_bop,
      (scriptProj_commute D {σ} (scriptLift D (T σ))).eq,
      (S.slot s).act_mul (sc_rat_lift D (r σ)) (sc_rat_proj D _)]
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨⟨x,h.1,rfl⟩, Hom.mem_comap.mpr ⟨_,Hom.mem_comap.mp h.2,DFunLike.congr_fun e x⟩⟩
  · rintro _ ⟨⟨x,hx',rfl⟩,hy'⟩
    have sq : p.comp p = p := (feeOrtho S.toSquareFull s |>.1).sq σ
    have c : p.comp ((S.slot s).act T) = ((S.slot s).act T).comp p :=
      (BAct.pr_commute (S.slot s).toBAction {σ} (sc_rat_proj D _) r).eq
    refine ⟨p x, ⟨hx σ ⟨x,hx',rfl⟩, Hom.mem_comap.mpr ?_⟩, DFunLike.congr_fun sq x⟩
    exact (DFunLike.congr_fun (e.symm.trans c) x) ▸ hy σ (Hom.mem_comap.mp hy')

lemma branch_img (σ : D.Br) (r : scriptBopRat D T) (X Y : (S.slot s).obj.Cut) :
    (S.slot s).branch σ (((S.slot s).act T).map X ⊔ Y) =
      ((S.slot s).vert (T σ)).map ((S.slot s).branch σ X) ⊔ (S.slot s).branch σ Y := by
  rw [BAct.branch_sup, BAct.branch_act _ σ (sc_rat_proj D _) r (sc_rat_lift D (r σ))]

lemma branch_ext (hx : (S.slot s).Split X) (hy : (S.slot s).Split Y)
    (e : ∀ σ, (S.slot s).branch σ X = (S.slot s).branch σ Y) : X = Y :=
  (Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) hx).symm.trans
    ((congrArg iSup (funext e)).trans (Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) hy))
end

structure Tissue (S : FoldedSqFull D) where
  cut : D.Br → S.tape.Cut
  fine (σ) : S.Fine (cut σ)

namespace Tissue
variable (X Y : Tissue S) {T : D.Bop}

def realize (s : S.menu) := ⨆ σ, (S.slot s).branch σ (S.view s (X.cut σ))

theorem branch (s σ) : (S.slot s).branch σ (X.realize s) =
    (S.slot s).branch σ (S.view s (X.cut σ)) :=
  (feeOrtho S.toSquareFull s |>.1).map_iSup_map (fun τ => S.view s (X.cut τ)) σ

theorem split (s) : (S.slot s).Split (X.realize s) := by
  intro σ
  rw [X.branch]
  exact le_iSup (fun τ => (S.slot s).branch τ (S.view s (X.cut τ))) σ

def diag {A} (h : S.Fine A) : Tissue S := ⟨fun _ => A,fun _ => h⟩

@[simp] theorem realize_diag {A} (h : S.Fine A) (s) :
    (diag h).realize s = S.view s A :=
  Ortho.iSup_map ((feeOrtho S.toSquareFull s).2) (S.tie.split s h.good)

theorem res (h : t.val.Thin s.val) : (S.res s t).map (X.realize s) = X.realize t := by
  unfold realize BAction.branch BAction.pr
  rw [Hom.map_iSup]
  congr 1
  funext σ
  rw [← Hom.comp_map, S.res_act h (sc_rat_proj D _), Hom.comp_map, feeResView S (X.fine σ) h]

def ker (h : scriptBopRat D T) : Tissue S where
  cut σ := X.cut σ ⊓ (S.tape.act (T σ)).comap (Y.cut σ)
  fine σ := ⟨core_good_inf S (X.fine σ).good (core_comap_good S (Y.fine σ).good (h σ)),
    (S.tape_valid.delay_good []).inf (X.fine σ).small ((fineImage (Y.fine σ) (h σ)).2.small)⟩

def img (h : scriptBopRat D T) : Tissue S where
  cut σ := (S.tape.act (T σ)).map (X.cut σ) ⊔ Y.cut σ
  fine σ := ⟨core_good_sup S (core_map_good S (X.fine σ).good (h σ)) (Y.fine σ).good,
    (S.tape_valid.delay_good []).sup ((fineImage (X.fine σ) (h σ)).1.small) (Y.fine σ).small⟩

theorem realize_ker (s) (h : scriptBopRat D T) : (X.ker Y h).realize s =
    X.realize s ⊓ ((S.slot s).act T).comap (Y.realize s) := by
  apply branch_ext ((X.ker Y h).split s) (split_grade (X.split s) (Y.split s) h).1
  intro σ
  rw [branch,branch_ker σ (X.split s) (Y.split s) h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [ker]
  rw [core_view_inf S s hx (core_comap_good S hy (h σ)),core_view_comap S s hy (h σ)]
  exact branch_ker σ (S.tie.split s hx) (S.tie.split s hy) (sc_rat_lift D (h σ))

theorem realize_img (s) (h : scriptBopRat D T) : (X.img Y h).realize s =
    ((S.slot s).act T).map (X.realize s) ⊔ Y.realize s := by
  apply branch_ext ((X.img Y h).split s) (split_grade (X.split s) (Y.split s) h).2
  intro σ
  rw [branch,branch_img σ h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [img]
  rw [core_view_sup S s (core_map_good S hx (h σ)) hy,core_view_map S s hx (h σ)]
  exact branch_img (S := S) (s := s) σ (sc_rat_lift D (h σ)) _ _

end Tissue
end Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross.Mask

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross.Mask
open WC
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
theorem fineBot : S.Fine ⊥ := ⟨S.tie.bot, tape_small_bot _ S.tape_valid⟩
theorem fineTop : S.Fine ⊤ := ⟨S.tie.top, tape_small_top _ S.tape_valid⟩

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

end Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross.Mask

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain

theorem maskRegular_of_full {E : Script} [TapeTheoryFull] (T : FoldedSqFull E)
    (hf : ∀ t : T.menu, PlateFullFixed E (T.slot t)) (s : T.menu) : MaskRegular T s where
  cal h := (h.regular hf).cal
  good h := (h.regular hf).good

end Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross

namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross
open Conjectures.Bsd.FsRebuildFixed.OpExtras
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

theorem mask_guard (s : S.menu) {m : Move D.K S.tape.Cut} (hf : S.Fine m.X)
    (u : FinPlace D.K) : Mask S s (scGuard S.toSquareFull S.view s m u) :=
  Mask.sup (.view hf) (.map (T := scriptProj D {σ | scHere D u σ ≠ m.v}) .top
    (sc_rat_proj D _))

theorem mask_suffix (s : S.menu) (t : Option Stamp) : Mask S s (S.suffix s t) := by
  unfold CabinetFull.suffix
  cases t with
  | none => exact .top
  | some v =>
    simp only [Fee.request]
    split
    · rename_i h
      exact .ker ⟨v, h.1⟩ h.2
    · exact .top

theorem mask_probe (s : S.menu) (p : FeeProbe D) : Mask S s (S.probe s p) := by
  classical
  unfold CabinetFull.probe
  refine Mask.map (T := p.A) ?_ (fun σ => op_good_rat (p.okA σ).1)
  rw [feeWebEq]
  let part := fun i : Fin p.N => (feeBlock S s p i).map (S.suffix s (p.thinner i))
  have aux (F : Finset (Fin p.N)) : Mask S s (F.sup part) := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact .bot
    | @insert i F hi ih =>
      rw [Finset.sup_insert]
      exact Mask.sup (Mask.map (T := scriptLift D (opBlockExact p.block i))
        (S.mask_suffix s (p.thinner i)) (sc_rat_lift D (rat_opBlockExact p.block i))) ih
  simpa only [Finset.sup_univ_eq_iSup] using aux Finset.univ

end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFull
