import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaPulseVerbatim.PV03Pair

/-!
# Branch projections on a charged tower
From OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
ShaFiniteness RedSplit, Chi/Burst, Activation/{Dawn,Iris,Negative},
and ShaAV/SF/Chi/{Walk,Cover,Quiet}. The proof uses the original PulseV
support condition through Duo.orthos and Duo.absorb.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAccessExact
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open Filter
open Conjectures.Bsd.ShaOpsSweetspotV2
open Stage Stage.Obj
open Conjectures.Bsd.ShowCurtain (scriptBopRat_lift script_rat_pow script_scalar_commute script_scalar_pow)
namespace Chi
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
  (P : Plate D W s) (v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K)
private theorem norm_le_one_of_int_pc {p : ℕ} [Fact p.Prime]
    {x : PadicComplex p} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hmon, hroot⟩ := h
  by_contra hlt
  push Not at hlt
  have h1lt : 1 < ‖x‖ := hlt
  have hdeg_pos : 0 < P.natDegree := by
    by_contra hd0
    have hd : P.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
    have hP1 : P = 1 := Polynomial.eq_C_of_natDegree_eq_zero hd |>.trans (by
      rw [show P.coeff 0 = P.leadingCoeff from by rw [Polynomial.leadingCoeff, hd], hmon.leadingCoeff]
      simp)
    rw [hP1, Polynomial.eval₂_one] at hroot
    exact one_ne_zero hroot
  have hsum : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : PadicComplex p) * x ^ i := by
    have hev : Polynomial.eval₂ (algebraMap ℤ (PadicComplex p)) x P = 0 := hroot
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, map_one, one_mul] at hev
    simp_rw [eq_intCast (algebraMap ℤ (PadicComplex p))] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hnorm_rhs : ‖-∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : PadicComplex p) * x ^ i‖ ≤ ‖x‖ ^ (P.natDegree - 1) := by
    rw [norm_neg]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_)
    have hlt_i : i < P.natDegree := Finset.mem_range.mp hi
    have hint : ‖(P.coeff i : PadicComplex p)‖ ≤ 1 := by
      have : ‖algebraMap ℚ_[p] (PadicComplex p) (P.coeff i : ℚ_[p])‖ = ‖(P.coeff i : ℚ_[p])‖ := by
        rw [norm_algebraMap, norm_one, mul_one]
      rw [map_intCast] at this
      rw [this]
      exact Padic.norm_int_le_one (P.coeff i)
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff i : PadicComplex p)‖ * ‖x‖ ^ i
        ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right hint (by positivity)
      _ = ‖x‖ ^ i := one_mul _
      _ ≤ ‖x‖ ^ (P.natDegree - 1) := pow_le_pow_right₀ h1lt.le (Nat.le_pred_of_lt hlt_i)
  have hpow_le : ‖x‖ ^ P.natDegree ≤ ‖x‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, hsum]; exact hnorm_rhs
  have hpow_lt : ‖x‖ ^ (P.natDegree - 1) < ‖x‖ ^ P.natDegree :=
    pow_lt_pow_right₀ h1lt (Nat.sub_lt hdeg_pos one_pos)
  linarith
private theorem good_int (D : Script) {A : Op D.S D.K Gate} (hA : Op.Good D.n A)
    {p : Nat.Primes} (v : FinEmb D.K p) :
    Op.IntegralAt v A := by
  letI := D.field; letI := D.numberField; letI := D.idx; letI := D.ne
  letI : Fact p.val.Prime := ⟨p.property⟩
  refine Filter.Eventually.mono hA.integral (fun k hk i j g => ?_)
  apply norm_le_one_of_int_pc
  obtain ⟨P, hmon, hroot⟩ := hk i j g
  refine ⟨P, hmon, ?_⟩
  have h := congrArg v hroot
  rw [map_zero] at h
  have he : v.comp (algebraMap ℤ D.K) = algebraMap ℤ (PadicComplex p.val) := RingHom.ext_int _ _
  rw [Polynomial.hom_eval₂ P (algebraMap ℤ D.K) v, he] at h
  exact h
abbrev bp (σ : D.Br) := P.hot v (scriptProj D {σ})
lemma hot_comm {T : D.Bop} (hr : scriptBopRat D T) (x : ℝ) :
    Commute (P.hot v T) ((localFlow P v).act x) := by
  rw [localFlow_act]
  have h := scriptBopRat_lift (script_rat_pow D v.1 x)
  have e : scriptLift D (scriptPow D v.1 x) * T = T * scriptLift D (scriptPow D v.1 x) :=
    funext fun σ => (script_scalar_commute (script_scalar_pow D v.1 x) (T σ)).eq
  have h' := (P.sync h 0 0 v).comp (P.sync hr 0 0 v)
  erw [← P.act_mul h hr, e, P.act_mul hr h] at h'
  exact ((P.sync hr 0 0 v).comp (P.sync h 0 0 v)).unique h'
lemma base_send (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1) {T : D.Bop}
    (hr : scriptBopRat D T) (hi : Conjectures.Bsd.ShowCurtain.scriptBopIntegralAtFixed D T (VPlaceRep v.2)) :
    (P.hot v T).Sends (P.base v) (P.base v) := by
  have hzram : s.ram D v.1 = 0 := by
    unfold Stamp.ram
    rw [Conjectures.Bsd.ShaAvActivationPrimer.Interest.diffLog_eq_zero hu, mul_zero, zero_div]
  have he : P.enf v = P.base v := by
    have hram := P.ram v
    rw [hzram, Tower.Lat.down_zero] at hram
    exact le_antisymm hram (P.le_enf v)
  rw [← he]
  exact full.enf_maps hr _ hi
lemma bp_base (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1) (σ) :
    (bp P v σ).Sends (P.base v) (P.base v) := by
  apply base_send P v full hu (ratProj D _)
  intro τ
  rw [scriptProj_apply]
  split
  · exact good_int D (goodOne D) _
  · obtain ⟨_,_,_,hz⟩ := scriptBopRat_zero D τ
    change Op.Good D.n (_ * (0 : D.R)) at hz
    rw [mul_zero] at hz
    exact good_int D hz _
lemma send_shift {T : D.Bop} (hr : scriptBopRat D T) {N : (P.loc v).Lat}
    (h : (P.hot v T).Sends N N) (x : ℝ) :
    (P.hot v T).Sends ((localFlow P v).shift x N) ((localFlow P v).shift x N) := by
  intro y hy
  rw [flow_mem_shift, ← Tower.Hom.mul_apply, ← (hot_comm P v hr _).eq, Tower.Hom.mul_apply]
  exact h hy
lemma bp_sum : ∑ σ, bp P v σ = 1 := by
  have h := WC.Bundle.Sync.sum' (s := Finset.univ) (fun σ _ =>
    P.sync (ratProj D {σ}) 0 0 v)
  change (P.can 0).Sync (P.can 0) (∑ σ, P.pr {σ}) v (∑ σ, bp P v σ) at h
  erw [sum_proj P.toBAction] at h
  exact h.unique ((P.can 0).spec_id v).sync
lemma bp_sum_apply (x) : ∑ σ, bp P v σ x = x := by
  rw [← Tower.Hom.sum_apply, bp_sum, Tower.Hom.one_apply]
lemma bp_carries (σ X) : (bp P v σ).Carries (P.red v X) (P.red v (P.branch σ X)) :=
  (P.sync (ratProj D {σ}) 0 0 v).carries le_rfl
lemma bp_self (σ X) {x} (hx : x ∈ P.red v (P.branch σ X)) : bp P v σ x = x := by
  nth_rw 2 [← bp_sum_apply P v x]
  symm
  refine Finset.sum_eq_single σ ?_ (by simp)
  intro τ _ h
  have k := bp_carries P v τ _ hx
  rw [BAction.branch, BAction.branch, ← Hom.mul_map, (proj_ortho P.toBAction).mul h,
    Hom.zero_map] at k
  have bot : P.red v ⊥ = ⊥ := WC.Bundle.red_bot (P.can 0) v
  rw [bot] at k
  exact k
lemma red_le {X Y : P.obj.Cut} (h : X ≤ Y) : P.red v X ≤ P.red v Y :=
  (P.can 0).red_mono v h
lemma flow_stable {X : P.obj.Cut} (h : P.Stable X) :
    FlowStable (localFlow P v) (P.red v X) := by
  intro x
  rw [localFlow_act]
  exact (P.sync (scriptBopRat_lift (script_rat_pow D v.1 x)) 0 0 v).carries (h v.1 x)
section Window
variable {L K : (P.loc v).Lat} (hl : ∀ σ, (bp P v σ).Sends L L)
    (hk : ∀ σ, (bp P v σ).Sends K K)
def prWin (σ : D.Br) : Hom (L.window K) (L.window K) :=
  (bp P v σ).win (hl σ) (hk σ)
lemma win_ortho : Ortho (prWin P v hl hk) where
  sq σ := by
    have h := (P.sync (ratProj D {σ}) 0 0 v).comp (P.sync (ratProj D {σ}) 0 0 v)
    erw [← P.act_mul (ratProj D _) (ratProj D _), scriptProj_sq] at h
    have he := h.unique (P.sync (ratProj D {σ}) 0 0 v)
    apply Hom.ext
    intro y
    obtain ⟨x,rfl⟩ := L.cls_surj K y
    rw [Hom.mul_apply, prWin, Tower.Hom.win_cls, Tower.Hom.win_cls]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun he x.val))
  mul {σ τ} hne := by
    have h := (P.sync (ratProj D {σ}) 0 0 v).comp (P.sync (ratProj D {τ}) 0 0 v)
    erw [← P.act_mul (ratProj D _) (ratProj D _), scriptProj_mul_singleton,
      ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne), BAct.act_zero] at h
    have he := h.unique (WC.Sound.spec_zero (P.can 0) (P.can 0) v).sync
    apply Hom.ext
    intro y
    obtain ⟨x,rfl⟩ := L.cls_surj K y
    rw [Hom.mul_apply, prWin, prWin, Tower.Hom.win_cls, Tower.Hom.win_cls,
      Hom.zero_apply, ← map_zero (L.cls K)]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun he x.val))
lemma win_sum : ∑ σ, prWin P v hl hk σ = 1 := by
  apply Hom.ext
  intro y
  obtain ⟨x,rfl⟩ := L.cls_surj K y
  simp only [Hom.sum_apply, Hom.one_apply, prWin, Tower.Hom.win_cls, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa using bp_sum_apply P v x.val
lemma win_map {X} (h : P.Split X) (σ) :
    (prWin P v hl hk σ).map ((P.red v X).cut L K) =
      (P.red v (P.branch σ X)).cut L K := by
  apply Cut.ext
  intro y
  simp only [Hom.mem_map, prWin, Tower.Sub.mem_cut]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Tower.Hom.win_cls]; exact ⟨_,bp_carries P v σ _ hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,red_le P v (h σ) hx,rfl⟩,?_⟩
    rw [Tower.Hom.win_cls]
    exact congrArg _ (Subtype.ext (bp_self P v σ X hx))
include hl hk in
lemma win_len {X} (h : P.Split X) :
    len ((P.red v X).cut L K) = ∑ σ, len ((P.red v (P.branch σ X)).cut L K) := by
  rw [(win_ortho P v hl hk).len_eq_sum (win_sum P v hl hk)]
  · simp only [win_map P v hl hk h]
  · intro σ
    rw [Hom.Stable, win_map P v hl hk h]
    exact Tower.Sub.cut_mono (red_le P v (h σ)) ..
end Window
lemma gate_base (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1) (g : D.Br → Gate) :
    (P.hot v (gatesFixed D g)).Sends (P.base v) (P.base v) := by
  apply base_send P v full hu (gatesFixed_rat D g)
  exact fun σ => good_int D
    (op_good_gate (Fits.large D.S (n := D.n)) (g σ)).1 _
lemma hot_inv (g : D.Br → Gate) :
    Function.LeftInverse (P.hot v (gatesFixed D g⁻¹)) (P.hot v (gatesFixed D g)) := by
  have h := (P.sync (gatesFixed_rat D g⁻¹) 0 0 v).comp (P.sync (gatesFixed_rat D g) 0 0 v)
  erw [← P.act_mul (gatesFixed_rat D g⁻¹) (gatesFixed_rat D g),
    ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, P.act_one] at h
  exact fun x => DFunLike.congr_fun (h.unique ((P.can 0).spec_id v).sync) x
variable {L : (P.loc v).Lat} {g : D.Br → Gate}
  (h : (P.hot v (gatesFixed D g)).Sends L L)
  (k : (P.hot v (gatesFixed D g⁻¹)).Sends L L) (r : ℝ)
def see := (P.hot v (gatesFixed D g)).win h (h.down r)
lemma see_left : Function.LeftInverse (see P v k r) (see P v h r) := by
  intro y
  obtain ⟨x,rfl⟩ := L.cls_surj (L.down r) y
  rw [see, see, Tower.Hom.win_cls, Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (hot_inv P v g x.val))
include k in
lemma see_bij : Function.Bijective (see P v h r) := by
  refine ⟨(see_left P v h k r).injective, ?_⟩
  have e := hot_inv P v g⁻¹
  rw [inv_inv] at e
  intro y
  obtain ⟨x,rfl⟩ := L.cls_surj (L.down r) y
  refine ⟨see P v k r (L.cls _ x), ?_⟩
  rw [see, see, Tower.Hom.win_cls, Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (e x.val))
def wind := homRIso (see_bij P v h k r)
lemma wind_cut (X : P.obj.Cut) :
    wind P v h k r ((P.red v X).cut L (L.down r)) =
      (P.red v ((P.act (gatesFixed D g)).map X)).cut L (L.down r) := by
  have le : (see P v h r).map ((P.red v X).cut L (L.down r)) ≤
      (P.red v ((P.act (gatesFixed D g)).map X)).cut L (L.down r) := by
    intro y hy
    obtain ⟨_,hz,rfl⟩ := Hom.mem_map.mp hy
    obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
    rw [see, Tower.Hom.win_cls]
    exact Tower.Sub.mem_cut.mpr ⟨⟨_,h x.property⟩,(P.sync (gatesFixed_rat D g) 0 0 v).carries le_rfl hx,rfl⟩
  apply le_antisymm le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hy
  have inv : (P.act (gatesFixed D g⁻¹)).map ((P.act (gatesFixed D g)).map X) ≤ X := by
    rw [← Hom.comp_map, ← P.act_mul (gatesFixed_rat D _) (gatesFixed_rat D _),
      ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, P.act_one, Hom.id_map]
  refine Hom.mem_map.mpr ⟨_,Tower.Sub.mem_cut.mpr
    ⟨⟨_,k x.property⟩,(P.sync (gatesFixed_rat D _) 0 0 v).carries inv hx,rfl⟩,?_⟩
  rw [see,Tower.Hom.win_cls]
  have e := hot_inv P v g⁻¹
  rw [inv_inv] at e
  exact congrArg _ (Subtype.ext (e x.val))
lemma wind_fixed {R : (P.loc v).Lat} (hr : (P.hot v (gatesFixed D g)).Sends R R) :
    wind P v h k r (R.cut L (L.down r)) = R.cut L (L.down r) := by
  refine eq_of_len_eq ?_ ((wind P v h k r).len_eq _)
  intro y hy
  obtain ⟨_,hz,rfl⟩ := Hom.mem_map.mp hy
  obtain ⟨x,hx,rfl⟩ := Tower.Lat.mem_cut.mp hz
  rw [see,Tower.Hom.win_cls]
  exact Tower.Lat.mem_cut.mpr ⟨_,hr hx,rfl⟩
open Classical in
lemma bp_branch (σ : D.Br) (A : Set D.Br) :
    P.branch σ (P.pr A).range = if σ ∈ A then P.branch σ ⊤ else ⊥ := by
  classical
  rw [BAction.branch, Hom.range, ← Hom.comp_map, ← P.act_mul (ratProj D _) (ratProj D _),
    (scriptProj_commute D _ _).eq, scriptProj_mul_singleton]
  split_ifs <;> first | rfl | rw [BAct.act_zero,Hom.zero_map]
lemma base_steady : Steady (localFlow P v) (P.base v) := by
  intro x hx
  apply (flow_shift_le _).mpr
  rw [localFlow_act]
  exact P.pow_pos v hx
lemma shift_eq (x : ℝ) (L : (P.loc v).Lat) :
    boardShift P.toBoard v x L = (localFlow P v).shift x L := by
  have e : ∃ i : Tower.Iso (P.loc v) (P.loc v), i.hom = P.power v x ∧ i.inv = P.power v (-x) :=
    ⟨(localFlow P v).iso x,localFlow_act P v x,localFlow_act P v (-x)⟩
  rw [boardShift, dite_eq_left e]
  have he : e.choose = (localFlow P v).iso x := by
    have h := e.choose_spec
    generalize e.choose = i at h ⊢
    rw [← localFlow_act P v x, ← localFlow_act P v (-x)] at h
    rcases i with ⟨f,b,hf,hb⟩
    obtain ⟨rfl,rfl⟩ := h
    rfl
  rw [he]; rfl
section Burst
variable [TapeTheoryFull] (S : FoldedSqFull D) (a : S.menu)
  (w : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K)

lemma guard_full (σ) (m : Move D.K S.tape.Cut) (h : m.v ≠ scriptHere D w σ) :
    (S.slot a).branch σ ⊤ ≤ guardFull S a m w := by
  classical
  let A := {τ | scriptHere D w τ ≠ m.v}
  apply le_sup_of_le_right
  have e := bp_branch (S.slot a) σ A
  rw [ite_eq_left (show σ ∈ A from h.symm)] at e
  rw [← e, BAction.branch, Hom.range, ← Hom.comp_map,
      ← (S.slot a).act_mul (ratProj D _) (ratProj D _),
      (scriptProj_commute D _ _).eq, (S.slot a).act_mul (ratProj D _) (ratProj D _), Hom.comp_map]
  exact Hom.map_mono _ le_top

lemma guard_here (σ) (m : Move D.K S.tape.Cut) (h : m.v = scriptHere D w σ) :
    (S.slot a).branch σ (guardFull S a m w) = (S.slot a).branch σ (S.view a m.X) := by
  rw [guardFull, BAct.branch_sup, bp_branch, ite_eq_right, sup_bot_eq]
  exact fun ht => ht h.symm

lemma bases_cons (m : Move D.K S.tape.Cut) (B : S.tape.Hist) :
    basesWithFull S (m :: B) a w = if w.1 = m.v.1 then
      update (localFlow (S.slot a) w) (basesWithFull S B a w)
        ((S.slot a).red w (guardFull S a m w)) m.d else basesWithFull S B a w := by
  rw [basesWithFull, adjustFull_cons, shift_eq]; rfl

private lemma skips (σ) {A : S.tape.Hist} (h : A.At (· ≠ scriptHere D w σ)) (B : S.tape.Hist)
    {K} (m : Matches (localFlow (S.slot a) w) (bp (S.slot a) w σ) (basesWithFull S B a w) K) :
    Matches (localFlow (S.slot a) w) (bp (S.slot a) w σ) (basesWithFull S (A ++ B) a w) K := by
  induction A with
  | nil => exact m
  | cons x A ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem x hb))
    rw [List.cons_append, bases_cons]
    split
    · refine ih'.skip (fun y => ?_) x.nonneg
      have top : (S.slot a).red w ⊤ = ⊤ := WC.Bundle.red_top ((S.slot a).can 0) w
      exact red_le _ w (guard_full S a w σ x (h x List.mem_cons_self))
        (bp_carries _ w σ ⊤ (by rw [top]; trivial))
    · exact ih'

lemma burst_track {p} (hp : Unram D.K p) (b : FinEmb D.K p) (G : Levels)
    (f : VPlace D.K p → Fin G.n → S.tape.Cut)
    (split : ∀ v i, (S.slot a).Split (S.view a (f v i)))
    (X : Fin G.n → (S.slot a).obj.Cut) (split' : ∀ i, (S.slot a).Split (X i))
    (stable : ∀ i, (S.slot a).Stable (X i))
    (br : ∀ i σ, (S.slot a).branch σ (X i) =
      (S.slot a).branch σ (S.view a (f (VPlace.mk (b.comp σ)) i))) :
    let v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K := ⟨p,VPlace.mk b⟩
    Track (localFlow (S.slot a) v) G (fun j => basesWithFull S (G.rush f j) a v)
      (fun i => (S.slot a).red v (X i)) := by
  intro v
  refine track (bp (S.slot a) v) (bp_sum_apply _ _) (fun σ => ?_) (fun σ i m => ?_)
  · rw [G.rush_zero]
    have h := bp_base (S.slot a) v (S.full a) hp σ
    exact ⟨hot_comm _ _ (ratProj D {σ}), h, h, base_steady _ _⟩
  · let z := G.step f (VPlace.mk (b.comp σ)) i
    obtain ⟨l,r,e,hl,hr⟩ := G.burst_split f i (VPlace.mk (b.comp σ))
    rw [G.rush_succ, e, List.append_assoc, List.cons_append]
    apply skips S a v σ hl
    rw [bases_cons, ite_eq_left (show v.1 = z.v.1 from rfl)]
    refine (skips S a v σ hr _ m).both (U := (S.slot a).red v (guardFull S a z v))
      ?_ ?_ (flow_stable _ _ (stable i)) _
    · have h : (S.slot a).branch σ (guardFull S a z v) ≤ X i := by
        rw [guard_here S a v σ z rfl]
        exact (br i σ).ge.trans (split' i σ)
      exact fun _ hx => red_le _ v h (bp_carries _ v σ _ hx)
    · have h : (S.slot a).branch σ (X i) ≤ guardFull S a z v := by
        rw [br, guardFull]
        exact (split _ i σ).trans le_sup_left
      exact fun _ hx => red_le _ v h (bp_carries _ v σ _ hx)
end Burst
lemma branch_stable {X : P.obj.Cut} (h : P.Split X) (hc : ∀ σ, P.Cal (P.branch σ X)) :
    P.Stable X := by
  intro q x
  change (P.vert (scriptPow D q x)).map X ≤ X
  have e : (⨆ σ, P.branch σ X) = X := StageOrtho.iSup_map (sum_proj P.toBAction) h
  rw [← e, Hom.map_iSup]
  exact iSup_mono fun σ => (hc σ).stable q x

lemma split_len (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1)
    {X : P.obj.Cut} (h : P.Split X) (hc : ∀ σ, P.Cal (P.branch σ X)) {x : ℝ} (hx : 0 ≤ x) :
    len ((P.red v X).cut (P.base v) (shiftBases P x v (P.base v))) = x * (s.rate * len X) := by
  have hle : shiftBases P x v (P.base v) ≤ P.base v := base_steady P v hx
  have h1 := bp_base P v full hu
  have h2 := fun σ => send_shift P v (ratProj D {σ}) (h1 σ) x
  have ho : Ortho (fun σ : D.Br => P.pr {σ}) :=
    ⟨(proj_ortho P.toBAction).sq,(proj_ortho P.toBAction).mul⟩
  erw [win_len P v h1 h2 h, ho.len_eq_sum (sum_proj P.toBAction) h, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have e := local_idx P (hc σ) v x
  rw [Tower.Sub.idx_comm, Tower.Sub.idx_of_le _ hle, W.unit, div_one, neg_mul] at e
  exact neg_injective e

lemma split_paid (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1)
    {X Y : P.obj.Cut} (hc : IsCompl X Y) (ha : P.Split X) (hb : P.Split Y)
    (ca : ∀ σ, P.Cal (P.branch σ X)) (cb : ∀ σ, P.Cal (P.branch σ Y))
    {x : ℝ} (hx : 0 ≤ x) :
    let L := P.base v
    let R := shiftBases P x v L
    len ((P.red v X).cut L R) + len ((P.red v Y).cut L R) = len (⊤ : (L.window R).Cut) := by
  have hle : shiftBases P x v (P.base v) ≤ P.base v := base_steady P v hx
  have ht := local_idx P P.calibrated v x
  have rt : P.red v ⊤ = ⊤ := WC.Bundle.red_top (P.can 0) v
  rw [Tower.Sub.idx_comm, Tower.Sub.idx_of_le _ hle, W.unit, div_one, neg_mul, rt,
    Tower.Sub.cut_top] at ht
  dsimp only
  rw [split_len P v full hu ha ca hx, split_len P v full hu hb cb hx, ← mul_add, ← mul_add,
    len_sum hc]
  exact (neg_injective ht).symm

lemma maintain {G : Levels} {N : Fin (G.n + 1) → (P.loc v).Lat} {X : Fin G.n → P.obj.Cut}
    (path : Track (localFlow P v) G N (fun i => P.red v (X i)))
    (start : N 0 = P.base v) (full : Conjectures.Bsd.ShowCurtain.PlateFullFixed D P) (hu : Unram D.K v.1)
    (g : D.Br → Gate) (fixed : ∀ i, (P.act (gatesFixed D g)).map (X i) = X i)
    (j : Fin (G.n + 1)) :
    (P.hot v (gatesFixed D g)).Sends (N j) (N j) := by
  induction j using Fin.induction with
  | zero => rw [start]; exact gate_base P v full hu g
  | succ i ih =>
    rw [path.step]
    exact sends_update _ (hot_comm P v (gatesFixed_rat D g)) ih
      ((P.sync (gatesFixed_rat D g) 0 0 v).carries (fixed i).le)

end Chi
namespace SceneVExact
open Chi ChiExact
local instance nfV {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance galV {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)
local instance soundV (b : SceneVExact d) : b.S.W.Sound := b.S.sound

private lemma gate_good (D : Script) (g : Gate) :
    Op.Good D.n (Op.gate (S := D.S) (K := D.K) g) :=
  (op_good_gate (Fits.large D.S (n := D.n)) g).1

abbrev gateOp (D : Script) (g : Gate) : D.R := Op.gate g
lemma realize_act (g : Gate) (x : FoldedSqFull.State c.S.toFoldedSqFull) (t : ℝ) :
    realize c.S.toFoldedSqFull c.slot (cut (c.S.meter.act g x) t) =
    (c.P.vert (gateOp d.script g)).map (realize c.S.toFoldedSqFull c.slot (cut x t)) := by
  letI := d.script.idx
  letI := d.script.ne
  have hg := gate_good d.script g
  have h := (c.S.tie.show_grade c.slot (state_good' c.S.toFoldedSqFull (cut x t)) c.S.tie.bot hg).2
  rw [sup_bot_eq, coreFixed_view_bot c.S.tie.toCoreFixed
    (fun a _ h => len_view c.S.toFoldedSqFull a h) c.slot, sup_bot_eq] at h
  rw [Meter.act, gateAct_cut', c.S.action, realize, coe_motion', Tp.motion_apply]
  exact h

lemma branch_route (x : FoldedSqFull.State c.S.toFoldedSqFull) (g t σ) :
    c.P.branch σ (cut (routeFixed c.P.toBAction g (c.showFlag x)) t) =
    c.P.branch σ (realize c.S.toFoldedSqFull c.slot (cut (c.S.meter.act (g σ) x) t)) := by
  rw [cut_routeFixed, c.cut_showPV, c.realize_act,
    BAct.branch_act _ _ (ratProj _ _) (gatesFixed_rat _ _) (scriptBopRat_lift (op_rat_gate _)),
    BAct.branch_act _ _ (ratProj _ _) (scriptBopRat_lift (op_rat_gate _))
      (scriptBopRat_lift (op_rat_gate _))]
  rfl

lemma split_route (x : FoldedSqFull.State c.S.toFoldedSqFull) (g t) :
    c.P.Split (cut (routeFixed c.P.toBAction g (c.showFlag x)) t) := by
  rw [cut_routeFixed, c.cut_showPV]
  intro σ
  rw [BAction.branch, ← Hom.mul_map,
    (BAct.pr_commute c.P.toBAction _ (ratProj _ _) (gatesFixed_rat _ _)).eq, Hom.mul_map]
  exact Hom.map_mono _ (c.S.tie.split _ (state_good' _ _) σ)

lemma cal_route (x : FoldedSqFull.State c.S.toFoldedSqFull) (g t σ) :
    c.P.Cal (c.P.branch σ (cut (routeFixed c.P.toBAction g (c.showFlag x)) t)) := by
  rw [c.branch_route]
  exact c.S.tie.cal_branch _ _ (state_good' _ _)

def cuts (v : VPlace d.K d.arena.p) (i : Fin (gridV u c.q).n) : c.S.tape.Cut :=
  (cut (c.dose.Q v) (c.dose.g.val i.succ) : c.S.states).val

variable (w : FinEmb d.K d.arena.p)
abbrev placeV : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace d.K := ⟨d.arena.p,VPlace.mk w⟩
def walk (j : Fin ((gridV u c.q).n + 1)) :=
  basesWithFull c.S.toFoldedSqFull ((gridV u c.q).rush c.cuts j) c.slot (placeV w)

lemma walk_zero : c.walk w 0 = c.P.base (placeV w) := by rw [walk, Levels.rush_zero]; rfl

abbrev charged := (c.dose.can c.slot c.slot.val.width).base (placeV w)
lemma walk_last : c.walk w (Fin.last _) = c.charged w := by
  unfold walk
  have e : c.dose.hist = (gridV u c.q).rounds c.cuts := c.dose.hist_eq.trans (charges_eq' _ _ _)
  rw [← Levels.rounds, ← e]
  rfl

namespace Duo
variable {c} (m : c.Duo)
abbrev A (t : ℝ) := c.P.red (placeV w) (cut (m.fst w) t)
abbrev fieldCut (i : Fin (gridV u c.q).n) :=
  cut (m.fst w) (pullV u c.q ((gridV u c.q).val i.succ))

lemma path :
    Track (localFlow c.P (placeV w)) (gridV u c.q) (c.walk w)
      (fun i => m.A w (pullV u c.q ((gridV u c.q).val i.succ))) := by
  refine burst_track c.S.toFoldedSqFull c.slot d.arena.unram w (gridV u c.q) c.cuts
    (fun _ _ => c.S.tie.split _ (state_good' _ _)) (m.fieldCut w)
    (fun _ => c.split_route _ _ _) (fun _ => branch_stable c.P (c.split_route _ _ _) (c.cal_route _ _ _))
    (fun i σ => ?_)
  rw [fieldCut, fst, src, c.branch_route, m.send, cuts]
  erw [c.cut_dose (VPlace.mk (w.comp σ)) i]
  rfl

lemma at_sample {t : ℝ} (ht : t ∈ Set.Icc (-u.P) u.P) :
    ∃ x, Sampler u c.q (localFlow c.P (placeV w)) (c.walk w) (m.A w) t x :=
  sample (m.path w) (fun _ _ le => red_le c.P _ (antitone_cut' _ le))
    (flow_stable c.P _ (branch_stable c.P (c.split_route _ _ _) (c.cal_route _ _ _))) ht

lemma ripple_cut (a : d.script.Br → c.α → pΓ u) (t : ℝ) :
    (c.P.act (gatesFixed d.script (c.ripple w a))).map (cut (m.fst w) t) = cut (m.fst w) t := by
  have e : routeFixed c.P.toBAction (c.ripple w a) (m.fst w) = m.fst w := by
    rw [fst, ← routeFixed_mul, m.conjugate]
    apply cut_ext'
    intro r
    suffices he : ∀ σ, c.P.branch σ (cut (routeFixed c.P.toBAction
        (m.g w * fun σ => c.l.shift (a σ ∘ c.tag m.v)) m.src) r) =
        c.P.branch σ (cut (routeFixed c.P.toBAction (m.g w) m.src) r) by
      apply le_antisymm
      · apply StageOrtho.le_of_map_le (sum_proj c.P.toBAction)
        exact fun σ => (he σ).le.trans (c.split_route _ _ _ σ)
      · apply StageOrtho.le_of_map_le (sum_proj c.P.toBAction)
        exact fun σ => (he σ).ge.trans (c.split_route _ _ _ σ)
    all_goals
      intro σ
      rw [src, c.branch_route, c.branch_route, Pi.mul_apply, Meter.act, gateAct_mul']
      have he : c.S.meter.act (c.l.shift (a σ ∘ c.tag m.v)) (c.marker m.v) = c.marker m.v := by
        rw [marker, Meter.act, gateAct_dil']
        exact congrArg _ (Chi.act_read c.S.meter _ (c.balanced m.v) (c.balanced m.v)
          (fun x => congrArg (c.tag m.v) (PulseBounds.mark_shift _ _ x)))
      rw [Meter.act] at he
      rw [he]
  rw [← cut_routeFixed, e]

include m in
lemma ripple_send (a) :
    (c.P.hot (placeV w) (gatesFixed d.script (c.ripple w a))).Sends (c.charged w) (c.charged w) := by
  rw [← c.walk_last]
  exact maintain c.P _ (X := m.fieldCut w) (m.path w) (c.walk_zero w) c.full d.arena.unram
    _ (fun _ => m.ripple_cut w a _) _

end Duo
open Conjectures.Bsd.ShaAvActivationPrimer
def dive : ℝ := max 0 (- (actSlot c.q).lo d.arena.p (- (3 * cashV u c.q)))
lemma dive_nn : 0 ≤ c.dive := le_max_left ..

abbrev cover (x : ℝ) :=
  ((localFlow c.P (placeV w)).shift x (c.P.base (placeV w))).cut (c.charged w)
    ((c.charged w).down (bigP u))

namespace Duo
variable {c} (m : c.Duo)
include m in
lemma ripple_inv (a) :
    (c.P.hot (placeV w) (gatesFixed d.script (c.ripple w a)⁻¹)).Sends
      (c.charged w) (c.charged w) := by
  rw [← c.walk_last]
  refine maintain c.P _ (X := m.fieldCut w) (m.path w) (c.walk_zero w) c.full d.arena.unram
    _ (fun i => ?_) _
  unfold fieldCut
  refine (congrArg (c.P.act (gatesFixed d.script (c.ripple w a)⁻¹)).map
    (m.ripple_cut w a _).symm).trans ?_
  rw [← Hom.comp_map, ← c.P.act_mul (gatesFixed_rat _ _) (gatesFixed_rat _ _),
    ← gatesFixed_mul, inv_mul_cancel, gatesFixed_one, c.P.act_one, Hom.id_map]

def breeze (a) := wind c.P (placeV w) (m.ripple_send w a) (m.ripple_inv w a) (bigP u)

lemma breeze_screen (a) (x : c.Flag) :
    c.screen w (routeFixed c.P.toBAction (c.ripple w a) x) =
    (push (m.breeze w a) (c.screen w x) : c.ScreenFlag w) := by
  apply cut_ext'
  intro t
  erw [c.cut_screen, cut_routeFixed, push_cut (X := c.ScreenFlag w) (Y := c.ScreenFlag w) (riso_toPush (m.breeze w a)), c.cut_screen]
  exact (wind_cut c.P _ (m.ripple_send w a) (m.ripple_inv w a) _ _).symm

lemma cover_fixed (a x) : m.breeze w a (c.cover w x) = c.cover w x :=
  wind_fixed c.P _ _ _ _ (send_shift c.P _ (gatesFixed_rat _ _)
    (gate_base c.P _ c.full d.arena.unram _) x)

lemma col_dest (r t : ℝ) :
    gap ⊤ (c.critical.trace (placeV w) r (cut (m.fst w) t) ⊔
      c.critical.trace (placeV w) r (cut (m.snd w) (-t))) = m.col r w t := by
  let h := gate_base c.P (placeV w) c.full d.arena.unram (m.g w)
  let k := gate_base c.P (placeV w) c.full d.arena.unram (m.g w)⁻¹
  let j := wind c.P (placeV w) h k r
  have e (X : c.Cut) :
      c.critical.trace (placeV w) r ((c.P.act (gatesFixed _ (m.g w))).map X) =
      j (c.critical.trace (placeV w) r X) := (wind_cut c.P _ h k r X).symm
  erw [fst, snd, cut_routeFixed, cut_routeFixed, e, e, ← j.toOrderIso.map_sup,
    gap, top_inf_eq, j.len_eq, col, gap, top_inf_eq]
  rfl

lemma gap_sample {t x : ℝ}
    (h : Sampler u c.q (localFlow c.P (placeV w)) (c.walk w) (m.A w) t x) :
    gap (c.dose.bar c.slot w (bigP u) (cut (m.snd w) (-t))) (c.cover w x) ≤
      m.col c.dive w t := by
  have wt := h.weighted
  rw [c.walk_last, c.walk_zero] at wt
  have le := (m.path w).shrink (Fin.last _)
  rw [c.walk_last, c.walk_zero] at le
  rw [← m.col_dest]
  have paid := split_paid c.P (placeV w) c.full d.arena.unram ((m.destination w).compl t)
    (c.split_route _ _ _) (c.split_route _ _ _) (c.cal_route _ _ _) (c.cal_route _ _ _) h.nonneg
  apply leak_long wt le _ _ paid
  exact ((c.P.base (placeV w)).down_anti ((neg_le_neg
    (stamp_lo_mono (actSlot c.q) d.arena.p (neg_le_neg h.bound))).trans
    (le_max_right _ _))).trans (local_shift_hi c.P (placeV w) x)

private lemma sample_window {t : ℝ} (ht : t ∈ band u.base) :
    t ∈ Set.Icc (-u.P) u.P ∧ t + 10 / u.L ∈ Set.Icc (-u.P) u.P := by
  have hl : 10 ≤ u.L := pConst_le_L u.base (by norm_num)
  have hs : scope u.base ≤ u.L := by
    change u.L ^ (0.1 : ℝ) ≤ u.L
    exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have h2 : u.X ^ 2 ≤ u.P := by
    rw [pP_eq_bigP, bigP, ← Real.rpow_natCast u.X 2]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_X u) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) u.dim])
  have hX := L_le_X u
  have hP : scope u.base + 1 ≤ u.P := by nlinarith
  have hd := (div_le_one (pL_pos_V u)).mpr hl
  have hn := div_nonneg (by norm_num : (0:ℝ) ≤ 10) (pL_pos_V u).le
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

set_option maxRecDepth 4096 in
lemma shield (t : ℝ) (ht : t ∈ band u.base) :
    ∃ x, gap (c.dose.bar c.slot w (bigP u) (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive w t ∧
      len (c.dose.bar c.slot w (bigP u) (cut (m.fst w) t) ⊓ c.cover w x) ≤
        scale c.q * u.P / u.L ^ (0.9:ℝ) := by
  obtain ⟨ht₁,ht₂⟩ := sample_window (u := u) ht
  obtain ⟨x,h⟩ := m.at_sample w ht₁
  obtain ⟨y,k⟩ := m.at_sample w ht₂
  refine ⟨x,m.gap_sample w h,?_⟩
  have hp : Real.log (placeV w).1.val ≤ 2 * bigP u := by rw [← pP_eq_bigP]; exact d.arena.p_small
  have hm := sampler_miss c.P (placeV w) (c.walk_zero w) hp h k
  rw [c.walk_last, c.walk_zero] at hm
  let a (r : ℝ) := c.dose.bar c.slot w (bigP u) (cut (m.fst w) r)
  have miss : a (t + 10 / u.L) ⊓ c.cover w x = ⊥ := hm
  have le : t ≤ t + 10 / u.L := le_add_of_nonneg_right (div_nonneg (by norm_num) (pL_pos_V u).le)
  have e := (sub_le_gap _ _).trans (gap_inf_right_le (a t) (a (t+10/u.L)) (c.cover w x))
  rw [miss, len_bot, sub_zero, gap, inf_eq_right.mpr ((c.screen_grade w).mono
    (antitone_cut' (m.fst w) le))] at e
  refine e.trans ?_
  dsimp only [a]
  erw [(c.screen_grade w).len_eq, (c.screen_grade w).len_eq, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((m.destination w).forward.bounds le) (pP_pos_V u).le).trans ?_
  rw [c.rate_flag, add_sub_cancel_left,
    show u.P * (scale c.q * 0.1 * (10 / u.L)) = scale c.q * u.P / u.L by ring]
  have hs := scale_pos c.q
  have hp' := pP_pos_V u
  have hl := pL_pos_V u
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_self_of_one_le (pConst_le_L u.base (by norm_num)) (by norm_num))

set_option maxRecDepth 4096 in
lemma screen_rate : rate (c.ScreenFlag w) ≤ scale c.q * u.P := by
  rw [trace_rate (X := c.Flag) (Y := c.ScreenFlag w) (c.screen_grade w), c.rate_flag]
  rw [mul_comm u.P, mul_right_comm]
  exact mul_le_of_le_one_right (mul_nonneg (scale_pos c.q).le (pP_pos_V u).le) (by norm_num)

set_option maxRecDepth 4096 in
lemma leakage (a) :
    Leakage u.base (scale c.q * u.P) (c.screen w (m.fst w)) (c.screen w (m.snd w))
      (m.breeze w a) (m.col c.dive w) where
  nonneg := mul_nonneg (scale_pos c.q).le (pP_pos_V u).le
  auto := riso_embed (m.breeze w a)
  tail_f := ((m.destination w).forward.through (Y := c.ScreenFlag w) (c.screen_grade w)).tail.trans
    (div_le_div_of_nonneg_right (screen_rate (c := c) w) (Real.rpow_pos_of_pos (pL_pos_V u) _).le)
  tail_n := ((m.destination w).back.through (Y := c.ScreenFlag w) (c.screen_grade w)).tail.trans
    (div_le_div_of_nonneg_right (screen_rate (c := c) w) (Real.rpow_pos_of_pos (pL_pos_V u) _).le)
  center := (m.destination w).center (Y := c.ScreenFlag w) (c.screen_grade w)
  integrable := m.col_int _ _ c.dive_nn
  shield t ht := by
    dsimp only
    rw [c.cut_screen, c.cut_screen, rate_F']
    obtain ⟨x,hx⟩ := m.shield w t ht
    exact ⟨Chi.len_sum_through (c.screen_grade w) ((m.destination w).compl t),
      _, m.cover_fixed w a x, hx⟩

open MeasureTheory Set
open scoped ENNReal
lemma leak_ave (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
    (∑ w, u.L * leakIntegral u.base (m.col c.dive w)) /
      (Fintype.card (FinEmb d.K d.arena.p) : ℝ) ≤ scale c.q * u.X ^ 10 := by
  have hi := fun w => m.col_int c.dive w c.dive_nn
  simp only [← Finset.mul_sum, mul_div_assoc, leakIntegral,
    ← integral_finsetSum _ (fun w _ => hi w), ← integral_div]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_finsetSum _ (fun w _ => hi w)).div_const _)
    (integrable_const (scale c.q * u.L ^ 4)) measurableSet_Icc ?_) (pL_pos_V u).le).trans ?_
  · intro t _
    simpa using (m.col_ave c.dive t).trans low
  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr (neg_le_self (scope_pos u.base).le))]
    have hl := pL_pos_V u
    have hs := scale_pos c.q
    have hX := one_le_X u
    have he : scope u.base ≤ u.L :=
      Real.rpow_le_self_of_one_le (pConst_le_L u.base (by norm_num)) (by norm_num)
    have h2 : 2 ≤ u.X := (show (2:ℝ) ≤ u.L from pConst_le_L u.base (by norm_num)).trans (L_le_X u)
    calc
      _ ≤ u.L * ((u.L - -u.L) * (scale c.q * u.L ^ 4)) := by
        gcongr <;> linarith
      _ = scale c.q * (2 * u.L ^ 6) := by ring
      _ ≤ scale c.q * (u.X * u.X ^ 6) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 (pow_le_pow_left₀ hl.le (L_le_X u) 6)
          (by positivity) (by linarith)) hs.le
      _ ≤ scale c.q * u.X ^ 10 := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 7 ≤ 10)) hs.le

end Duo
private lemma size_slack (u : Param) {x : ℝ} (hx : 0 ≤ x) (a b c : ℝ)
    (hab : 0.001 ≤ b - a) (hc : c ≤ 1e6) :
    c * (x * u.L ^ a) ≤ x * u.L ^ b := by
  have h := Real.log_le_log (Real.exp_pos _) (pExp_le_L u)
  rw [Real.log_exp] at h
  have hp := pL_pos u
  have hs : c ≤ u.L ^ (b - a) := by
    rw [Real.rpow_def_of_pos hp]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hc, mul_le_mul h hab (by norm_num : (0:ℝ) ≤ 0.001) (by linarith only [h])]
  rw [Real.rpow_sub hp] at hs
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hs) hx

set_option maxRecDepth 4096 in
private lemma size_bound {Y : c.Flag} (seed : c.PulseV Y) (m : c.Duo)
    (p : pair Y (m.fst w) = 0) :
    u.P * size (cadd Y (m.fst w)) ^ 2 ≤ scale c.q * u.P * u.L ^ (0.02:ℝ) := by
  have k := (m.destination w).small
  rw [c.rate_flag] at k
  rw [size_sq_cadd, p, mul_right_comm (scale c.q) u.P, mul_comm _ u.P]
  apply mul_le_mul_of_nonneg_left _ (pP_pos_V u).le
  have hL : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have hs := scale_pos c.q
  have h := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 0.001)
  have h' := size_slack u.base hs.le 0.001 0.02 2 (by norm_num) (by norm_num)
  linarith only [seed.size_sq, k, h', mul_le_mul_of_nonneg_left h hs.le, hs]

set_option maxRecDepth 4096 in
lemma quiet_of_pulse (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.PulseV Y) : c.Quiet Y := by
  obtain ⟨m⟩ := c.duo_exists
  refine ⟨fun w => u.L * leakIntegral u.base (m.col c.dive w),
    fun w => mul_nonneg (pL_pos_V u).le (m.leakage w 0).leak_nonneg,
    m.leak_ave low, fun w a => ?_⟩
  rw [m.breeze_screen]
  obtain ⟨n,p⟩ := m.orthos seed w
  have hs := scale_pos c.q
  have hp := pP_pos_V u
  have hl := pL_pos_V u
  have h₁ : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  refine (Leakage.transport_push (X := c.ScreenFlag w) (Y := c.Flag) (y := Y)
    (f := m.fst w) (n := m.snd w) (r := c.dose.bar c.slot w (bigP u))
    (m.leakage w a) (c.screen_grade w) (m.destination w).eq n p
    (c.size_bound w seed m p) ?_).trans (add_le_add ?_ le_rfl)
  · dsimp only
    change dist (push (m.breeze w a) (c.screen w (cadd Y (m.fst w))) : c.ScreenFlag w)
      (c.screen w (cadd Y (m.fst w))) ^ 2 ≤ _
    rw [← m.breeze_screen]
    refine (push_dist_sq_le (X := c.Flag) (Y := c.ScreenFlag w)
      (grade_toPush (c.screen_grade w)) _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (m.absorb seed w a) hp.le).trans ?_
    rw [← mul_div_assoc, mul_comm u.P]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))

end SceneVExact
end Conjectures.Bsd.ShaAccessExact
namespace Conjectures.Bsd.ShaAvActivationPrimer
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
/-- The pulse-to-quiet implication for the original support-based gate action. -/
theorem pulseTheoryV_uncond [TapeTheoryFull] [FlagTheory.{1}] :
    Conjectures.Bsd.ShaAvActivationPrimer.PulseTheoryV where
  quiet {_u _d c} low {_Y} seed := c.quiet_of_pulse low seed

end Conjectures.Bsd.ShaAvActivationPrimer
