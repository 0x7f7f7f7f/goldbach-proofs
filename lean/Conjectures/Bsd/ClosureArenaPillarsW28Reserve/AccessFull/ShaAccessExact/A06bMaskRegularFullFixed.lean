import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense

/- Copyright (c) 2026 Contributors. SPDX-License-Identifier: Apache-2.0
Adapted from ShowCurtain/FsCharged.lean and openai/math ShaFiniteness/Fs
at 25d68c071b4859f800ddbe07a3d51f37830104d2. Specialize the index
decomposition to views to track degree at arbitrary width. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask.FeeWidth
open Conjectures.Bsd.ShowCurtain
open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj Tower WC
private theorem lat_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem cut_ext_fg {C : Stage} {X : C.Obj} {U V : X.Cut}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem sub_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {U V : T.Sub}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem linear_of_monotone_add (f : ℝ →+ ℝ) (hf : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hrat : ∀ q : ℚ, f (q : ℝ) = f 1 * (q : ℝ) := fun q => by
    have h1 : (q.den : ℝ) * f (q : ℝ) = (q.num : ℝ) * f 1 := by
      have hden : (q.den : ℕ) • f (q : ℝ) = f ((q.den : ℕ) • (q : ℝ)) := (map_nsmul f _ _).symm
      have hnum : (q.num : ℤ) • f 1 = f ((q.num : ℤ) • (1 : ℝ)) := (map_zsmul f _ _).symm
      rw [nsmul_eq_mul] at hden
      rw [zsmul_eq_mul] at hnum
      rw [hden, hnum]
      congr 1
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_def]
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      field_simp [hd]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have h2 : f (q : ℝ) = f 1 * ((q.num : ℝ) / (q.den : ℝ)) := by
      field_simp [hd]; linarith
    rwa [← Rat.cast_def] at h2
  have hpos : 0 ≤ f 1 := by simpa using hf (zero_le_one : (0 : ℝ) ≤ 1)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (show x < x + ε / (f 1 + 1) by
      exact lt_add_of_pos_right _ (div_pos hε (by linarith)))
    have h1 : f x ≤ f 1 * (q : ℝ) := (hf hxq.le).trans_eq (hrat q)
    have h2 : f 1 * (q : ℝ) ≤ f 1 * x + ε := by
      have hlt : f 1 * ((q : ℝ) - x) ≤ f 1 * (ε / (f 1 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      have hle : f 1 * (ε / (f 1 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < f 1 + 1)]; nlinarith
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hqgt, hqx⟩ := exists_rat_btwn (show x - ε / (f 1 + 1) < x by
      exact sub_lt_self _ (div_pos hε (by linarith)))
    have h1 : f 1 * (q : ℝ) ≤ f x := (hrat q).symm.trans_le (hf hqx.le)
    have h2 : f 1 * x ≤ f 1 * (q : ℝ) + ε := by
      have hlt : f 1 * (x - (q : ℝ)) ≤ f 1 * (ε / (f 1 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      have hle : f 1 * (ε / (f 1 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < f 1 + 1)]; nlinarith
      linarith
    linarith

private theorem flow_shift_add {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x y : ℝ) (L : T.Lat) :
    F.shift (x + y) L = F.shift x (F.shift y L) :=
  lat_ext_fg fun z => by
    change F.act (-(x + y)) z ∈ L ↔ F.act (-y) (F.act (-x) z) ∈ L
    have he : F.act (-(x + y)) = (F.act (-y)).comp (F.act (-x)) := by
      rw [← F.add]; congr 1; ring
    rw [he]; rfl

private theorem flow_shift_zero {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (L : T.Lat) :
    F.shift 0 L = L :=
  lat_ext_fg fun z => by
    change F.act (-0) z ∈ L ↔ z ∈ L
    rw [neg_zero, F.zero]; rfl

private theorem flow_shift_down {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x t : ℝ) (L : T.Lat) :
    F.shift x (L.down t) = (F.shift x L).down t :=
  lat_ext_fg fun z => by
    obtain ⟨y, rfl⟩ := (T.roll t).surjective z
    change F.act (-x) (T.roll t y) ∈ L.down t ↔ T.roll t y ∈ (F.shift x L).down t
    rw [(F.act (-x)).map_roll, Lat.roll_mem_down, Lat.roll_mem_down]
    rfl

private theorem flow_shift_le {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {x : ℝ} {L K : T.Lat} :
    F.shift x L ≤ K ↔ (F.act x).Sends L K := by
  constructor
  · intro h z hz
    exact h (by
      change F.act (-x) (F.act x z) ∈ L
      have : (F.act (-x)).comp (F.act x) = T.id := by
        rw [← F.add, neg_add_cancel, F.zero]
      rwa [show F.act (-x) (F.act x z) = ((F.act (-x)).comp (F.act x)) z from rfl, this])
  · intro h z hz
    have : (F.act x).comp (F.act (-x)) = T.id := by
      rw [← F.add, add_neg_cancel, F.zero]
    have hy : F.act x (F.act (-x) z) ∈ K := h hz
    change ((F.act x).comp (F.act (-x))) z ∈ K at hy
    rwa [this] at hy

private theorem flow_idx_shift_self {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L K : T.Lat) :
    U.idx (F.shift x L) (F.shift x K) = U.idx L K := by
  have h1 := (F.iso x).idx_sub U L K
  have hs : (F.iso x).sub U = U := sub_ext_fg fun z => by
    constructor
    · intro hz
      have := h x _ hz
      change ((F.act x).comp (F.act (-x))) z ∈ U at this
      rwa [← F.add, add_neg_cancel, F.zero] at this
    · exact fun hz => h (-x) z hz
  rw [hs] at h1
  exact h1

theorem flow_idx_shift {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) {U : T.Sub} (h : ∀ d x, x ∈ U → F.act d x ∈ U)
    (x : ℝ) (L : T.Lat) :
    U.idx L (F.shift x L) = F.response U * x := by
  have hlat : ∀ y L' K', U.idx L' (F.shift y L') = U.idx K' (F.shift y K') := fun y L' K' => by
    have a := U.idx_add L' K' (F.shift y L')
    have b := U.idx_add K' (F.shift y K') (F.shift y L')
    rw [flow_idx_shift_self F h y K' L', U.idx_comm K' L'] at b
    linarith
  let f : ℝ →+ ℝ :=
    { toFun := fun y => U.idx 0 (F.shift y 0)
      map_zero' := by rw [flow_shift_zero, Sub.idx_self]
      map_add' := fun a b => by
        rw [← U.idx_add 0 (F.shift a 0), flow_shift_add, flow_idx_shift_self F h] }
  have mono : Monotone f := by
    obtain ⟨K, hK⟩ := F.pos
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ U.idx 0 (F.shift (b - a) 0)
    rw [hlat (b - a) 0 K]
    exact U.idx_nonneg ((flow_shift_le F).mpr (hK _ (sub_nonneg.mpr hab)))
  rw [hlat x L 0]
  exact linear_of_monotone_add f mono x

section
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
theorem board_cal_idx_shift (P : Board D W s) {X : P.obj.Cut}
    (hc : P.Cal X) (u : FinPlace D.K) (x : ℝ) (L : (P.loc u).Lat) :
    (P.red u X).idx L (boardShift P u x L) = s.rate * len X * x := by
  obtain ⟨Fu, hFu_act, hFu_resp⟩ := hc.eq u
  have hFu_eq : Fu = boardFlow P u := by
    have hact : Fu.act = (boardFlow P u).act := funext hFu_act
    cases Fu
    dsimp only [boardFlow] at hact
    subst hact
    rfl
  rw [hFu_eq] at hFu_resp
  have hidx := flow_idx_shift (boardFlow P u)
    (fun d _ hx => (P.sync (sc_rat_lift D (sc_rat_pow D u.1 d)) 0 0 u).carries (hc.stable u.1 d) hx)
    x L
  rw [show (boardFlow P u).response (P.red u X) =
    (P.red u X).idx 0 ((boardFlow P u).shift 1 0) from rfl] at hFu_resp
  exact hidx.trans (congrArg (· * x) hFu_resp)

private theorem vert_pow_comp (P : Board D W s) (q : Nat.Primes) (x y : ℝ) :
    (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q y)) =
      P.vert (scriptPow D q (x + y)) := by
  change (P.act _).comp (P.act _) = _
  rw [← P.act_mul (sc_rat_lift D (sc_rat_pow D q x)) (sc_rat_lift D (sc_rat_pow D q y)),
    show scriptLift D (scriptPow D q x) * scriptLift D (scriptPow D q y) =
      scriptLift D (scriptPow D q x * scriptPow D q y) from rfl,
    ← sc_pow_add]

private theorem vert_pow_inv_left (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q (-x)) (P.vert (scriptPow D q x) y) = y := by
  have h : (P.vert (scriptPow D q (-x))).comp (P.vert (scriptPow D q x)) = P.obj.id := by
    rw [vert_pow_comp, neg_add_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

private theorem vert_pow_inv_right (P : Board D W s) (q : Nat.Primes) (x : ℝ) (y : P.obj) :
    P.vert (scriptPow D q x) (P.vert (scriptPow D q (-x)) y) = y := by
  have h : (P.vert (scriptPow D q x)).comp (P.vert (scriptPow D q (-x))) = P.obj.id := by
    rw [vert_pow_comp, add_neg_cancel, sc_pow_zero]; exact P.act_one
  exact DFunLike.congr_fun h y

end
variable {D : Script} [TapeTheoryFull]
private theorem sc_ortho_pr (S : SquareFull D) (s : S.menu) :
    Ortho (fun σ : D.Br => (S.slot s).pr {σ}) ∧
      ∑ σ : D.Br, (S.slot s).pr {σ} = (S.slot s).obj.id := by
  constructor
  · refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ}),
        sc_proj_mul_singleton,
        ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  · classical
    have a : ∀ F : Finset D.Br, scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ F, scriptProj D {σ}) = ∑ σ ∈ F, (S.slot s).pr {σ} := fun F => by
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          simp; have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a F ha ihF =>
        have hr : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ F, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ihF.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hr, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (sc_rat_proj D {a}) ihF.1, ihF.2]
    have h := (a Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h; exact h.symm

private theorem sc_view_eq_iSup_branch {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X) :
    view s X = ⨆ σ : D.Br, (S.slot s).branch σ (view s X) := by
  exact (Ortho.iSup_map (sc_ortho_pr S s).2 (H.split s hx)).symm

theorem sc_view_stable_pow {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (q : Nat.Primes) (d : ℝ) :
    ((S.slot s).vert (scriptPow D q d)).Stable (view s X) := by
  change ((S.slot s).vert (scriptPow D q d)).map (view s X) ≤ view s X
  rw [sc_view_eq_iSup_branch H s hx, Hom.map_iSup]
  refine iSup_le fun σ => ?_
  have hst := (H.cal_branch s σ hx).stable q d
  exact hst.trans (le_iSup (fun τ => (S.slot s).branch τ (view s X)) σ)

set_option maxHeartbeats 1200000 in
theorem view_idx_shift_general {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut}
    (hx : Good X) (u : FinPlace D.K)
    {L : ((S.slot s).loc u).Lat}
    (hL : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends L L) (d : ℝ) :
    ((S.slot s).red u (view s X)).idx L (boardShift (S.slot s).toBoard u d L) =
      s.val.rate * len (view s X) * d := by
  classical
  let K := boardShift (S.slot s).toBoard u d L
  have hK : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends K K := fun σ x hx => by
    change (S.slot s).power u (-d) ((S.slot s).hot u (scriptProj D {σ}) x) ∈ L
    have hc : ((S.slot s).power u (-d)).comp ((S.slot s).hot u (scriptProj D {σ})) =
        ((S.slot s).hot u (scriptProj D {σ})).comp ((S.slot s).power u (-d)) := by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 (-d))) (sc_rat_proj D {σ}),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_lift D (sc_rat_pow D u.1 (-d)))]
      congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D u.1 (-d)) _).eq
    rw [show ((S.slot s).power u (-d)) (((S.slot s).hot u (scriptProj D {σ})) x) =
      ((S.slot s).hot u (scriptProj D {σ})) (((S.slot s).power u (-d)) x) from DFunLike.congr_fun hc x]
    exact hL σ hx
  obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
  have hsplit_g := H.split s hx
  have hbr_cal := fun σ => H.cal_branch s σ hx
  have hlen_split : ∀ (A B : ((S.slot s).loc u).Lat)
      (hA : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends A A)
      (hB : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends B B),
      len (((S.slot s).red u (view s X)).cut A B) =
        ∑ σ : D.Br, len (((S.slot s).red u ((S.slot s).branch σ (view s X))).cut A B) := by
    intro A B hA hB
    let p : D.Br → Obj.Hom (A.window B) (A.window B) := fun σ =>
      ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
    have hmul_p : ∀ σ τ, ((S.slot s).hot u (scriptProj D {σ})).comp
        ((S.slot s).hot u (scriptProj D {τ})) =
        (S.slot s).hot u (scriptProj D {σ} * scriptProj D {τ}) := fun σ τ =>
      (board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_proj D {τ})).symm
    have hsum_hot : ∀ (F : Finset D.Br) (z : ((S.slot s).loc u).α),
        (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z =
          ∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ}) z := fun F z => by
      induction F using Finset.induction_on with
      | empty =>
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        rw [Finset.sum_empty, Finset.sum_empty]
        exact DFunLike.congr_fun (left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])) z
      | @insert a F ha ihF =>
        have hrat_F : scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        have hrat_ins : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          have heq_ins : scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ} =
              ∑ σ ∈ insert a F, scriptProj D {σ} := (Finset.sum_insert ha).symm
          rw [heq_ins]
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ insert a F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          board_hot_add (S.slot s).toBoard u (sc_rat_proj D {a}) hrat_F hrat_ins]
        change (S.slot s).hot u (scriptProj D {a}) z + (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z = _
        rw [ihF]
    have hsum_hot_apply : ∀ z : ((S.slot s).loc u).α,
        ∑ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})) z = z := fun z => by
      have h1 := hsum_hot Finset.univ z
      rw [sc_sum_proj] at h1
      have hhot_one : (S.slot s).hot u 1 = ((S.slot s).loc u).id := by
        have hsync := (S.slot s).sync (fun _ => op_rat_one) 0 0 u
        rw [show (S.slot s).act (fun _ => 1) = (S.slot s).obj.id from (S.slot s).act_one] at hsync
        exact DFunLike.ext _ _ fun a =>
          ((board_sync_id (S.slot s).toBoard u 0 0 a ((S.slot s).hot u 1 a)).mp
            ((hsync a ((S.slot s).hot u 1 a)).mpr rfl)).symm
      rw [hhot_one] at h1
      exact h1.symm
    have hpo : Ortho p :=
      ⟨fun σ => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x)) = _
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have hsq : scriptProj D {σ} * scriptProj D {σ} = scriptProj D {σ} := by
          funext ρ; simp only [Pi.mul_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ <;> simp [hρ]
        exact DFunLike.congr_fun ((hmul_p σ σ).trans (congrArg ((S.slot s).hot u) hsq)) x.1,
       fun {σ τ} hne => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {τ})).win (hA τ) (hB τ) (A.cls B x)) = 0
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls, ← map_zero (A.cls B)]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        have hz : (S.slot s).hot u 0 = 0 :=
          left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])
        have hmul0 : scriptProj D {σ} * scriptProj D {τ} = 0 := by
          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ
          · subst ρ; simp [hne]
          · simp [hρ]
        have heq := DFunLike.congr_fun ((hmul_p σ τ).trans (congrArg ((S.slot s).hot u) hmul0)) x.1
        rw [hz] at heq; exact heq⟩
    have hps : ∑ σ : D.Br, p σ = (A.window B).id := DFunLike.ext _ _ fun y => by
      obtain ⟨x, rfl⟩ := A.cls_surj B y
      have hsum_apply : ∀ (F : Finset D.Br) (z : A.window B),
          (∑ σ ∈ F, p σ) z = ∑ σ ∈ F, p σ z := fun F z => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihF]; rfl
      rw [hsum_apply]
      have hwin_eq : ∀ σ, p σ (A.cls B x) = A.cls B ⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ :=
        fun σ => Tower.Hom.win_cls ..
      simp only [hwin_eq, ← map_sum]
      refine congrArg (A.cls B) (Subtype.ext ?_)
      have hcoe_sum : ∀ (F : Finset D.Br),
          (∑ σ ∈ F, (⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ : A.sg)).val =
            ∑ σ ∈ F, ((S.slot s).hot u (scriptProj D {σ})) x.1 := fun F => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ihF]
      exact (hcoe_sum Finset.univ).trans (hsum_hot_apply x.1)
    have hpmap : ∀ σ : D.Br, (p σ).map (((S.slot s).red u (view s X)).cut A B) =
        ((S.slot s).red u ((S.slot s).branch σ (view s X))).cut A B := fun σ =>
      cut_ext_fg fun z => by
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hw
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) ∈ _
          rw [Tower.Hom.win_cls]
          exact Sub.mem_cut.mpr ⟨⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩,
            ((S.slot s).sync (sc_rat_proj D {σ}) 0 0 u).carries le_rfl hx, rfl⟩
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hz
          refine ⟨A.cls B ⟨x.1, x.2⟩,
            Sub.mem_cut.mpr ⟨x, ((S.slot s).can 0).red_mono u (hsplit_g σ) hx, rfl⟩, ?_⟩
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) = A.cls B x
          rw [Tower.Hom.win_cls]
          refine congrArg (A.cls B) (Subtype.ext ?_)
          have hself : ((S.slot s).hot u (scriptProj D {σ})) x.1 = x.1 := by
            calc ((S.slot s).hot u (scriptProj D {σ})) x.1
                = ∑ τ : D.Br, ((S.slot s).hot u (scriptProj D {τ})) x.1 :=
                  (Finset.sum_eq_single (f := fun τ => ((S.slot s).hot u (scriptProj D {τ})) x.1)
                    σ (fun τ _ hne => by
                      have hcar : ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈
                          (S.slot s).red u ((S.slot s).branch τ ((S.slot s).branch σ (view s X))) :=
                        ((S.slot s).sync (sc_rat_proj D {τ}) 0 0 u).carries le_rfl hx
                      have hzero_br : (S.slot s).branch τ ((S.slot s).branch σ (view s X)) = ⊥ := by
                        rw [BAction.branch, BAction.branch, ← Hom.comp_map]
                        have hm' := (S.slot s).act_mul (sc_rat_proj D {τ}) (sc_rat_proj D {σ})
                        have hpr0 : scriptProj D {τ} * scriptProj D {σ} = 0 := by
                          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
                          by_cases hρ : ρ = τ
                          · subst ρ; simp [hne]
                          · simp [hρ]
                        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
                        have hz : (S.slot s).act 0 = 0 :=
                          left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
                        rw [← hm', hpr0, hz, Hom.zero_map]
                      rw [hzero_br] at hcar
                      change ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈ ((S.slot s).can 0).red u ⊥ at hcar
                      rw [((S.slot s).can 0).red_bot] at hcar
                      exact hcar) (fun h => (h (Finset.mem_univ σ)).elim)).symm
              _ = x.1 := hsum_hot_apply x.1
          exact hself
    rw [hpo.len_eq_sum hps fun σ => by
      change (p σ).map (((S.slot s).red u (view s X)).cut A B) ≤ _
      rw [hpmap σ]; exact Sub.cut_mono (((S.slot s).can 0).red_mono u (hsplit_g σ)) ..]
    exact Finset.sum_congr rfl fun σ _ => congrArg len (hpmap σ)
  have hidx_split : ((S.slot s).red u (view s X)).idx L K =
      ∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (view s X))).idx L K := by
    simp only [Tower.Sub.idx, ← Finset.sum_div]
    rw [hlen_split L K hL hK, hlen_split K L hK hL, ← Finset.sum_sub_distrib]
  rw [hidx_split,
    show (∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (view s X))).idx L K) =
      ∑ σ : D.Br, s.val.rate * len ((S.slot s).branch σ (view s X)) * d from
      Finset.sum_congr rfl fun σ _ => board_cal_idx_shift (S.slot s).toBoard (hbr_cal σ) u d L,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [BAction.branch]
  rw [← hortho.len_eq_sum hsum_pr hsplit_g]

theorem view_idx_shift {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut}
    (hx : Good X) (u : FinPlace D.K) (hu : Unram D.K u.1)
    {L : ((S.slot s).loc u).Lat}
    (hL : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends L L) (d : ℝ) :
    ((S.slot s).red u (view s X)).idx L (boardShift (S.slot s).toBoard u d L) =
      s.val.rate * len (view s X) * d := by
  exact view_idx_shift_general H s hx u hL d

private theorem viewTilt {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (q : Nat.Primes) (hq : Unram D.K q) (x w : ℝ) :
    (boardTilt (S.slot s).toBoard w (sc_fiber D q) x).deg (view s X) =
      ((S.slot s).can w).deg (view s X) + ↑(-x * (s.val.rate * len (view s X))) := by
  let P := S.slot s
  have hdm := wc_deg_modify_sum (P.can w) (tiltBases P.toBoard (sc_fiber D q) x)
    (tiltBases_fin P.toBoard (sc_fiber D q) x) (sc_fiber D q)
    (fun u hu => ite_eq_right hu) (view s X)
  have hsum : ∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
      -x * (s.val.rate * len (view s X)) := by
    have hterm : ∀ u ∈ sc_fiber D q,
        (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
        -x * (s.val.rate * len (view s X)) := fun u hu => by
      rw [tiltBases, ite_eq_left hu, Sub.idx_comm,
        view_idx_shift H s hx u (by rw [(mem_sc_fiber D q u).mp hu]; exact hq)
          (L := P.base u) (fun σ => plate_sends_proj (S.full s) {σ} (by
            rw [(mem_sc_fiber D q u).mp hu]; exact hq)) x]
      ring
    calc ∑ u ∈ sc_fiber D q, scriptWt D u * _
        = ∑ u ∈ sc_fiber D q, scriptWt D u * (-x * (s.val.rate * len (view s X))) :=
          Finset.sum_congr rfl fun u hu => by rw [hterm u hu]
      _ = (∑ u ∈ sc_fiber D q, scriptWt D u) * (-x * (s.val.rate * len (view s X))) :=
          (Finset.sum_mul ..).symm
      _ = -x * (s.val.rate * len (view s X)) := by rw [sum_sc_fiber_wt, one_mul]
  exact hdm.trans (by
    change (P.can w).deg (view s X) + ↑(∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u (view s X)).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u)) = _
    rw [hsum])

private theorem integral_le_inj {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (hi : Function.Injective f) (X : A.obj.Cut) :
    A.deg X ≤ B.deg (f.map X) := by
  have h := wc_fee_grade hf X ⊥
  have hker : X ⊓ f.comap ⊥ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Obj.Cut.mem_bot.mpr (hi ((Obj.Cut.mem_bot.mp (Obj.Hom.mem_comap.mp hx.2)).trans (map_zero f).symm))
  rw [hker, Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add, sup_bot_eq,
    WithBot.coe_zero, add_zero] at h
  exact h

theorem viewDeg {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (w x : ℝ) :
    ((S.slot s).can (w + x)).deg (view s X) =
      ((S.slot s).can w).deg (view s X) + ↑(x * (s.val.rate * len (view s X))) := by
  let q := Script.otherPrime D ⟨2, Nat.prime_two⟩
  have hq : Unram D.K q := Script.unram_otherPrime D _
  let P := S.slot s
  have aux (a d : ℝ) : (P.can a).deg (view s X) ≤
      (P.can (a+d)).deg (view s X) + ↑(-d * (s.val.rate * len (view s X))) := by
    have he : (P.vert (scriptPow D q d)).map (view s X) = view s X := by
      refine le_antisymm (sc_view_stable_pow H s hx q d) ?_
      intro y hy
      exact ⟨P.vert (scriptPow D q (-d)) y, sc_view_stable_pow H s hx q (-d)
        ⟨y, hy, rfl⟩, vert_pow_inv_right P.toBoard q d y⟩
    have hh := integral_le_inj (plate_integral_twist P q d a)
      (Function.LeftInverse.injective (vert_pow_inv_left P.toBoard q d)) (view s X)
    erw [he, viewTilt H s hx q hq d (a+d)] at hh
    exact hh
  apply le_antisymm
  · refine (aux (w+x) (-x)).trans_eq ?_
    exact congrArg₂ (· + ·) (congrArg (fun z : ℝ => (P.can z).deg (view s X))
      (show w+x + -x = w by ring))
      (congrArg (fun z : ℝ => (↑(z * (s.val.rate * len (view s X))) : WithBot ℝ)) (neg_neg x))
  · refine (add_le_add_left (aux w x) _).trans_eq ?_
    rw [add_assoc, ← WithBot.coe_add, neg_mul, neg_add_cancel, WithBot.coe_zero, add_zero]

theorem modifiedDeg {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (w x : ℝ) (L : (S.slot s).Bases) (hL : ∀ᶠ u in cofinite, L u = (S.slot s).base u) :
    (((S.slot s).can (w+x)).modify L hL).deg (view s X) =
      (((S.slot s).can w).modify L hL).deg (view s X) +
        ↑(x * (s.val.rate * len (view s X))) := by
  erw [wc_deg_modify ((S.slot s).can (w+x)) L hL (view s X),
    wc_deg_modify ((S.slot s).can w) L hL (view s X), viewDeg H s hx w x, add_right_comm]
  <;> rfl

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask.FeeWidth

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask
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


end FeeCal
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Mask
