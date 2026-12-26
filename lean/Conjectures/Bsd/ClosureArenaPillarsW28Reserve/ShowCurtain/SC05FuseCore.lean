import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC04FixedDefs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC00ShowTheoryParts

section ScriptAndPlate

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Script, CabinetFull, SquareFull, Board, and Plate API for `ShowCurtain` (`FuseCore` + `FsCharged` + `AreaDense`),
anchored directly on `Conjectures.Bsd.ShaAvImpossibleV1` and `scriptGFixed`.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Fs/{Branch,BranchAPI,Send,HotSend,Board,Tilt,Width,Full,RedSplit}.lean
- OAI/NumberTheory/ShaFiniteness/Initial/Fuse/Separate.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-! ## Stamp helpers -/

theorem stamp_err_nonneg (s : Stamp) (q : Nat.Primes) : 0 ≤ s.err q :=
  div_nonneg (mul_nonneg s.t_pos.le (Real.log_nonneg (by exact_mod_cast q.prop.one_le))) s.pos.le

theorem stamp_lo_pos (s : Stamp) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    s.lo q d = d / s.b - s.err q :=
  congrArg (· - s.err q) (min_eq_right (div_le_div_of_nonneg_left hd s.pos s.lt.le))

theorem stamp_lo_neg (s : Stamp) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    s.lo q (-d) = -(d / s.a) - s.err q := by
  rw [Stamp.lo, neg_div, neg_div, min_eq_left]
  exact neg_le_neg (div_le_div_of_nonneg_left hd s.pos s.lt.le)

theorem stamp_lo_mono (s : Stamp) (q : Nat.Primes) : Monotone (s.lo q) :=
  fun _ _ h => sub_le_sub_right
    (min_le_min (div_le_div_of_nonneg_right h s.pos.le) (div_le_div_of_nonneg_right h s.pos'.le)) _

theorem stamp_ram_nonneg (s : Stamp) (D : Script) (q : Nat.Primes) : 0 ≤ s.ram D q := by
  have : Fact q.val.Prime := ⟨q.property⟩
  unfold Stamp.ram diffLog
  refine div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.t_pos.le) ?_) s.pos.le
  rw [zero_sub]
  refine neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg (α := ℝ) _))
  exact Real.log_nonpos (norm_nonneg _)
    (Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.cp_norm_int_le_one q (NumberField.discr D.K))

theorem stamp_ram_eq_zero (s : Stamp) {D : Script} {q : Nat.Primes} (h : Unram D.K q) :
    s.ram D q = 0 := by
  have : Fact q.val.Prime := ⟨q.property⟩
  have h1 : ‖(NumberField.discr D.K : Cp q)‖ = 1 :=
    Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.cp_norm_int_unit.mpr h
  simp [Stamp.ram, diffLog, h1]

/-! ## Op / Script helpers -/

section ScriptHelpers
variable (D : Script)

theorem op_cost_one_eq : Op.cost D.n (1 : D.R) = 0 :=
  (op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))).2

theorem op_is_good_one : Op.Good D.n (1 : D.R) :=
  (op_good_one (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))).1

theorem op_cost_zero_eq : Op.cost D.n (0 : D.R) = 0 :=
  (op_good_zero (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))).2

theorem op_is_good_zero : Op.Good D.n (0 : D.R) :=
  (op_good_zero (S := D.S) (K := D.K) (G := Gate) (Fits.large D.S (n := D.n))).1

theorem sc_wc_one {w w' : ℝ} (h : w ≤ w') : w + Op.cost D.n (1 : D.R) ≤ w' := by
  rwa [op_cost_one_eq, add_zero]

theorem sc_good_pow (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : Op.Good D.n (scriptPow D q d) :=
  (op_good_qpow (S := D.S) (K := D.K) (G := Gate) q hd).1

theorem sc_cost_pow (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.cost D.n (scriptPow D q d) = d :=
  op_cost_qpow (S := D.S) (K := D.K) (G := Gate) q hd

theorem sc_wc_pow (q : Nat.Primes) {d w w' : ℝ} (hd : 0 ≤ d) (h : w + d ≤ w') :
    w + Op.cost D.n (scriptPow D q d) ≤ w' := by
  rwa [sc_cost_pow D q hd]

theorem sc_scalar_pow (q : Nat.Primes) (d : ℝ) : OpScalar (scriptPow D q d) :=
  ⟨Op.qScalar D.n q d, rfl⟩

theorem sc_rat_pow (q : Nat.Primes) (d : ℝ) : Op.Rat D.n (scriptPow D q d) := by
  rcases le_total 0 d with hd | hd
  · exact op_good_rat (sc_good_pow D q hd)
  · have hpos := sc_good_pow D q (neg_nonneg.mpr hd)
    refine ⟨Op.qScalar D.n q (-d), ?_, hpos, ?_⟩
    · intro h0
      have hsc0 : scriptPow D q (-d) = 0 := by
        change Op.scalar (Op.qScalar D.n q (-d)) = 0
        rw [h0, op_scalar_zero]
      have hmul : scriptPow D q (-d) * scriptPow D q d = 1 := by
        rw [scriptPow, scriptPow, ← op_qpow_add, neg_add_cancel, op_qpow_zero]
      rw [hsc0, zero_mul] at hmul
      exact (show (0 : D.R) ≠ 1 from fun h =>
        (op_scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := Hy D.K)))
          (by rw [op_scalar_one, ← h])) hmul
    · show Op.Good D.n (scriptPow D q (-d) * scriptPow D q d)
      rw [scriptPow, scriptPow, ← op_qpow_add, neg_add_cancel, op_qpow_zero]
      exact op_is_good_one D

theorem sc_pow_add (q : Nat.Primes) (d e : ℝ) :
    scriptPow D q (d + e) = scriptPow D q d * scriptPow D q e :=
  op_qpow_add D.n q d e

theorem sc_pow_zero (q : Nat.Primes) : scriptPow D q 0 = 1 :=
  op_qpow_zero D.n q

theorem sc_scalar_commute {f : D.R} (hs : OpScalar f) (g : D.R) : Commute f g := by
  obtain ⟨x, rfl⟩ := hs
  exact op_scalar_commute x g

theorem sc_scalar_one : OpScalar (1 : D.R) := ⟨1, op_scalar_one.symm⟩
theorem sc_scalar_zero : OpScalar (0 : D.R) := ⟨0, op_scalar_zero.symm⟩

theorem sc_scalar_mul {f g : D.R} (hf : OpScalar f) (hg : OpScalar g) : OpScalar (f * g) := by
  obtain ⟨x, rfl⟩ := hf; obtain ⟨y, rfl⟩ := hg
  exact ⟨x * y, (op_scalar_mul x y).symm⟩

theorem sc_wc_mul {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f * g) ≤ w := by
  linarith [op_cost_mul_le hf hg]

theorem sc_wc_add {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v : ℝ}
    (h : u + Op.cost D.n f ≤ v) (k : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f + g) ≤ v := by
  have := (op_cost_add_le hf hg).trans (max_le (show _ ≤ v - u by linarith) (by linarith))
  linarith

theorem sc_rat_one : Op.Rat D.n (1 : D.R) := op_rat_one
theorem sc_rat_zero : Op.Rat D.n (0 : D.R) := op_rat_zero

theorem sc_rat_lift {T : D.R} (h : Op.Rat D.n T) : scriptBopRat D (scriptLift D T) :=
  fun _ => h

theorem sc_good_lift {T : D.R} (h : Op.Good D.n T) : ∀ σ, Op.Good D.n (scriptLift D T σ) :=
  fun _ => h

theorem sc_blockConst_lift (T : D.R) {q : Nat.Primes} (v : FinEmb D.K q) :
    Script.Bop.BlockConst (scriptLift D T) v :=
  fun _ _ _ => rfl

open Classical in
theorem sc_proj_apply (s : Set D.Br) (σ : D.Br) :
    scriptProj D s σ = if σ ∈ s then 1 else 0 := by
  change (if σ ∈ s then (1 : D.R) else 0) = if σ ∈ s then 1 else 0
  rfl

theorem sc_proj_sq (s : Set D.Br) : scriptProj D s * scriptProj D s = scriptProj D s := by
  classical
  funext σ; change (if σ ∈ s then (1 : D.R) else 0) * (if σ ∈ s then 1 else 0) = if σ ∈ s then 1 else 0
  split_ifs <;> simp

open Classical in
theorem sc_proj_mul_singleton (s : Set D.Br) (σ : D.Br) :
    scriptProj D s * scriptProj D {σ} = if σ ∈ s then scriptProj D {σ} else 0 := by
  funext τ
  change (if τ ∈ s then (1 : D.R) else 0) * (if τ ∈ ({σ} : Set D.Br) then 1 else 0) =
    (if σ ∈ s then scriptProj D {σ} else 0) τ
  by_cases hτ : τ = σ
  · subst hτ
    by_cases hs : τ ∈ s <;> simp [hs, scriptProj]
  · by_cases hs : σ ∈ s <;> simp [hτ, hs, scriptProj]

theorem sc_sum_proj : ∑ σ : D.Br, scriptProj D {σ} = 1 := by
  classical
  funext τ; simp [Finset.sum_apply, scriptProj]

theorem sc_rat_proj (s : Set D.Br) : scriptBopRat D (scriptProj D s) := by
  classical
  intro σ; change Op.Rat D.n (if σ ∈ s then (1 : D.R) else 0); split_ifs
  · exact op_rat_one
  · exact op_rat_zero

theorem sc_good_proj (s : Set D.Br) : ∀ σ, Op.Good D.n (scriptProj D s σ) := by
  classical
  intro σ; change Op.Good D.n (if σ ∈ s then (1 : D.R) else 0); split_ifs
  · exact op_is_good_one D
  · exact op_is_good_zero D

theorem sc_bop_integralAtFixed_of_good {T : D.Bop} (h : ∀ σ, Op.Good D.n (T σ))
    {q : Nat.Primes} (v : FinEmb D.K q) :
    scriptBopIntegralAtFixed D T v :=
  fun σ => op_integralAt_of_integral (D.emb v σ) (h σ).integral

def sc_fiber (q : Nat.Primes) : Finset (FinPlace D.K) := by
  classical
  exact Finset.univ.map ⟨fun v : VPlace D.K q => ⟨q, v⟩, fun _ _ h => by injection h⟩

@[simp] theorem mem_sc_fiber (q : Nat.Primes) (u : FinPlace D.K) :
    u ∈ sc_fiber D q ↔ u.1 = q := by
  rw [sc_fiber, Finset.mem_map]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rcases u with ⟨r, v⟩
    change r = q → _
    rintro rfl
    exact ⟨v, Finset.mem_univ _, rfl⟩

theorem sum_sc_fiber (q : Nat.Primes) (f : FinPlace D.K → ℝ) :
    ∑ u ∈ sc_fiber D q, f u = ∑ v : VPlace D.K q, f ⟨q, v⟩ := Finset.sum_map ..

@[simp] theorem sum_sc_fiber_wt (q : Nat.Primes) :
    ∑ u ∈ sc_fiber D q, scriptWt D u = 1 :=
  (sum_sc_fiber D q (scriptWt D)).trans sum_VPlaceWeight

theorem eventually_fst_ne (q : Nat.Primes) :
    ∀ᶠ u : FinPlace D.K in cofinite, u.1 ≠ q := by
  have h : ∀ᶠ u in cofinite, u ∉ sc_fiber D q := by
    generalize sc_fiber D q = F; simp
  simpa using h

/-- `VPlace.mk (D.emb w σ)` depends only on `VPlace.mk w`. -/
def vplaceTwist {q : Nat.Primes} (v : VPlace D.K q) (σ : D.Br) : VPlace D.K q :=
  Quotient.liftOn v (fun w => VPlace.mk (D.emb w σ)) fun _ _ h =>
    vplace_mk_eq_mk.mpr fun x => congrFun h (σ x)

@[simp] theorem vplaceTwist_mk {q : Nat.Primes} (w : FinEmb D.K q) (σ : D.Br) :
    vplaceTwist D (VPlace.mk w) σ = VPlace.mk (D.emb w σ) := rfl

def scHere (u : FinPlace D.K) (σ : D.Br) : AllVPlace D.K :=
  ⟨u.1, vplaceTwist D u.2 σ⟩

theorem emb_bijective {q : Nat.Primes} (σ : D.Br) :
    Bijective (fun u : FinEmb D.K q => D.emb u σ) :=
  bijective_iff_has_inverse.mpr ⟨fun u => D.emb u σ⁻¹,
    fun u => by ext x; change u (σ (σ.symm x)) = u x; rw [AlgEquiv.apply_symm_apply],
    fun u => by ext x; change u (σ.symm (σ x)) = u x; rw [AlgEquiv.symm_apply_apply]⟩

open Classical in
theorem sum_sc_here (σ : D.Br) (v : AllVPlace D.K) (c : ℝ) :
    ∑ u ∈ sc_fiber D v.1, scriptWt D u * (if scHere D u σ = v then c else 0) =
      VPlaceWeight v.2 * c := by
  classical
  rcases v with ⟨q, v⟩
  rw [sum_sc_fiber]
  change ∑ u : VPlace D.K q, VPlaceWeight u *
      (if (⟨q, vplaceTwist D u σ⟩ : AllVPlace D.K) = ⟨q, v⟩ then c else 0) = _
  have hR : VPlaceWeight v * c =
      ∑ u : VPlace D.K q, VPlaceWeight u * (if u = v then c else 0) := by
    simp
  rw [hR, vplace_sum_weight_mul, vplace_sum_weight_mul]
  congr 1
  have h1 := Equiv.sum_comp (Equiv.ofBijective _ (emb_bijective D (q := q) σ))
    (fun w : FinEmb D.K q => if VPlace.mk w = v then c else 0)
  refine (Finset.sum_congr rfl fun w _ => ?_).trans h1
  simp [vplaceTwist_mk]

/-- Split primes for separating branches (`Fuse/Separate.lean`). -/
structure Separates (u : FinPlace D.K) : Prop where
  unram : Unram D.K u.1
  inj : Injective (fun σ : D.Br => vplaceTwist D u.2 σ)

theorem exists_separates (n : ℕ) : ∃ u : FinPlace D.K, Separates D u ∧ n < u.1.val := by
  obtain ⟨p, hp, v, ρ, hρ⟩ := PlaceSplit.exists_split_galois D.K (max n (NumberField.discr D.K).natAbs)
  have hu : Unram D.K p := by
    rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact fun h => (lt_of_le_of_lt (le_max_right ..) hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero D.K)) h)
  refine ⟨⟨p, VPlace.mk v⟩, ⟨hu, ?_⟩, lt_of_le_of_lt (le_max_left ..) hp⟩
  intro σ τ h
  have : Fact p.val.Prime := ⟨p.property⟩
  have hmk : VPlace.mk (D.emb v σ) = VPlace.mk (D.emb v τ) := h
  have w (y : D.K) : ‖v ((σ * τ⁻¹) y)‖ = ‖v y‖ :=
    (vplace_mk_eq_mk.mp hmk (τ⁻¹ y)).trans (by
      change ‖v (τ (τ.symm y))‖ = _
      rw [AlgEquiv.apply_symm_apply])
  rw [← mul_inv_eq_one]
  refine (PlaceSplit.unram_iff_inertia v).mp hu _ ((PlaceSplit.mem_padInertia ..).mp ?_)
  intro x
  change (σ * τ⁻¹) • x - x ∈ PlaceSplit.padCenter v
  have k : ‖v ((x : D.K) - (ρ x).val)‖ < 1 := by rw [map_sub, map_natCast]; exact hρ x
  have l : ‖v ((σ * τ⁻¹) x - (ρ x).val)‖ < 1 := by
    simpa only [map_sub, map_natCast] using (w ((x : D.K) - (ρ x).val)).trans_lt k
  have aux (y : NumberField.RingOfIntegers D.K) (hy : ‖v ((y : D.K) - (ρ x).val)‖ < 1) :
      y - ↑(ρ x).val ∈ PlaceSplit.padCenter v := (PlaceSplit.mem_padCenter ..).mpr (by
        change ‖v (algebraMap _ D.K (y - _))‖ < 1
        rw [map_sub (algebraMap _ _), map_natCast]; exact hy)
  simpa using sub_mem (aux ((σ * τ⁻¹) • x) l) (aux x k)

/-- Small clearing scalar for a single vertical place (`TapeFull/Bridge.lean`). -/
structure Clears (v : AllVPlace D.K) (d : ℝ) (f : D.R) : Prop where
  good : Op.Good D.n f
  scalar : OpScalar f
  ne : f ≠ 0
  cost : Op.cost D.n f ≤ VPlaceWeight v.2 * d
  divAt : Op.DivAt D.n (VPlaceRep v.2) d f

theorem exists_clears (v : AllVPlace D.K) {d : ℝ} (hd : 0 ≤ d) : ∃ f : D.R, Clears D v d f := by
  obtain ⟨f, hne, hsc, hg, hc, h⟩ :=
    op_small_scalar (S := D.S) (G := Gate) (n := D.n) (VPlaceRep v.2) hd
  rw [vplace_mk_rep] at hc
  exact ⟨f, hg, hsc, hne, hc, h⟩

/-- Pointwise divisibility for branch operators (`Script.Bop.DivAt`). -/
def bopDivAt (T : D.Bop) {q : Nat.Primes} (v : FinEmb D.K q) (d : ℝ) : Prop :=
  ∀ σ, Op.DivAt D.n (D.emb v σ) d (T σ)

end ScriptHelpers

/-! ## CabinetFull & SquareFull Hot-Map helpers (Fs/HotSend) -/

section CabinetHotHelpers
open Stage Stage.Obj
variable {D : Script} (C : CabinetFull D) {f : D.R} {w w' : ℝ}

def cabHotEv (s : C.menu) (w : ℝ) (u : FinPlace D.K) :
    Tower.Hom ((C.V w).loc u) ((C.slot s).loc u) :=
  (C.V w).hot ((C.slot s).can w) (C.ev s w) u

def cabHotSend (T : D.R) (w w' : ℝ) (u : FinPlace D.K) :
    Tower.Hom ((C.V w).loc u) ((C.V w').loc u) :=
  (C.V w).hot (C.V w') (C.send T w w') u

theorem cab_ev_spec (s : C.menu) (w : ℝ) (u : FinPlace D.K) :
    (C.V w).Spec ((C.slot s).can w) (C.ev s w) u (cabHotEv C s w u) :=
  WC.Bundle.Fee.specialize (C.ev_integral s w) u

theorem cab_send_spec (ht : Op.Good D.n f) (hw : w + Op.cost D.n f ≤ w') (u : FinPlace D.K) :
    (C.V w).Spec (C.V w') (C.send f w w') u (cabHotSend C f w w' u) :=
  WC.Bundle.Fee.specialize (C.send_integral ht hw) u

theorem cab_hotEv_send (s : C.menu) (ht : Op.Good D.n f) (hw : w + Op.cost D.n f ≤ w')
    (u : FinPlace D.K) :
    (cabHotEv C s w' u).comp (cabHotSend C f w w' u) =
      ((C.slot s).hot u (scriptLift D f)).comp (cabHotEv C s w u) := by
  have hL := (cab_ev_spec C s w' u).sync.comp (cab_send_spec C ht hw u).sync
  apply hL.unique
  have hev : (C.ev s w').comp (C.send f w w') = ((C.slot s).vert f).comp (C.ev s w) :=
    C.ev_send s ht hw
  change (C.V w).Sync ((C.slot s).can w') ((C.ev s w').comp (C.send f w w')) u _
  rw [hev]
  exact ((C.slot s).sync (sc_rat_lift D (op_good_rat ht)) w w' u).comp (cab_ev_spec C s w u).sync

theorem cab_hotEv_send_one (s : C.menu) (hw : w ≤ w') (u : FinPlace D.K) :
    (cabHotEv C s w' u).comp (cabHotSend C 1 w w' u) = cabHotEv C s w u := by
  rw [cab_hotEv_send C s (op_is_good_one D) (sc_wc_one D hw),
    show scriptLift D (1 : D.R) = (1 : D.Bop) from rfl]
  have h1 : (C.slot s).hot u 1 = ((C.slot s).loc u).id := by
    apply ((C.slot s).sync (fun _ => op_rat_one) 0 0 u).unique
    have ha : (C.slot s).act 1 = ((C.slot s).can 0).obj.id := (C.slot s).act_one
    change ((C.slot s).can 0).Sync ((C.slot s).can 0) ((C.slot s).act 1) u ((C.slot s).loc u).id
    rw [ha]
    exact ((C.slot s).can 0).spec_id u |>.sync
  rw [h1]; rfl

theorem sq_ev_bijective (S : SquareFull D) (s : S.menu) :
    Bijective (S.ev s s.val.width) := by
  refine ⟨S.inj s le_rfl, hom_surjective_of_injective (S.inj s le_rfl) ?_⟩
  rw [S.V_vol, max_eq_left (stamp_width_pos s.val).le, S.slot_vol]

end CabinetHotHelpers

/-! ## Board & Plate helpers (Fs/{Board,Width,Full}) -/

section BoardHelpers
open Stage Stage.Obj Tower WC
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

theorem board_hot_one (P : Board D W s) (u : FinPlace D.K) :
    P.hot u 1 = (P.loc u).id := by
  apply (P.sync (fun _ => op_rat_one) 0 0 u).unique
  have ha : P.act 1 = (P.can 0).obj.id := P.act_one
  change (P.can 0).Sync (P.can 0) (P.act 1) u (P.loc u).id
  rw [ha]
  exact ((P.can 0).spec_id u).sync

theorem board_sync_id (P : Board D W s) (u : FinPlace D.K) (w w' : ℝ) :
    (P.can w).Sync (P.can w') P.obj.id u (P.loc u).id := by
  have h := P.sync (fun _ => op_rat_one) w w' u
  have ha : P.act 1 = P.obj.id := P.act_one
  change (P.can w).Sync (P.can w') (P.act 1) u (P.hot u 1) at h
  rwa [ha, board_hot_one P u] at h

theorem board_hot_mul (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (h : scriptBopRat D T) (k : scriptBopRat D U) :
    P.hot u (T * U) = (P.hot u T).comp (P.hot u U) := by
  apply (P.sync (fun σ => op_rat_mul (h σ) (k σ)) 0 0 u).unique
  have ha : P.act (T * U) = (P.act T).comp (P.act U) := P.act_mul h k
  change (P.can 0).Sync (P.can 0) (P.act (T * U)) u ((P.hot u T).comp (P.hot u U))
  rw [ha]
  exact (P.sync h 0 0 u).comp (P.sync k 0 0 u)

theorem board_hot_add (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (h : scriptBopRat D T) (k : scriptBopRat D U)
    (hadd : scriptBopRat D (T + U)) :
    P.hot u (T + U) = P.hot u T + P.hot u U := by
  apply (P.sync hadd 0 0 u).unique
  rw [P.act_add h k]
  exact (P.sync h 0 0 u).add (P.sync k 0 0 u)

theorem board_hot_sub (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (h : scriptBopRat D T) (k : scriptBopRat D U)
    (hsub : scriptBopRat D (T - U)) :
    P.hot u (T - U) = P.hot u T - P.hot u U := by
  have heq : (T - U) + U = T := sub_add_cancel T U
  have h1 := board_hot_add P u hsub k (heq.symm ▸ h)
  rw [heq] at h1
  exact eq_sub_of_add_eq h1.symm

theorem board_power_zero (P : Board D W s) (u : FinPlace D.K) :
    P.power u 0 = (P.loc u).id := by
  rw [Board.power, sc_pow_zero, show scriptLift D (1 : D.R) = (1 : D.Bop) from rfl,
    board_hot_one]

theorem board_power_add (P : Board D W s) (u : FinPlace D.K) (x y : ℝ) :
    P.power u (x + y) = (P.power u x).comp (P.power u y) := by
  rw [Board.power, sc_pow_add,
    show scriptLift D (scriptPow D u.1 x * scriptPow D u.1 y) =
      scriptLift D (scriptPow D u.1 x) * scriptLift D (scriptPow D u.1 y) from rfl,
    board_hot_mul P u (sc_rat_lift D (sc_rat_pow D u.1 x)) (sc_rat_lift D (sc_rat_pow D u.1 y))]

def boardFlow (P : Board D W s) (u : FinPlace D.K) : (P.loc u).Flow where
  act := P.power u
  zero := board_power_zero P u
  add := board_power_add P u
  pos := ⟨P.base u, fun _ hx => P.pow_pos u hx⟩

abbrev boardShift (P : Board D W s) (u : FinPlace D.K) (d : ℝ) (L : (P.loc u).Lat) :
    (P.loc u).Lat :=
  (boardFlow P u).shift d L

theorem board_shift_le (P : Board D W s) (u : FinPlace D.K) {d : ℝ} {L K : (P.loc u).Lat} :
    boardShift P u d L ≤ K ↔ (P.power u d).Sends L K := by
  constructor
  · intro h x hx
    exact h (by
      change P.power u (-d) (P.power u d x) ∈ L
      have : ((P.power u (-d)).comp (P.power u d)) x = x := by
        rw [← board_power_add, neg_add_cancel, board_power_zero]; rfl
      rwa [show P.power u (-d) (P.power u d x) = ((P.power u (-d)).comp (P.power u d)) x from rfl, this])
  · intro h x hx
    have : ((P.power u d).comp (P.power u (-d))) x = x := by
      rw [← board_power_add, add_neg_cancel, board_power_zero]; rfl
    have hy : P.power u d (P.power u (-d) x) ∈ K := h hx
    change ((P.power u d).comp (P.power u (-d))) x ∈ K at hy
    rwa [this] at hy

private theorem lat_ext' {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

theorem board_flow_shift_down (P : Board D W s) (u : FinPlace D.K)
    (d t : ℝ) (L : (P.loc u).Lat) :
    boardShift P u d (L.down t) = (boardShift P u d L).down t :=
  lat_ext' fun x => by
    obtain ⟨y, rfl⟩ := ((P.loc u).roll t).surjective x
    change P.power u (-d) ((P.loc u).roll t y) ∈ L.down t ↔
      (P.loc u).roll t y ∈ (boardShift P u d L).down t
    rw [(P.power u (-d)).map_roll, Tower.Lat.roll_mem_down, Tower.Lat.roll_mem_down]
    rfl

theorem board_shift_lo (P : Board D W s) (u : FinPlace D.K) (d : ℝ) :
    boardShift P u d (P.base u) ≤ (P.base u).down (s.lo u.1 d) :=
  (board_shift_le P u).mpr (P.pow_lo u d)

theorem plate_enf_eq (P : Plate D W s) {u : FinPlace D.K} (hu : Unram D.K u.1) :
    P.enf u = P.base u :=
  le_antisymm (by simpa [stamp_ram_eq_zero s hu, Tower.Lat.down_zero] using P.ram u) (P.le_enf u)

theorem plate_sends_base_lift_good {P : Plate D W s} (H : PlateFullFixed D P)
    {f : D.R} (hf : Op.Good D.n f) (u : FinPlace D.K) :
    (P.hot u (scriptLift D f)).Sends (P.base u) (P.base u) :=
  H.base_maps (sc_rat_lift D (op_good_rat hf)) u
    (sc_bop_integralAtFixed_of_good D (sc_good_lift D hf) (VPlaceRep u.2))
    (sc_blockConst_lift D f (VPlaceRep u.2))

theorem plate_sends_base_unram_fixed {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.Bop} (ht : scriptBopRat D T) {u : FinPlace D.K} (hu : Unram D.K u.1)
    (hi : scriptBopIntegralAtFixed D T (VPlaceRep u.2)) :
    (P.hot u T).Sends (P.base u) (P.base u) := by
  rw [← plate_enf_eq P hu]
  exact H.enf_maps ht u hi

theorem plate_sends_enf_good {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.Bop} (ht : ∀ σ, Op.Good D.n (T σ)) (u : FinPlace D.K) :
    (P.hot u T).Sends (P.enf u) (P.enf u) :=
  H.enf_maps (fun σ => op_good_rat (ht σ)) u (sc_bop_integralAtFixed_of_good D ht (VPlaceRep u.2))

theorem plate_sends_proj {P : Plate D W s} (H : PlateFullFixed D P)
    (A : Set D.Br) {u : FinPlace D.K} (hu : Unram D.K u.1) :
    (P.hot u (scriptProj D A)).Sends (P.base u) (P.base u) := by
  rw [← plate_enf_eq P hu]
  exact plate_sends_enf_good H (sc_good_proj D A) u

theorem plate_sends_shift_enf {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.Bop} (ht : scriptBopRat D T) {u : FinPlace D.K} {d : ℝ}
    (hi : bopDivAt D T (VPlaceRep u.2) d) :
    (P.hot u T).Sends (P.enf u) (boardShift P.toBoard u d (P.enf u)) := by
  intro x hx
  change P.power u (-d) (P.hot u T x) ∈ P.enf u
  have hrat : scriptBopRat D (scriptLift D (scriptPow D u.1 (-d)) * T) :=
    fun σ => op_rat_mul (sc_rat_pow D u.1 (-d)) (ht σ)
  have heq := board_hot_mul P.toBoard u (sc_rat_lift D (sc_rat_pow D u.1 (-d))) ht
  have : P.power u (-d) (P.hot u T x) = P.hot u (scriptLift D (scriptPow D u.1 (-d)) * T) x := by
    rw [heq]; rfl
  rw [this]
  exact H.enf_maps hrat u (fun σ => hi σ) hx

theorem plate_sends_lo {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.Bop} (ht : scriptBopRat D T) {u : FinPlace D.K} {d : ℝ}
    (hi : bopDivAt D T (VPlaceRep u.2) d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d - s.ram D u.1)) := by
  have h1 : boardShift P.toBoard u d (P.enf u) ≤
      boardShift P.toBoard u d ((P.base u).down (-s.ram D u.1)) := by
    have hle : P.enf u ≤ (P.base u).down (-s.ram D u.1) := by
      have := Tower.Lat.down_mono (-s.ram D u.1) (P.ram u)
      simpa [Tower.Lat.down_down, Tower.Lat.down_zero] using this
    exact fun _ hx => hle hx
  have h2 : boardShift P.toBoard u d ((P.base u).down (-s.ram D u.1)) ≤
      (P.base u).down (s.lo u.1 d - s.ram D u.1) := by
    rw [board_flow_shift_down]
    simpa [Tower.Lat.down_down, sub_eq_add_neg] using
      Tower.Lat.down_mono (-s.ram D u.1) (board_shift_lo P.toBoard u d)
  exact fun _ hx => (h1.trans h2) (plate_sends_shift_enf H ht hi (P.le_enf u hx))

theorem plate_sends_lo_unram {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.Bop} (ht : scriptBopRat D T) {u : FinPlace D.K} {d : ℝ}
    (hu : Unram D.K u.1) (hi : bopDivAt D T (VPlaceRep u.2) d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d)) := by
  simpa [stamp_ram_eq_zero s hu] using plate_sends_lo H ht hi

theorem plate_integral_id (P : Plate D W s) {w w' : ℝ} (h : w ≤ w') :
    (P.can w).Integral (P.can w') P.obj.id := by
  simpa only [max_eq_right (sub_nonpos.mpr h), zero_mul] using P.fee_id w w'

theorem plate_rational_id (P : Plate D W s) (w w' : ℝ) :
    (P.can w).Rational (P.can w') P.obj.id :=
  ⟨_, P.fee_id w w'⟩

theorem wc_rational_map {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {X : A.obj.Cut} (hx : A.Good X) : B.Good (f.map X) := by
  have hg := (wc_fee_grade_good h.choose_spec hx (wc_good_bot B)).2
  simpa [sup_bot_eq] using hg

theorem wc_rational_ker {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (h : A.Rational B f) : A.Good f.ker := by
  have hg := (wc_fee_grade_good h.choose_spec A.good_top (wc_good_bot B)).1
  simpa [Hom.ker] using hg

theorem wc_rational_comp {A B C : W.Bundle} {f : Obj.Hom B.obj C.obj} {g : Obj.Hom A.obj B.obj}
    (hf : B.Rational C f) (hg : A.Rational B g) : A.Rational C (f.comp g) :=
  ⟨hf.choose + hg.choose, Bundle.Fee.comp hf.choose_spec hg.choose_spec⟩

theorem plate_good_can (P : Plate D W s) (w : ℝ) {X : P.obj.Cut} :
    (P.can w).Good X ↔ (P.can 0).Good X :=
  ⟨fun h => by rw [← Hom.id_map X]; exact wc_rational_map (plate_rational_id P w 0) h,
   fun h => by rw [← Hom.id_map X]; exact wc_rational_map (plate_rational_id P 0 w) h⟩

theorem plate_fee_vert {P : Plate D W s} (H : PlateFullFixed D P)
    {T : D.R} (ht : Op.Good D.n T) (w w' : ℝ) :
    (P.can w).Fee (P.can w') (P.vert T) (max (w + Op.cost D.n T - w') 0 * (s.rate * P.obj.vol)) := by
  have h := Bundle.Fee.comp (P.fee_id (w + Op.cost D.n T) w') (H.integral ht w _ le_rfl)
  rw [add_zero] at h
  exact h

theorem wc_rational_of_modify_fee {A B : W.Bundle} {L : A.Bases} {K : B.Bases}
    {hl : ∀ᶠ v in cofinite, L v = A.base v} {hk : ∀ᶠ v in cofinite, K v = B.base v}
    {f : Obj.Hom A.obj B.obj} {k : ℝ} (hf : (A.modify L hl).Fee (B.modify K hk) f k) :
    A.Rational B f := by
  classical
  have hfin : (Function.support fun v =>
      (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1)).Finite :=
    mem_cofinite.mp ((hl.and hk).mono fun v hv => by simp [hv.1, hv.2])
  let F := hfin.toFinset
  let P : (A.prod B).Bases := fun v => (L v).prod (K v)
  have hp : ∀ᶠ v in cofinite, P v = (A.prod B).base v :=
    (hl.and hk).mono fun _ hv => congrArg₂ Tower.Lat.prod hv.1 hv.2
  have hzA : ∀ v ∉ F, L v = A.base v := fun v hv => by
    by_contra h
    exact hv (hfin.mem_toFinset.mpr (by
      show (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1) ≠ 0
      rw [ite_eq_right h]; split_ifs <;> norm_num))
  have hzP : ∀ v ∉ F, P v = (A.prod B).base v := fun v hv => by
    have hK : K v = B.base v := by
      by_contra h
      exact hv (hfin.mem_toFinset.mpr (by
        show (if L v = A.base v then (0 : ℝ) else 1) + (if K v = B.base v then 0 else 1) ≠ 0
        rw [ite_eq_right h]; split_ifs <;> norm_num))
    exact congrArg₂ Tower.Lat.prod (hzA v hv) hK
  have hL := wc_deg_modify_sum A L hl F hzA ⊤
  have hR := wc_deg_modify_sum (A.prod B) P hp F hzP f.graph
  let c : ℝ := k + (∑ v ∈ F, scriptWt D v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) -
    (∑ v ∈ F, scriptWt D v * (A.red v ⊤).idx (L v) (A.base v))
  refine ⟨c, ?_⟩
  change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑c
  have hf1 : A.deg ⊤ + ↑(∑ v ∈ F, scriptWt D v * (A.red v ⊤).idx (L v) (A.base v)) ≤
      ((A.prod B).deg f.graph +
        ↑(∑ v ∈ F, scriptWt D v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v))) + ↑k :=
    le_trans (le_of_eq hL.symm) (le_trans hf (le_of_eq (congrArg (· + (k : WithBot ℝ)) hR)))
  have heq : (A.prod B).deg f.graph +
        ↑(∑ v ∈ F, scriptWt D v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) + ↑k =
      (A.prod B).deg f.graph + ↑c +
        ↑(∑ v ∈ F, scriptWt D v * (A.red v ⊤).idx (L v) (A.base v)) := by
    simp only [c, add_assoc, ← WithBot.coe_add]
    congr 2; ring
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (hf1.trans_eq heq)

theorem plate_rational_pr {P : Plate D W s} (H : PlateFullFixed D P) (br : D.Br) (w w' : ℝ) :
    (P.can w).Rational (P.can w') (P.pr {br}) :=
  wc_rational_comp (plate_rational_id P w w') (wc_rational_of_modify_fee (H.integral_pr br w))

theorem plate_vert_scalar_bijective {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    Bijective (P.vert f) := by
  obtain ⟨x, rfl⟩ := hsc
  have hx : x ≠ 0 := by rintro rfl; exact hne op_scalar_zero
  obtain ⟨g, hgr, hgl, hgr'⟩ : ∃ g : D.R, Op.Rat D.n g ∧ g * Op.scalar x = 1 ∧ Op.scalar x * g = 1 :=
    ⟨Op.scalar x⁻¹, by
      obtain ⟨y, hy, hg, hgy⟩ := hf
      refine ⟨x * y, mul_ne_zero hx hy, ?_, ?_⟩
      · show Op.Good D.n (Op.scalar (x * y))
        rw [op_scalar_mul, op_scalar_commute x (Op.scalar y)]
        exact hgy
      · show Op.Good D.n (Op.scalar (x * y) * Op.scalar x⁻¹)
        rw [op_scalar_mul, mul_assoc, ← op_scalar_mul y x⁻¹,
          ← op_scalar_mul x (y * x⁻¹),
          show x * (y * x⁻¹) = y by field_simp [hx]]
        exact hg,
     by rw [← op_scalar_mul, inv_mul_cancel₀ hx, op_scalar_one],
     by rw [← op_scalar_mul, mul_inv_cancel₀ hx, op_scalar_one]⟩
  exact hom_bijective_of_comp (g := P.vert g)
    (by change (P.act _).comp (P.act _) = _; rw [← P.act_mul (sc_rat_lift D hgr) (sc_rat_lift D hf),
      show scriptLift D g * scriptLift D (Op.scalar x) = scriptLift D (g * Op.scalar x) from rfl,
      hgl, show scriptLift D (1 : D.R) = 1 from rfl, P.act_one])
    (by change (P.act _).comp (P.act _) = _; rw [← P.act_mul (sc_rat_lift D hf) (sc_rat_lift D hgr),
      show scriptLift D (Op.scalar x) * scriptLift D g = scriptLift D (Op.scalar x * g) from rfl,
      hgr', show scriptLift D (1 : D.R) = 1 from rfl, P.act_one])

end BoardHelpers

end Conjectures.Bsd.ShowCurtain

end
end ScriptAndPlate

section FuseCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete port of `OAI/NumberTheory/ShaFiniteness/Initial/Fuse/`
(`Factor`, `Picture`, `Read`, `Projection`, `Split`, `Shell`, `Uniform`, `Core`)
anchored directly on `Conjectures.Bsd.ShaInitialV2.W6.ShowUpstreamFull` and `CoreFixed`
(with `scriptGFixed D = Module.finrank ℚ D.K`).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W6
open Stage Stage.Obj Tower WC

section FuseCoreSection

variable {D : Script} {S : SquareFull D} [TapeTheoryFull]
variable {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

/-! ## Factor (`Initial/Fuse/Factor.lean`) -/

abbrev still (S : SquareFull D) (s : S.menu) := (S.slot s).can 0

theorem still_spec (S : SquareFull D) (s : S.menu) (w : ℝ) (u : FinPlace D.K) :
    (S.V w).Spec (still S s) (S.ev s w) u (cabHotEv S.toCabinetFull s w u) :=
  ⟨(board_sync_id (S.slot s).toBoard u w 0).comp (cab_ev_spec S.toCabinetFull s w u).sync,
   (cab_ev_spec S.toCabinetFull s w u).sends⟩

theorem still_rational (S : SquareFull D) (s : S.menu) (w : ℝ) :
    (S.V w).Rational (still S s) (S.ev s w) :=
  wc_rational_comp (plate_rational_id (S.slot s) w 0) ⟨0, S.ev_integral s w⟩

def beam (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (w r : ℝ) :=
  (still_spec S s w u).bar r

def hotDigit (S : SquareFull D) (u : FinPlace D.K) (d w : ℝ) :=
  (S.V w).hot (S.V d) (S.tape.digit u.1 d w) u

theorem digit_spec (S : SquareFull D) (u : FinPlace D.K) (d w : ℝ) :
    (S.V w).Spec (S.V d) (S.tape.digit u.1 d w) u (hotDigit S u d w) :=
  WC.Bundle.Integral.specialize (S.tape_valid.digit_integral u.1 d w) u

def tick (S : SquareFull D) (u : FinPlace D.K) (d w r : ℝ) :=
  (digit_spec S u d w).bar r

theorem tick_image (S : SquareFull D) (u : FinPlace D.K) (d : ℝ)
    {Z : (S.V w).obj.Cut} (hx : (S.V w).Neutral Z) (hr : 0 ≤ r) :
    (S.V d).trace u r ((S.tape.digit u.1 d w).map Z) =
      (tick S u d w r).map ((S.V w).trace u r Z) :=
  wc_neutral_trace_map (S.neutral w) (S.neutral d) (S.tape_valid.digit_integral ..)
    (digit_spec S u d w) hx hr

theorem tick_ker_le (S : SquareFull D) (s : S.menu) (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d) (w : ℝ) :
    (tick S u d w r).ker ≤ (beam S u s w r).ker := by
  have h := sc_good_pow D u.1 hd
  have k := sc_wc_pow D u.1 hd (sub_add_cancel w d).le
  have ts := cab_send_spec S.toCabinetFull h k u
  rw [tick, ← wc_trace_ker (S.neutral w) (S.neutral d) (S.tape_valid.digit_integral ..) _ hr,
    S.tape_valid.digit_ker u.1 hd w,
    wc_trace_range (S.neutral _) (S.neutral w) (S.send_integral h k) ts hr]
  have e : (beam S u s w r).comp (ts.bar r) = 0 := by
    rw [beam, ← wc_bar_comp (still_spec S s w u) ts r]
    apply wc_bar_zero
    change ((cabHotEv S.toCabinetFull s w u).comp _).Sends _ _
    rw [cab_hotEv_send S.toCabinetFull s h k u]
    exact fun _ hx => Lat.down_anti _ hlo
      ((S.slot s).pow_lo u d ((cab_ev_spec S.toCabinetFull s _ u).sends hx))
  intro _ hx
  obtain ⟨x, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_ker.mpr (DFunLike.congr_fun e x)

private theorem beam_prefix (S : SquareFull D) (u : FinPlace D.K) (s : S.menu)
    (hw : w ≤ w') (r : ℝ) :
    (beam S u s w' r).comp ((cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u).bar r) =
      beam S u s w r := by
  rw [beam, beam, ← wc_bar_comp (still_spec S s w' u) (cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u) r]
  exact wc_bar_eq _ _ (cab_ev_send_one S.toCabinetFull s hw) _

theorem beam_tick (S : SquareFull D) (s : S.menu) (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d) (w : ℝ) :
    (beam S u s d r).comp (tick S u d w r) = beam S u s w r := by
  rcases le_total w d with hw | hw
  · have e : tick S u d w r = (cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u).bar r := by
      refine wc_bar_eq _ _ ?_ r
      rw [← S.tape_valid.digit_prefix u.1 d hw, S.tape_valid.digit_self]
      rfl
    rw [e, beam_prefix S u s hw]
  · let P := (cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u).bar r
    have e : (tick S u d w r).comp P = ((S.V d).bar u r).id := by
      unfold P tick
      rw [← wc_bar_comp, ← wc_bar_id]
      exact wc_bar_eq _ _ ((S.tape_valid.digit_prefix u.1 d hw).trans (S.tape_valid.digit_self u.1 d)) _
    rw [← beam_prefix S u s hw]
    refine Hom.ext fun x => ?_
    have h : P (tick S u d w r x) - x ∈ (tick S u d w r).ker := by
      rw [Hom.mem_ker, map_sub, sub_eq_zero]
      exact DFunLike.congr_fun e _
    have k := tick_ker_le S s hd hr hlo w h
    rw [Hom.mem_ker, map_sub, sub_eq_zero] at k
    exact k

/-! ## Picture (`Initial/Fuse/Picture.lean`) -/

abbrev pic (S : SquareFull D) (s : S.menu) (X : S.tape.Cut) :=
  SquareFull.scene S (S.tape.sat X) s

private theorem forward_one (S : SquareFull D) {w w' : ℝ} (hw : w ≤ w') (X : S.tape.Cut) :
    (S.send 1 w w').map (S.tape.sat X w) ≤ S.tape.sat X w' :=
  tape_map_sat_le S.tape S.tape_valid (op_is_good_one D) (sc_wc_one D hw)
    (by rw [S.tape_valid.act_one, Hom.one_map])

theorem mono_sat_image (S : SquareFull D) {V : S.W.C.Obj}
    (g : (w : ℝ) → Obj.Hom (S.V w).obj V)
    (hg : ∀ {w w'}, w ≤ w' → (g w').comp (S.send 1 w w') = g w) (X : S.tape.Cut) :
    Monotone (fun w => (g w).map (S.tape.sat X w)) := by
  intro w w' hw
  dsimp only
  rw [← hg hw, Hom.comp_map]
  exact (g w').map_mono (forward_one S hw X)

theorem tendsto_pic (S : SquareFull D) (s : S.menu) (X : S.tape.Cut) :
    Tendsto (fun w => (S.ev s w).map (S.tape.sat X w)) atTop (𝓝 (pic S s X)) :=
  tendsto_atTop_iSup (mono_sat_image S _ (cab_ev_send_one S.toCabinetFull s) X)

private theorem wc_neutral_map' {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {X : A.obj.Cut} (hx : A.Neutral X) :
    B.Neutral (f.map X) := by
  have h := (wc_neutral_grade ha hb hf hx (wc_neutral_bot B)).2
  simpa only [sup_bot_eq] using h

private theorem tape_small_sup' {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y) :
    S.tape.Small (X ⊔ Y) := by
  obtain ⟨h1, hX⟩ := hx
  obtain ⟨h2, hY⟩ := hy
  refine ⟨max h1 0 + max h2 0, fun w => ?_⟩
  rcases le_total w 0 with hw | hw
  · have hle : w * len (X ⊔ Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw (Cut.len_nonneg _)
    linarith [Cut.len_nonneg (S.tape.sat (X ⊔ Y) w), le_max_right h1 0, le_max_right h2 0]
  · have hmod1 := len_val X Y
    have hmod2 := len_val (S.tape.sat X w) (S.tape.sat Y w)
    have hinf : len (S.tape.sat X w ⊓ S.tape.sat Y w) ≤ w * len (X ⊓ Y) := by
      rw [← show S.tape.sat (X ⊓ Y) w = S.tape.sat X w ⊓ S.tape.sat Y w from
        congrFun (S.tape_valid.sat_inf X Y) w]
      exact tape_len_sat_le S.tape S.tape_valid (X ⊓ Y) hw
    have hsup : len (S.tape.sat X w ⊔ S.tape.sat Y w) ≤ len (S.tape.sat (X ⊔ Y) w) :=
      len_mono (sup_le (tape_sat_mono S.tape le_sup_left w) (tape_sat_mono S.tape le_sup_right w))
    have hmodw : w * len (X ⊓ Y) + w * len (X ⊔ Y) = w * len X + w * len Y := by
      have := congrArg (w * ·) hmod1; linarith
    linarith [hX w, hY w, le_max_left h1 0, le_max_left h2 0]

private theorem tape_small_inf' {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y) :
    S.tape.Small (X ⊓ Y) := by
  obtain ⟨h1, hX⟩ := hx
  obtain ⟨h2, hY⟩ := hy
  refine ⟨max h1 0 + max h2 0, fun w => ?_⟩
  rcases le_total w 0 with hw | hw
  · have hle : w * len (X ⊓ Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw (Cut.len_nonneg _)
    linarith [Cut.len_nonneg (S.tape.sat (X ⊓ Y) w), le_max_right h1 0, le_max_right h2 0]
  · have hmod1 := len_val X Y
    have hmod2 := len_val (S.tape.sat X w) (S.tape.sat Y w)
    have hsup : len (S.tape.sat X w ⊔ S.tape.sat Y w) ≤ w * len (X ⊔ Y) :=
      (len_mono (sup_le (tape_sat_mono S.tape le_sup_left w) (tape_sat_mono S.tape le_sup_right w))).trans
        (tape_len_sat_le S.tape S.tape_valid (X ⊔ Y) hw)
    have hinf : S.tape.sat (X ⊓ Y) w = S.tape.sat X w ⊓ S.tape.sat Y w :=
      congrFun (S.tape_valid.sat_inf X Y) w
    rw [hinf]
    have hmodw : w * len (X ⊓ Y) + w * len (X ⊔ Y) = w * len X + w * len Y := by
      have := congrArg (w * ·) hmod1; linarith
    linarith [hX w, hY w, le_max_left h1 0, le_max_left h2 0]

theorem tendsto_digit (S : SquareFull D) (p : Nat.Primes) (d : ℝ) {X : S.tape.Cut} (hx : S.tape.Small X) :
    Tendsto (fun w => (S.tape.digit p d w).map (S.tape.sat X w))
      atTop (𝓝 (S.tape.read p d X)) := by
  rw [S.tape_valid.read_sat p d hx]
  exact tendsto_atTop_iSup (mono_sat_image S _ (S.tape_valid.digit_prefix p d) X)

theorem ev_le_pic (S : SquareFull D) (s : S.menu) (w : ℝ) (X : S.tape.Cut) :
    (S.ev s w).map (S.tape.sat X w) ≤ pic S s X :=
  le_iSup (fun w => (S.ev s w).map (S.tape.sat X w)) w

theorem substantial_pic (S : SquareFull D) (s : S.menu) (w : ℝ) (X : S.tape.Cut) :
    Substantial ((S.slot s).can w) (pic S s X) :=
  mem_closure_of_tendsto (tendsto_pic S s X) (Eventually.of_forall fun w' => by
    have hgood : (S.V w').Good (S.tape.sat X w') := by
      change (S.V w').deg (S.tape.sat X w') ≠ ⊥
      rw [S.tape_valid.deg_sat X w']
      exact WithBot.coe_ne_bot
    have k := wc_rational_map ⟨0, S.ev_integral s w'⟩ hgood
    exact (plate_good_can (S.slot s) w).mpr ((plate_good_can (S.slot s) w').mp k))

theorem pic_mono (S : SquareFull D) (s : S.menu) : Monotone (pic S s) :=
  fun _ _ h => iSup_mono fun w => (S.ev s w).map_mono (tape_sat_mono S.tape h w)

theorem pic_bot (S : SquareFull D) (s : S.menu) : pic S s ⊥ = ⊥ := by
  simp only [pic, SquareFull.scene, tape_sat_bot S.tape S.tape_valid]
  refine le_bot_iff.mp (iSup_le fun w => ?_)
  exact Hom.map_bot _ |>.le

theorem vert_pic (S : SquareFull D) (s : S.menu) {X Y : S.tape.Cut} (hf : Op.Good D.n f)
    (h : (S.tape.act f).map X ≤ Y) :
    ((S.slot s).vert f).map (pic S s X) ≤ pic S s Y := by
  rw [pic, SquareFull.scene, Hom.map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← S.ev_send s hf le_rfl, Hom.comp_map]
  exact (Hom.map_mono _ (tape_map_sat_le S.tape S.tape_valid hf le_rfl h)).trans (ev_le_pic ..)

theorem scalar_pic (S : SquareFull D) (s : S.menu) {X : S.tape.Cut} (hf : Op.Good D.n f)
    (hs : OpScalar f) (hx : S.tape.Adm X) :
    ((S.slot s).vert f).Stable (pic S s X) :=
  vert_pic S s hf (S.tape_valid.stable_scalar (op_good_rat hf) hs hx)

theorem stable_pic (S : SquareFull D) (s : S.menu) {X : S.tape.Cut} (hx : S.tape.Adm X) :
    (S.slot s).Stable (pic S s X) := by
  intro q d
  have aux {r : ℝ} (hr : 0 ≤ r) :
      ((S.slot s).vert (scriptPow D q r)).map (pic S s X) = pic S s X :=
    eq_of_len_eq (scalar_pic S s (sc_good_pow D q hr) (sc_scalar_pow D q r) hx)
      (Hom.len_map_of_injective
        (plate_vert_scalar_bijective (S.slot s).toBAction (sc_rat_pow D q r)
          (sc_scalar_pow D q r) (fun hz => by
            have hm : scriptPow D q r * scriptPow D q (-r) = 1 := by
              rw [← sc_pow_add, add_neg_cancel, sc_pow_zero]
            rw [hz, zero_mul] at hm
            exact (op_scalar_ne_zero (S := D.S) (G := Gate)
              (one_ne_zero (α := Conjectures.Bsd.ShaAvArenaV2.NSA.Hy D.K)))
              (by rw [op_scalar_one, ← hm]))).1 _)
  rcases le_total 0 d with h | h
  · exact (aux h).le
  · calc ((S.slot s).vert (scriptPow D q d)).map (pic S s X)
        = ((S.slot s).vert (scriptPow D q d)).map
            (((S.slot s).vert (scriptPow D q (-d))).map (pic S s X)) := by
          rw [aux (neg_nonneg.mpr h)]
      _ ≤ pic S s X := by
          rw [← Hom.comp_map]
          have hm : ((S.slot s).vert (scriptPow D q d)).comp ((S.slot s).vert (scriptPow D q (-d))) =
              (S.slot s).obj.id := by
            change ((S.slot s).act _).comp ((S.slot s).act _) = _
            rw [← (S.slot s).act_mul (sc_rat_lift D (sc_rat_pow D q d))
                (sc_rat_lift D (sc_rat_pow D q (-d))),
              show scriptLift D (scriptPow D q d) * scriptLift D (scriptPow D q (-d)) =
                scriptLift D (scriptPow D q d * scriptPow D q (-d)) from rfl,
              ← sc_pow_add, add_neg_cancel, sc_pow_zero,
              show scriptLift D (1 : D.R) = 1 from rfl, (S.slot s).act_one]
          rw [hm, Hom.id_map]

/-! ## Read (`Initial/Fuse/Read.lean`) -/

def shoot (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (w r : ℝ)
    (Z : (S.V w).obj.Cut) :=
  (beam S u s w r).map ((S.V w).trace u r Z)

theorem shoot_mono (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (w r : ℝ) :
    Monotone (shoot S u s w r) :=
  fun _ _ h => Hom.map_mono _ (wc_trace_mono (S.V w) u r h)

theorem continuous_shoot (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (w r : ℝ) :
    Continuous (shoot S u s w r) :=
  (beam S u s w r).continuous_map.comp (wc_continuous_cut_red (S.V w) u ..)

theorem shoot_digit (S : SquareFull D) {s : S.menu} (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    {Z : (S.V w).obj.Cut} (hx : (S.V w).Neutral Z) :
    shoot S u s d r ((S.tape.digit u.1 d w).map Z) = shoot S u s w r Z := by
  rw [shoot, tick_image S u d hx hr, ← Hom.comp_map, beam_tick S s hd hr hlo]
  rfl

theorem shoot_le_read (S : SquareFull D) {s : S.menu} {X : S.tape.Cut} (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (w : ℝ) :
    shoot S u s w r (S.tape.sat X w) ≤ shoot S u s d r (S.tape.read u.1 d X) := by
  rw [← shoot_digit S hd hr hlo (S.tape_valid.deg_sat X w), S.tape_valid.read_sat u.1 d hx]
  exact shoot_mono S _ _ _ _ (le_iSup (fun v => (S.tape.digit _ d v).map (S.tape.sat X v)) w)

theorem shoot_map_read (S : SquareFull D) {s : S.menu} {X : S.tape.Cut} (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (hf : Op.Good D.n f) :
    shoot S u s d r ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)) ≤
      (still S s).trace u r (((S.slot s).vert f).map (pic S s X)) := by
  refine le_of_tendsto ((continuous_shoot S ..).continuousAt.tendsto.comp
    ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
      (tendsto_digit S u.1 d hx))) (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply]
  rw [← Hom.comp_map, ← S.tape_valid.digit_act _ _ hf le_rfl, Hom.comp_map,
    shoot_digit S hd hr hlo
      (wc_neutral_map' (S.neutral w) (S.neutral _) (S.send_integral hf le_rfl) (S.tape_valid.deg_sat ..))]
  refine wc_bar_map_le (still_spec S s (w + Op.cost D.n f) u) _ ?_
  have hev : (S.ev s (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f)) =
      ((S.slot s).vert f).comp (S.ev s w) := S.ev_send s hf le_rfl
  calc (S.ev s (w + Op.cost D.n f)).map ((S.send f w (w + Op.cost D.n f)).map (S.tape.sat X w))
      = ((S.ev s (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))).map (S.tape.sat X w) :=
        (Hom.comp_map _ _ _).symm
    _ = (((S.slot s).vert f).comp (S.ev s w)).map (S.tape.sat X w) := by rw [hev]
    _ = ((S.slot s).vert f).map ((S.ev s w).map (S.tape.sat X w)) := Hom.comp_map _ _ _
    _ ≤ ((S.slot s).vert f).map (pic S s X) := Hom.map_mono _ (ev_le_pic ..)

theorem shoot_read (S : SquareFull D) {s : S.menu} {X : S.tape.Cut} (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) :
    shoot S u s d r (S.tape.read u.1 d X) ≤ (still S s).trace u r (pic S s X) := by
  have h1 := shoot_map_read S hd hr hlo hx (op_is_good_one D)
  have hda : S.tape.digAct u.1 d 1 = (S.V d).obj.id := by
    have h := S.tape_valid.digit_act u.1 d (op_is_good_one D) (w := d) (w' := d) (sc_wc_one D le_rfl)
    rw [S.tape_valid.digit_self, cab_send_one_self] at h
    exact h.symm
  rw [hda, Hom.id_map, BAction.vert,
    show scriptLift D (1 : D.R) = 1 from rfl, (S.slot s).act_one, Hom.id_map] at h1
  exact h1

theorem shoot_sup (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (hr : 0 ≤ r)
    {A B : (S.V w).obj.Cut} (hx : (S.V w).Neutral A) (hy : (S.V w).Neutral B) :
    shoot S u s w r (A ⊔ B) = shoot S u s w r A ⊔ shoot S u s w r B := by
  have e := (wc_neutral_trace_grade (S.neutral w) (S.neutral w) (S.V w).integral_id
    ((S.V w).spec_id u) hx hy hr).2
  rw [Hom.id_map, wc_bar_id, Hom.id_map] at e
  unfold shoot
  rw [e, Hom.map_sup]

theorem gap_shoot (S : SquareFull D) (u : FinPlace D.K) (s : S.menu) (w : ℝ) (hr : 0 ≤ r)
    (A B : (S.V w).obj.Cut) :
    gap (shoot S u s w r A) (shoot S u s w r B) ≤ gap A B * r :=
  (Hom.gap_map_le_map ..).trans (wc_gap_trace_le (S.V w) u hr A B)

theorem gap_shoot_image (S : SquareFull D) {s : S.menu} {X Y : S.tape.Cut} (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d)
    (hx : S.tape.Small X) (hy : S.tape.Small Y) (hf : Op.Good D.n f) (w : ℝ) :
    let I := (S.tape.act f).map X ⊔ Y
    gap (shoot S u s w r (S.tape.sat I w))
        ((still S s).trace u r (((S.slot s).vert f).map (pic S s X) ⊔ pic S s Y)) ≤
      gap (S.tape.read u.1 d I)
          ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X) ⊔ S.tape.read u.1 d Y) * r := by
  intro I
  have hi : S.tape.Small I := tape_small_sup' (S.tape_valid.small_map hf hx) hy
  refine le_trans ?_ (gap_shoot S u s d hr _ _)
  refine gap_mono (shoot_le_read S hd hr hlo hi w) ?_
  rw [shoot_sup S _ _ hr
    (wc_neutral_map' (S.neutral d) (S.neutral d) (S.tape_valid.digAct_integral _ _ hf)
      (S.tape_valid.deg_read _ _ (subset_closure hx)))
    (S.tape_valid.deg_read _ _ (subset_closure hy))]
  exact sup_le
    ((shoot_map_read S hd hr hlo hx hf).trans (wc_trace_mono _ _ _ le_sup_left))
    ((shoot_read S hd hr hlo hy).trans (wc_trace_mono _ _ _ le_sup_right))

/-! ## Projection (`Initial/Fuse/Projection.lean`) -/

theorem eventually_lo {s : S.menu} (p : Nat.Primes) (r : ℝ) :
    ∀ᶠ d in atTop, r ≤ s.val.lo p d := by
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((r + s.val.err p) * s.val.b)]
    with d hd h
  rw [stamp_lo_pos s.val p hd, le_sub_iff_add_le, le_div_iff₀ s.val.pos']
  exact h

theorem exists_gap_small (S : SquareFull D) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (hf : Op.Good D.n f) {ε : ℝ} (hε : 0 < ε) :
    let I := (S.tape.act f).map X ⊔ Y
    ∃ p : Nat.Primes, ∀ d : ℝ, gap (S.tape.read p d I)
      ((S.tape.digAct p d f).map (S.tape.read p d X) ⊔ S.tape.read p d Y) ≤ ε := by
  intro I
  by_contra! h
  choose d hd using h
  have k : Summable (fun p =>
      gap (S.tape.read p (d p) I)
        ((S.tape.digAct p (d p) f).map (S.tape.read p (d p) X) ⊔ S.tape.read p (d p) Y)) :=
    summable_of_sum_le (fun _ => gap_nonneg ..) (fun s => S.tape_valid.read_rebate s hf hx hy d)
  obtain ⟨p, hp⟩ := (k.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)).exists
  exact (hd p).not_ge hp.le

theorem pic_image (S : SquareFull D) (s : S.menu) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (hf : Op.Good D.n f) :
    pic S s ((S.tape.act f).map X ⊔ Y) =
      ((S.slot s).vert f).map (pic S s X) ⊔ pic S s Y := by
  refine le_antisymm ?_ (sup_le (vert_pic S s hf le_sup_left) (pic_mono S s le_sup_right))
  have sub : Substantial (still S s) (((S.slot s).vert f).map (pic S s X) ⊔ pic S s Y) :=
    wc_substantial_sup
      (wc_rational_map_substantial
        ⟨_, plate_fee_vert (S.full s) hf 0 0⟩
        (substantial_pic S s 0 X))
      (substantial_pic S s 0 Y)
  refine iSup_le fun w =>
    gap_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (gap_nonneg ..))
  obtain ⟨p, hp⟩ := exists_gap_small S hx hy hf hε
  have hne_emb : Nonempty (FinEmb D.K p) := by
    have hcard : @Fintype.card (D.K →+* Cp p) (NumberField.Embeddings.instFintypeRingHom D.K (Cp p)) =
        Module.finrank ℚ D.K := NumberField.Embeddings.card D.K (Cp p)
    exact @Fintype.card_pos_iff (D.K →+* Cp p) (NumberField.Embeddings.instFintypeRingHom D.K (Cp p))
      |>.mp (hcard.symm ▸ Module.finrank_pos)
  let u : FinPlace D.K := ⟨p, VPlace.mk hne_emb.some⟩
  rw [zero_add]
  have hgood_sat : (S.V w).Good (S.tape.sat ((S.tape.act f).map X ⊔ Y) w) := by
    change (S.V w).deg _ ≠ ⊥
    rw [S.tape_valid.deg_sat _ w]
    exact WithBot.coe_ne_bot
  refine wc_detect (still_rational S s w) (still_spec S s w u)
    (subset_closure hgood_sat)
    sub ?_
  intro r hr
  obtain ⟨d, hd, hlo⟩ := ((eventually_ge_atTop 0).and (eventually_lo (s := s) p r)).exists
  exact (gap_shoot_image S (u := u) hd hr.le hlo hx hy hf w).trans
    (mul_le_mul_of_nonneg_right (hp d) hr.le)

/-! ## Split (`Initial/Fuse/Split.lean`) -/

theorem pr_spec (S : SquareFull D) (hu : Separates D u) (s : S.menu) (σ : D.Br) :
    (still S s).Spec (still S s) ((S.slot s).pr {σ}) u ((S.slot s).hot u (scriptProj D {σ})) :=
  ⟨(S.slot s).sync (sc_rat_proj D {σ}) 0 0 u, plate_sends_proj (S.full s) {σ} hu.unram⟩

theorem lifted_spec (S : SquareFull D) (hu : Separates D u) (s : S.menu) (hf : Op.Good D.n f) :
    (still S s).Spec (still S s) ((S.slot s).vert f) u ((S.slot s).hot u (scriptLift D f)) :=
  ⟨(S.slot s).sync (sc_rat_lift D (op_good_rat hf)) 0 0 u,
   plate_sends_base_unram_fixed (S.full s) (sc_rat_lift D (op_good_rat hf)) hu.unram
     (sc_bop_integralAtFixed_of_good D (sc_good_lift D hf) (VPlaceRep u.2))⟩

theorem imitate (S : SquareFull D) (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (hu : Separates D u) (l : List S.menu) (σ : D.Br)
    (r : ℝ) (hd : 0 ≤ d) :
    ∃ (f : D.R) (_ : Op.Good D.n f), OpScalar f ∧
      Op.DivAt D.n (D.emb (VPlaceRep u.2) σ) d (1 - f) ∧
      (∀ v : FinEmb D.K u.1, VPlace.mk v ≠ VPlace.mk (D.emb (VPlaceRep u.2) σ) →
        Op.DivAt D.n v d f) ∧
      ∀ s ∈ l, (pr_spec S hu s σ).bar r = (lifted_spec S hu s ‹_›).bar r := by
  classical
  have e : ∀ᶠ t in atTop, ∀ s : l.toFinset, r ≤ s.val.val.lo u.1 t :=
    eventually_all.mpr fun s => eventually_lo (s := s.val) u.1 r
  obtain ⟨t, ht, hlo⟩ := ((eventually_ge_atTop d).and e).exists
  obtain ⟨f, hs, hf, -, h1, h2⟩ :=
    op_crt_one (S := D.S) (G := Gate) (n := D.n) (D.emb (VPlaceRep u.2) σ) (hd.trans ht)
  refine ⟨f, hf, hs, op_divAt_mono h1 ht, fun v hv => op_divAt_mono (h2 v hv) ht, fun s h => ?_⟩
  have hsub_rat : scriptBopRat D (scriptProj D {σ} - scriptLift D f) := by
    intro τ
    simp only [Pi.sub_apply, sc_proj_apply, Set.mem_singleton_iff, scriptLift]
    by_cases hτ : τ = σ
    · rw [ite_eq_left hτ]
      obtain ⟨y, hy, hgy, hgy1⟩ := op_good_rat hf
      exact ⟨y, hy, hgy, by
        rw [mul_sub, mul_one]; exact (op_good_sub hgy hgy1).1⟩
    · rw [ite_eq_right hτ, zero_sub]
      obtain ⟨y, hy, hgy, hgy1⟩ := op_good_rat hf
      exact ⟨y, hy, hgy, by rw [mul_neg]; exact (op_good_neg hgy1).1⟩
  have k : bopDivAt D (scriptProj D {σ} - scriptLift D f) (VPlaceRep u.2) t := by
    intro τ
    simp only [Pi.sub_apply, sc_proj_apply, Set.mem_singleton_iff, scriptLift]
    by_cases hτ : τ = σ
    · subst τ; rwa [ite_eq_left rfl]
    · rw [ite_eq_right hτ, zero_sub]
      have hneg := op_divAt_sub op_divAt_zero
        (h2 (D.emb (VPlaceRep u.2) τ) fun he => hτ (hu.inj (by
          change vplaceTwist D u.2 τ = vplaceTwist D u.2 σ
          rw [← vplace_mk_rep u.2, vplaceTwist_mk, vplaceTwist_mk]
          exact he)))
      simpa only [zero_sub] using hneg
  apply wc_bar_close
  have hsub_eq := board_hot_sub (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_lift D (op_good_rat hf)) hsub_rat
  intro x hx
  change ((S.slot s).hot u (scriptProj D {σ}) - (S.slot s).hot u (scriptLift D f)) x ∈ ((S.slot s).base u).down r
  rw [show ((S.slot s).hot u (scriptProj D {σ}) - (S.slot s).hot u (scriptLift D f)) x =
      (S.slot s).hot u (scriptProj D {σ} - scriptLift D f) x from DFunLike.congr_fun hsub_eq.symm x]
  exact Lat.down_anti _ (hlo ⟨s, List.mem_toFinset.mpr h⟩)
    (plate_sends_lo_unram (hfull s) hsub_rat hu.unram k hx)

theorem split_pic (S : SquareFull D) (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (s : S.menu) {X : S.tape.Cut} (hx : S.tape.Adm X) :
    (S.slot s).Split (pic S s X) := by
  obtain ⟨u, hu, -⟩ := exists_separates D 0
  intro σ
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  have q : (still S s).Rational (still S s) ((S.slot s).pr {σ}) :=
    plate_rational_pr (S.full s) σ 0 0
  refine wc_detect q (pr_spec S hu s σ) (substantial_pic S s 0 X) (substantial_pic S s 0 X) ?_
  intro r _
  obtain ⟨f, hf, hs, -, -, e⟩ := imitate S hfull hu [s] σ r (le_refl 0)
  rw [e s (by simp), zero_mul]
  exact le_of_eq (gap_eq_zero.mpr (wc_bar_map_le (lifted_spec S hu s hf) _ (scalar_pic S s hf hs hx)))

/-! ## Shell (`Initial/Fuse/Shell.lean`) -/

private theorem gap_add_target' {C : Stage} [C.Full] {U : C.Obj} (A B C' : U.Cut) :
    gap A (B ⊓ C') ≤ gap A B + gap A C' := by
  unfold gap
  have hmod := len_val (A ⊓ B) (A ⊓ C')
  have hsup : len ((A ⊓ B) ⊔ (A ⊓ C')) ≤ len A :=
    len_mono (sup_le inf_le_left inf_le_left)
  have hinf : (A ⊓ B) ⊓ (A ⊓ C') = A ⊓ (B ⊓ C') := by ac_rfl
  rw [hinf] at hmod
  linarith

private theorem gap_list {C : Stage} [C.Full] {U : C.Obj} {ι : Type*}
    (A : U.Cut) (l : List ι) (K : ι → U.Cut) (c : ι → ℝ)
    (h : ∀ i ∈ l, gap A (K i) ≤ c i) :
    gap A (⨅ i ∈ l, K i) ≤ (l.map c).sum := by
  induction l with
  | nil => simp [gap_of_le le_top]
  | cons i l ih =>
    rw [show (⨅ j ∈ i :: l, K j) = K i ⊓ (⨅ j ∈ l, K j) by simp [iInf_or, iInf_inf_eq]]
    simp only [List.map_cons, List.sum_cons]
    exact (gap_add_target' ..).trans (add_le_add (h i (by simp))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem shell_ker (h : ShowUpstreamFull S) (u : FinPlace D.K)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : StampTiles t a (a * u.1.val) (l.map Subtype.val))
    (hd : 0 < d) (ht : d < t * Real.log u.1.val) :
    ∃ r > 0, ∀ w ≥ d,
      (⨅ s ∈ l, (beam S u s w r).ker) ≤ (tick S u d w r).ker := by
  obtain ⟨r, hr, k⟩ := h.shell S.tape S.tape_valid u ha hl hd ht
  refine ⟨r, hr, ?_⟩
  intro w hw x hx
  obtain ⟨x, rfl⟩ := ((S.V w).base u).cls_surj _ x
  refine Hom.mem_ker.mpr ((wc_bar_cls_eq_zero (digit_spec S u d w) r x).mpr
    (k w hw x x.2 fun s hs => ?_))
  have le : (⨅ s ∈ l, (beam S u s w r).ker) ≤ (beam S u s w r).ker := iInf₂_le s hs
  exact (wc_bar_cls_eq_zero (still_spec S s w u) r x).mp (Hom.mem_ker.mp (le hx))

private theorem shoot_imitate {s : S.menu} {X : S.tape.Cut} (hu : Separates D u)
    (hf : Op.Good D.n f) (hw : w + Op.cost D.n f ≤ w') {σ : D.Br}
    (he : (pr_spec S hu s σ).bar r = (lifted_spec S hu s hf).bar r) (hr : 0 ≤ r) :
    shoot S u s w' r ((S.send f w w').map (S.tape.sat X w)) ≤
      (still S s).trace u r ((S.slot s).branch σ (pic S s X)) := by
  have e : (beam S u s w' r).comp ((cab_send_spec S.toCabinetFull hf hw u).bar r) =
      ((pr_spec S hu s σ).bar r).comp (beam S u s w r) := by
    rw [he, beam, beam, ← wc_bar_comp (still_spec S s w' u) (cab_send_spec S.toCabinetFull hf hw u),
      ← wc_bar_comp (lifted_spec S hu s hf) (still_spec S s w u)]
    exact wc_bar_eq _ _ (S.ev_send s hf hw) _
  rw [shoot, wc_neutral_trace_map (S.neutral w) (S.neutral w') (S.send_integral hf hw)
    (cab_send_spec S.toCabinetFull hf hw u) (S.tape_valid.deg_sat X w) hr,
    ← Hom.comp_map, e, Hom.comp_map]
  exact (Hom.map_mono _ (wc_bar_map_le (still_spec S s w u) r (ev_le_pic ..))).trans
    (wc_bar_map_le (pr_spec S hu s σ) _ le_rfl)

private theorem shell_short (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) (hu : Separates D u) (σ : D.Br)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : StampTiles t a (a * u.1.val) (l.map Subtype.val))
    {X : S.tape.Cut} (hx : S.tape.Small X) (hd : 0 < d) (ht : d < t * Real.log u.1.val) :
    d * (len X / scriptGFixed D) ≤ (l.map fun s => len ((S.slot s).branch σ (pic S s X))).sum := by
  obtain ⟨r, hr, hk⟩ := shell_ker h u ha hl hd ht
  obtain ⟨f, hf, hs, h1, h2, e⟩ := imitate S hfull hu l σ r hd.le
  have b : d * (len X / scriptGFixed D) ≤
      len ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)) := by
    rw [S.tape_valid.len_digAct_map_read_crt hx hd.le hf hs h1 h2,
      show d * (len X / scriptGFixed D) = 1 / scriptGFixed D * d * len X by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (one_div_scriptGFixed_le_weight D _) hd.le) (Cut.len_nonneg _)
  refine b.trans (le_of_tendsto (continuous_len.continuousAt.tendsto.comp
    ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
      (tendsto_digit S u.1 d hx))) (Eventually.of_forall fun w => ?_))
  simp only [Function.comp_apply]
  let w' := max (w + Op.cost D.n f) d
  have hw : w + Op.cost D.n f ≤ w' := le_max_left ..
  apply le_of_mul_le_mul_right _ hr
  rw [← Hom.comp_map, ← S.tape_valid.digit_act u.1 d hf hw, Hom.comp_map,
    ← wc_len_trace (S.V d) u hr.le, tick_image S u d
      (wc_neutral_map' (S.neutral w) (S.neutral w') (S.send_integral hf hw) (S.tape_valid.deg_sat ..)) hr.le,
    Hom.len_map, ← List.sum_map_mul_right]
  refine (gap_anti_right _ (hk w' (le_max_right ..))).trans (gap_list _ _ _ _ ?_)
  intro s hls
  rw [show gap ((S.V w').trace u r ((S.send f w w').map (S.tape.sat X w))) (beam S u s w' r).ker =
      len (shoot S u s w' r ((S.send f w w').map (S.tape.sat X w))) from
    (Hom.len_map (beam S u s w' r) _).symm]
  exact (len_mono (shoot_imitate hu hf hw (e s hls) hr.le)).trans_eq
    (wc_len_trace (still S s) u hr.le _)

theorem show_period (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) (hu : Separates D u) (σ : D.Br)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hl : StampTiles t a (a * u.1.val) (l.map Subtype.val))
    {X : S.tape.Cut} (hx : S.tape.Small X) :
    t * Real.log u.1.val * (len X / scriptGFixed D) ≤
      (l.map fun s => len ((S.slot s).branch σ (pic S s X))).sum := by
  have pos : 0 < t * Real.log u.1.val :=
    mul_pos ht (Real.log_pos (by exact_mod_cast u.1.prop.one_lt))
  exact le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
    (mem_of_superset (Ioo_mem_nhdsLT pos) fun _ hz => shell_short hfull h hu σ ha hl hx hz.1 hz.2)

/-! ## Uniform (`Initial/Fuse/Uniform.lean`) -/

private theorem tariff (D : Script) (w m : ℝ) :
    (∑ _ : D.Br, w * (m / scriptGFixed D)) = w * m := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_eq_scriptGFixed]
  field_simp [(scriptGFixed_pos D).ne']

private theorem branch_len_sum (S : SquareFull D) (s : S.menu) {Z : (S.slot s).obj.Cut}
    (hs : (S.slot s).Split Z) :
    ∑ σ : D.Br, len ((S.slot s).branch σ Z) = len Z := by
  have hortho : Ortho (fun σ : D.Br => (S.slot s).pr {σ}) := by
    refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {σ})) = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp ((S.slot s).act (scriptProj D {τ})) = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ})]
      have hm : scriptProj D {σ} * scriptProj D {τ} = 0 := by
        rw [sc_proj_mul_singleton, ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      rw [hm]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  have hsum_pr : ∑ σ : D.Br, (S.slot s).pr {σ} = 1 := by
    classical
    have aux : ∀ A : Finset D.Br, scriptBopRat D (∑ σ ∈ A, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ A, scriptProj D {σ}) = ∑ σ ∈ A, (S.slot s).pr {σ} := fun A => by
      induction A using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          simp; have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a A ha ih =>
        have hrat_ins : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ A, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ A, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ih.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hrat_ins, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha, (S.slot s).act_add (sc_rat_proj D {a}) ih.1, ih.2]
    have h := (aux Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h
    exact h.symm
  exact (hortho.len_eq_sum hsum_pr hs).symm

private theorem total_branch_sum (S : SquareFull D) (hfull : ∀ s, PlateFullFixed D (S.slot s)) {X : S.tape.Cut} (hx : S.tape.Small X) (l : List S.menu) :
    (∑ σ : D.Br, (l.map fun s => len ((S.slot s).branch σ (pic S s X))).sum) =
      (l.map fun s => len (pic S s X)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [branch_len_sum S s (split_pic S hfull s (subset_closure hx)), ih]

private theorem exact_price (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (bound : ∀ s, len (pic S s X) + len (pic S s Y) ≤ s.val.width * (len X + len Y))
    (hu : Separates D u) {t : ℝ} (ht : 0 < t) (σ : D.Br) :
    ShowTheoryParts.Menu.Exact (M := menuToParts S.menu h.all) t
      (fun s => len ((S.slot ⟨partsToStamp s.val, h.all _⟩).branch σ
        (pic S ⟨partsToStamp s.val, h.all _⟩ X)))
      (len X / scriptGFixed D) (Real.log u.1.val) := by
  intro x l hl
  have hwidth := hl.width
  have hpath := hl
  rw [ShowTheoryParts.Menu.Path, Real.exp_add, Real.exp_log (by exact_mod_cast u.1.prop.pos)] at hpath
  let l' : List S.menu := l.map fun s => ⟨partsToStamp s.val, h.all _⟩
  have hl' : StampTiles t (Real.exp x) (Real.exp x * u.1.val) (l'.map Subtype.val) := by
    have hmap : l'.map Subtype.val = (l.map Subtype.val).map partsToStamp := by
      simp [l', List.map_map, Function.comp_def]
    rw [hmap]
    clear hwidth hl
    have aux : ∀ (a : ℝ) (ms : List ShowTheoryParts.Stamp),
        ShowTheoryParts.Stamp.Tiles t a (Real.exp x * u.1.val) ms →
        StampTiles t a (Real.exp x * u.1.val) (ms.map partsToStamp) := by
      intro a ms
      induction ms generalizing a with
      | nil => exact id
      | cons m ms ih => intro hm; exact ⟨hm.1, hm.2.1, ih _ hm.2.2⟩
    exact aux (Real.exp x) (l.map Subtype.val) hpath
  let w := t * Real.log u.1.val
  have low {Z : S.tape.Cut} (hz : S.tape.Small Z) (τ : D.Br) (_ : τ ∈ Finset.univ) :
      w * (len Z / scriptGFixed D) ≤ (l'.map fun s => len ((S.slot s).branch τ (pic S s Z))).sum :=
    show_period hfull h hu τ (Real.exp_pos x) ht hl' hz
  have hsum_eq : (l.map fun s => len ((S.slot ⟨partsToStamp s.val, h.all _⟩).branch σ
        (pic S ⟨partsToStamp s.val, h.all _⟩ X))).sum =
      (l'.map fun s => len ((S.slot s).branch σ (pic S s X))).sum := by
    simp [l', List.map_map, Function.comp_def]
  rw [hsum_eq]
  symm
  refine (Finset.sum_eq_sum_iff_of_le (low hx)).mp
    (le_antisymm (Finset.sum_le_sum (low hx)) ?_) σ (Finset.mem_univ _)
  have k := Finset.sum_le_sum (low hy)
  rw [tariff, total_branch_sum S hfull hx]
  rw [tariff, total_branch_sum S hfull hy] at k
  apply le_of_add_le_add_right (a := w * len Y)
  refine (add_le_add le_rfl k).trans ?_
  have hw_eq : (l'.map fun s => s.val.width).sum = w := by
    have : (l'.map fun s => s.val.width).sum = (l.map fun s => s.val.width).sum := by
      simp [l', List.map_map, Function.comp_def, partsToStamp, Stamp.width,
        ShowTheoryParts.Stamp.width, Band.ell, ShowTheoryParts.Band.ell]
    rw [this, hwidth]; ring
  rw [← List.sum_map_add, ← mul_add, ← hw_eq, ← List.sum_map_mul_right]
  exact List.sum_le_sum fun s _ => bound s

private theorem uniform (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (bound : ∀ s, len (pic S s X) + len (pic S s Y) ≤ s.val.width * (len X + len Y))
    (s : S.menu) (σ : D.Br) :
    len ((S.slot s).branch σ (pic S s X)) = s.val.width * (len X / scriptGFixed D) := by
  let sP : menuToParts S.menu h.all := ⟨stampToParts s.val, trivial⟩
  have hlock := ShowTheoryParts.Menu.lock (menuToParts_all S.menu h.all) sP
    (fun s' => len ((S.slot ⟨partsToStamp s'.val, h.all _⟩).branch σ
      (pic S ⟨partsToStamp s'.val, h.all _⟩ X)))
    (fun _ => Cut.len_nonneg _)
    (fun s' => (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol _)))
    (len X / scriptGFixed D)
    (fun n => by
      obtain ⟨u, hu, hn⟩ := exists_separates D n
      exact ⟨u.1, hn, exact_price hfull h hx hy bound hu sP.val.t_pos σ⟩)
  have hres : len ((S.slot ⟨partsToStamp (stampToParts s.val), h.all _⟩).branch σ
        (pic S ⟨partsToStamp (stampToParts s.val), h.all _⟩ X)) =
      s.val.width * (len X / scriptGFixed D) := by
    simpa only [sP, stampToParts_width] using hlock
  have hsub_eq : (⟨partsToStamp (stampToParts s.val), h.all _⟩ : S.menu) = s :=
    Subtype.ext (stampEquiv.left_inv s.val)
  rwa [hsub_eq] at hres

private theorem len_pic_pair (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (bound : ∀ s, len (pic S s X) + len (pic S s Y) ≤ s.val.width * (len X + len Y))
    (s : S.menu) :
    len (pic S s X) = s.val.width * len X := by
  rw [← branch_len_sum S s (split_pic S hfull s (subset_closure hx)), ← tariff D]
  exact Finset.sum_congr rfl fun σ _ => uniform hfull h hx hy bound s σ

theorem frugal_pair (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X Y : S.tape.Cut} (hx : S.tape.Small X) (hy : S.tape.Small Y)
    (bound : ∀ s, len (pic S s X) + len (pic S s Y) ≤ s.val.width * (len X + len Y)) :
    SquareFull.Frugal S S.tape X ∧ SquareFull.Frugal S S.tape Y := by
  refine ⟨⟨hx, fun s => (len_pic_pair hfull h hx hy bound s).le⟩,
    hy, fun s => (len_pic_pair hfull h hy hx ?_ s).le⟩
  intro z
  rw [add_comm, add_comm (len Y)]
  exact bound z

private theorem twice {X : S.tape.Cut} (hx : SquareFull.Frugal S S.tape X) (s : S.menu) :
    len (pic S s X) + len (pic S s X) ≤ s.val.width * (len X + len X) := by
  rw [mul_add]; exact add_le_add (hx.2 s) (hx.2 s)

theorem len_branch_frugal (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X : S.tape.Cut} (hx : SquareFull.Frugal S S.tape X)
    (s : S.menu) (σ : D.Br) :
    len ((S.slot s).branch σ (pic S s X)) = s.val.width * (len X / scriptGFixed D) :=
  uniform hfull h hx.1 hx.1 (twice hx) s σ

theorem len_pic_frugal (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X : S.tape.Cut} (hx : SquareFull.Frugal S S.tape X) (s : S.menu) :
    len (pic S s X) = s.val.width * len X :=
  len_pic_pair hfull h hx.1 hx.1 (twice hx) s

/-! ## Core (`Initial/Fuse/Core.lean`) -/

private theorem fuse (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) {X Y : S.tape.Cut} (hx : SquareFull.Frugal S S.tape X)
    (hy : SquareFull.Frugal S S.tape Y) (hf : Op.Good D.n f) :
    let K := X ⊓ (S.tape.act f).comap Y
    let I := (S.tape.act f).map X ⊔ Y
    (SquareFull.Frugal S S.tape K ∧ SquareFull.Frugal S S.tape I) ∧
    ∀ s, pic S s K = pic S s X ⊓ ((S.slot s).vert f).comap (pic S s Y) := by
  intro K I
  let P := fun s => pic S s X ⊓ ((S.slot s).vert f).comap (pic S s Y)
  have le (s) : pic S s K ≤ P s :=
    le_inf (pic_mono S s inf_le_left)
      ((Hom.gc ..).mp (vert_pic S s hf ((Hom.gc ..).mpr inf_le_right)))
  have total (s) : len (P s) + len (pic S s I) = s.val.width * (len K + len I) := by
    unfold K I P
    rw [pic_image S s hx.1 hy.1 hf, Hom.len_grade, Hom.len_grade,
      len_pic_frugal hfull h hx s, len_pic_frugal hfull h hy s, mul_add]
  obtain ⟨hk, hi⟩ := frugal_pair hfull h (X := K) (Y := I)
    (tape_small_inf' hx.1 (S.tape_valid.small_comap hf hy.1))
    (tape_small_sup' (S.tape_valid.small_map hf hx.1) hy.1)
    (fun s => (add_le_add (len_mono (le s)) le_rfl).trans_eq (total s))
  refine ⟨⟨hk, hi⟩, fun s => eq_of_len_eq (le s) ?_⟩
  apply add_right_cancel (b := len (pic S s I))
  rw [total, len_pic_frugal hfull h hk s, len_pic_frugal hfull h hi s, mul_add]

/-- Main theorem of `Fuse`: `ShowUpstreamFull S` yields `CoreFixed` on `Frugal` cuts! -/
theorem show_core (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) :
    CoreFixed S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s) where
  adm hx := subset_closure hx.1
  bot := ⟨tape_small_bot S.tape S.tape_valid, fun s => by
    change len (pic S s ⊥) ≤ _
    rw [pic_bot S s, Cut.len_bot]
    exact mul_nonneg (stamp_width_pos s.val).le (Cut.len_nonneg _)⟩
  top := ⟨tape_small_top S.tape S.tape_valid, fun s => by
    rw [tape_len_top S.tape S.tape_valid, mul_one]
    exact (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol s))⟩
  grade hx hy _ hf := (fuse hfull h hx hy hf).1
  show_grade s _ _ hx hy _ hf :=
    ⟨(fuse hfull h hx hy hf).2 s, pic_image S s hx.1 hy.1 hf⟩
  split s _ hx := split_pic S hfull s (subset_closure hx.1)
  len_branch s σ _ hx := (len_branch_frugal hfull h hx s σ).trans (by ring)
  cal_branch s σ X hx :=
    h.radial (S.tape.sat X) σ (fun z => len_branch_frugal hfull h hx z σ)
      (fun z q d => by
        have hst := stable_pic S z (subset_closure hx.1) q d
        have hcomm : ((S.slot z).vert (scriptPow D q d)).comp ((S.slot z).pr {σ}) =
            ((S.slot z).pr {σ}).comp ((S.slot z).vert (scriptPow D q d)) := by
          change ((S.slot z).act _).comp ((S.slot z).act _) = ((S.slot z).act _).comp ((S.slot z).act _)
          rw [← (S.slot z).act_mul (sc_rat_lift D (sc_rat_pow D q d)) (sc_rat_proj D {σ}),
              ← (S.slot z).act_mul (sc_rat_proj D {σ}) (sc_rat_lift D (sc_rat_pow D q d))]
          congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D q d) _).eq
        change ((S.slot z).vert (scriptPow D q d)).map (((S.slot z).pr {σ}).map (pic S z X)) ≤
          ((S.slot z).pr {σ}).map (pic S z X)
        rw [← Hom.comp_map, hcomm, Hom.comp_map]
        exact ((S.slot z).pr {σ}).map_mono hst) s

end FuseCoreSection

end Conjectures.Bsd.ShowCurtain

end
end FuseCore

section FsCharged

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Charged plate, local clearance, evaluation pass, and cumulative bite estimates
for `ShowCurtain` (`AreaDense`), anchored directly on `CoreFixed`, `PlateFullFixed`,
and `scriptGFixed`.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/TapeFull/Bridge.lean
- OAI/NumberTheory/ShaFiniteness/Fs/{Flow,Tilt,Width,Quote,Charge,Guard,RedSplit,Adjust,Step,Pass,PassEv,Charged,Paid,Bite}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj Tower WC

/-! ## Local `subPart`, `Fee`, and `Flow` helpers -/

section LocalHelpers

theorem fsChargedAux_subPart_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K : T.Lat} (h : K ≤ L) :
    TapeFull.subPart U L K ≤ L :=
  fun _ hx => by
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact add_mem hy.1 (h hz)

theorem fsChargedAux_subPart_mem_of_mem {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hx : x ∈ L) (hU : x ∈ U) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨x, ⟨hx, hU⟩, 0, zero_mem _, add_zero x⟩

theorem fsChargedAux_subPart_mem_of_right {H : Stage} {M : H.Motion} {T : Tower M}
    {U : T.Sub} {L K : T.Lat} {x : T} (hx : x ∈ K) :
    x ∈ TapeFull.subPart U L K :=
  AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, x, hx, zero_add x⟩

theorem fsChargedAux_subPart_mono {H : Stage} {M : H.Motion} {T : Tower M}
    {U V : T.Sub} {L L' K K' : T.Lat}
    (hU : U ≤ V) (hL : L ≤ L') (hK : K ≤ K') :
    TapeFull.subPart U L K ≤ TapeFull.subPart V L' K' :=
  fun _ hx => by
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨hL hy.1, hU hy.2⟩, _, hK hz, rfl⟩

private theorem lat_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {L K : T.Lat}
    (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

theorem fsChargedAux_subPart_down {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) (t : ℝ) :
    (TapeFull.subPart U L K).down t = TapeFull.subPart U (L.down t) (K.down t) :=
  lat_ext_fg fun x => by
    obtain ⟨y, rfl⟩ := (T.roll t).surjective x
    rw [Lat.roll_mem_down]
    constructor
    · intro hy
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hy
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr
        ⟨T.roll t a, ⟨Lat.roll_mem_down.mpr ha.1, U.rolls t ha.2⟩,
         T.roll t b, Lat.roll_mem_down.mpr hb, rfl⟩
    · intro hy
      obtain ⟨a, ha, b, hb, heq⟩ := AddSubgroup.mem_sup.mp hy
      obtain ⟨a', rfl⟩ := (T.roll t).surjective a
      obtain ⟨b', rfl⟩ := (T.roll t).surjective b
      have hsum : a' + b' = y := (T.roll t).injective (by rwa [map_add])
      rw [← hsum]
      exact AddSubgroup.mem_sup.mpr
        ⟨a', ⟨Lat.roll_mem_down.mp ha.1, by
            have hroll := U.rolls (-t) ha.2
            have heq : T.roll (-t) (T.roll t a') = a' := by
              rw [T.roll_roll, add_neg_cancel, T.roll_zero]
            exact heq ▸ hroll⟩,
         b', Lat.roll_mem_down.mp hb, rfl⟩

theorem fsChargedAux_cut_ext_fg {C : Stage} {X : C.Obj} {U V : X.Cut}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem sub_ext_fg {H : Stage} {M : H.Motion} {T : Tower M} {U V : T.Sub}
    (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

private theorem sub_cut_eq_bot_of_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K : T.Lat} (h : L ≤ K) : U.cut L K = ⊥ :=
  le_bot_iff.mp fun _ hz => by
    obtain ⟨x, _, rfl⟩ := Sub.mem_cut.mp hz
    exact (Lat.cls_eq_zero ..).mpr (h x.2)

theorem fsChargedAux_idx_part_eq_idx_of_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) (hKL : K ≤ L) :
    (⊤ : T.Sub).idx L (TapeFull.subPart U L K) =
      (⊤ : T.Sub).idx L K - U.idx L K := by
  have hPL : TapeFull.subPart U L K ≤ L := fsChargedAux_subPart_le U hKL
  have hKP : K ≤ TapeFull.subPart U L K := fun _ hx => fsChargedAux_subPart_mem_of_right hx
  have hadd := (⊤ : T.Sub).idx_add L (TapeFull.subPart U L K) K
  have hsub : (⊤ : T.Sub).idx (TapeFull.subPart U L K) K = U.idx L K := by
    let P := TapeFull.subPart U L K
    let f := T.id.win (L := P) (K := K) (N := L) (D := K) (fun _ hx => hPL hx) (fun _ hx => hx)
    have hinj : Function.Injective f := by
      intro z₁ z₂ hz
      obtain ⟨x₁, rfl⟩ := P.cls_surj K z₁
      obtain ⟨x₂, rfl⟩ := P.cls_surj K z₂
      rw [show f ((P.cls K) x₁) = L.cls K ⟨_, hPL x₁.property⟩ from T.id.win_cls ..,
          show f ((P.cls K) x₂) = L.cls K ⟨_, hPL x₂.property⟩ from T.id.win_cls ..,
          Lat.cls_eq_cls] at hz
      exact (Lat.cls_eq_cls ..).mpr hz
    have hmap : f.map ⊤ = U.cut L K := fsChargedAux_cut_ext_fg fun z => by
      constructor
      · rintro ⟨w, _, rfl⟩
        obtain ⟨x, rfl⟩ := P.cls_surj K w
        obtain ⟨y, hy, c, hc, hsum⟩ := AddSubgroup.mem_sup.mp x.2
        change f ((P.cls K) x) ∈ U.cut L K
        rw [show f ((P.cls K) x) = L.cls K ⟨_, hPL x.property⟩ from T.id.win_cls ..]
        refine Sub.mem_cut.mpr ⟨⟨y, hy.1⟩, hy.2, (Lat.cls_eq_cls ..).mpr ?_⟩
        change y - x.1 ∈ K.sg
        have hsub : y - x.1 = -c := by rw [← hsum]; abel
        rw [hsub]
        exact K.sg.neg_mem hc
      · intro hz
        obtain ⟨y, hyU, rfl⟩ := Sub.mem_cut.mp hz
        exact ⟨P.cls K ⟨y.1, fsChargedAux_subPart_mem_of_mem y.2 hyU⟩, trivial, T.id.win_cls ..⟩
    have hP_cut : len ((⊤ : T.Sub).cut P K) = len (U.cut L K) := by
      have htop : (⊤ : T.Sub).cut P K = ⊤ :=
        top_unique fun z _ => let ⟨x, hx⟩ := P.cls_surj K z; Sub.mem_cut.mpr ⟨x, trivial, hx⟩
      rw [htop, ← hmap, Hom.len_map_of_injective hinj]
    unfold Sub.idx
    rw [sub_cut_eq_bot_of_le _ hKP, sub_cut_eq_bot_of_le _ hKL]
    simp only [Cut.len_bot, sub_zero]
    exact congrArg (· / M.unit) hP_cut
  linarith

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

theorem fsChargedAux_flow_shift_down {H : Stage} {M : H.Motion} {T : Tower M}
    (F : T.Flow) (x t : ℝ) (L : T.Lat) :
    F.shift x (L.down t) = (F.shift x L).down t :=
  lat_ext_fg fun z => by
    obtain ⟨y, rfl⟩ := (T.roll t).surjective z
    change F.act (-x) (T.roll t y) ∈ L.down t ↔ T.roll t y ∈ (F.shift x L).down t
    rw [(F.act (-x)).map_roll, Lat.roll_mem_down, Lat.roll_mem_down]
    rfl

theorem fsChargedAux_flow_shift_le {H : Stage} {M : H.Motion} {T : Tower M}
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

private theorem flow_idx_shift {H : Stage} {M : H.Motion} {T : Tower M}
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
    exact U.idx_nonneg ((fsChargedAux_flow_shift_le F).mpr (hK _ (sub_nonneg.mpr hab)))
  rw [hlat x L 0]
  exact linear_of_monotone_add f mono x

private theorem wc_fee_modify_right {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {K : B.Bases} {hk : ∀ᶠ v in cofinite, K v = B.base v}
    {f : Obj.Hom A.obj B.obj} {k : ℝ} (hf : A.Fee B f k)
    (q : ∀ v, (A.hot B f v).Sends (A.base v) (K v))
    (hs : ∀ v, ∃ g, A.Spec B f v g) :
    A.Fee (B.modify K hk) f k :=
  wc_fee_modify (hl := Eventually.of_forall fun _ => rfl) (hk := hk) hf
    fun v => let ⟨g, hg⟩ := hs v; ⟨g, hg, hg.sync.hot ▸ q v⟩

private theorem wc_fee_modify_left {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {L : A.Bases} {hl : ∀ᶠ v in cofinite, L v = A.base v}
    {f : Obj.Hom A.obj B.obj} {k : ℝ} (hf : A.Fee B f k)
    (q : ∀ v, ∃ g, A.Spec B f v g ∧ g.Sends (L v) (B.base v)) :
    (A.modify L hl).Fee B f k :=
  wc_fee_modify (hl := hl) (hk := Eventually.of_forall fun _ => rfl) hf q

private theorem wc_fee_inverse {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {g : Obj.Hom B.obj A.obj} {k : ℝ}
    (hf : A.Fee B f k) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    B.Fee A g (B.mass - A.mass + k) := by
  let sw : Obj.Hom (A.prod B).obj (B.prod A).obj :=
    ((B.obj.inl A.obj).comp (A.obj.snd B.obj)) + ((B.obj.inr A.obj).comp (A.obj.fst B.obj))
  have hsw : (A.prod B).Integral (B.prod A) sw := by
    have h1 := Bundle.Fee.comp (Bundle.integral_inl B A) (Bundle.integral_snd A B)
    have h2 := Bundle.Fee.comp (Bundle.integral_inr B A) (Bundle.integral_fst A B)
    have ha := Bundle.Fee.add h1 h2
    simp only [add_zero] at ha
    change (A.prod B).Fee (B.prod A) (((B.obj.inl A.obj).comp (A.obj.snd B.obj)) + ((B.obj.inr A.obj).comp (A.obj.fst B.obj))) 0
    exact ha
  have hsw_apply : ∀ (p : A.obj.α × B.obj.α), sw p = (p.2, p.1) := fun ⟨a, b⟩ => by
    change (b, (0 : A.obj.α)) + ((0 : B.obj.α), a) = (b, a)
    exact Prod.ext (add_zero b) (zero_add a)
  have hmap : sw.map f.graph = g.graph := fsChargedAux_cut_ext_fg fun z => by
    rcases z with ⟨y, x⟩
    constructor
    · rintro ⟨ab, hab, hEq⟩
      rcases ab with ⟨a, b⟩
      have hb : f a = b := Obj.Hom.mem_graph.mp hab
      have hba : (b, a) = (y, x) := (hsw_apply (a, b)).symm.trans hEq
      have hy : b = y := congrArg Prod.fst hba
      have hx : a = x := congrArg Prod.snd hba
      subst hy; subst hx
      exact Obj.Hom.mem_graph.mpr (show g b = a from by rw [← hb, hgf a])
    · intro hgx
      have ha : g y = x := Obj.Hom.mem_graph.mp hgx
      refine ⟨(x, y), Obj.Hom.mem_graph.mpr (show f x = y from by rw [← ha, hfg y]), ?_⟩
      exact hsw_apply (x, y)
  have hinj : sw.comap ⊥ = ⊥ := fsChargedAux_cut_ext_fg fun ab => by
    rcases ab with ⟨a, b⟩
    have h0 : sw (a, b) = (b, a) := hsw_apply (a, b)
    change sw (a, b) = 0 ↔ (a, b) = 0
    rw [h0]
    exact ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
           fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  have hgr := wc_fee_grade hsw f.graph ⊥
  rw [hmap,
    show (g.graph ⊔ ⊥ : (B.prod A).obj.Cut) = g.graph from sup_bot_eq g.graph,
    hinj,
    show (f.graph ⊓ ⊥ : (A.prod B).obj.Cut) = ⊥ from inf_bot_eq f.graph,
    WithBot.coe_zero, add_zero] at hgr
  have hdeg : (A.prod B).deg f.graph ≤ (B.prod A).deg g.graph := by
    rw [Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add] at hgr
    exact hgr
  change B.deg ⊤ ≤ (B.prod A).deg g.graph + ↑(B.mass - A.mass + k)
  change A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k at hf
  rw [wc_deg_top] at hf ⊢
  calc (↑B.mass : WithBot ℝ)
      = ↑A.mass + ↑(B.mass - A.mass) := by rw [← WithBot.coe_add]; congr 1; ring
    _ ≤ ((A.prod B).deg f.graph + ↑k) + ↑(B.mass - A.mass) := by
        exact add_le_add hf le_rfl
    _ ≤ ((B.prod A).deg g.graph + ↑k) + ↑(B.mass - A.mass) := by
        exact add_le_add (add_le_add hdeg le_rfl) le_rfl
    _ = (B.prod A).deg g.graph + ↑(B.mass - A.mass + k) := by
        rw [add_assoc, ← WithBot.coe_add]; congr 2; ring

private theorem wc_fee_nonneg_of_bij {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hf : A.Fee B f k) (hbij : Function.Bijective f) :
    A.mass - B.mass ≤ k := by
  have h := wc_fee_grade hf ⊤ ⊥
  have hker : ⊤ ⊓ f.comap ⊥ = ⊥ := fsChargedAux_cut_ext_fg fun x => by
    simp [Obj.Hom.mem_comap, Obj.Cut.mem_bot,
      show f x = 0 ↔ x = 0 from ⟨fun hz => hbij.1 (hz.trans (map_zero f).symm), fun hz => by rw [hz, map_zero]⟩]
  rw [hker, Bundle.deg_bot, Bundle.deg_bot, add_zero, zero_add,
    Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hbij.2, sup_bot_eq,
    wc_deg_top, wc_deg_top, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith

private theorem wc_neutral_map_fg {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {X : A.obj.Cut} (hx : A.Neutral X) :
    B.Neutral (f.map X) := by
  have h := (wc_neutral_grade ha hb hf hx (wc_neutral_bot B)).2
  simpa only [sup_bot_eq] using h

end LocalHelpers

/-! ## Additional TapeFull Helpers (`TapeFull/Profile` + `TapeFull/Bridge`) -/

section ExtraTape
variable {D : Script} {S : SquareFull D} (t : TapeFull S)

theorem tape_deg_cons_of_ge (hV : t.Valid) {m : Move D.K t.Cut} {X : t.Cut}
    (hX : t.Adm X) (hm : t.Adm m.X) (h : m.X ≤ X) (B : t.Hist) :
    t.deg (m :: B) X = t.deg B X - (VPlaceWeight m.v.2 * m.d) * (len X - len m.X) := by
  rw [tape_deg_cons]
  let L := t.lat B m.v
  let K := TapeFull.subPart (t.red m.v m.X) L (L.down m.d)
  have h1 : (t.red m.v m.X).sg ≤ (t.red m.v X).sg := hV.red_mono m.v hm hX h
  have hDK : L.down m.d ≤ K := fun _ hx => fsChargedAux_subPart_mem_of_right hx
  have hidx : (t.red m.v X).idx L K = (len X - len m.X) * m.d := by
    have a := (t.red m.v X).idx_add L K (L.down m.d)
    rw [(t.red m.v X).idx_down, hV.rank_red m.v hX] at a
    have b : (t.red m.v X).idx K (L.down m.d) = (t.red m.v m.X).idx K (L.down m.d) := by
      unfold Sub.idx
      have hc : (t.red m.v X).cut K (L.down m.d) = (t.red m.v m.X).cut K (L.down m.d) := by
        apply le_antisymm _ (Sub.cut_mono h1 K (L.down m.d))
        rintro _ ⟨⟨x, hxK⟩, _, rfl⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hxK
        have hyK : y ∈ K := fsChargedAux_subPart_mem_of_mem hy.1 hy.2
        have hcls : K.cls (L.down m.d) ⟨y + z, hxK⟩ = K.cls (L.down m.d) ⟨y, hyK⟩ :=
          (Lat.cls_eq_cls ..).mpr (by
            change (y + z) - y ∈ L.down m.d
            rw [add_sub_cancel_left]; exact hz)
        exact ⟨⟨y, hyK⟩, hy.2, hcls.symm⟩
      have hcd : (t.red m.v X).cut (L.down m.d) K = (t.red m.v m.X).cut (L.down m.d) K := by
        rw [sub_cut_eq_bot_of_le _ hDK, sub_cut_eq_bot_of_le _ hDK]
      rw [hc, hcd]
    have c := (t.red m.v m.X).idx_add L K (L.down m.d)
    rw [(t.red m.v m.X).idx_down, hV.rank_red m.v hm] at c
    have d0 : (t.red m.v m.X).idx L K = 0 := by
      unfold Sub.idx
      have hKL : K ≤ L := fsChargedAux_subPart_le _ (L.down_le m.nonneg)
      rw [sub_cut_eq_bot_of_le _ hKL]
      have hLK : (t.red m.v m.X).cut L K = ⊥ := by
        refine le_bot_iff.mp fun _ hz => ?_
        obtain ⟨⟨x, hxL⟩, hxU, rfl⟩ := Sub.mem_cut.mp hz
        exact (Lat.cls_eq_zero ..).mpr (fsChargedAux_subPart_mem_of_mem hxL hxU)
      rw [hLK]; simp [Cut.len_bot]
    linarith
  rw [hidx]; ring

theorem tape_deg_cons_top (hV : t.Valid) {m : Move D.K t.Cut}
    (hm : t.Adm m.X) (B : t.Hist) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - (VPlaceWeight m.v.2 * m.d) * (1 - len m.X) := by
  rw [tape_deg_cons_of_ge t hV (subset_closure (tape_small_top t hV)) hm le_top B,
    tape_len_top t hV]

theorem tape_opt_sec_eq (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : w ≤ s) :
    t.sec B X w = t.sol B w := by
  have hs : t.sec B X s = t.sol B s :=
    eq_of_len_eq (tape_sec_le_sol t B X s)
      ((tape_len_sec_opt t hV B h le_rfl).trans h.2)
  have hpr : (S.send 1 w s).comap (t.sec B X s) = t.sec B X w := by
    change (S.send 1 w s).comap (t.sol B s ⊓ t.sat X s) = t.sol B w ⊓ t.sat X w
    rw [Hom.comap_inf, hV.prefixClosed_sol B hw,
      hV.comap_sat_scalar (op_is_good_one D) (sc_scalar_one D)
        (op_scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := NSA.Hy D.K)) |>.imp fun e => by
          rw [op_scalar_one, e]) (sc_wc_one D hw)]
  rw [← hpr, hs, hV.prefixClosed_sol B hw]

theorem tape_opt_sol_le_sat (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : w ≤ s) :
    t.sol B w ≤ t.sat X w :=
  tape_opt_sec_eq t hV h hw ▸ tape_sec_le_sat t B X w

theorem tape_opt_mono (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X Y : t.Cut}
    (h : t.Opt B s X) (k : t.Opt B w Y) (hw : s < w) : X ≤ Y := by
  have hd := hV.delay_good B
  have hinf := hd.inf h.1 k.1
  have hsup := hd.sup h.1 k.1
  have hlen : len (X ⊓ Y) + len (X ⊔ Y) = len X + len Y := len_val X Y
  have hsupd := hd.super h.1 k.1
  have hbs := hd.bound hsup w
  have hbi := hd.bound hinf s
  have heq1 : (t.delay B).deg X + s * len X = (t.delay B).value s := h.2
  have heq2 : (t.delay B).deg Y + w * len Y = (t.delay B).value w := k.2
  have h1 : (w - s) * (len (X ⊓ Y) - len X) ≥ 0 := by
    have hsw : s * len (X ⊓ Y) + s * len (X ⊔ Y) = s * len X + s * len Y := by
      have := congrArg (s * ·) hlen; linarith
    have hww : w * len (X ⊓ Y) + w * len (X ⊔ Y) = w * len X + w * len Y := by
      have := congrArg (w * ·) hlen; linarith
    linarith
  have h2 : len X ≤ len (X ⊓ Y) :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (sub_pos.mpr hw))
  exact (eq_of_len_eq inf_le_left (le_antisymm (len_mono inf_le_left) h2)).symm.le.trans inf_le_right

theorem tape_opt_hn_le (hV : t.Valid) {B : t.Hist} {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : w < s) : t.hn B w ≤ X :=
  tape_opt_mono t hV (tape_opt_hn t hV B w) h hw

theorem tape_sol_growth (hV : t.Valid) (B : t.Hist) :
    Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)) := by
  simpa only [tape_sec_top, tape_len_top t hV, mul_one] using
    hV.sec_growth B (tape_small_top t hV)

theorem tape_span_tendsto (hV : t.Valid) (B : t.Hist) (s : ℝ) :
    Tendsto (t.span (t.sol B)) (𝓝[>] s) (𝓝 (t.hn B s)) := by
  have hle1 : ∀ r, s < r → t.hn B s ≤ t.span (t.sol B) r := fun r hr =>
    tape_opt_hn_le t hV (hV.opt_span B r) hr
  have hle2 : ∀ r, s < r → t.span (t.sol B) r ≤ t.hn B r := fun r _ =>
    tape_opt_span_le t hV B (tape_opt_hn t hV B r)
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tape_hn_right t hV B s) ε hε
  refine ⟨δ, hδ, fun r hr hd => ?_⟩
  have a := hle1 r hr
  have b := hle2 r hr
  have hdist : dist (t.span (t.sol B) r) (t.hn B s) ≤ dist (t.hn B r) (t.hn B s) := by
    rw [dist_eq_d1, dist_eq_d1, d1, d1, gap_of_le a, gap_of_le (a.trans b), add_zero, add_zero,
      gap_of_ge a, gap_of_ge (a.trans b)]
    linarith [len_mono b]
  exact hdist.trans_lt (h hr hd)

def tapeBridge (B : t.Hist) (m : Move D.K t.Cut) (f : D.R) : S.Sections :=
  fun w => t.sec B m.X w ⊔
    (S.send f (w - VPlaceWeight m.v.2 * m.d) w).map (t.sol B (w - VPlaceWeight m.v.2 * m.d))

theorem tape_wc_bridge {m : Move D.K t.Cut} {f : D.R}
    (hf : Clears D m.v m.d f) (w : ℝ) :
    w - VPlaceWeight m.v.2 * m.d + Op.cost D.n f ≤ w :=
  (add_le_add_right hf.cost _).trans_eq (sub_add_cancel ..)

theorem tape_bridge_le (hV : t.Valid) (B : t.Hist) {m : Move D.K t.Cut}
    (hm : t.Small m.X) {f : D.R} (hf : Clears D m.v m.d f) :
    tapeBridge t B m f ≤ t.sol (m :: B) :=
  fun _ => sup_le (hV.sol_cons hm B _)
    (hV.sol_shift m B hf.good hf.scalar hf.divAt ((add_le_add_right hf.cost _).trans (sub_add_cancel ..).le))

theorem tape_dist_bridge (hV : t.Valid) (B : t.Hist) {m : Move D.K t.Cut}
    (hm : t.Small m.X) {f : D.R} (hf : Clears D m.v m.d f) :
    Tendsto (fun w => dist (tapeBridge t B m f w) (t.sol (m :: B) w)) atTop (𝓝 0) := by
  let mc := VPlaceWeight m.v.2 * m.d
  have hlen : ∀ w, len (tapeBridge t B m f w) =
      len (t.sol B (w - mc)) + len (t.sec B m.X w) - len (t.sec B m.X (w - mc)) := fun w => by
    have e : t.sol B (w - mc) ⊓ (S.send f (w - mc) w).comap (t.sec B m.X w) =
        t.sec B m.X (w - mc) := by
      change t.sol B (w - mc) ⊓ (S.send f (w - mc) w).comap (t.sol B w ⊓ t.sat m.X w) = _
      rw [Hom.comap_inf, hV.comap_sat_scalar hf.good hf.scalar hf.ne (tape_wc_bridge t hf w),
        ← inf_assoc, inf_eq_left.mpr ((Hom.gc ..).mp (hV.module_sol B hf.good hf.scalar (tape_wc_bridge t hf w)))]
      rfl
    rw [tapeBridge, sup_comm, ← e, ← Hom.len_grade (S.send f (w - mc) w), add_sub_cancel_left]
  have h1 := tape_sol_growth t hV B
  have h2 := hV.sec_growth B hm
  have h3 : Tendsto (fun w => len (t.sol (m :: B) w) - w) atTop
      (𝓝 (t.deg B ⊤ - mc * (1 - len m.X))) := by
    rw [← tape_deg_cons_top t hV (subset_closure hm) B]
    exact tape_sol_growth t hV (m :: B)
  have ht : Tendsto (fun w => w - mc) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have ht' := (((h3.sub (h1.comp ht)).sub h2).add (h2.comp ht)).add_const (mc * (1 - len m.X))
  rw [show t.deg B ⊤ - mc * (1 - len m.X) - t.deg B ⊤ - t.deg B m.X + t.deg B m.X +
    mc * (1 - len m.X) = 0 by ring] at ht'
  refine ht'.congr fun w => ?_
  have hle := tape_bridge_le t hV B hm hf w
  rw [dist_eq_d1, d1, gap_of_le hle, gap_of_ge hle, hlen w]
  simp only [Function.comp_apply]; ring

theorem tape_prefix_tendsto_comap {T U : S.Sections} (h : S.PrefixClosed T)
    (k : Tendsto (fun w => dist (U w) (T w)) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun w => (S.send 1 v w).comap (U w)) atTop (𝓝 (T v)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k)
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [← h hw]
  exact Hom.dist_comap_le ..

theorem tape_clears_append (hV : t.Valid) (A : t.Hist) :
    ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧ f ≠ 0 ∧ Op.cost D.n f ≤ scHistCost t A ∧
      ∀ (B : t.Hist) {w w'}, w + scHistCost t A ≤ w' →
        (S.send f w w').map (t.sol B w) ≤ t.sol (A ++ B) w' := by
  induction A with
  | nil =>
    refine ⟨1, op_is_good_one D, sc_scalar_one D, ?_, by simp [scHistCost, op_cost_one_eq],
      fun B _ _ hw => hV.module_sol B (op_is_good_one D) (sc_scalar_one D)
        (by rw [op_cost_one_eq, add_zero]; simpa [scHistCost] using hw)⟩
    intro he
    exact (op_scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := NSA.Hy D.K)))
      (by rw [op_scalar_one, he])
  | cons m A ih =>
    obtain ⟨g, hg, hgs, hgne, hgc, h⟩ := ih
    obtain ⟨f, hf⟩ := exists_clears D m.v m.nonneg
    refine ⟨f * g, (op_good_mul hf.good hg).1, sc_scalar_mul D hf.scalar hgs, ?_,
      (op_cost_mul_le hf.good hg).trans (add_le_add hf.cost hgc), ?_⟩
    · intro he
      obtain ⟨x, rfl⟩ := hf.scalar
      have hx : x ≠ 0 := by rintro rfl; exact hf.ne op_scalar_zero
      exact hgne (by
        rw [← one_mul g, ← op_scalar_one (S := D.S) (G := Gate),
          ← inv_mul_cancel₀ hx, op_scalar_mul, mul_assoc, he, mul_zero])
    · intro B w w' hw
      have hv : w + scHistCost t A + VPlaceWeight m.v.2 * m.d ≤ w' := by
        change w + (VPlaceWeight m.v.2 * m.d + scHistCost t A) ≤ w' at hw
        linarith
      rw [cab_send_mul S.toCabinetFull hf.good hg ((add_le_add_right hf.cost _).trans hv)
        (add_le_add_right hgc _), Hom.comp_map]
      exact (Hom.map_mono _ (h B le_rfl)).trans
        (hV.sol_shift m _ hf.good hf.scalar hf.divAt ((add_le_add_right hf.cost _).trans hv))

theorem tape_clearing (hV : t.Valid) (B : t.Hist) :
    ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧ f ≠ 0 ∧ Op.cost D.n f ≤ scHistCost t B ∧
      ∀ {w w'}, w + scHistCost t B ≤ w' → (S.send f w w').range ≤ t.sol B w' := by
  obtain ⟨f, hf, hfs, hne, hc, h⟩ := tape_clears_append t hV B
  exact ⟨f, hf, hfs, hne, hc, fun hw => by
    rw [Obj.Hom.range]
    simpa [hV.sol_nil] using h [] hw⟩

end ExtraTape

/-! ## Tilting, Width Transport & Quote (`Fs/{Tilt,Width,Quote}`) -/

section TiltWidthQuote
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

open Classical in
def tiltBases (P : Board D W s) (F : Finset (FinPlace D.K)) (d : ℝ) : P.Bases :=
  fun u => if u ∈ F then boardShift P u d (P.base u) else P.base u

theorem tiltBases_fin (P : Board D W s) (F : Finset (FinPlace D.K)) (d : ℝ) :
    ∀ᶠ u in cofinite, tiltBases P F d u = P.base u := by
  have h : ∀ᶠ u in cofinite, u ∉ F := by simp
  exact h.mono fun u hu => by simp [tiltBases, hu]

abbrev boardTilt (P : Board D W s) (w : ℝ) (F : Finset (FinPlace D.K)) (d : ℝ) : W.Bundle :=
  (P.can w).modify (tiltBases P F d) (tiltBases_fin P F d)

theorem fsChargedAux_board_cal_idx_shift (P : Board D W s) {X : P.obj.Cut}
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

private theorem plate_mass_tilt (P : Plate D W s) (q : Nat.Primes) (x w : ℝ) :
    (boardTilt P.toBoard w (sc_fiber D q) x).mass =
      (P.can w).mass + -x * (s.rate * P.obj.vol) := by
  apply Bundle.price_eq
  have hdm := wc_deg_modify_sum (P.can w) (tiltBases P.toBoard (sc_fiber D q) x)
    (tiltBases_fin P.toBoard (sc_fiber D q) x) (sc_fiber D q)
    (fun u hu => ite_eq_right hu) ⊤
  have hsum : ∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u ⊤).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
      -x * (s.rate * P.obj.vol) := by
    have hterm : ∀ u ∈ sc_fiber D q,
        (P.red u ⊤).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u) =
        -x * (s.rate * P.obj.vol) := fun u hu => by
      rw [tiltBases, ite_eq_left hu, Sub.idx_comm,
        fsChargedAux_board_cal_idx_shift P.toBoard P.calibrated u x (P.base u), Obj.len_top]
      ring
    calc ∑ u ∈ sc_fiber D q, scriptWt D u * _
        = ∑ u ∈ sc_fiber D q, scriptWt D u * (-x * (s.rate * P.obj.vol)) :=
          Finset.sum_congr rfl fun u hu => by rw [hterm u hu]
      _ = (∑ u ∈ sc_fiber D q, scriptWt D u) * (-x * (s.rate * P.obj.vol)) :=
          (Finset.sum_mul ..).symm
      _ = -x * (s.rate * P.obj.vol) := by rw [sum_sc_fiber_wt, one_mul]
  exact hdm.trans (by
    change (P.can w).deg ⊤ + ↑(∑ u ∈ sc_fiber D q, scriptWt D u *
      (P.red u ⊤).idx (tiltBases P.toBoard (sc_fiber D q) x u) (P.base u)) = _
    rw [hsum, wc_deg_top, ← WithBot.coe_add])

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

theorem plate_mass_width (P : Plate D W s) (w w' : ℝ) :
    (P.can w').mass = (P.can w).mass + (w' - w) * (s.rate * P.obj.vol) := by
  have fwd : ∀ (a : ℝ) {x : ℝ}, 0 ≤ x →
      (P.can (a + x)).mass = (P.can a).mass + x * (s.rate * P.obj.vol) := fun a {x} hx => by
    apply le_antisymm
    · have e := wc_fee_nonneg_of_bij (P.fee_id (a + x) a)
        ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
      rw [add_sub_cancel_left, max_eq_left hx] at e
      linarith
    · let q : Nat.Primes := ⟨2, Nat.prime_two⟩
      have hInt : (P.can a).Integral (boardTilt P.toBoard (a + x) (sc_fiber D q) x)
          (P.vert (scriptPow D q x)) := by
        refine wc_fee_modify (hl := Eventually.of_forall fun _ => rfl)
          (hk := tiltBases_fin P.toBoard (sc_fiber D q) x)
          (P.fee_pow q a (a + x) x hx le_rfl) fun u => ?_
        have hs := P.sync (sc_rat_lift D (sc_rat_pow D q x)) a (a + x) u
        refine ⟨_, ⟨hs, hs.hot.symm ▸ (WC.Bundle.Fee.specialize (P.fee_pow q a (a + x) x hx le_rfl) u).sends⟩, ?_⟩
        by_cases hu : u ∈ sc_fiber D q
        · rw [tiltBases, ite_eq_left hu]
          have he : u.1 = q := (mem_sc_fiber D q u).mp hu
          rcases u with ⟨p, v⟩
          dsimp only at he; subst p
          exact (board_shift_le P.toBoard ⟨q, v⟩).mp le_rfl
        · rw [tiltBases, ite_eq_right hu]
          exact P.pow_other u (Ne.symm ((mem_sc_fiber D q u).not.mp hu)) x
      have e := wc_fee_nonneg_of_bij hInt
        ⟨Function.LeftInverse.injective (vert_pow_inv_left P.toBoard q x),
         Function.RightInverse.surjective (vert_pow_inv_right P.toBoard q x)⟩
      rw [plate_mass_tilt] at e; linarith
  rcases le_total w w' with h | h
  · simpa using fwd w (sub_nonneg.mpr h)
  · have e := fwd w' (sub_nonneg.mpr h); rw [add_sub_cancel] at e; rw [e]; ring

theorem plate_integral_twist (P : Plate D W s) (q : Nat.Primes) (x w : ℝ) :
    (P.can w).Integral (boardTilt P.toBoard (w + x) (sc_fiber D q) x)
      (P.vert (scriptPow D q x)) := by
  have fwd : ∀ (a : ℝ) {y : ℝ}, 0 ≤ y →
      (P.can a).Integral (boardTilt P.toBoard (a + y) (sc_fiber D q) y)
        (P.vert (scriptPow D q y)) := fun a {y} hy => by
    refine wc_fee_modify (hl := Eventually.of_forall fun _ => rfl)
      (hk := tiltBases_fin P.toBoard (sc_fiber D q) y)
      (P.fee_pow q a (a + y) y hy le_rfl) fun u => ?_
    have hs := P.sync (sc_rat_lift D (sc_rat_pow D q y)) a (a + y) u
    refine ⟨_, ⟨hs, hs.hot.symm ▸ (WC.Bundle.Fee.specialize (P.fee_pow q a (a + y) y hy le_rfl) u).sends⟩, ?_⟩
    by_cases hu : u ∈ sc_fiber D q
    · rw [tiltBases, ite_eq_left hu]
      have he : u.1 = q := (mem_sc_fiber D q u).mp hu
      rcases u with ⟨p, v⟩
      dsimp only at he; subst he
      exact (board_shift_le P.toBoard ⟨p, v⟩).mp le_rfl
    · rw [tiltBases, ite_eq_right hu]
      exact P.pow_other u (Ne.symm ((mem_sc_fiber D q u).not.mp hu)) y
  rcases le_total 0 x with hx | hx
  · exact fwd w hx
  · have i := P.fee_pow q (w + x) w (-x) (neg_nonneg.mpr hx) (by linarith)
    have j : (boardTilt P.toBoard (w + x) (sc_fiber D q) x).Integral (P.can w)
        (P.vert (scriptPow D q (-x))) := by
      refine wc_fee_modify_left i fun u => ?_
      have hs := P.sync (sc_rat_lift D (sc_rat_pow D q (-x))) (w + x) w u
      refine ⟨_, ⟨hs, hs.hot.symm ▸ (WC.Bundle.Fee.specialize i u).sends⟩, ?_⟩
      by_cases hu : u ∈ sc_fiber D q
      · rw [tiltBases, ite_eq_left hu]
        have he : u.1 = q := (mem_sc_fiber D q u).mp hu
        rcases u with ⟨p, v⟩
        dsimp only at he; subst p
        exact fun _ hz => hz
      · rw [tiltBases, ite_eq_right hu]
        exact hs.hot.symm ▸ (WC.Bundle.Fee.specialize i u).sends
    have hmass : (boardTilt P.toBoard (w + x) (sc_fiber D q) x).mass = (P.can w).mass := by
      rw [plate_mass_tilt, plate_mass_width P w (w + x)]; ring
    have hinv := wc_fee_inverse j (vert_pow_inv_right P.toBoard q x) (vert_pow_inv_left P.toBoard q x)
    rw [hmass, sub_self, zero_add] at hinv
    exact hinv

theorem plate_quote_pow (P : Plate D W s) {w c e : ℝ} {X : P.obj.Cut}
    (h : Quote (P.can w) X c e) (q : Nat.Primes) (x : ℝ) :
    Quote (P.can (w + x)) ((P.vert (scriptPow D q x)).map X) (c + s.lo q x) e := by
  have k := h.map (plate_integral_twist P q x w)
  have k' := k.restore (sc_fiber D q) (fun u hu => ite_eq_right hu) (fun _ => s.lo q x)
    (fun u hu => by
      rw [tiltBases, ite_eq_left hu, ← (mem_sc_fiber D q u).mp hu]
      exact board_shift_lo P.toBoard u x)
  rwa [← Finset.sum_mul, sum_sc_fiber_wt, one_mul] at k'

theorem quote_gain_primes {A B : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    (h : Quote A X c e) {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    (F : Finset Nat.Primes) (d : Nat.Primes → ℝ)
    (hg : ∀ u : FinPlace D.K, u.1 ∈ F →
      (A.hot B f u).Sends (A.base u) ((B.base u).down (d u.1))) :
    Quote B (f.map X) (c + ∑ q ∈ F, d q) e := by
  classical
  let G : Finset (FinPlace D.K) := F.biUnion (sc_fiber D)
  have hs : ∑ q ∈ F, d q = ∑ u ∈ G, scriptWt D u * d u.1 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have he : d q = ∑ u ∈ sc_fiber D q, scriptWt D u * d q := by
        rw [← Finset.sum_mul, sum_sc_fiber_wt, one_mul]
      exact he.trans (Finset.sum_congr rfl fun u hu => by rw [(mem_sc_fiber D q u).mp hu])
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun u hi hj => hij (by
        rw [← (mem_sc_fiber D i u).mp hi, ← (mem_sc_fiber D j u).mp hj])
  rw [hs]
  let L : B.Bases := fun u => if u ∈ G then (B.base u).down (d u.1) else B.base u
  have hL : ∀ᶠ u in cofinite, L u = B.base u :=
    (show ∀ᶠ u in cofinite, u ∉ G by simp).mono fun u hu => by
      change (if u ∈ G then (B.base u).down (d u.1) else B.base u) = B.base u
      exact ite_eq_right hu
  have hInt : A.Integral (B.modify L hL) f := wc_integral_modify_right hf fun u => by
    dsimp only [L]
    split_ifs with hu
    · exact hg u (by simpa [G] using hu)
    · exact (WC.Bundle.Fee.specialize hf u).sends
  exact (h.map hInt).restore G (fun u hu => by dsimp only [L]; exact ite_eq_right hu)
    (fun u => d u.1) (fun u hu => by dsimp only [L]; rw [ite_eq_left hu])

end TiltWidthQuote


end Conjectures.Bsd.ShowCurtain

end
end FsCharged
