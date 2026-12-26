import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A04SceneAndInterfaces
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Ramp
import Conjectures.Bsd.ShaAvJetsComplete.M13CompareLegs
import Conjectures.Bsd.ClosureShaAvSfRestV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.GaugeAccount

/-! Activation. Account and bandwidth.
Adapted from openai/math, ShaAV/SF/Activation, Apache-2.0.
Copyright (c) OpenAI. Upstream revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Also uses ShaFiniteness/Gauge/Tilt, Activation/Ledge, Tensor/Fee and Activation/Budget.
The bandwidth estimate uses the merged ShaAvSfActivationBandLedge proof. -/
noncomputable section

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvSfRestV1.ArchAct
namespace Conjectures.Bsd.ShaAvActivationPrimer

theorem account_congr {u : ParamV} {d : ActDataV u} (ac : AccountV d)
    {q : ℚ} {f f' : Fee d.script → ℝ}
    (h : ∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) :
    ac.bill q f = ac.bill q f' := ac.congr h

theorem bandLedge : (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.SfActivationBandLedge) := by
  have hcard : ∀ (j k : ℕ), Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k) ≤ k := by
    intro j k
    let f : Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k → Fin k :=
      fun i => ⟨j - i.1.val, i.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : j - a.1.val = j - b.1.val := congrArg Fin.val hab
      have ha : a.1.val < j := a.1.isLt
      have hb : b.1.val < j := b.1.isLt
      exact Subtype.ext (Fin.ext (by omega))
    calc
      Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k)
          ≤ Nat.card (Fin k) := Nat.card_le_card_of_injective f hf
      _ = k := Nat.card_fin k
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro r0 k N x y d hr0 hk _ hxy
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul : r0 * (x.val : ℝ) ≤ r0 * ((y.val : ℝ) + d * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hxy hr0.le
    have hdiv : r0 * (x.val : ℝ) / (k : ℝ) ≤ r0 * ((y.val : ℝ) + d * (k : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right hmul hk'.le
    have hrhs : r0 * ((y.val : ℝ) + d * (k : ℝ)) / (k : ℝ) =
        r0 * (y.val : ℝ) / (k : ℝ) + r0 * d := by
      field_simp [hk'.ne']
    linarith
  · intro k j L _ hj hkj
    have hj' : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hc : (Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (hcard j k)
    exact le_trans (div_le_div_of_nonneg_right hc hj'.le) hkj
  · intro L C0 tail dSq hL hC0 _ htail hdSq hC0L
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : tail * (2 * C0) ^ 2 ≤ (2 / L ^ 3) * (2 * C0) ^ 2 :=
      mul_le_mul_of_nonneg_right htail (sq_nonneg _)
    have h2 : (2 / L ^ 3) * (2 * C0) ^ 2 = (8 * C0 ^ 2) / L ^ 3 := by ring
    have h3 : (8 * C0 ^ 2) / L ^ 3 ≤ L / L ^ 3 :=
      div_le_div_of_nonneg_right hC0L (pow_nonneg hL.le 3)
    have h4 : L / L ^ 3 = (1 / L) ^ 2 := by
      field_simp [hL.ne']
    linarith

theorem tail_count (j k : ℕ) : Nat.card (tailIdx j k) ≤ k := bandLedge.1 j k


/-! Account. Audit the distinction between an existential ramp witness and
the particular probe billed by the chosen family of ramps. -/

open MeasureTheory

namespace AccountAudit

variable {u : ParamV} {d : ActDataV u}

/-- All ordinary charges vanish. Every nonempty probe pays the same amount. -/
def probeOnly {D : Script} (t : ℝ) (b : Fee D) : ℝ :=
  match b.probe with
  | none => 0
  | some _ => t

theorem probeOnly_nonneg {D : Script} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (probeOnly t : Fee D → ℝ) := by
  intro b
  change 0 ≤ probeOnly t b
  unfold probeOnly
  split
  · exact le_rfl
  · exact ht

theorem probeOnly_opening (D : Script) (t : ℝ) : Opening 0 D (probeOnly t) where
  ordinary {s} _ := by rw [zero_mul]; exact le_rfl
  ramp _ r _ := by
    refine ⟨Fee.ordinary r.slot, rfl, ?_⟩
    rw [zero_mul]
    exact le_rfl

theorem probeOnly_at {D : Script} {t : ℝ} (b : Fee D) (hb : b.probe ≠ none) :
    probeOnly t b = t := by
  unfold probeOnly
  cases he : b.probe with
  | none => exact False.elim (hb he)
  | some p => rfl

theorem no_specified_probe_bound {D : Script} (b : Fee D) (hb : b.probe ≠ none)
    (a : ℝ) : ¬ ∀ (C : ℝ) (f : Fee D → ℝ), Opening C D f → f b ≤ C * a := by
  intro H
  have h := H 0 _ (probeOnly_opening D 1)
  rw [probeOnly_at b hb, zero_mul] at h
  exact one_pos.not_ge h

abbrev ticketBand : Set ℝ := Set.Ioc (-(4 * 1e20)) (2 * 1e20)

theorem band_volume : volume.real ticketBand = 6 * 1e20 := by
  norm_num [ticketBand, Real.volume_real_Ioc]

def ticket {D : Script} (probe : ℝ → Fee D) (f : Fee D → ℝ) : ℝ :=
  ∫ x in ticketBand, f (probe x)

theorem ticket_probeOnly {D : Script} (probe : ℝ → Fee D)
    (hp : ∀ x, (probe x).probe ≠ none) (t : ℝ) :
    ticket probe (probeOnly t) = 6 * 1e20 * t := by
  have h : (fun x => probeOnly t (probe x)) = (fun _ : ℝ => t) :=
    funext fun x => probeOnly_at (probe x) (hp x)
  unfold ticket
  rw [h, setIntegral_const, band_volume, smul_eq_mul]

/-- Every account satisfying the merged opening field accepts nonnegative fees
with arbitrarily large ticket. The quantifier on fees here is essential. -/
theorem unbounded_ticket (ac : AccountV d) (q : ℚ) (hL : 0 ≤ u.L)
    (probe : ℝ → Fee d.script) (hp : ∀ x, (probe x).probe ≠ none) (R : ℝ) :
    ∃ f : Fee d.script → ℝ, 0 ≤ f ∧ Opening 0 d.script f ∧
      ac.bill q f ≤ 1 ∧ R < ticket probe f := by
  let t := (|R| + 1) / (6 * 1e20)
  have ht : 0 ≤ t := by unfold t; positivity
  have ho := probeOnly_opening d.script t
  refine ⟨probeOnly t, probeOnly_nonneg ht, ho, ac.opening (by simpa using hL) ho q, ?_⟩
  rw [ticket_probeOnly probe hp, show 6 * 1e20 * t = |R| + 1 by unfold t; ring]
  linarith [le_abs_self R]

/-- No account on this interface can implement the upstream normalized bill.
This does not preclude a bound restricted to fees of actual models. -/
theorem no_plan_account (ac : AccountV d) (q : ℚ) (hL : 0 < u.L)
    (probe : ℝ → Fee d.script) (hp : ∀ x, (probe x).probe ≠ none) :
    ¬ ∀ f, ac.bill q f =
        (f (Fee.ordinary (actSlot q)) + ticket probe f) / (scale q * u.L ^ 3) := by
  intro eqn
  obtain ⟨f, hf, _, h, ht⟩ := unbounded_ticket ac q hL.le probe hp (scale q * u.L ^ 3)
  rw [eqn, div_le_iff₀ (mul_pos (scale_pos q) (pow_pos hL 3)), one_mul] at h
  have h0 : 0 ≤ f (Fee.ordinary (actSlot q)) := hf _
  exact ht.not_ge ((le_add_of_nonneg_left h0).trans h)

end AccountAudit


open Conjectures.Bsd.ShaAccessExact hiding C0
open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.Pas

lemma largeL (u : ParamV) {a : ℝ} (ha : a ≤ 1e100) : a ≤ u.L := by
  refine le_trans ?_ (param_exp_le_L u.base)
  linarith [Real.add_one_le_exp (1e100 : ℝ)]

lemma one_le_X (u : ParamV) : 1 ≤ u.X := (param_one_lt_X u.base).le

lemma one_le_P (u : ParamV) : 1 ≤ u.P :=
  (one_le_pow₀ (one_le_X u)).trans (param_X_pow100_le_P u)

lemma L_le_X (u : ParamV) : u.L ≤ u.X := by
  have h : 200 ≤ Real.sqrt u.X := by
    rw [Real.le_sqrt (by norm_num) (param_X_pos_V u).le]
    exact param_const_le_X (by norm_num)
  have p := Real.sqrt_pos.mpr (param_X_pos_V u)
  have hh := Real.log_le_sub_one_of_pos p
  rw [Real.log_sqrt (param_X_pos_V u).le] at hh
  change Real.log u.X * 100 ≤ u.X
  nlinarith only [h, hh, Real.sq_sqrt (param_X_pos_V u).le]

/-! ## Bandwidth and integer bucket estimates -/

namespace Mesh
open Conjectures.Bsd.ShaWearFixed.Buckets
def C0 : ℝ := 1e20
def r0 : ℝ := 64 * C0

def tilt (N : ℕ) (i : Fin N) : ℝ :=
  -(r0 * i.val / N)

variable {N : ℕ}

lemma tilt_nonpos (i : Fin N) : tilt N i ≤ 0 := by
  rw [tilt, neg_nonpos]
  unfold r0 C0
  positivity

lemma tilt_large (i : Fin N) : -r0 < tilt N i := by
  have : (0:ℝ) < N := by exact_mod_cast Fin.pos i
  rw [tilt, neg_lt_neg_iff, div_lt_iff₀ this]
  gcongr
  · unfold r0 C0; norm_num
  · exact i.isLt

lemma tilt_strictAnti : StrictAnti (tilt N) := by
  intro i j h
  unfold tilt
  have := Fin.pos i
  gcongr
  · unfold r0 C0; norm_num
  · exact h

variable [NeZero N] {k : ℕ}

lemma bucketStd_mono : Monotone (bucketStd N k) := by
  intro i j h
  unfold bucketStd
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma bucketStd_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    (bucketStd N k j).val * k ≤ j.val * N ∧
      j.val * N < ((bucketStd N k j).val + 1) * k := by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  rw [← Nat.div_lt_iff_lt_mul (Fin.pos j)]
  exact Nat.lt_succ_self _

lemma bucketStd_tilt_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    -(r0 * j.val / k) ≤ tilt N (bucketStd N k j) ∧
      tilt N (bucketStd N k j) ≤ -(r0 * j.val / k) + r0 / N := by
  generalize hi : bucketStd N k j = i
  have h := bucketStd_bounds N j
  rw [hi] at h
  have h₁ : (i.val:ℝ) * k ≤ j.val * N := by exact_mod_cast h.1
  have h₂ : (j.val:ℝ) * N < (i.val + 1 : ℝ) * k := by exact_mod_cast h.2
  have hN := NeZero.pos N
  have hk := Fin.pos j
  have : 0 < r0 := by unfold r0 C0; norm_num
  unfold tilt
  constructor
  · field_simp
    linarith
  · field_simp
    linarith


lemma bucketStd_prod (n : ℕ) (j : Fin (N * n)) :
    bucketStd N _ j = (finProdFinEquiv.symm j).1 := by
  apply Fin.ext
  change j.val * N / (N * n) = j.val / n
  rw [Nat.mul_comm _ N, Nat.mul_div_mul_left _ _ (NeZero.pos N)]

lemma bucketStd_perm (hk : N ∣ k) (p : Equiv.Perm (Fin N)) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, bucketStd N k (e j) = p (bucketStd N k j) := by
  obtain ⟨n, rfl⟩ := hk
  refine ⟨(finProdFinEquiv.symm.trans (p.prodCongr (.refl (Fin n)))).trans finProdFinEquiv,
    fun j ↦ ?_⟩
  simp [bucketStd_prod]


section
variable {N : ℕ} [NeZero N]

lemma bucket_boundV {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < r0 := by norm_num [r0,C0]
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := bandLedge.2.1 r0 (N := N) x y d hr hk (NeZero.pos N) h
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]


lemma error_le (u : ParamV) (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ)) :
    r0 * (21 / u.L ^ 2) + r0 / N ≤ 1 / u.L := by
  have hL := param_L_pos_V u
  have hX := one_le_X u
  have hLP : u.L ≤ u.P := (L_le_X u).trans (by simpa using param_X_pow_le_P u (m := 1) (by decide))
  have hn : u.L ^ 2 ≤ (N : ℝ) := calc
    _ ≤ u.P ^ 2 := pow_le_pow_left₀ hL.le hLP _
    _ ≤ _ := (pow_le_pow_right₀ (one_le_P u) (by decide : 2 ≤ 100 * Param.A)).trans fine
  have hr : 0 ≤ r0 := by norm_num [r0, C0]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left hr (by positivity) hn)).trans ?_
  have h := largeL u (a := 22 * r0) (by norm_num [r0, C0])
  field_simp
  linarith

lemma band_tilt (u : ParamV) (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    {k : ℕ} (x y : Fin k) (h : (x.val : ℝ) ≤ y.val + 21 / u.L ^ 2 * k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + 1 / u.L :=
  (bucket_boundV x y _ h).trans (add_le_add le_rfl (error_le u fine))

end

/-! ## Floor bins and total-degree estimates -/
section
variable (N : ℕ)

def ledge : Option (Fin N) → ℝ
  | none => -C0
  | some i => max (-C0) (C0 + tilt N i)

lemma ledge_bounds (a) : -C0 ≤ ledge N a ∧ ledge N a ≤ C0 := by
  cases a with
  | none => exact ⟨le_rfl, by rw [ledge]; norm_num [C0]⟩
  | some i => exact ⟨le_max_left .., max_le (by norm_num [C0]) (by linarith [tilt_nonpos i])⟩

def skid := 2 * (r0 / N)

variable [NeZero N] {j k : ℕ}

omit [NeZero N] in
lemma skid_nonneg : 0 ≤ skid N := by
  unfold skid r0 C0; positivity

def ledgeBin (k : ℕ) (i : Fin j) : Option (Fin N) :=
  if h : j - i.val < k then some (bucketStd N k ⟨_, h⟩) else none

lemma grade_approxV (i : Fin j) (p : Fin k) :
    let a := C0 - r0 * (↑(j - i.val + p.val : ℕ) / k)
    let b := tilt N (bucketStd N k p)
    a ≤ ledge N (ledgeBin N k i) + b ∧
      ledge N (ledgeBin N k i) + b ≤ max (-C0 + b) (a + skid N) := by
  have hb := bucketStd_tilt_bounds N p
  rw [mul_div_assoc] at hb
  dsimp only
  rw [Nat.cast_add, ledgeBin, add_div]
  split
  · rename_i h
    rw [ledge, ← max_add_add_right]
    have hi := bucketStd_tilt_bounds N (⟨_, h⟩ : Fin k)
    dsimp at hi
    rw [mul_div_assoc] at hi
    refine ⟨le_max_of_le_right ?_, max_le_max_left _ ?_⟩
    · linarith
    · unfold skid; linarith
  · rename_i h
    have hi : r0 ≤ r0 * (↑(j - i.val : ℕ) / k) :=
      le_mul_of_one_le_right (by norm_num [r0, C0])
        ((one_le_div (by exact_mod_cast Fin.pos p : 0 < (k : ℝ))).mpr (by
          exact_mod_cast le_of_not_gt h))
    rw [ledge]
    exact ⟨by linarith only [hb.1, hi, show 2*C0 ≤ r0 from by norm_num [r0, C0]], le_max_left ..⟩

lemma total_boundV (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (ledgeBin N k i) + tilt N (bucketStd N k p) ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  refine (grade_approxV N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (ledge_bounds N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (skid_nonneg N))
  · refine le_trans ?_ (grade_approxV N i' p').1
    have : 0 ≤ r0 := by norm_num [r0, C0]
    gcongr C0 - r0 * (?_ / _)
    exact_mod_cast show j - i'.val + p'.val ≤ j - i.val + p.val by omega

lemma overflow_boundV (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + C0 ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approxV N i' p').1 _)
  have : 0 ≤ r0 := by norm_num [r0, C0]
  have : r0 * (↑(j - i'.val + p'.val : ℕ) / k) ≤ r0 * (p.val / k) := by gcongr; omega
  unfold skid; linarith [show 0 ≤ r0 / (N : ℝ) by positivity]


end

theorem count_tail (j k : ℕ) : Nat.card {i : Fin j // j - i.val < k} ≤ k :=
  tail_count j k

theorem tail_rank (u : ParamV) (j k : ℕ) (hj : 0 < j)
    (hk : (k : ℝ) / j ≤ 2 / u.L ^ 3) :
    (Nat.card {i : Fin j // j - i.val < k} : ℝ) / j ≤ 2 / u.L ^ 3 :=
  bandLedge.2.2.1 k j u.L (param_L_pos_V u) hj hk

theorem dist_shelf (u : ParamV) {r d : ℝ} (hd : 0 ≤ d)
    (hr : r ≤ 2 / u.L ^ 3) (h : d ^ 2 ≤ r * (2 * C0) ^ 2) : d ≤ 1 / u.L := by
  have z := bandLedge.2.2.2 u.L C0 r (d ^ 2) (param_L_pos_V u)
    (by norm_num [C0]) (sq_nonneg _) hr h (largeL u (by norm_num [C0]))
  rwa [Real.sqrt_sq hd] at z

end Mesh

/-! ## Trivial paths -/

namespace Filler
open Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3
variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
local instance (D : ActDataV u) : NumberField D.K := D.nf
local instance (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance (D : ActDataV u) : HIdx D.S := D.idx
local instance (D : ActDataV u) : Nonempty D.S := D.ne
local instance (D : ActDataV u) : Fits D.S D.n := D.fits
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
local instance (D : ActDataV u) (s : ℝ) : HIdx (PoolV u D.n s) := hidxPool u D.n s
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) :=
  hidxProd (hidxPool u D.n s) (hidxProbe u D.n s)

variable {W : WorkshopV D s} {J : ArchKitV D.arena} {l : LayoutV u M}
  {S : SwitchV D.arena M}

lemma diagV {x y : D.S} {g : Hy Gate} (h : Op.coeff (1 : D.script.R) x y g ≠ 0) : x = y := by
  rw [← OpAlg.gate_one, OpAlg.coeff_gate] at h
  split_ifs at h with he
  · exact he.1
  · exact (h rfl).elim

lemma total_one : TotalV W (1 : D.script.R) := by
  intro x y g h
  rw [diagV h]

lemma overflow_zero : OverflowV W 0 := by
  intro x y g h
  exact (h (OpAlg.coeff_zero ..)).elim

lemma step_refl (X : D.script.R) : StepV W J l S X X := by
  refine .inr ⟨1, JetsExt.onPort_one, OpAlg.pure_one, OpAlg.rat_one, TriV_one W,
    total_one, ?_⟩
  rw [one_mul, sub_self]
  exact overflow_zero

lemma close_refl {X : D.script.R} (h : Eligible D.n l.safe X) (t : TriV W X) :
    CloseV W J l S X X :=
  ⟨h, fun _ => X, rfl, rfl, fun _ => ⟨h, t⟩, fun _ _ => step_refl _⟩

end Filler


/-! ## Budget charges on the original ramp interface

The fixed gauge opening controls the *specified* probe. Keep the account fields
separate from the account using an existential ramp in I04. -/


namespace Budget
open Mesh

lemma core_actSlot (q : ℚ) : CoreStamp (actSlot q) := by
  refine ⟨rfl, ?_⟩
  change Real.log (scale q * Real.exp 0.1 / scale q) = 1 / 10
  rw [mul_div_cancel_left₀ _ (scale_pos q).ne', Real.log_exp]
  norm_num

lemma thinSlot_mem (q f : ℚ) (hf : 0 < f) : thinSlot q f hf ∈ targetMenu :=
  Menu.subset_generated _ (Set.mem_range.mpr ⟨(q, ⟨f, hf⟩), rfl⟩)

lemma thinSlot_thin (q : ℚ) {f : ℚ} (hf : 0 < f) (hl : f ≤ 1) :
    (thinSlot q f hf).Thin (actSlot q) :=
  ⟨rfl, mul_le_of_le_one_right (scale_pos q).le (by exact_mod_cast hl)⟩

lemma actSlot_mem (q : ℚ) : actSlot q ∈ targetMenu := by
  have he : thinSlot q 1 one_pos = actSlot q := by
    simp [thinSlot, actSlot]
  exact he ▸ thinSlot_mem q 1 one_pos

lemma valid_ordinary {D : Script} {s : Stamp} (h : s ∈ targetMenu) :
    (Fee.ordinary (D := D) s).Valid targetMenu :=
  ⟨h, fun e => by cases e⟩

section
variable {B : Type*}

namespace IsFee
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using const_mul hf hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using mul_const hf (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hh i (Finset.mem_insert_self ..))
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end IsFee

end

variable (u : ParamV)

def mark (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min N ⌈N * u.L * x⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩

def request (N : ℕ) (x : ℝ) (i : Fin N) : Fin (N+1) :=
  mark u N (x - tilt N i)


variable {u} {D : Script}

def thinner (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1)) : Option Stamp :=
  if h : 0 < i.val then
    some (thinSlot q (i.val / (N : ℚ)) (by have := NeZero.pos N; positivity))
  else none

lemma thinner_spec (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1))
    (s : Stamp) (hs : thinner q N i = some s) :
    s ∈ targetMenu ∧ s.Thin (actSlot q) := by
  unfold thinner at hs
  split at hs
  · cases hs
    refine ⟨thinSlot_mem .., thinSlot_thin _ _ ?_⟩
    have := NeZero.pos N
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  · cases hs

abbrev band : Set ℝ := Set.Ioc (-(4*C0)) (2*C0)


structure Plan (u : ParamV) (D : Script) (q : ℚ) where
  g : Gauge D
  B : D.Bop
  ok : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B
  lo : hnatToReal D.n * std (scale q * u.L ^ 2) ≤ hnatToReal g.J
  hi : hnatToReal g.J ≤ hnatToReal D.n * std (2 * (scale q * u.L ^ 2))
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ g.J
  fine : u.P ^ (100 * Param.A) ≤ (N : ℝ) * slack D

instance instPlanNeZero {q : ℚ} (p : Plan u D q) : NeZero p.N := p.pos

namespace Plan
variable {q : ℚ} (p : Plan u D q)

def ofRequests (r : Fin p.N → Fin (p.N+1)) : GaugeRamp D p.g where
  slot := actSlot q
  N := p.N
  thinner i := thinner q p.N (r i)
  thin _ _ he := (thinner_spec _ _ _ _ he).2

def ramp (x : ℝ) : GaugeRamp D p.g :=
  p.ofRequests (request u p.N x)

def fee (x : ℝ) : Fee D := Ramp.fee (p.ramp x) p.ok

lemma valid (x : ℝ) : (p.fee x).Valid targetMenu where
  mem := actSlot_mem _
  thinner hp := by
    cases hp
    exact fun _ _ he ↦ thinner_spec _ _ _ _ he

def ticket (f : Fee D → ℝ) : ℝ :=
  ∫ x in band, f (p.fee x)

def bill (f : Fee D → ℝ) : ℝ :=
  (f (.ordinary (actSlot q)) + p.ticket f) / (scale q * u.L ^ 3)

lemma bill_congr {f f' : Fee D → ℝ} (h : ∀ b, b.Valid targetMenu → f b = f' b) :
    p.bill f = p.bill f' := by
  unfold bill ticket
  rw [h _ (valid_ordinary (actSlot_mem _))]
  simp_rw [h _ (p.valid _)]

end Plan

lemma monotone_mark (u : ParamV) (N : ℕ) : Monotone (mark u N) := by
  intro x y h
  exact min_le_min le_rfl (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left h (by have := param_L_pos_V u; positivity)))

lemma measurable_request (u : ParamV) (N : ℕ) :
    Measurable (request u N) := by
  apply Measurable.of_eval
  intro i
  exact (monotone_mark u N).measurable.comp (measurable_id'.sub_const _)


lemma integrable_request (u : ParamV) (N : ℕ) (f : (Fin N → Fin (N+1)) → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (fun x ↦ f (request u N x)) μ := by
  have h : Integrable f (μ.map (request u N)) := .of_finite
  exact (integrable_map_measure h.1 (measurable_request ..).aemeasurable).mp h

namespace Plan
variable {q : ℚ} (p : Plan u D q)

lemma integrable (f : Fee D → ℝ) : IntegrableOn (fun x ↦ f (p.fee x)) band volume :=
  integrable_request _ _ (fun r ↦ f (Ramp.fee (p.ofRequests r) p.ok))

lemma ticket_isFee : IsFee p.ticket := by
  let μ := (volume.restrict band).map (request u p.N)
  have e : p.ticket = fun f ↦ ∑ r, μ.real {r} * f (Ramp.fee (p.ofRequests r) p.ok) := by
    ext f
    have h : Integrable (fun r ↦ f (Ramp.fee (p.ofRequests r) p.ok)) μ := .of_finite
    exact (integral_map (measurable_request ..).aemeasurable h.1).symm.trans (integral_fintype h)
  rw [e]
  exact IsFee.sum (fun _ _ ↦ IsFee.const_mul (IsFee.proj _) measureReal_nonneg)


lemma bill_isFee : IsFee p.bill :=
  IsFee.div_const (IsFee.add (IsFee.proj _) p.ticket_isFee)
    (mul_pos (scale_pos q) (pow_pos (param_L_pos_V u) _)).le

lemma pieces_le {f : Fee D → ℝ} (hf : 0 ≤ f) (h : p.bill f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 ∧ p.ticket f ≤ scale q * u.L ^ 4 := by
  have h₁ : 0 ≤ f (.ordinary (actSlot q)) := hf _
  have h₂ : 0 ≤ p.ticket f := IsFee.nonneg p.ticket_isFee hf
  have hp := mul_pos (scale_pos q) (pow_pos (param_L_pos_V u) 3)
  rw [bill, div_le_iff₀ hp] at h
  have h' : 21 * (scale q * u.L ^ 3) ≤ scale q * u.L ^ 4 := by
    linarith only [mul_le_mul_of_nonneg_left (largeL u (a := 21) (by norm_num)) hp.le]
  constructor <;> linarith only [h, h', h₁, h₂]

lemma probe_ne_none (x : ℝ) : (p.fee x).probe ≠ none := by
  change some (Ramp.probe (p.ramp x) p.ok) ≠ none
  exact Option.some_ne_none _

lemma mesh_large : u.P ^ (100 * Param.A) ≤ p.N :=
  p.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

lemma not_merged_bill {d : ActDataV u} (v : Plan u d.script q) (ac : AccountV d) :
    ac.bill q ≠ v.bill := by
  intro h
  exact AccountAudit.no_plan_account ac q (param_L_pos_V u) v.fee v.probe_ne_none
    (fun f => congrFun h f)

lemma opening_estimate (C r : ℝ) (hc : 1e30 * C ≤ u.L)
    (hr : 0 ≤ r) (hr' : r ≤ 2 * (scale q * u.L ^ 2)) :
    C * scale q + (6 * C0) * (C * r) ≤ scale q * u.L ^ 3 := by
  have hs := scale_pos q
  have hl := param_L_pos_V u
  have hc' : C ≤ u.L / 1e30 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc' hs.le
  have h2 := mul_le_mul hc' hr' hr (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num [C0] : 0 ≤ 6 * C0)
  refine (add_le_add h1 h3).trans ?_
  have he : scale q * u.L ≤ scale q * u.L ^ 3 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ (largeL u (by norm_num)) (by decide)) hs.le
  have hn : 0 ≤ scale q * u.L ^ 3 := by positivity
  unfold C0
  linarith only [he, hn]

lemma opening {C : ℝ} {f : Fee D → ℝ}
    (ha : ∀ x ∈ band, Ramp.Eligible (p.ramp x))
    (hhi : sts (hnatToReal p.g.J / hnatToReal D.n) ≤ 2 * (scale q * u.L ^ 2))
    (hc : 1e30 * C ≤ u.L) (ho : GaugeOpening C D f) : p.bill f ≤ 1 := by
  have hpos := mul_pos (scale_pos q) (pow_pos (param_L_pos_V u) 3)
  let r := sts (hnatToReal p.g.J / hnatToReal D.n)
  have hr : 0 ≤ r := (scale_pos q).le.trans
    (Ramp.fits_slot (p.ramp 0) (ha 0 (by norm_num [band, C0])))
  have hT : p.ticket f ≤ ∫ _ : ℝ in band, C * r := by
    refine setIntegral_mono_on (p.integrable _) (integrable_const _) measurableSet_Ioc ?_
    exact fun x hx => ho.ramp p.g p.ok _ (ha x hx)
  have hv : volume.real band = 6 * C0 := AccountAudit.band_volume
  rw [setIntegral_const, smul_eq_mul, hv] at hT
  rw [bill, div_le_one hpos]
  exact (add_le_add (ho.ordinary (core_actSlot q)) hT).trans
    (opening_estimate C r hc hr hhi)

end Plan
end Budget

/-- The data of the voucher are independent of any subsequent model. -/
structure VoucherV {u : ParamV} (d : ActDataV u) (q : ℚ) where
  w : WorkshopV d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * Param.A) ≤ (N : ℝ) * slack d.script

instance instVoucherNeZero {u : ParamV} {d : ActDataV u} {q : ℚ} (v : VoucherV d q) :
    NeZero v.N := v.pos

namespace VoucherV
variable {u : ParamV} {d : ActDataV u} {q : ℚ} (v : VoucherV d q)

lemma mesh_large : u.P ^ (100 * Param.A) ≤ (v.N : ℝ) :=
  v.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

def plan (B : d.script.Bop) (ok : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK v.w.gauge B)
    (lo : hnatToReal d.n * std (scale q * u.L ^ 2) ≤ hnatToReal v.w.gauge.J)
    (hi : hnatToReal v.w.gauge.J ≤ hnatToReal d.n * std (2 * (scale q * u.L ^ 2))) :
    Budget.Plan u d.script q where
  g := v.w.gauge
  B := B
  ok := ok
  lo := lo
  hi := hi
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := v.fine

end VoucherV

def accountV {u : ParamV} {d : ActDataV u} (p : ∀ q, Budget.Plan u d.script q)
    (ha : ∀ q, ∀ x ∈ Budget.band, Ramp.Eligible ((p q).ramp x))
    (hi : ∀ q, sts (hnatToReal (p q).g.J / hnatToReal d.n) ≤ 2 * (scale q * u.L ^ 2)) :
    GaugeAccountV d where
  bill q := (p q).bill
  isFee q := (p q).bill_isFee
  congr {q} := (p q).bill_congr
  opening hc ho q := (p q).opening (ha q) (hi q) hc ho



/-! ## Interest and the numerical transfer bound

The switch is evaluated at embeddings. Average at each prime before taking
the finite sum. -/

namespace Interest

open Mesh Classical
open scoped BigOperators

/- Local norm identities from ShaWearFixed.Gain with the same Cp convention. -/
local instance primeFactW (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Integer form of upstream `norm_rat_aux`, stated over a generic prime instance. -/
theorem norm_int_aux_w (q : ℕ) [Fact q.Prime] (x : ℤ) :
    ‖(x : PadicComplex q)‖ = ‖(x : Padic q)‖ := by
  have h := norm_algebraMap (PadicComplex q) (x : Padic q)
  rw [map_intCast, norm_one, mul_one] at h
  exact h

theorem cp_norm_int_w (p : Nat.Primes) (x : ℤ) :
    ‖(x : ShaAvCoarseV1.Cp p)‖ = ‖(x : Padic p.val)‖ :=
  norm_int_aux_w p.val x

theorem cp_norm_int_unit_w {p : Nat.Primes} {x : ℤ} :
    ‖(x : ShaAvCoarseV1.Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int_w, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

/-- Verbatim `Unram.diffLog_eq`. -/
theorem diffLog_eq_zero {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (h : ShaAvCoarseV1.Unram K p) : ShaAvCoarseV1.diffLog K p = 0 := by
  have hn : ‖((NumberField.discr K : ℤ) : ShaAvCoarseV1.Cp p)‖ = 1 := cp_norm_int_unit_w.mpr h
  unfold ShaAvCoarseV1.diffLog
  simp [hn]

lemma diffLog_nonneg (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  rw [diffLog, zero_sub, ← neg_div, cp_norm_int_w]
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
    (Padic.norm_int_le_one (p := p.val) (NumberField.discr K)))) (Nat.cast_nonneg _)

variable {u : ParamV} {D : ActDataV u}
local instance nf (D : ActDataV u) : NumberField D.K := D.nf
local instance gal (D : ActDataV u) : IsGalois ℚ D.K := D.gal

abbrev Place (D : ActDataV u) := Σ p : Nat.Primes, FinEmb D.K p

variable {M : Type} (q : ℚ) (S : SwitchV D.arena M)

def fringeV (u : ParamV) (q : ℚ) := scale q / u.P ^ (2 * Param.A)

def interestV (v : Place D) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringeV u q else 0)

lemma interest_excV {v : Place D} (h : v.1 ∈ D.arena.exc) :
    interestV q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interestV, if_pos h]

lemma interest_unramV {v : Place D} (h : Unram D.K v.1) :
    interestV q S v = 0 := by
  rw [interestV, diffLog_eq_zero h, mul_zero, zero_mul]

lemma interest_hotV {v : Place D} (h : D.arena.Hot v.1) :
    interestV q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringeV u q else 0) := by
  simp [interestV, h.1, h]

def interestAV (D : ActDataV u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestBV (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interestV (r) :
    (𝔼 v : FinEmb D.K r, interestV q S ⟨r,v⟩) =
      6 * interestAV D r * (5*C0 * scale q) + 6 * interestBV S r * fringeV u q := by
  by_cases h : D.arena.Hot r
  · simp only [interestV, interestAV, interestBV, if_neg h.1, h, true_and, if_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interestV, interestAV, interestBV, h]


private lemma cost_bound_aux (u : ParamV) (n : ℕ) :
    6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ n * (scale q / u.P ^ (2 * n)) ≤
      scale q * u.L ^ 3 := by
  have hs := scale_pos q
  have hl := largeL u (a := 1) (by norm_num)
  have hp : 1 ≤ u.P ^ n := one_le_pow₀ (one_le_P u)
  have hm : 0 < u.P ^ n := zero_lt_one.trans_le hp
  have h : 6 * u.P ^ n * (scale q / u.P ^ (2 * n)) ≤ 6 * scale q := by
    rw [mul_comm 2 n, pow_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ 6 * scale q)
    linarith only [h2]
  have hx := largeL u (a := 30*C0 + 6) (by norm_num [C0])
  have hmain := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ scale q * u.L ^ 2)
  have herr := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2)) hs.le
  linarith only [h, hmain, herr]

private lemma nnRatio {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y) (n : ℕ) :
    0 ≤ x / y ^ n := div_nonneg hx.le (zero_le_one.trans (one_le_pow₀ hy))

lemma fringe_nonneg (u : ParamV) : 0 ≤ fringeV u q :=
  nnRatio (scale_pos q) (one_le_P u) (2 * Param.A)

lemma interest_sumV (I : Finset Nat.Primes) :
    ∑ r ∈ I, (𝔼 v : FinEmb D.K r, interestV q S ⟨r, v⟩) ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestAV D r ≤ u.L ^ 2 := by
    unfold interestAV
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestBV S r ≤ u.P ^ Param.A := by
    unfold interestBV
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_
      (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.expect_eq_sum_div_card, Nat.card_eq_fintype_card, Finset.card_univ, ← mul_div_assoc]
    refine congrArg (fun z : ℝ => diffLog D.K r * z / (Fintype.card (FinEmb D.K r) : ℝ)) ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : S.Involved v
    · exact (if_pos h).trans (if_pos (show ∃ i σ τ, _ from h)).symm
    · exact (if_neg h).trans (if_neg (show ¬∃ i σ τ, _ from h)).symm
  simp_rw [expect_interestV, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hc : 0 ≤ 5*C0 * scale q := by
    have := scale_pos q
    unfold C0
    positivity
  have hf : 0 ≤ fringeV u q :=
    fringe_nonneg q u
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hf)).trans
      (cost_bound_aux q u Param.A)

/-- Closing estimate for the transfer of the canonical tally. -/
theorem launch_bound (I : Finset Nat.Primes) {input output : ℝ}
    (h : output ≤ input + scale q * u.X ^ 39 +
      ∑ r ∈ I, (𝔼 v : FinEmb D.K r, interestV q S ⟨r, v⟩)) :
    output ≤ input + scale q * u.X ^ 40 := by
  have he := interest_sumV q S I
  have hs := scale_pos q
  have hg := param_const_le_X (u := u) (c := 2) (by norm_num)
  have hx : u.L ^ 3 ≤ u.X ^ 39 :=
    (pow_le_pow_left₀ (param_L_pos_V u).le (L_le_X u) 3).trans
      (pow_le_pow_right₀ (one_le_X u) (by decide : 3 ≤ 39))
  have hh := mul_le_mul_of_nonneg_left hg
    (mul_pos hs (pow_pos (param_X_pos_V u) 39)).le
  linarith only [h, he, hh, mul_le_mul_of_nonneg_left hx hs.le]

end Interest


/-! ## Scene, screen, and pulse

Use the same fixed site, signal and charged bars as the access proof.
The seed uses the original support condition on gates, stated using Based.
Fixing the value of the reading is a different condition. -/

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u}
local instance fieldHere (a : ActDataV u) : NumberField a.K := a.nf
local instance galHere (a : ActDataV u) : IsGalois ℚ a.K := a.gal

variable (c : SceneVExact d)

abbrev critical := c.P.can (actSlot c.q).width

lemma screen_grade (w : FinEmb d.K d.arena.p) :
    Grade u.P (c.dose.bar c.slot w (bigP u)) := by
  rw [pP_eq_bigP]
  exact c.grade_screen w

lemma target_eq (v : VPlace d.K d.arena.p) :
    c.target v = dil (scale c.q * u.P * u.L) (c.marker v) := by
  rw [pP_eq_bigP]
  rfl

structure PulseV (Y : c.Flag) : Prop where
  size_sq : size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) (hg : ∀ σ, Based (g σ) c.l.mark.bits) :
    routeFixed c.P.toBAction g Y = Y
  ortho {x : FoldedSqFull.State c.S.toFoldedSqFull} (hx : c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x) = 0
  absorb (v : VPlace d.K d.arena.p) (a : d.script.Br → c.α → pΓ u) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (routeFixed c.P.toBAction (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2 : ℝ)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer

class PulseTheoryV [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  quiet {u : ParamV} {d : ActDataV u} {c : ShaAccessExact.SceneVExact d}
    (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.PulseV Y) : c.Quiet Y

end Conjectures.Bsd.ShaAvActivationPrimer
