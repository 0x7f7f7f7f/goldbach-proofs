import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureShaAvTapeV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC01OpBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1

section OpBase

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1 (Arch)

section ScriptAndWC

variable {D : Script}

theorem script_pow_ne_zero (D : Script) (q : Nat.Primes) (d : ℝ) :
    scriptPow D q d ≠ 0 := by
  apply op_scalar_ne_zero
  unfold Op.qScalar
  obtain ⟨j, zv, hz⟩ := opBaseAux_hy_single (Op.qExponent D.n q d)
  intro h
  have : ∀ᶠ k in base j, (q.val : D.K) ^ (zv k) = 0 := by
    have := congrArg (germEquiv D.K) h
    rw [hz] at this
    rw [show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm,
      show (0 : Hy D.K) = germ j (fun _ => (0 : D.K)) from (germ_const j 0).symm] at this
    have : germ j (fun k => (q.val : D.K) ^ (zv k)) = germ j (fun _ => (0 : D.K)) := by
      rw [← hyMap₂_germ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) j (fun _ => q.val) zv]
      exact (germEquiv D.K).injective this
    rw [germ_eq] at this
    exact this
  obtain ⟨k, hk⟩ := this.exists
  exact zpow_ne_zero _ (by exact_mod_cast q.property.ne_zero) hk

theorem script_pow_zero (D : Script) (q : Nat.Primes) : scriptPow D q 0 = 1 := by
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_zero]
  have h1 : hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (std q.val) (0 : Hy ℤ) = (1 : Hy D.K) := by
    rw [show std q.val = germ ShelfModel.Stage.first (fun _ => q.val) from (germ_const _ _).symm,
      show (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) from (germ_const ShelfModel.Stage.first (0 : ℤ)).symm,
      show (1 : Hy D.K) = germ ShelfModel.Stage.first (fun _ => (1 : D.K)) from (germ_const _ _).symm,
      hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => zpow_zero _
  rw [h1, op_scalar_one]

theorem script_pow_add (D : Script) (q : Nat.Primes) (d e : ℝ) :
    scriptPow D q (d + e) = scriptPow D q d * scriptPow D q e := by
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_add, ← op_scalar_mul]
  congr 1
  obtain ⟨j, a, b, ha, hb⟩ := opBaseAux_hy_pair (Op.qExponent D.n q d) (Op.qExponent D.n q e)
  rw [ha, hb, show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm]
  change hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val))
      (hyMap₂ (· + ·) (germ j a) (germ j b)) =
    hyMap₂ (· * ·)
      (hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val)) (germ j a))
      (hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val)) (germ j b))
  simp only [hyMap₂_germ, germ_eq]
  exact Eventually.of_forall fun _ => zpow_add₀ (by exact_mod_cast q.property.ne_zero) _ _

theorem script_scalar_pow (D : Script) (q : Nat.Primes) (d : ℝ) :
    OpScalar (scriptPow D q d) := ⟨_, rfl⟩

theorem script_scalar_one (D : Script) : OpScalar (1 : D.R) := ⟨1, op_scalar_one.symm⟩

theorem script_scalar_mul {f g : D.R} (hf : OpScalar f) (hg : OpScalar g) :
    OpScalar (f * g) := by
  obtain ⟨x, rfl⟩ := hf; obtain ⟨y, rfl⟩ := hg
  exact ⟨x * y, (op_scalar_mul x y).symm⟩

theorem script_scalar_commute {f : D.R} (hf : OpScalar f) (g : D.R) : Commute f g := by
  obtain ⟨x, rfl⟩ := hf; exact op_scalar_commute x g

theorem script_inverse_scalar (D : Script) {f : D.R}
    (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    ∃ g : D.R, Op.Rat D.n g ∧ OpScalar g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨y, rfl⟩ := hsc
  have hy : y ≠ 0 := by rintro rfl; exact hne op_scalar_zero
  obtain ⟨x, hx, hgx, hgxy⟩ := hf
  refine ⟨Op.scalar y⁻¹, ?_, ⟨y⁻¹, rfl⟩, ?_, ?_⟩
  · refine ⟨x * y, mul_ne_zero hx hy, by rwa [op_scalar_mul], ?_⟩
    have : x * y * y⁻¹ = x := by rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]
    rw [← op_scalar_mul, this]; exact hgx
  · rw [← op_scalar_mul, inv_mul_cancel₀ hy, op_scalar_one]
  · rw [← op_scalar_mul, mul_inv_cancel₀ hy, op_scalar_one]

theorem script_rat_pow (D : Script) (q : Nat.Primes) (d : ℝ) :
    Op.Rat D.n (scriptPow D q d) := by
  rcases le_total 0 d with hd | hd
  · exact op_good_rat (op_good_qpow q hd).1
  · have hgood := (op_good_qpow (S := D.S) (K := D.K) (G := Gate) (n := D.n) q (neg_nonneg.mpr hd)).1
    exact ⟨Op.qScalar D.n q (-d), by
      intro hz; exact script_pow_ne_zero D q (-d) (by unfold scriptPow Op.qpow; rw [hz, op_scalar_zero]),
      hgood, by
        have e : scriptPow D q (-d) * scriptPow D q d = 1 := by
          rw [← script_pow_add, neg_add_cancel, script_pow_zero]
        change (scriptPow D q (-d) * scriptPow D q d).Good D.n
        rw [e]; exact (op_good_one (Fits.large D.S (n := D.n))).1⟩

theorem script_wc_one {w w' : ℝ} (h : w ≤ w') : w + Op.cost D.n (1 : D.R) ≤ w' := by
  rw [(op_good_one (Fits.large D.S (n := D.n))).2, add_zero]; exact h

theorem script_wc_pow (q : Nat.Primes) {d w w' : ℝ} (hd : 0 ≤ d) (h : w + d ≤ w') :
    w + Op.cost D.n (scriptPow D q d) ≤ w' := by
  rwa [scriptPow, op_cost_qpow (n := D.n) q hd]

theorem script_wc_mul {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f * g) ≤ w := by linarith [op_cost_mul_le hf hg]

theorem script_wc_add {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v : ℝ}
    (h : u + Op.cost D.n f ≤ v) (k : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f + g) ≤ v := by
  have hm : max (Op.cost D.n f) (Op.cost D.n g) ≤ v - u := max_le (by linarith) (by linarith)
  linarith [op_cost_add_le hf hg]

theorem scriptBopRat_lift {f : D.R} (hf : Op.Rat D.n f) : scriptBopRat D (scriptLift D f) :=
  fun _ => hf

theorem baction_vert_one {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) :
    P.vert 1 = ShaAvImpossibleV1.Stage.Obj.id V := P.act_one

theorem baction_vert_add {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) {f g : D.R}
    (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f + g) = P.vert f + P.vert g :=
  P.act_add (scriptBopRat_lift hf) (scriptBopRat_lift hg)

theorem baction_vert_mul {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) {f g : D.R}
    (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f * g) = (P.vert f).comp (P.vert g) :=
  P.act_mul (scriptBopRat_lift hf) (scriptBopRat_lift hg)

theorem baction_vert_pow_bijective {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (d : ℝ) : Function.Bijective (P.vert (scriptPow D q d)) := by
  have h1 : (P.vert (scriptPow D q (-d))).comp (P.vert (scriptPow D q d)) = V.id := by
    rw [← baction_vert_mul P (script_rat_pow D q (-d)) (script_rat_pow D q d),
      ← script_pow_add, neg_add_cancel, script_pow_zero, baction_vert_one]
  have h2 : (P.vert (scriptPow D q d)).comp (P.vert (scriptPow D q (-d))) = V.id := by
    rw [← baction_vert_mul P (script_rat_pow D q d) (script_rat_pow D q (-d)),
      ← script_pow_add, add_neg_cancel, script_pow_zero, baction_vert_one]
  exact ⟨fun a b h => by
      have := congrArg (P.vert (scriptPow D q (-d))) h
      change ((P.vert _).comp (P.vert _)) a = ((P.vert _).comp (P.vert _)) b at this
      rw [h1] at this; exact this,
    fun y => ⟨P.vert (scriptPow D q (-d)) y, by
      change ((P.vert _).comp (P.vert _)) y = y; rw [h2]; rfl⟩⟩

/-! ## WC Neutral / Semistable Helpers (from Bundle.WC.{Rebate, Neutral, NeutralLattice}) -/

section WCHelpers
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem wc_deg_le_split (A B : W.Bundle) (Z : (ShaAvImpossibleV1.Stage.Obj.prod A.obj B.obj).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z) +
      B.deg ((ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).map Z) := by
  have e : Z ⊓ (ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).comap ⊥ =
      ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥ := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; rintro ⟨x, y⟩
    constructor
    · rintro ⟨h, hy⟩
      have hy0 : y = 0 := hy
      subst hy0; exact ⟨h, rfl⟩
    · rintro ⟨h, hy⟩
      have hy0 : y = 0 := hy
      subst hy0; exact ⟨h, rfl⟩
  have hreb := WC.Bundle.Fee.rebate (WC.Bundle.integral_snd A B) Z ⊥ ∅ (fun _ => 0)
    (fun _ hv => (Finset.notMem_empty _ hv).elim)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero, WC.Bundle.deg_bot,
    sup_bot_eq] at hreb
  have hreb' : (A.prod B).deg Z ≤ (A.prod B).deg (((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥) + B.deg ((ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).map Z) := e ▸ hreb
  have hdp : (A.prod B).deg (((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥) =
      A.deg ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z) + B.deg ⊥ :=
    WC.Bundle.deg_prod A B _ _
  rw [hdp, WC.Bundle.deg_bot, add_zero] at hreb'
  exact hreb'

theorem wc_semistable_prod {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable) :
    (A.prod B).Semistable where
  top := by
    rw [WC.Bundle.Neutral, show (⊤ : (A.prod B).obj.Cut) = ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤ from (ShaAvImpossibleV1.Stage.Obj.Cut.prod_top_top (X := A.obj) (Y := B.obj)).symm]
    exact (WC.Bundle.deg_prod A B ⊤ ⊤).trans (by rw [ha.top, hb.top, add_zero])
  le Z := (wc_deg_le_split A B Z).trans
    ((add_le_add (ha.le _) (hb.le _)).trans (add_zero _).le)

theorem wc_neutral_grade {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := WC.Bundle.Fee.rebate hf X Y ∅ (fun _ => 0) (fun _ hv => (Finset.notMem_empty _ hv).elim)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero] at t
  rw [hx, hy, add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩

theorem wc_neutral_map {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  have := (wc_neutral_grade ha hb hf hx (WC.Bundle.deg_bot B)).2
  rwa [sup_bot_eq] at this

theorem wc_neutral_comap {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {Y : B.obj.Cut} (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  have := (wc_neutral_grade ha hb hf ha.top hy).1
  rwa [top_inf_eq] at this

theorem wc_neutral_inf {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊓ Y) :=
  (wc_neutral_grade ha ha (WC.Bundle.integral_id A) hx hy).1

theorem wc_neutral_sup {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊔ Y) := by
  have := (wc_neutral_grade ha ha (WC.Bundle.integral_id A) hx hy).2
  have hid : A.obj.id.map X = X := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; intro x
    rw [ShaAvImpossibleV1.Stage.Obj.Hom.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  rwa [hid] at this

theorem wc_isClosed_neutral {A : W.Bundle} (ha : A.Semistable) :
    IsClosed {X : A.obj.Cut | A.Neutral X} := by
  have e : {X | A.Neutral X} = {X | (0 : WithBot ℝ) ≤ A.deg X} :=
    Set.ext fun X => ⟨fun hx => le_of_eq hx.symm, le_antisymm (ha.le X)⟩
  rw [e]
  exact WC.Bundle.usc A 0

theorem wc_mass_prod (A B : W.Bundle) : (A.prod B).mass = A.mass + B.mass := by
  have gA := WC.Bundle.good_top A
  have gB := WC.Bundle.good_top B
  have hdeg : (A.prod B).deg ⊤ = ↑(A.mass + B.mass) := by
    have hpt : (⊤ : (A.prod B).obj.Cut) = ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤ :=
      (ShaAvImpossibleV1.Stage.Obj.Cut.prod_top_top (X := A.obj) (Y := B.obj)).symm
    rw [hpt]
    have hdp : (A.prod B).deg (ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤) = A.deg ⊤ + B.deg ⊤ :=
      WC.Bundle.deg_prod A B ⊤ ⊤
    exact hdp.trans (by rw [gA.price, gB.price, ← WithBot.coe_add]; rfl)
  exact WC.Bundle.price_eq (A.prod B) hdeg

theorem wc_fee_integral_inverse {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} {g : ShaAvImpossibleV1.Stage.Obj.Hom B.obj A.obj}
    (hf : A.Integral B f) (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) :
    B.Integral A g := by
  let sw : ShaAvImpossibleV1.Stage.Obj.Hom (ShaAvImpossibleV1.Stage.Obj.prod A.obj B.obj) (ShaAvImpossibleV1.Stage.Obj.prod B.obj A.obj) :=
    (ShaAvImpossibleV1.Stage.Obj.inl B.obj A.obj).comp (ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj) +
    (ShaAvImpossibleV1.Stage.Obj.inr B.obj A.obj).comp (ShaAvImpossibleV1.Stage.Obj.fst A.obj B.obj)
  have hsw : (A.prod B).Integral (B.prod A) sw := by
    have h1 := WC.Bundle.Fee.comp (WC.Bundle.integral_inl B A) (WC.Bundle.integral_snd A B)
    have h2 := WC.Bundle.Fee.comp (WC.Bundle.integral_inr B A) (WC.Bundle.integral_fst A B)
    have h12 := WC.Bundle.Fee.add h1 h2
    change (A.prod B).deg ⊤ ≤ ((A.prod B).prod (B.prod A)).deg sw.graph + ↑(0 : ℝ)
    change (A.prod B).deg ⊤ ≤ ((A.prod B).prod (B.prod A)).deg sw.graph + ↑(0 + 0 + (0 + 0) : ℝ) at h12
    simpa only [add_zero] using h12
  have hfg : (A.prod B).Neutral f.graph := by
    refine le_antisymm ((wc_semistable_prod ha hb).le _) ?_
    rw [← ha.top]
    simpa only [WC.Bundle.Fee, WithBot.coe_zero, add_zero] using hf
  have hmap : sw.map f.graph = g.graph := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; rintro ⟨y, x⟩
    rw [ShaAvImpossibleV1.Stage.Obj.Hom.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      have h1 : f a = b := hab
      have hsw_ab : sw (a, b) = (b, a) := Prod.ext (add_zero b) (zero_add a)
      have he : (b, a) = (y, x) := hsw_ab.symm.trans heq
      have hby : b = y := congrArg Prod.fst he
      have hax : a = x := congrArg Prod.snd he
      rw [← hax, ← hby]; change g b = a; rw [← h1, hl a]
    · intro hg
      have h1 : g y = x := hg
      refine ⟨(x, y), ?_, Prod.ext (add_zero y) (zero_add x)⟩
      change f x = y; rw [← h1, hr y]
  have hg : (B.prod A).Neutral g.graph := by
    rw [← hmap]
    exact wc_neutral_map (wc_semistable_prod ha hb) (wc_semistable_prod hb ha) hsw hfg
  show B.deg ⊤ ≤ (B.prod A).deg g.graph + ↑(0 : ℝ)
  rw [hb.top, hg, WithBot.coe_zero, add_zero]

end WCHelpers

end ScriptAndWC

section RadixAndRatMul

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

open NumberField

theorem op_rat_mul [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : Op.Rat n A) (hB : Op.Rat n B) : Op.Rat n (A * B) := by
  obtain ⟨x, hx, hgx, hgxA⟩ := hA
  obtain ⟨y, hy, hgy, hgyB⟩ := hB
  refine ⟨x * y, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [op_scalar_mul]; exact (op_good_mul hgx hgy).1
  · rw [op_scalar_mul]
    have hcomm : Op.scalar (S := S) (G := G) y * A = A * Op.scalar (S := S) (G := G) y :=
      (op_scalar_commute y A).eq
    have heq : Op.scalar (S := S) (G := G) x * Op.scalar (S := S) (G := G) y * (A * B) =
        (Op.scalar (S := S) (G := G) x * A) * (Op.scalar (S := S) (G := G) y * B) := by
      rw [mul_assoc, ← mul_assoc (Op.scalar (S := S) (G := G) y) A B, hcomm,
        mul_assoc A (Op.scalar (S := S) (G := G) y) B, ← mul_assoc]
    rw [heq]; exact (op_good_mul hgxA hgyB).1

private theorem radix_split_ring_elem [NumberField K] (m : ℕ) (hm : 1 ≤ m) (x : K) :
    let ω := NumberField.RingOfIntegers.basis K
    let b := NumberField.integralBasis K
    let C : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (b i)‖
    ∃ a c : K,
      (x = 0 → a = 0 ∧ c = 0) ∧
      (IsIntegral ℤ x →
        x = a + (m : K) * c ∧
        IsIntegral ℤ a ∧
        IsIntegral ℤ c ∧
        (∀ v : Arch K, ‖v a‖ ≤ (m : ℝ) * C) ∧
        (∀ (B : ℝ) (v : Arch K), ‖v x‖ ≤ B → ‖v c‖ ≤ B / (m : ℝ) + C)) := by
  classical
  let ω := NumberField.RingOfIntegers.basis K
  let b := NumberField.integralBasis K
  let C : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (b i)‖
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hC_pos : 0 < C := by
    refine add_pos_of_pos_of_nonneg zero_lt_one ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : IsIntegral ℤ x
  · let xo : NumberField.RingOfIntegers K := ⟨x, hx⟩
    let r := ω.repr xo
    let a : K := ∑ i, ((r i % (m : ℤ) : ℤ) : K) * b i
    let c : K := ∑ i, ((r i / (m : ℤ) : ℤ) : K) * b i
    refine ⟨a, c, ?_, fun _ => ?_⟩
    · intro hx0
      have hxo : xo = 0 := Subtype.ext hx0
      have hr : r = 0 := by simp [r, hxo]
      exact ⟨by simp [a, hr], by simp [c, hr]⟩
    · have hrepr : x = ∑ i, ((r i : ℤ) : K) * b i := by
        have h1 : xo = ∑ i, r i • ω i := (ω.sum_repr xo).symm
        have h2 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h1
        have h2' : (xo : K) = ∑ i, ((r i : ℤ) : K) * b i := by
          change (algebraMap (NumberField.RingOfIntegers K) K) xo = _
          rw [h2, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul, zsmul_eq_mul, NumberField.integralBasis_apply]
        exact h2'
      have hdecomp : x = a + (m : K) * c := by
        rw [hrepr, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : r i % (m : ℤ) + (m : ℤ) * (r i / (m : ℤ)) = r i := by
          have := Int.mul_ediv_add_emod (r i) (m : ℤ); linarith
        have hdk : ((r i : ℤ) : K) = ((r i % (m : ℤ) : ℤ) : K) + (m : K) * ((r i / (m : ℤ) : ℤ) : K) := by
          have := congrArg (fun z : ℤ => (z : K)) hd.symm
          simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
        rw [hdk]; ring
      have hb_int (i) : IsIntegral ℤ (b i) := by
        rw [show b i = (ω i : K) from NumberField.integralBasis_apply K i]
        exact (show IsIntegral ℤ ((ω i : NumberField.RingOfIntegers K) : K) from (ω i).2)
      have ha_int : IsIntegral ℤ a := by
        refine IsIntegral.sum _ fun i _ => ?_
        refine IsIntegral.mul ?_ (hb_int i)
        rw [show ((r i % (m : ℤ) : ℤ) : K) = algebraMap ℤ K (r i % (m : ℤ)) from rfl]
        exact isIntegral_algebraMap
      have hc_int : IsIntegral ℤ c := by
        refine IsIntegral.sum _ fun i _ => ?_
        refine IsIntegral.mul ?_ (hb_int i)
        rw [show ((r i / (m : ℤ) : ℤ) : K) = algebraMap ℤ K (r i / (m : ℤ)) from rfl]
        exact isIntegral_algebraMap
      have ha_bdd : ∀ v : Arch K, ‖v a‖ ≤ (m : ℝ) * C := by
        intro v
        dsimp only [a]
        rw [map_sum]
        calc ‖∑ i, v (((r i % (m : ℤ) : ℤ) : K) * b i)‖
            ≤ ∑ i, ‖v (((r i % (m : ℤ) : ℤ) : K) * b i)‖ := norm_sum_le _ _
          _ = ∑ i, |(((r i % (m : ℤ) : ℤ) : ℝ))| * ‖v (b i)‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
          _ ≤ ∑ i, (m : ℝ) * ‖v (b i)‖ := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have h0 : (0 : ℝ) ≤ ((r i % (m : ℤ) : ℤ) : ℝ) := by
                exact_mod_cast Int.emod_nonneg (r i) hm_pos.ne'
              have h1 : ((r i % (m : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (Int.emod_lt_of_pos (r i) hm_pos).le
              rw [abs_of_nonneg h0]; exact h1
          _ = (m : ℝ) * ∑ i, ‖v (b i)‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (m : ℝ) * ∑ i, ∑ w : Arch K, ‖w (b i)‖ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (fun w _ => norm_nonneg (w (b i))) (Finset.mem_univ v))
                hm_rpos.le
          _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hm_rpos.le
      have hc_bdd : ∀ (B : ℝ) (v : Arch K), ‖v x‖ ≤ B → ‖v c‖ ≤ B / (m : ℝ) + C := by
        intro B v hxv
        have hmc : (m : K) * c = x - a := by linear_combination -hdecomp
        have h1 : (m : ℝ) * ‖v c‖ ≤ B + (m : ℝ) * C := by
          have := congrArg (fun z : K => ‖v z‖) hmc
          rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast] at this
          rw [this, map_sub]
          exact (norm_sub_le _ _).trans (add_le_add hxv (ha_bdd v))
        rw [div_add' _ _ _ hm_rpos.ne', le_div_iff₀ hm_rpos]
        linarith
      exact ⟨hdecomp, ha_int, hc_int, ha_bdd, hc_bdd⟩
  · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun h => (hx h).elim⟩

private theorem op_radix_at [NumberField K] {n : Hy ℕ} [Fits S n]
    {f : Op S K G} (hf : f.Good n) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost n f ≤ d + e) :
    ∃ a b : Op S K G, f = a + Op.qpow (S := S) (K := K) (G := G) n p d * b ∧
      a.Good n ∧ b.Good n ∧ Op.cost n a ≤ d ∧ Op.cost n b ≤ e ∧
      (f.Pure → a.Pure) ∧ (f.Pure → b.Pure) := by
  classical
  have hn := Fits.large S (n := n)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, f, ?_, (op_good_zero hn).1, hf, (op_good_zero hn).2.le, by linarith,
      fun _ => by
        obtain ⟨j0, α0, _, _, _, hα0, _, _, _, _, _, _⟩ := opBaseAux_op_stage_aux (S := S) (K := K) (G := G) 0
        exact (opBaseAux_op_supported_iff_at 0 {1} hα0 (opBaseAux_payload_op_zero hα0)).mpr
          (Eventually.of_forall fun _ _ _ _ hg => by simp [dToMat_mk] at hg),
      id⟩
    have hq0 : Op.qpow (S := S) (K := K) (G := G) n p 0 = 1 := by
      have : Op.qExponent n p 0 = 0 := map_zero _
      unfold Op.qpow Op.qScalar; rw [this]
      rw [show hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (std p.val) (0 : Hy ℤ) = 1 from by
        rw [show std p.val = germ .first (fun _ => p.val) from (germ_const .first _).symm,
          show (0 : Hy ℤ) = germ .first (fun _ => (0 : ℤ)) from (germ_const .first _).symm,
          show (1 : Hy K) = germ .first (fun _ => (1 : K)) from (germ_const .first _).symm,
          hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => zpow_zero (p.val : K))]
      exact op_scalar_one
    rw [hq0, zero_add, one_mul]
  obtain ⟨j1, α1, f1, d1, m1, hα1, hf1, hd1, hm1, hF1, hD1, _⟩ :=
    opBaseAux_op_stage_aux (S := S) (K := K) (G := G) f
  obtain ⟨j2, zv0, hz0⟩ := opBaseAux_hy_single (Op.qExponent n p d)
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k)
  let mv k := m1 (r1 k); let zv k := zv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf0 : payload (inferInstance : HIdx S).idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hmv : payload f = g j mv := hm1.trans (g_reidx r1 m1).symm
  have hz : Op.qExponent n p d = germ j zv :=
    hz0.trans ((germEquiv ℤ).injective (by rw [opBaseAux_germEquiv_germ, opBaseAux_germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hF' := opBaseAux_ev_reidx (r := r1) hF1
  have hD' := opBaseAux_ev_reidx (r := r1) hD1
  have hznn : ∀ᶠ k in base j, (0 : ℤ) ≤ zv k := by
    have := opBaseAux_qExponent_nonneg hn p hd
    rw [hz, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  let mvN : Sample → ℕ := fun k => p.val ^ (zv k).toNat
  have hmvN_ge1 : ∀ k, 1 ≤ mvN k := fun k => Nat.one_le_pow _ _ p.property.pos
  have hsplit := fun k x => radix_split_ring_elem (K := K) (mvN k) (hmvN_ge1 k) x
  let spA (k : Sample) (x : K) : K := (hsplit k x).choose
  let spB (k : Sample) (x : K) : K := (hsplit k x).choose_spec.choose
  have hsp0 (k : Sample) : spA k 0 = 0 ∧ spB k 0 = 0 := (hsplit k 0).choose_spec.choose_spec.1 rfl
  have hsp_int (k : Sample) (x : K) (hx : IsIntegral ℤ x) :=
    (hsplit k x).choose_spec.choose_spec.2 hx
  let aMat (k : Sample) : Matrix (α k) (α k) (MonoidAlgebra K G) :=
    fun i i' => MonoidAlgebra.ofCoeff (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff.mapRange (spA k) (hsp0 k).1)
  let bMat (k : Sample) : Matrix (α k) (α k) (MonoidAlgebra K G) :=
    fun i i' => MonoidAlgebra.ofCoeff (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff.mapRange (spB k) (hsp0 k).2)
  let dA : GermKit.G D.{0} := g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), aMat k⟩)
  let dB : GermKit.G D.{0} := g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), bMat k⟩)
  have hdA : tok dA = (opObj S K G).token := by dsimp [dA]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  have hdB : tok dB = (opObj S K G).token := by dsimp [dB]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  let A : Op S K G := fromPayload (opObj S K G) dA hdA
  let B : Op S K G := fromPayload (opObj S K G) dB hdB
  have hpA : payload A = g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), aMat k⟩) := opBaseAux_payload_fromPayload dA hdA
  have hpB : payload B = g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), bMat k⟩) := opBaseAux_payload_fromPayload dB hdB
  have hqsc : Op.qScalar (K := K) n p d = germ j (fun k => (p.val : K) ^ (zv k)) := by
    unfold Op.qScalar; rw [hz]
    rw [show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm]
    change hyMap₂ (fun (q : ℕ) (z : ℤ) => (q : K) ^ z) (germ j (fun _ => p.val)) (germ j zv) = _
    rw [hyMap₂_germ]
  have hpQ := opBaseAux_scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n p d) hα hd0 hqsc hD'
  have hpQB := opBaseAux_payload_op_mul (Op.qpow (S := S) (K := K) (G := G) n p d) B hα hf0 hd0 hpQ hpB
  have hpRHS := opBaseAux_payload_op_add A (Op.qpow (S := S) (K := K) (G := G) n p d * B) hα hpA hpQB
  have hf_int := (opBaseAux_op_integral_iff_at f hα hmv).mp hf.integral
  have heq : f = A + Op.qpow (S := S) (K := K) (G := G) n p d * B := by
    apply (opObj S K G).store.injective; apply Subtype.ext
    change payload f = payload (A + Op.qpow (S := S) (K := K) (G := G) n p d * B)
    rw [hmv, hpRHS]; apply geq.mpr
    have hmv_ty : ∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
      have := (tok_payload f).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hα])
      rw [hmv] at this; exact geq.mp this
    filter_upwards [hF', hD', hznn, hf_int, hmv_ty] with k hfk hdk hzk hix hty
    rcases hmkeq : mv k with ⟨T, val⟩
    simp only [hmkeq] at hty hix
    subst hty
    have hmat_eq : val =
        aMat k + dToMat (α k) (MonoidAlgebra K G)
          (if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
            letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              dToMat (α k) (MonoidAlgebra K G)
                (if hd : (d0 k).type = DecidableEq (α k) then
                  letI := cast hd (d0 k).val
                  ⟨Matrix (α k) (α k) (MonoidAlgebra K G), Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) ((p.val : K) ^ zv k))⟩
                else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) * bMat k⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
      rw [dite_eq_left ⟨hfk, hdk⟩, dite_eq_left hdk, dToMat_mk, dToMat_mk]
      letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
      have hpow : (p.val : K) ^ zv k = (mvN k : K) := by
        calc (p.val : K) ^ zv k = (p.val : K) ^ ((zv k).toNat : ℤ) := by rw [Int.toNat_of_nonneg hzk]
          _ = (p.val : K) ^ (zv k).toNat := zpow_natCast _ _
          _ = (mvN k : K) := by dsimp [mvN]; rw [Nat.cast_pow]
      apply Matrix.ext; intro i i'
      rw [Matrix.add_apply, Matrix.diagonal_mul]
      apply MonoidAlgebra.coeff_inj.mp
      apply Finsupp.ext; intro g
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single_mul_apply,
        inv_one, one_mul, hpow]
      dsimp only [aMat, bMat]
      rw [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_ofCoeff,
        Finsupp.mapRange_apply, Finsupp.mapRange_apply, hmkeq, dToMat_mk]
      exact (hsp_int k _ (by simpa [hmkeq, dToMat_mk] using hix i i' g)).1
    have hRHS_eq : dToMat (α k) (MonoidAlgebra K G) ⟨_, aMat k⟩ +
        dToMat (α k) (MonoidAlgebra K G)
          (if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
            letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              dToMat (α k) (MonoidAlgebra K G)
                (if hd : (d0 k).type = DecidableEq (α k) then
                  letI := cast hd (d0 k).val
                  ⟨Matrix (α k) (α k) (MonoidAlgebra K G), Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) ((p.val : K) ^ zv k))⟩
                else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) *
                dToMat (α k) (MonoidAlgebra K G) ⟨_, bMat k⟩⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) = val := by
      rw [dToMat_mk, dite_eq_left ⟨hfk, hdk⟩, dToMat_mk, dToMat_mk, dite_eq_left hdk, dToMat_mk]
      rw [dite_eq_left ⟨hfk, hdk⟩, dite_eq_left hdk, dToMat_mk, dToMat_mk] at hmat_eq
      exact hmat_eq.symm
    exact congrArg (fun M => (⟨Matrix (α k) (α k) (MonoidAlgebra K G), M⟩ : D.{0})) hRHS_eq.symm
  -- Support preservation
  have hsupp_imp : ∀ t : Set G, f.Supported t → A.Supported t ∧ B.Supported t := fun t ht => by
    have ht' := (opBaseAux_op_supported_iff_at f t hα hmv).mp ht
    refine ⟨(opBaseAux_op_supported_iff_at A t hα hpA).mpr (ht'.mono fun k hk i i' g hg => ?_),
            (opBaseAux_op_supported_iff_at B t hα hpB).mpr (ht'.mono fun k hk i i' g hg => ?_)⟩
    · rw [dToMat_mk] at hg
      apply hk i i' g; intro hz; apply hg
      change spA k (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) = 0
      rw [hz, (hsp0 k).1]
    · rw [dToMat_mk] at hg
      apply hk i i' g; intro hz; apply hg
      change spB k (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) = 0
      rw [hz, (hsp0 k).2]
  obtain ⟨t0, ht0fin, ht0⟩ := hf.supp
  obtain ⟨hsuppA0, hsuppB0⟩ := hsupp_imp t0 ht0
  have hsuppA : A.FiniteSupport := ⟨t0, ht0fin, hsuppA0⟩
  have hsuppB : B.FiniteSupport := ⟨t0, ht0fin, hsuppB0⟩
  have hintA : A.Integral := (opBaseAux_op_integral_iff_at A hα hpA).mpr (hf_int.mono fun k hk i i' g => by
    rw [dToMat_mk]; exact (hsp_int k _ (hk i i' g)).2.1)
  have hintB : B.Integral := (opBaseAux_op_integral_iff_at B hα hpB).mpr (hf_int.mono fun k hk i i' g => by
    rw [dToMat_mk]; exact (hsp_int k _ (hk i i' g)).2.2.1)
  -- Archimedean bounds
  let bK := NumberField.integralBasis K
  let CK : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (bK i)‖
  have hCK_ge1 : 1 ≤ CK := by
    dsimp only [CK]
    have hnn : 0 ≤ ∑ i, ∑ v : Arch K, ‖v (bK i)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hCK_pos : 0 < CK := lt_of_lt_of_le zero_lt_one hCK_ge1
  let H_f : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}
  have hHf_eq : f.logHouse = germ j H_f := opBaseAux_op_logHouse_eq_at f hα hmv
  have hHf_bdd := opBaseAux_op_bdd_logHouse_at f hα hmv (opBaseAux_op_hfin_at j α hα) hf.supp
  let qL : Sample → ℝ := fun k => (zv k : ℝ) * Real.log p.val
  have hqL_eq : hintToReal (Op.qExponent n p d) * std (Real.log p.val) = germ j qL := by
    rw [hz, show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm]
    change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv)) (germ j (fun _ => Real.log p.val)) = germ j qL
    simp only [hyMap_germ, hyMap₂_germ]
    rfl
  let xA : Hy ℝ := hintToReal (Op.qExponent n p d) * std (Real.log p.val) + std (Real.log CK)
  have hxA_eq : xA = germ j (fun k => qL k + Real.log CK) := by
    dsimp only [xA]
    rw [hqL_eq, show std (Real.log CK) = germ j (fun _ => Real.log CK) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (germ j qL) (germ j (fun _ => Real.log CK)) = _
    exact hyMap₂_germ _ _ _ _
  have hleA : A.logHouse ≤ xA := opBaseAux_op_logHouse_le_of_bdd A hα hpA hxA_eq
    (hznn.mono fun k hzk => add_nonneg (mul_nonneg (by exact_mod_cast hzk) (opBaseAux_prime_log_pos p).le)
      (Real.log_nonneg hCK_ge1))
    ((hznn.and hf_int).mono fun k ⟨hzk, hix⟩ i i' g v => by
      rw [dToMat_mk]
      have h1 := (hsp_int k _ (hix i i' g)).2.2.2.1 v
      have hmv_eq : (mvN k : ℝ) = Real.exp (qL k) := by
        dsimp [mvN, qL]
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk,
          ← Real.log_zpow, Real.exp_log (zpow_pos hp_pos _)]
      rw [Real.exp_add, Real.exp_log hCK_pos, ← hmv_eq]
      exact h1)
  have hxA_st : HasSt (xA / hnatToReal n) d := by
    rw [show xA = hintToReal (Op.qExponent n p d) * std (Real.log p.val) + std (Real.log CK) from rfl, add_div]
    simpa only [add_zero] using opBaseAux_hasSt_add (opBaseAux_qLog_hasSt hn p d) (opBaseAux_hasSt_std_div hn (Real.log CK))
  obtain ⟨hgA, hcA⟩ := opBaseAux_op_good_of_bdd hn A hsuppA hintA hxA_st hleA
  let xB : Hy ℝ := max (f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) 0 +
    std (Real.log (1 + CK))
  have hxB_eq : xB = germ j (fun k => max (H_f k - qL k) 0 + Real.log (1 + CK)) := by
    dsimp only [xB]
    rw [hHf_eq, hqL_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm,
      show std (Real.log (1 + CK)) = germ j (fun _ => Real.log (1 + CK)) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (hyMap₂ max (hyMap₂ (· - ·) (germ j H_f) (germ j qL)) (germ j _)) (germ j _) = _
    simp only [hyMap₂_germ]
  have hleB : B.logHouse ≤ xB := opBaseAux_op_logHouse_le_of_bdd B hα hpB hxB_eq
    (Eventually.of_forall fun k => add_nonneg (le_max_right _ _) (Real.log_nonneg (by linarith)))
    ((hznn.and (hf_int.and hHf_bdd)).mono fun k ⟨hzk, hix, hfb⟩ i i' g v => by
      rw [dToMat_mk]
      have h1 : ‖v ((bMat k i i').coeff g)‖ ≤ Real.exp (H_f k) / (mvN k : ℝ) + CK :=
        (hsp_int k _ (hix i i' g)).2.2.2.2 (Real.exp (H_f k)) v (hfb i i' g v)
      have hmv_eq : (mvN k : ℝ) = Real.exp (qL k) := by
        dsimp [mvN, qL]
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk,
          ← Real.log_zpow, Real.exp_log (zpow_pos hp_pos _)]
      rw [hmv_eq, ← Real.exp_sub] at h1
      have h2 : Real.exp (H_f k - qL k) + CK ≤ Real.exp (max (H_f k - qL k) 0 + Real.log (1 + CK)) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
        have hm1 : Real.exp (H_f k - qL k) ≤ Real.exp (max (H_f k - qL k) 0) :=
          Real.exp_le_exp.mpr (le_max_left _ _)
        have hm2 : 1 ≤ Real.exp (max (H_f k - qL k) 0) :=
          Real.one_le_exp (le_max_right _ _)
        nlinarith
      exact h1.trans h2)
  have hst_diff : HasSt ((f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) / hnatToReal n)
      (Op.cost n f - d) := by
    rw [sub_div]
    have h1 := op_good_hasSt hn hf
    have h2 := opBaseAux_qLog_hasSt hn p d
    have hneg : HasSt (-(hintToReal (Op.qExponent n p d) * std (Real.log p.val) / hnatToReal n)) (-d) := by
      have := opBaseAux_hasSt_mul_std_left (c := -1) h2
      have hstd_neg1 : std (-1 : ℝ) = (-1 : Hy ℝ) := by
        have := std_add (-1 : ℝ) 1
        rw [neg_add_cancel, opBaseAux_std_zero', opBaseAux_std_one'] at this
        linarith
      rwa [hstd_neg1, neg_one_mul, neg_one_mul] at this
    simpa [sub_eq_add_neg] using opBaseAux_hasSt_add h1 hneg
  have hxB_st : HasSt (xB / hnatToReal n) (max (Op.cost n f - d) 0) := by
    rw [show xB = max (f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) 0 +
      std (Real.log (1 + CK)) from rfl, add_div, ← max_div_div_right (cast_pos_of_fits hn).le, zero_div]
    simpa only [add_zero] using opBaseAux_hasSt_add (opBaseAux_hasSt_max hst_diff opBaseAux_hasSt_zero) (opBaseAux_hasSt_std_div hn (Real.log (1 + CK)))
  obtain ⟨hgB, hcB⟩ := opBaseAux_op_good_of_bdd hn B hsuppB hintB hxB_st hleB
  exact ⟨A, B, heq, hgA, hgB, hcA, hcB.trans (max_le (by linarith) he),
    fun hp => (hsupp_imp {1} hp).1, fun hp => (hsupp_imp {1} hp).2⟩

theorem op_radix [NumberField K] {n : Hy ℕ} [Fits S n]
    {f : Op S K G} (hf : f.Good n) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost n f ≤ d + e) :
    ∃ a b : Op S K G, f = a + Op.qpow (S := S) (K := K) (G := G) n p d * b ∧
      a.Good n ∧ b.Good n ∧ Op.cost n a ≤ d ∧ Op.cost n b ≤ e ∧
      (f.Pure → a.Pure) ∧ (f.Pure → b.Pure) :=
  op_radix_at hf p hd he hc

end RadixAndRatMul

end Conjectures.Bsd.ShowCurtain

end
end OpBase

section DigitsLowBase

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2

/-! ## Rank-lattice and Stage helpers -/

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

section StageHelpers
open Stage Stage.Obj
variable {C : Stage} {X Y Z : C.Obj}

theorem hom_bijective_of_comp {f : Hom X Y} {g : Hom Y X}
    (hl : g.comp f = X.id) (hr : f.comp g = Y.id) : Bijective f :=
  ⟨fun a b h => by
      have := congrArg g h
      change (g.comp f) a = (g.comp f) b at this
      rw [hl] at this; exact this,
   fun y => ⟨g y, by change (f.comp g) y = y; rw [hr]; rfl⟩⟩

theorem hom_surjective_of_injective [C.Full] {f : Hom X Y} (hi : Injective f)
    (hv : X.vol = Y.vol) : Surjective f := by
  rw [← Hom.range_eq_top]
  apply eq_of_len_eq le_top
  rw [Stage.Obj.len_top, ← Hom.map_top, Hom.len_map_of_injective hi, Stage.Obj.len_top, hv]

theorem hom_map_iSup [C.Full] {ι : Sort*} (f : Hom X Y) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) :=
  f.gc.l_iSup

theorem hom_comap_iInf [C.Full] {ι : Sort*} (f : Hom X Y) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) :=
  f.gc.u_iInf

theorem hom_map_inf_of_injective {f : Hom X Y} (hi : Injective f) (U V : X.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Hom.mem_map.mp hy.1
  obtain ⟨v, hv, e⟩ := Hom.mem_map.mp hy.2
  exact Hom.mem_map.mpr ⟨u, ⟨hu, (hi e) ▸ hv⟩, rfl⟩

theorem hom_isClosed_stable [C.Full] {X : C.Obj} (f : Hom X X) :
    IsClosed {U : X.Cut | f.map U ≤ U} := by
  have e : {U : X.Cut | f.map U ≤ U} = {U : X.Cut | AR.gap (f.map U) U ≤ 0} :=
    Set.ext fun U => by simp [AR.gap_eq_zero.symm, le_antisymm_iff, AR.gap_nonneg]
  rw [e]
  have hcont : Continuous (fun U : X.Cut => AR.gap (f.map U) U) := by
    have : (fun U : X.Cut => AR.gap (f.map U) U) = fun U => len (f.map U) - len (f.map U ⊓ U) :=
      funext fun U => AR.gap_eq (f.map U) U
    rw [this]
    exact (continuous_len.comp f.continuous_map).sub
      (continuous_len.comp (continuous_inf.comp (f.continuous_map.prodMk continuous_id)))
  exact isClosed_le hcont continuous_const

theorem hom_comp_add (f : Hom Y Z) (g h : Hom X Y) :
    f.comp (g + h) = f.comp g + f.comp h :=
  Hom.ext fun x => map_add f (g x) (h x)

theorem hom_comp_zero (f : Hom Y Z) : f.comp (0 : Hom X Y) = 0 :=
  Hom.ext fun _ => map_zero f

theorem hom_zero_comp (f : Hom X Y) : (0 : Hom Y Z).comp f = 0 :=
  Hom.ext fun _ => rfl

theorem hom_one_map (U : X.Cut) : (1 : Hom X X).map U = U := by
  apply Cut.ext; intro x; rw [Hom.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem hom_mul_map (f g : Hom X X) (U : X.Cut) : (f * g).map U = f.map (g.map U) :=
  Hom.comp_map f g U

theorem wc_neutral_iSup {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {ι : Sort*} {F : ι → A.obj.Cut}
    (h : ∀ i, A.Neutral (F i)) : A.Neutral (⨆ i, F i) := by
  have hcl := wc_isClosed_neutral ha
  have hfin : ∀ s : Finset (PLift ι), A.Neutral (s.sup (fun i => F i.down)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact WC.Bundle.deg_bot A
    | insert a s ha' ih =>
      rw [Finset.sup_insert]
      exact wc_neutral_sup ha (h a.down) ih
  have htend : Tendsto (fun s : Finset (PLift ι) => s.sup (fun i => F i.down))
      atTop (𝓝 (⨆ i : PLift ι, F i.down)) := by
    have : (⨆ s : Finset (PLift ι), s.sup (fun i => F i.down)) = ⨆ i : PLift ι, F i.down :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup (fun j : PLift ι => F j.down) i)
        (iSup_le fun i => le_iSup_of_le ({i} : Finset (PLift ι)) (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have hmem := hcl.mem_of_tendsto htend (.of_forall hfin)
  simpa [iSup_plift_down] using hmem

end StageHelpers

/-! ## Sending sections in a SquareFull (from SendSection) -/

section SendHelpers
open Stage.Obj
variable {D : Script}

theorem cab_exists_long (C : CabinetFull D) (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by
    have hpos : (0 : ℝ) < (Stamp.long n).toBand.ell := (Stamp.long n).toBand.ell_pos
    change w ≤ (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1)
    rw [div_one, Real.log_exp]
    linarith⟩

theorem cab_ev_ext (C : CabinetFull D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply (C : CabinetFull D) (s : C.menu) {f : D.R}
    (hf : Op.Good D.n f) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_add (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {v w : ℝ} (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg).1 (script_wc_add hf hg h k),
      Hom.add_apply, map_add, cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg).1 (script_wc_mul hf hg hv hu),
      Hom.comp_apply, cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hc : Commute f g) {u v v' w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    (hi : ∀ s, Injective ((C.slot s).vert f)) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj (C : CabinetFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd).1
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one (C : CabinetFull D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw),
    baction_vert_one (C.slot s).toBAction]
  rfl

theorem cab_send_one_inj (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C (op_good_one (Fits.large D.S (n := D.n))).1
    (fun s => by rw [baction_vert_one (C.slot s).toBAction]; exact injective_id)
    (script_wc_one hw)

theorem cab_send_one_self (C : CabinetFull D) (w : ℝ) : C.send 1 w w = 1 :=
  Hom.ext fun x => cab_ev_ext C fun s => DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf (op_good_one (Fits.large D.S (n := D.n))).1 hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C (op_good_one (Fits.large D.S (n := D.n))).1 hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans (C : CabinetFull D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hv) hu

theorem cab_subsingleton_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) : Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  rw [show scriptPow D ⟨2, Nat.prime_two⟩ 0 = 1 from script_pow_zero D _, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Cut.mem_bot.mp (by rw [← h]; exact Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) : U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem sq_V_vol_eq (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) : len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_long (S : SquareFull D) (n : ℕ) : Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have hw : (S.long n).val.width = (n : ℝ) + 1 := by
    change (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1) = (n : ℝ) + 1
    rw [div_one, Real.log_exp]; ring
  have hi : Injective (S.ev (S.long n) ((n : ℝ) + 1)) := S.inj (S.long n) hw.ge
  exact ⟨hi, hom_surjective_of_injective hi ((sq_V_vol_eq S (by positivity)).trans (hw.symm.trans (S.slot_vol _).symm))⟩

theorem sq_radix_sup (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [Stage.Obj.len_top, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hv]
  linarith

end SendHelpers

/-! ## Prefix projection and low-digit action (from TapeFull.{Low, LowAct}) -/

section LowHelpers
open Stage.Obj
variable {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}

private theorem sq_split_two (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ u ≤ d, u ≤ w ∧ ∃ a b, S.send 1 u w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Hom (S.V w).obj Z}
    (l : ∀ u, u ≤ d → u ≤ w → f.comp (S.send 1 u w) = g.comp (S.send 1 u w))
    (r : ∀ u, u + d ≤ w →
      f.comp (S.send (scriptPow D q d) u w) = g.comp (S.send (scriptPow D q d) u w)) :
    f = g := by
  apply Hom.ext; intro x
  obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Hom.comp_apply, l u hu hw,
    ← Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

private theorem sq_low_long (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F : Hom (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj :=
    (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have h1 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw))
    (WC.Bundle.integral_fst (S.V d) (S.V (w - d)))
  have h2 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_qpow q hd).1 (script_wc_pow q hd (sub_add_cancel _ _).le))
    (WC.Bundle.integral_snd (S.V d) (S.V (w - d)))
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F := by
    have hadd := WC.Bundle.Fee.add h1 h2
    have h0 : (0 : ℝ) + 0 + (0 + 0) = 0 := by norm_num
    change ((S.V d).prod (S.V (w - d))).Fee (S.V w) F 0
    rw [← h0]; exact hadd
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hs, AR.gap_eq, top_inf_eq, Stage.Obj.len_top, Stage.Obj.len_top,
      Stage.Obj.vol_prod, sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw),
      sq_V_vol_eq S (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  have hss_prod := wc_semistable_prod (S.neutral d) (S.neutral (w - d))
  have hinv := wc_fee_integral_inverse hss_prod (S.neutral w) hi
    e.symm_apply_apply e.apply_symm_apply
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom, ?_, ?_, ?_⟩
  · have hc := WC.Bundle.Fee.comp (WC.Bundle.integral_fst (S.V d) (S.V (w - d))) hinv
    have h0 : (0 : ℝ) + 0 = 0 := by norm_num
    change (S.V w).Fee (S.V d) _ 0
    rw [← h0]; exact hc
  · exact Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        change S.send 1 d w a + S.send (scriptPow D q d) (w - d) w 0 = _
        rw [map_zero, add_zero]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (a, 0))
  · exact Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        change S.send 1 d w 0 + S.send (scriptPow D q d) (w - d) w b = _
        rw [map_zero, zero_add]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (0, b))

theorem sq_exists_low (d w : ℝ) : ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
    (∀ u, u ≤ d → u ≤ w → p.comp (S.send 1 u w) = S.send 1 u d) ∧
    (∀ u, u + d ≤ w → p.comp (S.send (scriptPow D q d) u w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinetFull h
    exact ⟨0, WC.Bundle.integral_zero .., fun _ _ _ => Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨S.send 1 w d, S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinetFull hv h, fun u hu => Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinetFull (show u ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun u hu _ => ?_, fun u hu => ?_⟩
  · rw [← cab_send_one_trans S.toCabinetFull hu h, ← Hom.assoc, l]; rfl
  · rw [← cab_send_comp_one S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (sub_add_cancel w d).le) (show u ≤ w - d by linarith),
      ← Hom.assoc, r, hom_zero_comp]

def sqLow (d w : ℝ) : Hom (S.V w).obj (S.V d).obj := (sq_exists_low S q d w).choose

theorem sqLow_integral (d w : ℝ) : (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sqLow_left {u : ℝ} (hv : u ≤ d) (hw : u ≤ w) :
    (sqLow S q d w).comp (S.send 1 u w) = S.send 1 u d :=
  (sq_exists_low S q d w).choose_spec.2.1 u hv hw

theorem sqLow_right {u : ℝ} (hw : u + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) u w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 u hw

theorem sqLow_short (hw : w ≤ d) : sqLow S q d w = S.send 1 w d := by
  rw [← sqLow_left S q hw le_rfl, cab_send_one_self]; rfl

theorem sqLow_self (d : ℝ) : sqLow S q d d = 1 := by
  rw [sqLow_short S q le_rfl, cab_send_one_self]

theorem sqLow_prefix (d : ℝ) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc, cab_send_one_trans S.toCabinetFull hv hw, sqLow_left S q hu (hv.trans hw),
      sqLow_left S q hu hv]
  · rw [Hom.assoc, cab_one_comp_send S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1 hw (script_wc_pow q hd hu),
      sqLow_right S q (by linarith), sqLow_right S q hu]

theorem sqLow_ker (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Hom.mem_ker, map_add, ← Hom.comp_apply, sqLow_left S q hu hw,
      ← Hom.comp_apply (sqLow S q d w), sqLow_right S q (sub_add_cancel _ _).le,
      Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinetFull hu (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (sqLow_right S q (sub_add_cancel _ _).le) b)

def sqEmit (d : ℝ) (f : D.R) (w : ℝ) : Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sqLow_emit (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sqLow_prefix S q d hw, Hom.assoc, cab_one_comp_send S.toCabinetFull hf hw le_rfl]

theorem sqEmit_prefix (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Hom.assoc, cab_send_comp_one S.toCabinetFull hf le_rfl hw,
    sqLow_emit S q d hf (by linarith)]

def sqLowAct (d : ℝ) (f : D.R) : Hom (S.V d).obj (S.V d).obj := sqEmit S q d f d

theorem sqLow_send (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sqLow_emit S q d hf hw, sqEmit_prefix S q d hf hv, Hom.assoc, sqLow_left S q hu hv,
      sqLowAct, sqEmit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    rw [Hom.assoc (sqLowAct S q d f), sqLow_right S q hu, hom_comp_zero, Hom.assoc,
      cab_send_comm S.toCabinetFull hf (g := scriptPow D q d) (op_good_qpow q hd).1
        (script_scalar_commute (script_scalar_pow D q d) f).symm hw
        (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl,
      ← Hom.assoc, sqLow_right S q hs, hom_zero_comp]

end LowHelpers

end Conjectures.Bsd.ShowCurtain

end
end DigitsLowBase

section TapeProfile

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

TapeFull section, saturation, and profile lemmas for `ShowCurtain` (`Fuse.Core` + `Area.Dense`),
anchored directly on `Conjectures.Bsd.ShaAvImpossibleV1.TapeFull.Valid`.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/TapeFull/{Section,Profile,Read}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

section TapeHelpers

variable {D : Script} {S : SquareFull D} (t : TapeFull S)

theorem sq_zero_len_V {w : ℝ} (hw : w ≤ 0) (X : (S.V w).obj.Cut) : len X = 0 :=
  le_antisymm
    ((len_mono le_top).trans_eq
      ((Stage.Obj.len_top _).trans ((S.V_vol w).trans (max_eq_right hw))))
    (Stage.Obj.Cut.len_nonneg _)

theorem sq_bot_V {w : ℝ} (hw : w ≤ 0) (X : (S.V w).obj.Cut) : X = ⊥ :=
  len_eq_zero.mp (sq_zero_len_V hw X)

theorem tape_sat_mono : Monotone t.sat :=
  fun _ _ h _ => iSup_le fun T => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => le_iSup_of_le T
      (le_iSup_of_le hT (le_iSup_of_le hn (le_iSup_of_le (k.trans h) le_rfl)))

theorem tape_sat_top : t.sat ⊤ = ⊤ := by
  funext w
  exact top_unique (le_iSup_of_le ⊤ (le_iSup_of_le (fun _ _ _ _ _ _ => le_top)
    (le_iSup_of_le (fun u => (S.neutral u).top) (le_iSup_of_le le_top le_rfl))))

theorem tape_sec_le_sol (B : t.Hist) (X : t.Cut) (w : ℝ) : t.sec B X w ≤ t.sol B w :=
  inf_le_left

theorem tape_sec_le_sat (B : t.Hist) (X : t.Cut) (w : ℝ) : t.sec B X w ≤ t.sat X w :=
  inf_le_right

theorem tape_sec_mono (B : t.Hist) {X Y : t.Cut} (h : X ≤ Y) (w : ℝ) :
    t.sec B X w ≤ t.sec B Y w :=
  inf_le_inf le_rfl (tape_sat_mono t h w)

theorem tape_sec_top (B : t.Hist) : t.sec B ⊤ = t.sol B := by
  funext w; change t.sol B w ⊓ t.sat ⊤ w = t.sol B w
  rw [tape_sat_top t, Pi.top_apply, inf_top_eq]

theorem tape_map_sat_le (hV : t.Valid) {f : D.R} (hf : Op.Good D.n f)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [(S.send f w w').gc, ← hV.sat_act hf hw]
  exact tape_sat_mono t (((t.act f).gc ..).mp h) w

theorem tape_len_sat_le (hV : t.Valid) (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (hV.len_le_generic (hV.module_sat X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (hV.generic_sat_le X)) hw)

theorem tape_sat_bot (hV : t.Valid) : t.sat ⊥ = ⊥ := by
  funext w
  change t.sat ⊥ w = ⊥
  rcases le_total 0 w with hw | hw
  · exact len_eq_zero.mp
      (le_antisymm (by simpa [Stage.Obj.Cut.len_bot] using tape_len_sat_le t hV ⊥ hw)
        (Stage.Obj.Cut.len_nonneg _))
  · exact sq_bot_V hw _

theorem tape_len_top (hV : t.Valid) : len (⊤ : t.Cut) = 1 := by
  rw [len_top, hV.total_cut]

theorem tape_small_bot (_hV : t.Valid) : t.Small ⊥ :=
  ⟨0, fun w => by simp [Stage.Obj.Cut.len_bot, Stage.Obj.Cut.len_nonneg]⟩

theorem tape_small_top (hV : t.Valid) : t.Small ⊤ :=
  ⟨0, fun w => by
    rw [tape_len_top t hV, mul_one, tape_sat_top t, Pi.top_apply,
      Stage.Obj.len_top, S.V_vol w, add_zero]
    exact le_max_left w 0⟩

theorem tape_le_len_sec (hV : t.Valid) (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sec B X w) := by
  rw [← le_sub_iff_add_le]
  apply le_of_tendsto (hV.sec_growth B h)
  filter_upwards [eventually_ge_atTop w] with v hv
  linarith [hV.len_sec_le B h hv]

theorem tape_le_len_sol (hV : t.Valid) (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sol B w) :=
  (tape_le_len_sec t hV B h w).trans (len_mono (tape_sec_le_sol t B X w))

theorem tape_opt_hn (hV : t.Valid) (B : t.Hist) (s : ℝ) : t.Opt B s (t.hn B s) := by
  classical
  have hd := hV.delay_good B
  obtain ⟨X, hX⟩ := hd.attain s
  have hcl_opt : True := trivial
  have hsup2 : ∀ {Y1 Y2 : t.Cut}, (t.delay B).Opt s Y1 → (t.delay B).Opt s Y2 →
      (t.delay B).Opt s (Y1 ⊔ Y2) := fun {Y1 Y2} h1 h2 => by
    have hs := hd.sup h1.1 h2.1
    have hi := hd.inf h1.1 h2.1
    have h1eq : (t.delay B).deg Y1 + s * len Y1 = (t.delay B).value s := h1.2
    have h2eq : (t.delay B).deg Y2 + s * len Y2 = (t.delay B).value s := h2.2
    have hsup := hd.super h1.1 h2.1
    have hlen : s * (len (Y1 ⊓ Y2) + len (Y1 ⊔ Y2)) = s * (len Y1 + len Y2) :=
      congrArg (s * ·) (len_val Y1 Y2)
    have hbi := hd.bound hi s
    have hlo : (t.delay B).value s ≤ (t.delay B).deg (Y1 ⊔ Y2) + s * len (Y1 ⊔ Y2) := by
      linarith
    exact ⟨hs, (hd.bound hs s).antisymm hlo⟩
  have hmem_fin : ∀ (A : Finset t.Cut), (∀ Y ∈ A, (t.delay B).Opt s Y) →
      (t.delay B).Opt s (X ⊔ A.sup id) := by
    intro A hA
    induction A using Finset.induction_on with
    | empty => simpa using hX
    | @insert a A _ ih =>
      rw [Finset.sup_insert, id_eq, ← sup_assoc, sup_right_comm]
      exact hsup2 (ih fun Y hY => hA Y (Finset.mem_insert_of_mem hY))
        (hA a (Finset.mem_insert_self ..))
  have hbdd : BddAbove (len '' {Y : t.Cut | (t.delay B).Opt s Y}) :=
    ⟨len (⊤ : t.Cut), by rintro _ ⟨Y, _, rfl⟩; exact len_mono le_top⟩
  let r : ℝ := sSup (len '' {Y : t.Cut | (t.delay B).Opt s Y})
  have hne : (len '' {Y : t.Cut | (t.delay B).Opt s Y}).Nonempty := ⟨len X, X, hX, rfl⟩
  have hex : ∀ n : ℕ, ∃ Y : t.Cut, (t.delay B).Opt s Y ∧ r - 1 / ((n : ℝ) + 1) < len Y := fun n => by
    have hlt : r - 1 / ((n : ℝ) + 1) < r := sub_lt_self r (by positivity)
    obtain ⟨_, ⟨Y, hY, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨Y, hY, hgt⟩
  choose u hu hult using hex
  let v : ℕ → t.Cut := fun n => X ⊔ (Finset.range (n + 1)).sup u
  have hv_opt : ∀ n, (t.delay B).Opt s (v n) := fun n => by
    have h := hmem_fin ((Finset.range (n + 1)).image u) (by
      intro Y hY; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hY; exact hu i)
    have hsup_eq : ((Finset.range (n + 1)).image u).sup id = (Finset.range (n + 1)).sup u := by
      rw [Finset.sup_image]; rfl
    rwa [hsup_eq] at h
  have hv_mono : Monotone v := fun a b hab =>
    sup_le_sup le_rfl (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab)))
  have hv_lim : Tendsto v atTop (𝓝 (⨆ n, v n)) := tendsto_atTop_iSup hv_mono
  have hpair_mem : ∀ᶠ n in atTop,
      (v n, (t.delay B).value s - s * len (v n)) ∈
        {z : t.Cut × ℝ | (t.delay B).Small z.1 ∧ z.2 ≤ (t.delay B).deg z.1} :=
    Eventually.of_forall fun n => ⟨(hv_opt n).1, by linarith [(hv_opt n).2]⟩
  have hv_sup_opt : (t.delay B).Opt s (⨆ n, v n) := by
    have hpair : Tendsto (fun n => (v n, (t.delay B).value s - s * len (v n))) atTop
        (𝓝 (⨆ n, v n, (t.delay B).value s - s * len (⨆ n, v n))) :=
      hv_lim.prodMk_nhds (tendsto_const_nhds.sub
        ((continuous_len.continuousAt.tendsto.comp hv_lim).const_mul s))
    have hmem := hd.closed.mem_of_tendsto hpair hpair_mem
    exact ⟨hmem.1, (hd.bound hmem.1 s).antisymm (by linarith [hmem.2])⟩
  have hlen_sup : len (⨆ n, v n) = r := by
    refine le_antisymm (le_csSup hbdd ⟨_, hv_sup_opt, rfl⟩) ?_
    have hlim_r : Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := r)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto hlim_r (Eventually.of_forall fun n => (hult n).le.trans (len_mono ?_))
    have h1 : u n ≤ (Finset.range (n + 1)).sup u :=
      Finset.le_sup (f := u) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact h1.trans (le_sup_right.trans (le_iSup_of_le n le_rfl))
  have hv_eq : ⨆ n, v n = t.hn B s := by
    refine le_antisymm (iSup_le fun n => le_sSup (hv_opt n)) (sSup_le fun Y hY => ?_)
    have hopt_sup : (t.delay B).Opt s (Y ⊔ ⨆ n, v n) := hsup2 hY hv_sup_opt
    have heq_len : len (⨆ n, v n) = len (Y ⊔ ⨆ n, v n) :=
      le_antisymm (len_mono le_sup_right) (by rw [hlen_sup]; exact le_csSup hbdd ⟨_, hopt_sup, rfl⟩)
    exact le_sup_left.trans_eq (eq_of_len_eq le_sup_right heq_len).symm
  rwa [← hv_eq]

theorem tape_hn_mono (hV : t.Valid) (B : t.Hist) : Monotone (t.hn B) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha := tape_opt_hn t hV B a
    have hb := tape_opt_hn t hV B b
    have hd := hV.delay_good B
    have hs := hd.sup ha.1 hb.1
    have hi := hd.inf ha.1 hb.1
    have hsup_opt : (t.delay B).Opt b (t.hn B a ⊔ t.hn B b) := by
      have ha_eq : (t.delay B).deg (t.hn B a) + a * len (t.hn B a) = (t.delay B).value a := ha.2
      have hb_eq : (t.delay B).deg (t.hn B b) + b * len (t.hn B b) = (t.delay B).value b := hb.2
      have hsupd := hd.super ha.1 hb.1
      have hlen : len (t.hn B a ⊓ t.hn B b) + len (t.hn B a ⊔ t.hn B b) =
          len (t.hn B a) + len (t.hn B b) := len_val (t.hn B a) (t.hn B b)
      have hba := hd.bound hi a
      have hbb := hd.bound hs b
      have h1 : (b - a) * (len (t.hn B a ⊔ t.hn B b) - len (t.hn B b)) ≤ 0 := by
        have hlen_a := congrArg (a * ·) hlen
        have hlen_b := congrArg (b * ·) hlen
        linarith
      have h2 : len (t.hn B a ⊔ t.hn B b) ≤ len (t.hn B b) :=
        sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 (sub_pos.mpr hlt))
      have heq_sup : t.hn B b = t.hn B a ⊔ t.hn B b :=
        eq_of_len_eq le_sup_right (le_antisymm (len_mono le_sup_right) h2)
      exact heq_sup ▸ hb
    exact le_sup_left.trans (le_sSup hsup_opt)

theorem tape_generic_mono (hV : t.Valid) {T U : S.Sections} (h : T ≤ U) :
    t.generic T ≤ t.generic U := by
  have heq : T ⊓ U = T := inf_eq_left.mpr h
  rw [← heq, hV.generic_inf]
  exact inf_le_right

theorem tape_opt_span_le (hV : t.Valid) (B : t.Hist) {s : ℝ} {X : t.Cut} (h : t.Opt B s X) :
    t.span (t.sol B) s ≤ X := by
  have hs : t.sec B X s = t.sol B s := by
    refine eq_of_len_eq (tape_sec_le_sol t B X s) (le_antisymm ?_ (by linarith [tape_le_len_sec t hV B h.1 s, h.2]))
    exact len_mono (tape_sec_le_sol t B X s)
  have hle_sat : t.sol B s ≤ t.sat X s := hs ▸ tape_sec_le_sat t B X s
  have hgen_le : S.gen (t.sol B) s ≤ t.sat X :=
    fun w => iSup_le fun f => iSup_le fun hf => iSup_le fun hsc => iSup_le fun hw =>
      ((S.send f s w).map_mono hle_sat).trans
        (tape_map_sat_le t hV hf hw (hV.stable_scalar (op_good_rat hf) hsc (subset_closure h.1)))
  exact (tape_generic_mono t hV hgen_le).trans (hV.generic_sat_le X)

theorem tape_len_sec_opt (hV : t.Valid) (B : t.Hist) {s w : ℝ} {X : t.Cut}
    (h : t.Opt B s X) (hw : s ≤ w) :
    len (t.sec B X w) = t.deg B X + w * len X := by
  refine le_antisymm ((hV.len_sec_le B h.1 hw).trans ?_) (tape_le_len_sec t hV B h.1 w)
  linarith [len_mono (tape_sec_le_sol t B X s), h.2]

theorem tape_hn_right (hV : t.Valid) (B : t.Hist) (s : ℝ) :
    Tendsto (t.hn B) (𝓝[>] s) (𝓝 (t.hn B s)) := by
  have hmono := tape_hn_mono t hV B
  let L := ⨅ r : {r : ℝ // s < r}, t.hn B r.1
  have hle_L : t.hn B s ≤ L := le_iInf fun r => hmono r.2.le
  have hcont_sol : Continuous (fun w => len (t.sol B w)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    wlog h : a ≤ b generalizing a b
    · rw [dist_comm, dist_comm a]; exact this b a (le_of_not_ge h)
    have hsec : len (t.sol B b) ≤ len (t.sol B a) + (b - a) := by
      simpa [tape_sec_top, tape_len_top t hV] using hV.len_sec_le B (tape_small_top t hV) h
    have hle_sol : len (t.sol B a) ≤ len (t.sol B b) := by
      have ho := tape_opt_hn t hV B a
      have hb := tape_le_len_sol t hV B ho.1 b
      linarith [ho.2, mul_le_mul_of_nonneg_right h (Stage.Obj.Cut.len_nonneg (t.hn B a))]
    rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_sol),
      dist_comm a, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  have hanti : Antitone (fun n : ℕ => t.hn B (s + 1 / ((n : ℝ) + 1))) := fun a b hab =>
    hmono (by gcongr)
  have hinf_eq : (⨅ n : ℕ, t.hn B (s + 1 / ((n : ℝ) + 1))) = L := by
    refine le_antisymm (le_iInf fun ⟨r, hr⟩ => ?_)
      (le_iInf fun n => iInf_le (fun r : {r : ℝ // s < r} => t.hn B r.1)
        ⟨_, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩)
    obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.mpr hr))).exists
    exact (iInf_le _ n).trans (hmono (by linarith))
  have hlim_seq : Tendsto (fun n : ℕ => t.hn B (s + 1 / ((n : ℝ) + 1))) atTop (𝓝 L) := by
    rw [← hinf_eq]
    exact tendsto_atTop_iInf hanti
  have hL_opt : (t.delay B).Opt s L := by
    have hd := hV.delay_good B
    have hlim_r : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hpair : Tendsto (fun n : ℕ => (t.hn B (s + 1 / ((n : ℝ) + 1)),
        len (t.sol B (s + 1 / ((n : ℝ) + 1))) - (s + 1 / ((n : ℝ) + 1)) * len (t.hn B (s + 1 / ((n : ℝ) + 1)))))
        atTop (𝓝 (L, len (t.sol B s) - s * len L)) :=
      hlim_seq.prodMk_nhds (((hcont_sol.tendsto s).comp hlim_r).sub (hlim_r.mul (continuous_len.continuousAt.tendsto.comp hlim_seq)))
    have hmem := hd.closed.mem_of_tendsto hpair (Eventually.of_forall fun n => by
      have ho := tape_opt_hn t hV B (s + 1 / ((n : ℝ) + 1))
      have heq : (t.delay B).deg (t.hn B (s + 1 / ((n : ℝ) + 1))) +
          (s + 1 / ((n : ℝ) + 1)) * len (t.hn B (s + 1 / ((n : ℝ) + 1))) =
          len (t.sol B (s + 1 / ((n : ℝ) + 1))) := ho.2
      exact ⟨ho.1, by linarith⟩)
    have hdeg_ge : len (t.sol B s) - s * len L ≤ (t.delay B).deg L := hmem.2
    exact ⟨hmem.1, (hd.bound hmem.1 s).antisymm (by change len (t.sol B s) ≤ _; linarith)⟩
  have hL_eq : L = t.hn B s := le_antisymm (le_sSup hL_opt) hle_L
  have ht : Tendsto (fun n : ℕ => t.hn B (s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (t.hn B s)) :=
    hL_eq ▸ hlim_seq
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun r hr hdist => ?_⟩
  have hrn : r < s + 1 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)] at hdist; linarith
  have h1 : t.hn B s ≤ t.hn B r := hmono hr.le
  have h2 : t.hn B r ≤ t.hn B (s + 1 / ((n : ℝ) + 1)) := hmono hrn.le
  have hd1 : dist (t.hn B r) (t.hn B s) ≤ dist (t.hn B (s + 1 / ((n : ℝ) + 1))) (t.hn B s) := by
    rw [dist_eq_d1, dist_eq_d1, d1, d1, gap_of_le h1, gap_of_le (h1.trans h2), add_zero, add_zero,
      gap_of_ge h1, gap_of_ge (h1.trans h2)]
    linarith [len_mono h2]
  exact hd1.trans_lt (hn n le_rfl)

def scHistCost (B : t.Hist) : ℝ :=
  (B.map fun m => VPlaceWeight m.v.2 * m.d).sum

theorem scHistCost_nonneg (B : t.Hist) : 0 ≤ scHistCost t B := by
  induction B with
  | nil => simp [scHistCost]
  | cons m B ih =>
    exact add_nonneg (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg) ih

open Classical in
theorem tape_lat_cons (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v = if m.v = v then t.step v m.X m.d (t.lat B v) else t.lat B v := by
  simp only [TapeFull.lat, List.foldr_cons]

theorem tape_lat_eventually (B : t.Hist) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  classical
  induction B with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, show ∀ᶠ v in cofinite, m.v ≠ v by
      rw [eventually_cofinite]; exact (Set.finite_singleton m.v).subset fun v hv => by
        simpa [ne_eq, not_not, eq_comm] using hv] with v hv hne
    rw [tape_lat_cons, ite_eq_right hne, hv]

theorem tape_wloss_support_finite (B : t.Hist) (X : t.Cut) :
    Function.HasFiniteSupport fun v => VPlaceWeight v.2 * t.loss B v X :=
  show ∀ᶠ v in cofinite, _ = 0 from
    (tape_lat_eventually t B).mono fun v hv => by
      simp [TapeFull.loss, hv, Tower.Sub.idx_self]

theorem tape_deg_nil (X : t.Cut) : t.deg [] X = -t.ht X := by
  change -t.ht X - ∑ᶠ v : AllVPlace D.K, VPlaceWeight v.2 * (t.red v X).idx 0 0 = -t.ht X
  simp [Tower.Sub.idx_self]

theorem tape_deg_cons (m : Move D.K t.Cut) (B : t.Hist) (X : t.Cut) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        (TapeFull.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d)) := by
  classical
  have h1 := tape_wloss_support_finite t (m :: B) X
  have h2 := tape_wloss_support_finite t B X
  rw [TapeFull.deg, TapeFull.deg]
  suffices (∑ᶠ v, VPlaceWeight v.2 * t.loss (m :: B) v X) -
      (∑ᶠ v, VPlaceWeight v.2 * t.loss B v X) =
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        (TapeFull.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d)) by
    linarith
  rw [← finsum_sub_distrib h1 h2, finsum_eq_single _ m.v]
  · rw [TapeFull.loss, TapeFull.loss, tape_lat_cons, ite_eq_left rfl, TapeFull.step, ← mul_sub,
      ← (t.red m.v X).idx_add 0 (t.lat B m.v)]
    ring
  · intro v hne
    rw [TapeFull.loss, TapeFull.loss, tape_lat_cons, ite_eq_right (Ne.symm hne), sub_self]

theorem tape_le_rel_deg_append (hV : t.Valid) {X Y : t.Cut}
    (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) (A B : t.Hist) :
    t.deg B Y - t.deg B X - scHistCost t A * (len Y - len X) ≤
      t.deg (A ++ B) Y - t.deg (A ++ B) X := by
  induction A with
  | nil => simp [scHistCost]
  | cons m A ih =>
    have hcost : scHistCost t (m :: A) = VPlaceWeight m.v.2 * m.d + scHistCost t A := rfl
    rw [hcost, List.cons_append]
    let L := t.lat (A ++ B) m.v
    let K := TapeFull.subPart (t.red m.v m.X) L (L.down m.d)
    let U := t.red m.v X
    let V := t.red m.v Y
    have hDK : L.down m.d ≤ K := fun _ hx =>
      AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, _, hx, zero_add _⟩
    have hmono := Tower.Sub.idx_mono (hV.red_mono m.v hx hy hxy) hDK
    have a := U.idx_add L K (L.down m.d)
    have b := V.idx_add L K (L.down m.d)
    rw [U.idx_down, hV.rank_red m.v hx] at a
    rw [V.idx_down, hV.rank_red m.v hy] at b
    have hstep : t.deg (A ++ B) Y - t.deg (A ++ B) X -
        (VPlaceWeight m.v.2 * m.d) * (len Y - len X) ≤
        t.deg (m :: (A ++ B)) Y - t.deg (m :: (A ++ B)) X := by
      rw [tape_deg_cons t m (A ++ B) Y, tape_deg_cons t m (A ++ B) X]
      have hw := (VPlaceWeight_pos m.v.2).le
      have h1 : V.idx L K - U.idx L K ≤ (len Y - len X) * m.d := by
        linarith [a, b, hmono]
      have h2 := mul_le_mul_of_nonneg_left h1 hw
      change t.deg (A ++ B) Y - t.deg (A ++ B) X - (VPlaceWeight m.v.2 * m.d) * (len Y - len X) ≤
        (t.deg (A ++ B) Y - VPlaceWeight m.v.2 * V.idx L K) -
        (t.deg (A ++ B) X - VPlaceWeight m.v.2 * U.idx L K)
      linarith
    linarith

theorem tape_ht_nonneg (hV : t.Valid) {X : t.Cut} (h : t.Small X) : 0 ≤ t.ht X := by
  have h0 : len (t.sat X 0) = 0 :=
    le_antisymm (by simpa using tape_len_sat_le t hV X le_rfl) (Stage.Obj.Cut.len_nonneg _)
  obtain ⟨r, hr⟩ := h
  have hle : (0 : ℝ) * len X - len (t.sat X 0) ≤ t.ht X :=
    le_ciSup (f := fun v => v * len X - len (t.sat X v))
      ⟨r, by rintro _ ⟨v, rfl⟩; linarith [hr v]⟩ 0
  simpa [h0] using hle

theorem tape_opt_top (hV : t.Valid) (B : t.Hist) : t.Opt B (scHistCost t B) ⊤ := by
  have hd := hV.delay_good B
  have htop := tape_small_top t hV
  have hht_top : t.ht ⊤ = 0 :=
    (ciSup_le fun w => by
      rw [tape_len_top t hV, mul_one, tape_sat_top t, Pi.top_apply,
        Stage.Obj.len_top, S.V_vol w]
      linarith [le_max_left w 0]).antisymm (tape_ht_nonneg t hV htop)
  obtain ⟨Y, hY, hYeq⟩ := hd.attain (scHistCost t B)
  refine ⟨htop, (hd.bound htop _).antisymm ?_⟩
  rw [← hYeq]
  have k := tape_le_rel_deg_append t hV (subset_closure hY) (subset_closure htop) le_top B []
  rw [List.append_nil, tape_deg_nil, tape_deg_nil, hht_top, tape_len_top t hV] at k
  have hB0 : ∀ (B' : t.Hist) (v : AllVPlace D.K), t.lat B' v ≤ 0 := fun B' v => by
    classical
    induction B' with
    | nil => exact le_rfl
    | cons m B' ih =>
      rw [tape_lat_cons]
      split_ifs with hv
      · subst hv
        intro x hx
        obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
        exact ih (add_mem ha.1 ((t.lat B' m.v).down_le m.nonneg hb))
      · exact ih
  have hrel : t.deg B Y ≤ -t.ht Y := by
    rw [TapeFull.deg]
    have hnn : 0 ≤ ∑ᶠ v, VPlaceWeight v.2 * t.loss B v Y :=
      finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Tower.Sub.idx_nonneg _ (hB0 B v))
    linarith
  have htop_eq : (t.delay B).deg (⊤ : t.Cut) + scHistCost t B * len (⊤ : t.Cut) = t.deg B ⊤ + scHistCost t B := by
    change t.deg B ⊤ + scHistCost t B * len (⊤ : t.Cut) = t.deg B ⊤ + scHistCost t B
    rw [tape_len_top t hV, mul_one]
  change t.deg B Y + scHistCost t B * len Y = (t.delay B).value (scHistCost t B) at hYeq
  have hbound_top : t.deg B Y + scHistCost t B * len Y ≤ t.deg B ⊤ + scHistCost t B := by
    have hk' : t.ht Y - scHistCost t B * (1 - len Y) ≤ t.deg B ⊤ - t.deg B Y := by linarith [k]
    linarith [tape_ht_nonneg t hV hY, hk']
  calc (t.delay B).deg Y + scHistCost t B * len Y
      = t.deg B Y + scHistCost t B * len Y := rfl
    _ ≤ t.deg B ⊤ + scHistCost t B := hbound_top
    _ = (t.delay B).deg (⊤ : t.Cut) + scHistCost t B * len (⊤ : t.Cut) := htop_eq.symm

theorem tape_len_sol (hV : t.Valid) (B : t.Hist) {w : ℝ} (hw : scHistCost t B ≤ w) :
    len (t.sol B w) = t.deg B ⊤ + w := by
  simpa only [tape_sec_top, tape_len_top t hV, mul_one] using
    tape_len_sec_opt t hV B (tape_opt_top t hV B) hw

end TapeHelpers

end Conjectures.Bsd.ShowCurtain

end
end TapeProfile
